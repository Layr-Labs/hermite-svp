import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 412` Hermite Multiplier (`gamma = 399734 / 10000 = 39.973400`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x18` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `123755887` (`gamma_exact = 39.973344 <= 39.973400`).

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
def W14_GAMMA_NUM : Nat := 399734
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 18 W14_EPS_172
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
[0, 1038139968, 2071228160, 3099264576, 4122249216, 5140182080, 6153063168, 7160892480, 8163670016, 9161395776,
  10154069760, 11141691968, 12124262400, 13101781056, 14074247936, 15041663040, 16004026368, 16961337920, 17913597696, 18860805696,
  19802961920, 20740066368, 21672119040, 22599119936, 23521069056, 24437966400, 25349811968, 26256605760, 27158347776, 28055038016,
  28946676480, 29833263168, 30714798080, 31591281216, 32462712576, 33329092160, 34190419968, 35046696000, 35897920256, 36744092736,
  37585213440, 38421282368, 39252299520, 40078264896, 40899178496, 41715040320, 42525850368, 43331608640, 44132315136, 44927969856,
  45718572800, 46504123968, 47284623360, 48060070976, 48830466816, 49595810880, 50356103168, 51111343680, 51861532416, 52606669376,
  53346754560, 54081787968, 54811769600, 55536699456, 56256577536, 56971403840, 57681178368, 58385901120, 59085572096, 59780191296,
  60469758720, 61154274368, 61833738240, 62508150336, 63177510656, 63841819200, 64501075968, 65155280960, 65804434176, 66448535616,
  67087585280, 67721583168, 68350529280, 68974423616, 69593266176, 70207056960, 70815795968, 71419483200, 72018118656, 72611702336,
  73200234240, 73783714368, 74362142720, 74935519296, 75503844096, 76067117120, 76625338368, 77178507840, 77726625536, 78269691456,
  78807705600, 79340667968, 79868578560, 80391437376, 80909244416, 81421999680, 81929703168, 82432354880, 82929954816, 83422502976,
  83909999360, 84392443968, 84869836800, 85342177856, 85809467136, 86271704640, 86728890368, 87181024320, 87628106496, 88070136896,
  88507115520, 88939042368, 89365917440, 89787740736, 90204512256, 90616232000, 91022899968, 91424516160, 91821080576, 92212593216,
  92599054080, 92980463168, 93356820480, 93728126016, 94094379776, 94455581760, 94811731968, 95162830400, 95508877056, 95849871936,
  96185815040, 96516706368, 96842545920, 97163333696, 97479069696, 97789753920, 98095386368, 98395967040, 98691495936, 98981973056,
  99267398400, 99547771968, 99823093760, 100093363776, 100358582016, 100618748480, 100873863168, 101123926080, 101368937216, 101608896576,
  101843804160, 102073659968, 102298464000, 102518216256, 102732916736, 102942565440, 103147162368, 103346707520, 103541200896, 103730642496,
  103915032320, 104094370368, 104268656640, 104437891136, 104602073856, 104761204800, 104915283968, 105064311360, 105208286976, 105347210816,
  105481082880, 105609903168, 105733671680, 105852388416, 105966053376, 106074666560, 106178227968, 106276737600, 106370195456, 106458601536,
  106541955840, 106620258368, 106693509120, 106761708096, 106824855296, 106882950720, 106935994368, 106983986240, 107026926336, 107064814656,
  107097651200, 107125435968, 107148168960, 107165850176, 107178479616, 107186057280, 107188583168, 107186057280, 107178479616, 107165850176,
  107148168960, 107125435968, 107097651200, 107064814656, 107026926336, 106983986240, 106935994368, 106882950720, 106824855296, 106761708096,
  106693509120, 106620258368, 106541955840, 106458601536, 106370195456, 106276737600, 106178227968, 106074666560, 105966053376, 105852388416,
  105733671680, 105609903168, 105481082880, 105347210816, 105208286976, 105064311360, 104915283968, 104761204800, 104602073856, 104437891136,
  104268656640, 104094370368, 103915032320, 103730642496, 103541200896, 103346707520, 103147162368, 102942565440, 102732916736, 102518216256,
  102298464000, 102073659968, 101843804160, 101608896576, 101368937216, 101123926080, 100873863168, 100618748480, 100358582016, 100093363776,
  99823093760, 99547771968, 99267398400, 98981973056, 98691495936, 98395967040, 98095386368, 97789753920, 97479069696, 97163333696,
  96842545920, 96516706368, 96185815040, 95849871936, 95508877056, 95162830400, 94811731968, 94455581760, 94094379776, 93728126016,
  93356820480, 92980463168, 92599054080, 92212593216, 91821080576, 91424516160, 91022899968, 90616232000, 90204512256, 89787740736,
  89365917440, 88939042368, 88507115520, 88070136896, 87628106496, 87181024320, 86728890368, 86271704640, 85809467136, 85342177856,
  84869836800, 84392443968, 83909999360, 83422502976, 82929954816, 82432354880, 81929703168, 81421999680, 80909244416, 80391437376,
  79868578560, 79340667968, 78807705600, 78269691456, 77726625536, 77178507840, 76625338368, 76067117120, 75503844096, 74935519296,
  74362142720, 73783714368, 73200234240, 72611702336, 72018118656, 71419483200, 70815795968, 70207056960, 69593266176, 68974423616,
  68350529280, 67721583168, 67087585280, 66448535616, 65804434176, 65155280960, 64501075968, 63841819200, 63177510656, 62508150336,
  61833738240, 61154274368, 60469758720, 59780191296, 59085572096, 58385901120, 57681178368, 56971403840, 56256577536, 55536699456,
  54811769600, 54081787968, 53346754560, 52606669376, 51861532416, 51111343680, 50356103168, 49595810880, 48830466816, 48060070976,
  47284623360, 46504123968, 45718572800, 44927969856, 44132315136, 43331608640, 42525850368, 41715040320, 40899178496, 40078264896,
  39252299520, 38421282368, 37585213440, 36744092736, 35897920256, 35046696000, 34190419968, 33329092160, 32462712576, 31591281216,
  30714798080, 29833263168, 28946676480, 28055038016, 27158347776, 26256605760, 25349811968, 24437966400, 23521069056, 22599119936,
  21672119040, 20740066368, 19802961920, 18860805696, 17913597696, 16961337920, 16004026368, 15041663040, 14074247936, 13101781056,
  12124262400, 11141691968, 10154069760, 9161395776, 8163670016, 7160892480, 6153063168, 5140182080, 4122249216, 3099264576,
  2071228160, 1038139968, 0]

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
[0, 149262210, 297806027, 445631428, 592738385, 739126866, 884796831, 1029748236, 1173981029, 1317495153,
  1460290543, 1602367127, 1743724825, 1884363548, 2024283200, 2163483674, 2301964855, 2439726616, 2576768819, 2713091316,
  2848693946, 2983576534, 3117738891, 3251180813, 3383902080, 3515902454, 3647181714, 3777739658, 3907576102, 4036690877,
  4165083831, 4292754827, 4419703750, 4545930494, 4671434968, 4796217096, 4920276815, 5043614078, 5166228849, 5288121105,
  5409290837, 5529738047, 5649462749, 5768464967, 5886744738, 6004302108, 6121137134, 6237249883, 6352640430, 6467308860,
  6581255267, 6694479753, 6806982428, 6918763410, 7029822823, 7140160799, 7249777476, 7358672999, 7466847518, 7574301190,
  7681034175, 7787046639, 7892338752, 7996910688, 8100762625, 8203894745, 8306307238, 8408000305, 8508974150, 8609228977,
  8708764993, 8807582402, 8905681412, 9003062228, 9099725055, 9195670103, 9290897580, 9385407692, 9479200643, 9572276633,
  9664635860, 9756278518, 9847204799, 9937414890, 10026908975, 10115687231, 10203749832, 10291096945, 10377728733, 10463645353,
  10548846954, 10633333682, 10717105676, 10800163067, 10882505978, 10964134522, 11045048804, 11125248918, 11204734950, 11283506974,
  11361565053, 11438909238, 11515539569, 11591456074, 11666658767, 11741147649, 11814922708, 11887983918, 11960331237, 12031964606,
  12102883952, 12173089183, 12242580190, 12311356846, 12379419005, 12446766501, 12513399149, 12579316741, 12644519048, 12709005818,
  12772776776, 12835831622, 12898170030, 12959791648, 13020696097, 13080882968, 13140351824, 13199102196, 13257133585, 13314445456,
  13371037240, 13426908331, 13482058084, 13536485815, 13590190796, 13643172257, 13695429380, 13746961300, 13797767101, 13847845811,
  13897196401, 13945817783, 13993708803, 14040868238, 14087294792, 14132987091, 14177943676, 14222162995, 14265643398, 14308383123,
  14350380289, 14391632878, 14432138722, 14471895476, 14510900585, 14549156172, 14586664405, 14623427333, 14659446841, 14694724862,
  14729263292, 14763064710, 14796130335, 14828461992, 14860061472, 14890930526, 14921070869, 14950484178, 14979172093, 15007136217,
  15034378070, 15060899180, 15086701037, 15111785093, 15136152763, 15159805424, 15182744367, 15204970892, 15226486262, 15247291702,
  15267388397, 15286777444, 15305459951, 15323436987, 15340709582, 15357278726, 15373145370, 15388310425, 15402774760, 15416539153,
  15429604393, 15441971228, 15453640367, 15464612475, 15474888175, 15484468725, 15493355898, 15501550058, 15509051642, 15515860925,
  15521978140, 15527403592, 15532137422, 15536179725, 15539531281, 15542192086, 15544162088, 15545441187, 15546029235, 15545926034,
  15545131337, 15543644976, 15541466601, 15538595809, 15535032143, 15530775231, 15525824507, 15520179350, 15513839224, 15506803392,
  15499071500, 15490642836, 15481516477, 15471691438, 15461166669, 15449941056, 15438013578, 15425382986, 15412047959, 15398007107,
  15383258967, 15367802173, 15351635109, 15334756079, 15317163308, 15298855200, 15279829948, 15260085257, 15239619159, 15218429500,
  15196513856, 15173870021, 15150495342, 15126387460, 15101543462, 15075960620, 15049636005, 15022566551, 14994749094, 14966180306,
  14936856690, 14906774630, 14875930356, 14844319938, 14811939294, 14778784126, 14744850136, 14710132636, 14674626727, 14638327290,
  14601228971, 14563326163, 14524612997, 14485083313, 14444730649, 14403548214, 14361528950, 14318665301, 14274949292, 14230372496,
  14184925984, 14138600275, 14091385281, 14043270234, 13994243636, 13944293069, 13893405126, 13841565258, 13788757567, 13734964567,
  13680166817, 13624342473, 13567466624, 13509509574, 13451076875, 13392176450, 13332794920, 13272913301, 13212539534, 13151670738,
  13090397609, 13028545846, 12966195736, 12903344266, 12839988384, 12776124995, 12711750960, 12646863097, 12581458181, 12515527036,
  12449072250, 12382090455, 12314578233, 12246532117, 12177948588, 12108817883, 12039142575, 11968918983, 11898143381, 11826811961,
  11754914400, 11682453259, 11609424572, 11535824285, 11461648289, 11386892409, 11311552401, 11235623950, 11159095741, 11081970247,
  11004242930, 10925909171, 10846964271, 10767403447, 10687309606, 10606751126, 10525546669, 10443705847, 10361208381, 10278048771,
  10194236804, 10109751391, 10024586740, 9938831967, 9852385880, 9765242298, 9677394945, 9588837383, 9499563057, 9409565290,
  9318854379, 9227406161, 9135213515, 9042269125, 8948583546, 8854131098, 8758903990, 8662912931, 8566130983, 8468607339,
  8370295140, 8271166130, 8171211304, 8070421384, 7968786874, 7866318884, 7762986503, 7658779449, 7553687182, 7447698822,
  7340825679, 7233033740, 7124311148, 7014645716, 6904059184, 6792522403, 6679969990, 6566442494, 6451913441, 6336345717,
  6219765181, 6102111673, 5983420617, 5863617618, 5742723877, 5620710602, 5497556970, 5373247072, 5247756634, 5121060178,
  4993138808, 4863968889, 4733525921, 4601786180, 4468717355, 4334315410, 4198525014, 4061314338, 3922649824, 3782495738,
  3640813885, 3497564485, 3352703984, 3206186955, 3057964061, 2907993854, 2756204471, 2602534114, 2446915754, 2289275870,
  2129533772, 1967601034, 1803379095, 1636762395, 1467619839, 1295810462, 1121172162, 943515353, 762617515, 578206986,
  389951989, 197432057, 0]

private def eVec130 : List Nat :=
[0, 12284178, 24503106, 36656338, 48743436, 60763968, 72717507, 84603631, 96421924, 108171978,
  119853387, 131465752, 143008681, 154481785, 165884683, 177216997, 188478357, 199668396, 210786755, 221833077,
  232807013, 243708219, 254536356, 265291089, 275972090, 286579036, 297111612, 307569513, 317952444, 328260118,
  338492257, 348648591, 358728860, 368732811, 378660202, 388510795, 398284365, 407980691, 417599563, 427140776,
  436604135, 445989452, 455296545, 464525242, 473675377, 482746789, 491739329, 500652851, 509487217, 518242296,
  526917963, 535514102, 544030600, 552467353, 560824262, 569101236, 577298187, 585415035, 593451708, 601408136,
  609284257, 617080014, 624795356, 632430237, 639984618, 647458464, 654851745, 662164437, 669396521, 676547983,
  683618814, 690609009, 697518570, 704347502, 711095816, 717763525, 724350649, 730857212, 737283243, 743628773,
  749893840, 756078484, 762182751, 768206690, 774150353, 780013799, 785797088, 791500285, 797123458, 802666680,
  808130026, 813513577, 818817414, 824041624, 829186298, 834251527, 839237409, 844144043, 848971532, 853719981,
  858389499, 862980200, 867492196, 871925606, 876280551, 880557154, 884755541, 888875842, 892918186, 896882709,
  900769547, 904578840, 908310728, 911965356, 915542871, 919043420, 922467155, 925814229, 929084798, 932279018,
  935397050, 938439055, 941405197, 944295642, 947110557, 949850112, 952514478, 955103829, 957618339, 960058184,
  962423545, 964714600, 966931532, 969074523, 971143760, 973139427, 975061714, 976910809, 978686903, 980390189,
  982020861, 983579112, 985065140, 986479142, 987821317, 989091864, 990290984, 991418881, 992475757, 993461816,
  994377265, 995222310, 995997157, 996702017, 997337098, 997902937, 998400066, 998829015, 999190307, 999484464,
  999712001, 999873431, 999969262, 1000000000, 999966144, 999868192, 999706637, 999481968, 999194670, 998845226,
  998434113, 997961805, 997428774, 996835486, 996182406, 995469992, 994698702, 993868988, 992981300, 992036083,
  991033780, 989974831, 988859671, 987688732, 986462444, 985181231, 983845518, 982455723, 981012261, 979515547,
  977965989, 976363993, 974709964, 973004302, 971247403, 969439663, 967581471, 965673216, 963715284, 961708055,
  959651910, 957547225, 955394373, 953193725, 950945648, 948650507, 946308665, 943920480, 941486308, 939006505,
  936481420, 933911402, 931296797, 928637947, 925935193, 923188873, 920399322, 917566872, 914691853, 911774593,
  908815417, 905814647, 902772604, 899689603, 896565962, 893401991, 890198003, 886954303, 883671198, 880348992,
  876987984, 873588473, 870150755, 866675125, 863161873, 859611290, 856023662, 852399275, 848738411, 845041350,
  841308372, 837539752, 833735765, 829896683, 826022775, 822114310, 818171553, 814194768, 810184217, 806140160,
  802062855, 797952556, 793809518, 789633993, 785426231, 781186480, 776914985, 772611991, 768277740, 763912473,
  759516429, 755089843, 750632951, 746145986, 741629180, 737082761, 732506958, 727901997, 723268102, 718605496,
  713914399, 709195031, 704447608, 699672348, 694869464, 690039168, 685181671, 680297184, 675385912, 670448063,
  665483840, 660493447, 655477085, 650434954, 645392823, 640350692, 635308561, 630266430, 625224299, 620182168,
  615140037, 610097906, 605055775, 600013644, 594971513, 589929382, 584887251, 579845120, 574802989, 569760858,
  564718727, 559676596, 554634465, 549592334, 544550203, 539508072, 534465941, 529423810, 524381679, 519339548,
  514297417, 509255286, 504213155, 499171024, 494128893, 489086762, 484044631, 479002500, 473960369, 468918238,
  463876107, 458833976, 453791845, 448749714, 443707583, 438665452, 433623321, 428581190, 423539059, 418496928,
  413454797, 408412666, 403370535, 398328404, 393286273, 388244142, 383202011, 378159880, 373117749, 368075618,
  363033487, 357991356, 352949225, 347907094, 342864963, 337822832, 332780701, 327738570, 322696439, 317654308,
  312612177, 307570046, 302527915, 297485784, 292443653, 287401522, 282359391, 277317260, 272275128, 267232996,
  262190864, 257148732, 252106600, 247064468, 242022336, 236980204, 231938072, 226895940, 221853808, 216811676,
  211769544, 206727412, 201685280, 196643148, 191601016, 186558884, 181516752, 176474620, 171432488, 166390356,
  161348224, 156306092, 151263960, 146221828, 141179696, 136137564, 131095432, 126053300, 121011168, 115969036,
  110926904, 105884772, 100842640, 95800508, 90758376, 85716244, 80674112, 75631980, 70589848, 65547716,
  60505584, 55463452, 50421320, 45379188, 40337056, 35294924, 30252792, 25210660, 20168528, 15126396,
  10084264, 5042132, 0]

private def u130 : List Nat :=
[0, 149262211, 297806028, 445631429, 592738386, 739126867, 884796832, 1029748237, 1173981030, 1317495154,
  1460290544, 1602367128, 1743724826, 1884363549, 2024283201, 2163483675, 2301964856, 2439726617, 2576768820, 2713091317,
  2848693947, 2983576535, 3117738892, 3251180814, 3383902081, 3515902455, 3647181715, 3777739659, 3907576103, 4036690878,
  4165083832, 4292754828, 4419703751, 4545930495, 4671434969, 4796217097, 4920276816, 5043614079, 5166228850, 5288121106,
  5409290838, 5529738048, 5649462750, 5768464968, 5886744739, 6004302109, 6121137135, 6237249884, 6352640431, 6467308861,
  6581255268, 6694479754, 6806982429, 6918763411, 7029822824, 7140160800, 7249777477, 7358673000, 7466847519, 7574301191,
  7681034176, 7787046640, 7892338753, 7996910689, 8100762626, 8203894746, 8306307239, 8408000306, 8508974151, 8609228978,
  8708764994, 8807582403, 8905681413, 9003062229, 9099725056, 9195670104, 9290897581, 9385407693, 9479200644, 9572276634,
  9664635861, 9756278519, 9847204800, 9937414891, 10026908976, 10115687232, 10203749833, 10291096946, 10377728734, 10463645354,
  10548846955, 10633333683, 10717105677, 10800163068, 10882505979, 10964134523, 11045048805, 11125248919, 11204734951, 11283506975,
  11361565054, 11438909239, 11515539570, 11591456075, 11666658768, 11741147650, 11814922709, 11887983919, 11960331238, 12031964607,
  12102883953, 12173089184, 12242580191, 12311356847, 12379419006, 12446766502, 12513399150, 12579316742, 12644519049, 12709005819,
  12772776777, 12835831623, 12898170031, 12959791649, 13020696098, 13080882969, 13140351825, 13199102197, 13257133586, 13314445457,
  13371037241, 13426908332, 13482058085, 13536485816, 13590190797, 13643172258, 13695429381, 13746961301, 13797767102, 13847845812,
  13897196402, 13945817784, 13993708804, 14040868239, 14087294793, 14132987092, 14177943677, 14222162996, 14265643399, 14308383124,
  14350380290, 14391632879, 14432138723, 14471895477, 14510900586, 14549156173, 14586664406, 14623427334, 14659446842, 14694724863,
  14729263293, 14763064711, 14796130336, 14828461993, 14860061473, 14890930527, 14921070870, 14950484179, 14979172094, 15007136218,
  15034378071, 15060899181, 15086701038, 15111785094, 15136152764, 15159805425, 15182744368, 15204970893, 15226486263, 15247291703,
  15267388398, 15286777445, 15305459952, 15323436988, 15340709583, 15357278727, 15373145371, 15388310426, 15402774761, 15416539154,
  15429604394, 15441971229, 15453640368, 15464612476, 15474888176, 15484468726, 15493355899, 15501550059, 15509051643, 15515860926,
  15521978141, 15527403593, 15532137423, 15536179726, 15539531282, 15542192087, 15544162089, 15545441188, 15546029236, 15545926035,
  15545131338, 15543644977, 15541466602, 15538595810, 15535032144, 15530775232, 15525824508, 15520179351, 15513839225, 15506803393,
  15499071501, 15490642837, 15481516478, 15471691439, 15461166670, 15449941057, 15438013579, 15425382987, 15412047960, 15398007108,
  15383258968, 15367802174, 15351635110, 15334756080, 15317163309, 15298855201, 15279829949, 15260085258, 15239619160, 15218429501,
  15196513857, 15173870022, 15150495343, 15126387461, 15101543463, 15075960621, 15049636006, 15022566552, 14994749095, 14966180307,
  14936856691, 14906774631, 14875930357, 14844319939, 14811939295, 14778784127, 14744850137, 14710132637, 14674626728, 14638327291,
  14601228972, 14563326164, 14524612998, 14485083314, 14444730650, 14403548215, 14361528951, 14318665302, 14274949293, 14230372497,
  14184925985, 14138600276, 14091385282, 14043270235, 13994243637, 13944293070, 13893405127, 13841565259, 13788757568, 13734964568,
  13680166818, 13624342474, 13567466625, 13509509575, 13451076876, 13392176451, 13332794921, 13272913302, 13212539535, 13151670739,
  13090397610, 13028545847, 12966195737, 12903344267, 12839988385, 12776124996, 12711750961, 12646863098, 12581458182, 12515527037,
  12449072251, 12382090456, 12314578234, 12246532118, 12177948589, 12108817884, 12039142576, 11968918984, 11898143382, 11826811962,
  11754914401, 11682453260, 11609424573, 11535824286, 11461648290, 11386892410, 11311552402, 11235623951, 11159095742, 11081970248,
  11004242931, 10925909172, 10846964272, 10767403448, 10687309607, 10606751127, 10525546670, 10443705848, 10361208382, 10278048772,
  10194236805, 10109751392, 10024586741, 9938831968, 9852385881, 9765242299, 9677394946, 9588837384, 9499563058, 9409565291,
  9318854380, 9227406162, 9135213516, 9042269126, 8948583547, 8854131099, 8758903991, 8662912932, 8566130984, 8468607340,
  8370295141, 8271166131, 8171211305, 8070421385, 7968786875, 7866318885, 7762986504, 7658779450, 7553687183, 7447698823,
  7340825680, 7233033741, 7124311149, 7014645717, 6904059185, 6792522404, 6679969991, 6566442495, 6451913442, 6336345718,
  6219765182, 6102111674, 5983420618, 5863617619, 5742723878, 5620710603, 5497556971, 5373247073, 5247756635, 5121060179,
  4993138809, 4863968890, 4733525922, 4601786181, 4468717356, 4334315411, 4198525015, 4061314339, 3922649825, 3782495739,
  3640813886, 3497564486, 3352703985, 3206186956, 3057964062, 2907993855, 2756204472, 2602534115, 2446915755, 2289275871,
  2129533773, 1967601035, 1803379096, 1636762396, 1467619840, 1295810463, 1121172163, 943515354, 762617516, 578206987,
  389951990, 197432058, 0]

private def c172_m0 : List Nat :=
[0, 123756034, 246925118, 369507273, 491502511, 612910840, 733732259, 853966763, 973614341, 1092674972,
  1211148629, 1329035276, 1446334869, 1563047356, 1679172677, 1794710762, 1909661532, 2024024898, 2137800763, 2250989019,
  2363589548, 2475602221, 2587026900, 2697863436, 2808111667, 2917771419, 3026842508, 3135324735, 3243217890, 3350521749,
  3457236075, 3563360615, 3668895105, 3773839263, 3878192793, 3981955384, 4085126707, 4187706417, 4289694152, 4391089531,
  4491892154, 4592101603, 4691717440, 4790739206, 4889166421, 4986998582, 5084235163, 5180875614, 5276919361, 5372365801,
  5467214307, 5561464220, 5655114854, 5748165490, 5840615378, 5932463731, 6023709727, 6114352506, 6204391166, 6293824762,
  6382652303, 6470872749, 6558485007, 6645487927, 6731880297, 6817660837, 6902828193, 6987380928, 7071317513, 7154636312,
  7237335559, 7319416623, 7400880852, 7481729578, 7561964115, 7641586117, 7720597387, 7798999168, 7876792686, 7953979124,
  8030559672, 8106535502, 8181907770, 8256677613, 8330846124, 8404414405, 8477383540, 8549754595, 8621528619, 8692706615,
  8763289543, 8833278398, 8902674211, 8971477887, 9039690286, 9107312358, 9174345009, 9240789154, 9306645828, 9371915853,
  9436600004, 9500699067, 9564213866, 9627145148, 9689493644, 9751260064, 9812445101, 9873049429, 9933073733, 9992518678,
  10051384882, 10109672943, 10167383470, 10224517054, 10281074328, 10337055843, 10392462037, 10447293392, 10501550370, 10555233958,
  10608344122, 10660881298, 10712845900, 10764238321, 10815058936, 10865308098, 10914986141, 10964093376, 11012630060, 11060596464,
  11107992837, 11154819407, 11201076381, 11246763943, 11291882221, 11336431355, 11380411465, 11423822647, 11466664975, 11508938462,
  11550643136, 11591779003, 11632346043, 11672344214, 11711773450, 11750633659, 11788924726, 11826646470, 11863798727, 11900381305,
  11936393988, 11971836533, 12006708672, 12041010619, 12074742985, 12107905323, 12140497244, 12172518244, 12203967790, 12234845408,
  12265150505, 12294882457, 12324041163, 12352625933, 12380636046, 12408070747, 12434929250, 12461210734, 12486914344, 12512039291,
  12536584648, 12560549454, 12583932710, 12606733484, 12628950701, 12650583245, 12671630071, 12692089982, 12711962074, 12731245176,
  12749937959, 12768039050, 12785547030, 12802460433, 12818777865, 12834497762, 12849618507, 12864138433, 12878055819, 12891369019,
  12904076199, 12916175466, 12927664869, 12938542593, 12948806664, 12958454740, 12967484727, 12975894391, 12983681293, 12990843161,
  12997377384, 13003281572, 13008552918, 13013188753, 13017186256, 13020542502, 13023254490, 13025319094, 13026733060, 13027493041,
  13027595572, 13027037066, 13025813819, 13023921960, 13021357616, 13018116616, 13014194626, 13009587144, 13004289484, 12998296765,
  12991603903, 12984205591, 12976096286, 12967270191, 12957721301, 12947443226, 12936429255, 12924672324, 12912164981, 12898899348,
  12884867077, 12870059292, 12854466555, 12838078716, 12820884862, 12802873196, 12784030881, 12764343854, 12743796541, 12722371509,
  12700048939, 12676804992, 12653176680, 12629162298, 12604760116, 12579968392, 12554846966, 12529423084, 12503602325, 12477382886,
  12450758678, 12423732126, 12396301371, 12368464533, 12340219711, 12311560598, 12282489645, 12253004892, 12223104356, 12192786036,
  12162043386, 12130869777, 12099272252, 12067257936, 12034806219, 12001910242, 11968586553, 11934828259, 11900637900, 11866037166,
  11830990281, 11795490101, 11759539117, 11723144758, 11686294818, 11648986867, 11611218436, 11572987048, 11534290184, 11495130397,
  11455505139, 11415406656, 11374832292, 11333784635, 11292260996, 11250269295, 11207796151, 11164822576, 11121356510, 11077395069,
  11033028945, 10988083835, 10942640022, 10896694492, 10850244188, 10803286013, 10755816825, 10707833439, 10659332625, 10610305206,
  10560753765, 10510674931, 10460065283, 10408921351, 10357239611, 10305010298, 10252235980, 10198912972, 10145037545, 10090605887,
  10035607671, 9980045453, 9923915264, 9867213045, 9809934683, 9752075998, 9693632743, 9634600596, 9574968239, 9514738140,
  9453905756, 9392466463, 9330415556, 9267748249, 9204547442, 9140881507, 9076569101, 9011619830, 8946013410, 8879744334,
  8812822383, 8745226463, 8676950774, 8608084426, 8538526219, 8468269967, 8397309385, 8325638030, 8253249337, 8180136622,
  8106310174, 8031745823, 7956436439, 7880374697, 7803571143, 7726000087, 7647653730, 7568542771, 7488640262, 7407995385,
  7326561271, 7244309653, 7161231515, 7077317567, 6992558300, 6906964812, 6820506179, 6733172106, 6644952038, 6555835081,
  6465832531, 6374910358, 6283056690, 6190259322, 6096539978, 6001869489, 5906182454, 5809519401, 5711853836, 5613148624,
  5513429600, 5412636581, 5310804966, 5207860333, 5103823856, 4998666714, 4892368054, 4784911934, 4676274046, 4566428877,
  4455357491, 4343036213, 4229440500, 4114546581, 3998322097, 3880762958, 3761813776, 3641442661, 3519615989, 3396297954,
  3271450284, 3145033114, 3017002796, 2887313802, 2755916680, 2622769858, 2487801333, 2350949147, 2212146093, 2071318445,
  1928385277, 1783257888, 1635837392, 1486017837, 1333667651, 1178645273, 1020787832, 859904720, 695771983, 528115813,
  356600849, 180799463, 0]

private def c172_out : List Nat :=
[0, 123755890, 246924832, 369506846, 491501944, 612910134, 733731415, 853965782, 973613224, 1092673720,
  1211147243, 1329033757, 1446333218, 1563045574, 1679170765, 1794708721, 1909659363, 2024022602, 2137798341, 2250986472,
  2363586878, 2475599429, 2587023987, 2697860403, 2808108515, 2917768149, 3026839121, 3135321232, 3243214272, 3350518017,
  3457232230, 3563356659, 3668891038, 3773835086, 3878188508, 3981950991, 4085122208, 4187701813, 4289689444, 4391084720,
  4491887241, 4592096589, 4691712326, 4790733993, 4889161110, 4986993174, 5084229659, 5180870016, 5276913669, 5372360017,
  5467208431, 5561458254, 5655108799, 5748159347, 5840609147, 5932457414, 6023703326, 6114346021, 6204384598, 6293818112,
  6382645573, 6470865940, 6558478120, 6645480962, 6731873255, 6817653719, 6902821001, 6987373663, 7071310176, 7154628904,
  7237328082, 7319409077, 7400873238, 7481721898, 7561956370, 7641578308, 7720589514, 7798991233, 7876784689, 7953971066,
  8030551554, 8106527326, 8181899536, 8256669322, 8330837778, 8404406005, 8477375087, 8549746090, 8621520062, 8692698008,
  8763280887, 8833269694, 8902665460, 8971469089, 9039681442, 9107303469, 9174336076, 9240780178, 9306636810, 9371906794,
  9436590905, 9500689929, 9564204689, 9627135933, 9689484392, 9751250776, 9812435778, 9873040072, 9933064342, 9992509255,
  10051375427, 10109663457, 10167373954, 10224507509, 10281064754, 10337046241, 10392452409, 10447283738, 10501540691, 10555224254,
  10608334395, 10660871548, 10712836128, 10764228528, 10815049123, 10865298266, 10914976290, 10964083507, 11012620174, 11060586562,
  11107982919, 11154809474, 11201066434, 11246753983, 11291872248, 11336421370, 11380401469, 11423812640, 11466654958, 11508928436,
  11550633102, 11591768961, 11632335994, 11672334159, 11711763389, 11750623593, 11788914656, 11826636397, 11863788651, 11900371227,
  11936383909, 11971826454, 12006698593, 12041000540, 12074732907, 12107895247, 12140487170, 12172508173, 12203957722, 12234835344,
  12265140446, 12294872404, 12324031116, 12352615893, 12380626013, 12408060722, 12434919234, 12461200727, 12486904347, 12512029304,
  12536574673, 12560539491, 12583922759, 12606723546, 12628940776, 12650573334, 12671620175, 12692080101, 12711952209, 12731235327,
  12749928127, 12768029236, 12785537234, 12802450656, 12818768107, 12834488023, 12849608788, 12864128735, 12878046142, 12891359363,
  12904066565, 12916165855, 12927655281, 12938533029, 12948797124, 12958445225, 12967475238, 12975884928, 12983671857, 12990833752,
  12997368002, 13003272218, 13008543592, 13013179456, 13017176989, 13020533265, 13023245283, 13025309918, 13026723915, 13027483928,
  13027586491, 13027028018, 13025804805, 13023912980, 13021348671, 13018107706, 13014185752, 13009578305, 13004280681, 12998287999,
  12991595175, 12984196900, 12976087633, 12967261576, 12957712724, 12947434689, 12936420758, 12924663867, 12912156565, 12898890973,
  12884858743, 12870051000, 12854458305, 12838070508, 12820876697, 12802865074, 12784022803, 12764335820, 12743788552, 12722363565,
  12700041041, 12676797140, 12653168874, 12629154538, 12604752401, 12579960723, 12554839343, 12529415507, 12503594794, 12477375401,
  12450751239, 12423724733, 12396294024, 12368457232, 12340212456, 12311553389, 12282482482, 12252997774, 12223097284, 12192779010,
  12162036406, 12130862843, 12099265363, 12067251093, 12034799422, 12001903491, 11968579848, 11934821600, 11900631287, 11866030599,
  11830983760, 11795483625, 11759532687, 11723138373, 11686288479, 11648980574, 11611212189, 11572980847, 11534284028, 11495124287,
  11455499075, 11415400638, 11374826320, 11333778708, 11292255115, 11250263460, 11207790362, 11164816833, 11121350813, 11077389417,
  11033023339, 10988078275, 10942634508, 10896689024, 10850238766, 10803280637, 10755811495, 10707828155, 10659327387, 10610300014,
  10560748619, 10510669831, 10460060229, 10408916343, 10357234649, 10305005382, 10252231110, 10198908148, 10145032767, 10090601155,
  10035602985, 9980040813, 9923910670, 9867208497, 9809930181, 9752071542, 9693628332, 9634596231, 9574963920, 9514733867,
  9453901529, 9392462282, 9330411421, 9267744159, 9204543398, 9140877509, 9076565149, 9011615924, 8946009550, 8879740520,
  8812818615, 8745222741, 8676947098, 8608080796, 8538522635, 8468266429, 8397305893, 8325634583, 8253245936, 8180133267,
  8106306865, 8031742560, 7956433222, 7880371526, 7803568018, 7725997008, 7647650697, 7568539784, 7488637321, 7407992490,
  7326558422, 7244306850, 7161228758, 7077314856, 6992555635, 6906962193, 6820503606, 6733169579, 6644949557, 6555832646,
  6465830142, 6374908015, 6283054393, 6190257071, 6096537773, 6001867330, 5906180341, 5809517334, 5711851815, 5613146649,
  5513427671, 5412634698, 5310803129, 5207858542, 5103822111, 4998665015, 4892366401, 4784910327, 4676272485, 4566427361,
  4455356021, 4343034789, 4229439122, 4114545249, 3998320811, 3880761718, 3761812582, 3641441513, 3519614887, 3396296898,
  3271449274, 3145032150, 3017001878, 2887312930, 2755915854, 2622769078, 2487800598, 2350948458, 2212145450, 2071317848,
  1928384726, 1783257383, 1635836933, 1486017424, 1333667284, 1178644952, 1020787557, 859904491, 695771800, 528115675,
  356600757, 180799417, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 412 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 282 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 77747268 78349960 1000000 tailC_130_1024 282 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 166736592973 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    166736592973 * 602692 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 412, (runPrimalTours 412 130 1024 60 (gsInitList180 412)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 412) (b := 130) (epsP := 1024) (s_sub_b := 282) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 77747268) (bp := 78349960) (p := 602692) (q := 1000000)
    (D := 1000000000) (A := 166736592973) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 412 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 240) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 412 172 44000 4 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 240) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 412 172 44000 18 u130 = c172_out := by
  have ha0 : runPrimalTours 412 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 412 172 44000 18 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 412 172 44000 t u130) (show (18 : Nat) = 14 + 4 from rfl)).trans
      ((runPrimalTours_add 412 172 44000 14 4 u130).trans
        ((congrArg (runPrimalTours 412 172 44000 4) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 412 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 412 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 123755887 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 412 W14_D_FIN W14_EPS_172 (runCone 412 w14OuterCone c172_out) = 123755887 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 123755887 D24 (399734 * 399734) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 412 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 412 412 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 412 412 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 412, (gsSchedUQ24_180 412 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 412 w14OuterStages = (runPrimalTours 412 172 W14_EPS_172 18 (runPrimalTours 412 130 W14_EPS_PRE 60 (gsInitList180 412))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 412 w14OuterStages = (runPrimalTours 412 172 44000 18 (runPrimalTours 412 130 1024 60 (gsInitList180 412))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 18 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 412 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 412) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 412) (le_refl 412)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 412) (le_refl 412)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 123755887 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 412 W14_D_FIN W14_EPS_172
            (runCone 412 w14OuterCone (gsSchedUQ24_180 412 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 412 W14_D_FIN W14_EPS_172 (runCone 412 w14OuterCone c172_out) := hmono_n
      _ = 123755887 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((123755887 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((399734 * 399734 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
