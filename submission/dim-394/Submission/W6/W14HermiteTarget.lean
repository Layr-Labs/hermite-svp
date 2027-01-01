import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 394` Hermite Multiplier (`gamma = 34294090 / 1000000 = 34.294090`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x17` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `118614012` (`gamma_exact = 34.294090 <= 34.294090`).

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
def W14_GAMMA_NUM : Nat := 34294090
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
[0, 992673984, 1980296192, 2962866624, 3940385280, 4912852160, 5880267264, 6842630592, 7799942144, 8752201920,
  9699409920, 10641566144, 11578670592, 12510723264, 13437724160, 14359673280, 15276570624, 16188416192, 17095209984, 17996952000,
  18893642240, 19785280704, 20671867392, 21553402304, 22429885440, 23301316800, 24167696384, 25029024192, 25885300224, 26736524480,
  27582696960, 28423817664, 29259886592, 30090903744, 30916869120, 31737782720, 32553644544, 33364454592, 34170212864, 34970919360,
  35766574080, 36557177024, 37342728192, 38123227584, 38898675200, 39669071040, 40434415104, 41194707392, 41949947904, 42700136640,
  43445273600, 44185358784, 44920392192, 45650373824, 46375303680, 47095181760, 47810008064, 48519782592, 49224505344, 49924176320,
  50618795520, 51308362944, 51992878592, 52672342464, 53346754560, 54016114880, 54680423424, 55339680192, 55993885184, 56643038400,
  57287139840, 57926189504, 58560187392, 59189133504, 59813027840, 60431870400, 61045661184, 61654400192, 62258087424, 62856722880,
  63450306560, 64038838464, 64622318592, 65200746944, 65774123520, 66342448320, 66905721344, 67463942592, 68017112064, 68565229760,
  69108295680, 69646309824, 70179272192, 70707182784, 71230041600, 71747848640, 72260603904, 72768307392, 73270959104, 73768559040,
  74261107200, 74748603584, 75231048192, 75708441024, 76180782080, 76648071360, 77110308864, 77567494592, 78019628544, 78466710720,
  78908741120, 79345719744, 79777646592, 80204521664, 80626344960, 81043116480, 81454836224, 81861504192, 82263120384, 82659684800,
  83051197440, 83437658304, 83819067392, 84195424704, 84566730240, 84932984000, 85294185984, 85650336192, 86001434624, 86347481280,
  86688476160, 87024419264, 87355310592, 87681150144, 88001937920, 88317673920, 88628358144, 88933990592, 89234571264, 89530100160,
  89820577280, 90106002624, 90386376192, 90661697984, 90931968000, 91197186240, 91457352704, 91712467392, 91962530304, 92207541440,
  92447500800, 92682408384, 92912264192, 93137068224, 93356820480, 93571520960, 93781169664, 93985766592, 94185311744, 94379805120,
  94569246720, 94753636544, 94932974592, 95107260864, 95276495360, 95440678080, 95599809024, 95753888192, 95902915584, 96046891200,
  96185815040, 96319687104, 96448507392, 96572275904, 96690992640, 96804657600, 96913270784, 97016832192, 97115341824, 97208799680,
  97297205760, 97380560064, 97458862592, 97532113344, 97600312320, 97663459520, 97721554944, 97774598592, 97822590464, 97865530560,
  97903418880, 97936255424, 97964040192, 97986773184, 98004454400, 98017083840, 98024661504, 98027187392, 98024661504, 98017083840,
  98004454400, 97986773184, 97964040192, 97936255424, 97903418880, 97865530560, 97822590464, 97774598592, 97721554944, 97663459520,
  97600312320, 97532113344, 97458862592, 97380560064, 97297205760, 97208799680, 97115341824, 97016832192, 96913270784, 96804657600,
  96690992640, 96572275904, 96448507392, 96319687104, 96185815040, 96046891200, 95902915584, 95753888192, 95599809024, 95440678080,
  95276495360, 95107260864, 94932974592, 94753636544, 94569246720, 94379805120, 94185311744, 93985766592, 93781169664, 93571520960,
  93356820480, 93137068224, 92912264192, 92682408384, 92447500800, 92207541440, 91962530304, 91712467392, 91457352704, 91197186240,
  90931968000, 90661697984, 90386376192, 90106002624, 89820577280, 89530100160, 89234571264, 88933990592, 88628358144, 88317673920,
  88001937920, 87681150144, 87355310592, 87024419264, 86688476160, 86347481280, 86001434624, 85650336192, 85294185984, 84932984000,
  84566730240, 84195424704, 83819067392, 83437658304, 83051197440, 82659684800, 82263120384, 81861504192, 81454836224, 81043116480,
  80626344960, 80204521664, 79777646592, 79345719744, 78908741120, 78466710720, 78019628544, 77567494592, 77110308864, 76648071360,
  76180782080, 75708441024, 75231048192, 74748603584, 74261107200, 73768559040, 73270959104, 72768307392, 72260603904, 71747848640,
  71230041600, 70707182784, 70179272192, 69646309824, 69108295680, 68565229760, 68017112064, 67463942592, 66905721344, 66342448320,
  65774123520, 65200746944, 64622318592, 64038838464, 63450306560, 62856722880, 62258087424, 61654400192, 61045661184, 60431870400,
  59813027840, 59189133504, 58560187392, 57926189504, 57287139840, 56643038400, 55993885184, 55339680192, 54680423424, 54016114880,
  53346754560, 52672342464, 51992878592, 51308362944, 50618795520, 49924176320, 49224505344, 48519782592, 47810008064, 47095181760,
  46375303680, 45650373824, 44920392192, 44185358784, 43445273600, 42700136640, 41949947904, 41194707392, 40434415104, 39669071040,
  38898675200, 38123227584, 37342728192, 36557177024, 35766574080, 34970919360, 34170212864, 33364454592, 32553644544, 31737782720,
  30916869120, 30090903744, 29259886592, 28423817664, 27582696960, 26736524480, 25885300224, 25029024192, 24167696384, 23301316800,
  22429885440, 21553402304, 20671867392, 19785280704, 18893642240, 17996952000, 17095209984, 16188416192, 15276570624, 14359673280,
  13437724160, 12510723264, 11578670592, 10641566144, 9699409920, 8752201920, 7799942144, 6842630592, 5880267264, 4912852160,
  3940385280, 2962866624, 1980296192, 992673984, 0]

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
[0, 142862520, 285005172, 426427782, 567130161, 707112106, 846373396, 984913792, 1122733074, 1259831041,
  1396207508, 1531862306, 1666795283, 1801006302, 1934495247, 2067262013, 2199306509, 2330628659, 2461228401, 2591105686,
  2720260479, 2848692758, 2976402513, 3103389745, 3229654469, 3355196710, 3480016503, 3604113895, 3727488943, 3850141714,
  3972072283, 4093280735, 4213767164, 4333531673, 4452574370, 4570895374, 4688494809, 4805372807, 4921529506, 5036965051,
  5151679593, 5265673287, 5378946294, 5491498780, 5603330915, 5714442873, 5824834833, 5934506976, 6043459491, 6151692581,
  6259206448, 6366001298, 6472077336, 6577434768, 6682073800, 6785994638, 6889197488, 6991682559, 7093450059, 7194500194,
  7294833167, 7394449179, 7493348428, 7591531108, 7688997411, 7785747525, 7881781632, 7977099910, 8071702533, 8165589669,
  8258761480, 8351218122, 8442959745, 8533986495, 8624298511, 8713895925, 8802778859, 8890947426, 8978401730, 9065141867,
  9151167921, 9236479967, 9321078068, 9404962275, 9488132628, 9570589155, 9652331870, 9733360774, 9813675855, 9893277088,
  9972164429, 10050337821, 10127797189, 10204542442, 10280573471, 10355890149, 10430492331, 10504379850, 10577552520, 10650010134,
  10721752463, 10792779256, 10863090237, 10932685105, 11001563536, 11069725177, 11137169648, 11203896542, 11269905420, 11335195815,
  11399767226, 11463619119, 11526750925, 11589162038, 11650851814, 11711819567, 11772064571, 11831586054, 11890383200, 11948455143,
  12005800966, 12062419698, 12118310311, 12173471715, 12227902757, 12281602214, 12334568791, 12386801113, 12438297720, 12489057062,
  12539077487, 12588357234, 12636894422, 12684687034, 12731732900, 12778029676, 12823574807, 12868370417, 12912418673, 12955721623,
  12998281153, 13040099197, 13081177650, 13121519091, 13161124738, 13199996418, 13238135920, 13275544996, 13312225361, 13348178692,
  13383406630, 13417910777, 13451692652, 13484753784, 13517095663, 13548719741, 13579627433, 13609820116, 13639299081, 13668065629,
  13696121022, 13723466484, 13750103201, 13776032270, 13801254799, 13825771858, 13849584476, 13872693643, 13895100310, 13916805387,
  13937809745, 13958114160, 13977719422, 13996626280, 14014835441, 14032347571, 14049163294, 14065283866, 14080711061, 14095445244,
  14109486850, 14122836156, 14135493393, 14147458867, 14158732719, 14169315044, 14179206623, 14188407451, 14196917476, 14204736598,
  14211864669, 14218301491, 14224046816, 14229100478, 14233462125, 14237131355, 14240107711, 14242390822, 14243980121, 14244874986,
  14245074883, 14244579073, 14243387203, 14241498562, 14238912226, 14235627209, 14231642462, 14226956871, 14221569416, 14215478846,
  14208683842, 14201183013, 14192974895, 14184058123, 14174431081, 14164092073, 14153039324, 14141271238, 14128786009, 14115581340,
  14101655265, 14087005629, 14071630007, 14055526194, 14038691537, 14021123677, 14002819701, 13983776881, 13963992288, 13943462857,
  13922185422, 13900156657, 13877373064, 13853831026, 13829526774, 13804456378, 13778615757, 13752000611, 13724606644, 13696429166,
  13667463279, 13637703864, 13607145567, 13575782782, 13543609638, 13510619976, 13476807335, 13442164923, 13406685682, 13370362055,
  13333186069, 13295149296, 13256242806, 13216457120, 13175782149, 13134207124, 13091720548, 13048310003, 13003962083, 12958662237,
  12912394568, 12865141591, 12816883863, 12767599541, 12717263715, 12665846687, 12613954010, 12561593608, 12508752101, 12455410504,
  12401576759, 12347247986, 12292514880, 12237203140, 12181393052, 12125081605, 12068265745, 12010942378, 11953108365, 11894760525,
  11835895631, 11776504509, 11716589745, 11656147972, 11595175772, 11533669679, 11471626172, 11409035490, 11345900205, 11282216635,
  11217981055, 11153189657, 11087832119, 11021911000, 10955422336, 10888362071, 10820726097, 10752510239, 10683710253, 10614321824,
  10544333637, 10473748165, 10402560870, 10330767134, 10258362256, 10185341455, 10111787637, 10037769180, 9963104745, 9887803945,
  9811846501, 9735226913, 9657954968, 9580009578, 9501384949, 9422170199, 9342264134, 9261660574, 9180353243, 9098335704,
  9015601401, 8932143656, 8847972767, 8763064572, 8677411949, 8591007582, 8503862025, 8415949599, 8327262513, 8237811476,
  8147569550, 8056585928, 7964813751, 7872224764, 7778809960, 7684560063, 7589465576, 7493537609, 7396745250, 7299078219,
  7200525974, 7101077636, 7000744516, 6899492599, 6797310030, 6694184620, 6590138111, 6485141352, 6379128962, 6272141488,
  6164152458, 6055124756, 5945084243, 5833970758, 5721819725, 5608556748, 5494203029, 5378729776, 5262116166, 5144346290,
  5025395874, 4905239440, 4783858092, 4661228195, 4537325250, 4412125531, 4285596729, 4157734806, 4028484432, 3897813779,
  3765689287, 3632075223, 3496933392, 3360224015, 3221903536, 3081926530, 2940243658, 2796813474, 2651564114, 2504433779,
  2355355441, 2204255579, 2051053503, 1895660787, 1737978871, 1577902193, 1415299659, 1250030305, 1081932027, 910815241,
  736457425, 558586919, 376871944, 190892035, 0]

private def eVec130 : List Nat :=
[0, 13115618, 26154460, 39116018, 51999793, 64805293, 77532031, 90179529, 102747318, 115234944,
  127641963, 139967942, 152212462, 164375113, 176455497, 188453225, 200367923, 212199224, 223946773, 235610224,
  247189245, 258683509, 270092702, 281416521, 292654670, 303806863, 314872825, 325852290, 336745000, 347550706,
  358269170, 368900161, 379443458, 389898847, 400266123, 410545090, 420735560, 430837354, 440850298, 450774230,
  460608992, 470354437, 480010422, 489576815, 499053488, 508440324, 517737210, 526944042, 536060721, 545087156,
  554023263, 562868965, 571624189, 580288873, 588862956, 597346387, 605739121, 614041116, 622252340, 630372764,
  638402366, 646341130, 654189044, 661946104, 669612309, 677187665, 684672183, 692065878, 699368773, 706580893,
  713702269, 720732938, 727672939, 734522320, 741281130, 747949423, 754527260, 761014704, 767411823, 773718691,
  779935382, 786061979, 792098567, 798045233, 803902073, 809669181, 815346659, 820934611, 826433145, 831842374,
  837162412, 842393378, 847535395, 852588588, 857553086, 862429022, 867216530, 871915751, 876526824, 881049896,
  885485114, 889832628, 894092593, 898265164, 902350501, 906348766, 910260123, 914084740, 917822786, 921474433,
  925039857, 928519235, 931912746, 935220571, 938442896, 941579907, 944631791, 947598741, 950480948, 953278609,
  955991918, 958621077, 961166285, 963627745, 966005661, 968300241, 970511692, 972640224, 974686049, 976649379,
  978530430, 980329419, 982046562, 983682080, 985236194, 986709125, 988101097, 989412734, 990644654, 991797468,
  992871787, 993868213, 994787347, 995629781, 996396108, 997086911, 997702772, 998244268, 998711970, 999106446,
  999428259, 999677968, 999856129, 999963291, 1000000000, 999966799, 999864224, 999692811, 999453088, 999145581,
  998770810, 998329295, 997821547, 997248078, 996609391, 995905988, 995138369, 994307026, 993412449, 992455126,
  991435539, 990354166, 989211483, 988007962, 986744071, 985420273, 984037031, 982594800, 981094035, 979535187,
  977918701, 976245021, 974514588, 972727838, 970885203, 968987115, 967033999, 965026278, 962964374, 960848701,
  958679676, 956457706, 954183201, 951856563, 949478195, 947048493, 944567853, 942036667, 939455323, 936824207,
  934143703, 931414189, 928636044, 925809640, 922935350, 920013542, 917044581, 914028830, 910966648, 907858394,
  904704421, 901505081, 898260723, 894971694, 891638337, 888260992, 884839999, 881375693, 877868407, 874318472,
  870726216, 867091965, 863416041, 859698765, 855940456, 852141428, 848301995, 844422468, 840503156, 836544363,
  832546395, 828509552, 824434134, 820320436, 816168754, 811979380, 807752604, 803488713, 799187993, 794850728,
  790477197, 786067681, 781622456, 777141797, 772625976, 768075264, 763489930, 758870238, 754216455, 749528842,
  744807659, 740053165, 735265615, 730445265, 725592366, 720707168, 715789921, 710840871, 705860262, 700848337,
  695805337, 690731501, 685627067, 680492269, 675327341, 670132516, 664937691, 659742866, 654548041, 649353216,
  644158391, 638963566, 633768741, 628573916, 623379091, 618184266, 612989441, 607794616, 602599791, 597404966,
  592210141, 587015316, 581820491, 576625666, 571430841, 566236016, 561041191, 555846366, 550651541, 545456716,
  540261891, 535067066, 529872241, 524677416, 519482591, 514287766, 509092941, 503898116, 498703291, 493508466,
  488313641, 483118816, 477923991, 472729166, 467534340, 462339514, 457144688, 451949862, 446755036, 441560210,
  436365384, 431170558, 425975732, 420780906, 415586080, 410391254, 405196428, 400001602, 394806776, 389611950,
  384417124, 379222298, 374027472, 368832646, 363637820, 358442994, 353248168, 348053342, 342858516, 337663690,
  332468864, 327274038, 322079212, 316884386, 311689560, 306494734, 301299908, 296105082, 290910256, 285715430,
  280520604, 275325778, 270130952, 264936126, 259741300, 254546474, 249351648, 244156822, 238961996, 233767170,
  228572344, 223377518, 218182692, 212987866, 207793040, 202598214, 197403388, 192208562, 187013736, 181818910,
  176624084, 171429258, 166234432, 161039606, 155844780, 150649954, 145455128, 140260302, 135065476, 129870650,
  124675824, 119480998, 114286172, 109091346, 103896520, 98701694, 93506868, 88312042, 83117216, 77922390,
  72727564, 67532738, 62337912, 57143086, 51948260, 46753434, 41558608, 36363782, 31168956, 25974130,
  20779304, 15584478, 10389652, 5194826, 0]

private def u130 : List Nat :=
[0, 142862521, 285005173, 426427784, 567130163, 707112109, 846373399, 984913796, 1122733078, 1259831046,
  1396207513, 1531862311, 1666795289, 1801006308, 1934495254, 2067262020, 2199306517, 2330628667, 2461228409, 2591105695,
  2720260488, 2848692768, 2976402523, 3103389755, 3229654480, 3355196721, 3480016515, 3604113907, 3727488955, 3850141727,
  3972072296, 4093280748, 4213767178, 4333531687, 4452574385, 4570895389, 4688494824, 4805372823, 4921529522, 5036965067,
  5151679610, 5265673304, 5378946311, 5491498798, 5603330933, 5714442891, 5824834852, 5934506995, 6043459510, 6151692601,
  6259206468, 6366001318, 6472077357, 6577434789, 6682073821, 6785994659, 6889197510, 6991682581, 7093450081, 7194500217,
  7294833190, 7394449202, 7493348451, 7591531132, 7688997435, 7785747549, 7881781656, 7977099935, 8071702558, 8165589694,
  8258761505, 8351218148, 8442959771, 8533986521, 8624298537, 8713895952, 8802778886, 8890947453, 8978401757, 9065141895,
  9151167949, 9236479995, 9321078096, 9404962303, 9488132657, 9570589184, 9652331899, 9733360803, 9813675884, 9893277118,
  9972164459, 10050337851, 10127797219, 10204542472, 10280573502, 10355890180, 10430492362, 10504379881, 10577552551, 10650010165,
  10721752494, 10792779288, 10863090269, 10932685137, 11001563568, 11069725209, 11137169680, 11203896574, 11269905453, 11335195848,
  11399767259, 11463619152, 11526750958, 11589162071, 11650851847, 11711819600, 11772064605, 11831586088, 11890383234, 11948455177,
  12005801000, 12062419732, 12118310345, 12173471749, 12227902791, 12281602248, 12334568825, 12386801148, 12438297755, 12489057097,
  12539077522, 12588357269, 12636894457, 12684687069, 12731732935, 12778029711, 12823574842, 12868370452, 12912418708, 12955721658,
  12998281188, 13040099232, 13081177685, 13121519126, 13161124773, 13199996453, 13238135955, 13275545031, 13312225396, 13348178727,
  13383406665, 13417910812, 13451692687, 13484753819, 13517095698, 13548719776, 13579627468, 13609820151, 13639299116, 13668065664,
  13696121057, 13723466519, 13750103236, 13776032305, 13801254834, 13825771893, 13849584511, 13872693678, 13895100345, 13916805422,
  13937809780, 13958114195, 13977719457, 13996626315, 14014835476, 14032347606, 14049163329, 14065283901, 14080711096, 14095445279,
  14109486885, 14122836191, 14135493428, 14147458902, 14158732753, 14169315078, 14179206657, 14188407485, 14196917510, 14204736632,
  14211864703, 14218301525, 14224046850, 14229100512, 14233462159, 14237131389, 14240107745, 14242390855, 14243980154, 14244875019,
  14245074916, 14244579106, 14243387236, 14241498595, 14238912259, 14235627242, 14231642495, 14226956903, 14221569448, 14215478878,
  14208683874, 14201183045, 14192974927, 14184058155, 14174431113, 14164092105, 14153039355, 14141271269, 14128786040, 14115581371,
  14101655296, 14087005660, 14071630038, 14055526225, 14038691567, 14021123707, 14002819731, 13983776911, 13963992318, 13943462887,
  13922185452, 13900156686, 13877373093, 13853831055, 13829526803, 13804456407, 13778615786, 13752000640, 13724606672, 13696429194,
  13667463307, 13637703892, 13607145595, 13575782810, 13543609666, 13510620003, 13476807362, 13442164950, 13406685709, 13370362082,
  13333186096, 13295149322, 13256242832, 13216457146, 13175782175, 13134207150, 13091720574, 13048310028, 13003962108, 12958662262,
  12912394593, 12865141616, 12816883887, 12767599565, 12717263739, 12665846711, 12613954034, 12561593632, 12508752124, 12455410527,
  12401576782, 12347248009, 12292514903, 12237203163, 12181393074, 12125081627, 12068265767, 12010942400, 11953108387, 11894760546,
  11835895652, 11776504530, 11716589766, 11656147993, 11595175793, 11533669699, 11471626192, 11409035510, 11345900225, 11282216655,
  11217981074, 11153189676, 11087832138, 11021911019, 10955422355, 10888362090, 10820726115, 10752510257, 10683710271, 10614321842,
  10544333655, 10473748182, 10402560887, 10330767151, 10258362273, 10185341472, 10111787654, 10037769196, 9963104761, 9887803961,
  9811846517, 9735226929, 9657954983, 9580009593, 9501384964, 9422170214, 9342264149, 9261660589, 9180353257, 9098335718,
  9015601415, 8932143670, 8847972781, 8763064585, 8677411962, 8591007595, 8503862038, 8415949612, 8327262526, 8237811488,
  8147569562, 8056585940, 7964813763, 7872224776, 7778809971, 7684560074, 7589465587, 7493537620, 7396745261, 7299078230,
  7200525984, 7101077646, 7000744526, 6899492609, 6797310040, 6694184629, 6590138120, 6485141361, 6379128971, 6272141497,
  6164152467, 6055124764, 5945084251, 5833970766, 5721819733, 5608556756, 5494203036, 5378729783, 5262116173, 5144346297,
  5025395881, 4905239447, 4783858098, 4661228201, 4537325256, 4412125537, 4285596735, 4157734811, 4028484437, 3897813784,
  3765689292, 3632075228, 3496933397, 3360224019, 3221903540, 3081926534, 2940243662, 2796813478, 2651564117, 2504433782,
  2355355444, 2204255582, 2051053506, 1895660790, 1737978873, 1577902195, 1415299661, 1250030307, 1081932029, 910815242,
  736457426, 558586920, 376871945, 190892036, 0]

private def c172_m0 : List Nat :=
[0, 118614054, 236640382, 354078855, 470929335, 587191672, 702865705, 817951260, 932448153, 1046356185,
  1159675145, 1272404810, 1384544942, 1496095290, 1607055588, 1717425555, 1827204895, 1936393296, 2044990430, 2152995952,
  2260409500, 2367230692, 2473459130, 2579094394, 2684136047, 2788583629, 2892436661, 2995694640, 3098357040, 3200423311,
  3301892878, 3402765140, 3503039467, 3602715203, 3701791660, 3800268120, 3898143832, 3995418011, 4092089834, 4188158440,
  4283622928, 4378482353, 4472735724, 4566382000, 4659420089, 4751848841, 4843667043, 4934873416, 5025466606, 5115445176,
  5204807596, 5293552231, 5381677315, 5469184216, 5556074284, 5642348850, 5728009227, 5813057070, 5897494181, 5981321804,
  6064541165, 6147153446, 6229159838, 6310561513, 6391359627, 6471555316, 6551149674, 6630143803, 6708538787, 6786335691,
  6863535564, 6940139411, 7016148190, 7091562897, 7166384563, 7240614092, 7314252344, 7387300271, 7459758777, 7531628777,
  7602911307, 7673607189, 7743717198, 7813242119, 7882182776, 7950539918, 8018314274, 8085506555, 8152117453, 8218147643,
  8283597809, 8348468617, 8412760685, 8476474610, 8539611002, 8602170451, 8664153591, 8725560973, 8786393035, 8846650258,
  8906333104, 8965442560, 9023978594, 9081941640, 9139332112, 9196150405, 9252396892, 9308071927, 9363175842, 9417708950,
  9471671508, 9525063786, 9577886034, 9630138480, 9681821330, 9732934769, 9783478924, 9833453936, 9882859924, 9931696985,
  9979965192, 10027664559, 10074795114, 10121356861, 10167349782, 10212773835, 10257628953, 10301915045, 10345631995, 10388779623,
  10431357764, 10473366226, 10514804794, 10555673225, 10595971250, 10635699083, 10674857336, 10713445561, 10751463370, 10788910258,
  10825785692, 10862089199, 10897820185, 10932978027, 10967562624, 11001573285, 11035009289, 11067869882, 11100154277, 11131861653,
  11162991156, 11193541996, 11223513247, 11252903947, 11281713098, 11309939767, 11337582879, 11364641319, 11391114041, 11416999848,
  11442297837, 11467006836, 11491125517, 11514652507, 11537586386, 11559925688, 11581669020, 11602814816, 11623361461, 11643307288,
  11662650575, 11681389676, 11699522757, 11717047926, 11733963231, 11750266857, 11765956831, 11781030810, 11795486701, 11809322269,
  11822535076, 11835122849, 11847082977, 11858413071, 11869110323, 11879172064, 11888595474, 11897377627, 11905515522, 11913006034,
  11919845908, 11926031797, 11931560237, 11936427640, 11940630303, 11944164354, 11947025920, 11949210830, 11950714751, 11951533180,
  11951661431, 11951094624, 11949827674, 11947855274, 11945171882, 11941771700, 11937648723, 11932796562, 11927208505, 11920877488,
  11913796060, 11905956342, 11897349986, 11887968116, 11877801294, 11866839371, 11855071433, 11842485683, 11829069285, 11814808175,
  11799686779, 11783687664, 11766791012, 11748972983, 11730770589, 11712182126, 11693205862, 11673840057, 11654144550, 11634146586,
  11613751745, 11592958224, 11571759934, 11550159301, 11528154465, 11505743545, 11482924642, 11459691447, 11436046412, 11411987577,
  11387512959, 11362620557, 11337303826, 11311556135, 11285384528, 11258796131, 11231770332, 11204300273, 11176402502, 11148070126,
  11119305685, 11090130869, 11060509902, 11030435640, 10999910574, 10968942133, 10937518111, 10905636078, 10873293565, 10840488096,
  10807217150, 10773483281, 10739283941, 10704611376, 10669462930, 10633841191, 10597743470, 10561177688, 10524130462, 10486582806,
  10448542658, 10410007135, 10371066929, 10331547737, 10291529842, 10251010230, 10209985844, 10168453587, 10126410317, 10083852849,
  10040777954, 9997176453, 9953050930, 9908398014, 9863214285, 9817496271, 9771240449, 9724437054, 9677088654, 9629191564,
  9580742055, 9531736315, 9482164017, 9432027717, 9381323446, 9330047145, 9278194701, 9225761934, 9172744597, 9119138369,
  9064931930, 9010127749, 8954721283, 8898707909, 8842082920, 8784841531, 8727066642, 8668826626, 8609940138, 8550416785,
  8490236283, 8429393125, 8367897092, 8305727090, 8242877319, 8179436889, 8115304601, 8050474267, 7984939604, 7918694167,
  7851731393, 7784044596, 7715644067, 7646505634, 7576622168, 7505986344, 7434608708, 7362463570, 7289543132, 7215858091,
  7141381500, 7066162542, 6990154346, 6913328647, 6835676427, 6757188397, 6677855049, 6597687480, 6516654765, 6434746610,
  6351952461, 6268261422, 6183684790, 6098188535, 6011760785, 5924389335, 5836095909, 5746851338, 5656590221, 5565353086,
  5473113439, 5379834145, 5285541040, 5190173939, 5093768242, 4996249527, 4897638968, 4797907744, 4697035002, 4595004800,
  4491792830, 4387373579, 4281728111, 4174832751, 4066662956, 3957194956, 3846396390, 3734263169, 3620739905, 3505794708,
  3389393954, 3271501837, 3152080085, 3031088833, 2908484433, 2784221357, 2658250153, 2530529249, 2400986642, 2269560374,
  2136183239, 2000781509, 1863274260, 1723572789, 1581578211, 1437184574, 1290260307, 1140663847, 988232324, 832775130,
  674068311, 511838059, 345749013, 175373545, 0]

private def c172_out : List Nat :=
[0, 118614014, 236640302, 354078736, 470929177, 587191476, 702865470, 817950987, 932447842, 1046355836,
  1159674759, 1272404387, 1384544482, 1496094794, 1607055056, 1717424987, 1827204292, 1936392658, 2044989758, 2152995246,
  2260408760, 2367229919, 2473458323, 2579093554, 2684135174, 2788582724, 2892435724, 2995693671, 3098356039, 3200422279,
  3301891815, 3402764046, 3503038343, 3602714049, 3701790477, 3800266908, 3898142592, 3995416742, 4092088537, 4188157115,
  4283621575, 4378480973, 4472734317, 4566380567, 4659418630, 4751847356, 4843665532, 4934871880, 5025465045, 5115443590,
  5204805986, 5293550597, 5381675658, 5469182536, 5556072581, 5642347124, 5728007479, 5813055300, 5897492390, 5981319992,
  6064539332, 6147151592, 6229157964, 6310559619, 6391357713, 6471553383, 6551147722, 6630141832, 6708536797, 6786333683,
  6863533539, 6940137368, 7016146130, 7091560820, 7166382469, 7240611982, 7314250218, 7387298129, 7459756620, 7531626605,
  7602909120, 7673604987, 7743714982, 7813239889, 7882180533, 7950537661, 8018312003, 8085504271, 8152115157, 8218145334,
  8283595488, 8348466284, 8412758340, 8476472254, 8539608635, 8602168073, 8664151202, 8725558573, 8786390624, 8846647837,
  8906330674, 8965440121, 9023976146, 9081939183, 9139329646, 9196147930, 9252394409, 9308069436, 9363173344, 9417706445,
  9471668996, 9525061267, 9577883508, 9630135947, 9681818791, 9732932224, 9783476373, 9833451379, 9882857362, 9931694417,
  9979962619, 10027661981, 10074792531, 10121354274, 10167347191, 10212771240, 10257626354, 10301912442, 10345629389, 10388777014,
  10431355152, 10473363612, 10514802178, 10555670607, 10595968630, 10635696462, 10674854713, 10713442937, 10751460745, 10788907632,
  10825783066, 10862086572, 10897817558, 10932975400, 10967559997, 11001570658, 11035006662, 11067867256, 11100151652, 11131859029,
  11162988533, 11193539374, 11223510627, 11252901329, 11281710482, 11309937153, 11337580267, 11364638710, 11391111435, 11416997245,
  11442295237, 11467004239, 11491122923, 11514649916, 11537583799, 11559923105, 11581666441, 11602812242, 11623358892, 11643304723,
  11662648014, 11681387120, 11699520206, 11717045381, 11733960691, 11750264323, 11765954303, 11781028288, 11795484185, 11809319759,
  11822532572, 11835120351, 11847080485, 11858410586, 11869107845, 11879169593, 11888593010, 11897375170, 11905513073, 11913003593,
  11919843474, 11926029371, 11931557819, 11936425231, 11940627902, 11944161961, 11947023536, 11949208455, 11950712385, 11951530823,
  11951659083, 11951092285, 11949825345, 11947852955, 11945169572, 11941769400, 11937646433, 11932794282, 11927206235, 11920875228,
  11913793810, 11905954103, 11897347757, 11887965899, 11877799088, 11866837176, 11855069249, 11842483511, 11829067125, 11814806027,
  11799684643, 11783685540, 11766788900, 11748970883, 11730768501, 11712180050, 11693203798, 11673838005, 11654142510, 11634144559,
  11613749730, 11592956221, 11571757944, 11550157323, 11528152499, 11505741591, 11482922700, 11459689518, 11436044496, 11411985673,
  11387511067, 11362618677, 11337301958, 11311554280, 11285382685, 11258794300, 11231768514, 11204298468, 11176400709, 11148068346,
  11119303918, 11090129114, 11060508159, 11030433909, 10999908856, 10968940427, 10937516417, 10905634396, 10873291896, 10840486439,
  10807215505, 10773481649, 10739282321, 10704609768, 10669461334, 10633839607, 10597741898, 10561176128, 10524128914, 10486581270,
  10448541134, 10410005623, 10371065429, 10331546249, 10291528367, 10251008767, 10209984394, 10168452149, 10126408891, 10083851435,
  10040776552, 9997175063, 9953049553, 9908396650, 9863212933, 9817494931, 9771239122, 9724435739, 9677087351, 9629190274,
  9580740777, 9531735049, 9482162764, 9432026476, 9381322218, 9330045929, 9278193497, 9225760743, 9172743418, 9119137202,
  9064930776, 9010126608, 8954720155, 8898706793, 8842081817, 8784840440, 8727065563, 8668825559, 8609939083, 8550415743,
  8490235253, 8429392107, 8367896086, 8305726096, 8242876337, 8179435919, 8115303643, 8050473321, 7984938670, 7918693245,
  7851730483, 7784043699, 7715643182, 7646504762, 7576621308, 7505985496, 7434607872, 7362462747, 7289542321, 7215857293,
  7141380714, 7066161768, 6990153585, 6913327898, 6835675690, 6757187672, 6677854336, 6597686779, 6516654077, 6434745935,
  6351951798, 6268260771, 6183684151, 6098187909, 6011760172, 5924388734, 5836095320, 5746850761, 5656589656, 5565352533,
  5473112899, 5379833617, 5285540524, 5190173436, 5093767751, 4996249049, 4897638503, 4797907292, 4697034562, 4595004372,
  4491792414, 4387373175, 4281727719, 4174832371, 4066662589, 3957194601, 3846396047, 3734262838, 3620739586, 3505794402,
  3389393660, 3271501556, 3152079816, 3031088576, 2908484188, 2784221124, 2658249933, 2530529042, 2400986447, 2269560192,
  2136183069, 2000781352, 1863274115, 1723572657, 1581578091, 1437184466, 1290260211, 1140663763, 988232252, 832775070,
  674068263, 511838023, 345748989, 175373533, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 394 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 264 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 74037357 74611290 1000000 tailC_130_1024 264 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 154342407042 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    154342407042 * 573933 ^ 40 ≤ 35 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 35 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 394, (runPrimalTours 394 130 1024 40 (gsInitList180 394)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 394) (b := 130) (epsP := 1024) (s_sub_b := 264) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 74037357) (bp := 74611290) (p := 573933) (q := 1000000)
    (D := 1000000000) (A := 154342407042) (B := 35) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 394 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 222) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 394 172 44000 3 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 222) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 394 172 44000 17 u130 = c172_out := by
  have ha0 : runPrimalTours 394 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 394 172 44000 17 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 394 172 44000 t u130) (show (17 : Nat) = 14 + 3 from rfl)).trans
      ((runPrimalTours_add 394 172 44000 14 3 u130).trans
        ((congrArg (runPrimalTours 394 172 44000 3) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 394 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 394 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 118614012 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 394 W14_D_FIN W14_EPS_172 (runCone 394 w14OuterCone c172_out) = 118614012 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 118614012 D24 (34294090 * 34294090) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 394 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 394 394 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 394 394 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 394, (gsSchedUQ24_180 394 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 394 w14OuterStages = (runPrimalTours 394 172 W14_EPS_172 17 (runPrimalTours 394 130 W14_EPS_PRE 40 (gsInitList180 394))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 394 w14OuterStages = (runPrimalTours 394 172 44000 17 (runPrimalTours 394 130 1024 40 (gsInitList180 394))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 17 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 394 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 394) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 394) (le_refl 394)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 394) (le_refl 394)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 118614012 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 394 W14_D_FIN W14_EPS_172
            (runCone 394 w14OuterCone (gsSchedUQ24_180 394 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 394 W14_D_FIN W14_EPS_172 (runCone 394 w14OuterCone c172_out) := hmono_n
      _ = 118614012 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((118614012 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((34294090 * 34294090 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
