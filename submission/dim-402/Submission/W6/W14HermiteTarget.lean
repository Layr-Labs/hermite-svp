import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 402` Hermite Multiplier (`gamma = 367112 / 10000 = 36.711200`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x18` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `120899314` (`gamma_exact = 36.711143 <= 36.711200`).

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
def W14_GAMMA_NUM : Nat := 367112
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
[0, 1012881088, 2020710400, 3023487936, 4021213696, 5013887680, 6001509888, 6984080320, 7961598976, 8934065856,
  9901480960, 10863844288, 11821155840, 12773415616, 13720623616, 14662779840, 15599884288, 16531936960, 17458937856, 18380886976,
  19297784320, 20209629888, 21116423680, 22018165696, 22914855936, 23806494400, 24693081088, 25574616000, 26451099136, 27322530496,
  28188910080, 29050237888, 29906513920, 30757738176, 31603910656, 32445031360, 33281100288, 34112117440, 34938082816, 35758996416,
  36574858240, 37385668288, 38191426560, 38992133056, 39787787776, 40578390720, 41363941888, 42144441280, 42919888896, 43690284736,
  44455628800, 45215921088, 45971161600, 46721350336, 47466487296, 48206572480, 48941605888, 49671587520, 50396517376, 51116395456,
  51831221760, 52540996288, 53245719040, 53945390016, 54640009216, 55329576640, 56014092288, 56693556160, 57367968256, 58037328576,
  58701637120, 59360893888, 60015098880, 60664252096, 61308353536, 61947403200, 62581401088, 63210347200, 63834241536, 64453084096,
  65066874880, 65675613888, 66279301120, 66877936576, 67471520256, 68060052160, 68643532288, 69221960640, 69795337216, 70363662016,
  70926935040, 71485156288, 72038325760, 72586443456, 73129509376, 73667523520, 74200485888, 74728396480, 75251255296, 75769062336,
  76281817600, 76789521088, 77292172800, 77789772736, 78282320896, 78769817280, 79252261888, 79729654720, 80201995776, 80669285056,
  81131522560, 81588708288, 82040842240, 82487924416, 82929954816, 83366933440, 83798860288, 84225735360, 84647558656, 85064330176,
  85476049920, 85882717888, 86284334080, 86680898496, 87072411136, 87458872000, 87840281088, 88216638400, 88587943936, 88954197696,
  89315399680, 89671549888, 90022648320, 90368694976, 90709689856, 91045632960, 91376524288, 91702363840, 92023151616, 92338887616,
  92649571840, 92955204288, 93255784960, 93551313856, 93841790976, 94127216320, 94407589888, 94682911680, 94953181696, 95218399936,
  95478566400, 95733681088, 95983744000, 96228755136, 96468714496, 96703622080, 96933477888, 97158281920, 97378034176, 97592734656,
  97802383360, 98006980288, 98206525440, 98401018816, 98590460416, 98774850240, 98954188288, 99128474560, 99297709056, 99461891776,
  99621022720, 99775101888, 99924129280, 100068104896, 100207028736, 100340900800, 100469721088, 100593489600, 100712206336, 100825871296,
  100934484480, 101038045888, 101136555520, 101230013376, 101318419456, 101401773760, 101480076288, 101553327040, 101621526016, 101684673216,
  101742768640, 101795812288, 101843804160, 101886744256, 101924632576, 101957469120, 101985253888, 102007986880, 102025668096, 102038297536,
  102045875200, 102048401088, 102045875200, 102038297536, 102025668096, 102007986880, 101985253888, 101957469120, 101924632576, 101886744256,
  101843804160, 101795812288, 101742768640, 101684673216, 101621526016, 101553327040, 101480076288, 101401773760, 101318419456, 101230013376,
  101136555520, 101038045888, 100934484480, 100825871296, 100712206336, 100593489600, 100469721088, 100340900800, 100207028736, 100068104896,
  99924129280, 99775101888, 99621022720, 99461891776, 99297709056, 99128474560, 98954188288, 98774850240, 98590460416, 98401018816,
  98206525440, 98006980288, 97802383360, 97592734656, 97378034176, 97158281920, 96933477888, 96703622080, 96468714496, 96228755136,
  95983744000, 95733681088, 95478566400, 95218399936, 94953181696, 94682911680, 94407589888, 94127216320, 93841790976, 93551313856,
  93255784960, 92955204288, 92649571840, 92338887616, 92023151616, 91702363840, 91376524288, 91045632960, 90709689856, 90368694976,
  90022648320, 89671549888, 89315399680, 88954197696, 88587943936, 88216638400, 87840281088, 87458872000, 87072411136, 86680898496,
  86284334080, 85882717888, 85476049920, 85064330176, 84647558656, 84225735360, 83798860288, 83366933440, 82929954816, 82487924416,
  82040842240, 81588708288, 81131522560, 80669285056, 80201995776, 79729654720, 79252261888, 78769817280, 78282320896, 77789772736,
  77292172800, 76789521088, 76281817600, 75769062336, 75251255296, 74728396480, 74200485888, 73667523520, 73129509376, 72586443456,
  72038325760, 71485156288, 70926935040, 70363662016, 69795337216, 69221960640, 68643532288, 68060052160, 67471520256, 66877936576,
  66279301120, 65675613888, 65066874880, 64453084096, 63834241536, 63210347200, 62581401088, 61947403200, 61308353536, 60664252096,
  60015098880, 59360893888, 58701637120, 58037328576, 57367968256, 56693556160, 56014092288, 55329576640, 54640009216, 53945390016,
  53245719040, 52540996288, 51831221760, 51116395456, 50396517376, 49671587520, 48941605888, 48206572480, 47466487296, 46721350336,
  45971161600, 45215921088, 44455628800, 43690284736, 42919888896, 42144441280, 41363941888, 40578390720, 39787787776, 38992133056,
  38191426560, 37385668288, 36574858240, 35758996416, 34938082816, 34112117440, 33281100288, 32445031360, 31603910656, 30757738176,
  29906513920, 29050237888, 28188910080, 27322530496, 26451099136, 25574616000, 24693081088, 23806494400, 22914855936, 22018165696,
  21116423680, 20209629888, 19297784320, 18380886976, 17458937856, 16531936960, 15599884288, 14662779840, 13720623616, 12773415616,
  11821155840, 10863844288, 9901480960, 8934065856, 7961598976, 6984080320, 6001509888, 5013887680, 4021213696, 3023487936,
  2020710400, 1012881088, 0]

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
[0, 145709148, 290699409, 434970696, 578522912, 721355950, 863469694, 1004864018, 1145538785, 1285493846,
  1424729039, 1563244190, 1701039111, 1838113597, 1974467428, 2110100365, 2245012188, 2379202696, 2512671704, 2645419043,
  2777444561, 2908748121, 3039329607, 3169188914, 3298325951, 3426740642, 3554432925, 3681402751, 3807650085, 3933174905,
  4057977201, 4182056975, 4305414240, 4428049022, 4549961356, 4671151289, 4791618879, 4911364191, 5030387301, 5148688295,
  5266267266, 5383124316, 5499259555, 5614673100, 5729365076, 5843335615, 5956584855, 6069112941, 6180920024, 6292006259,
  6402371807, 6512016834, 6620941510, 6729146010, 6836630511, 6943395195, 7049440251, 7154765882, 7259372290, 7363259681,
  7466428260, 7568878233, 7670609806, 7771623186, 7871918577, 7971496189, 8070356230, 8168498906, 8265924420, 8362632973,
  8458624763, 8553899985, 8648458830, 8742301485, 8835428133, 8927838952, 9019534116, 9110513793, 9200778145, 9290327328,
  9379161492, 9467280783, 9554685341, 9641375296, 9727350771, 9812611879, 9897158724, 9980991402, 10064109997, 10146514584,
  10228205226, 10309181974, 10389444868, 10468993936, 10547829192, 10625950637, 10703358259, 10780052033, 10856031915, 10931297848,
  11005849757, 11079687551, 11152811122, 11225220341, 11296915064, 11367895124, 11438160335, 11507710490, 11576545360, 11644664694,
  11712068216, 11778755626, 11844726598, 11909980780, 11974517793, 12038337228, 12101438647, 12163821583, 12225485535, 12286429969,
  12346654316, 12406157970, 12464940287, 12523000581, 12580338126, 12636952151, 12692841838, 12748006322, 12802444686, 12856155959,
  12909139113, 12961393059, 13012916642, 13063708641, 13113767759, 13163092622, 13211681771, 13259533654, 13306646620, 13353018908,
  13398648637, 13443533790, 13487672197, 13531061514, 13573699187, 13615587338, 13656728135, 13697123626, 13736775698, 13775686283,
  13813857277, 13851291259, 13887989447, 13923953668, 13959185711, 13993687328, 14027460234, 14060506107, 14092826586, 14124423274,
  14155297691, 14185451364, 14214885784, 14243602403, 14271602637, 14298887861, 14325459367, 14351318456, 14376466390, 14400904394,
  14424633652, 14447655262, 14469970332, 14491579932, 14512485091, 14532686799, 14552186007, 14570983625, 14589080524, 14606477480,
  14623175283, 14639174682, 14654476384, 14669081055, 14682989319, 14696202433, 14708722169, 14720548893, 14731683040, 14742124887,
  14751874665, 14760932680, 14769299073, 14776973940, 14783958060, 14790251429, 14795853995, 14800765658, 14804986270, 14808515633,
  14811353499, 14813499702, 14814953891, 14815715662, 14815784559, 14815160211, 14813842051, 14811829457, 14809121895, 14805718626,
  14801619297, 14796823197, 14791329402, 14785136926, 14778244720, 14770651670, 14762356756, 14753358727, 14743656264, 14733247976,
  14722132399, 14710308169, 14697773668, 14684527202, 14670566994, 14655891449, 14640498761, 14624386633, 14607553099, 14589996004,
  14571712924, 14552701652, 14532959537, 14512484219, 14491272784, 14469322505, 14446630454, 14423193564, 14399008671, 14374072447,
  14348381395, 14321931898, 14294720187, 14266742332, 14237994252, 14208471647, 14178170221, 14147085284, 14115211938, 14082545064,
  14049079309, 14014809065, 13979728462, 13943831341, 13907111241, 13869561370, 13831174670, 13791943584, 13751860139, 13710915907,
  13669101959, 13626408814, 13582826384, 13538343901, 13492949866, 13446631862, 13399376483, 13351169178, 13301994051, 13251833615,
  13200668428, 13148476647, 13095233362, 13040908875, 12986108740, 12930840879, 12875091913, 12818842857, 12762101654, 12704865422,
  12647224857, 12589005658, 12530288111, 12471069205, 12411345887, 12351115061, 12290373589, 12229118290, 12167345937, 12105047356,
  12042225134, 11978875902, 11914996244, 11850582692, 11785631726, 11720133585, 11654090841, 11587499812, 11520356773, 11452657916,
  11384392919, 11315564341, 11246168218, 11176200494, 11105657061, 11034533744, 10962826300, 10890530412, 10817634766, 10744141836,
  10670047083, 10595345888, 10520033551, 10444105291, 10367644014, 10290718098, 10213146204, 10134937945, 10056073042, 9976545995,
  9896366591, 9815513742, 9733981654, 9651859445, 9569045921, 9485534903, 9401320114, 9316395116, 9230753354, 9144388150,
  9057309802, 8969494148, 8880934066, 8791622240, 8701569224, 8610749339, 8519154795, 8426796300, 8333646915, 8239755834,
  8145076198, 8049579752, 7953257490, 7856100134, 7758098188, 7659262762, 7559562945, 7458988455, 7357528752, 7255172955,
  7151932376, 7047773000, 6942682972, 6836650103, 6729696135, 6621791918, 6512872069, 6402977136, 6292080647, 6180145487,
  6067197515, 5953176571, 5838118079, 5721947643, 5604686465, 5486305753, 5366784685, 5246107350, 5124249475, 5001185583,
  4876896776, 4751359420, 4624549016, 4496441839, 4367005578, 4236236197, 4104078365, 3970500253, 3835468302, 3698946779,
  3560897489, 3421280653, 3280052715, 3137168250, 2992577919, 2846240276, 2698083457, 2548045663, 2396059867, 2242052546,
  2085943011, 1927642836, 1767053461, 1604069324, 1438559331, 1270382518, 1099376781, 925352536, 748087261, 567309296,
  382686862, 193799494, 0]

private def eVec130 : List Nat :=
[0, 12733897, 25396492, 37987308, 50505874, 62951727, 75324410, 87623469, 99848462, 111998947,
  124074492, 136074671, 147999063, 159847252, 171618831, 183313397, 194930558, 206469931, 217931148, 229313846,
  240617676, 251842298, 262987379, 274052601, 285037652, 295942230, 306766044, 317508809, 328170253, 338750111,
  349248127, 359664054, 369997653, 380248694, 390416956, 400502226, 410504298, 420422975, 430258069, 440009398,
  449676789, 459260076, 468759100, 478173711, 487503765, 496749125, 505909663, 514985256, 523975788, 532881152,
  541701244, 550435971, 559085242, 567648977, 576127097, 584519535, 592826226, 601047112, 609182143, 617231271,
  625194458, 633071668, 640862874, 648568051, 656187183, 663720257, 671167265, 678528207, 685803085, 692991907,
  700094687, 707111443, 714042198, 720886979, 727645820, 734318756, 740905830, 747407087, 753822577, 760152356,
  766396481, 772555017, 778628030, 784615590, 790517774, 796334661, 802066332, 807712875, 813274380, 818750941,
  824142656, 829449625, 834671953, 839809749, 844863122, 849832189, 854717066, 859517875, 864234740, 868867787,
  873417148, 877882955, 882265345, 886564456, 890780430, 894913411, 898963547, 902930987, 906815883, 910618392,
  914338669, 917976876, 921533173, 925007727, 928400703, 931712272, 934942604, 938091873, 941160256, 944147929,
  947055072, 949881869, 952628502, 955295157, 957882023, 960389288, 962817144, 965165784, 967435403, 969626198,
  971738366, 973772107, 975727623, 977605118, 979404794, 981126858, 982771518, 984338981, 985829460, 987243163,
  988580305, 989841100, 991025762, 992134509, 993167557, 994125489, 995008883, 995818313, 996554346, 997217549,
  997808480, 998327697, 998775750, 999153187, 999460552, 999698382, 999867214, 999967578, 1000000000, 999965003,
  999863107, 999694824, 999460667, 999161142, 998796751, 998367994, 997875366, 997319357, 996700456, 996019147,
  995275909, 994471219, 993605549, 992679369, 991693145, 990647337, 989542404, 988378801, 987156980, 985877388,
  984540470, 983146666, 981696414, 980190149, 978628301, 977011298, 975339564, 973613520, 971833584, 970000170,
  968113690, 966174552, 964183162, 962139920, 960045226, 957899475, 955703061, 953456374, 951159798, 948813720,
  946418519, 943974573, 941482257, 938941944, 936354002, 933718798, 931036695, 928308054, 925533234, 922712589,
  919846472, 916935232, 913979217, 910978772, 907934237, 904845952, 901714255, 898539477, 895321952, 892062007,
  888759970, 885416163, 882030909, 878604526, 875137330, 871629635, 868081753, 864493994, 860866663, 857200065,
  853494502, 849750275, 845967679, 842147011, 838288564, 834392627, 830459490, 826489439, 822482756, 818439726,
  814360625, 810245734, 806095325, 801909674, 797689051, 793433724, 789143961, 784820027, 780462185, 776070695,
  771645817, 767187807, 762696919, 758173408, 753617523, 749029515, 744409629, 739758111, 735075205, 730361152,
  725616191, 720840561, 716034497, 711198233, 706332002, 701436034, 696510558, 691555801, 686571988, 681559343,
  676518087, 671448440, 666350622, 661224848, 656099074, 650973300, 645847526, 640721752, 635595978, 630470204,
  625344430, 620218656, 615092882, 609967108, 604841334, 599715560, 594589786, 589464012, 584338238, 579212464,
  574086690, 568960916, 563835142, 558709368, 553583594, 548457820, 543332046, 538206272, 533080498, 527954724,
  522828950, 517703176, 512577402, 507451628, 502325854, 497200080, 492074306, 486948532, 481822758, 476696984,
  471571210, 466445436, 461319662, 456193888, 451068114, 445942340, 440816566, 435690792, 430565018, 425439244,
  420313470, 415187696, 410061922, 404936148, 399810374, 394684600, 389558826, 384433052, 379307278, 374181504,
  369055730, 363929956, 358804182, 353678408, 348552634, 343426860, 338301086, 333175312, 328049538, 322923764,
  317797990, 312672216, 307546442, 302420668, 297294894, 292169120, 287043346, 281917572, 276791798, 271666024,
  266540250, 261414476, 256288702, 251162928, 246037154, 240911380, 235785606, 230659832, 225534058, 220408284,
  215282510, 210156736, 205030962, 199905188, 194779414, 189653640, 184527866, 179402092, 174276318, 169150544,
  164024770, 158898996, 153773222, 148647448, 143521674, 138395900, 133270126, 128144352, 123018578, 117892804,
  112767030, 107641256, 102515482, 97389708, 92263934, 87138160, 82012386, 76886612, 71760838, 66635064,
  61509290, 56383516, 51257742, 46131968, 41006194, 35880420, 30754646, 25628872, 20503098, 15377324,
  10251550, 5125775, 0]

private def u130 : List Nat :=
[0, 145709149, 290699410, 434970697, 578522913, 721355951, 863469695, 1004864019, 1145538786, 1285493847,
  1424729040, 1563244191, 1701039112, 1838113598, 1974467429, 2110100366, 2245012189, 2379202697, 2512671705, 2645419044,
  2777444562, 2908748122, 3039329608, 3169188915, 3298325952, 3426740643, 3554432926, 3681402752, 3807650086, 3933174906,
  4057977202, 4182056976, 4305414241, 4428049023, 4549961357, 4671151290, 4791618880, 4911364192, 5030387302, 5148688296,
  5266267267, 5383124317, 5499259556, 5614673101, 5729365077, 5843335616, 5956584856, 6069112942, 6180920025, 6292006260,
  6402371808, 6512016835, 6620941511, 6729146011, 6836630512, 6943395196, 7049440252, 7154765883, 7259372291, 7363259682,
  7466428261, 7568878234, 7670609807, 7771623187, 7871918578, 7971496190, 8070356231, 8168498907, 8265924421, 8362632974,
  8458624764, 8553899986, 8648458831, 8742301486, 8835428134, 8927838953, 9019534117, 9110513794, 9200778146, 9290327329,
  9379161493, 9467280784, 9554685342, 9641375297, 9727350772, 9812611880, 9897158725, 9980991403, 10064109998, 10146514585,
  10228205227, 10309181975, 10389444869, 10468993937, 10547829193, 10625950638, 10703358260, 10780052034, 10856031916, 10931297849,
  11005849758, 11079687552, 11152811123, 11225220342, 11296915065, 11367895125, 11438160336, 11507710491, 11576545361, 11644664695,
  11712068217, 11778755627, 11844726599, 11909980781, 11974517794, 12038337229, 12101438648, 12163821584, 12225485536, 12286429970,
  12346654317, 12406157971, 12464940288, 12523000582, 12580338127, 12636952152, 12692841839, 12748006323, 12802444687, 12856155960,
  12909139114, 12961393060, 13012916643, 13063708642, 13113767760, 13163092623, 13211681772, 13259533655, 13306646621, 13353018909,
  13398648638, 13443533791, 13487672198, 13531061515, 13573699188, 13615587339, 13656728136, 13697123627, 13736775699, 13775686284,
  13813857278, 13851291260, 13887989448, 13923953669, 13959185712, 13993687329, 14027460235, 14060506108, 14092826587, 14124423275,
  14155297692, 14185451365, 14214885785, 14243602404, 14271602638, 14298887862, 14325459368, 14351318457, 14376466391, 14400904395,
  14424633653, 14447655263, 14469970333, 14491579933, 14512485092, 14532686800, 14552186008, 14570983626, 14589080525, 14606477481,
  14623175284, 14639174683, 14654476385, 14669081056, 14682989320, 14696202434, 14708722170, 14720548894, 14731683041, 14742124888,
  14751874666, 14760932681, 14769299074, 14776973941, 14783958061, 14790251430, 14795853996, 14800765659, 14804986271, 14808515634,
  14811353500, 14813499703, 14814953892, 14815715663, 14815784560, 14815160212, 14813842052, 14811829458, 14809121896, 14805718627,
  14801619298, 14796823198, 14791329403, 14785136927, 14778244721, 14770651671, 14762356757, 14753358728, 14743656265, 14733247977,
  14722132400, 14710308170, 14697773669, 14684527203, 14670566995, 14655891450, 14640498762, 14624386634, 14607553100, 14589996005,
  14571712925, 14552701653, 14532959538, 14512484220, 14491272785, 14469322506, 14446630455, 14423193565, 14399008672, 14374072448,
  14348381396, 14321931899, 14294720188, 14266742333, 14237994253, 14208471648, 14178170222, 14147085285, 14115211939, 14082545065,
  14049079310, 14014809066, 13979728463, 13943831342, 13907111242, 13869561371, 13831174671, 13791943585, 13751860140, 13710915908,
  13669101960, 13626408815, 13582826385, 13538343902, 13492949867, 13446631863, 13399376484, 13351169179, 13301994052, 13251833616,
  13200668429, 13148476648, 13095233363, 13040908876, 12986108741, 12930840880, 12875091914, 12818842858, 12762101655, 12704865423,
  12647224858, 12589005659, 12530288112, 12471069206, 12411345888, 12351115062, 12290373590, 12229118291, 12167345938, 12105047357,
  12042225135, 11978875903, 11914996245, 11850582693, 11785631727, 11720133586, 11654090842, 11587499813, 11520356774, 11452657917,
  11384392920, 11315564342, 11246168219, 11176200495, 11105657062, 11034533745, 10962826301, 10890530413, 10817634767, 10744141837,
  10670047084, 10595345889, 10520033552, 10444105292, 10367644015, 10290718099, 10213146205, 10134937946, 10056073043, 9976545996,
  9896366592, 9815513743, 9733981655, 9651859446, 9569045922, 9485534904, 9401320115, 9316395117, 9230753355, 9144388151,
  9057309803, 8969494149, 8880934067, 8791622241, 8701569225, 8610749340, 8519154796, 8426796301, 8333646916, 8239755835,
  8145076199, 8049579753, 7953257491, 7856100135, 7758098189, 7659262763, 7559562946, 7458988456, 7357528753, 7255172956,
  7151932377, 7047773001, 6942682973, 6836650104, 6729696136, 6621791919, 6512872070, 6402977137, 6292080648, 6180145488,
  6067197516, 5953176572, 5838118080, 5721947644, 5604686466, 5486305754, 5366784686, 5246107351, 5124249476, 5001185584,
  4876896777, 4751359421, 4624549017, 4496441840, 4367005579, 4236236198, 4104078366, 3970500254, 3835468303, 3698946780,
  3560897490, 3421280654, 3280052716, 3137168251, 2992577920, 2846240277, 2698083458, 2548045664, 2396059868, 2242052547,
  2085943012, 1927642837, 1767053462, 1604069325, 1438559332, 1270382519, 1099376782, 925352537, 748087262, 567309297,
  382686863, 193799495, 0]

private def c172_m0 : List Nat :=
[0, 120899389, 241211725, 360936956, 480075021, 598625850, 716589365, 833965477, 950754088, 1066955091,
  1182568367, 1297593788, 1412031216, 1525880501, 1639141481, 1751813983, 1863897822, 1975392800, 2086298706, 2196615317,
  2306342395, 2415479688, 2524026931, 2631983843, 2739350128, 2846125474, 2952309553, 3057902019, 3162902510, 3267310646,
  3371126027, 3474348234, 3576976829, 3679011354, 3780451328, 3881296249, 3981545591, 4081198804, 4180255312, 4278714515,
  4376575783, 4473838459, 4570501856, 4666565256, 4762027908, 4856889026, 4951147788, 5044803333, 5137854760, 5230301123,
  5322141432, 5413374646, 5503999673, 5594015362, 5683420501, 5772213811, 5860393938, 5947959444, 6034908801, 6121240372,
  6206952392, 6292046229, 6376523232, 6460384733, 6543632045, 6626266823, 6708290869, 6789705426, 6870511721, 6950710936,
  7030304261, 7109292870, 7187677917, 7265460539, 7342641830, 7419222891, 7495204807, 7570588643, 7645375448, 7719566226,
  7793161937, 7866163575, 7938572172, 8010388632, 8081613815, 8152248672, 8222294108, 8291751038, 8360620498, 8428903310,
  8496600248, 8563712098, 8630239684, 8696183754, 8761545038, 8826324247, 8890522073, 8954139191, 9017176285, 9079634021,
  9141513016, 9202813868, 9263537187, 9323683563, 9383253629, 9442247937, 9500666925, 9558511074, 9615780846, 9672477228,
  9728600187, 9784150158, 9839127555, 9893532772, 9947366184, 10000628143, 10053318983, 10105439015, 10156988497, 10207967699,
  10258376871, 10308216240, 10357486013, 10406186375, 10454317453, 10501879388, 10548872299, 10595296282, 10641151411, 10686437700,
  10731155176, 10775303845, 10818883688, 10861894662, 10904336701, 10946209714, 10987513585, 11028248134, 11068413195, 11108008578,
  11147034066, 11185489417, 11223374362, 11260689115, 11297434287, 11333609432, 11369214160, 11404247967, 11438710320, 11472600746,
  11505918651, 11538663412, 11570834927, 11602432506, 11633455428, 11663902939, 11693774252, 11723068546, 11751784967, 11779922725,
  11807480894, 11834458512, 11860854580, 11886668166, 11911898195, 11936543552, 11960603191, 11984075915, 12006960820, 12029256735,
  12050962332, 12072076238, 12092597033, 12112523251, 12131853498, 12150586210, 12168719771, 12186252513, 12203182715, 12219508731,
  12235228727, 12250340811, 12264843031, 12278733572, 12292010460, 12304671353, 12316714158, 12328136640, 12338936361, 12349111047,
  12358658088, 12367575095, 12375859260, 12383507914, 12390518237, 12396887303, 12402612111, 12407689536, 12412116322, 12415889124,
  12419004476, 12421458792, 12423248367, 12424369330, 12424817808, 12424589630, 12423680463, 12422085803, 12419800966, 12416821070,
  12413141032, 12408755543, 12403659062, 12397845791, 12391309725, 12384044475, 12376043329, 12367299223, 12357804705, 12347551897,
  12336532451, 12324737492, 12312157581, 12298782568, 12284601540, 12269602700, 12253773212, 12237099012, 12219564526, 12201152321,
  12181842579, 12161611459, 12140995975, 12119994421, 12098605066, 12076826170, 12054717572, 12032306518, 12009498587, 11986291976,
  11962680596, 11938666872, 11914248945, 11889424935, 11864192941, 11838546656, 11812488531, 11786016605, 11759128897, 11731823405,
  11704093583, 11675932802, 11647348104, 11618346616, 11588907727, 11559024578, 11528713716, 11497968250, 11466790719, 11435202812,
  11403168754, 11370681401, 11337743245, 11304361713, 11270524600, 11236229476, 11201473873, 11166255313, 11130571276, 11094424317,
  11057811886, 11020726230, 10983164693, 10945129863, 10906619052, 10867640179, 10828179863, 10788219116, 10747765878, 10706817264,
  10665463968, 10623531686, 10581100701, 10538167998, 10494730522, 10450785174, 10406328813, 10361358254, 10315870268, 10269855676,
  10223317063, 10176251057, 10128654237, 10080523133, 10031854221, 9982637735, 9932876245, 9882566065, 9831703466, 9780284635,
  9728299247, 9675749857, 9622632496, 9568943105, 9514677571, 9459831714, 9404401286, 9348381967, 9291762438, 9234545167,
  9176725611, 9118299146, 9059261067, 8999606587, 8939418607, 8878765500, 8817465922, 8755529479, 8692935886, 8629679638,
  8565770515, 8501187422, 8435924560, 8370071039, 8303525660, 8236282235, 8168334481, 8099675953, 8030300088, 7960200201,
  7889386581, 7817835058, 7745538502, 7672489587, 7598698860, 7524140632, 7448807103, 7372708972, 7295819291, 7218187242,
  7139765956, 7060527166, 6980461856, 6899560736, 6817814297, 6735233637, 6651787832, 6567466587, 6482259347, 6396155218,
  6309165496, 6221256151, 6132415311, 6042630770, 5951924253, 5860266592, 5767592384, 5673942158, 5579289421, 5483597036,
  5386890840, 5289110649, 5190291862, 5090360057, 4989336408, 4887192094, 4783906262, 4679462969, 4573837909, 4467005567,
  4358947008, 4249638557, 4139055672, 4027174581, 3913962924, 3799416612, 3683480258, 3566121971, 3447308127, 3327002920,
  3205168078, 3081763735, 2956746244, 2830070077, 2701685783, 2571551789, 2439596091, 2305756733, 2169966507, 2032151687,
  1892231347, 1750116786, 1605709117, 1458902390, 1309565032, 1157555481, 1002710868, 844840583, 683720674, 519077331,
  350575194, 177786635, 0]

private def c172_out : List Nat :=
[0, 120899316, 241211579, 360936737, 480074730, 598625488, 716588932, 833964973, 950753514, 1066954448,
  1182567656, 1297593009, 1412030369, 1525879587, 1639140501, 1751812938, 1863896712, 1975391625, 2086297467, 2196614014,
  2306341029, 2415478260, 2524025441, 2631982292, 2739348516, 2846123802, 2952307821, 3057900229, 3162900662, 3267308740,
  3371124064, 3474346215, 3576974754, 3679009223, 3780449142, 3881294009, 3981543297, 4081196456, 4180252912, 4278712063,
  4376573280, 4473835906, 4570499253, 4666562604, 4762025207, 4856886277, 4951144991, 5044800489, 5137851869, 5230298186,
  5322138449, 5413371618, 5503996600, 5594012245, 5683417341, 5772210608, 5860390692, 5947956157, 6034905473, 6121237004,
  6206948985, 6292042783, 6376519747, 6460381210, 6543628485, 6626263226, 6708287235, 6789701757, 6870508016, 6950707196,
  7030300487, 7109289062, 7187674076, 7265456665, 7342637924, 7419218954, 7495200839, 7570584645, 7645371420, 7719562169,
  7793157851, 7866159461, 7938568030, 8010384463, 8081609619, 8152244450, 8222289860, 8291746765, 8360616200, 8428898987,
  8496595901, 8563707728, 8630235291, 8696179339, 8761540601, 8826319789, 8890517594, 8954134691, 9017171765, 9079629481,
  9141508457, 9202809290, 9263532591, 9323678949, 9383248998, 9442243289, 9500662260, 9558506393, 9615776150, 9672472517,
  9728595462, 9784145419, 9839122802, 9893528006, 9947361405, 10000623352, 10053314180, 10105434201, 10156983672, 10207962863,
  10258372024, 10308211383, 10357481147, 10406181500, 10454312569, 10501874495, 10548867398, 10595291373, 10641146495, 10686432777,
  10731150247, 10775298910, 10818878747, 10861889716, 10904331750, 10946204758, 10987508625, 11028243170, 11068408228, 11108003608,
  11147029094, 11185484443, 11223369386, 11260684138, 11297429309, 11333604453, 11369209181, 11404242988, 11438705342, 11472595768,
  11505913674, 11538658436, 11570829953, 11602427534, 11633450458, 11663897972, 11693769288, 11723063585, 11751780009, 11779917770,
  11807475943, 11834453565, 11860849638, 11886663229, 11911893263, 11936538626, 11960598271, 11984071001, 12006955913, 12029251835,
  12050957440, 12072071353, 12092592156, 12112518382, 12131848638, 12150581359, 12168714929, 12186247680, 12203177891, 12219503917,
  12235223923, 12250336018, 12264838249, 12278728801, 12292005701, 12304666606, 12316709423, 12328131917, 12338931650, 12349106349,
  12358653404, 12367570425, 12375854604, 12383503272, 12390513609, 12396882690, 12402607513, 12407684953, 12412111755, 12415884572,
  12418999940, 12421454272, 12423243863, 12424364842, 12424813337, 12424585176, 12423676026, 12422081384, 12419796564, 12416816686,
  12413136666, 12408751196, 12403654734, 12397841482, 12391305435, 12384040204, 12376039077, 12367294990, 12357800492, 12347547705,
  12336528280, 12324733342, 12312153452, 12298778460, 12284597453, 12269598635, 12253769169, 12237094991, 12219560527, 12201148345,
  12181838626, 12161607529, 12140992068, 12119990537, 12098601205, 12076822332, 12054713757, 12032302726, 12009494818, 11986288230,
  11962676873, 11938663172, 11914245268, 11889421281, 11864189310, 11838543048, 11812484946, 11786013043, 11759125358, 11731819889,
  11704090090, 11675929332, 11647344657, 11618343192, 11588904326, 11559021200, 11528710361, 11497964918, 11466787410, 11435199526,
  11403165491, 11370678161, 11337740028, 11304358519, 11270521429, 11236226328, 11201470748, 11166252211, 11130568197, 11094421261,
  11057808853, 11020723220, 10983161706, 10945126899, 10906616111, 10867637261, 10828176968, 10788216244, 10747763029, 10706814438,
  10665461165, 10623528906, 10581097944, 10538165264, 10494727811, 10450782486, 10406326148, 10361355612, 10315867649, 10269853080,
  10223314490, 10176248507, 10128651710, 10080520629, 10031851740, 9982635277, 9932873810, 9882563653, 9831701077, 9780282269,
  9728296904, 9675747537, 9622630199, 9568940831, 9514675320, 9459829486, 9404399081, 9348379785, 9291760279, 9234543031,
  9176723498, 9118297056, 9059259000, 8999604543, 8939416586, 8878763502, 8817463947, 8755527527, 8692933957, 8629677731,
  8565768631, 8501185561, 8435922722, 8370069224, 8303523868, 8236280466, 8168332735, 8099674230, 8030298388, 7960198524,
  7889384927, 7817833427, 7745536894, 7672488002, 7598697298, 7524139093, 7448805587, 7372707479, 7295817821, 7218185795,
  7139764532, 7060525765, 6980460477, 6899559380, 6817812964, 6735232327, 6651786545, 6567465323, 6482258106, 6396154000,
  6309164301, 6221254979, 6132414162, 6042629644, 5951923150, 5860265512, 5767591327, 5673941124, 5579288410, 5483596048,
  5386889875, 5289109707, 5190290943, 5090359161, 4989335535, 4887191244, 4783905435, 4679462165, 4573837127, 4467004808,
  4358946272, 4249637844, 4139054982, 4027173914, 3913962280, 3799415991, 3683479660, 3566121396, 3447307575, 3327002391,
  3205167572, 3081763252, 2956745784, 2830069640, 2701685369, 2571551398, 2439595723, 2305756388, 2169966185, 2032151388,
  1892231071, 1750116533, 1605708887, 1458902183, 1309564848, 1157555320, 1002710730, 844840468, 683720582, 519077262,
  350575148, 177786612, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 402 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 272 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 75727386 76314420 1000000 tailC_130_1024 272 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 159796634461 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    159796634461 * 587034 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 402, (runPrimalTours 402 130 1024 60 (gsInitList180 402)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 402) (b := 130) (epsP := 1024) (s_sub_b := 272) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 75727386) (bp := 76314420) (p := 587034) (q := 1000000)
    (D := 1000000000) (A := 159796634461) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 402 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 230) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 402 172 44000 4 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 230) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 402 172 44000 18 u130 = c172_out := by
  have ha0 : runPrimalTours 402 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 402 172 44000 18 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 402 172 44000 t u130) (show (18 : Nat) = 14 + 4 from rfl)).trans
      ((runPrimalTours_add 402 172 44000 14 4 u130).trans
        ((congrArg (runPrimalTours 402 172 44000 4) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 402 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 402 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 120899314 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 402 W14_D_FIN W14_EPS_172 (runCone 402 w14OuterCone c172_out) = 120899314 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 120899314 D24 (367112 * 367112) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 402 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 402 402 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 402 402 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 402, (gsSchedUQ24_180 402 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 402 w14OuterStages = (runPrimalTours 402 172 W14_EPS_172 18 (runPrimalTours 402 130 W14_EPS_PRE 60 (gsInitList180 402))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 402 w14OuterStages = (runPrimalTours 402 172 44000 18 (runPrimalTours 402 130 1024 60 (gsInitList180 402))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 18 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 402 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 402) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 402) (le_refl 402)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 402) (le_refl 402)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 120899314 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 402 W14_D_FIN W14_EPS_172
            (runCone 402 w14OuterCone (gsSchedUQ24_180 402 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 402 W14_D_FIN W14_EPS_172 (runCone 402 w14OuterCone c172_out) := hmono_n
      _ = 120899314 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((120899314 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((367112 * 367112 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
