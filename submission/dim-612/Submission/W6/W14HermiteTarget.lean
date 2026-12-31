import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 612` Hermite Multiplier (`gamma = 2279981 / 10000 = 227.998100`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 169x3 -> 170x6 -> 171x1 -> 172x19` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `182177892` (`gamma_exact = 227.995130 <= 227.998100`).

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
def W14_GAMMA_NUM : Nat := 2279981
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 6 W14_EPS_172
  , .primal 171 1 W14_EPS_172
  , .primal 172 19 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨343, 172, W14_EPS_172⟩
  , ⟨172, 172, W14_EPS_172⟩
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
[0, 1543317568, 3081583360, 4614797376, 6142959616, 7666070080, 9184128768, 10697135680, 12205090816, 13707994176,
  15205845760, 16698645568, 18186393600, 19669089856, 21146734336, 22619327040, 24086867968, 25549357120, 27006794496, 28459180096,
  29906513920, 31348795968, 32786026240, 34218204736, 35645331456, 37067406400, 38484429568, 39896400960, 41303320576, 42705188416,
  44102004480, 45493768768, 46880481280, 48262142016, 49638750976, 51010308160, 52376813568, 53738267200, 55094669056, 56446019136,
  57792317440, 59133563968, 60469758720, 61800901696, 63126992896, 64448032320, 65764019968, 67074955840, 68380839936, 69681672256,
  70977452800, 72268181568, 73553858560, 74834483776, 76110057216, 77380578880, 78646048768, 79906466880, 81161833216, 82412147776,
  83657410560, 84897621568, 86132780800, 87362888256, 88587943936, 89807947840, 91022899968, 92232800320, 93437648896, 94637445696,
  95832190720, 97021883968, 98206525440, 99386115136, 100560653056, 101730139200, 102894573568, 104053956160, 105208286976, 106357566016,
  107501793280, 108640968768, 109775092480, 110904164416, 112028184576, 113147152960, 114261069568, 115369934400, 116473747456, 117572508736,
  118666218240, 119754875968, 120838481920, 121917036096, 122990538496, 124058989120, 125122387968, 126180735040, 127234030336, 128282273856,
  129325465600, 130363605568, 131396693760, 132424730176, 133447714816, 134465647680, 135478528768, 136486358080, 137489135616, 138486861376,
  139479535360, 140467157568, 141449728000, 142427246656, 143399713536, 144367128640, 145329491968, 146286803520, 147239063296, 148186271296,
  149128427520, 150065531968, 150997584640, 151924585536, 152846534656, 153763432000, 154675277568, 155582071360, 156483813376, 157380503616,
  158272142080, 159158728768, 160040263680, 160916746816, 161788178176, 162654557760, 163515885568, 164372161600, 165223385856, 166069558336,
  166910679040, 167746747968, 168577765120, 169403730496, 170224644096, 171040505920, 171851315968, 172657074240, 173457780736, 174253435456,
  175044038400, 175829589568, 176610088960, 177385536576, 178155932416, 178921276480, 179681568768, 180436809280, 181186998016, 181932134976,
  182672220160, 183407253568, 184137235200, 184862165056, 185582043136, 186296869440, 187006643968, 187711366720, 188411037696, 189105656896,
  189795224320, 190479739968, 191159203840, 191833615936, 192502976256, 193167284800, 193826541568, 194480746560, 195129899776, 195774001216,
  196413050880, 197047048768, 197675994880, 198299889216, 198918731776, 199532522560, 200141261568, 200744948800, 201343584256, 201937167936,
  202525699840, 203109179968, 203687608320, 204260984896, 204829309696, 205392582720, 205950803968, 206503973440, 207052091136, 207595157056,
  208133171200, 208666133568, 209194044160, 209716902976, 210234710016, 210747465280, 211255168768, 211757820480, 212255420416, 212747968576,
  213235464960, 213717909568, 214195302400, 214667643456, 215134932736, 215597170240, 216054355968, 216506489920, 216953572096, 217395602496,
  217832581120, 218264507968, 218691383040, 219113206336, 219529977856, 219941697600, 220348365568, 220749981760, 221146546176, 221538058816,
  221924519680, 222305928768, 222682286080, 223053591616, 223419845376, 223781047360, 224137197568, 224488296000, 224834342656, 225175337536,
  225511280640, 225842171968, 226168011520, 226488799296, 226804535296, 227115219520, 227420851968, 227721432640, 228016961536, 228307438656,
  228592864000, 228873237568, 229148559360, 229418829376, 229684047616, 229944214080, 230199328768, 230449391680, 230694402816, 230934362176,
  231169269760, 231399125568, 231623929600, 231843681856, 232058382336, 232268031040, 232472627968, 232672173120, 232866666496, 233056108096,
  233240497920, 233419835968, 233594122240, 233763356736, 233927539456, 234086670400, 234240749568, 234389776960, 234533752576, 234672676416,
  234806548480, 234935368768, 235059137280, 235177854016, 235291518976, 235400132160, 235503693568, 235602203200, 235695661056, 235784067136,
  235867421440, 235945723968, 236018974720, 236087173696, 236150320896, 236208416320, 236261459968, 236309451840, 236352391936, 236390280256,
  236423116800, 236450901568, 236473634560, 236491315776, 236503945216, 236511522880, 236514048768, 236511522880, 236503945216, 236491315776,
  236473634560, 236450901568, 236423116800, 236390280256, 236352391936, 236309451840, 236261459968, 236208416320, 236150320896, 236087173696,
  236018974720, 235945723968, 235867421440, 235784067136, 235695661056, 235602203200, 235503693568, 235400132160, 235291518976, 235177854016,
  235059137280, 234935368768, 234806548480, 234672676416, 234533752576, 234389776960, 234240749568, 234086670400, 233927539456, 233763356736,
  233594122240, 233419835968, 233240497920, 233056108096, 232866666496, 232672173120, 232472627968, 232268031040, 232058382336, 231843681856,
  231623929600, 231399125568, 231169269760, 230934362176, 230694402816, 230449391680, 230199328768, 229944214080, 229684047616, 229418829376,
  229148559360, 228873237568, 228592864000, 228307438656, 228016961536, 227721432640, 227420851968, 227115219520, 226804535296, 226488799296,
  226168011520, 225842171968, 225511280640, 225175337536, 224834342656, 224488296000, 224137197568, 223781047360, 223419845376, 223053591616,
  222682286080, 222305928768, 221924519680, 221538058816, 221146546176, 220749981760, 220348365568, 219941697600, 219529977856, 219113206336,
  218691383040, 218264507968, 217832581120, 217395602496, 216953572096, 216506489920, 216054355968, 215597170240, 215134932736, 214667643456,
  214195302400, 213717909568, 213235464960, 212747968576, 212255420416, 211757820480, 211255168768, 210747465280, 210234710016, 209716902976,
  209194044160, 208666133568, 208133171200, 207595157056, 207052091136, 206503973440, 205950803968, 205392582720, 204829309696, 204260984896,
  203687608320, 203109179968, 202525699840, 201937167936, 201343584256, 200744948800, 200141261568, 199532522560, 198918731776, 198299889216,
  197675994880, 197047048768, 196413050880, 195774001216, 195129899776, 194480746560, 193826541568, 193167284800, 192502976256, 191833615936,
  191159203840, 190479739968, 189795224320, 189105656896, 188411037696, 187711366720, 187006643968, 186296869440, 185582043136, 184862165056,
  184137235200, 183407253568, 182672220160, 181932134976, 181186998016, 180436809280, 179681568768, 178921276480, 178155932416, 177385536576,
  176610088960, 175829589568, 175044038400, 174253435456, 173457780736, 172657074240, 171851315968, 171040505920, 170224644096, 169403730496,
  168577765120, 167746747968, 166910679040, 166069558336, 165223385856, 164372161600, 163515885568, 162654557760, 161788178176, 160916746816,
  160040263680, 159158728768, 158272142080, 157380503616, 156483813376, 155582071360, 154675277568, 153763432000, 152846534656, 151924585536,
  150997584640, 150065531968, 149128427520, 148186271296, 147239063296, 146286803520, 145329491968, 144367128640, 143399713536, 142427246656,
  141449728000, 140467157568, 139479535360, 138486861376, 137489135616, 136486358080, 135478528768, 134465647680, 133447714816, 132424730176,
  131396693760, 130363605568, 129325465600, 128282273856, 127234030336, 126180735040, 125122387968, 124058989120, 122990538496, 121917036096,
  120838481920, 119754875968, 118666218240, 117572508736, 116473747456, 115369934400, 114261069568, 113147152960, 112028184576, 110904164416,
  109775092480, 108640968768, 107501793280, 106357566016, 105208286976, 104053956160, 102894573568, 101730139200, 100560653056, 99386115136,
  98206525440, 97021883968, 95832190720, 94637445696, 93437648896, 92232800320, 91022899968, 89807947840, 88587943936, 87362888256,
  86132780800, 84897621568, 83657410560, 82412147776, 81161833216, 79906466880, 78646048768, 77380578880, 76110057216, 74834483776,
  73553858560, 72268181568, 70977452800, 69681672256, 68380839936, 67074955840, 65764019968, 64448032320, 63126992896, 61800901696,
  60469758720, 59133563968, 57792317440, 56446019136, 55094669056, 53738267200, 52376813568, 51010308160, 49638750976, 48262142016,
  46880481280, 45493768768, 44102004480, 42705188416, 41303320576, 39896400960, 38484429568, 37067406400, 35645331456, 34218204736,
  32786026240, 31348795968, 29906513920, 28459180096, 27006794496, 25549357120, 24086867968, 22619327040, 21146734336, 19669089856,
  18186393600, 16698645568, 15205845760, 13707994176, 12205090816, 10697135680, 9184128768, 7666070080, 6142959616, 4614797376,
  3081583360, 1543317568, 0]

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

private def tailC_169_44000 : List Nat :=
[50326588, 50236610, 50207726, 50207726, 50115138, 50022038, 49924153, 49829983, 49735283, 49640045,
  49544263, 49443543, 49346630, 49249154, 49151108, 49052487, 48948762, 48839834, 48739360, 48647499,
  48536591, 48420281, 48321958, 48218326, 48118801, 48042584, 47932395, 47816652, 47704974, 47602348,
  47489230, 47375344, 47260670, 47145218, 47028965, 46917005, 46804293, 46685646, 46566144, 46451052,
  46335156, 46229088, 46111653, 45977188, 45852514, 45726917, 45693998, 45489553, 45366797, 45243136,
  45118557, 44993046, 44866589, 44739172, 44610781, 44475498, 44345065, 44213610, 44081117, 43947570,
  43812951, 43671053, 43534189, 43396199, 43257077, 43116779, 42968831, 42826092, 42682142, 42536933,
  42390456, 42242689, 42093610, 41943194, 41784491, 41631265, 41476628, 41320552, 41163010, 41003976,
  40931195, 40931195, 40755197, 40592230, 40412636, 40231083, 40062920, 39877523, 39690069, 39595536,
  39404887, 39212032, 39016950, 38819557, 38619814, 38417681, 38230218, 38023290, 37813796, 37601635,
  37404774, 37187343, 36967077, 36762582, 36536610, 36365127, 36153114, 35918725, 35681036, 35439910,
  35195268, 34967862, 34716188, 34460680, 34201243, 33937710, 33692451, 33420760, 33144574, 32863765,
  32612478, 32340760, 32012315, 31732217, 31434866, 31109647, 30819316, 30479114, 30183911, 29825491,
  29498403, 29154012, 28800440, 28442992, 28073881, 27692302, 27305246, 26908643, 26502229, 26087431,
  25656432, 25238078, 24782779, 24314030, 23831034, 23332631, 22817458, 22285115, 21733163, 21161145,
  20566762, 19959660, 19312054, 18635397, 17926889, 17182787, 16399020, 15571384, 14693857, 13764184,
  12762907, 11686078, 10520455, 9248193, 7848207, 6286825, 4523640, 2499038]

private def tailC_170_44000 : List Nat :=
[50416069, 50326588, 50236610, 50207726, 50207726, 50115138, 50022038, 49924153, 49829983, 49735283,
  49640045, 49544263, 49443543, 49346630, 49249154, 49151108, 49052487, 48948762, 48839834, 48739360,
  48647499, 48536591, 48420281, 48321958, 48218326, 48118801, 48042584, 47932395, 47816652, 47704974,
  47602348, 47489230, 47375344, 47260670, 47145218, 47028965, 46917005, 46804293, 46685646, 46566144,
  46451052, 46335156, 46229088, 46111653, 45977188, 45852514, 45726917, 45693998, 45489553, 45366797,
  45243136, 45118557, 44993046, 44866589, 44739172, 44610781, 44475498, 44345065, 44213610, 44081117,
  43947570, 43812951, 43671053, 43534189, 43396199, 43257077, 43116779, 42968831, 42826092, 42682142,
  42536933, 42390456, 42242689, 42093610, 41943194, 41784491, 41631265, 41476628, 41320552, 41163010,
  41003976, 40931195, 40931195, 40755197, 40592230, 40412636, 40231083, 40062920, 39877523, 39690069,
  39595536, 39404887, 39212032, 39016950, 38819557, 38619814, 38417681, 38230218, 38023290, 37813796,
  37601635, 37404774, 37187343, 36967077, 36762582, 36536610, 36365127, 36153114, 35918725, 35681036,
  35439910, 35195268, 34967862, 34716188, 34460680, 34201243, 33937710, 33692451, 33420760, 33144574,
  32863765, 32612478, 32340760, 32012315, 31732217, 31434866, 31109647, 30819316, 30479114, 30183911,
  29825491, 29498403, 29154012, 28800440, 28442992, 28073881, 27692302, 27305246, 26908643, 26502229,
  26087431, 25656432, 25238078, 24782779, 24314030, 23831034, 23332631, 22817458, 22285115, 21733163,
  21161145, 20566762, 19959660, 19312054, 18635397, 17926889, 17182787, 16399020, 15571384, 14693857,
  13764184, 12762907, 11686078, 10520455, 9248193, 7848207, 6286825, 4523640, 2499038]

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
[0, 220741887, 440764249, 660067083, 878650385, 1096514151, 1313658379, 1530083065, 1745788207, 1960773801,
  2175039844, 2388586333, 2601413265, 2813520637, 3024908447, 3235576692, 3445525370, 3654754478, 3863264014, 4071053977,
  4278124364, 4484475174, 4690106406, 4895018058, 5099210129, 5302682619, 5505435527, 5707468852, 5908782595, 6109376756,
  6309251335, 6508406332, 6706841749, 6904557587, 7101553847, 7297830531, 7493387641, 7688225179, 7882343148, 8075741550,
  8268420389, 8460379668, 8651619391, 8842139562, 9031940185, 9221021264, 9409382804, 9597024811, 9783947289, 9970150244,
  10155633682, 10340397609, 10524442031, 10707766955, 10890372387, 11072258335, 11253424805, 11433871805, 11613599342, 11792607424,
  11970896058, 12148465252, 12325315014, 12501445353, 12676856276, 12851547791, 13025519906, 13198772630, 13371305970, 13543119935,
  13714214532, 13884589769, 14054245654, 14223182194, 14391399396, 14558897267, 14725675814, 14891735043, 15057074959, 15221695568,
  15385596875, 15548778885, 15711241601, 15872985026, 16034009163, 16194314013, 16353899577, 16512765855, 16670912846, 16828340548,
  16985048958, 17141038072, 17296307883, 17450858385, 17604689569, 17757801424, 17910193939, 18061867100, 18212820891, 18363055297,
  18512570300, 18661365881, 18809442021, 18956798699, 19103435895, 19249353587, 19394551753, 19539030371, 19682789419, 19825828874,
  19968148714, 20109748916, 20250629459, 20390790320, 20530231478, 20668952911, 20806954599, 20944236522, 21080798661, 21216640997,
  21351763513, 21486166191, 21619849015, 21752811971, 21885055044, 22016578221, 22147381491, 22277464842, 22406828266, 22535471754,
  22663395299, 22790598895, 22917082538, 23042846224, 23167889953, 23292213723, 23415817536, 23538701395, 23660865303, 23782309266,
  23903033291, 24023037387, 24142321564, 24260885834, 24378730210, 24495854706, 24612259339, 24727944126, 24842909087, 24957154242,
  25070679612, 25183485222, 25295571095, 25406937258, 25517583737, 25627510561, 25736717759, 25845205362, 25952973401, 26060021909,
  26166350920, 26271960468, 26376850588, 26481021317, 26584472691, 26687204748, 26789217525, 26890511062, 26991085397, 27090940570,
  27190076621, 27288493589, 27386191514, 27483170436, 27579430395, 27674971431, 27769793583, 27863896889, 27957281389, 28049947120,
  28141894119, 28233122422, 28323632065, 28413423082, 28502495505, 28590849366, 28678484695, 28765401521, 28851599870, 28937079766,
  29021841232, 29105884288, 29189208952, 29271815239, 29353703161, 29434872727, 29515323943, 29595056812, 29674071333, 29752367501,
  29829945307, 29906804737, 29982945774, 30058368395, 30133072572, 30207058273, 30280325458, 30352874083, 30424704096, 30495815440,
  30566208050, 30635881854, 30704836772, 30773072716, 30840589588, 30907387282, 30973465683, 31038824664, 31103464088, 31167383805,
  31230583655, 31293063463, 31354823040, 31415862182, 31476180669, 31535778263, 31594654743, 31652809907, 31710243571, 31766955567,
  31822945741, 31878213958, 31932760101, 31986584065, 32039685759, 32092065107, 32143722046, 32194656529, 32244868520, 32294357996,
  32343124948, 32391169378, 32438491300, 32485090738, 32530967729, 32576122319, 32620554565, 32664264534, 32707252301, 32749517951,
  32791061578, 32831883284, 32871983179, 32911361381, 32950018014, 32987953210, 33025167107, 33061659850, 33097431589, 33132482481,
  33166812686, 33200422370, 33233311703, 33265480859, 33296930017, 33327659357, 33357669070, 33386959357, 33415530422, 33443382470,
  33470515706, 33496930336, 33522626566, 33547604602, 33571864650, 33595406919, 33618231616, 33640338948, 33661729119, 33682402329,
  33702358776, 33721598654, 33740122155, 33757929466, 33775020771, 33791396247, 33807056068, 33822000402, 33836229410, 33849743250,
  33862542071, 33874626019, 33885995233, 33896649844, 33906589975, 33915815739, 33924327241, 33932124575, 33939207827, 33945577071,
  33951232370, 33956173775, 33960401326, 33963915051, 33966714964, 33968801066, 33970173345, 33970831775, 33970776314, 33970006903,
  33968523469, 33966325920, 33963414147, 33959788023, 33955447402, 33950392119, 33944621987, 33938136799, 33930936326, 33923020316,
  33914388494, 33905040560, 33894976188, 33884195027, 33872696696, 33860480787, 33847546863, 33833894455, 33819523064, 33804432155,
  33788621159, 33772089470, 33754836443, 33736861394, 33718163595, 33698742276, 33678596619, 33657725759, 33636128780, 33613804710,
  33590752521, 33566971123, 33542459363, 33517216018, 33491239793, 33464529313, 33437083118, 33408899658, 33379977281, 33350314226,
  33319908612, 33288758421, 33256861485, 33224215459, 33190817788, 33156670596, 33121776050, 33086136198, 33049752926, 33012628167,
  32974763818, 32936162457, 32896825302, 32856754180, 32815950880, 32774417154, 32732154717, 32689165246, 32645450381, 32601011725,
  32555850798, 32509969128, 32463368205, 32416049481, 32368014371, 32319264252, 32269800415, 32219624160, 32168736751, 32117139411,
  32064833326, 32011819593, 31958099320, 31903673576, 31848543391, 31792709756, 31736173620, 31678935895, 31620997451, 31562359064,
  31503021524, 31442985580, 31382251939, 31320821267, 31258694187, 31195871957, 31132356350, 31068147730, 31003246534, 30937653037,
  30871367472, 30804390144, 30736721194, 30668360717, 30599309493, 30529567518, 30459134740, 30388011060, 30316196328, 30243690347,
  30170492870, 30096603729, 30022022574, 29946749002, 29870782556, 29794122864, 29716769361, 29638721424, 29559978518, 29480539906,
  29400405234, 29319573790, 29238044651, 29155816832, 29072889283, 28989260890, 28904930632, 28819897260, 28734159454, 28647715823,
  28560564903, 28472705329, 28384135485, 28294853675, 28204858124, 28114147236, 28022719204, 27930571733, 27837702856, 27744110417,
  27649791993, 27554745378, 27458967919, 27362457257, 27265210479, 27167224857, 27068497462, 26969025229, 26868804992, 26767833425,
  26666107029, 26563622189, 26460375135, 26356361937, 26251578513, 26146020565, 26039683796, 25932563516, 25824654827, 25715952610,
  25606451511, 25496145923, 25385029977, 25273097513, 25160342069, 25046756854, 24932334810, 24817068381, 24700949593, 24583970017,
  24466120725, 24347392236, 24227774463, 24107256636, 23985827258, 23863473911, 23740183189, 23615940541, 23490730070, 23364534290,
  23237333760, 23109106636, 22979828007, 22849468177, 22718632698, 22587329494, 22455545184, 22323260785, 22190484238, 22057212662,
  21923536753, 21789282211, 21654529321, 21519275071, 21383516409, 21247250240, 21110473425, 20973182783, 20835375087, 20697041162,
  20558183596, 20418799021, 20278884019, 20138435123, 19997448814, 19855915329, 19713837241, 19571210869, 19428032487, 19284298287,
  19139997947, 18995134026, 18849702560, 18703699493, 18557120717, 18409962057, 18262219269, 18113888038, 17964957049, 17815428775,
  17665298678, 17514562139, 17363214459, 17211250855, 17058754234, 16905792975, 16752185738, 16597942136, 16443041890, 16287479500,
  16131264753, 15974376561, 15816809130, 15658651577, 15499802710, 15340256348, 15180006215, 15019045874, 14857368768, 14694968221,
  14531854530, 14368003533, 14203408108, 14038060938, 13871972579, 13705117351, 13537487463, 13369093624, 13199908896, 13029982472,
  12859267493, 12687735703, 12515378097, 12342185398, 12168148108, 11993277338, 11817542177, 11640932344, 11463437297, 11285046157,
  11105770234, 10925575515, 10744450144, 10562381932, 10379392621, 10195453060, 10010497867, 9824567591, 9637635758, 9449665254,
  9260681938, 9070625650, 8879531815, 8687326036, 8494029515, 8299613460, 8104057048, 7907344370, 7709451152, 7510351916,
  7310027766, 7108455067, 6905609319, 6701466798, 6495995193, 6289190468, 6080997292, 5871383836, 5660316542, 5447759676,
  5233675043, 5018022863, 4800759582, 4581839773, 4361214099, 4138841112, 3914648950, 3688575813, 3460554673, 3230512009,
  2998367131, 2764031613, 2527406894, 2288387414, 2046842078, 1802629922, 1555588842, 1305529253, 1052228635, 795415326,
  534757549, 269834837, 0]

private def eVec130 : List Nat :=
[0, 7126275, 14235758, 21328292, 28403721, 35461890, 42502645, 49525832, 56531299, 63518895,
  70488468, 77439869, 84372948, 91287557, 98183549, 105060777, 111919095, 118758360, 125578426, 132379150,
  139160391, 145922007, 152663858, 159385804, 166087707, 172769428, 179430831, 186071780, 192692139, 199291774,
  205870553, 212428342, 218965010, 225480426, 231974460, 238446984, 244897870, 251326990, 257734219, 264119430,
  270482500, 276823306, 283141724, 289437633, 295710913, 301961443, 308189104, 314393779, 320575351, 326733702,
  332868719, 338980287, 345068291, 351132621, 357173163, 363189808, 369182446, 375150967, 381095264, 387015230,
  392910759, 398781745, 404628085, 410449675, 416246412, 422018195, 427764923, 433486498, 439182819, 444853789,
  450499312, 456119291, 461713630, 467282237, 472825017, 478341879, 483832730, 489297481, 494736041, 500148323,
  505534237, 510893698, 516226619, 521532916, 526812503, 532065299, 537291219, 542490184, 547662112, 552806925,
  557924542, 563014886, 568077881, 573113450, 578121518, 583102011, 588054855, 592979978, 597877309, 602746776,
  607588310, 612401843, 617187305, 621944631, 626673754, 631374608, 636047131, 640691258, 645306927, 649894077,
  654452646, 658982577, 663483810, 667956288, 672399953, 676814750, 681200625, 685557524, 689885393, 694184181,
  698453837, 702694311, 706905554, 711087518, 715240155, 719363420, 723457267, 727521652, 731556532, 735561864,
  739537608, 743483722, 747400167, 751286904, 755143897, 758971108, 762768501, 766536043, 770273698, 773981435,
  777659221, 781307025, 784924817, 788512569, 792070251, 795597836, 799095299, 802562613, 805999755, 809406700,
  812783426, 816129911, 819446135, 822732076, 825987717, 829213038, 832408023, 835572655, 838706919, 841810799,
  844884283, 847927357, 850940010, 853922229, 856874005, 859795329, 862686191, 865546584, 868376501, 871175936,
  873944884, 876683341, 879391302, 882068765, 884715728, 887332190, 889918151, 892473611, 894998571, 897493034,
  899957003, 902390480, 904793471, 907165981, 909508016, 911819582, 914100688, 916351340, 918571549, 920761325,
  922920677, 925049617, 927148157, 929216309, 931254088, 933261507, 935238581, 937185326, 939101758, 940987894,
  942843752, 944669350, 946464706, 948229842, 949964777, 951669531, 953344128, 954988589, 956602937, 958187196,
  959741391, 961265545, 962759685, 964223838, 965658028, 967062285, 968436636, 969781110, 971095735, 972380543,
  973635562, 974860825, 976056362, 977222206, 978358390, 979464946, 980541910, 981589316, 982607203, 983595607,
  984554569, 985484128, 986384326, 987255207, 988096812, 988909188, 989692380, 990446435, 991171400, 991867326,
  992534260, 993172255, 993781361, 994361632, 994913121, 995435882, 995929970, 996395442, 996832355, 997240766,
  997620734, 997972318, 998295579, 998590576, 998857373, 999096031, 999306613, 999489182, 999643804, 999770544,
  999869466, 999940639, 999984127, 1000000000, 999988325, 999949171, 999882608, 999788705, 999667533, 999519163,
  999343666, 999141115, 998911581, 998655139, 998371861, 998061821, 997725095, 997361755, 996971879, 996555542,
  996112819, 995643787, 995148523, 994627105, 994079609, 993506114, 992906699, 992281441, 991630420, 990953714,
  990251405, 989523571, 988770293, 987991650, 987187725, 986358597, 985504348, 984625060, 983720813, 982791691,
  981837775, 980859148, 979855891, 978828088, 977775822, 976699176, 975598233, 974473076, 973323789, 972150457,
  970953161, 969731988, 968487020, 967218342, 965926039, 964610195, 963270893, 961908220, 960522260, 959113098,
  957680817, 956225505, 954747245, 953246122, 951722222, 950175630, 948606431, 947014710, 945400553, 943764044,
  942105270, 940424315, 938721265, 936996204, 935249219, 933480395, 931689817, 929877570, 928043739, 926188410,
  924311668, 922413598, 920494284, 918553813, 916592269, 914609737, 912606302, 910582049, 908537062, 906471426,
  904385226, 902278546, 900151471, 898004085, 895836472, 893648788, 891441187, 889213823, 886966848, 884700412,
  882414665, 880109755, 877785831, 875443037, 873081521, 870701425, 868302892, 865886064, 863451082, 860998086,
  858527214, 856038604, 853532392, 851008713, 848467702, 845909493, 843334216, 840742005, 838132989, 835507297,
  832865057, 830206398, 827531444, 824840322, 822133156, 819410070, 816671185, 813916623, 811146506, 808360951,
  805560080, 802744008, 799912853, 797066731, 794205758, 791330047, 788439712, 785534865, 782615618, 779682082,
  776734366, 773772580, 770796832, 767807229, 764803879, 761786885, 758756355, 755712391, 752655097, 749584576,
  746500929, 743404258, 740294662, 737172241, 734037093, 730889317, 727729010, 724556267, 721371186, 718173859,
  714964383, 711742850, 708509353, 705263984, 702006834, 698737994, 695457554, 692165603, 688862230, 685547522,
  682221567, 678884451, 675536260, 672177080, 668806994, 665426087, 662034442, 658632142, 655219268, 651795902,
  648362124, 644918015, 641463654, 637999120, 634524491, 631039845, 627545260, 624040810, 620526573, 617002623,
  613469035, 609925884, 606373243, 602811185, 599239782, 595659107, 592069230, 588470222, 584862154, 581245096,
  577619116, 573984283, 570340665, 566688330, 563027345, 559357776, 555679690, 551993152, 548298226, 544594978,
  540883472, 537163770, 533435937, 529700034, 525956123, 522204267, 518444527, 514676962, 510901634, 507118602,
  503327924, 499529661, 495723870, 491910610, 488097350, 484284090, 480470830, 476657570, 472844310, 469031050,
  465217790, 461404530, 457591270, 453778010, 449964750, 446151490, 442338230, 438524970, 434711710, 430898450,
  427085190, 423271930, 419458670, 415645410, 411832150, 408018890, 404205630, 400392370, 396579110, 392765850,
  388952590, 385139330, 381326070, 377512810, 373699550, 369886290, 366073030, 362259770, 358446510, 354633250,
  350819990, 347006730, 343193470, 339380210, 335566950, 331753690, 327940430, 324127170, 320313910, 316500650,
  312687390, 308874130, 305060870, 301247610, 297434350, 293621090, 289807830, 285994570, 282181310, 278368050,
  274554790, 270741530, 266928270, 263115009, 259301748, 255488487, 251675226, 247861965, 244048704, 240235443,
  236422182, 232608921, 228795660, 224982399, 221169138, 217355877, 213542616, 209729355, 205916094, 202102833,
  198289572, 194476311, 190663050, 186849789, 183036528, 179223267, 175410006, 171596745, 167783484, 163970223,
  160156962, 156343701, 152530440, 148717179, 144903918, 141090657, 137277396, 133464135, 129650874, 125837613,
  122024352, 118211091, 114397830, 110584569, 106771308, 102958047, 99144786, 95331525, 91518264, 87705003,
  83891742, 80078481, 76265220, 72451959, 68638698, 64825437, 61012176, 57198915, 53385654, 49572393,
  45759132, 41945871, 38132610, 34319349, 30506088, 26692827, 22879566, 19066305, 15253044, 11439783,
  7626522, 3813261, 0]

private def u130 : List Nat :=
[0, 220741888, 440764250, 660067084, 878650386, 1096514152, 1313658380, 1530083066, 1745788208, 1960773802,
  2175039845, 2388586334, 2601413266, 2813520638, 3024908448, 3235576693, 3445525371, 3654754479, 3863264015, 4071053978,
  4278124365, 4484475175, 4690106407, 4895018059, 5099210130, 5302682620, 5505435528, 5707468853, 5908782596, 6109376757,
  6309251336, 6508406333, 6706841750, 6904557588, 7101553848, 7297830532, 7493387642, 7688225180, 7882343149, 8075741551,
  8268420390, 8460379669, 8651619392, 8842139563, 9031940186, 9221021265, 9409382805, 9597024812, 9783947290, 9970150245,
  10155633683, 10340397610, 10524442032, 10707766956, 10890372388, 11072258336, 11253424806, 11433871806, 11613599343, 11792607425,
  11970896059, 12148465253, 12325315015, 12501445354, 12676856277, 12851547792, 13025519907, 13198772631, 13371305971, 13543119936,
  13714214533, 13884589770, 14054245655, 14223182195, 14391399397, 14558897268, 14725675815, 14891735044, 15057074960, 15221695569,
  15385596876, 15548778886, 15711241602, 15872985027, 16034009164, 16194314014, 16353899578, 16512765856, 16670912847, 16828340549,
  16985048959, 17141038073, 17296307884, 17450858386, 17604689570, 17757801425, 17910193940, 18061867101, 18212820892, 18363055298,
  18512570301, 18661365882, 18809442022, 18956798700, 19103435896, 19249353588, 19394551754, 19539030372, 19682789420, 19825828875,
  19968148715, 20109748917, 20250629460, 20390790321, 20530231479, 20668952912, 20806954600, 20944236523, 21080798662, 21216640998,
  21351763514, 21486166192, 21619849016, 21752811972, 21885055045, 22016578222, 22147381492, 22277464843, 22406828267, 22535471755,
  22663395300, 22790598896, 22917082539, 23042846225, 23167889954, 23292213724, 23415817537, 23538701396, 23660865304, 23782309267,
  23903033292, 24023037388, 24142321565, 24260885835, 24378730211, 24495854707, 24612259340, 24727944127, 24842909088, 24957154243,
  25070679613, 25183485223, 25295571096, 25406937259, 25517583738, 25627510562, 25736717760, 25845205363, 25952973402, 26060021910,
  26166350921, 26271960469, 26376850589, 26481021318, 26584472692, 26687204749, 26789217526, 26890511063, 26991085398, 27090940571,
  27190076622, 27288493590, 27386191515, 27483170437, 27579430396, 27674971432, 27769793584, 27863896890, 27957281390, 28049947121,
  28141894120, 28233122423, 28323632066, 28413423083, 28502495506, 28590849367, 28678484696, 28765401522, 28851599871, 28937079767,
  29021841233, 29105884289, 29189208953, 29271815240, 29353703162, 29434872728, 29515323944, 29595056813, 29674071334, 29752367502,
  29829945308, 29906804738, 29982945775, 30058368396, 30133072573, 30207058274, 30280325459, 30352874084, 30424704097, 30495815441,
  30566208051, 30635881855, 30704836773, 30773072717, 30840589589, 30907387283, 30973465684, 31038824665, 31103464089, 31167383806,
  31230583656, 31293063464, 31354823041, 31415862183, 31476180670, 31535778264, 31594654744, 31652809908, 31710243572, 31766955568,
  31822945742, 31878213959, 31932760102, 31986584066, 32039685760, 32092065108, 32143722047, 32194656530, 32244868521, 32294357997,
  32343124949, 32391169379, 32438491301, 32485090739, 32530967730, 32576122320, 32620554566, 32664264535, 32707252302, 32749517952,
  32791061579, 32831883285, 32871983180, 32911361382, 32950018015, 32987953211, 33025167108, 33061659851, 33097431590, 33132482482,
  33166812687, 33200422371, 33233311704, 33265480860, 33296930018, 33327659358, 33357669071, 33386959358, 33415530423, 33443382471,
  33470515707, 33496930337, 33522626567, 33547604603, 33571864651, 33595406920, 33618231617, 33640338949, 33661729120, 33682402330,
  33702358777, 33721598655, 33740122156, 33757929467, 33775020772, 33791396248, 33807056069, 33822000403, 33836229411, 33849743251,
  33862542072, 33874626020, 33885995234, 33896649845, 33906589976, 33915815740, 33924327242, 33932124576, 33939207828, 33945577072,
  33951232371, 33956173776, 33960401327, 33963915052, 33966714965, 33968801067, 33970173346, 33970831776, 33970776315, 33970006904,
  33968523470, 33966325921, 33963414148, 33959788024, 33955447403, 33950392120, 33944621988, 33938136800, 33930936327, 33923020317,
  33914388495, 33905040561, 33894976189, 33884195028, 33872696697, 33860480788, 33847546864, 33833894456, 33819523065, 33804432156,
  33788621160, 33772089471, 33754836444, 33736861395, 33718163596, 33698742277, 33678596620, 33657725760, 33636128781, 33613804711,
  33590752522, 33566971124, 33542459364, 33517216019, 33491239794, 33464529314, 33437083119, 33408899659, 33379977282, 33350314227,
  33319908613, 33288758422, 33256861486, 33224215460, 33190817789, 33156670597, 33121776051, 33086136199, 33049752927, 33012628168,
  32974763819, 32936162458, 32896825303, 32856754181, 32815950881, 32774417155, 32732154718, 32689165247, 32645450382, 32601011726,
  32555850799, 32509969129, 32463368206, 32416049482, 32368014372, 32319264253, 32269800416, 32219624161, 32168736752, 32117139412,
  32064833327, 32011819594, 31958099321, 31903673577, 31848543392, 31792709757, 31736173621, 31678935896, 31620997452, 31562359065,
  31503021525, 31442985581, 31382251940, 31320821268, 31258694188, 31195871958, 31132356351, 31068147731, 31003246535, 30937653038,
  30871367473, 30804390145, 30736721195, 30668360718, 30599309494, 30529567519, 30459134741, 30388011061, 30316196329, 30243690348,
  30170492871, 30096603730, 30022022575, 29946749003, 29870782557, 29794122865, 29716769362, 29638721425, 29559978519, 29480539907,
  29400405235, 29319573791, 29238044652, 29155816833, 29072889284, 28989260891, 28904930633, 28819897261, 28734159455, 28647715824,
  28560564904, 28472705330, 28384135486, 28294853676, 28204858125, 28114147237, 28022719205, 27930571734, 27837702857, 27744110418,
  27649791994, 27554745379, 27458967920, 27362457258, 27265210480, 27167224858, 27068497463, 26969025230, 26868804993, 26767833426,
  26666107030, 26563622190, 26460375136, 26356361938, 26251578514, 26146020566, 26039683797, 25932563517, 25824654828, 25715952611,
  25606451512, 25496145924, 25385029978, 25273097514, 25160342070, 25046756855, 24932334811, 24817068382, 24700949594, 24583970018,
  24466120726, 24347392237, 24227774464, 24107256637, 23985827259, 23863473912, 23740183190, 23615940542, 23490730071, 23364534291,
  23237333761, 23109106637, 22979828008, 22849468178, 22718632699, 22587329495, 22455545185, 22323260786, 22190484239, 22057212663,
  21923536754, 21789282212, 21654529322, 21519275072, 21383516410, 21247250241, 21110473426, 20973182784, 20835375088, 20697041163,
  20558183597, 20418799022, 20278884020, 20138435124, 19997448815, 19855915330, 19713837242, 19571210870, 19428032488, 19284298288,
  19139997948, 18995134027, 18849702561, 18703699494, 18557120718, 18409962058, 18262219270, 18113888039, 17964957050, 17815428776,
  17665298679, 17514562140, 17363214460, 17211250856, 17058754235, 16905792976, 16752185739, 16597942137, 16443041891, 16287479501,
  16131264754, 15974376562, 15816809131, 15658651578, 15499802711, 15340256349, 15180006216, 15019045875, 14857368769, 14694968222,
  14531854531, 14368003534, 14203408109, 14038060939, 13871972580, 13705117352, 13537487464, 13369093625, 13199908897, 13029982473,
  12859267494, 12687735704, 12515378098, 12342185399, 12168148109, 11993277339, 11817542178, 11640932345, 11463437298, 11285046158,
  11105770235, 10925575516, 10744450145, 10562381933, 10379392622, 10195453061, 10010497868, 9824567592, 9637635759, 9449665255,
  9260681939, 9070625651, 8879531816, 8687326037, 8494029516, 8299613461, 8104057049, 7907344371, 7709451153, 7510351917,
  7310027767, 7108455068, 6905609320, 6701466799, 6495995194, 6289190469, 6080997293, 5871383837, 5660316543, 5447759677,
  5233675044, 5018022864, 4800759583, 4581839774, 4361214100, 4138841113, 3914648951, 3688575814, 3460554674, 3230512010,
  2998367132, 2764031614, 2527406895, 2288387415, 2046842079, 1802629923, 1555588843, 1305529254, 1052228636, 795415327,
  534757550, 269834838, 0]

private def c169_out : List Nat :=
[0, 199193843, 397751619, 595673038, 792957810, 989605646, 1185616258, 1380989359, 1575724664, 1769821889,
  1963280751, 2156100968, 2348282259, 2539824345, 2730726947, 2920989789, 3110612595, 3299595091, 3487937005, 3675638064,
  3862697998, 4049116539, 4234893419, 4420028372, 4604521134, 4788371441, 4971579031, 5154143645, 5336065023, 5517342907,
  5697977042, 5877967172, 6057313045, 6236014408, 6414071011, 6591482604, 6768248939, 6944369770, 7119844851, 7294673939,
  7468856790, 7642393163, 7815282817, 7987525514, 8159121015, 8330069084, 8500369485, 8670021983, 8839026345, 9007382338,
  9175089731, 9342148293, 9508557795, 9674318008, 9839428704, 10003889656, 10167700638, 10330861424, 10493371790, 10655231511,
  10816440364, 10976998125, 11136904572, 11296159483, 11454762636, 11612713809, 11770012781, 11926659331, 12082653238, 12237994281,
  12392682239, 12546716891, 12700098016, 12852825392, 13004898798, 13156318011, 13307082808, 13457192966, 13606648261, 13755448468,
  13903593361, 14051082714, 14197916299, 14344093887, 14489615247, 14634480148, 14778688356, 14922239636, 15065133751, 15207370462,
  15348949527, 15489870703, 15630133744, 15769738401, 15908684423, 16046971555, 16184599538, 16321568111, 16457877009, 16593525962,
  16728514696, 16862842933, 16996510389, 17129516776, 17261861799, 17393545157, 17524566542, 17654925640, 17784622127, 17913655694,
  18042026047, 18169732907, 18296776009, 18423155100, 18548869938, 18673920295, 18798305953, 18922026706, 19045082361, 19167472734,
  19289197653, 19410256957, 19530650495, 19650378127, 19769439723, 19887835162, 20005564335, 20122627140, 20239023487, 20354753294,
  20469816487, 20584213003, 20697942786, 20811005791, 20923401981, 21035131327, 21146193807, 21256589408, 21366318125, 21475379959,
  21583774919, 21691503021, 21798564288, 21904958750, 22010686443, 22115747410, 22220141699, 22323869366, 22426930472, 22529325084,
  22631053275, 22732115124, 22832510713, 22932240130, 23031303472, 23129700837, 23227432328, 23324498052, 23420898121, 23516632652,
  23611701764, 23706105581, 23799844230, 23892917843, 23985326554, 24077070500, 24168149823, 24258564665, 24348315174, 24437401497,
  24525823786, 24613582194, 24700676877, 24787107992, 24872875698, 24957980155, 25042421526, 25126199973, 25209315661, 25291768755,
  25373559422, 25454687828, 25535154139, 25614958524, 25694101149, 25772582181, 25850401788, 25927560136, 26004057395, 26079893738,
  26155069338, 26229584366, 26303438991, 26376633381, 26449167701, 26521042114, 26592256781, 26662811863, 26732707517, 26801943899,
  26870521160, 26938439448, 27005698906, 27072299675, 27138241891, 27203525686, 27268151188, 27332118519, 27395427798, 27458079137,
  27520072644, 27581408422, 27642086568, 27702107174, 27761470327, 27820176107, 27878224588, 27935615835, 27992349908, 28048426859,
  28103846732, 28158609563, 28212715379, 28266164199, 28318956034, 28371090885, 28422568744, 28473389592, 28523553402, 28573060136,
  28621909745, 28670102169, 28717637336, 28764515163, 28810735554, 28856298400, 28901203580, 28945450958, 28989040385, 29031971698,
  29074244718, 29115859251, 29156815088, 29197112001, 29236749747, 29275728064, 29314046671, 29351705270, 29388703542, 29425041147,
  29460717725, 29495732893, 29530086245, 29563777350, 29596805753, 29629170972, 29660872496, 29691909788, 29722282279, 29751989368,
  29781030423, 29809404774, 29837111717, 29864150506, 29890520355, 29916220434, 29941249865, 29965607720, 29989293017, 30012304717,
  30034641715, 30056302839, 30077286840, 30097592383, 30117218039, 30136162268, 30154423398, 30172003167, 30188903655, 30205127092,
  30220675136, 30235549424, 30249751548, 30263283104, 30276145668, 30288340797, 30299870025, 30310734841, 30320936740, 30330477195,
  30339357661, 30347579570, 30355144309, 30362053216, 30368307663, 30373909057, 30378858673, 30383157740, 30386807576, 30389809451,
  30392164643, 30393874550, 30394940350, 30395363172, 30395144153, 30394284468, 30392785212, 30390647459, 30387872263, 30384460656,
  30380413649, 30375732263, 30370417498, 30364470301, 30357891599, 30350682327, 30342843401, 30334375776, 30325280324, 30315557799,
  30305208997, 30294234693, 30282636193, 30270413765, 30257568149, 30244100065, 30230010209, 30215299255, 30199967854, 30184016635,
  30167446204, 30150257109, 30132449909, 30114025142, 30094983321, 30075324936, 30055050452, 30034160275, 30012654824, 29990534492,
  29967799649, 29944450640, 29920487747, 29895911265, 29870721463, 29844918586, 29818502853, 29791474456, 29763833561, 29735580308,
  29706714769, 29677237030, 29647147149, 29616445158, 29585131059, 29553204827, 29520666928, 29487518228, 29453758516, 29419387640,
  29384405327, 29348811274, 29312605238, 29275786852, 29238355717, 29200311964, 29161655124, 29122384694, 29082500137, 29042000882,
  29000886321, 28959155811, 28916808773, 28873844489, 28830262203, 28786061120, 28741240512, 28695799503, 28649737177, 28603052686,
  28555745027, 28507813496, 28459257114, 28410074741, 28360265190, 28309827227, 28258759568, 28207061003, 28154730146, 28101765559,
  28048165748, 27993929166, 27939054340, 27883539605, 27827383236, 27770583445, 27713138584, 27655046842, 27596306032, 27536914219,
  27476869323, 27416169056, 27354811298, 27292793584, 27230113674, 27166768900, 27102756736, 27038074500, 26972719402, 26906688574,
  26839979022, 26772587619, 26704511144, 26635746254, 26566289482, 26496137240, 26425285770, 26353731312, 26281469801, 26208497007,
  26134808526, 26060399768, 25985265944, 25909402057, 25832802882, 25755462955, 25677376552, 25598537737, 25518940182, 25438577231,
  25357441870, 25275526689, 25192823844, 25109325012, 25025021334, 24939903377, 24853960985, 24767183225, 24679558264, 24591073212,
  24501713930, 24411464741, 24320308079, 24228223949, 24135188266, 24041763042, 23948008116, 23853950733, 23759496473, 23664643533,
  23569385824, 23473725772, 23377661517, 23281191178, 23184312855, 23087020241, 22989315787, 22891197533, 22792663496, 22693711675,
  22594335525, 22494528415, 22394297389, 22293649573, 22192564355, 22091034877, 21989077687, 21886685892, 21783862032, 21680627797,
  21576947411, 21472813730, 21368229245, 21263201385, 21157717944, 21051776492, 20945374560, 20838509671, 20731179306, 20623386018,
  20515127259, 20406395275, 20297187410, 20187506252, 20077349112, 19966723911, 19855617266, 19744010190, 19631910623, 19519315681,
  19406316056, 19292737445, 19178660131, 19064081100, 18948997295, 18833405619, 18717302930, 18600686043, 18483551728, 18365890808,
  18247705866, 18128993531, 18009750382, 17889972949, 17769657708, 17648794894, 17527387075, 17405430566, 17282921638, 17159856479,
  17036224762, 16912029043, 16787265353, 16661929633, 16536017770, 16409525584, 16282448828, 16154783181, 16026517323, 15897653723,
  15768187838, 15638115044, 15507430636, 15376129828, 15244295520, 15111996085, 14979050178, 14845467406, 14711227485, 14576324908,
  14440769456, 14304540035, 14167630845, 14030130996, 13891939289, 13753049536, 13613455454, 13473150598, 13332128405, 13190382189,
  13047922241, 12904724389, 12760781504, 12616086261, 12470649206, 12324444649, 12177464791, 12029720331, 11881184321, 11731905943,
  11581838328, 11430953209, 11279241570, 11126694121, 10973301354, 10819074366, 10663982232, 10508014658, 10351161090, 10193410632,
  10034774581, 9875218907, 9714731738, 9553300869, 9390948024, 9227644034, 9063323498, 8898026944, 8731727878, 8564389165,
  8396036640, 8226610120, 8056145004, 7884566870, 7711896892, 7538106249, 7363174088, 7187084467, 7009813078, 6831334408,
  6651629521, 6470674742, 6288445528, 6104918109, 5920060124, 5733867484, 5546284801, 5357280185, 5166820012, 4974868476,
  4781387305, 4586336634, 4389672815, 4191350320, 3991319697, 3789539374, 3585937348, 3380451661, 3173015106, 2963553957,
  2751987288, 2538226398, 2322172401, 2103719345, 1882735659, 1659079780, 1432588838, 1203072225, 970305987, 734016316,
  493867851, 249432964, 0]

private def c170_out : List Nat :=
[0, 185269318, 369936654, 554001989, 737465305, 920326586, 1102585815, 1284242977, 1465298057, 1645751043,
  1825601921, 2004850680, 2183497309, 2361541798, 2538984138, 2715824320, 2892062337, 3067698182, 3242731849, 3417163332,
  3590992627, 3764219730, 3936844638, 4108867348, 4280287859, 4451106169, 4621322278, 4790936186, 4959947893, 5128357401,
  5296164711, 5463369826, 5629972748, 5795973480, 5961372025, 6126168387, 6290362570, 6453954578, 6616944415, 6779332086,
  6941117596, 7102300950, 7262882152, 7422861208, 7582238122, 7741012900, 7899185546, 8056756065, 8213724461, 8370090738,
  8525854901, 8681016952, 8835576896, 8989534734, 9142890469, 9295644103, 9447795636, 9599345069, 9750292401, 9900637631,
  10050380757, 10199521775, 10348060682, 10495997472, 10643332139, 10790064675, 10936195072, 11081723319, 11226649404, 11370973314,
  11514695035, 11657814549, 11800331838, 11942246882, 12083559658, 12224270142, 12364378307, 12503884125, 12642787564, 12781088590,
  12918787166, 13055883253, 13192376809, 13328267788, 13463556142, 13598241820, 13732324766, 13865804921, 13998682223, 14130956605,
  14262627996, 14393696321, 14524161501, 14654023451, 14783282081, 14911937298, 15039989000, 15167437082, 15294281432, 15420521931,
  15546158454, 15671190869, 15795619035, 15919442804, 16042662019, 16165276513, 16287286129, 16408690719, 16529490146, 16649684286,
  16769273023, 16888256250, 17006633867, 17124405784, 17241571917, 17358132192, 17474086541, 17589434905, 17704177231, 17818313473,
  17931843594, 18044767562, 18157085353, 18268796949, 18379902339, 18490401517, 18600294485, 18709581249, 18818261821, 18926336220,
  19033804471, 19140666604, 19246922655, 19352572665, 19457616680, 19562054750, 19665886931, 19769113283, 19871733870, 19973748760,
  20075158026, 20175961744, 20276159995, 20375752863, 20474740435, 20573122803, 20670900061, 20768072307, 20864639643, 20960602172,
  21055960001, 21150713238, 21244861998, 21338406396, 21431346547, 21523682571, 21615414588, 21706542720, 21797067092, 21886987830,
  21976305061, 22065018914, 22153129519, 22240637007, 22327541510, 22413843160, 22499542091, 22584638437, 22669132332, 22753023911,
  22836313308, 22919000658, 23001086096, 23082569755, 23163451769, 23243732271, 23323411394, 23402489269, 23480966027, 23558841798,
  23636116709, 23712790887, 23788864458, 23864337544, 23939210267, 24013482747, 24087155105, 24160227464, 24232699945, 24304572666,
  24375845741, 24446519282, 24516593397, 24586068190, 24654943760, 24723220208, 24790897628, 24857976110, 24924455740, 24990336599,
  25055618762, 25120302300, 25184387279, 25247873758, 25310761792, 25373051430, 25434742714, 25495835680, 25556330359, 25616226774,
  25675524942, 25734224875, 25792326578, 25849830048, 25906735274, 25963042237, 26018750911, 26073861261, 26128373243, 26182286804,
  26235601882, 26288318405, 26340436293, 26391955454, 26442875787, 26493197181, 26542919513, 26592042650, 26640566446, 26688490745,
  26735815377, 26782540161, 26828664901, 26874189390, 26919113405, 26963436711, 27007159056, 27050280175, 27092799786, 27134717593,
  27176033281, 27216746519, 27256856959, 27296364233, 27335267956, 27373567721, 27411263103, 27448353656, 27484838912, 27520718379,
  27555991544, 27590657867, 27624716783, 27658167701, 27691010002, 27723243037, 27754866128, 27785878564, 27816279602, 27846068462,
  27875244329, 27903806347, 27931753618, 27959085202, 27985800110, 28011897304, 28037375691, 28062234121, 28086471381, 28110086187,
  28133077181, 28155442921, 28177181868, 28198292375, 28218772665, 28238624163, 28257848277, 28276446757, 28294421505, 28311773855,
  28328505124, 28344616583, 28360109512, 28374985172, 28389244805, 28402889634, 28415920839, 28428339607, 28440147107, 28451344488,
  28461932882, 28471913375, 28481287008, 28490054857, 28498218034, 28505777523, 28512734261, 28519089278, 28524843558, 28529998092,
  28534553994, 28538512162, 28541873445, 28544638702, 28546808831, 28548384653, 28549366970, 28549756564, 28549554199, 28548760618,
  28547376577, 28545402810, 28542840003, 28539688821, 28535949942, 28531624022, 28526711762, 28521213778, 28515130572, 28508462690,
  28501210657, 28493375529, 28484957330, 28475956556, 28466373682, 28456209164, 28445463436, 28434136910, 28422229978, 28409743011,
  28396676323, 28383030242, 28368805073, 28354001101, 28338618587, 28322657771, 28306118834, 28289001971, 28271307353, 28253035130,
  28234185427, 28214758308, 28194753853, 28174172116, 28153013129, 28131276898, 28108963405, 28086072606, 28062604434, 28038558754,
  28013935448, 27988734370, 27962955349, 27936598187, 27909662659, 27882149028, 27854057959, 27825389047, 27796141944, 27766316185,
  27735911276, 27704926784, 27673362154, 27641216799, 27608490661, 27575183087, 27541293390, 27506820852, 27471764721, 27436124209,
  27399898495, 27363086823, 27325688300, 27287701994, 27249126938, 27209962231, 27170206828, 27129859642, 27088919656, 27047385702,
  27005256907, 26962532127, 26919210059, 26875289354, 26830768618, 26785646407, 26739921353, 26693591912, 26646656491, 26599113442,
  26550961063, 26502197729, 26452821625, 26402830876, 26352223546, 26300997839, 26249151797, 26196683090, 26143589639, 26089869222,
  26035519411, 25980537945, 25924922223, 25868669865, 25811778070, 25754244176, 25696065368, 25637238725, 25577761249, 25517629817,
  25456841174, 25395391973, 25333278747, 25270497906, 25207045740, 25142918372, 25078111922, 25012622208, 24946444885, 24879575436,
  24812009159, 24743741156, 24674766322, 24605079326, 24534674599, 24463546317, 24391688442, 24319094551, 24245757893, 24171671361,
  24096827457, 24021218251, 23944835338, 23867669779, 23789712067, 23710951975, 23631378504, 23550979762, 23469742805, 23387653449,
  23304695982, 23220852811, 23136103932, 23050425272, 22964358812, 22877902811, 22791117107, 22704028947, 22616543910, 22528660193,
  22440371707, 22351680877, 22262585844, 22173084728, 22083175628, 21992852237, 21902117006, 21810967975, 21719403161, 21627420563,
  21535013636, 21442175749, 21348913946, 21255235353, 21161119358, 21066559103, 20971571136, 20876148564, 20780293927, 20684028915,
  20587317752, 20490153294, 20392538032, 20294479395, 20195965177, 20096992948, 19997560239, 19897664573, 19797303431, 19696479366,
  19595189830, 19493427069, 19391188427, 19288476492, 19185288575, 19081632597, 18977495175, 18872857322, 18767726978, 18662101259,
  18556070857, 18449461469, 18342353378, 18234743570, 18126628988, 18018006535, 17908873069, 17799225405, 17689060313, 17578368616,
  17467152897, 17355409785, 17243135859, 17130327649, 17016981631, 16903088040, 16788649444, 16673662158, 16558122453, 16442026517,
  16325364023, 16208137527, 16090343060, 15971976563, 15853033923, 15733510960, 15613403427, 15492707002, 15371410367, 15249515990,
  15127019328, 15003915757, 14880200572, 14755868987, 14631003902, 14505673690, 14379697006, 14253083457, 14125812759, 13997879405,
  13869293176, 13740032978, 13610093011, 13479562385, 13348339901, 13216419371, 13083794511, 12950458878, 12816405907, 12681628914,
  12546138188, 12409909559, 12272935897, 12135209877, 11996742045, 11857506711, 11717496076, 11576720839, 11435154052, 11292844897,
  11149746505, 11005830609, 10861088193, 10715509967, 10569086422, 10421828657, 10273705746, 10124707395, 9974823049, 9824041814,
  9672374986, 9519788535, 9366270589, 9211808943, 9056425321, 8900090554, 8742739241, 8584411910, 8425082067, 8264712577,
  8103329275, 7940871978, 7777376085, 7612767174, 7447066419, 7280244999, 7112282061, 6943161663, 6772859497, 6601350050,
  6428614386, 6254628830, 6079368839, 5902810643, 5724921881, 5545698464, 5365085004, 5183049611, 4999558661, 4814576348,
  4628064400, 4439982952, 4250288356, 4058935084, 3865873684, 3671062584, 3474429781, 3275913317, 3075445985, 2872954059,
  2668356613, 2461564946, 2252480172, 2040996339, 1826981875, 1610295219, 1390773500, 1168226110, 942429095, 713108647,
  479929405, 242463741, 0]

private def c171_out : List Nat :=
[0, 184534294, 368469472, 551805518, 734542418, 916680158, 1098218724, 1279158105, 1459498290, 1639239267,
  1818381028, 1996923563, 2174866864, 2352210924, 2528955737, 2705101296, 2880647597, 3055594635, 3229942407, 3403690909,
  3576840140, 3749390098, 3921340782, 4092692192, 4263444328, 4433597191, 4603150782, 4772105103, 4940460157, 5108215947,
  5275372476, 5441929748, 5607887767, 5773246537, 5938006063, 6102166350, 6265727403, 6428689227, 6591051828, 6752815212,
  6913979384, 7074544350, 7234510115, 7393876686, 7552644067, 7710812265, 7868381284, 8025351130, 8181721807, 8337493319,
  8492665671, 8647238866, 8801212907, 8954587797, 9107363537, 9259540129, 9411117574, 9562095871, 9712475018, 9862255014,
  10011435856, 10160017540, 10308000060, 10455383411, 10602167584, 10748352571, 10893938361, 11038924943, 11183312303, 11327100425,
  11470289293, 11612878889, 11754869191, 11896260177, 12037051823, 12177244101, 12316836982, 12455830434, 12594224423, 12732018912,
  12869213861, 13005809227, 13141804965, 13277201026, 13411997357, 13546193903, 13679790604, 13812787397, 13945184215, 14076980986,
  14208177635, 14338774081, 14468770240, 14598166021, 14726961329, 14855156064, 14982750118, 15109743379, 15236135728, 15361927038,
  15487117177, 15611706004, 15735693369, 15859079115, 15981863075, 16104045091, 16225625014, 16346602706, 16466978042, 16586750904,
  16705921184, 16824488781, 16942453602, 17059815562, 17176574585, 17292730601, 17408283548, 17523233371, 17637580022, 17751323461,
  17864463654, 17977000574, 18088934200, 18200264517, 18310991518, 18421115200, 18530635567, 18639552628, 18747866397, 18855576896,
  18962684152, 19069188197, 19175089068, 19280386806, 19385081459, 19489173078, 19592661719, 19695547441, 19797830309, 19899510391,
  20000587758, 20101062487, 20200934657, 20300204352, 20398871657, 20496936663, 20594399463, 20691260153, 20787518832, 20883175601,
  20978230564, 21072683831, 21166535510, 21259785713, 21352434553, 21444482145, 21535928607, 21626774057, 21717018616, 21806662406,
  21895705550, 21984148172, 22071990397, 22159232352, 22245874164, 22331915961, 22417357870, 22502200021, 22586442541, 22670085560,
  22753129206, 22835573608, 22917418894, 22998665191, 23079312627, 23159361328, 23238811420, 23317663027, 23395916273, 23473571280,
  23550628168, 23627087056, 23702948061, 23778211299, 23852876884, 23926944929, 24000415553, 24073288870, 24145564991, 24217244025,
  24288326077, 24358811249, 24428699638, 24497991339, 24566686444, 24634785042, 24702287217, 24769193049, 24835502612, 24901215976,
  24966333205, 25030854359, 25094779491, 25158108650, 25220841878, 25282979211, 25344520680, 25405466309, 25465816116, 25525570111,
  25584728301, 25643290684, 25701257251, 25758627986, 25815402865, 25871581854, 25927164913, 25982151993, 26036543035, 26090337971,
  26143536724, 26196139207, 26248145324, 26299554968, 26350368022, 26400584358, 26450203838, 26499226311, 26547651615, 26595479575,
  26642710005, 26689342704, 26735377459, 26780814044, 26825652217, 26869891723, 26913532292, 26956573637, 26999015457, 27040857434,
  27082099232, 27122740497, 27162780859, 27202219927, 27241057292, 27279292524, 27316925173, 27353954768, 27390380813, 27426202791,
  27461420159, 27496032350, 27530038769, 27563438794, 27596231773, 27628417026, 27659993839, 27690961467, 27721319128, 27751066004,
  27780201238, 27808723932, 27836633143, 27863927881, 27890607108, 27916669731, 27942114599, 27966940498, 27991146147, 28014730188,
  28037691179, 28060027584, 28081737759, 28102819929, 28123275499, 28143105855, 28162312726, 28180897988, 28198862956, 28216208926,
  28232937151, 28249048890, 28264545385, 28279427859, 28293697516, 28307355518, 28320403033, 28332841212, 28344671186, 28355894069,
  28366510930, 28376522792, 28385930715, 28394735793, 28402938993, 28410541237, 28417543538, 28423946864, 28429752190, 28434960613,
  28439573015, 28443590231, 28447013105, 28449842520, 28452079282, 28453724178, 28454777977, 28455241429, 28455115263, 28454400221,
  28453097024, 28451206344, 28448728834, 28445665157, 28442015958, 28437781925, 28432963661, 28427561657, 28421576446, 28415008542,
  28407858986, 28400127794, 28391815450, 28382922419, 28373449145, 28363396052, 28352763541, 28341551994, 28329761772, 28317393178,
  28304446531, 28290922127, 28276820240, 28262141123, 28246885007, 28231052064, 28214642479, 28197656417, 28180094017, 28161955398,
  28143240616, 28123949742, 28104082824, 28083639885, 28062620924, 28041025916, 28018854812, 27996107536, 27972783948, 27948883923,
  27924407309, 27899353929, 27873723580, 27847516031, 27820731537, 27793370752, 27765433266, 27736918727, 27707826667, 27678156587,
  27647908050, 27617080498, 27585673341, 27553686515, 27521119363, 27487971197, 27454241296, 27419928905, 27385033236, 27349553466,
  27313488837, 27276838453, 27239601383, 27201776659, 27163363378, 27124360495, 27084766923, 27044581646, 27003803494, 26962431594,
  26920464802, 26877901816, 26834741290, 26790981830, 26746621995, 26701660418, 26656095558, 26609925824, 26563149572, 26515765103,
  26467770796, 26419164839, 26369945362, 26320110433, 26269658261, 26218586892, 26166894003, 26114577521, 26061635230, 26008064709,
  25953863704, 25899029622, 25843560090, 25787452316, 25730703648, 25673311279, 25615272299, 25556583720, 25497242430, 25437245186,
  25376588653, 25315269377, 25253283781, 25190628170, 25127298681, 25063291450, 24998602311, 24933226936, 24867160827, 24800399302,
  24732937482, 24664770284, 24595892399, 24526298284, 24455982138, 24384937951, 24313159328, 24240639548, 24167371537, 24093347830,
  24018560534, 23943001283, 23866661181, 23789530765, 23711599857, 23632857512, 23553291896, 23472890129, 23391638097, 23309520168,
  23226518840, 23142614212, 23057782337, 22972564393, 22886958648, 22800963362, 22714638374, 22628010930, 22540986608, 22453563606,
  22365735836, 22277505722, 22188871405, 22099831004, 22010382620, 21920519944, 21830245428, 21739557112, 21648453013, 21556931130,
  21464984918, 21372607746, 21279806658, 21186588780, 21092933500, 20998833961, 20904306709, 20809344853, 20713950931, 20618146634,
  20521896186, 20425192443, 20328037897, 20230439975, 20132386472, 20033874958, 19934902965, 19835468015, 19735567588, 19635204238,
  19534375417, 19433073371, 19331295444, 19229044224, 19126317022, 19023121759, 18919445052, 18815267915, 18710598286, 18605433282,
  18499863595, 18393714922, 18287067547, 18179918454, 18072264588, 17964102850, 17855430099, 17746243150, 17636538774, 17526307792,
  17415552789, 17304270392, 17192457182, 17080109687, 16967224384, 16853791508, 16739813627, 16625287056, 16510208066, 16394572845,
  16278371066, 16161605285, 16044271534, 15926365752, 15807883827, 15688821579, 15569174761, 15448939052, 15328103132, 15206669471,
  15084633525, 14961990670, 14838736201, 14714865331, 14590460961, 14465591464, 14340075495, 14213922662, 14087112679, 13959640040,
  13831514526, 13702715043, 13573235791, 13443165880, 13312404111, 13180944296, 13048780152, 12915905234, 12782312979, 12647996701,
  12512966691, 12377198777, 12240685830, 12103420525, 11965413408, 11826638790, 11687088871, 11546774349, 11405668277, 11263819838,
  11121182161, 10977726981, 10833445280, 10688327769, 10542364940, 10395567890, 10247905694, 10099368059, 9949944429, 9799623909,
  9648417796, 9496292060, 9343234829, 9189233898, 9034310991, 8878436939, 8721546341, 8563679725, 8404810598, 8244901823,
  8083979237, 7921982655, 7758947477, 7594799282, 7429559242, 7263198538, 7095696315, 6927036632, 6757195181, 6586146449,
  6413871500, 6240346659, 6065547383, 5889449902, 5712021855, 5533259153, 5353106408, 5171531730, 4988501495, 4803979898,
  4617928665, 4430307932, 4241074051, 4050181494, 3857580809, 3663230425, 3467058337, 3269002588, 3068995972, 2866964761,
  2662828031, 2456497080, 2247873021, 2036849903, 1823296155, 1607070214, 1388009210, 1165922535, 940586235, 711726502,
  479007975, 242003026, 0]

private def c172_m0 : List Nat :=
[0, 182187817, 363783660, 544787544, 725199485, 905019499, 1084247603, 1262883814, 1440928151, 1618380632,
  1795241277, 1971510104, 2147187134, 2322272388, 2496765887, 2670667652, 2843977705, 3016696069, 3188822766, 3360357820,
  3531301254, 3701653092, 3871413358, 4040582076, 4209159271, 4377144968, 4544539191, 4711341966, 4877553319, 5043173274,
  5208201857, 5372639093, 5536485008, 5699739626, 5862402973, 6024475074, 6185955954, 6346845637, 6507144148, 6666851511,
  6825967749, 6984492886, 7142426945, 7299769948, 7456521917, 7612682873, 7768252837, 7923231829, 8077619867, 8231416971,
  8384623158, 8537238444, 8689262846, 8840696378, 8991539053, 9141790884, 9291451882, 9440522057, 9589001418, 9736889971,
  9884187723, 10030894677, 10177010836, 10322536200, 10467470768, 10611814537, 10755567502, 10898729656, 11041300990, 11183281492,
  11324671148, 11465469941, 11605677853, 11745294862, 11884320943, 12022756069, 12160600210, 12297853332, 12434515398, 12570586368,
  12706066198, 12840954841, 12975252245, 13108958354, 13242073108, 13374596443, 13506528290, 13637868576, 13768617222, 13898774143,
  14028339250, 14157312447, 14285693633, 14413482699, 14540679531, 14667284007, 14793295996, 14918715361, 15043541956, 15167775624,
  15291416218, 15414463600, 15536917640, 15658778216, 15780045217, 15900718543, 16020798102, 16140283809, 16259175587, 16377473367,
  16495177085, 16612286686, 16728802122, 16844723351, 16960050337, 17074783051, 17188921472, 17302465582, 17415415372, 17527770837,
  17639531978, 17750698803, 17861271323, 17971249557, 18080633527, 18189423260, 18297618790, 18405220156, 18512227401, 18618640573,
  18724459724, 18829684910, 18934316192, 19038353634, 19141797304, 19244647274, 19346903620, 19448566420, 19549635756, 19650111714,
  19749994382, 19849283852, 19947980218, 20046083577, 20143594029, 20240511676, 20336836623, 20432568975, 20527708845, 20622256342,
  20716211580, 20809574672, 20902345734, 20994524884, 21086112240, 21177107923, 21267512053, 21357324753, 21446546145, 21535176352,
  21623215499, 21710663710, 21797521110, 21883787824, 21969463978, 22054549696, 22139045103, 22222950323, 22306265481, 22388990700,
  22471126102, 22552671809, 22633627942, 22713994621, 22793771965, 22872960091, 22951559114, 23029569148, 23106990305, 23183822695,
  23260066427, 23335721606, 23410788339, 23485266735, 23559156901, 23632458940, 23705172952, 23777299033, 23848837276, 23919787769,
  23990150598, 24059925846, 24129113592, 24197713911, 24265726873, 24333152542, 24399990978, 24466242235, 24531906362, 24596983403,
  24661473396, 24725376372, 24788692358, 24851421374, 24913563432, 24975118540, 25036086698, 25096467901, 25156262136, 25215469385,
  25274089619, 25332122803, 25389568893, 25446427837, 25502699575, 25558384037, 25613481144, 25667990808, 25721912931, 25775247405,
  25827994113, 25880152926, 25931723706, 25982706303, 26033100556, 26082906292, 26132123325, 26180751457, 26228790479, 26276240165,
  26323100280, 26369370571, 26415050773, 26460140605, 26504639771, 26548547959, 26591864842, 26634590074, 26676723292, 26718264116,
  26759212147, 26799566967, 26839328137, 26878495198, 26917067670, 26955045051, 26992426816, 27029212414, 27065401270, 27100992783,
  27135986324, 27170381236, 27204176832, 27237372394, 27269967171, 27301960377, 27333351190, 27364138750, 27394322154, 27423900458,
  27452872672, 27481237755, 27508994614, 27536142099, 27562678998, 27588604032, 27613915847, 27638613006, 27662693980, 27686157132,
  27709000698, 27731226046, 27752834525, 27773827466, 27794206184, 27813972333, 27833127716, 27851673577, 27869611141, 27886941592,
  27903666120, 27919785898, 27935302081, 27950215806, 27964528167, 27978240266, 27991353188, 28003867998, 28015785745, 28027107433,
  28037834022, 28047966507, 28057505919, 28066453164, 28074809101, 28082574681, 28089750810, 28096338403, 28102338495, 28107751909,
  28112579420, 28116821813, 28120479913, 28123554468, 28126046207, 28127955842, 28129284066, 28130031553, 28130198987, 28129787035,
  28128796314, 28127227422, 28125080969, 28122357546, 28119057786, 28115182240, 28110731347, 28105705588, 28100105425, 28093931846,
  28087184818, 28079864775, 28071972132, 28063507283, 28054470602, 28044862443, 28034683139, 28023933002, 28012612290, 28000721273,
  27988260200, 27975229300, 27961628779, 27947458822, 27932719557, 27917411124, 27901533643, 27885087211, 27868071901, 27850487727,
  27832334717, 27813612876, 27794322186, 27774462604, 27754034063, 27733036473, 27711469719, 27689333620, 27666628011, 27643352701,
  27619507474, 27595092088, 27570106274, 27544550246, 27518424616, 27491728936, 27464462818, 27436625758, 27408217223, 27379236740,
  27349683715, 27319557525, 27288858068, 27257584655, 27225736564, 27193313042, 27160313301, 27126736521, 27092581848, 27057848492,
  27022535527, 26986641991, 26950166886, 26913109280, 26875468097, 26837242223, 26798430612, 26759032067, 26719045684, 26678470293,
  26637304565, 26595547127, 26553196560, 26510251397, 26466710245, 26422571540, 26377833666, 26332494955, 26286553686, 26240008213,
  26192856703, 26145097263, 26096727942, 26047746924, 25998152237, 25947941538, 25897112734, 25845663589, 25793591667, 25740894693,
  25687570058, 25633615372, 25579027828, 25523804756, 25467943337, 25411440645, 25354293679, 25296499313, 25238054293, 25178955273,
  25119198788, 25058781251, 24997698957, 24935948036, 24873524615, 24810424523, 24746643426, 24682176822, 24617020025, 24551168155,
  24484616127, 24417358634, 24349390134, 24280704830, 24211296716, 24141159404, 24070286181, 23998669984, 23926303361, 23853178435,
  23779286856, 23704619750, 23629167678, 23552920491, 23475867275, 23397996234, 23319294531, 23239748103, 23159341376, 23078056916,
  22995874906, 22912771505, 22829283740, 22745409905, 22661148269, 22576497092, 22491516213, 22406232878, 22320552666, 22234473774,
  22147990113, 22061104108, 21973813900, 21886117609, 21798013334, 21709494768, 21620564362, 21531220155, 21441460166, 21351282393,
  21260680290, 21169647228, 21078190249, 20986316480, 20894005310, 20801249880, 20708066737, 20614448990, 20520399178, 20425938990,
  20331032651, 20235673017, 20139862580, 20043608767, 19946899373, 19849731968, 19752104084, 19654013243, 19555456925, 19456437685,
  19356952973, 19256995036, 19156561218, 19055654107, 18954271015, 18852419861, 18750087264, 18647254236, 18543928717, 18440107822,
  18335882245, 18231077682, 18125774416, 18019969432, 17913659675, 17806842046, 17699513404, 17591670564, 17483310297, 17374423424,
  17265012530, 17155074243, 17044605142, 16933601757, 16822060564, 16709971797, 16597338026, 16484155565, 16370420685, 16256129573,
  16141271904, 16025850233, 15909860591, 15793298919, 15676161104, 15558442966, 15440140257, 15321248657, 15201756847, 15081667295,
  14960975458, 14839676712, 14717766352, 14595239591, 14472179330, 14348653942, 14224482083, 14099673359, 13974207485, 13848078956,
  13721297552, 13593842179, 13465707036, 13336981235, 13207563575, 13077447869, 12946627834, 12815097025, 12682848879, 12549876711,
  12416190810, 12281767006, 12146598169, 12010676974, 11874013966, 11736583457, 11598377647, 11459407235, 11319645273, 11179140943,
  11037847376, 10895736305, 10752798714, 10609025313, 10464406593, 10318953652, 10172635566, 10025442040, 9877362519, 9728386109,
  9578524106, 9427742480, 9276029359, 9123372537, 8969793739, 8815263797, 8659717308, 8503194801, 8345669783, 8187105117,
  8027526640, 7866874168, 7705183100, 7542379014, 7378483084, 7213466489, 7047308376, 6879992802, 6711495461, 6541790838,
  6370859998, 6198679267, 6025224101, 5850470729, 5674386792, 5496968199, 5318159564, 5137928996, 4956242871, 4773065383,
  4588358260, 4402081636, 4214191864, 4024643416, 3833386841, 3640380566, 3445552587, 3248840948, 3050178441, 2849491340,
  2646698719, 2441711877, 2234431927, 2024752919, 1812543280, 1597661448, 1379944554, 1159201988, 935209798, 707694174,
  476319756, 240658916, 0]

private def c172_out : List Nat :=
[0, 182178871, 363765796, 544760790, 725163869, 904975050, 1084194350, 1262821787, 1440857379, 1618301144,
  1795153102, 1971413273, 2147081677, 2322158334, 2496643266, 2670536495, 2843838042, 3016547930, 3188666183, 3360192823,
  3531127874, 3701471360, 3871223305, 4040383734, 4208952672, 4376930143, 4544316173, 4711110787, 4877314010, 5042925868,
  5207946386, 5372375590, 5536213505, 5699460156, 5862115569, 6024179769, 6185652781, 6346534629, 6506825338, 6666524932,
  6825633435, 6984150871, 7142077262, 7299412631, 7456157000, 7612310391, 7767872824, 7922844319, 8077224895, 8231014571,
  8384213365, 8536821293, 8688838371, 8840264614, 8991100036, 9141344649, 9290998464, 9440061491, 9588533739, 9736415216,
  9883705926, 10030405874, 10176515063, 10322033493, 10466961163, 10611298070, 10755044209, 10898199573, 11040764153, 11182737938,
  11324120913, 11464913062, 11605114366, 11744724804, 11883744351, 12022172980, 12160010661, 12297257360, 12433913040, 12569977661,
  12705451179, 12840333547, 12974624713, 13108324622, 13241433214, 13373950424, 13505876184, 13637210420, 13767953053, 13898104000,
  14027663170, 14156630468, 14285005793, 14412789036, 14539980083, 14666578812, 14792585093, 14917998788, 15042819750, 15167047824,
  15290682862, 15413724726, 15536173287, 15658028422, 15779290021, 15899957984, 16020032218, 16139512639, 16258399170, 16376691740,
  16494390288, 16611494758, 16728005101, 16843921275, 16959243245, 17073970983, 17188104466, 17301643677, 17414588607, 17526939251,
  17638695610, 17749857691, 17860425507, 17970399075, 18079778418, 18188563563, 18296754544, 18404351400, 18511354174, 18617762914,
  18723577671, 18828798503, 18933425469, 19037458634, 19140898067, 19243743839, 19345996025, 19447654704, 19548719958, 19649191873,
  19749070537, 19848356041, 19947048480, 20045147951, 20142654554, 20239568391, 20335889566, 20431618186, 20526754361, 20621298203,
  20715249824, 20808609338, 20901376861, 20993552510, 21085136404, 21176128663, 21266529408, 21356338761, 21445556844, 21534183781,
  21622219696, 21709664714, 21796518959, 21882782557, 21968455632, 22053538309, 22138030713, 22221932969, 22305245201, 22387967531,
  22470100083, 22551642978, 22632596337, 22712960280, 22792734925, 22871920390, 22950516790, 23028524238, 23105942847, 23182772727,
  23259013986, 23334666730, 23409731065, 23484207101, 23558094944, 23631394697, 23704106460, 23776230329, 23847766397, 23918714753,
  23989075481, 24058848665, 24128034385, 24196632714, 24264643722, 24332067474, 24398904030, 24465153443, 24530815763, 24595891034,
  24660379293, 24724280572, 24787594897, 24850322288, 24912462757, 24974016312, 25034982953, 25095362675, 25155155465, 25214361304,
  25272980164, 25331012010, 25388456798, 25445314475, 25501584982, 25557268248, 25612364194, 25666872732, 25720793765, 25774127185,
  25826872873, 25879030701, 25930600531, 25981582213, 26031975586, 26081780476, 26130996698, 26179624054, 26227662333, 26275111312,
  26321970753, 26368240405, 26413920002, 26459009263, 26503507892, 26547415578, 26590731992, 26633456789, 26675589606, 26717130063,
  26758077760, 26798432279, 26838193181, 26877360008, 26915932280, 26953909494, 26991291124, 27028076620, 27064265408, 27099856885,
  27134850423, 27169245365, 27203041024, 27236236681, 27268831585, 27300824951, 27332215956, 27363003740, 27393187401, 27422765994,
  27451738528, 27480103964, 27507861208, 27535009110, 27561546457, 27587471971, 27612784297, 27637481998, 27661563545, 27685027302,
  27707871504, 27730097519, 27751706696, 27772700366, 27793079843, 27812846782, 27832002985, 27850549695, 27868488138, 27885819497,
  27902544963, 27918665708, 27934182887, 27949097637, 27963411052, 27977124234, 27990238267, 28002754216, 28014673130, 28025996013,
  28036723825, 28046857561, 28056398251, 28065346801, 28073704070, 28081471009, 28088648524, 28095237530, 28101239062, 28106653942,
  28111482945, 28115726856, 28119386499, 28122462623, 28124955957, 28126867213, 28128197083, 28128946240, 28129115370, 28128705139,
  28127716163, 28126149041, 28124004383, 28121282778, 28117984860, 28114111181, 28109662178, 28104638333, 28099040108, 28092868490,
  28086123446, 28078805410, 28070914797, 28062452002, 28053417398, 28043811338, 28033634156, 28022886163, 28011567617, 27999678788,
  27987219925, 27974191257, 27960592990, 27946425309, 27931688340, 27916382225, 27900507083, 27884063011, 27867050082, 27849468310,
  27831317723, 27812598326, 27793310100, 27773453002, 27753026966, 27732031901, 27710467692, 27688334158, 27665631133, 27642358427,
  27618515824, 27594103081, 27569119929, 27543566583, 27517443654, 27490750694, 27463487315, 27435653013, 27407247254, 27378269565,
  27348719353, 27318595994, 27287899387, 27256628842, 27224783637, 27192363018, 27159366199, 27125792359, 27091640643, 27056910261,
  27021600288, 26985709761, 26949237682, 26912183119, 26874544997, 26836322200, 26797513683, 26758118249, 26718134994, 26677562747,
  26636400179, 26594645917, 26552298542, 26509356588, 26465818661, 26421683197, 26376948579, 26331613140, 26285675159, 26239132990,
  26191984799, 26144228694, 26095862723, 26046885071, 25997293764, 25947086460, 25896261066, 25844815347, 25792746864, 25740053345,
  25686732179, 25632780977, 25578196931, 25522977372, 25467119480, 25410620329, 25353476918, 25295686121, 25237244684, 25178149260,
  25118396385, 25057982472, 24996903816, 24935156546, 24872736790, 24809640376, 24745862971, 24681400071, 24616246992, 24550398853,
  24483850570, 24416596834, 24348632104, 24279950582, 24210546263, 24140412759, 24069543357, 23997930993, 23925568216, 23852447147,
  23778559438, 23703896215, 23628448037, 23552204756, 23475155459, 23397288348, 23318590587, 23239048113, 23158645351, 23077364869,
  22995186848, 22912087448, 22828603683, 22744733848, 22660476213, 22575829037, 22490852158, 22405572823, 22319896611, 22233821719,
  22147342058, 22060460053, 21973173845, 21885481554, 21797381279, 21708866713, 21619940307, 21530600101, 21440844112, 21350670339,
  21260072237, 21169043175, 21077590197, 20985720429, 20893413259, 20800661829, 20707482687, 20613868940, 20519823128, 20425366941,
  20330464603, 20235108970, 20139302533, 20043052721, 19946347328, 19849183924, 19751560040, 19653473199, 19554920882, 19455905642,
  19356424931, 19256470995, 19156041178, 19055138068, 18953758976, 18851911822, 18749583225, 18646754197, 18543432678, 18439615784,
  18335394207, 18230593644, 18125294378, 18019493395, 17913187638, 17806374010, 17699049369, 17591210530, 17482854263, 17373971391,
  17264564497, 17154630210, 17044165109, 16933165724, 16821628531, 16709543765, 16596913994, 16483735533, 16370004653, 16255717542,
  16140863873, 16025446202, 15909460560, 15792902888, 15675769073, 15558054935, 15439756227, 15320868627, 15201380817, 15081295265,
  14960607428, 14839312682, 14717406322, 14594883562, 14471827302, 14348305915, 14224138056, 14099333332, 13973871459, 13847746930,
  13720969526, 13593518153, 13465387011, 13336665210, 13207251551, 13077139846, 12946323811, 12814797003, 12682552857, 12549584689,
  12415902788, 12281482984, 12146318147, 12010400952, 11873741945, 11736315436, 11598113626, 11459147214, 11319389252, 11178888922,
  11037599355, 10895492284, 10752558693, 10608789292, 10464174572, 10318725632, 10172411546, 10025222020, 9877146499, 9728174089,
  9578316086, 9427538460, 9275829339, 9123176518, 8969601721, 8815075779, 8659533291, 8503014785, 8345493767, 8186933102,
  8027358625, 7866710153, 7705023085, 7542222999, 7378331069, 7213318474, 7047164361, 6879852788, 6711359447, 6541658825,
  6370731986, 6198555255, 6025104089, 5850354718, 5674274781, 5496860189, 5318055554, 5137828986, 4956146861, 4772973373,
  4588270250, 4401997627, 4214111856, 4024567409, 3833314834, 3640312559, 3445488581, 3248780942, 3050122435, 2849439334,
  2646650713, 2441667871, 2234391922, 2024716914, 1812511275, 1597633444, 1379920550, 1159181985, 935193795, 707682172,
  476311755, 240654916, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 612 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 482 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 102981216 103779520 1000000 tailC_130_1024 482 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 333961596387 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    333961596387 * 798304 ^ 120 ≤ 1 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 612, (runPrimalTours 612 130 1024 120 (gsInitList180 612)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 612) (b := 130) (epsP := 1024) (s_sub_b := 482) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 102981216) (bp := 103779520) (p := 798304) (q := 1000000)
    (D := 1000000000) (A := 333961596387) (B := 1) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 612 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 443) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 612 170 44000 6 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 442) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 612 171 44000 1 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 441) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 612 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 440) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 612 172 44000 5 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 440) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 612 172 44000 19 c171_out = c172_out := by
  have ha0 : runPrimalTours 612 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 612 172 44000 19 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 612 172 44000 t c171_out) (show (19 : Nat) = 14 + 5 from rfl)).trans
      ((runPrimalTours_add 612 172 44000 14 5 c171_out).trans
        ((congrArg (runPrimalTours 612 172 44000 5) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 612 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 612 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 182177892 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 612 W14_D_FIN W14_EPS_172 (runCone 612 w14OuterCone c172_out) = 182177892 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 182177892 D24 (2279981 * 2279981) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 612 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 612 612 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 612 612 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 612, (gsSchedUQ24_180 612 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 612 w14OuterStages = (runPrimalTours 612 172 W14_EPS_172 19 (runPrimalTours 612 171 W14_EPS_172 1 (runPrimalTours 612 170 W14_EPS_172 6 (runPrimalTours 612 169 W14_EPS_172 3 (runPrimalTours 612 130 W14_EPS_PRE 120 (gsInitList180 612)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 612 w14OuterStages = (runPrimalTours 612 172 44000 19 (runPrimalTours 612 171 44000 1 (runPrimalTours 612 170 44000 6 (runPrimalTours 612 169 44000 3 (runPrimalTours 612 130 1024 120 (gsInitList180 612)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 612, (runPrimalTours 612 169 44000 3 (runPrimalTours 612 130 1024 120 (gsInitList180 612))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 612, (runPrimalTours 612 170 44000 6 (runPrimalTours 612 169 44000 3 (runPrimalTours 612 130 1024 120 (gsInitList180 612)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h1 r hr
  have h3 : ∀ r ≤ 612, (runPrimalTours 612 171 44000 1 (runPrimalTours 612 170 44000 6 (runPrimalTours 612 169 44000 3 (runPrimalTours 612 130 1024 120 (gsInitList180 612))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 19 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 612 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 612) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 612) (le_refl 612)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 612) (le_refl 612)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 182177892 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 612 W14_D_FIN W14_EPS_172
            (runCone 612 w14OuterCone (gsSchedUQ24_180 612 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 612 W14_D_FIN W14_EPS_172 (runCone 612 w14OuterCone c172_out) := hmono_n
      _ = 182177892 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((182177892 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2279981 * 2279981 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
