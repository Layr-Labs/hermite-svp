import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 964` Hermite Multiplier (`gamma = 51880191 / 10000 = 5188.019100`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 170x20 -> 171x7` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `287028209` (`gamma_exact = 5188.019058 <= 5188.019100`).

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
def W14_GAMMA_NUM : Nat := 51880191
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 170 20 W14_EPS_172
  , .primal 171 7 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨685, 172, W14_EPS_172⟩
  , ⟨514, 172, W14_EPS_172⟩
  , ⟨343, 172, W14_EPS_172⟩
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
[0, 2432430144, 4859808512, 7282135104, 9699409920, 12111632960, 14518804224, 16920923712, 19317991424, 21710007360,
  24096971520, 26478883904, 28855744512, 31227553344, 33594310400, 35956015680, 38312669184, 40664270912, 43010820864, 45352319040,
  47688765440, 50020160064, 52346502912, 54667793984, 56984033280, 59295220800, 61601356544, 63902440512, 66198472704, 68489453120,
  70775381760, 73056258624, 75332083712, 77602857024, 79868578560, 82129248320, 84384866304, 86635432512, 88880946944, 91121409600,
  93356820480, 95587179584, 97812486912, 100032742464, 102247946240, 104458098240, 106663198464, 108863246912, 111058243584, 113248188480,
  115433081600, 117612922944, 119787712512, 121957450304, 124122136320, 126281770560, 128436353024, 130585883712, 132730362624, 134869789760,
  137004165120, 139133488704, 141257760512, 143376980544, 145491148800, 147600265280, 149704329984, 151803342912, 153897304064, 155986213440,
  158070071040, 160148876864, 162222630912, 164291333184, 166354983680, 168413582400, 170467129344, 172515624512, 174559067904, 176597459520,
  178630799360, 180659087424, 182682323712, 184700508224, 186713640960, 188721721920, 190724751104, 192722728512, 194715654144, 196703528000,
  198686350080, 200664120384, 202636838912, 204604505664, 206567120640, 208524683840, 210477195264, 212424654912, 214367062784, 216304418880,
  218236723200, 220163975744, 222086176512, 224003325504, 225915422720, 227822468160, 229724461824, 231621403712, 233513293824, 235400132160,
  237281918720, 239158653504, 241030336512, 242896967744, 244758547200, 246615074880, 248466550784, 250312974912, 252154347264, 253990667840,
  255821936640, 257648153664, 259469318912, 261285432384, 263096494080, 264902504000, 266703462144, 268499368512, 270290223104, 272076025920,
  273856776960, 275632476224, 277403123712, 279168719424, 280929263360, 282684755520, 284435195904, 286180584512, 287920921344, 289656206400,
  291386439680, 293111621184, 294831750912, 296546828864, 298256855040, 299961829440, 301661752064, 303356622912, 305046441984, 306731209280,
  308410924800, 310085588544, 311755200512, 313419760704, 315079269120, 316733725760, 318383130624, 320027483712, 321666785024, 323301034560,
  324930232320, 326554378304, 328173472512, 329787514944, 331396505600, 333000444480, 334599331584, 336193166912, 337781950464, 339365682240,
  340944362240, 342517990464, 344086566912, 345650091584, 347208564480, 348761985600, 350310354944, 351853672512, 353391938304, 354925152320,
  356453314560, 357976425024, 359494483712, 361007490624, 362515445760, 364018349120, 365516200704, 367009000512, 368496748544, 369979444800,
  371457089280, 372929681984, 374397222912, 375859712064, 377317149440, 378769535040, 380216868864, 381659150912, 383096381184, 384528559680,
  385955686400, 387377761344, 388794784512, 390206755904, 391613675520, 393015543360, 394412359424, 395804123712, 397190836224, 398572496960,
  399949105920, 401320663104, 402687168512, 404048622144, 405405024000, 406756374080, 408102672384, 409443918912, 410780113664, 412111256640,
  413437347840, 414758387264, 416074374912, 417385310784, 418691194880, 419992027200, 421287807744, 422578536512, 423864213504, 425144838720,
  426420412160, 427690933824, 428956403712, 430216821824, 431472188160, 432722502720, 433967765504, 435207976512, 436443135744, 437673243200,
  438898298880, 440118302784, 441333254912, 442543155264, 443748003840, 444947800640, 446142545664, 447332238912, 448516880384, 449696470080,
  450871008000, 452040494144, 453204928512, 454364311104, 455518641920, 456667920960, 457812148224, 458951323712, 460085447424, 461214519360,
  462338539520, 463457507904, 464571424512, 465680289344, 466784102400, 467882863680, 468976573184, 470065230912, 471148836864, 472227391040,
  473300893440, 474369344064, 475432742912, 476491089984, 477544385280, 478592628800, 479635820544, 480673960512, 481707048704, 482735085120,
  483758069760, 484776002624, 485788883712, 486796713024, 487799490560, 488797216320, 489789890304, 490777512512, 491760082944, 492737601600,
  493710068480, 494677483584, 495639846912, 496597158464, 497549418240, 498496626240, 499438782464, 500375886912, 501307939584, 502234940480,
  503156889600, 504073786944, 504985632512, 505892426304, 506794168320, 507690858560, 508582497024, 509469083712, 510350618624, 511227101760,
  512098533120, 512964912704, 513826240512, 514682516544, 515533740800, 516379913280, 517221033984, 518057102912, 518888120064, 519714085440,
  520534999040, 521350860864, 522161670912, 522967429184, 523768135680, 524563790400, 525354393344, 526139944512, 526920443904, 527695891520,
  528466287360, 529231631424, 529991923712, 530747164224, 531497352960, 532242489920, 532982575104, 533717608512, 534447590144, 535172520000,
  535892398080, 536607224384, 537316998912, 538021721664, 538721392640, 539416011840, 540105579264, 540790094912, 541469558784, 542143970880,
  542813331200, 543477639744, 544136896512, 544791101504, 545440254720, 546084356160, 546723405824, 547357403712, 547986349824, 548610244160,
  549229086720, 549842877504, 550451616512, 551055303744, 551653939200, 552247522880, 552836054784, 553419534912, 553997963264, 554571339840,
  555139664640, 555702937664, 556261158912, 556814328384, 557362446080, 557905512000, 558443526144, 558976488512, 559504399104, 560027257920,
  560545064960, 561057820224, 561565523712, 562068175424, 562565775360, 563058323520, 563545819904, 564028264512, 564505657344, 564977998400,
  565445287680, 565907525184, 566364710912, 566816844864, 567263927040, 567705957440, 568142936064, 568574862912, 569001737984, 569423561280,
  569840332800, 570252052544, 570658720512, 571060336704, 571456901120, 571848413760, 572234874624, 572616283712, 572992641024, 573363946560,
  573730200320, 574091402304, 574447552512, 574798650944, 575144697600, 575485692480, 575821635584, 576152526912, 576478366464, 576799154240,
  577114890240, 577425574464, 577731206912, 578031787584, 578327316480, 578617793600, 578903218944, 579183592512, 579458914304, 579729184320,
  579994402560, 580254569024, 580509683712, 580759746624, 581004757760, 581244717120, 581479624704, 581709480512, 581934284544, 582154036800,
  582368737280, 582578385984, 582782982912, 582982528064, 583177021440, 583366463040, 583550852864, 583730190912, 583904477184, 584073711680,
  584237894400, 584397025344, 584551104512, 584700131904, 584844107520, 584983031360, 585116903424, 585245723712, 585369492224, 585488208960,
  585601873920, 585710487104, 585814048512, 585912558144, 586006016000, 586094422080, 586177776384, 586256078912, 586329329664, 586397528640,
  586460675840, 586518771264, 586571814912, 586619806784, 586662746880, 586700635200, 586733471744, 586761256512, 586783989504, 586801670720,
  586814300160, 586821877824, 586824403712, 586821877824, 586814300160, 586801670720, 586783989504, 586761256512, 586733471744, 586700635200,
  586662746880, 586619806784, 586571814912, 586518771264, 586460675840, 586397528640, 586329329664, 586256078912, 586177776384, 586094422080,
  586006016000, 585912558144, 585814048512, 585710487104, 585601873920, 585488208960, 585369492224, 585245723712, 585116903424, 584983031360,
  584844107520, 584700131904, 584551104512, 584397025344, 584237894400, 584073711680, 583904477184, 583730190912, 583550852864, 583366463040,
  583177021440, 582982528064, 582782982912, 582578385984, 582368737280, 582154036800, 581934284544, 581709480512, 581479624704, 581244717120,
  581004757760, 580759746624, 580509683712, 580254569024, 579994402560, 579729184320, 579458914304, 579183592512, 578903218944, 578617793600,
  578327316480, 578031787584, 577731206912, 577425574464, 577114890240, 576799154240, 576478366464, 576152526912, 575821635584, 575485692480,
  575144697600, 574798650944, 574447552512, 574091402304, 573730200320, 573363946560, 572992641024, 572616283712, 572234874624, 571848413760,
  571456901120, 571060336704, 570658720512, 570252052544, 569840332800, 569423561280, 569001737984, 568574862912, 568142936064, 567705957440,
  567263927040, 566816844864, 566364710912, 565907525184, 565445287680, 564977998400, 564505657344, 564028264512, 563545819904, 563058323520,
  562565775360, 562068175424, 561565523712, 561057820224, 560545064960, 560027257920, 559504399104, 558976488512, 558443526144, 557905512000,
  557362446080, 556814328384, 556261158912, 555702937664, 555139664640, 554571339840, 553997963264, 553419534912, 552836054784, 552247522880,
  551653939200, 551055303744, 550451616512, 549842877504, 549229086720, 548610244160, 547986349824, 547357403712, 546723405824, 546084356160,
  545440254720, 544791101504, 544136896512, 543477639744, 542813331200, 542143970880, 541469558784, 540790094912, 540105579264, 539416011840,
  538721392640, 538021721664, 537316998912, 536607224384, 535892398080, 535172520000, 534447590144, 533717608512, 532982575104, 532242489920,
  531497352960, 530747164224, 529991923712, 529231631424, 528466287360, 527695891520, 526920443904, 526139944512, 525354393344, 524563790400,
  523768135680, 522967429184, 522161670912, 521350860864, 520534999040, 519714085440, 518888120064, 518057102912, 517221033984, 516379913280,
  515533740800, 514682516544, 513826240512, 512964912704, 512098533120, 511227101760, 510350618624, 509469083712, 508582497024, 507690858560,
  506794168320, 505892426304, 504985632512, 504073786944, 503156889600, 502234940480, 501307939584, 500375886912, 499438782464, 498496626240,
  497549418240, 496597158464, 495639846912, 494677483584, 493710068480, 492737601600, 491760082944, 490777512512, 489789890304, 488797216320,
  487799490560, 486796713024, 485788883712, 484776002624, 483758069760, 482735085120, 481707048704, 480673960512, 479635820544, 478592628800,
  477544385280, 476491089984, 475432742912, 474369344064, 473300893440, 472227391040, 471148836864, 470065230912, 468976573184, 467882863680,
  466784102400, 465680289344, 464571424512, 463457507904, 462338539520, 461214519360, 460085447424, 458951323712, 457812148224, 456667920960,
  455518641920, 454364311104, 453204928512, 452040494144, 450871008000, 449696470080, 448516880384, 447332238912, 446142545664, 444947800640,
  443748003840, 442543155264, 441333254912, 440118302784, 438898298880, 437673243200, 436443135744, 435207976512, 433967765504, 432722502720,
  431472188160, 430216821824, 428956403712, 427690933824, 426420412160, 425144838720, 423864213504, 422578536512, 421287807744, 419992027200,
  418691194880, 417385310784, 416074374912, 414758387264, 413437347840, 412111256640, 410780113664, 409443918912, 408102672384, 406756374080,
  405405024000, 404048622144, 402687168512, 401320663104, 399949105920, 398572496960, 397190836224, 395804123712, 394412359424, 393015543360,
  391613675520, 390206755904, 388794784512, 387377761344, 385955686400, 384528559680, 383096381184, 381659150912, 380216868864, 378769535040,
  377317149440, 375859712064, 374397222912, 372929681984, 371457089280, 369979444800, 368496748544, 367009000512, 365516200704, 364018349120,
  362515445760, 361007490624, 359494483712, 357976425024, 356453314560, 354925152320, 353391938304, 351853672512, 350310354944, 348761985600,
  347208564480, 345650091584, 344086566912, 342517990464, 340944362240, 339365682240, 337781950464, 336193166912, 334599331584, 333000444480,
  331396505600, 329787514944, 328173472512, 326554378304, 324930232320, 323301034560, 321666785024, 320027483712, 318383130624, 316733725760,
  315079269120, 313419760704, 311755200512, 310085588544, 308410924800, 306731209280, 305046441984, 303356622912, 301661752064, 299961829440,
  298256855040, 296546828864, 294831750912, 293111621184, 291386439680, 289656206400, 287920921344, 286180584512, 284435195904, 282684755520,
  280929263360, 279168719424, 277403123712, 275632476224, 273856776960, 272076025920, 270290223104, 268499368512, 266703462144, 264902504000,
  263096494080, 261285432384, 259469318912, 257648153664, 255821936640, 253990667840, 252154347264, 250312974912, 248466550784, 246615074880,
  244758547200, 242896967744, 241030336512, 239158653504, 237281918720, 235400132160, 233513293824, 231621403712, 229724461824, 227822468160,
  225915422720, 224003325504, 222086176512, 220163975744, 218236723200, 216304418880, 214367062784, 212424654912, 210477195264, 208524683840,
  206567120640, 204604505664, 202636838912, 200664120384, 198686350080, 196703528000, 194715654144, 192722728512, 190724751104, 188721721920,
  186713640960, 184700508224, 182682323712, 180659087424, 178630799360, 176597459520, 174559067904, 172515624512, 170467129344, 168413582400,
  166354983680, 164291333184, 162222630912, 160148876864, 158070071040, 155986213440, 153897304064, 151803342912, 149704329984, 147600265280,
  145491148800, 143376980544, 141257760512, 139133488704, 137004165120, 134869789760, 132730362624, 130585883712, 128436353024, 126281770560,
  124122136320, 121957450304, 119787712512, 117612922944, 115433081600, 113248188480, 111058243584, 108863246912, 106663198464, 104458098240,
  102247946240, 100032742464, 97812486912, 95587179584, 93356820480, 91121409600, 88880946944, 86635432512, 84384866304, 82129248320,
  79868578560, 77602857024, 75332083712, 73056258624, 70775381760, 68489453120, 66198472704, 63902440512, 61601356544, 59295220800,
  56984033280, 54667793984, 52346502912, 50020160064, 47688765440, 45352319040, 43010820864, 40664270912, 38312669184, 35956015680,
  33594310400, 31227553344, 28855744512, 26478883904, 24096971520, 21710007360, 19317991424, 16920923712, 14518804224, 12111632960,
  9699409920, 7282135104, 4859808512, 2432430144, 0]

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

private def sStar130 : List Nat :=
[0, 347033564, 693347624, 1038942179, 1383817229, 1727972774, 2071408814, 2414125349, 2756122379, 3097399904,
  3437957924, 3777796439, 4116915449, 4455314954, 4792994954, 5129955449, 5466196439, 5801717924, 6136519904, 6470602379,
  6803965349, 7136608814, 7468532774, 7799737229, 8130222179, 8459987624, 8789033564, 9117359998, 9444966927, 9771854351,
  10098022270, 10423470684, 10748199592, 11072208995, 11395498893, 11718069285, 12039920172, 12361051554, 12681463430, 13001155801,
  13320128667, 13638382027, 13955915882, 14272730231, 14588825075, 14904200414, 15218856247, 15532792575, 15846009397, 16158506714,
  16470284525, 16781342831, 17091681631, 17401300926, 17710200715, 18018380999, 18325841777, 18632583050, 18938604817, 19243907079,
  19548489835, 19852353086, 20155496831, 20457921071, 20759625805, 21060611034, 21360876758, 21660422976, 21959249689, 22257356897,
  22554744599, 22851412796, 23147361488, 23442590675, 23737100357, 24030890533, 24323961204, 24616312370, 24907944031, 25198856187,
  25489048838, 25778521985, 26067275627, 26355309764, 26642624396, 26929219524, 27215095147, 27500251265, 27784687879, 28068404988,
  28351402593, 28633680693, 28915239289, 29196078380, 29476197967, 29755598050, 30034278628, 30312239702, 30589481272, 30866003338,
  31141805900, 31416888958, 31691252511, 31964896560, 32237821105, 32510026146, 32781511683, 33052277716, 33322324245, 33591651270,
  33860258791, 34128146808, 34395315321, 34661764329, 34927493833, 35192503833, 35456794329, 35720365321, 35983216808, 36245348791,
  36506761270, 36767454244, 37027427714, 37286681679, 37545216140, 37803031096, 38060126547, 38316502494, 38572158936, 38827095873,
  39081313305, 39334811232, 39587589653, 39839648569, 40090987980, 40341607885, 40591508285, 40840689179, 41089150567, 41336892449,
  41583914825, 41830217695, 42075801059, 42320664917, 42564809269, 42808234114, 43050939453, 43292925285, 43534191610, 43774738428,
  44014565739, 44253673544, 44492061841, 44729730631, 44966679914, 45202909690, 45438419959, 45673210720, 45907281974, 46140633720,
  46373265959, 46605178690, 46836371914, 47066845630, 47296599839, 47525634540, 47753949734, 47981545420, 48208421599, 48434578271,
  48660015435, 48884733092, 49108731242, 49332009885, 49554569021, 49776408650, 49997528772, 50217929387, 50437610496, 50656572098,
  50874814194, 51092336784, 51309139868, 51525223447, 51740587520, 51955232088, 52169157151, 52382362709, 52594848763, 52806615313,
  53017662359, 53227989901, 53437597939, 53646486474, 53854655506, 54062105035, 54268835062, 54474845587, 54680136610, 54884708131,
  55088560151, 55291692670, 55494105688, 55695799205, 55896773222, 56097027738, 56296562754, 56495378270, 56693474287, 56890850804,
  57087507821, 57283445339, 57478663358, 57673161878, 57866940899, 58060000420, 58252340442, 58443960965, 58634861989, 58825043514,
  59014505540, 59203248066, 59391271093, 59578574620, 59765158648, 59951023176, 60136168203, 60320593730, 60504299756, 60687286281,
  60869553305, 61051100827, 61231928847, 61412037365, 61591426380, 61770095892, 61948045900, 62125276404, 62301787404, 62477578899,
  62652650888, 62827003371, 63000636347, 63173549816, 63345743778, 63517218232, 63687973177, 63858008613, 64027324539, 64195920954,
  64363797858, 64530955251, 64697393132, 64863111500, 65028110355, 65192389697, 65355949524, 65518789837, 65680910635, 65842311917,
  66002993683, 66162955933, 66322198666, 66480721882, 66638525580, 66795609761, 66951974424, 67107619568, 67262545194, 67416751301,
  67570237890, 67723004960, 67875052511, 68026380543, 68176989056, 68326878051, 68476047527, 68624497485, 68772227925, 68919238847,
  69065530252, 69211102140, 69355954512, 69500087368, 69643500708, 69786194534, 69928168846, 70069423644, 70209958930, 70349774704,
  70488870968, 70627247722, 70764904967, 70901842705, 71038060937, 71173559663, 71308338885, 71442398605, 71575738823, 71708359541,
  71840260761, 71971442483, 72101904710, 72231647442, 72360670682, 72488974430, 72616558689, 72743423460, 72869568744, 72994994543,
  73119700859, 73243687693, 73366955046, 73489502920, 73611331316, 73732440236, 73852829681, 73972499652, 74091450151, 74209681178,
  74327192734, 74443984820, 74560057437, 74675410585, 74790044265, 74903958476, 75017153219, 75129628494, 75241384300, 75352420637,
  75462737505, 75572334902, 75681212828, 75789371281, 75896810261, 76003529766, 76109529794, 76214810343, 76319371412, 76423212999,
  76526335101, 76628737716, 76730420842, 76831384476, 76931628615, 77031153257, 77129958399, 77228044038, 77325410171, 77422056795,
  77517983906, 77613191502, 77707679579, 77801448134, 77894497164, 77986826665, 78078436634, 78169327068, 78259497963, 78348949317,
  78437681126, 78525693387, 78612986097, 78699559253, 78785412852, 78870546891, 78954961368, 79038656280, 79121631625, 79203887400,
  79285423604, 79366240234, 79446337289, 79525714767, 79604372666, 79682310985, 79759529724, 79836028881, 79911808456, 79986868449,
  80061208859, 80134829687, 80207730933, 80279912598, 80351374682, 80422117187, 80492140114, 80561443465, 80630027242, 80697891448,
  80765036084, 80831461154, 80897166661, 80962152608, 81026418998, 81089965836, 81152793126, 81214900872, 81276289080, 81336957754,
  81396906899, 81456136522, 81514646627, 81572437221, 81629508311, 81685859902, 81741492002, 81796404617, 81850597754, 81904071421,
  81956825625, 82008860374, 82060175675, 82110771537, 82160647967, 82209804973, 82258242563, 82305960745, 82352959528, 82399238919,
  82444798927, 82489639559, 82533760824, 82577162729, 82619845281, 82661808488, 82703052358, 82743576897, 82783382111, 82822468007,
  82860834591, 82898481868, 82935409843, 82971618520, 83007107903, 83041877995, 83075928799, 83109260316, 83141872548, 83173765494,
  83204939153, 83235393523, 83265128601, 83294144382, 83322440861, 83350018030, 83376875881, 83403014404, 83428433586, 83453133414,
  83477113873, 83500374946, 83522916616, 83544738864, 83565841671, 83586225017, 83605888880, 83624833239, 83643058073, 83660563359,
  83677349074, 83693415197, 83708761704, 83723388574, 83737295784, 83750483312, 83762951137, 83774699238, 83785727594, 83796036185,
  83805624992, 83814493996, 83822643179, 83830072524, 83836782016, 83842771639, 83848041379, 83852591224, 83856421161, 83859531180,
  83861921271, 83863591426, 83864541638, 83864771901, 83864282211, 83863072565, 83861142961, 83858493399, 83855123880, 83851034406,
  83846224981, 83840695611, 83834446304, 83827477067, 83819787911, 83811378848, 83802249891, 83792401055, 83781832355, 83770543810,
  83758535438, 83745807260, 83732359298, 83718191575, 83703304115, 83687696945, 83671370091, 83654323582, 83636557448, 83618071718,
  83598866425, 83578941601, 83558297279, 83536933494, 83514850282, 83492047678, 83468525719, 83444284443, 83419323888, 83393644092,
  83367245095, 83340126935, 83312289653, 83283733288, 83254457880, 83224463470, 83193750097, 83162317800, 83130166619, 83097296593,
  83063707760, 83029400158, 82994373824, 82958628795, 82922165105, 82884982789, 82847081880, 82808462409, 82769124406, 82729067899,
  82688292915, 82646799479, 82604587613, 82561657337, 82518008669, 82473641623, 82428556212, 82382752446, 82336230330, 82288989867,
  82241031055, 82192353890, 82142958363, 82092844461, 82042012165, 81990461453, 81938192298, 81885204666, 81831498519, 81777073811,
  81721930492, 81666068504, 81609487782, 81552188254, 81494169839, 81435432450, 81375975989, 81315800351, 81254905419, 81193291067,
  81130957158, 81067903543, 81004130060, 80939636535, 80874422779, 80808488589, 80741833744, 80674458005, 80606361152, 80537542984,
  80468003316, 80397741979, 80326758821, 80255053705, 80182626515, 80109477146, 80035605507, 79961011522, 79885695129, 79809656279,
  79732894937, 79655411081, 79577204701, 79498275798, 79418624387, 79338250493, 79257154151, 79175335408, 79092794322, 79009530958,
  78925545392, 78840837709, 78755408003, 78669256377, 78582382940, 78494787809, 78406471109, 78317432972, 78227673536, 78137192946,
  78045991353, 77954068912, 77861425784, 77768062135, 77673978135, 77579173959, 77483649784, 77387405792, 77290442172, 77192759127,
  77094356859, 76995235574, 76895395477, 76794836774, 76693559671, 76591564374, 76488851089, 76385420025, 76281271390, 76176405390,
  76070822228, 75964522105, 75857505219, 75749771765, 75641321933, 75532155912, 75422273884, 75311676027, 75200362515, 75088333516,
  74975589192, 74862129699, 74747955187, 74633065802, 74517461684, 74401142963, 74284109762, 74166362194, 74047900363, 73928724365,
  73808834284, 73688230195, 73566912161, 73444880233, 73322134451, 73198674843, 73074501423, 72949614192, 72824013138, 72697698236,
  72570669442, 72442926699, 72314469932, 72185299050, 72055413945, 71924814488, 71793500535, 71661471919, 71528728454, 71395269933,
  71261096127, 71126206785, 70990601631, 70854280365, 70717242661, 70579488167, 70441016503, 70301827262, 70161920005, 70021294265,
  69879949541, 69737885299, 69595100970, 69451595948, 69307369589, 69162421207, 69016750076, 68870355424, 68723236435, 68575392243,
  68426821931, 68277524528, 68127499006, 67976744275, 67825259182, 67673042505, 67520092947, 67366409134, 67211989607, 67056832814,
  66900937104, 66744300716, 66586921769, 66428798246, 66269927977, 66110308618, 65949937615, 65788817090, 65626949211, 65464336026,
  65300979422, 65136881331, 64972043649, 64806468955, 64640158467, 64473114012, 64305337379, 64136830320, 63967594550, 63797631746,
  63626943549, 63455531561, 63283397302, 63110542299, 62936968043, 62762675986, 62587667543, 62411944091, 62235506921, 62058357334,
  61880496592, 61701925919, 61522646501, 61342659435, 61161965829, 60980566753, 60798463236, 60615656268, 60432146800, 60247935742,
  60063023965, 59877412245, 59691101372, 59504092095, 59316385121, 59127981116, 58938880704, 58749085142, 58558596202, 58367414250,
  58175539721, 57982972892, 57789713994, 57595763333, 57401121050, 57205787241, 57009762685, 56813047378, 56615641268, 56417544255,
  56218756191, 56019276878, 55819106068, 55618243595, 55416689108, 55214442203, 55011502424, 54807869400, 54603542564, 54398521294,
  54192805056, 53986393111, 53779285106, 53571480330, 53362977859, 53153776707, 52943875825, 52733274099, 52521970509, 52309963804,
  52097252665, 51883835701, 51669711448, 51454878542, 51239335365, 51023080223, 50806111339, 50588427118, 50370025754, 50150904950,
  49931062740, 49710496969, 49489205213, 49267185265, 49044434473, 48820950479, 48596730368, 48371771413, 48146070686, 47919625120,
  47692431551, 47464486651, 47235786923, 47006328750, 46776108363, 46545121832, 46313365076, 46080833795, 45847523693, 45613430080,
  45378548058, 45142872508, 44906398076, 44669119156, 44431029877, 44192124080, 43952395304, 43711836757, 43470441381, 43228201619,
  42985109498, 42741156590, 42496333966, 42250632145, 42004041039, 41756549879, 41508147168, 41258820488, 41008556433, 40757340452,
  40505156648, 40251987536, 39997813673, 39742613216, 39486361255, 39229028092, 38971219281, 38712942744, 38454185102, 38194927370,
  37935177491, 37674932583, 37414283342, 37153055467, 36891329244, 36629101662, 36366369667, 36103130165, 35839380017, 35575116042,
  35310335013, 35045027756, 34779196857, 34512838949, 34245950614, 33978528386, 33710568744, 33442061927, 33173010507, 32903410802,
  32633259087, 32362551554, 32091277881, 31819440627, 31547035828, 31274059428, 31000507319, 30726375326, 30451659206, 30176354642,
  29900450320, 29623948713, 29346845284, 29069135413, 28790814400, 28511877464, 28232407511, 27952472919, 27671892349, 27390675414,
  27108801835, 26826266112, 26543078032, 26259216507, 25974675743, 25689544858, 25403722658, 25117202963, 24829979497, 24542045823,
  24253395385, 23964021505, 23673934481, 23383110151, 23091541393, 22799220891, 22506159199, 22212330638, 21917727418, 21622360246,
  21326202185, 21029302428, 20731614116, 20433108994, 20133778056, 19833612024, 19532601402, 19230757300, 18928048806, 18624465640,
  18319997260, 18014632787, 17708383532, 17401215480, 17093116776, 16784075231, 16474112587, 16163199694, 15851271169, 15538367560,
  15224462395, 14909518558, 14593561910, 14276532290, 13958465122, 13639286010, 13319016156, 12997626768, 12675097024, 12351411013,
  12026544462, 11700471894, 11373174411, 11044628379, 10714809299, 10383693445, 10051248508, 9717470450, 9382303941, 9045717153,
  8707676526, 8368146327, 8027088361, 7684462849, 7340226235, 6994333094, 6646734087, 6297387768, 5946222273, 5593175803,
  5238181331, 4881165334, 4522047123, 4160738272, 3797140221, 3431147408, 3062628739, 2691443250, 2317428837, 1940395916,
  1560121965, 1176335324, 788704214, 396808170, 0]

private def eVec130 : List Nat :=
[0, 4029363, 8054950, 12076722, 16094638, 20108658, 24118743, 28124854, 32126949, 36124990,
  40118938, 44108752, 48094394, 52075824, 56053004, 60025893, 63994454, 67958647, 71918433, 75873773,
  79824630, 83770964, 87712737, 91649910, 95582446, 99510305, 103433450, 107351843, 111265446, 115174220,
  119078129, 122977133, 126871197, 130760281, 134644350, 138523365, 142397288, 146266084, 150129714, 153988143,
  157841332, 161689245, 165531846, 169369097, 173200963, 177027406, 180848390, 184663880, 188473838, 192278230,
  196077018, 199870167, 203657641, 207439405, 211215422, 214985658, 218750077, 222508643, 226261322, 230008078,
  233748876, 237483681, 241212459, 244935174, 248651792, 252362279, 256066599, 259764720, 263456606, 267142223,
  270821537, 274494514, 278161121, 281821324, 285475088, 289122381, 292763169, 296397418, 300025096, 303646169,
  307260604, 310868369, 314469430, 318063754, 321651310, 325232064, 328805984, 332373038, 335933194, 339486418,
  343032681, 346571949, 350104190, 353629374, 357147468, 360658441, 364162261, 367658898, 371148320, 374630496,
  378105395, 381572987, 385033240, 388486124, 391931608, 395369663, 398800257, 402223361, 405638944, 409046976,
  412447429, 415840271, 419225473, 422603006, 425972840, 429334946, 432689295, 436035857, 439374604, 442705507,
  446028537, 449343665, 452650863, 455950102, 459241355, 462524592, 465799787, 469066910, 472325934, 475576831,
  478819574, 482054135, 485280487, 488498602, 491708453, 494910014, 498103256, 501288154, 504464681, 507632810,
  510792514, 513943768, 517086544, 520220818, 523346562, 526463751, 529572359, 532672361, 535763730, 538846442,
  541920471, 544985792, 548042379, 551090209, 554129256, 557159494, 560180901, 563193451, 566197119, 569191882,
  572177715, 575154595, 578122497, 581081398, 584031274, 586972101, 589903857, 592826517, 595740059, 598644459,
  601539694, 604425743, 607302581, 610170187, 613028538, 615877612, 618717386, 621547838, 624368947, 627180690,
  629983046, 632775993, 635559510, 638333575, 641098167, 643853265, 646598848, 649334895, 652061386, 654778299,
  657485614, 660183311, 662871369, 665549769, 668218490, 670877512, 673526816, 676166382, 678796191, 681416223,
  684026458, 686626878, 689217464, 691798196, 694369057, 696930026, 699481087, 702022219, 704553406, 707074628,
  709585869, 712087109, 714578331, 717059518, 719530652, 721991715, 724442691, 726883561, 729314310, 731734920,
  734145373, 736545655, 738935748, 741315635, 743685301, 746044729, 748393903, 750732808, 753061427, 755379744,
  757687746, 759985415, 762272736, 764549695, 766816277, 769072466, 771318248, 773553608, 775778531, 777993004,
  780197012, 782390540, 784573575, 786746103, 788908110, 791059582, 793200507, 795330870, 797450658, 799559858,
  801658457, 803746443, 805823802, 807890522, 809946591, 811991995, 814026723, 816050763, 818064103, 820066730,
  822058633, 824039801, 826010221, 827969884, 829918776, 831856888, 833784208, 835700726, 837606430, 839501311,
  841385357, 843258558, 845120905, 846972386, 848812993, 850642715, 852461542, 854269465, 856066475, 857852562,
  859627717, 861391931, 863145195, 864887499, 866618837, 868339198, 870048575, 871746959, 873434342, 875110716,
  876776073, 878430405, 880073705, 881705964, 883327176, 884937334, 886536429, 888124456, 889701407, 891267275,
  892822054, 894365737, 895898317, 897419789, 898930147, 900429384, 901917494, 903394471, 904860311, 906315007,
  907758554, 909190946, 910612180, 912022248, 913421148, 914808873, 916185419, 917550782, 918904957, 920247941,
  921579728, 922900314, 924209697, 925507872, 926794835, 928070583, 929335112, 930588420, 931830502, 933061357,
  934280980, 935489370, 936686523, 937872438, 939047110, 940210540, 941362723, 942503658, 943633344, 944751777,
  945858958, 946954883, 948039552, 949112963, 950175115, 951226008, 952265639, 953294008, 954311115, 955316959,
  956311540, 957294856, 958266908, 959227697, 960177221, 961115481, 962042477, 962958210, 963862680, 964755888,
  965637834, 966508520, 967367946, 968216114, 969053025, 969878679, 970693080, 971496227, 972288124, 973068772,
  973838172, 974596328, 975343240, 976078912, 976803346, 977516545, 978218510, 978909246, 979588755, 980257039,
  980914103, 981559949, 982194582, 982818004, 983430218, 984031230, 984621043, 985199660, 985767087, 986323326,
  986868383, 987402262, 987924968, 988436505, 988936878, 989426093, 989904153, 990371065, 990826834, 991271465,
  991704964, 992127336, 992538587, 992938723, 993327750, 993705674, 994072502, 994428239, 994772893, 995106469,
  995428974, 995740416, 996040801, 996330136, 996608429, 996875686, 997131914, 997377123, 997611318, 997834508,
  998046700, 998247903, 998438124, 998617371, 998785654, 998942979, 999089357, 999224794, 999349300, 999462884,
  999565554, 999657320, 999738190, 999808175, 999867282, 999915522, 999952904, 999979438, 999995133, 1000000000,
  999994048, 999977287, 999949727, 999911380, 999862254, 999802361, 999731710, 999650314, 999558181, 999455324,
  999341754, 999217480, 999082515, 998936870, 998780555, 998613583, 998435966, 998247714, 998048839, 997839354,
  997619270, 997388600, 997147356, 996895549, 996633193, 996360300, 996076882, 995782953, 995478524, 995163610,
  994838223, 994502377, 994156084, 993799357, 993432212, 993054660, 992666716, 992268394, 991859707, 991440669,
  991011296, 990571600, 990121596, 989661299, 989190723, 988709882, 988218793, 987717468, 987205925, 986684176,
  986152238, 985610127, 985057856, 984495442, 983922901, 983340248, 982747498, 982144668, 981531774, 980908832,
  980275857, 979632867, 978979878, 978316905, 977643966, 976961078, 976268256, 975565518, 974852882, 974130363,
  973397979, 972655747, 971903685, 971141810, 970370140, 969588691, 968797482, 967996531, 967185855, 966365472,
  965535401, 964695659, 963846264, 962987235, 962118591, 961240349, 960352529, 959455148, 958548225, 957631780,
  956705831, 955770397, 954825496, 953871149, 952907373, 951934190, 950951616, 949959673, 948958379, 947947754,
  946927817, 945898589, 944860088, 943812335, 942755350, 941689152, 940613761, 939529197, 938435481, 937332632,
  936220672, 935099619, 933969495, 932830320, 931682114, 930524898, 929358693, 928183518, 926999396, 925806345,
  924604389, 923393546, 922173838, 920945286, 919707912, 918461735, 917206777, 915943060, 914670604, 913389431,
  912099562, 910801018, 909493821, 908177992, 906853552, 905520524, 904178928, 902828786, 901470120, 900102952,
  898727304, 897343198, 895950657, 894549702, 893140358, 891722646, 890296590, 888862213, 887419538, 885968588,
  884509388, 883041960, 881566330, 880082519, 878590553, 877090456, 875582252, 874065966, 872541621, 871009243,
  869468855, 867920484, 866364154, 864799889, 863227715, 861647657, 860059740, 858463989, 856860430, 855249089,
  853629990, 852003159, 850368622, 848726405, 847076534, 845419033, 843753930, 842081250, 840401019, 838713262,
  837018007, 835315280, 833605105, 831887511, 830162522, 828430165, 826690467, 824943454, 823189152, 821427587,
  819658787, 817882777, 816099583, 814309234, 812511754, 810707170, 808895510, 807076799, 805251064, 803418332,
  801578629, 799731981, 797878416, 796017961, 794150640, 792276482, 790395512, 788507758, 786613245, 784712001,
  782804052, 780889425, 778968145, 777040240, 775105736, 773164660, 771217037, 769262895, 767302260, 765335158,
  763361616, 761381660, 759395317, 757402612, 755403572, 753398224, 751386593, 749368705, 747344588, 745314267,
  743277767, 741235116, 739186340, 737131463, 735070513, 733003514, 730930494, 728851478, 726766491, 724675560,
  722578709, 720475966, 718367355, 716252902, 714132633, 712006572, 709874746, 707737180, 705593899, 703444929,
  701290294, 699130021, 696964133, 694792656, 692615616, 690433037, 688244944, 686051362, 683852315, 681647829,
  679437929, 677222638, 675001981, 672775984, 670544670, 668308063, 666066189, 663819088, 661566799, 659309363,
  657046820, 654779208, 652506566, 650228934, 647946350, 645658852, 643366477, 641069263, 638767248, 636460468,
  634148959, 631832760, 629511904, 627186429, 624856369, 622521761, 620182638, 617839036, 615490990, 613138532,
  610781698, 608420521, 606055034, 603685271, 601311264, 598933047, 596550650, 594164108, 591773451, 589378710,
  586979919, 584577107, 582170306, 579759546, 577344858, 574926272, 572503818, 570077525, 567647424, 565213544,
  562775913, 560334560, 557889515, 555440805, 552988459, 550532504, 548072969, 545609881, 543143267, 540673154,
  538199570, 535722541, 533242094, 530758254, 528271048, 525780502, 523286642, 520789492, 518289079, 515785427,
  513278562, 510768508, 508255289, 505738930, 503219455, 500696888, 498171253, 495642574, 493110873, 490576175,
  488038501, 485497876, 482954321, 480407860, 477858514, 475306306, 472751258, 470193392, 467632728, 465069290,
  462503098, 459934174, 457362537, 454788211, 452211214, 449631567, 447049292, 444464407, 441876934, 439286892,
  436694301, 434099180, 431501550, 428901428, 426298835, 423693789, 421086310, 418476415, 415864124, 413249455,
  410632427, 408013057, 405391363, 402767364, 400141076, 397512519, 394881708, 392248662, 389613398, 386975933,
  384336283, 381694465, 379050497, 376404394, 373756174, 371105852, 368453444, 365798967, 363142437, 360483868,
  357823278, 355160682, 352496094, 349829531, 347161007, 344490538, 341820069, 339149600, 336479131, 333808662,
  331138193, 328467724, 325797255, 323126786, 320456317, 317785848, 315115379, 312444910, 309774441, 307103972,
  304433503, 301763034, 299092565, 296422096, 293751627, 291081158, 288410689, 285740220, 283069751, 280399282,
  277728813, 275058344, 272387875, 269717406, 267046937, 264376468, 261705999, 259035530, 256365061, 253694592,
  251024123, 248353654, 245683185, 243012716, 240342247, 237671778, 235001309, 232330840, 229660371, 226989902,
  224319433, 221648964, 218978495, 216308026, 213637557, 210967088, 208296619, 205626150, 202955681, 200285212,
  197614743, 194944274, 192273805, 189603336, 186932867, 184262398, 181591929, 178921460, 176250991, 173580522,
  170910053, 168239584, 165569115, 162898646, 160228177, 157557708, 154887239, 152216770, 149546301, 146875832,
  144205363, 141534894, 138864425, 136193956, 133523487, 130853018, 128182549, 125512080, 122841611, 120171142,
  117500673, 114830204, 112159735, 109489266, 106818797, 104148328, 101477859, 98807390, 96136920, 93466450,
  90795980, 88125510, 85455040, 82784570, 80114100, 77443630, 74773160, 72102690, 69432220, 66761750,
  64091280, 61420810, 58750340, 56079870, 53409400, 50738930, 48068460, 45397990, 42727520, 40057050,
  37386580, 34716110, 32045640, 29375170, 26704700, 24034230, 21363760, 18693290, 16022820, 13352350,
  10681880, 8011410, 5340940, 2670470, 0]

private def u130 : List Nat :=
[0, 347033565, 693347625, 1038942180, 1383817230, 1727972775, 2071408815, 2414125350, 2756122380, 3097399905,
  3437957925, 3777796440, 4116915450, 4455314955, 4792994955, 5129955450, 5466196440, 5801717925, 6136519905, 6470602380,
  6803965350, 7136608815, 7468532775, 7799737230, 8130222180, 8459987625, 8789033565, 9117359999, 9444966928, 9771854352,
  10098022271, 10423470685, 10748199593, 11072208996, 11395498894, 11718069286, 12039920173, 12361051555, 12681463431, 13001155802,
  13320128668, 13638382028, 13955915883, 14272730232, 14588825076, 14904200415, 15218856248, 15532792576, 15846009398, 16158506715,
  16470284526, 16781342832, 17091681632, 17401300927, 17710200716, 18018381000, 18325841778, 18632583051, 18938604818, 19243907080,
  19548489836, 19852353087, 20155496832, 20457921072, 20759625806, 21060611035, 21360876759, 21660422977, 21959249690, 22257356898,
  22554744600, 22851412797, 23147361489, 23442590676, 23737100358, 24030890534, 24323961205, 24616312371, 24907944032, 25198856188,
  25489048839, 25778521986, 26067275628, 26355309765, 26642624397, 26929219525, 27215095148, 27500251266, 27784687880, 28068404989,
  28351402594, 28633680694, 28915239290, 29196078381, 29476197968, 29755598051, 30034278629, 30312239703, 30589481273, 30866003339,
  31141805901, 31416888959, 31691252512, 31964896561, 32237821106, 32510026147, 32781511684, 33052277717, 33322324246, 33591651271,
  33860258792, 34128146809, 34395315322, 34661764330, 34927493834, 35192503834, 35456794330, 35720365322, 35983216809, 36245348792,
  36506761271, 36767454245, 37027427715, 37286681680, 37545216141, 37803031097, 38060126548, 38316502495, 38572158937, 38827095874,
  39081313306, 39334811233, 39587589654, 39839648570, 40090987981, 40341607886, 40591508286, 40840689181, 41089150569, 41336892451,
  41583914827, 41830217697, 42075801061, 42320664919, 42564809271, 42808234116, 43050939455, 43292925287, 43534191612, 43774738430,
  44014565741, 44253673546, 44492061843, 44729730633, 44966679916, 45202909692, 45438419961, 45673210722, 45907281976, 46140633722,
  46373265961, 46605178692, 46836371916, 47066845632, 47296599841, 47525634542, 47753949736, 47981545422, 48208421601, 48434578273,
  48660015437, 48884733094, 49108731244, 49332009887, 49554569023, 49776408652, 49997528774, 50217929389, 50437610498, 50656572100,
  50874814196, 51092336786, 51309139870, 51525223449, 51740587522, 51955232090, 52169157153, 52382362711, 52594848765, 52806615315,
  53017662361, 53227989903, 53437597941, 53646486476, 53854655508, 54062105037, 54268835064, 54474845589, 54680136612, 54884708133,
  55088560153, 55291692672, 55494105690, 55695799207, 55896773224, 56097027740, 56296562756, 56495378272, 56693474289, 56890850806,
  57087507823, 57283445341, 57478663360, 57673161880, 57866940901, 58060000422, 58252340444, 58443960967, 58634861991, 58825043516,
  59014505542, 59203248068, 59391271095, 59578574622, 59765158650, 59951023178, 60136168205, 60320593732, 60504299758, 60687286283,
  60869553307, 61051100829, 61231928849, 61412037367, 61591426382, 61770095894, 61948045902, 62125276406, 62301787406, 62477578901,
  62652650890, 62827003373, 63000636349, 63173549818, 63345743780, 63517218234, 63687973179, 63858008615, 64027324541, 64195920956,
  64363797860, 64530955253, 64697393134, 64863111502, 65028110357, 65192389699, 65355949526, 65518789839, 65680910637, 65842311919,
  66002993685, 66162955935, 66322198668, 66480721884, 66638525582, 66795609763, 66951974426, 67107619570, 67262545196, 67416751303,
  67570237892, 67723004962, 67875052513, 68026380545, 68176989058, 68326878053, 68476047529, 68624497487, 68772227927, 68919238849,
  69065530254, 69211102142, 69355954514, 69500087370, 69643500710, 69786194536, 69928168848, 70069423646, 70209958932, 70349774706,
  70488870970, 70627247724, 70764904969, 70901842707, 71038060939, 71173559665, 71308338887, 71442398607, 71575738825, 71708359543,
  71840260763, 71971442485, 72101904712, 72231647444, 72360670684, 72488974432, 72616558691, 72743423462, 72869568746, 72994994545,
  73119700861, 73243687695, 73366955048, 73489502922, 73611331318, 73732440238, 73852829683, 73972499654, 74091450153, 74209681180,
  74327192736, 74443984822, 74560057439, 74675410587, 74790044267, 74903958478, 75017153221, 75129628496, 75241384302, 75352420639,
  75462737507, 75572334904, 75681212830, 75789371283, 75896810263, 76003529768, 76109529796, 76214810345, 76319371414, 76423213001,
  76526335103, 76628737718, 76730420844, 76831384478, 76931628617, 77031153259, 77129958401, 77228044040, 77325410173, 77422056797,
  77517983908, 77613191504, 77707679581, 77801448136, 77894497166, 77986826667, 78078436636, 78169327070, 78259497965, 78348949319,
  78437681128, 78525693389, 78612986099, 78699559255, 78785412854, 78870546893, 78954961370, 79038656282, 79121631627, 79203887402,
  79285423606, 79366240236, 79446337291, 79525714769, 79604372668, 79682310987, 79759529726, 79836028883, 79911808458, 79986868451,
  80061208861, 80134829689, 80207730935, 80279912600, 80351374684, 80422117189, 80492140116, 80561443467, 80630027244, 80697891450,
  80765036086, 80831461156, 80897166663, 80962152610, 81026419000, 81089965838, 81152793128, 81214900874, 81276289082, 81336957756,
  81396906901, 81456136524, 81514646629, 81572437223, 81629508313, 81685859904, 81741492004, 81796404619, 81850597756, 81904071423,
  81956825627, 82008860376, 82060175677, 82110771539, 82160647969, 82209804975, 82258242565, 82305960747, 82352959530, 82399238921,
  82444798929, 82489639561, 82533760826, 82577162731, 82619845283, 82661808490, 82703052360, 82743576899, 82783382113, 82822468009,
  82860834593, 82898481870, 82935409845, 82971618522, 83007107905, 83041877997, 83075928801, 83109260318, 83141872550, 83173765496,
  83204939155, 83235393525, 83265128603, 83294144384, 83322440863, 83350018032, 83376875883, 83403014406, 83428433588, 83453133416,
  83477113875, 83500374948, 83522916618, 83544738866, 83565841673, 83586225019, 83605888882, 83624833241, 83643058075, 83660563361,
  83677349076, 83693415199, 83708761706, 83723388576, 83737295786, 83750483314, 83762951139, 83774699240, 83785727596, 83796036187,
  83805624994, 83814493998, 83822643181, 83830072526, 83836782018, 83842771641, 83848041381, 83852591226, 83856421163, 83859531182,
  83861921273, 83863591428, 83864541640, 83864771903, 83864282213, 83863072567, 83861142963, 83858493401, 83855123882, 83851034408,
  83846224983, 83840695613, 83834446306, 83827477069, 83819787913, 83811378850, 83802249893, 83792401057, 83781832357, 83770543812,
  83758535440, 83745807262, 83732359300, 83718191577, 83703304117, 83687696947, 83671370093, 83654323584, 83636557450, 83618071720,
  83598866427, 83578941603, 83558297281, 83536933496, 83514850284, 83492047680, 83468525721, 83444284445, 83419323890, 83393644094,
  83367245097, 83340126937, 83312289655, 83283733290, 83254457882, 83224463472, 83193750099, 83162317802, 83130166621, 83097296595,
  83063707762, 83029400160, 82994373826, 82958628797, 82922165107, 82884982791, 82847081882, 82808462411, 82769124408, 82729067901,
  82688292917, 82646799481, 82604587615, 82561657339, 82518008671, 82473641625, 82428556214, 82382752448, 82336230332, 82288989869,
  82241031057, 82192353892, 82142958365, 82092844463, 82042012167, 81990461455, 81938192300, 81885204668, 81831498521, 81777073813,
  81721930494, 81666068506, 81609487784, 81552188256, 81494169841, 81435432452, 81375975991, 81315800353, 81254905421, 81193291069,
  81130957160, 81067903545, 81004130062, 80939636537, 80874422781, 80808488591, 80741833746, 80674458007, 80606361154, 80537542986,
  80468003318, 80397741981, 80326758823, 80255053707, 80182626517, 80109477148, 80035605509, 79961011524, 79885695131, 79809656281,
  79732894939, 79655411083, 79577204703, 79498275800, 79418624389, 79338250495, 79257154153, 79175335410, 79092794324, 79009530960,
  78925545394, 78840837711, 78755408005, 78669256379, 78582382942, 78494787811, 78406471111, 78317432974, 78227673538, 78137192948,
  78045991355, 77954068914, 77861425786, 77768062137, 77673978137, 77579173961, 77483649786, 77387405794, 77290442174, 77192759129,
  77094356861, 76995235576, 76895395479, 76794836776, 76693559673, 76591564376, 76488851091, 76385420027, 76281271392, 76176405392,
  76070822230, 75964522107, 75857505221, 75749771767, 75641321935, 75532155914, 75422273886, 75311676029, 75200362517, 75088333518,
  74975589194, 74862129701, 74747955189, 74633065804, 74517461686, 74401142965, 74284109764, 74166362196, 74047900365, 73928724367,
  73808834286, 73688230197, 73566912163, 73444880235, 73322134453, 73198674845, 73074501425, 72949614194, 72824013140, 72697698238,
  72570669444, 72442926701, 72314469934, 72185299052, 72055413947, 71924814490, 71793500537, 71661471921, 71528728456, 71395269935,
  71261096129, 71126206787, 70990601633, 70854280367, 70717242663, 70579488169, 70441016505, 70301827264, 70161920007, 70021294267,
  69879949543, 69737885301, 69595100972, 69451595950, 69307369591, 69162421209, 69016750078, 68870355426, 68723236437, 68575392245,
  68426821933, 68277524530, 68127499008, 67976744277, 67825259184, 67673042507, 67520092949, 67366409136, 67211989609, 67056832816,
  66900937106, 66744300718, 66586921771, 66428798248, 66269927979, 66110308620, 65949937617, 65788817092, 65626949213, 65464336028,
  65300979424, 65136881333, 64972043651, 64806468957, 64640158469, 64473114014, 64305337381, 64136830322, 63967594552, 63797631748,
  63626943551, 63455531563, 63283397304, 63110542301, 62936968045, 62762675988, 62587667545, 62411944093, 62235506923, 62058357336,
  61880496594, 61701925921, 61522646503, 61342659437, 61161965831, 60980566755, 60798463238, 60615656270, 60432146802, 60247935744,
  60063023967, 59877412247, 59691101374, 59504092097, 59316385123, 59127981118, 58938880706, 58749085144, 58558596204, 58367414252,
  58175539723, 57982972894, 57789713996, 57595763335, 57401121052, 57205787243, 57009762687, 56813047380, 56615641270, 56417544257,
  56218756193, 56019276880, 55819106070, 55618243597, 55416689110, 55214442205, 55011502426, 54807869402, 54603542566, 54398521296,
  54192805058, 53986393113, 53779285108, 53571480332, 53362977861, 53153776709, 52943875826, 52733274100, 52521970510, 52309963805,
  52097252666, 51883835702, 51669711449, 51454878543, 51239335366, 51023080224, 50806111340, 50588427119, 50370025755, 50150904951,
  49931062741, 49710496970, 49489205214, 49267185266, 49044434474, 48820950480, 48596730369, 48371771414, 48146070687, 47919625121,
  47692431552, 47464486652, 47235786924, 47006328751, 46776108364, 46545121833, 46313365077, 46080833796, 45847523694, 45613430081,
  45378548059, 45142872509, 44906398077, 44669119157, 44431029878, 44192124081, 43952395305, 43711836758, 43470441382, 43228201620,
  42985109499, 42741156591, 42496333967, 42250632146, 42004041040, 41756549880, 41508147169, 41258820489, 41008556434, 40757340453,
  40505156649, 40251987537, 39997813674, 39742613217, 39486361256, 39229028093, 38971219282, 38712942745, 38454185103, 38194927371,
  37935177492, 37674932584, 37414283343, 37153055468, 36891329245, 36629101663, 36366369668, 36103130166, 35839380018, 35575116043,
  35310335014, 35045027757, 34779196858, 34512838950, 34245950615, 33978528387, 33710568745, 33442061928, 33173010508, 32903410803,
  32633259088, 32362551555, 32091277882, 31819440628, 31547035829, 31274059429, 31000507320, 30726375327, 30451659207, 30176354643,
  29900450321, 29623948714, 29346845285, 29069135414, 28790814401, 28511877465, 28232407512, 27952472920, 27671892350, 27390675415,
  27108801836, 26826266113, 26543078033, 26259216508, 25974675744, 25689544859, 25403722659, 25117202964, 24829979498, 24542045824,
  24253395386, 23964021506, 23673934482, 23383110152, 23091541394, 22799220892, 22506159200, 22212330639, 21917727419, 21622360247,
  21326202186, 21029302429, 20731614117, 20433108995, 20133778057, 19833612025, 19532601403, 19230757301, 18928048807, 18624465641,
  18319997261, 18014632788, 17708383533, 17401215481, 17093116777, 16784075232, 16474112588, 16163199695, 15851271170, 15538367561,
  15224462396, 14909518559, 14593561911, 14276532291, 13958465123, 13639286011, 13319016157, 12997626769, 12675097025, 12351411014,
  12026544463, 11700471895, 11373174412, 11044628380, 10714809300, 10383693446, 10051248509, 9717470451, 9382303942, 9045717154,
  8707676527, 8368146328, 8027088362, 7684462850, 7340226236, 6994333095, 6646734088, 6297387769, 5946222274, 5593175804,
  5238181332, 4881165335, 4522047124, 4160738273, 3797140222, 3431147409, 3062628740, 2691443251, 2317428838, 1940395917,
  1560121966, 1176335325, 788704215, 396808171, 0]

private def c170_m0 : List Nat :=
[0, 295716517, 590827123, 885331748, 1179230320, 1472522768, 1765209021, 2057289008, 2348762659, 2639629903,
  2929890671, 3219544892, 3508592497, 3797033416, 4084867580, 4372094919, 4658715365, 4944728848, 5230135300, 5514934653,
  5799126838, 6082711787, 6365689432, 6648059706, 6929822541, 7210977870, 7491525625, 7771465740, 8050798148, 8329522782,
  8607639577, 8885148466, 9162049383, 9438342263, 9714027040, 9989103648, 10263572023, 10537432100, 10810683814, 11083327101,
  11355361897, 11626788137, 11897605758, 12167814697, 12437414890, 12706406273, 12974788784, 13242562361, 13509726940, 13776282460,
  14042228859, 14307566074, 14572294045, 14836412710, 15099922007, 15362821876, 15625112257, 15886793089, 16147864312, 16408325866,
  16668177691, 16927419728, 17186051917, 17444074200, 17701486518, 17958288813, 18214481026, 18470063099, 18725034975, 18979396596,
  19233147904, 19486288843, 19738819356, 19990739387, 20242048879, 20492747776, 20742836023, 20992313563, 21241180342, 21489436305,
  21737081397, 21984115563, 22230538749, 22476350901, 22721551965, 22966141888, 23210120617, 23453488098, 23696244279, 23938389107,
  24179922530, 24420844496, 24661154953, 24900853849, 25139941134, 25378416756, 25616280664, 25853532808, 26090173138, 26326201603,
  26561618154, 26796422741, 27030615315, 27264195826, 27497164226, 27729520466, 27961264498, 28192396273, 28422915743, 28652822861,
  28882117579, 29110799850, 29338869626, 29566326861, 29793171508, 30019403520, 30245022851, 30470029455, 30694423286, 30918204298,
  31141372446, 31363927684, 31585869967, 31807199250, 32027915488, 32248018636, 32467508650, 32686385485, 32904649097, 33122299442,
  33339336475, 33555760153, 33771570433, 33986767270, 34201350622, 34415320445, 34628676696, 34841419332, 35053548311, 35265063590,
  35475965126, 35686252877, 35895926802, 36104986858, 36313433003, 36521265196, 36728483395, 36935087559, 37141077646, 37346453616,
  37551215428, 37755363042, 37958896417, 38161815513, 38364120289, 38565810706, 38766886725, 38967348306, 39167195409, 39366427996,
  39565046028, 39763049466, 39960438272, 40157212408, 40353371836, 40548916518, 40743846417, 40938161496, 41131861717, 41324947044,
  41517417441, 41709272871, 41900513298, 42091138687, 42281149002, 42470544208, 42659324271, 42847489156, 43035038828, 43221973254,
  43408292399, 43593996231, 43779084716, 43963557822, 44147415516, 44330657766, 44513284540, 44695295807, 44876691535, 45057471694,
  45237636253, 45417185181, 45596118449, 45774436028, 45952137888, 46129224000, 46305694336, 46481548868, 46656787568, 46831410409,
  47005417364, 47178808406, 47351583508, 47523742645, 47695285791, 47866212921, 48036524010, 48206219034, 48375297968, 48543760789,
  48711607474, 48878837999, 49045452342, 49211450481, 49376832394, 49541598060, 49705747457, 49869280565, 50032197364, 50194497834,
  50356181955, 50517249709, 50677701076, 50837536038, 50996754578, 51155356677, 51313342319, 51470711486, 51627464162, 51783600331,
  51939119977, 52094023085, 52248309640, 52401979627, 52555033031, 52707469839, 52859290037, 53010493612, 53161080550, 53311050839,
  53460404467, 53609141421, 53757261690, 53904765262, 54051652126, 54197922272, 54343575688, 54488612364, 54633032291, 54776835458,
  54920021855, 55062591473, 55204544303, 55345880336, 55486599564, 55626701977, 55766187567, 55905056326, 56043308246, 56180943319,
  56317961536, 56454362890, 56590147374, 56725314979, 56859865698, 56993799524, 57127116448, 57259816464, 57391899563, 57523365738,
  57654214982, 57784447286, 57914062643, 58043061044, 58171442481, 58299206946, 58426354431, 58552884926, 58678798423, 58804094912,
  58928774383, 59052836826, 59176282230, 59299110585, 59421321879, 59542916100, 59663893236, 59784253273, 59903996198, 60023121996,
  60141630652, 60259522151, 60376796476, 60493453612, 60609493542, 60724916249, 60839721716, 60953909926, 61067480861, 61180434505,
  61292770839, 61404489847, 61515591511, 61626075815, 61735942741, 61845192272, 61953824392, 62061839084, 62169236333, 62276016123,
  62382178438, 62487723264, 62592650586, 62696960390, 62800652663, 62903727391, 63006184562, 63108024165, 63209246188, 63309850620,
  63409837452, 63509206674, 63607958277, 63706092254, 63803608597, 63900507300, 63996788358, 64092451765, 64187497517, 64281925611,
  64375736045, 64468928817, 64561503927, 64653461374, 64744801160, 64835523286, 64925627756, 65015114573, 65103983741, 65192235266,
  65279869155, 65366885415, 65453284054, 65539065082, 65624228508, 65708774344, 65792702602, 65876013295, 65958706437, 66040782042,
  66122240127, 66203080708, 66283303803, 66362909430, 66441897609, 66520268361, 66598021706, 66675157667, 66751676267, 66827577530,
  66902861480, 66977528143, 67051577546, 67125009716, 67197824681, 67270022470, 67341603113, 67412566640, 67482913083, 67552642473,
  67621754843, 67690250227, 67758128659, 67825390174, 67892034807, 67958062594, 68023473573, 68088267781, 68152445256, 68216006036,
  68278950161, 68341277670, 68402988604, 68464083002, 68524560906, 68584422357, 68643667397, 68702296068, 68760308411, 68817704469,
  68874484285, 68930647902, 68986195362, 69041126708, 69095441983, 69149141230, 69202224492, 69254691811, 69306543230, 69357778792,
  69408398539, 69458402513, 69507790755, 69556563306, 69604720207, 69652261499, 69699187221, 69745497412, 69791192110, 69836271353,
  69880735178, 69924583621, 69967816716, 70010434498, 70052437000, 70093824254, 70134596290, 70174753138, 70214294825, 70253221379,
  70291532824, 70329229184, 70366310481, 70402776734, 70438627962, 70473864181, 70508485405, 70542491647, 70575882916, 70608659219,
  70640820561, 70672366945, 70703298370, 70733614833, 70763316328, 70792402846, 70820874374, 70848730897, 70875972395, 70902598845,
  70928610220, 70954006490, 70978787619, 71002953568, 71026504293, 71049439744, 71071759868, 71093464606, 71114553892, 71135027656,
  71154885822, 71174128305, 71192755016, 71210765857, 71228160723, 71244939501, 71261102068, 71276648292, 71291578051, 71305891232,
  71319587733, 71332667464, 71345130345, 71356976302, 71368205271, 71378817196, 71388812029, 71398189730, 71406950265, 71415093610,
  71422619747, 71429528665, 71435820361, 71441494838, 71446552106, 71450992182, 71454815088, 71458020855, 71460609517, 71462581116,
  71463935699, 71464673318, 71464794032, 71464297907, 71463185012, 71461455423, 71459109219, 71456146486, 71452567313, 71448371794,
  71443560027, 71438132115, 71432088164, 71425428285, 71418152592, 71410261203, 71401754239, 71392631826, 71382894091, 71372541167,
  71361573189, 71349990293, 71337792620, 71324980313, 71311553519, 71297512386, 71282857064, 71267587705, 71251704462, 71235207492,
  71218096952, 71200373001, 71182035800, 71163085511, 71143522296, 71123346319, 71102557746, 71081156742, 71059143473, 71036518105,
  71013280806, 70989431743, 70964971083, 70939898993, 70914215640, 70887921190, 70861015810, 70833499664, 70805372918, 70776635735,
  70747288278, 70717330709, 70686763188, 70655585873, 70623798921, 70591402488, 70558396727, 70524781789, 70490557826, 70455724993,
  70420283443, 70384233325, 70347574786, 70310307967, 70272433008, 70233950045, 70194859208, 70155160628, 70114854430, 70073940736,
  70032419662, 69990291320, 69947555816, 69904213252, 69860263723, 69815707320, 69770544128, 69724774226, 69678397687, 69631414577,
  69583824956, 69535628879, 69486826392, 69437417537, 69387402348, 69336780853, 69285553071, 69233719013, 69181278681, 69128232070,
  69074579166, 69020319945, 68965454374, 68909982412, 68853904006, 68797219095, 68739927606, 68682029456, 68623524552, 68564412790,
  68504694053, 68444368212, 68383435128, 68321894646, 68259746600, 68196990810, 68133627084, 68069655212, 68005074973, 67939886128,
  67874088424, 67807681592, 67740665346, 67673039383, 67604803382, 67535957003, 67466499887, 67396431657, 67325751914, 67254460239,
  67182556192, 67110039308, 67036909101, 66963165058, 66888806641, 66813833286, 66738244400, 66662039362, 66585217520, 66507778190,
  66429720655, 66351044162, 66271747922, 66191831105, 66111292840, 66030132212, 65948348259, 65865939969, 65782906275, 65699246052,
  65614958112, 65530041199, 65444493979, 65358315035, 65271502855, 65184055817, 65095972169, 65007253374, 64917900877, 64827916466,
  64737302078, 64646059086, 64554188841, 64461692653, 64368571836, 64274827687, 64180461485, 64085474488, 63989867911, 63893642976,
  63796800887, 63699342828, 63601269965, 63502583418, 63403284262, 63303373607, 63202852598, 63101722253, 62999983543, 62897637530,
  62794685230, 62691127668, 62586965991, 62482201128, 62376833960, 62270865379, 62164296314, 62057127618, 61949360123, 61840994644,
  61732031974, 61622472889, 61512318173, 61401568593, 61290224863, 61178287680, 61065757750, 60952635760, 60838922440, 60724618436,
  60609724279, 60494240543, 60378167783, 60261507083, 60144258495, 60026422544, 59907999734, 59788990548, 59669395448, 59549214874,
  59428449245, 59307098960, 59185164359, 59062645798, 58939543609, 58815858103, 58691589568, 58566738270, 58441304417, 58315288229,
  58188689904, 58061509617, 57933747519, 57805403700, 57676478264, 57546971292, 57416882839, 57286212937, 57154961592, 57023128786,
  56890714475, 56757718550, 56624140915, 56489981449, 56355240005, 56219916409, 56084010459, 55947522442, 55810453047, 55672801890,
  55534568647, 55395752877, 55256354108, 55116371930, 54975805809, 54834655182, 54692920013, 54550599671, 54407693491, 54264200777,
  54120120797, 53975452787, 53830195947, 53684349542, 53537912699, 53390884509, 53243264025, 53095050367, 52946242510, 52796839388,
  52646840006, 52496243214, 52345048160, 52193253721, 52040858614, 51887861510, 51734261033, 51580055761, 51425244343, 51269825257,
  51113796927, 50957157725, 50799905969, 50642040053, 50483558180, 50324458493, 50164739076, 50004398151, 49843433779, 49681843647,
  49519625695, 49356777719, 49193297310, 49029182224, 48864429877, 48699037908, 48533003532, 48366324106, 48198996832, 48031018806,
  47862387047, 47693098449, 47523149775, 47352537694, 47181258756, 47009309387, 46836685895, 46663384418, 46489401093, 46314731754,
  46139372073, 45963317548, 45786563494, 45609105028, 45430937061, 45252054277, 45072451124, 44892121792, 44711060261, 44529260121,
  44346714637, 44163416718, 43979358880, 43794533208, 43608931311, 43422544267, 43235362582, 43047376044, 42858573669, 42668943579,
  42478472845, 42287147297, 42094951236, 41901867085, 41707874854, 41512950483, 41317638311, 41121936598, 40925905183, 40729571312,
  40532840564, 40335711136, 40138176939, 39940240398, 39741899654, 39543152827, 39343998016, 39144428914, 38944447972, 38744053229,
  38543242704, 38342014395, 38140361756, 37938278158, 37735770643, 37532846338, 37329484632, 37125678666, 36921444987, 36716776704,
  36511676356, 36306165632, 36100208757, 35893798587, 35686937614, 35479633265, 35271873335, 35063655394, 34854976974, 34645835597,
  34436228743, 34226158967, 34015623719, 33804615246, 33593130892, 33381173245, 33168739617, 32955837927, 32742454794, 32528571230,
  32314195175, 32099323744, 31884047631, 31668192532, 31451838730, 31234983210, 31017622917, 30799754752, 30581375574, 30362482198,
  30143071395, 29923133987, 29702672557, 29481683734, 29260164097, 29038110176, 28815518447, 28592379145, 28368694838, 28144461841,
  27919676425, 27694334777, 27468426572, 27241954365, 27014914187, 26787301979, 26559113628, 26330344954, 26100991709, 25871049573,
  25640507227, 25409367139, 25177624766, 24945275484, 24712314588, 24478737291, 24244626494, 24010050570, 23774828175, 23538968915,
  23302452505, 23065273440, 22827441500, 22588935591, 22349749912, 22109973575, 21869505379, 21628339137, 21386468566, 21143887221,
  20900588539, 20656565835, 20411829398, 20166355058, 19920135685, 19673163954, 19425450410, 19176969365, 18927713019, 18677692071,
  18426879573, 18175324707, 17922980604, 17669818997, 17415830870, 17161006933, 16905337677, 16648834200, 16391465578, 16133221516,
  15874091459, 15614064513, 15353151974, 15091319812, 14828556155, 14564848797, 14300219463, 14034638985, 13768041960, 13500468917,
  13231893363, 12962278161, 12691649148, 12419946140, 12147204536, 11873349914, 11598403448, 11322336317, 11045127668, 10766761559,
  10487213682, 10206458523, 9924477148, 9641245881, 9356740179, 9070936271, 8783801798, 8495332669, 8205473498, 7914192394,
  7621455733, 7327227709, 7031470050, 6734142890, 6435202583, 6134603599, 5832296488, 5528239677, 5222361162, 4914598987,
  4604885944, 4293148307, 3979305150, 3663267772, 3344937287, 3024207743, 2700947568, 2375015200, 2046247770, 1714454668,
  1379411942, 1040845782, 698420828, 351709452, 0]

private def c170_out : List Nat :=
[0, 291151574, 581702833, 871653749, 1161004293, 1449754438, 1737904155, 2025453416, 2312402193, 2598750458,
  2884498182, 3169645339, 3454191900, 3738137837, 4021483123, 4304227731, 4586371632, 4867914800, 5148857207, 5429198825,
  5708939628, 5988079588, 6266618678, 6544556872, 6821894142, 7098630461, 7374765803, 7650300141, 7925233448, 8199565698,
  8473296865, 8746426922, 9018955842, 9290883600, 9562210169, 9832935524, 10103059638, 10372582486, 10641504042, 10909824280,
  11177543174, 11444660700, 11711176831, 11977091543, 12242404810, 12507116607, 12771226909, 13034735691, 13297642929, 13559948597,
  13821652671, 14082755127, 14343255940, 14603155085, 14862452539, 15121148277, 15379242276, 15636734511, 15893624959, 16149913596,
  16405600398, 16660685342, 16915168405, 17169049563, 17422328793, 17675006072, 17927081378, 18178554687, 18429425977, 18679695225,
  18929362409, 19178427506, 19426890494, 19674751351, 19922010055, 20168666584, 20414720917, 20660173031, 20905022906, 21149270519,
  21392915850, 21635958877, 21878399579, 22120237936, 22361473926, 22602107529, 22842138724, 23081567490, 23320393808, 23558617656,
  23796239015, 24033257865, 24269674186, 24505487958, 24740699161, 24975307776, 25209313783, 25442717163, 25675517896, 25907715963,
  26139311346, 26370304025, 26600693981, 26830481196, 27059665651, 27288247327, 27516226206, 27743602269, 27970375498, 28196545875,
  28422113382, 28647078000, 28871439712, 29095198499, 29318354344, 29540907228, 29762857134, 29984204045, 30204947942, 30425088808,
  30644626625, 30863561376, 31081893043, 31299621609, 31516747056, 31733269367, 31949188524, 32164504510, 32379217307, 32593326898,
  32806833266, 33019736393, 33232036262, 33443732855, 33654826156, 33865316146, 34075202809, 34284486127, 34493166083, 34701242659,
  34908715839, 35115585605, 35321851940, 35527514826, 35732574246, 35937030184, 36140882622, 36344131542, 36546776928, 36748818763,
  36950257029, 37151091710, 37351322789, 37550950249, 37749974072, 37948394243, 38146210744, 38343423558, 38540032669, 38736038061,
  38931439717, 39126237620, 39320431754, 39514022103, 39707008651, 39899391381, 40091170278, 40282345325, 40472916507, 40662883808,
  40852247212, 41041006704, 41229162268, 41416713890, 41603661554, 41790005245, 41975744948, 42160880648, 42345412331, 42529339982,
  42712663587, 42895383132, 43077498603, 43259009985, 43439917266, 43620220431, 43799919468, 43979014363, 44157505103, 44335391675,
  44512674067, 44689352266, 44865426260, 45040896037, 45215761585, 45390022892, 45563679947, 45736732739, 45909181256, 46081025488,
  46252265424, 46422901053, 46592932366, 46762359352, 46931182002, 47099400306, 47267014255, 47434023840, 47600429052, 47766229882,
  47931426322, 48096018364, 48260006000, 48423389222, 48586168022, 48748342394, 48909912330, 49070877824, 49231238870, 49390995461,
  49550147590, 49708695253, 49866638443, 50023977156, 50180711386, 50336841128, 50492366378, 50647287131, 50801603383, 50955315130,
  51108422368, 51260925094, 51412823304, 51564116995, 51714806164, 51864890809, 52014370927, 52163246515, 52311517571, 52459184094,
  52606246081, 52752703531, 52898556442, 53043804813, 53188448643, 53332487930, 53475922674, 53618752873, 53760978527, 53902599636,
  54043616198, 54184028214, 54323835682, 54463038603, 54601636976, 54739630801, 54877020078, 55013804807, 55149984987, 55285560618,
  55420531700, 55554898233, 55688660216, 55821817649, 55954370531, 56086318862, 56217662640, 56348401865, 56478536536, 56608066652,
  56736992211, 56865313212, 56993029652, 57120141530, 57246648842, 57372551586, 57497849759, 57622543357, 57746632377, 57870116813,
  57992996661, 58115271916, 58236942572, 58358008622, 58478470059, 58598326875, 58717579061, 58836226609, 58954269508, 59071707748,
  59188541317, 59304770202, 59420394392, 59535413873, 59649828631, 59763638653, 59876843924, 59989444429, 60101440154, 60212831083,
  60323617202, 60433798495, 60543374946, 60652346540, 60760713262, 60868475096, 60975632027, 61082184040, 61188131120, 61293473252,
  61398210422, 61502342615, 61605869817, 61708792014, 61811109193, 61912821341, 62013928445, 62114430493, 62214327474, 62313619376,
  62412306189, 62510387902, 62607864506, 62704735992, 62801002351, 62896663575, 62991719658, 63086170592, 63180016372, 63273256992,
  63365892448, 63457922736, 63549347853, 63640167797, 63730382565, 63819992157, 63908996573, 63997395813, 64085189879, 64172378772,
  64258962496, 64344941054, 64430314451, 64515082692, 64599245783, 64682803731, 64765756544, 64848104230, 64929846799, 65010984260,
  65091516625, 65171443905, 65250766112, 65329483260, 65407595363, 65485102435, 65562004493, 65638301552, 65713993630, 65789080744,
  65863562913, 65937440156, 66010712493, 66083379944, 66155442531, 66226900276, 66297753202, 66368001332, 66437644690, 66506683300,
  66575117188, 66642946379, 66710170900, 66776790778, 66842806040, 66908216714, 66973022829, 67037224414, 67100821498, 67163814111,
  67226202284, 67287986047, 67349165431, 67409740468, 67469711189, 67529077626, 67587839811, 67645997777, 67703551556, 67760501180,
  67816846682, 67872588094, 67927725449, 67982258780, 68036188119, 68089513498, 68142234950, 68194352506, 68245866199, 68296776059,
  68347082118, 68396784406, 68445882954, 68494377791, 68542268947, 68589556450, 68636240327, 68682320606, 68727797314, 68772670476,
  68816940116, 68860606258, 68903668925, 68946128138, 68987983918, 69029236284, 69069885254, 69109930844, 69149373069, 69188211943,
  69226447478, 69264079683, 69301108568, 69337534138, 69373356399, 69408575353, 69443191000, 69477203338, 69510612363, 69543418069,
  69575620446, 69607219483, 69638215165, 69668607474, 69698396390, 69727581889, 69756163943, 69784142523, 69811517594, 69838289118,
  69864457053, 69890021354, 69914981970, 69939338846, 69963091923, 69986241137, 70008786418, 70030727691, 70052064876, 70072797887,
  70092926631, 70112451008, 70131370913, 70149686232, 70167396843, 70184502618, 70201003417, 70216899093, 70232189506, 70246874527,
  70260954037, 70274427929, 70287296105, 70299558475, 70311214957, 70322265476, 70332709967, 70342548371, 70351780637, 70360406722,
  70368426589, 70375840208, 70382647557, 70388848621, 70394443390, 70399431861, 70403814038, 70407589930, 70410759554, 70413322930,
  70415280085, 70416631051, 70417375867, 70417514577, 70417047231, 70415973883, 70414294592, 70412009422, 70409118441, 70405621722,
  70401519342, 70396811382, 70391497926, 70385579064, 70379054887, 70371925492, 70364190978, 70355851448, 70346907008, 70337357767,
  70327203838, 70316445336, 70305082378, 70293115084, 70280543578, 70267367986, 70253588434, 70239205051, 70224217968, 70208627318,
  70192433235, 70175635854, 70158235312, 70140231748, 70121625301, 70102416111, 70082604319, 70062190067, 70041173497, 70019554752,
  69997333975, 69974511309, 69951086897, 69927060882, 69902433406, 69877204611, 69851374640, 69824943633, 69797911730, 69770279071,
  69742045793, 69713212034, 69683777929, 69653743612, 69623109215, 69591874869, 69560040702, 69527606840, 69494573411, 69460940545,
  69426708369, 69391877008, 69356446583, 69320417211, 69283789006, 69246562079, 69208736535, 69170312480, 69131290014, 69091669234,
  69051450230, 69010633089, 68969217892, 68927204714, 68884593627, 68841384696, 68797577980, 68753173533, 68708171402, 68662571628,
  68616374247, 68569579286, 68522186768, 68474196708, 68425609116, 68376423993, 68326641333, 68276261121, 68225283335, 68173707944,
  68121534908, 68068764178, 68015395696, 67961429394, 67906865195, 67851703011, 67795942745, 67739584288, 67682627522, 67625072317,
  67566918531, 67508166010, 67448814588, 67388864086, 67328314313, 67267165063, 67205416117, 67143067242, 67080118190, 67016568698,
  66952418488, 66887667264, 66822314716, 66756360515, 66689804314, 66622645749, 66554884436, 66486519972, 66417551934, 66347979877,
  66277803335, 66207021820, 66135634818, 66063641793, 65991042182, 65917835396, 65844020817, 65769597798, 65694565662, 65618923701,
  65542671173, 65465807300, 65388331268, 65310242222, 65231539267, 65152221463, 65072287823, 64991737310, 64910568833, 64828781243,
  64746373327, 64663343803, 64579691314, 64495414418, 64410511578, 64324981149, 64238821353, 64152033611, 64064619326, 63976580243,
  63887918259, 63798634703, 63708730887, 63618208078, 63527067550, 63435310560, 63342938345, 63249952124, 63156353071, 63062142369,
  62967321182, 62871890656, 62775851917, 62679206046, 62581954080, 62484097091, 62385636186, 62286572344, 62186906499, 62086639676,
  61985772854, 61884307020, 61782243284, 61679582539, 61576325630, 61472473413, 61368026781, 61262986550, 61157353518, 61051128464,
  60944312147, 60836905307, 60728908694, 60620323039, 60511149024, 60401387311, 60291038572, 60180103460, 60068582672, 59956476821,
  59843786404, 59730511963, 59616654020, 59502213626, 59387190802, 59271586040, 59155399813, 59038632571, 58921284745, 58803356743,
  58684848954, 58565761745, 58446095427, 58325850323, 58205026736, 58083624946, 57961645212, 57839087769, 57715952795, 57592240482,
  57467950997, 57343084487, 57217641073, 57091620817, 56965023794, 56837850056, 56710099630, 56581772520, 56452868704, 56323388136,
  56193330745, 56062696393, 55931484957, 55799696290, 55667330217, 55534386536, 55400865020, 55266765929, 55132089925, 54996836598,
  54861005599, 54724596459, 54587608682, 54450041831, 54311895348, 54173168644, 54033861657, 53893973731, 53753504177, 53612452273,
  53470817264, 53328598361, 53185794739, 53042405639, 52898430164, 52753867381, 52608716320, 52462976077, 52316645603, 52169723810,
  52022209678, 51874102036, 51725400007, 51576102446, 51426208047, 51275715459, 51124623284, 50972930077, 50820634466, 50667734905,
  50514229797, 50360117493, 50205396289, 50050064557, 49894120479, 49737562177, 49580387713, 49422595289, 49264182944, 49105148346,
  48945489413, 48785203921, 48624289440, 48462743706, 48300564115, 48137748287, 47974293416, 47810196839, 47645455739, 47480067192,
  47314028198, 47147335631, 46979986235, 46811976660, 46643303437, 46473962974, 46303951559, 46133265311, 45961900350, 45789852491,
  45617117387, 45443690518, 45269567181, 45094742475, 44919211293, 44742968302, 44566007932, 44388324355, 44209911533, 44030763040,
  43850872123, 43670231673, 43488834190, 43306671742, 43123735921, 42940017788, 42755507833, 42570195827, 42384070769, 42197120765,
  42009332870, 41820692897, 41631185132, 41440791981, 41249493438, 41057265428, 40864649618, 40671644266, 40478309212, 40284671702,
  40090637315, 39896204248, 39701366412, 39506126232, 39310481849, 39114431383, 38917972933, 38721100192, 38523815611, 38326117230,
  38128003066, 37929471118, 37730514841, 37531127604, 37331316451, 37131088507, 36930423162, 36729313557, 36527776240, 36325804318,
  36123400331, 35920585969, 35717325456, 35513611648, 35309447036, 35104839049, 34899775481, 34694253902, 34488271843, 34281826827,
  34074916335, 33867542920, 33659704034, 33451391923, 33242603931, 33033342646, 32823605379, 32613400050, 32402713278, 32191526075,
  31979846381, 31767671312, 31555091560, 31341932822, 31128275381, 30914116223, 30699452291, 30484280488, 30268597672, 30052400658,
  29835686216, 29618445169, 29400680100, 29182387638, 28963564362, 28744206802, 28524311434, 28303868493, 28082880547, 27861343911,
  27639254856, 27416609570, 27193397726, 26969621880, 26745278063, 26520362216, 26294870226, 26068797913, 25842141030, 25614895255,
  25387049270, 25158605543, 24929559531, 24699906610, 24469642075, 24238761140, 24007346705, 23775467142, 23542941108, 23309778209,
  23075958161, 22841475457, 22606339878, 22370530330, 22134041013, 21896961037, 21659189203, 21420719323, 21181545113, 20941660130,
  20701057809, 20459731466, 20217691390, 19974913411, 19731390399, 19487115029, 19242097847, 18996313163, 18749753178, 18502428591,
  18254312454, 18005453949, 17755806207, 17505340961, 17254049195, 17001921619, 16748948724, 16495141608, 16240469347, 15984921646,
  15728487950, 15471157365, 15212941187, 14953805386, 14693738090, 14432727094, 14170794122, 13907910005, 13644009342, 13379132661,
  13113253468, 12846334628, 12578401976, 12309395329, 12039350086, 11768191825, 11495941720, 11222570950, 10948058662, 10672388914,
  10395537398, 10117478601, 9838193587, 9557658681, 9275849340, 8992741793, 8708303681, 8422530914, 8135368104, 7846783361,
  7556743061, 7265211398, 6972150100, 6677519302, 6381275356, 6083372734, 5783761984, 5482401534, 5179219381, 4874153567,
  4567136885, 4258095609, 3946948813, 3633607796, 3317973672, 2999940489, 2679376675, 2356140669, 2030069600, 1700972860,
  1368626495, 1032756697, 693028105, 349013091, 0]

private def c171_out : List Nat :=
[0, 288415554, 576235205, 863458940, 1150086746, 1436118608, 1721554513, 2006394448, 2290638399, 2574286353,
  2857338297, 3139794217, 3421654099, 3702917931, 3983585699, 4263657390, 4543132990, 4822012486, 5100295866, 5377983115,
  5655074221, 5931569171, 6207467952, 6482770551, 6757476954, 7031587149, 7305101123, 7578018863, 7850340356, 8122065590,
  8393194552, 8663727229, 8933663608, 9203003677, 9471747423, 9739894833, 10007445896, 10274400598, 10540758927, 10806520871,
  11071686418, 11336255555, 11600228271, 11863604553, 12126384389, 12388567767, 12650154674, 12911145099, 13171539031, 13431336457,
  13690537365, 13949141744, 14207149582, 14464560868, 14721375590, 14977593736, 15233215296, 15488240257, 15742668609, 15996500340,
  16249735439, 16502373895, 16754415697, 17005860834, 17256709295, 17506961070, 17756616147, 18005674516, 18254136166, 18502001087,
  18749269268, 18995940698, 19242015367, 19487493265, 19732374382, 19976658707, 20220346231, 20463436943, 20705930833, 20947827892,
  21189128110, 21429831476, 21669937981, 21909447616, 22148360371, 22386676236, 22624395202, 22861517259, 23098042399, 23333970611,
  23569301887, 23804036217, 24038173593, 24271714005, 24504657444, 24737003902, 24968753369, 25199905837, 25430461296, 25660419739,
  25889781156, 26118545538, 26346712877, 26574283165, 26801256392, 27027632551, 27253411632, 27478593627, 27703178528, 27927166326,
  28150557013, 28373350580, 28595547019, 28817146322, 29038148479, 29258553483, 29478361325, 29697571996, 29916185488, 30134201792,
  30351620900, 30568442803, 30784667493, 31000294961, 31215325198, 31429758195, 31643593943, 31856832434, 32069473659, 32281517609,
  32492964275, 32703813648, 32914065719, 33123720478, 33332777917, 33541238027, 33749100798, 33956366222, 34163034289, 34369104989,
  34574578314, 34779454254, 34983732800, 35187413942, 35390497671, 35592983978, 35794872853, 35996164287, 36196858270, 36396954793,
  36596453847, 36795355422, 36993659508, 37191366096, 37388475177, 37584986742, 37780900781, 37976217285, 38170936244, 38365057649,
  38558581491, 38751507761, 38943836449, 39135567547, 39326701045, 39517236934, 39707175206, 39896515851, 40085258861, 40273404227,
  40460951940, 40647901992, 40834254374, 41020009078, 41205166095, 41389725417, 41573687036, 41757050944, 41939817133, 42121985595,
  42303556322, 42484529307, 42664904542, 42844682020, 43023861734, 43202443676, 43380427840, 43557814219, 43734602806, 43910793594,
  44086386577, 44261381749, 44435779104, 44609578636, 44782780339, 44955384207, 45127390235, 45298798418, 45469608750, 45639821227,
  45809435843, 45978452594, 46146871476, 46314692484, 46481915614, 46648540863, 46814568226, 46979997700, 47144829282, 47309062968,
  47472698755, 47635736641, 47798176622, 47960018697, 48121262863, 48281909118, 48441957460, 48601407887, 48760260398, 48918514991,
  49076171665, 49233230419, 49389691252, 49545554164, 49700819154, 49855486222, 50009555367, 50163026590, 50315899890, 50468175268,
  50619852724, 50770932259, 50921413873, 51071297568, 51220583344, 51369271202, 51517361144, 51664853171, 51811747284, 51958043485,
  52103741775, 52248842157, 52393344632, 52537249201, 52680555867, 52823264632, 52965375497, 53106888465, 53247803538, 53388120717,
  53527840005, 53666961404, 53805484916, 53943410543, 54080738287, 54217468149, 54353600132, 54489134237, 54624070465, 54758408819,
  54892149299, 55025291907, 55157836644, 55289783510, 55421132506, 55551883633, 55682036891, 55811592279, 55940549797, 56068909444,
  56196671220, 56323835122, 56450401149, 56576369299, 56701739569, 56826511955, 56950686454, 57074263062, 57197241774, 57319622584,
  57441405486, 57562590474, 57683177539, 57803166674, 57922557869, 58041351115, 58159546400, 58277143714, 58394143044, 58510544378,
  58626347703, 58741553006, 58856160272, 58970169488, 59083580639, 59196393711, 59308608689, 59420225558, 59531244302, 59641664907,
  59751487357, 59860711637, 59969337732, 60077365626, 60184795305, 60291626754, 60397859958, 60503494902, 60608531573, 60712969956,
  60816810037, 60920051803, 61022695242, 61124740340, 61226187085, 61327035466, 61427285471, 61526937089, 61625990310, 61724445124,
  61822301521, 61919559493, 62016219031, 62112280128, 62207742777, 62302606971, 62396872704, 62490539972, 62583608770, 62676079093,
  62767950939, 62859224305, 62949899190, 63039975592, 63129453511, 63218332948, 63306613903, 63394296378, 63481380376, 63567865900,
  63653752954, 63739041543, 63823731673, 63907823349, 63991316579, 64074211370, 64156507731, 64238205671, 64319305200, 64399806329,
  64479709069, 64559013432, 64637719431, 64715827079, 64793336391, 64870247382, 64946560067, 65022274463, 65097390587, 65171908456,
  65245828088, 65319149502, 65391872718, 65463997756, 65535524637, 65606453381, 65676784011, 65746516548, 65815651016, 65884187438,
  65952125838, 66019466241, 66086208672, 66152353155, 66217899717, 66282848384, 66347199182, 66410952138, 66474107280, 66536664635,
  66598624231, 66659986096, 66720750257, 66780916744, 66840485585, 66899456808, 66957830442, 67015606516, 67072785058, 67129366097,
  67185349661, 67240735778, 67295524477, 67349715786, 67403309732, 67456306343, 67508705645, 67560507666, 67611712431, 67662319967,
  67712330298, 67761743449, 67810559444, 67858778306, 67906400058, 67953424721, 67999852316, 68045682863, 68090916381, 68135552887,
  68179592398, 68223034929, 68265880495, 68308129109, 68349780782, 68390835524, 68431293343, 68471154246, 68510418238, 68549085323,
  68587155502, 68624628774, 68661505137, 68697784586, 68733467114, 68768552711, 68803041366, 68836933064, 68870227788, 68902925518,
  68935026231, 68966529902, 68997436501, 69027745996, 69057458351, 69086573527, 69115091481, 69143012166, 69170335530, 69197061519,
  69223190072, 69248721125, 69273654608, 69297990447, 69321728562, 69344868868, 69367411274, 69389355682, 69410701988, 69431450081,
  69451599843, 69471151148, 69490103862, 69508457842, 69526212936, 69543369000, 69559925900, 69575883510, 69591241715, 69606000412,
  69620159505, 69633718907, 69646678538, 69659038326, 69670798207, 69681958123, 69692518024, 69702477868, 69711837618, 69720597246,
  69728756728, 69736316049, 69743275198, 69749634172, 69755392973, 69760551609, 69765110094, 69769068446, 69772426691, 69775184858,
  69777342983, 69778901107, 69779859277, 69780217543, 69779975961, 69779134590, 69777693495, 69775652744, 69773012409, 69769772567,
  69765933297, 69761494682, 69756456810, 69750819771, 69744583659, 69737748570, 69730314605, 69722281866, 69713650459, 69704420493,
  69694592078, 69684165327, 69673140357, 69661517287, 69649296235, 69636477322, 69623060672, 69609046409, 69594434660, 69579225551,
  69563419212, 69547015772, 69530015362, 69512418114, 69494224160, 69475433632, 69456046664, 69436063389, 69415483941, 69394308454,
  69372537061, 69350169896, 69327207091, 69303648779, 69279495092, 69254746161, 69229402115, 69203463084, 69176929197, 69149800579,
  69122077356, 69093759651, 69064847587, 69035341283, 69005240856, 68974546423, 68943258101, 68911376008, 68878900262, 68845830975,
  68812168258, 68777912217, 68743062956, 68707620573, 68671585164, 68634956822, 68597735637, 68559921694, 68521515073, 68482515849,
  68442924092, 68402739867, 68361963233, 68320594244, 68278632949, 68236079390, 68192933603, 68149195619, 68104865461, 68059943147,
  68014428686, 67968322084, 67921623340, 67874332443, 67826449377, 67777974116, 67728906626, 67679246866, 67628994785, 67578150324,
  67526713413, 67474683974, 67422061920, 67368847152, 67315039562, 67260639032, 67205645432, 67150058623, 67093878452, 67037104755,
  66979737357, 66921776068, 66863220688, 66804071001, 66744326779, 66683987779, 66623053744, 66561524402, 66499399465, 66436678629,
  66373361575, 66309447965, 66244937444, 66179829640, 66114124160, 66047820594, 65980918510, 65913417456, 65845316959, 65776616523,
  65707315629, 65637413733, 65566910265, 65495804630, 65424096204, 65351784335, 65278868341, 65205347508, 65131221089, 65056488302,
  64981148329, 64905200312, 64828643352, 64751476506, 64673698785, 64595309150, 64516306509, 64436689712, 64356457547, 64275608732,
  64194141912, 64112055647, 64029348404, 63946018542, 63862064289, 63777487039, 63692288168, 63606469032, 63520031331, 63432976913,
  63345307064, 63257023052, 63168126101, 63078617443, 62988498291, 62897769840, 62806433268, 62714489708, 62621940302, 62528786172,
  62435028424, 62340668144, 62245706374, 62150144112, 62053982390, 61957222277, 61859864714, 61761910596, 61663360912, 61564216602,
  61464478617, 61364148029, 61263225695, 61161712424, 61059609035, 60956916387, 60853635262, 60749766422, 60645310612, 60540268556,
  60434640961, 60328428545, 60221632005, 60114251989, 60006289127, 59897744059, 59788617407, 59678909834, 59568621923, 59457754140,
  59346306997, 59234280984, 59121677121, 59008495400, 58894736285, 58780400218, 58665487621, 58549998896, 58433934423, 58317294563,
  58200079654, 58082289980, 57963925837, 57844987501, 57725475225, 57605389242, 57484729761, 57363496934, 57241690926, 57119311881,
  56996359920, 56872835140, 56748737577, 56624067283, 56498824286, 56373008590, 56246620174, 56119658994, 55992124981, 55864018041,
  55735338015, 55606084758, 55476258101, 55345857847, 55214883775, 55083335635, 54951213664, 54818518498, 54685249709, 54551406927,
  54416989665, 54281997408, 54146429701, 54010285967, 53873565599, 53736268516, 53598394044, 53459941478, 53320910079, 53181299076,
  53041107663, 52900335001, 52758980315, 52617042693, 52474521187, 52331414812, 52187722650, 52043443639, 51898576676, 51753120729,
  51607074613, 51460437438, 51313208045, 51165385116, 51016967289, 50867953155, 50718341258, 50568130215, 50417318471, 50265904418,
  50113886398, 49961262698, 49808031681, 49654191521, 49499740332, 49344676169, 49188997226, 49032701535, 48875786758, 48718250807,
  48560091453, 48401306261, 48241892963, 48081848951, 47921171840, 47759858823, 47597907234, 47435314254, 47272076958, 47108192345,
  46943657290, 46778468536, 46612622735, 46446116421, 46278946003, 46111107773, 45942597855, 45773412372, 45603547146, 45432997837,
  45261759933, 45089828739, 44917199365, 44743866715, 44569825469, 44395070070, 44219594706, 44043393354, 43866459608, 43688786734,
  43510367646, 43331194869, 43151260497, 42970556152, 42789072927, 42606801347, 42423731223, 42239851598, 42055150627, 41869615420,
  41683231851, 41495984276, 41307855182, 41118824657, 40928868745, 40738526763, 40547796980, 40356677656, 40165228630, 39973477148,
  39781328789, 39588781750, 39395829942, 39202475790, 39008717435, 38814552997, 38619980575, 38424993862, 38229595309, 38033782955,
  37837554819, 37640908899, 37443838649, 37246337440, 37048412314, 36850070398, 36651291081, 36452067504, 36252416214, 36052330320,
  35851812361, 35650884026, 35449509540, 35247681759, 35045403175, 34842681215, 34639503674, 34435868122, 34231772091, 34027213103,
  33822188638, 33616701251, 33410748392, 33204322308, 32997420343, 32790045085, 32582193845, 32373874544, 32165073800, 31955772625,
  31745978958, 31535689916, 31324996192, 31113723482, 30901952069, 30689678938, 30476901034, 30263615258, 30049818469, 29835507482,
  29620679068, 29405324048, 29189445007, 28973038573, 28756101325, 28538629793, 28320620453, 28102063539, 27882961621, 27663311013,
  27443107986, 27222348727, 27001022911, 26779133093, 26556675304, 26333645484, 26110039521, 25885853236, 25661082380, 25435722633,
  25209762676, 24983204977, 24756044993, 24528278100, 24299899593, 24070904685, 23841376277, 23611382742, 23380742736, 23149465865,
  22917531844, 22684935167, 22451685616, 22217762095, 21983158805, 21747964856, 21512079049, 21275495196, 21038207014, 20800208058,
  20561491765, 20322051450, 20081897402, 19841005451, 19599368466, 19356979123, 19113847968, 18869949312, 18625275355, 18379836796,
  18133606687, 17886634210, 17638872496, 17390293278, 17140887539, 16890645991, 16639559124, 16387638036, 16134851803, 15881190130,
  15626642462, 15371197905, 15114867755, 14857617982, 14599436714, 14340311745, 14080264800, 13819266710, 13557252074, 13294261420,
  13030268255, 12765235442, 12499188818, 12232068199, 11963908984, 11694636751, 11424272674, 11152787932, 10880161672, 10606377951,
  10331412462, 10055239692, 9777840705, 9499191826, 9219268513, 8938046994, 8655494909, 8371608169, 8086331387, 7799632672,
  7511478400, 7221832765, 6930657495, 6637912724, 6343554805, 6047538210, 5749813488, 5450339066, 5149042940, 4845863154,
  4540732500, 4233577252, 3924316484, 3612861495, 3299113398, 2982966243, 2664288457, 2342938478, 2018753437, 1691542724,
  1361082387, 1027098616, 689256051, 347127064, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 964 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 834 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117921738 118835860 1000000 tailC_130_1024 834 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 762271051164 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    762271051164 * 914122 ^ 300 ≤ 2 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 964, (runPrimalTours 964 130 1024 300 (gsInitList180 964)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 964) (b := 130) (epsP := 1024) (s_sub_b := 834) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117921738) (bp := 118835860) (p := 914122) (q := 1000000)
    (D := 1000000000) (A := 762271051164) (B := 2) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 964 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 794) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 964 170 44000 6 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 794) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 964 170 44000 20 u130 = c170_out := by
  have ha0 : runPrimalTours 964 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 964 170 44000 20 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 964 170 44000 t u130) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 964 170 44000 14 6 u130).trans
        ((congrArg (runPrimalTours 964 170 44000 6) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 964 171 44000 7 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 793) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 964 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 964 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 287028209 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 964 W14_D_FIN W14_EPS_172 (runCone 964 w14OuterCone c171_out) = 287028209 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 287028209 D24 (51880191 * 51880191) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 964 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 964 964 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 964 964 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 964, (gsSchedUQ24_180 964 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 964 w14OuterStages = (runPrimalTours 964 171 W14_EPS_172 7 (runPrimalTours 964 170 W14_EPS_172 20 (runPrimalTours 964 130 W14_EPS_PRE 300 (gsInitList180 964)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 964 w14OuterStages = (runPrimalTours 964 171 44000 7 (runPrimalTours 964 170 44000 20 (runPrimalTours 964 130 1024 300 (gsInitList180 964)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 964, (runPrimalTours 964 170 44000 20 (runPrimalTours 964 130 1024 300 (gsInitList180 964))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 964 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 964) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 964) (le_refl 964)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 964) (le_refl 964)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 287028209 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 964 W14_D_FIN W14_EPS_172
            (runCone 964 w14OuterCone (gsSchedUQ24_180 964 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 964 W14_D_FIN W14_EPS_172 (runCone 964 w14OuterCone c171_out) := hmono_n
      _ = 287028209 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((287028209 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((51880191 * 51880191 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
