import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 1000` Hermite Multiplier (`gamma = 72083665 / 10000 = 7208.366500`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 170x23 -> 171x4` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `298063726` (`gamma_exact = 7208.320439 <= 7208.366500`).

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
def W14_GAMMA_NUM : Nat := 72083665
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 170 23 W14_EPS_172
  , .primal 171 4 W14_EPS_172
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
[0, 2523362112, 5041672448, 7554931008, 10063137792, 12566292800, 15064396032, 17557447488, 20045447168, 22528395072,
  25006291200, 27479135552, 29946928128, 32409668928, 34867357952, 37319995200, 39767580672, 42210114368, 44647596288, 47080026432,
  49507404800, 51929731392, 54347006208, 56759229248, 59166400512, 61568520000, 63965587712, 66357603648, 68744567808, 71126480192,
  73503340800, 75875149632, 78241906688, 80603611968, 82960265472, 85311867200, 87658417152, 89999915328, 92336361728, 94667756352,
  96994099200, 99315390272, 101631629568, 103942817088, 106248952832, 108550036800, 110846068992, 113137049408, 115422978048, 117703854912,
  119979680000, 122250453312, 124516174848, 126776844608, 129032462592, 131283028800, 133528543232, 135769005888, 138004416768, 140234775872,
  142460083200, 144680338752, 146895542528, 149105694528, 151310794752, 153510843200, 155705839872, 157895784768, 160080677888, 162260519232,
  164435308800, 166605046592, 168769732608, 170929366848, 173083949312, 175233480000, 177377958912, 179517386048, 181651761408, 183781084992,
  185905356800, 188024576832, 190138745088, 192247861568, 194351926272, 196450939200, 198544900352, 200633809728, 202717667328, 204796473152,
  206870227200, 208938929472, 211002579968, 213061178688, 215114725632, 217163220800, 219206664192, 221245055808, 223278395648, 225306683712,
  227329920000, 229348104512, 231361237248, 233369318208, 235372347392, 237370324800, 239363250432, 241351124288, 243333946368, 245311716672,
  247284435200, 249252101952, 251214716928, 253172280128, 255124791552, 257072251200, 259014659072, 260952015168, 262884319488, 264811572032,
  266733772800, 268650921792, 270563019008, 272470064448, 274372058112, 276269000000, 278160890112, 280047728448, 281929515008, 283806249792,
  285677932800, 287544564032, 289406143488, 291262671168, 293114147072, 294960571200, 296801943552, 298638264128, 300469532928, 302295749952,
  304116915200, 305933028672, 307744090368, 309550100288, 311351058432, 313146964800, 314937819392, 316723622208, 318504373248, 320280072512,
  322050720000, 323816315712, 325576859648, 327332351808, 329082792192, 330828180800, 332568517632, 334303802688, 336034035968, 337759217472,
  339479347200, 341194425152, 342904451328, 344609425728, 346309348352, 348004219200, 349694038272, 351378805568, 353058521088, 354733184832,
  356402796800, 358067356992, 359726865408, 361381322048, 363030726912, 364675080000, 366314381312, 367948630848, 369577828608, 371201974592,
  372821068800, 374435111232, 376044101888, 377648040768, 379246927872, 380840763200, 382429546752, 384013278528, 385591958528, 387165586752,
  388734163200, 390297687872, 391856160768, 393409581888, 394957951232, 396501268800, 398039534592, 399572748608, 401100910848, 402624021312,
  404142080000, 405655086912, 407163042048, 408665945408, 410163796992, 411656596800, 413144344832, 414627041088, 416104685568, 417577278272,
  419044819200, 420507308352, 421964745728, 423417131328, 424864465152, 426306747200, 427743977472, 429176155968, 430603282688, 432025357632,
  433442380800, 434854352192, 436261271808, 437663139648, 439059955712, 440451720000, 441838432512, 443220093248, 444596702208, 445968259392,
  447334764800, 448696218432, 450052620288, 451403970368, 452750268672, 454091515200, 455427709952, 456758852928, 458084944128, 459405983552,
  460721971200, 462032907072, 463338791168, 464639623488, 465935404032, 467226132800, 468511809792, 469792435008, 471068008448, 472338530112,
  473604000000, 474864418112, 476119784448, 477370099008, 478615361792, 479855572800, 481090732032, 482320839488, 483545895168, 484765899072,
  485980851200, 487190751552, 488395600128, 489595396928, 490790141952, 491979835200, 493164476672, 494344066368, 495518604288, 496688090432,
  497852524800, 499011907392, 500166238208, 501315517248, 502459744512, 503598920000, 504733043712, 505862115648, 506986135808, 508105104192,
  509219020800, 510327885632, 511431698688, 512530459968, 513624169472, 514712827200, 515796433152, 516874987328, 517948489728, 519016940352,
  520080339200, 521138686272, 522191981568, 523240225088, 524283416832, 525321556800, 526354644992, 527382681408, 528405666048, 529423598912,
  530436480000, 531444309312, 532447086848, 533444812608, 534437486592, 535425108800, 536407679232, 537385197888, 538357664768, 539325079872,
  540287443200, 541244754752, 542197014528, 543144222528, 544086378752, 545023483200, 545955535872, 546882536768, 547804485888, 548721383232,
  549633228800, 550540022592, 551441764608, 552338454848, 553230093312, 554116680000, 554998214912, 555874698048, 556746129408, 557612508992,
  558473836800, 559330112832, 560181337088, 561027509568, 561868630272, 562704699200, 563535716352, 564361681728, 565182595328, 565998457152,
  566809267200, 567615025472, 568415731968, 569211386688, 570001989632, 570787540800, 571568040192, 572343487808, 573113883648, 573879227712,
  574639520000, 575394760512, 576144949248, 576890086208, 577630171392, 578365204800, 579095186432, 579820116288, 580539994368, 581254820672,
  581964595200, 582669317952, 583368988928, 584063608128, 584753175552, 585437691200, 586117155072, 586791567168, 587460927488, 588125236032,
  588784492800, 589438697792, 590087851008, 590731952448, 591371002112, 592005000000, 592633946112, 593257840448, 593876683008, 594490473792,
  595099212800, 595702900032, 596301535488, 596895119168, 597483651072, 598067131200, 598645559552, 599218936128, 599787260928, 600350533952,
  600908755200, 601461924672, 602010042368, 602553108288, 603091122432, 603624084800, 604151995392, 604674854208, 605192661248, 605705416512,
  606213120000, 606715771712, 607213371648, 607705919808, 608193416192, 608675860800, 609153253632, 609625594688, 610092883968, 610555121472,
  611012307200, 611464441152, 611911523328, 612353553728, 612790532352, 613222459200, 613649334272, 614071157568, 614487929088, 614899648832,
  615306316800, 615707932992, 616104497408, 616496010048, 616882470912, 617263880000, 617640237312, 618011542848, 618377796608, 618738998592,
  619095148800, 619446247232, 619792293888, 620133288768, 620469231872, 620800123200, 621125962752, 621446750528, 621762486528, 622073170752,
  622378803200, 622679383872, 622974912768, 623265389888, 623550815232, 623831188800, 624106510592, 624376780608, 624641998848, 624902165312,
  625157280000, 625407342912, 625652354048, 625892313408, 626127220992, 626357076800, 626581880832, 626801633088, 627016333568, 627225982272,
  627430579200, 627630124352, 627824617728, 628014059328, 628198449152, 628377787200, 628552073472, 628721307968, 628885490688, 629044621632,
  629198700800, 629347728192, 629491703808, 629630627648, 629764499712, 629893320000, 630017088512, 630135805248, 630249470208, 630358083392,
  630461644800, 630560154432, 630653612288, 630742018368, 630825372672, 630903675200, 630976925952, 631045124928, 631108272128, 631166367552,
  631219411200, 631267403072, 631310343168, 631348231488, 631381068032, 631408852800, 631431585792, 631449267008, 631461896448, 631469474112,
  631472000000, 631469474112, 631461896448, 631449267008, 631431585792, 631408852800, 631381068032, 631348231488, 631310343168, 631267403072,
  631219411200, 631166367552, 631108272128, 631045124928, 630976925952, 630903675200, 630825372672, 630742018368, 630653612288, 630560154432,
  630461644800, 630358083392, 630249470208, 630135805248, 630017088512, 629893320000, 629764499712, 629630627648, 629491703808, 629347728192,
  629198700800, 629044621632, 628885490688, 628721307968, 628552073472, 628377787200, 628198449152, 628014059328, 627824617728, 627630124352,
  627430579200, 627225982272, 627016333568, 626801633088, 626581880832, 626357076800, 626127220992, 625892313408, 625652354048, 625407342912,
  625157280000, 624902165312, 624641998848, 624376780608, 624106510592, 623831188800, 623550815232, 623265389888, 622974912768, 622679383872,
  622378803200, 622073170752, 621762486528, 621446750528, 621125962752, 620800123200, 620469231872, 620133288768, 619792293888, 619446247232,
  619095148800, 618738998592, 618377796608, 618011542848, 617640237312, 617263880000, 616882470912, 616496010048, 616104497408, 615707932992,
  615306316800, 614899648832, 614487929088, 614071157568, 613649334272, 613222459200, 612790532352, 612353553728, 611911523328, 611464441152,
  611012307200, 610555121472, 610092883968, 609625594688, 609153253632, 608675860800, 608193416192, 607705919808, 607213371648, 606715771712,
  606213120000, 605705416512, 605192661248, 604674854208, 604151995392, 603624084800, 603091122432, 602553108288, 602010042368, 601461924672,
  600908755200, 600350533952, 599787260928, 599218936128, 598645559552, 598067131200, 597483651072, 596895119168, 596301535488, 595702900032,
  595099212800, 594490473792, 593876683008, 593257840448, 592633946112, 592005000000, 591371002112, 590731952448, 590087851008, 589438697792,
  588784492800, 588125236032, 587460927488, 586791567168, 586117155072, 585437691200, 584753175552, 584063608128, 583368988928, 582669317952,
  581964595200, 581254820672, 580539994368, 579820116288, 579095186432, 578365204800, 577630171392, 576890086208, 576144949248, 575394760512,
  574639520000, 573879227712, 573113883648, 572343487808, 571568040192, 570787540800, 570001989632, 569211386688, 568415731968, 567615025472,
  566809267200, 565998457152, 565182595328, 564361681728, 563535716352, 562704699200, 561868630272, 561027509568, 560181337088, 559330112832,
  558473836800, 557612508992, 556746129408, 555874698048, 554998214912, 554116680000, 553230093312, 552338454848, 551441764608, 550540022592,
  549633228800, 548721383232, 547804485888, 546882536768, 545955535872, 545023483200, 544086378752, 543144222528, 542197014528, 541244754752,
  540287443200, 539325079872, 538357664768, 537385197888, 536407679232, 535425108800, 534437486592, 533444812608, 532447086848, 531444309312,
  530436480000, 529423598912, 528405666048, 527382681408, 526354644992, 525321556800, 524283416832, 523240225088, 522191981568, 521138686272,
  520080339200, 519016940352, 517948489728, 516874987328, 515796433152, 514712827200, 513624169472, 512530459968, 511431698688, 510327885632,
  509219020800, 508105104192, 506986135808, 505862115648, 504733043712, 503598920000, 502459744512, 501315517248, 500166238208, 499011907392,
  497852524800, 496688090432, 495518604288, 494344066368, 493164476672, 491979835200, 490790141952, 489595396928, 488395600128, 487190751552,
  485980851200, 484765899072, 483545895168, 482320839488, 481090732032, 479855572800, 478615361792, 477370099008, 476119784448, 474864418112,
  473604000000, 472338530112, 471068008448, 469792435008, 468511809792, 467226132800, 465935404032, 464639623488, 463338791168, 462032907072,
  460721971200, 459405983552, 458084944128, 456758852928, 455427709952, 454091515200, 452750268672, 451403970368, 450052620288, 448696218432,
  447334764800, 445968259392, 444596702208, 443220093248, 441838432512, 440451720000, 439059955712, 437663139648, 436261271808, 434854352192,
  433442380800, 432025357632, 430603282688, 429176155968, 427743977472, 426306747200, 424864465152, 423417131328, 421964745728, 420507308352,
  419044819200, 417577278272, 416104685568, 414627041088, 413144344832, 411656596800, 410163796992, 408665945408, 407163042048, 405655086912,
  404142080000, 402624021312, 401100910848, 399572748608, 398039534592, 396501268800, 394957951232, 393409581888, 391856160768, 390297687872,
  388734163200, 387165586752, 385591958528, 384013278528, 382429546752, 380840763200, 379246927872, 377648040768, 376044101888, 374435111232,
  372821068800, 371201974592, 369577828608, 367948630848, 366314381312, 364675080000, 363030726912, 361381322048, 359726865408, 358067356992,
  356402796800, 354733184832, 353058521088, 351378805568, 349694038272, 348004219200, 346309348352, 344609425728, 342904451328, 341194425152,
  339479347200, 337759217472, 336034035968, 334303802688, 332568517632, 330828180800, 329082792192, 327332351808, 325576859648, 323816315712,
  322050720000, 320280072512, 318504373248, 316723622208, 314937819392, 313146964800, 311351058432, 309550100288, 307744090368, 305933028672,
  304116915200, 302295749952, 300469532928, 298638264128, 296801943552, 294960571200, 293114147072, 291262671168, 289406143488, 287544564032,
  285677932800, 283806249792, 281929515008, 280047728448, 278160890112, 276269000000, 274372058112, 272470064448, 270563019008, 268650921792,
  266733772800, 264811572032, 262884319488, 260952015168, 259014659072, 257072251200, 255124791552, 253172280128, 251214716928, 249252101952,
  247284435200, 245311716672, 243333946368, 241351124288, 239363250432, 237370324800, 235372347392, 233369318208, 231361237248, 229348104512,
  227329920000, 225306683712, 223278395648, 221245055808, 219206664192, 217163220800, 215114725632, 213061178688, 211002579968, 208938929472,
  206870227200, 204796473152, 202717667328, 200633809728, 198544900352, 196450939200, 194351926272, 192247861568, 190138745088, 188024576832,
  185905356800, 183781084992, 181651761408, 179517386048, 177377958912, 175233480000, 173083949312, 170929366848, 168769732608, 166605046592,
  164435308800, 162260519232, 160080677888, 157895784768, 155705839872, 153510843200, 151310794752, 149105694528, 146895542528, 144680338752,
  142460083200, 140234775872, 138004416768, 135769005888, 133528543232, 131283028800, 129032462592, 126776844608, 124516174848, 122250453312,
  119979680000, 117703854912, 115422978048, 113137049408, 110846068992, 108550036800, 106248952832, 103942817088, 101631629568, 99315390272,
  96994099200, 94667756352, 92336361728, 89999915328, 87658417152, 85311867200, 82960265472, 80603611968, 78241906688, 75875149632,
  73503340800, 71126480192, 68744567808, 66357603648, 63965587712, 61568520000, 59166400512, 56759229248, 54347006208, 51929731392,
  49507404800, 47080026432, 44647596288, 42210114368, 39767580672, 37319995200, 34867357952, 32409668928, 29946928128, 27479135552,
  25006291200, 22528395072, 20045447168, 17557447488, 15064396032, 12566292800, 10063137792, 7554931008, 5041672448, 2523362112,
  0]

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
[0, 359963345, 719207185, 1077731520, 1435536350, 1792621675, 2148987495, 2504633810, 2859560620, 3213767925,
  3567255724, 3920024018, 4272072807, 4623402091, 4974011870, 5323902144, 5673072913, 6021524178, 6369255938, 6716268193,
  7062560943, 7408134188, 7752987928, 8097122163, 8440536893, 8783232118, 9125207838, 9466464053, 9807000763, 10146817968,
  10485915668, 10824293863, 11161952553, 11498891739, 11835111420, 12170611596, 12505392267, 12839453433, 13172795094, 13505417250,
  13837319901, 14168503047, 14498966688, 14828710824, 15157735456, 15486040583, 15813626205, 16140492322, 16466638934, 16792066041,
  17116773643, 17440761740, 17764030332, 18086579419, 18408409001, 18729519078, 19049909650, 19369580717, 19688532278, 20006764334,
  20324276885, 20641069931, 20957143472, 21272497508, 21587132039, 21901047064, 22214242584, 22526718599, 22838475109, 23149512114,
  23459829613, 23769427607, 24078306096, 24386465079, 24693904557, 25000624530, 25306624997, 25611905959, 25916467415, 26220309366,
  26523431812, 26825834752, 27127518187, 27428482116, 27728726540, 28028251458, 28327056871, 28625142778, 28922509180, 29219156076,
  29515083467, 29810291352, 30104779732, 30398548606, 30691597975, 30983927838, 31275538196, 31566429048, 31856600395, 32146052236,
  32434784572, 32722797403, 33010090728, 33296664548, 33582518862, 33867653671, 34152068975, 34435764774, 34718741067, 35000997855,
  35282535138, 35563352916, 35843451189, 36122829957, 36401489220, 36679428978, 36956649231, 37233149979, 37508931222, 37783992960,
  38058335194, 38331957923, 38604861147, 38877044867, 39148509082, 39419253793, 39689278999, 39958584701, 40227170898, 40495037591,
  40762184779, 41028612463, 41294320643, 41559309319, 41823578490, 42087128157, 42349958320, 42612068979, 42873460134, 43134131785,
  43394083932, 43653316575, 43911829714, 44169623348, 44426697478, 44683052104, 44938687226, 45193602844, 45447798958, 45701275568,
  45954032674, 46206070276, 46457388373, 46707986966, 46957866055, 47207025640, 47455465720, 47703186296, 47950187367, 48196468934,
  48442030996, 48686873553, 48930996606, 49174400154, 49417084197, 49659048735, 49900293768, 50140819296, 50380625319, 50619711836,
  50858078848, 51095726355, 51332654356, 51568862851, 51804351841, 52039121325, 52273171303, 52506501775, 52739112741, 52971004200,
  53202176153, 53432628599, 53662361539, 53891374972, 54119668899, 54347243319, 54574098232, 54800233638, 55025649537, 55250345929,
  55474322814, 55697580191, 55920118061, 56141936424, 56363035279, 56583414627, 56803074467, 57022014800, 57240235625, 57457736943,
  57674518753, 57890581056, 58105923851, 58320547139, 58534450919, 58747635192, 58960099958, 59171845216, 59382870967, 59593177211,
  59802763948, 60011631178, 60219778901, 60427207118, 60633915828, 60839905032, 61045174730, 61249724922, 61453555608, 61656666788,
  61859058463, 62060730633, 62261683298, 62461916458, 62661430113, 62860224264, 63058298911, 63255654054, 63452289694, 63648205831,
  63843402465, 64037879596, 64231637224, 64424675350, 64616993974, 64808593097, 64999472718, 65189632838, 65379073457, 65567794575,
  65755796193, 65943078311, 66129640929, 66315484047, 66500607665, 66685011783, 66868696402, 67051661521, 67233907141, 67415433262,
  67596239884, 67776327007, 67955694631, 68134342756, 68312271382, 68489480508, 68665970135, 68841740263, 69016790891, 69191122020,
  69364733649, 69537625778, 69709798407, 69881251535, 70051985163, 70221999290, 70391293915, 70559869039, 70727724661, 70894860780,
  71061277396, 71226974509, 71391952119, 71556210224, 71719748825, 71882567921, 72044667511, 72206047595, 72366708173, 72526649244,
  72685870807, 72844372862, 73002155408, 73159218445, 73315561972, 73471185989, 73626090495, 73780275489, 73933740971, 74086486941,
  74238513397, 74389820340, 74540407769, 74690275683, 74839424082, 74987852965, 75135562332, 75282552183, 75428822517, 75574373334,
  75719204634, 75863316416, 76006708680, 76149381426, 76291334653, 76432568362, 76573082552, 76712877223, 76851952375, 76990308009,
  77127944124, 77264860720, 77401057798, 77536535357, 77671293398, 77805331922, 77938650928, 78071250417, 78203130390, 78334290847,
  78464731789, 78594453216, 78723455129, 78851737529, 78979300416, 79106143792, 79232267657, 79357672012, 79482356859, 79606322198,
  79729568031, 79852094359, 79973901183, 80094988504, 80215356324, 80335004643, 80453933464, 80572142788, 80689632616, 80806402950,
  80922453791, 81037785141, 81152397001, 81266289373, 81379462258, 81491915658, 81603649575, 81714664010, 81824958964, 81934534439,
  82043390437, 82151526958, 82258944004, 82365641577, 82471619677, 82576878305, 82681417463, 82785237151, 82888337369, 82990718118,
  83092379399, 83193321212, 83293543556, 83393046432, 83491829840, 83589893779, 83687238248, 83783863247, 83879768774, 83974954829,
  84069421410, 84163168516, 84256196145, 84348504296, 84440092966, 84530962154, 84621111857, 84710542073, 84799252800, 84887244035,
  84974515776, 85061068019, 85146900762, 85232014002, 85316407736, 85400081961, 85483036673, 85565271870, 85646787548, 85727583704,
  85807660335, 85887017437, 85965655007, 86043573042, 86120771539, 86197250494, 86273009904, 86348049766, 86422370077, 86495970834,
  86568852034, 86641013675, 86712455753, 86783178267, 86853181213, 86922464590, 86991028395, 87058872626, 87125997282, 87192402361,
  87258087861, 87323053782, 87387300122, 87450826881, 87513634057, 87575721651, 87637089663, 87697738092, 87757666939, 87816876205,
  87875365891, 87933135997, 87990186526, 88046517479, 88102128858, 88157020665, 88211192903, 88264645574, 88317378682, 88369392230,
  88420686222, 88471260661, 88521115552, 88570250900, 88618666709, 88666362984, 88713339731, 88759596955, 88805134662, 88849952858,
  88894051549, 88937430742, 88980090443, 89022030659, 89063251398, 89103752666, 89143534472, 89182596822, 89220939725, 89258563188,
  89295467219, 89331651826, 89367117017, 89401862801, 89435889185, 89469196178, 89501783787, 89533652021, 89564800887, 89595230393,
  89624940547, 89653931356, 89682202827, 89709754967, 89736587782, 89762701279, 89788095464, 89812770342, 89836725918, 89859962196,
  89882479180, 89904276874, 89925355279, 89945714398, 89965354231, 89984274778, 90002476038, 90019958009, 90036720688, 90052764070,
  90068088150, 90082692920, 90096578372, 90109744496, 90122191279, 90133918708, 90144926768, 90155215443, 90164784714, 90173634564,
  90181764972, 90189175919, 90195867383, 90201839344, 90207091779, 90211624666, 90215437983, 90218531707, 90220905816, 90222560287,
  90223495098, 90223710228, 90223205654, 90221981356, 90220037313, 90217373505, 90213989913, 90209886518, 90205063302, 90199520249,
  90193257342, 90186274566, 90178571908, 90170149354, 90161006892, 90151144512, 90140562204, 90129259960, 90117237773, 90104495638,
  90091033549, 90076851504, 90061949501, 90046327540, 90029985622, 90012923749, 89995141926, 89976640158, 89957418452, 89937476817,
  89916815263, 89895433802, 89873332446, 89850511211, 89826970113, 89802709169, 89777728398, 89752027821, 89725607460, 89698467338,
  89670607480, 89642027911, 89612728659, 89582709752, 89551971219, 89520513091, 89488335399, 89455438176, 89421821456, 89387485273,
  89352429662, 89316654659, 89280160302, 89242946627, 89205013673, 89166361479, 89126990083, 89086899525, 89046089844, 89004561081,
  88962313275, 88919346466, 88875660694, 88831255998, 88786132418, 88740289993, 88693728761, 88646448760, 88598450028, 88549732600,
  88500296512, 88450141797, 88399268489, 88347676619, 88295366217, 88242337312, 88188589930, 88134124095, 88078939830, 88023037155,
  87966416088, 87909076644, 87851018835, 87792242670, 87732748155, 87672535293, 87611604083, 87549954519, 87487586593, 87424500292,
  87360695598, 87296172488, 87230930934, 87164970903, 87098292357, 87030895251, 86962779533, 86893945146, 86824392025, 86754120098,
  86683129285, 86611419497, 86538990638, 86465842601, 86391975271, 86317388521, 86242082213, 86166056199, 86089310318, 86011844395,
  85933658241, 85854751652, 85775124408, 85694776270, 85613707019, 85531916452, 85449404385, 85366170649, 85282215092, 85197537577,
  85112137989, 85026016221, 84939172183, 84851605799, 84763317007, 84674305758, 84584572017, 84494115762, 84402936983, 84311035682,
  84218411872, 84125065579, 84030996839, 83936205698, 83840692213, 83744456450, 83647498486, 83549818405, 83451416301, 83352292276,
  83252446440, 83151878910, 83050589812, 82948579276, 82845847442, 82742394454, 82638220462, 82533325622, 82427710096, 82321374049,
  82214317651, 82106541076, 81998044502, 81888828111, 81778892093, 81668236649, 81556861983, 81444768299, 81331955803, 81218424701,
  81104175200, 80989207505, 80873521821, 80757118358, 80639997324, 80522158925, 80403603364, 80284330843, 80164341559, 80043635706,
  79922213476, 79800075056, 79677220629, 79553650374, 79429364463, 79304363065, 79178646342, 79052214451, 78925067541, 78797205758,
  78668629241, 78539338121, 78409332521, 78278612554, 78147178324, 78015029927, 77882167448, 77748590961, 77614300528, 77479296201,
  77343578021, 77207146015, 77070000197, 76932140568, 76793567116, 76654279815, 76514278622, 76373563480, 76232134315, 76089991034,
  75947133530, 75803561674, 75659275322, 75514274307, 75368558443, 75222127524, 75074981320, 74927119579, 74778542026, 74629248361,
  74479238258, 74328511365, 74177067303, 74024905663, 73872026007, 73718427868, 73564110745, 73409074105, 73253317378, 73096839958,
  72939641200, 72781720420, 72623076890, 72463709840, 72303618452, 72142801861, 71981259150, 71818989349, 71655991428, 71492264299,
  71327806808, 71162617732, 70996695775, 70830039563, 70662647637, 70494518445, 70325650336, 70156041550, 69985690204, 69814594282,
  69642751614, 69470159857, 69296816455, 69122723531, 68947883253, 68772297669, 68595968666, 68418898176, 68241088095, 68062541002,
  67883258116, 67703241262, 67522492230, 67341012773, 67158804605, 66975869403, 66792208807, 66607824420, 66422717762, 66236890361,
  66050343706, 65863079251, 65675098410, 65486402560, 65296992991, 65106871005, 64916037864, 64724494793, 64532242977, 64339283513,
  64145617509, 63951246034, 63756170118, 63560390751, 63363908884, 63166725428, 62968841252, 62770257134, 62570973863, 62370992187,
  62170312814, 61968936410, 61766863599, 61564095638, 61360634300, 61156479949, 60951633021, 60746093793, 60539862497, 60332939438,
  60125324757, 59917018549, 59708021594, 59498333888, 59287955379, 59076885967, 58865125504, 58652673792, 58439530583, 58225695711,
  58011168825, 57795949522, 57580037345, 57363431922, 57146132687, 56928139019, 56709450382, 56490066039, 56269985636, 56049208461,
  55827733591, 55605560041, 55382686761, 55159112637, 54934836648, 54709857545, 54484174007, 54257784644, 54030687993, 53802882688,
  53574367113, 53345139572, 53115198289, 52884541670, 52653167907, 52421074704, 52188260095, 51954721925, 51720457770, 51485465423,
  51249742233, 51013285840, 50776093331, 50538161978, 50299488852, 50060070887, 49819904919, 49578987620, 49337315493, 49094884922,
  48851692137, 48607733208, 48363004053, 48117500374, 47871217873, 47624151862, 47376297441, 47127649493, 46878202663, 46627951344,
  46376889667, 46125011472, 45872310297, 45618779351, 45364411576, 45109199416, 44853134896, 44596209589, 44338414566, 44079740346,
  43820176841, 43559713283, 43298338174, 43036039096, 42772802642, 42508614262, 42243458060, 41977316549, 41710170288, 41441997433,
  41172773073, 40902467511, 40631686301, 40360437365, 40088707324, 39816477194, 39543754916, 39270537609, 38996915969, 38722715695,
  38448017074, 38172817093, 37897112700, 37620900799, 37344178253, 37066941879, 36789188452, 36510908796, 36232105499, 35952775193,
  35672914460, 35392519833, 35111587793, 34830108577, 34548084758, 34265512655, 33982388542, 33698708611, 33414462539, 33129652886,
  32844275688, 32558326890, 32271802383, 31984697992, 31697009473, 31408732510, 31119855790, 30830381785, 30540305957, 30249623687,
  29958330275, 29666420940, 29373978588, 29081071597, 28787518629, 28493329296, 28198483319, 27902975197, 27606814718, 27309980794,
  27012467632, 26714364348, 26415569750, 26116077657, 25815881793, 25514975720, 25213352883, 24911006605, 24607947183, 24304150454,
  23999609297, 23694316396, 23388282306, 23081481346, 22773905727, 22465566157, 22156435698, 21846563543, 21535902833, 21224425312,
  20912121975, 20598983544, 20285000523, 19970184022, 19654503130, 19337947565, 19020506787, 18702169915, 18382948261, 18062807811,
  17741736708, 17419722764, 17096787721, 16772902429, 16448001505, 16122125497, 15795247933, 15467331698, 15138402651, 14808400632,
  14477361065, 14145209555, 13811967303, 13477605517, 13142103374, 12805444964, 12467606014, 12128561047, 11788291166, 11446772736,
  11103981257, 10759893005, 10414475669, 10067725213, 9719586306, 9370027119, 9019014094, 8666511497, 8312481133, 7956883222,
  7599674209, 7240808669, 6880237263, 6517918545, 6153780651, 5787761783, 5419794912, 5049806516, 4677715906, 4303434657,
  3926864207, 3547898996, 3166407929, 2782250041, 2395263230, 2005257910, 1612011560, 1215252520, 814649012, 409780569,
  0]

private def eVec130 : List Nat :=
[0, 3855746, 7708137, 11557136, 15402709, 19244820, 23083432, 26918512, 30750022, 34577928,
  38402194, 42222785, 46039667, 49852803, 53662159, 57467699, 61269390, 65067195, 68861081, 72651012,
  76436954, 80218872, 83996732, 87770499, 91540139, 95305618, 99066902, 102823956, 106576746, 110325238,
  114069399, 117809194, 121544590, 125275553, 129002049, 132724045, 136441507, 140154402, 143862697, 147566358,
  151265352, 154959646, 158649206, 162334001, 166013997, 169689161, 173359461, 177024863, 180685336, 184340847,
  187991363, 191636851, 195277281, 198912619, 202542834, 206167893, 209787764, 213402416, 217011817, 220615935,
  224214738, 227808196, 231396275, 234978946, 238556176, 242127935, 245694191, 249254914, 252810071, 256359634,
  259903569, 263441848, 266974439, 270501311, 274022434, 277537779, 281047313, 284551008, 288048833, 291540758,
  295026753, 298506788, 301980833, 305448859, 308910836, 312366734, 315816524, 319260177, 322697663, 326128953,
  329554018, 332972829, 336385357, 339791574, 343191449, 346584956, 349972064, 353352746, 356726974, 360094718,
  363455951, 366810645, 370158771, 373500301, 376835208, 380163465, 383485042, 386799913, 390108050, 393409426,
  396704013, 399991784, 403272713, 406546771, 409813932, 413074170, 416327457, 419573766, 422813072, 426045347,
  429270565, 432488701, 435699727, 438903618, 442100347, 445289889, 448472217, 451647307, 454815132, 457975667,
  461128887, 464274765, 467413277, 470544398, 473668103, 476784366, 479893163, 482994468, 486088258, 489174508,
  492253193, 495324288, 498387770, 501443614, 504491796, 507532293, 510565080, 513590133, 516607429, 519616943,
  522618654, 525612537, 528598568, 531576725, 534546985, 537509324, 540463719, 543410149, 546348589, 549279018,
  552201412, 555115750, 558022009, 560920167, 563810202, 566692092, 569565814, 572431347, 575288670, 578137760,
  580978596, 583811157, 586635422, 589451368, 592258976, 595058224, 597849091, 600631556, 603405599, 606171199,
  608928336, 611676988, 614417137, 617148761, 619871841, 622586357, 625292288, 627989615, 630678318, 633358378,
  636029776, 638692491, 641346504, 643991798, 646628351, 649256146, 651875164, 654485385, 657086792, 659679365,
  662263087, 664837939, 667403902, 669960959, 672509092, 675048282, 677578512, 680099765, 682612022, 685115266,
  687609481, 690094647, 692570749, 695037770, 697495691, 699944497, 702384171, 704814697, 707236056, 709648234,
  712051214, 714444979, 716829514, 719204803, 721570829, 723927578, 726275032, 728613177, 730941997, 733261478,
  735571602, 737872357, 740163725, 742445693, 744718246, 746981369, 749235047, 751479266, 753714012, 755939269,
  758155025, 760361265, 762557974, 764745140, 766922748, 769090785, 771249237, 773398091, 775537334, 777666952,
  779786932, 781897261, 783997926, 786088915, 788170215, 790241813, 792303697, 794355855, 796398273, 798430941,
  800453847, 802466977, 804470321, 806463866, 808447602, 810421516, 812385598, 814339836, 816284218, 818218735,
  820143374, 822058125, 823962978, 825857922, 827742946, 829618039, 831483193, 833338395, 835183638, 837018909,
  838844200, 840659501, 842464802, 844260094, 846045366, 847820611, 849585819, 851340980, 853086086, 854821128,
  856546096, 858260984, 859965781, 861660479, 863345070, 865019547, 866683900, 868338122, 869982205, 871616140,
  873239922, 874853541, 876456990, 878050263, 879633351, 881206248, 882768947, 884321440, 885863721, 887395784,
  888917621, 890429227, 891930594, 893421717, 894902589, 896373205, 897833557, 899283642, 900723452, 902152983,
  903572229, 904981183, 906379842, 907768200, 909146251, 910513992, 911871416, 913218520, 914555298, 915881747,
  917197861, 918503636, 919799069, 921084155, 922358889, 923623269, 924877290, 926120949, 927354242, 928577166,
  929789717, 930991892, 932183688, 933365103, 934536132, 935696773, 936847024, 937986881, 939116343, 940235407,
  941344071, 942442332, 943530189, 944607639, 945674681, 946731313, 947777533, 948813339, 949838731, 950853706,
  951858265, 952852404, 953836125, 954809425, 955772303, 956724760, 957666794, 958598405, 959519593, 960430357,
  961330697, 962220613, 963100105, 963969173, 964827818, 965676039, 966513838, 967341214, 968158168, 968964702,
  969760816, 970546510, 971321787, 972086646, 972841090, 973585120, 974318737, 975041943, 975754739, 976457128,
  977149110, 977830689, 978501867, 979162644, 979813025, 980453010, 981082604, 981701807, 982310624, 982909056,
  983497107, 984074780, 984642078, 985199003, 985745561, 986281753, 986807583, 987323056, 987828174, 988322942,
  988807363, 989281442, 989745183, 990198589, 990641666, 991074418, 991496848, 991908963, 992310767, 992702264,
  993083459, 993454358, 993814966, 994165288, 994505328, 994835094, 995154590, 995463822, 995762795, 996051516,
  996329991, 996598225, 996856224, 997103996, 997341545, 997568880, 997786005, 997992929, 998189657, 998376196,
  998552553, 998718736, 998874751, 999020606, 999156308, 999281864, 999397282, 999502570, 999597734, 999682784,
  999757726, 999822569, 999877321, 999921989, 999956583, 999981111, 999995580, 1000000000, 999994379, 999978726,
  999953050, 999917359, 999871662, 999815970, 999750290, 999674632, 999589005, 999493419, 999387884, 999272408,
  999147002, 999011676, 998866439, 998711301, 998546272, 998371363, 998186583, 997991944, 997787455, 997573126,
  997348969, 997114995, 996871213, 996617634, 996354270, 996081132, 995798230, 995505575, 995203180, 994891055,
  994569211, 994237661, 993896415, 993545486, 993184885, 992814624, 992434715, 992045170, 991646001, 991237220,
  990818840, 990390873, 989953331, 989506227, 989049573, 988583384, 988107670, 987622445, 987127723, 986623515,
  986109836, 985586699, 985054117, 984512103, 983960672, 983399836, 982829609, 982250006, 981661040, 981062725,
  980455075, 979838104, 979211827, 978576259, 977931412, 977277302, 976613944, 975941353, 975259542, 974568527,
  973868322, 973158944, 972440406, 971712725, 970975915, 970229992, 969474971, 968710867, 967937697, 967155476,
  966364220, 965563945, 964754666, 963936400, 963109162, 962272970, 961427838, 960573784, 959710824, 958838973,
  957958250, 957068670, 956170251, 955263008, 954346959, 953422120, 952488510, 951546144, 950595039, 949635214,
  948666685, 947689470, 946703585, 945709049, 944705879, 943694093, 942673707, 941644741, 940607211, 939561136,
  938506534, 937443422, 936371818, 935291741, 934203209, 933106239, 932000851, 930887062, 929764892, 928634357,
  927495477, 926348271, 925192757, 924028953, 922856879, 921676552, 920487993, 919291219, 918086250, 916873104,
  915651801, 914422360, 913184799, 911939138, 910685396, 909423592, 908153746, 906875876, 905590003, 904296145,
  902994323, 901684554, 900366860, 899041259, 897707771, 896366416, 895017213, 893660182, 892295343, 890922716,
  889542320, 888154175, 886758301, 885354718, 883943446, 882524505, 881097916, 879663698, 878221873, 876772461,
  875315484, 873850962, 872378915, 870899367, 869412337, 867917848, 866415921, 864906577, 863389839, 861865728,
  860334267, 858795478, 857249382, 855696002, 854135360, 852567480, 850992383, 849410092, 847820630, 846224019,
  844620283, 843009444, 841391526, 839766551, 838134543, 836495525, 834849520, 833196551, 831536643, 829869817,
  828196098, 826515509, 824828074, 823133816, 821432760, 819724928, 818010344, 816289033, 814561018, 812826323,
  811084971, 809336987, 807582395, 805821218, 804053480, 802279206, 800498420, 798711144, 796917405, 795117224,
  793310628, 791497639, 789678282, 787852580, 786020559, 784182242, 782337653, 780486816, 778629755, 776766495,
  774897060, 773021473, 771139759, 769251942, 767358046, 765458095, 763552113, 761640124, 759722152, 757798221,
  755868356, 753932580, 751990917, 750043391, 748090026, 746130846, 744165875, 742195136, 740218654, 738236453,
  736248555, 734254986, 732255768, 730250925, 728240482, 726224461, 724202886, 722175781, 720143170, 718105075,
  716061521, 714012531, 711958127, 709898335, 707833176, 705762674, 703686852, 701605735, 699519343, 697427702,
  695330834, 693228761, 691121508, 689009096, 686891549, 684768890, 682641141, 680508325, 678370464, 676227583,
  674079702, 671926845, 669769034, 667606292, 665438640, 663266102, 661088699, 658906454, 656719389, 654527526,
  652330888, 650129495, 647923371, 645712551, 643497071, 641276968, 639052278, 636823034, 634589273, 632351029,
  630108337, 627861230, 625609743, 623353910, 621093763, 618829337, 616560663, 614287776, 612010706, 609729487,
  607444149, 605154726, 602861248, 600563746, 598262252, 595956796, 593647408, 591334120, 589016960, 586695959,
  584371146, 582042550, 579710201, 577374128, 575034358, 572690922, 570343846, 567993159, 565638888, 563281061,
  560919706, 558554850, 556186519, 553814740, 551439540, 549060945, 546678982, 544293675, 541905051, 539513136,
  537117954, 534719532, 532317892, 529913062, 527505064, 525093924, 522679665, 520262312, 517841888, 515418418,
  512991923, 510562429, 508129957, 505694530, 503256172, 500814905, 498370752, 495923734, 493473873, 491021192,
  488565712, 486107454, 483646441, 481182692, 478716230, 476247075, 473775248, 471300770, 468823660, 466343939,
  463861627, 461376744, 458889310, 456399345, 453906867, 451411897, 448914453, 446414554, 443912220, 441407469,
  438900319, 436390790, 433878899, 431364664, 428848104, 426329237, 423808080, 421284651, 418758967, 416231045,
  413700904, 411168559, 408634029, 406097329, 403558476, 401017488, 398474380, 395929168, 393381870, 390832500,
  388281075, 385727611, 383172124, 380614628, 378055139, 375493674, 372930246, 370364871, 367797564, 365228340,
  362657214, 360084200, 357509312, 354932566, 352353975, 349773554, 347191317, 344607277, 342021449, 339433846,
  336844482, 334253371, 331662260, 329071149, 326480038, 323888927, 321297816, 318706705, 316115594, 313524483,
  310933372, 308342261, 305751150, 303160039, 300568928, 297977817, 295386706, 292795595, 290204484, 287613373,
  285022262, 282431151, 279840040, 277248929, 274657818, 272066707, 269475596, 266884485, 264293374, 261702263,
  259111152, 256520041, 253928930, 251337819, 248746708, 246155597, 243564486, 240973375, 238382264, 235791153,
  233200042, 230608931, 228017820, 225426709, 222835598, 220244487, 217653376, 215062265, 212471154, 209880043,
  207288932, 204697821, 202106710, 199515599, 196924488, 194333377, 191742266, 189151155, 186560044, 183968933,
  181377822, 178786711, 176195600, 173604489, 171013378, 168422267, 165831156, 163240045, 160648934, 158057823,
  155466712, 152875601, 150284490, 147693379, 145102268, 142511157, 139920046, 137328935, 134737824, 132146712,
  129555600, 126964488, 124373376, 121782264, 119191152, 116600040, 114008928, 111417816, 108826704, 106235592,
  103644480, 101053368, 98462256, 95871144, 93280032, 90688920, 88097808, 85506696, 82915584, 80324472,
  77733360, 75142248, 72551136, 69960024, 67368912, 64777800, 62186688, 59595576, 57004464, 54413352,
  51822240, 49231128, 46640016, 44048904, 41457792, 38866680, 36275568, 33684456, 31093344, 28502232,
  25911120, 23320008, 20728896, 18137784, 15546672, 12955560, 10364448, 7773336, 5182224, 2591112,
  0]

private def u130 : List Nat :=
[0, 359963346, 719207186, 1077731521, 1435536351, 1792621676, 2148987496, 2504633811, 2859560621, 3213767926,
  3567255725, 3920024019, 4272072808, 4623402092, 4974011871, 5323902145, 5673072914, 6021524179, 6369255939, 6716268194,
  7062560944, 7408134189, 7752987930, 8097122165, 8440536895, 8783232120, 9125207840, 9466464055, 9807000765, 10146817970,
  10485915670, 10824293865, 11161952555, 11498891741, 11835111422, 12170611598, 12505392269, 12839453435, 13172795096, 13505417252,
  13837319903, 14168503049, 14498966690, 14828710826, 15157735458, 15486040586, 15813626208, 16140492325, 16466638937, 16792066044,
  17116773646, 17440761743, 17764030335, 18086579422, 18408409004, 18729519081, 19049909653, 19369580720, 19688532281, 20006764337,
  20324276888, 20641069934, 20957143475, 21272497511, 21587132042, 21901047067, 22214242587, 22526718602, 22838475113, 23149512118,
  23459829617, 23769427611, 24078306100, 24386465083, 24693904561, 25000624534, 25306625001, 25611905963, 25916467419, 26220309370,
  26523431816, 26825834756, 27127518191, 27428482120, 27728726544, 28028251462, 28327056875, 28625142782, 28922509184, 29219156080,
  29515083471, 29810291356, 30104779737, 30398548611, 30691597980, 30983927843, 31275538201, 31566429053, 31856600400, 32146052241,
  32434784577, 32722797408, 33010090733, 33296664553, 33582518867, 33867653676, 34152068980, 34435764779, 34718741072, 35000997860,
  35282535143, 35563352921, 35843451194, 36122829962, 36401489225, 36679428983, 36956649236, 37233149985, 37508931228, 37783992966,
  38058335200, 38331957929, 38604861153, 38877044873, 39148509088, 39419253799, 39689279005, 39958584707, 40227170904, 40495037597,
  40762184785, 41028612469, 41294320649, 41559309325, 41823578496, 42087128163, 42349958326, 42612068985, 42873460140, 43134131791,
  43394083938, 43653316581, 43911829720, 44169623355, 44426697485, 44683052111, 44938687233, 45193602851, 45447798965, 45701275575,
  45954032681, 46206070283, 46457388380, 46707986973, 46957866062, 47207025647, 47455465727, 47703186303, 47950187374, 48196468941,
  48442031003, 48686873560, 48930996613, 49174400161, 49417084204, 49659048742, 49900293775, 50140819303, 50380625326, 50619711843,
  50858078855, 51095726363, 51332654364, 51568862859, 51804351849, 52039121333, 52273171311, 52506501783, 52739112749, 52971004208,
  53202176161, 53432628607, 53662361547, 53891374980, 54119668907, 54347243327, 54574098240, 54800233646, 55025649545, 55250345937,
  55474322822, 55697580199, 55920118069, 56141936432, 56363035287, 56583414635, 56803074475, 57022014808, 57240235633, 57457736951,
  57674518761, 57890581064, 58105923860, 58320547148, 58534450928, 58747635201, 58960099967, 59171845225, 59382870976, 59593177220,
  59802763957, 60011631187, 60219778910, 60427207127, 60633915837, 60839905041, 61045174739, 61249724931, 61453555617, 61656666797,
  61859058472, 62060730642, 62261683307, 62461916467, 62661430122, 62860224273, 63058298920, 63255654063, 63452289703, 63648205840,
  63843402474, 64037879605, 64231637233, 64424675359, 64616993983, 64808593106, 64999472727, 65189632848, 65379073467, 65567794585,
  65755796203, 65943078321, 66129640939, 66315484057, 66500607675, 66685011793, 66868696412, 67051661531, 67233907151, 67415433272,
  67596239894, 67776327017, 67955694641, 68134342766, 68312271392, 68489480518, 68665970145, 68841740273, 69016790901, 69191122030,
  69364733659, 69537625788, 69709798417, 69881251545, 70051985173, 70221999300, 70391293925, 70559869049, 70727724671, 70894860790,
  71061277406, 71226974519, 71391952129, 71556210234, 71719748835, 71882567931, 72044667521, 72206047606, 72366708184, 72526649255,
  72685870818, 72844372873, 73002155419, 73159218456, 73315561983, 73471186000, 73626090506, 73780275500, 73933740982, 74086486952,
  74238513408, 74389820351, 74540407780, 74690275694, 74839424093, 74987852976, 75135562343, 75282552194, 75428822528, 75574373345,
  75719204645, 75863316427, 76006708691, 76149381437, 76291334664, 76432568373, 76573082563, 76712877234, 76851952386, 76990308020,
  77127944135, 77264860731, 77401057809, 77536535368, 77671293409, 77805331933, 77938650939, 78071250428, 78203130401, 78334290858,
  78464731800, 78594453227, 78723455140, 78851737540, 78979300427, 79106143803, 79232267668, 79357672023, 79482356870, 79606322209,
  79729568043, 79852094371, 79973901195, 80094988516, 80215356336, 80335004655, 80453933476, 80572142800, 80689632628, 80806402962,
  80922453803, 81037785153, 81152397013, 81266289385, 81379462270, 81491915670, 81603649587, 81714664022, 81824958976, 81934534451,
  82043390449, 82151526970, 82258944016, 82365641589, 82471619689, 82576878317, 82681417475, 82785237163, 82888337381, 82990718130,
  83092379411, 83193321224, 83293543568, 83393046444, 83491829852, 83589893791, 83687238260, 83783863259, 83879768786, 83974954841,
  84069421422, 84163168528, 84256196157, 84348504308, 84440092978, 84530962166, 84621111869, 84710542085, 84799252812, 84887244047,
  84974515788, 85061068031, 85146900774, 85232014014, 85316407748, 85400081973, 85483036685, 85565271882, 85646787560, 85727583716,
  85807660347, 85887017449, 85965655019, 86043573054, 86120771551, 86197250506, 86273009916, 86348049778, 86422370089, 86495970846,
  86568852046, 86641013687, 86712455765, 86783178279, 86853181225, 86922464602, 86991028407, 87058872638, 87125997294, 87192402373,
  87258087873, 87323053794, 87387300134, 87450826893, 87513634069, 87575721663, 87637089675, 87697738104, 87757666951, 87816876217,
  87875365903, 87933136009, 87990186538, 88046517491, 88102128870, 88157020677, 88211192915, 88264645586, 88317378694, 88369392242,
  88420686234, 88471260673, 88521115564, 88570250912, 88618666721, 88666362996, 88713339743, 88759596967, 88805134674, 88849952870,
  88894051561, 88937430754, 88980090455, 89022030671, 89063251410, 89103752678, 89143534484, 89182596834, 89220939737, 89258563200,
  89295467231, 89331651838, 89367117029, 89401862813, 89435889197, 89469196190, 89501783799, 89533652033, 89564800899, 89595230405,
  89624940559, 89653931368, 89682202839, 89709754979, 89736587794, 89762701291, 89788095476, 89812770354, 89836725930, 89859962208,
  89882479192, 89904276886, 89925355291, 89945714410, 89965354243, 89984274790, 90002476050, 90019958021, 90036720700, 90052764082,
  90068088162, 90082692932, 90096578384, 90109744508, 90122191291, 90133918720, 90144926780, 90155215455, 90164784726, 90173634576,
  90181764984, 90189175931, 90195867395, 90201839356, 90207091791, 90211624678, 90215437995, 90218531719, 90220905828, 90222560299,
  90223495110, 90223710240, 90223205666, 90221981368, 90220037325, 90217373517, 90213989925, 90209886530, 90205063314, 90199520261,
  90193257354, 90186274578, 90178571920, 90170149366, 90161006904, 90151144524, 90140562216, 90129259972, 90117237785, 90104495650,
  90091033561, 90076851516, 90061949513, 90046327552, 90029985634, 90012923761, 89995141938, 89976640170, 89957418464, 89937476829,
  89916815275, 89895433814, 89873332458, 89850511223, 89826970125, 89802709181, 89777728410, 89752027833, 89725607472, 89698467350,
  89670607492, 89642027923, 89612728671, 89582709764, 89551971231, 89520513103, 89488335411, 89455438188, 89421821468, 89387485285,
  89352429674, 89316654671, 89280160314, 89242946639, 89205013685, 89166361491, 89126990095, 89086899537, 89046089856, 89004561093,
  88962313287, 88919346478, 88875660706, 88831256010, 88786132430, 88740290005, 88693728773, 88646448772, 88598450040, 88549732612,
  88500296524, 88450141809, 88399268501, 88347676631, 88295366229, 88242337324, 88188589942, 88134124107, 88078939842, 88023037167,
  87966416100, 87909076656, 87851018847, 87792242682, 87732748167, 87672535305, 87611604095, 87549954531, 87487586605, 87424500304,
  87360695609, 87296172499, 87230930945, 87164970914, 87098292368, 87030895262, 86962779544, 86893945157, 86824392036, 86754120109,
  86683129296, 86611419508, 86538990649, 86465842612, 86391975282, 86317388532, 86242082224, 86166056210, 86089310329, 86011844406,
  85933658252, 85854751663, 85775124419, 85694776281, 85613707030, 85531916463, 85449404396, 85366170660, 85282215103, 85197537588,
  85112138000, 85026016232, 84939172194, 84851605810, 84763317018, 84674305769, 84584572028, 84494115773, 84402936994, 84311035693,
  84218411883, 84125065590, 84030996850, 83936205709, 83840692224, 83744456461, 83647498497, 83549818416, 83451416312, 83352292287,
  83252446451, 83151878921, 83050589823, 82948579287, 82845847453, 82742394465, 82638220473, 82533325632, 82427710106, 82321374059,
  82214317661, 82106541086, 81998044512, 81888828121, 81778892103, 81668236659, 81556861993, 81444768309, 81331955813, 81218424711,
  81104175210, 80989207515, 80873521831, 80757118368, 80639997334, 80522158935, 80403603374, 80284330853, 80164341569, 80043635716,
  79922213486, 79800075066, 79677220639, 79553650384, 79429364473, 79304363075, 79178646352, 79052214461, 78925067551, 78797205768,
  78668629251, 78539338131, 78409332531, 78278612564, 78147178334, 78015029937, 77882167458, 77748590971, 77614300538, 77479296211,
  77343578031, 77207146025, 77070000207, 76932140578, 76793567125, 76654279824, 76514278631, 76373563489, 76232134324, 76089991043,
  75947133539, 75803561683, 75659275331, 75514274316, 75368558452, 75222127533, 75074981329, 74927119588, 74778542035, 74629248370,
  74479238267, 74328511374, 74177067312, 74024905672, 73872026016, 73718427877, 73564110754, 73409074114, 73253317387, 73096839967,
  72939641209, 72781720429, 72623076899, 72463709849, 72303618461, 72142801870, 71981259159, 71818989358, 71655991437, 71492264308,
  71327806817, 71162617741, 70996695784, 70830039572, 70662647645, 70494518453, 70325650344, 70156041558, 69985690212, 69814594290,
  69642751622, 69470159865, 69296816463, 69122723539, 68947883261, 68772297677, 68595968674, 68418898184, 68241088103, 68062541010,
  67883258124, 67703241270, 67522492238, 67341012781, 67158804613, 66975869411, 66792208815, 66607824428, 66422717770, 66236890369,
  66050343714, 65863079259, 65675098418, 65486402568, 65296992999, 65106871013, 64916037872, 64724494801, 64532242985, 64339283521,
  64145617517, 63951246041, 63756170125, 63560390758, 63363908891, 63166725435, 62968841259, 62770257141, 62570973870, 62370992194,
  62170312821, 61968936417, 61766863606, 61564095645, 61360634307, 61156479956, 60951633028, 60746093800, 60539862504, 60332939445,
  60125324764, 59917018556, 59708021601, 59498333895, 59287955386, 59076885974, 58865125511, 58652673799, 58439530590, 58225695718,
  58011168832, 57795949529, 57580037352, 57363431929, 57146132694, 56928139026, 56709450388, 56490066045, 56269985642, 56049208467,
  55827733597, 55605560047, 55382686767, 55159112643, 54934836654, 54709857551, 54484174013, 54257784650, 54030687999, 53802882694,
  53574367119, 53345139578, 53115198295, 52884541676, 52653167913, 52421074710, 52188260101, 51954721931, 51720457776, 51485465429,
  51249742239, 51013285846, 50776093337, 50538161984, 50299488858, 50060070893, 49819904925, 49578987626, 49337315499, 49094884927,
  48851692142, 48607733213, 48363004058, 48117500379, 47871217878, 47624151867, 47376297446, 47127649498, 46878202668, 46627951349,
  46376889672, 46125011477, 45872310302, 45618779356, 45364411581, 45109199421, 44853134901, 44596209594, 44338414571, 44079740351,
  43820176846, 43559713288, 43298338179, 43036039101, 42772802647, 42508614267, 42243458065, 41977316554, 41710170293, 41441997438,
  41172773078, 40902467516, 40631686305, 40360437369, 40088707328, 39816477198, 39543754920, 39270537613, 38996915973, 38722715699,
  38448017078, 38172817097, 37897112704, 37620900803, 37344178257, 37066941883, 36789188456, 36510908800, 36232105503, 35952775197,
  35672914464, 35392519837, 35111587797, 34830108581, 34548084762, 34265512659, 33982388546, 33698708615, 33414462543, 33129652890,
  32844275692, 32558326894, 32271802387, 31984697996, 31697009476, 31408732513, 31119855793, 30830381788, 30540305960, 30249623690,
  29958330278, 29666420943, 29373978591, 29081071600, 28787518632, 28493329299, 28198483322, 27902975200, 27606814721, 27309980797,
  27012467635, 26714364351, 26415569753, 26116077660, 25815881796, 25514975723, 25213352886, 24911006608, 24607947186, 24304150457,
  23999609300, 23694316399, 23388282309, 23081481349, 22773905730, 22465566160, 22156435700, 21846563545, 21535902835, 21224425314,
  20912121977, 20598983546, 20285000525, 19970184024, 19654503132, 19337947567, 19020506789, 18702169917, 18382948263, 18062807813,
  17741736710, 17419722766, 17096787723, 16772902431, 16448001507, 16122125499, 15795247935, 15467331700, 15138402653, 14808400634,
  14477361067, 14145209557, 13811967305, 13477605519, 13142103376, 12805444966, 12467606016, 12128561049, 11788291167, 11446772737,
  11103981258, 10759893006, 10414475670, 10067725214, 9719586307, 9370027120, 9019014095, 8666511498, 8312481134, 7956883223,
  7599674210, 7240808670, 6880237264, 6517918546, 6153780652, 5787761784, 5419794913, 5049806517, 4677715907, 4303434658,
  3926864208, 3547898997, 3166407930, 2782250042, 2395263231, 2005257911, 1612011561, 1215252521, 814649013, 409780570,
  0]

private def c170_m0 : List Nat :=
[0, 307902880, 615198845, 921887815, 1227969711, 1533444454, 1838311965, 2142572164, 2446224973, 2749270314,
  3051708108, 3353538277, 3654760744, 3955375430, 4255382258, 4554781151, 4853572031, 5151754821, 5449329445, 5746295826,
  6042653888, 6338403554, 6633544749, 6928077396, 7222001420, 7515316746, 7808023298, 8100121001, 8391609781, 8682489562,
  8972760271, 9262421832, 9551474172, 9839917217, 10127750894, 10414975128, 10701589847, 10987594977, 11272990446, 11557776181,
  11841952109, 12125518158, 12408474256, 12690820331, 12972556312, 13253682126, 13534197703, 13814102972, 14093397862, 14372082302,
  14650156222, 14927619551, 15204472220, 15480714158, 15756345296, 16031365565, 16305774896, 16579573219, 16852760466, 17125336569,
  17397301459, 17668655068, 17939397328, 18209528172, 18479047532, 18747955342, 19016251534, 19283936041, 19551008797, 19817469736,
  20083318792, 20348555899, 20613180991, 20877194003, 21140594870, 21403383527, 21665559909, 21927123953, 22188075594, 22448414768,
  22708141411, 22967255460, 23225756852, 23483645524, 23740921413, 23997584457, 24253634594, 24509071761, 24763895898, 25018106942,
  25271704833, 25524689509, 25777060910, 26028818976, 26279963646, 26530494861, 26780412560, 27029716685, 27278407176, 27526483975,
  27773947023, 28020796262, 28267031633, 28512653079, 28757660542, 29002053965, 29245833292, 29488998465, 29731549428, 29973486125,
  30214808499, 30455516496, 30695610059, 30935089134, 31173953666, 31412203600, 31649838882, 31886859459, 32123265276, 32359056280,
  32594232417, 32828793635, 33062739881, 33296071103, 33528787248, 33760888265, 33992374102, 34223244708, 34453500032, 34683140022,
  34912164629, 35140573802, 35368367491, 35595545647, 35822108220, 36048055161, 36273386421, 36498101951, 36722201703, 36945685629,
  37168553680, 37390805809, 37612441969, 37833462113, 38053866193, 38273654163, 38492825976, 38711381587, 38929320949, 39146644016,
  39363350743, 39579441084, 39794914995, 40009772430, 40224013345, 40437637696, 40650645438, 40863036527, 41074810919, 41285968570,
  41496509437, 41706433476, 41915740644, 42124430898, 42332504196, 42539960494, 42746799751, 42953021923, 43158626969, 43363614847,
  43567985515, 43771738931, 43974875054, 44177393843, 44379295256, 44580579252, 44781245791, 44981294832, 45180726335, 45379540259,
  45577736565, 45775315212, 45972276161, 46168619372, 46364344806, 46559452424, 46753942187, 46947814056, 47141067993, 47333703959,
  47525721917, 47717121828, 47907903655, 48098067360, 48287612906, 48476540256, 48664849373, 48852540221, 49039612763, 49226066964,
  49411902787, 49597120197, 49781719159, 49965699637, 50149061597, 50331805004, 50513929824, 50695436024, 50876323569, 51056592426,
  51236242562, 51415273944, 51593686539, 51771480315, 51948655240, 52125211283, 52301148412, 52476466597, 52651165806, 52825246009,
  52998707176, 53171549278, 53343772285, 53515376168, 53686360899, 53856726449, 54026472790, 54195599894, 54364107734, 54531996283,
  54699265515, 54865915403, 55031945922, 55197357046, 55362148749, 55526321008, 55689873798, 55852807094, 56015120874, 56176815114,
  56337889791, 56498344883, 56658180368, 56817396224, 56975992430, 57133968965, 57291325808, 57448062940, 57604180340, 57759677990,
  57914555870, 58068813963, 58222452250, 58375470713, 58527869335, 58679648099, 58830806989, 58981345989, 59131265083, 59280564255,
  59429243491, 59577302776, 59724742096, 59871561438, 60017760787, 60163340131, 60308299458, 60452638755, 60596358010, 60739457212,
  60881936349, 61023795411, 61165034388, 61305653269, 61445652044, 61585030704, 61723789240, 61861927644, 61999445907, 62136344020,
  62272621976, 62408279767, 62543317386, 62677734827, 62811532082, 62944709145, 63077266010, 63209202670, 63340519120, 63471215355,
  63601291369, 63730747157, 63859582714, 63987798036, 64115393118, 64242367955, 64368722543, 64494456878, 64619570955, 64744064771,
  64867938321, 64991191602, 65113824609, 65235837339, 65357229788, 65478001952, 65598153827, 65717685408, 65836596692, 65954887674,
  66072558350, 66189608715, 66306038764, 66421848492, 66537037894, 66651606964, 66765555697, 66878884086, 66991592124, 67103679804,
  67215147119, 67325994060, 67436220619, 67545826786, 67654812552, 67763177906, 67870922837, 67978047333, 68084551383, 68190434974,
  68295698093, 68400340728, 68504362866, 68607764493, 68710545597, 68812706164, 68914246180, 69015165633, 69115464509, 69215142795,
  69314200478, 69412637546, 69510453986, 69607649786, 69704224934, 69800179418, 69895513228, 69990226352, 70084318781, 70177790504,
  70270641512, 70362871797, 70454481350, 70545470164, 70635838231, 70725585546, 70814712102, 70903217895, 70991102920, 71078367174,
  71165010654, 71251033358, 71336435284, 71421216432, 71505376802, 71588916396, 71671835215, 71754133263, 71835810543, 71916867059,
  71997302817, 72077117823, 72156312085, 72234885611, 72312838410, 72390170492, 72466881868, 72542972550, 72618442551, 72693291885,
  72767520566, 72841128610, 72914116034, 72986482855, 73058229092, 73129354764, 73199859892, 73269744497, 73339008602, 73407652229,
  73475675403, 73543078149, 73609860493, 73676022462, 73741564084, 73806485387, 73870786401, 73934467156, 73997527684, 74059968016,
  74121788186, 74182988227, 74243568174, 74303528062, 74362867927, 74421587806, 74479687736, 74537167756, 74594027905, 74650268222,
  74705888749, 74760889526, 74815270595, 74869031998, 74922173779, 74974695980, 75026598646, 75077881822, 75128545552, 75178589882,
  75228014858, 75276820526, 75325006933, 75372574126, 75419522152, 75465851058, 75511560892, 75556651701, 75601123534, 75644976438,
  75688210461, 75730825652, 75772822058, 75814199727, 75854958707, 75895099045, 75934620789, 75973523985, 76011808680, 76049474921,
  76086522753, 76122952222, 76158763372, 76193956248, 76228530893, 76262487350, 76295825661, 76328545867, 76360648008, 76392132124,
  76422998253, 76453246431, 76482876695, 76511889079, 76540283617, 76568060340, 76595219278, 76621760461, 76647683915, 76672989665,
  76697677735, 76721748147, 76745200919, 76768036069, 76790253612, 76811853561, 76832835926, 76853200715, 76872947932, 76892077580,
  76910589658, 76928484161, 76945761083, 76962420413, 76978462137, 76993886238, 77008692694, 77022881479, 77036452564, 77049405914,
  77061741491, 77073459251, 77084559145, 77095041119, 77104905114, 77114151065, 77122778900, 77130788541, 77138179903, 77144952895,
  77151107416, 77156643358, 77161560604, 77165859028, 77169538513, 77172598951, 77175040246, 77176862313, 77178065077, 77178648471,
  77178612435, 77177956920, 77176681882, 77174787287, 77172273107, 77169139323, 77165385923, 77161012902, 77156020262, 77150408012,
  77144176168, 77137324752, 77129853793, 77121763326, 77113053392, 77103724039, 77093775318, 77083207289, 77072020016, 77060213570,
  77047788027, 77034743468, 77021079979, 77006797650, 76991896577, 76976376860, 76960238603, 76943481914, 76926106906, 76908113695,
  76889502401, 76870273149, 76850426065, 76829961281, 76808878931, 76787179153, 76764862088, 76741927879, 76718376672, 76694208616,
  76669423864, 76644022570, 76618004891, 76591370984, 76564121009, 76536255128, 76507773504, 76478676303, 76448963691, 76418635836,
  76387692907, 76356135074, 76323962508, 76291175381, 76257773865, 76223758133, 76189128357, 76153884711, 76118027368, 76081556502,
  76044472285, 76006774890, 75968464489, 75929541254, 75890005355, 75849856962, 75809096244, 75767723369, 75725738503, 75683141810,
  75639933453, 75596113594, 75551682392, 75506640005, 75460986591, 75414722311, 75367847323, 75320361783, 75272265844, 75223559653,
  75174243356, 75124317094, 75073781005, 75022635225, 74970879885, 74918515113, 74865541032, 74811957759, 74757765406, 74702964081,
  74647553886, 74591534918, 74534907267, 74477671018, 74419826250, 74361373036, 74302311442, 74242641527, 74182363345, 74121476943,
  74059982362, 73997879635, 73935168787, 73871849835, 73807922787, 73743387644, 73678244398, 73612493031, 73546133517, 73479165818,
  73411589890, 73343405676, 73274613109, 73205212113, 73135202600, 73064584472, 72993357618, 72921521915, 72849077229, 72776023412,
  72702360303, 72628087728, 72553205500, 72477713417, 72401611261, 72324898801, 72247575790, 72169641963, 72091097041, 72011940726,
  71932172702, 71851792636, 71770800175, 71689194947, 71606976559, 71524144597, 71440698627, 71356638190, 71271962805, 71186671965,
  71100765139, 71014241767, 70927101262, 70839343009, 70750966361, 70661970640, 70572355134, 70482119096, 70391261742, 70299782248,
  70207679749, 70114953335, 70021602049, 69927624885, 69833020782, 69737788620, 69641927217, 69545435321, 69448311605, 69350554657,
  69252162970, 69153134928, 69053468783, 68953166008, 68852228056, 68750656724, 68648453959, 68545621141, 68442159630, 68338070744,
  68233355806, 68128016122, 68022052977, 67915467640, 67808261333, 67700435286, 67591990711, 67482928800, 67373250727, 67262957621,
  67152050564, 67040530674, 66928399105, 66815656881, 66702304982, 66588344478, 66473776392, 66358601757, 66242821726, 66126437237,
  66009449178, 65891858449, 65773665986, 65654872649, 65535479278, 65415486695, 65294895700, 65173707076, 65051921615, 64929540090,
  64806563224, 64682991719, 64558826289, 64434067628, 64308716472, 64182773474, 64056239172, 63929114147, 63801398960, 63673094702,
  63544201433, 63414719684, 63284649965, 63153992765, 63022748553, 62890917776, 62758500859, 62625498207, 62491910168, 62357737102,
  62222979349, 62087637225, 61951711025, 61815201021, 61678107427, 61540430469, 61402170351, 61263327255, 61123901337, 60983892693,
  60843301433, 60702127644, 60560371387, 60418032699, 60275111593, 60131608056, 59987522050, 59842853471, 59697602230, 59551768211,
  59405351272, 59258351244, 59110767932, 58962601628, 58813853025, 58664521746, 58514607473, 58364109769, 58213028168, 58061362264,
  57909111530, 57756275408, 57602853866, 57448846278, 57294251986, 57139070297, 56983300486, 56826941793, 56669993423, 56512454646,
  56354324594, 56195602363, 56036287011, 55876377663, 55715873299, 55554772858, 55393075348, 55230779626, 55067884844, 54904389883,
  54740293464, 54575594264, 54410290912, 54244381989, 54077866150, 53910741877, 53743007598, 53574661691, 53405702477, 53236128354,
  53065937531, 52895128155, 52723698314, 52551646234, 52378969980, 52205667245, 52031735972, 51857173961, 51681978807, 51506148271,
  51329679773, 51152570956, 50974819039, 50796421383, 50617375194, 50437677572, 50257325541, 50076315999, 49894645711, 49712311351,
  49529309474, 49345636509, 49161288767, 48976262391, 48790553521, 48604157996, 48417071490, 48229289506, 48040807363, 47851620181,
  47661722874, 47471110131, 47279776404, 47087715886, 46894922560, 46701390020, 46507111535, 46312080016, 46116287984, 45919727527,
  45722390258, 45524267258, 45325349036, 45125625385, 44925085323, 44723716976, 44521507418, 44318442481, 44114506472, 43909681816,
  43703948525, 43497282544, 43290228762, 43082785439, 42875012414, 42666936933, 42458464575, 42249593537, 42040317730, 41830639579,
  41620557225, 41410068788, 41199172367, 40987861655, 40776139103, 40564002750, 40351450615, 40138480696, 39925086447, 39711261239,
  39497012114, 39282346199, 39067242883, 38851695307, 38635720019, 38419310126, 38202468168, 37985215835, 37767517351, 37549365571,
  37330762988, 37111717029, 36892215490, 36672255940, 36451835910, 36230952923, 36009604459, 35787793073, 35565516216, 35342766134,
  35119540171, 34895840914, 34671665676, 34447022376, 34221897633, 33996272459, 33770154794, 33543541753, 33316524030, 33088927321,
  32860831909, 32632234780, 32403132877, 32173523103, 31943402316, 31712767331, 31481614918, 31249935900, 31017732860, 30785002427,
  30551741180, 30317945649, 30083612310, 29848731398, 29613305481, 29377330874, 29140803848, 28903720590, 28666070775, 28427856958,
  28189075170, 27949721352, 27709791391, 27469281107, 27228186252, 26986502506, 26744218550, 26501336852, 26257852869, 26013761977,
  25769059471, 25523740564, 25277888158, 25031570624, 24784606619, 24537005749, 24288747730, 24039827055, 23790253505, 23540005986,
  23289078698, 23037560751, 22785350945, 22532443094, 22278830913, 22024507958, 21769467666, 21513703352, 21257225305, 21000009355,
  20742048372, 20483335031, 20223879878, 19963657223, 19702659267, 19440896709, 19178342601, 18915046125, 18650960412, 18386057195,
  18120327458, 17853761911, 17586351045, 17318105958, 17048995726, 16779010054, 16508138387, 16236369831, 15963715682, 15690141910,
  15415636643, 15140187676, 14863816733, 14586494645, 14308156011, 14028841359, 13748524195, 13467167384, 13184796761, 12901352143,
  12616868929, 12331272697, 12044584621, 11756775880, 11467825621, 11177717902, 10886428415, 10593931646, 10300208661, 10005235784,
  9708988472, 9411442954, 9112566871, 8812356133, 8510755352, 8207732638, 7903254367, 7597284733, 7289785464, 6980716695,
  6670034778, 6357694185, 6043645464, 5727847043, 5410226918, 5090723133, 4769268480, 4445789233, 4120204466, 3792425478,
  3462353383, 3129882229, 2794880444, 2457206467, 2116697427, 1773162716, 1426378380, 1076070610, 721904047, 363451062,
  0]

private def c170_out : List Nat :=
[0, 301354078, 602108683, 902263792, 1201819384, 1500775437, 1799131929, 2096888839, 2394046145, 2690603825,
  2986561858, 3281920223, 3576678898, 3870837862, 4164397094, 4457356572, 4749716275, 5041476182, 5332636272, 5623196524,
  5913156917, 6202517430, 6491278042, 6779438732, 7066999479, 7353960263, 7640321062, 7926081856, 8211242625, 8495803348,
  8779764004, 9063124573, 9345885034, 9628045367, 9909605551, 10190565566, 10470925392, 10750685009, 11029844396, 11308403534,
  11586362402, 11863720980, 12140479248, 12416637186, 12692194775, 12967151994, 13241508824, 13515265245, 13788421238, 14060976782,
  14332931858, 14604286447, 14875040529, 15145194085, 15414747095, 15683699540, 15952051401, 16219802659, 16486953294, 16753503288,
  17019452621, 17284801275, 17549549230, 17813696468, 18077242970, 18340188717, 18602533691, 18864277873, 19125421244, 19385963786,
  19645905481, 19905246310, 20163986256, 20422125300, 20679663423, 20936600608, 21192936837, 21448672092, 21703806355, 21958339609,
  22212271836, 22465603018, 22718333138, 22970462178, 23221990121, 23472916950, 23723242647, 23972967196, 24222090579, 24470612779,
  24718533780, 24965853565, 25212572117, 25458689419, 25704205455, 25949120209, 26193433664, 26437145804, 26680256613, 26922766075,
  27164674173, 27405980892, 27646686217, 27886790131, 28126292619, 28365193665, 28603493254, 28841191370, 29078287999, 29314783125,
  29550676733, 29785968808, 30020659335, 30254748300, 30488235688, 30721121484, 30953405674, 31185088244, 31416169179, 31646648465,
  31876526088, 32105802034, 32334476289, 32562548839, 32790019670, 33016888769, 33243156123, 33468821718, 33693885540, 33918347576,
  34142207813, 34365466239, 34588122840, 34810177603, 35031630515, 35252481563, 35472730735, 35692378018, 35911423400, 36129866868,
  36347708410, 36564948014, 36781585667, 36997621357, 37213055072, 37427886800, 37642116529, 37855744247, 38068769942, 38281193603,
  38493015217, 38704234773, 38914852259, 39124867663, 39334280974, 39543092180, 39751301269, 39958908229, 40165913049, 40372315718,
  40578116224, 40783314555, 40987910699, 41191904645, 41395296381, 41598085896, 41800273178, 42001858215, 42202840995, 42403221507,
  42602999739, 42802175679, 43000749316, 43198720638, 43396089633, 43592856289, 43789020595, 43984582538, 44179542107, 44373899290,
  44567654076, 44760806452, 44953356407, 45145303929, 45336649006, 45527391626, 45717531778, 45907069449, 46096004628, 46284337303,
  46472067463, 46659195096, 46845720190, 47031642734, 47216962716, 47401680124, 47585794947, 47769307174, 47952216793, 48134523792,
  48316228161, 48497329888, 48677828962, 48857725372, 49037019107, 49215710156, 49393798509, 49571284154, 49748167081, 49924447279,
  50100124738, 50275199447, 50449671396, 50623540575, 50796806974, 50969470583, 51141531392, 51312989392, 51483844573, 51654096925,
  51823746439, 51992793106, 52161236918, 52329077865, 52496315939, 52662951131, 52828983432, 52994412835, 53159239331, 53323462913,
  53487083573, 53650101303, 53812516096, 53974327945, 54135536843, 54296142783, 54456145758, 54615545762, 54774342789, 54932536833,
  55090127888, 55247115948, 55403501008, 55559283063, 55714462107, 55869038136, 56023011145, 56176381130, 56329148086, 56481312010,
  56632872898, 56783830746, 56934185551, 57083937309, 57233086018, 57381631675, 57529574277, 57676913822, 57823650309, 57969783735,
  58115314098, 58260241397, 58404565631, 58548286798, 58691404898, 58833919930, 58975831893, 59117140787, 59257846612, 59397949368,
  59537449056, 59676345675, 59814639226, 59952329710, 60089417128, 60225901481, 60361782770, 60497060996, 60631736160, 60765808264,
  60899277310, 61032143300, 61164406235, 61296066118, 61427122950, 61557576734, 61687427472, 61816675166, 61945319819, 62073361432,
  62200800009, 62327635551, 62453868061, 62579497541, 62704523994, 62828947422, 62952767827, 63075985211, 63198599577, 63320610926,
  63442019261, 63562824583, 63683026894, 63802626195, 63921622487, 64040015771, 64157806049, 64274993320, 64391577585, 64507558844,
  64622937097, 64737712343, 64851884581, 64965453809, 65078420026, 65190783229, 65302543415, 65413700581, 65524254723, 65634205836,
  65743553915, 65852298954, 65960440947, 66067979886, 66174915763, 66281248569, 66386978294, 66492104927, 66596628458, 66700548876,
  66803866168, 66906580322, 67008691326, 67110199166, 67211103829, 67311405302, 67411103571, 67510198622, 67608690441, 67706579014,
  67803864327, 67900546366, 67996625118, 68092100568, 68186972703, 68281241509, 68374906973, 68467969082, 68560427823, 68652283184,
  68743535152, 68834183715, 68924228862, 69013670582, 69102508865, 69190743700, 69278375078, 69365402989, 69451827425, 69537648378,
  69622865840, 69707479804, 69791490264, 69874897214, 69957700649, 70039900565, 70121496957, 70202489823, 70282879160, 70362664967,
  70441847243, 70520425987, 70598401200, 70675772882, 70752541036, 70828705665, 70904266772, 70979224361, 71053578437, 71127329006,
  71200476075, 71273019650, 71344959740, 71416296354, 71487029501, 71557159191, 71626685436, 71695608248, 71763927639, 71831643623,
  71898756214, 71965265427, 72031171278, 72096473783, 72161172959, 72225268824, 72288761397, 72351650697, 72413936744, 72475619559,
  72536699162, 72597175576, 72657048824, 72716318928, 72774985912, 72833049801, 72890510620, 72947368394, 73003623150, 73059274914,
  73114323713, 73168769575, 73222612529, 73275852603, 73328489826, 73380524227, 73431955837, 73482784686, 73533010804, 73582634222,
  73631654972, 73680073085, 73727888592, 73775101525, 73821711916, 73867719796, 73913125198, 73957928154, 74002128695, 74045726853,
  74088722661, 74131116149, 74172907350, 74214096294, 74254683012, 74294667535, 74334049894, 74372830117, 74411008235, 74448584276,
  74485558268, 74521930239, 74557700216, 74592868225, 74627434292, 74661398441, 74694760696, 74727521079, 74759679612, 74791236315,
  74822191208, 74852544308, 74882295633, 74911445197, 74939993015, 74967939099, 74995283459, 75022026105, 75048167043, 75073706279,
  75098643816, 75122979656, 75146713798, 75169846238, 75192376971, 75214305989, 75235633281, 75256358834, 75276482632, 75296004656,
  75314924884, 75333243291, 75350959848, 75368074523, 75384587281, 75400498082, 75415806882, 75430513634, 75444618287, 75458120784,
  75471021063, 75483319060, 75495014702, 75506107914, 75516598613, 75526486712, 75535772115, 75544454723, 75552534427, 75560011112,
  75566884654, 75573154923, 75578821778, 75583885070, 75588344657, 75592200408, 75595452203, 75598099932, 75600143496, 75601582802,
  75602417766, 75602648312, 75602274372, 75601295886, 75599712800, 75597525068, 75594732652, 75591335520, 75587333648, 75582727017,
  75577515616, 75571699440, 75565278490, 75558252773, 75550622303, 75542387098, 75533547182, 75524102586, 75514053345, 75503399502,
  75492141103, 75480278200, 75467810849, 75454739112, 75441063055, 75426782747, 75411898263, 75396409681, 75380317083, 75363620555,
  75346320187, 75328416072, 75309908307, 75290796991, 75271082228, 75250764125, 75229842791, 75208318338, 75186190880, 75163460535,
  75140127424, 75116191669, 75091653395, 75066512727, 75040769792, 75014424721, 74987477644, 74959928695, 74931778007, 74903025715,
  74873671956, 74843716867, 74813160586, 74782003251, 74750245002, 74717885978, 74684926319, 74651366164, 74617205654, 74582444929,
  74547084128, 74511123389, 74474562852, 74437402654, 74399642931, 74361283820, 74322325456, 74282767973, 74242611503, 74201856176,
  74160502121, 74118549466, 74075998335, 74032848852, 73989101141, 73944755329, 73899811539, 73854269893, 73808130509, 73761393500,
  73714058977, 73666127047, 73617597813, 73568471377, 73518747835, 73468427281, 73417509802, 73365995481, 73313884396, 73261176619,
  73207872218, 73153971255, 73099473785, 73044379859, 72988689520, 72932402807, 72875519751, 72818040377, 72759964703, 72701292741,
  72642024498, 72582159972, 72521699153, 72460642023, 72398988555, 72336738716, 72273892462, 72210449741, 72146410491, 72081774641,
  72016542110, 71950712808, 71884286633, 71817263473, 71749643206, 71681425699, 71612610807, 71543198372, 71473188225, 71402580183,
  71331374051, 71259569620, 71187166668, 71114164958, 71040564239, 70966364244, 70891564692, 70816165284, 70740165705, 70663565623,
  70586364689, 70508562534, 70430158771, 70351152994, 70271544775, 70191333667, 70110519200, 70029100882, 69947078197, 69864450605,
  69781217539, 69697378406, 69612932586, 69527879428, 69442218252, 69355948346, 69269068964, 69181579326, 69093478613, 69004765968,
  68915440491, 68825501240, 68734947224, 68643777402, 68551990680, 68459585906, 68366561863, 68272917267, 68178650756, 68083760885,
  67988246114, 67892104794, 67795335144, 67697938579, 67599916496, 67501270634, 67402002883, 67302114568, 67201606993, 67100481420,
  66998739118, 66896381336, 66793409307, 66689824244, 66585627316, 66480819699, 66375402552, 66269377014, 66162744207, 66055505206,
  65947661043, 65839212783, 65730161529, 65620508254, 65510253887, 65399399447, 65287945908, 65175894252, 65063245584, 64950000791,
  64836160713, 64721726201, 64606698142, 64491077349, 64374864613, 64258060708, 64140666389, 64022682390, 63904109457, 63784948316,
  63665199643, 63544864096, 63423942342, 63302435030, 63180342851, 63057666413, 62934406209, 62810562777, 62686136633, 62561128824,
  62435539366, 62309368747, 62182617434, 62055285874, 61927374493, 61798883695, 61669813864, 61540165363, 61409938497, 61279133587,
  61147750930, 61015790802, 60883253458, 60750139129, 60616447988, 60482180222, 60347335996, 60211915451, 60075918705, 59939345815,
  59802196853, 59664471866, 59526170877, 59387293886, 59247840867, 59107811770, 58967206520, 58826024975, 58684267009, 58541932470,
  58399021179, 58255532931, 58111467495, 57966825127, 57821606485, 57675811156, 57529438786, 57382488904, 57234961009, 57086854660,
  56938169296, 56788904324, 56639059679, 56488634702, 56337628699, 56186040946, 56033870683, 55881117118, 55727779422, 55573856833,
  55419348452, 55264253341, 55108570526, 54952299101, 54795438013, 54637986171, 54479942551, 54321305979, 54162075576, 54002250192,
  53841828518, 53680809200, 53519190837, 53356971980, 53194151255, 53030727113, 52866697953, 52702062123, 52536817916, 52370963701,
  52204497657, 52037417903, 51869722498, 51701409640, 51532477367, 51362923342, 51192745482, 51021941559, 50850509140, 50678445958,
  50505749406, 50332417101, 50158446235, 49983834142, 49808578001, 49632674887, 49456121796, 49278915600, 49101053040, 48922530763,
  48743345297, 48563493048, 48382970300, 48201773171, 48019897778, 47837339933, 47654095286, 47470159315, 47285527314, 47100194380,
  46914155403, 46727405048, 46539937742, 46351747654, 46162828744, 45973174583, 45782778416, 45591633132, 45399731228, 45207064770,
  45013625347, 44819404018, 44624391270, 44428576872, 44231949821, 44034498221, 43836209123, 43637068339, 43437060153, 43236166968,
  43034368776, 42831641500, 42628526423, 42425021805, 42221187485, 42017050709, 41812517055, 41607584721, 41402247619, 41196508173,
  40990364524, 40783814791, 40576857075, 40369485067, 40161701219, 39953503571, 39744890140, 39535858925, 39326403381, 39116516877,
  38906206457, 38695479247, 38484314635, 38272705764, 38060669180, 37848197992, 37635294738, 37421981109, 37208221329, 36994008254,
  36779344376, 36564237122, 36348674287, 36132653441, 35916172116, 35699227834, 35481818075, 35263945393, 35045607240, 34826795862,
  34607508603, 34387748051, 34167511517, 33946806922, 33725620883, 33503934414, 33281755453, 33059081117, 32836002098, 32612344093,
  32388187386, 32163528961, 31938365763, 31712694693, 31486512610, 31259816329, 31032602621, 30804862307, 30576597972, 30347806243,
  30118483701, 29888626874, 29658232239, 29427290031, 29195802818, 28963766915, 28731178593, 28498034040, 28264322929, 28030047816,
  27795204733, 27559789619, 27323798362, 27087226782, 26850070632, 26612325591, 26373980339, 26135037346, 25895492068, 25655339881,
  25414576080, 25173195878, 24931282176, 24688903347, 24445878046, 24202215881, 23957896566, 23712914595, 23467279749, 23220970934,
  22973982350, 22726403107, 22478132006, 22229162859, 21979489383, 21729105133, 21478003546, 21226177936, 20973638594, 20720361348,
  20466339069, 20211564432, 19956047983, 19699764033, 19442704782, 19184880928, 18926265524, 18666907753, 18406760744, 18145796232,
  17884005199, 17621378356, 17357906195, 17093599813, 16828428285, 16562381318, 16295448356, 16027618504, 15758903059, 15489267991,
  15218701428, 14947191165, 14674758926, 14401375542, 14126975612, 13851599664, 13575221205, 13297803098, 13019371180, 12739865266,
  12459320756, 12177663229, 11894913857, 11611043821, 11326032266, 11039863251, 10752512468, 10463954404, 10174170123, 9883135950,
  9590827342, 9297220529, 9002283150, 8706011116, 8408349039, 8109265030, 7808725463, 7506694534, 7203133969, 6898003904,
  6591260691, 6282858802, 5972748785, 5660889069, 5347207649, 5031642568, 4714126620, 4394586077, 4072940015, 3749099732,
  3422966341, 3094433891, 2763370811, 2429635538, 2093065202, 1753469195, 1410623563, 1064254498, 714026639, 359512358,
  0]

private def c171_out : List Nat :=
[0, 299726870, 598857315, 897391319, 1195328864, 1492669933, 1789414508, 2085562573, 2381114110, 2676069102,
  2970427532, 3264189383, 3557354639, 3849923282, 4141895295, 4433270661, 4724049364, 5014231386, 5303816711, 5592805322,
  5881197203, 6168992336, 6456190705, 6742792293, 7028797084, 7314205061, 7599016207, 7883230506, 8166847941, 8449868496,
  8732292155, 9014118901, 9295348717, 9575981587, 9856017495, 10135456425, 10414298360, 10692543284, 10970191181, 11247242035,
  11523695830, 11799552549, 12074812177, 12349474697, 12623540094, 12897008352, 13169879454, 13442153385, 13713830129, 13984909670,
  14255391992, 14525277080, 14794564918, 15063255490, 15331348781, 15598844775, 15865743456, 16132044809, 16397748819, 16662855470,
  16927364747, 17191276635, 17454591118, 17717308181, 17979427809, 18240949987, 18501874699, 18762201931, 19021931668, 19281063895,
  19539598597, 19797535759, 20054875366, 20311617404, 20567761858, 20823308713, 21078257955, 21332609570, 21586363543, 21839519859,
  22092078504, 22344039465, 22595402726, 22846168274, 23096336095, 23345906175, 23594878499, 23843253054, 24091029826, 24338208802,
  24584789968, 24830773310, 25076158814, 25320946468, 25565136257, 25808728169, 26051722190, 26294118307, 26535916507, 26777116777,
  27017719104, 27257723475, 27497129877, 27735938298, 27974148724, 28211761144, 28448775544, 28685191913, 28921010237, 29156230505,
  29390852704, 29624876823, 29858302849, 30091130770, 30323360574, 30554992250, 30786025785, 31016461168, 31246298388, 31475537433,
  31704178291, 31932220951, 32159665401, 32386511631, 32612759629, 32838409384, 33063460884, 33287914119, 33511769078, 33735025750,
  33957684125, 34179744191, 34401205938, 34622069355, 34842334432, 35062001158, 35281069522, 35499539514, 35717411124, 35934684342,
  36151359157, 36367435559, 36582913537, 36797793082, 37012074183, 37225756830, 37438841013, 37651326722, 37863213947, 38074502678,
  38285192905, 38495284617, 38704777805, 38913672458, 39121968567, 39329666121, 39536765110, 39743265524, 39949167353, 40154470587,
  40359175215, 40563281227, 40766788613, 40969697362, 41172007464, 41373718909, 41574831687, 41775345786, 41975261197, 42174577909,
  42373295911, 42571415193, 42768935744, 42965857553, 43162180610, 43357904904, 43553030425, 43747557161, 43941485102, 44134814237,
  44327544556, 44519676047, 44711208700, 44902142504, 45092477448, 45282213521, 45471350713, 45659889013, 45847828409, 46035168891,
  46221910449, 46408053071, 46593596747, 46778541466, 46962887217, 47146633990, 47329781774, 47512330559, 47694280334, 47875631088,
  48056382811, 48236535493, 48416089123, 48595043691, 48773399187, 48951155601, 49128312922, 49304871141, 49480830248, 49656190233,
  49830951086, 50005112798, 50178675359, 50351638760, 50524002992, 50695768045, 50866933910, 51037500579, 51207468042, 51376836291,
  51545605317, 51713775111, 51881345666, 52048316973, 52214689024, 52380461811, 52545635327, 52710209563, 52874184513, 53037560169,
  53200336524, 53362513571, 53524091303, 53685069713, 53845448795, 54005228542, 54164408949, 54322990009, 54480971717, 54638354067,
  54795137053, 54951320671, 55106904915, 55261889780, 55416275262, 55570061356, 55723248057, 55875835362, 56027823266, 56179211766,
  56330000858, 56480190538, 56629780803, 56778771651, 56927163078, 57074955082, 57222147660, 57368740809, 57514734528, 57660128814,
  57804923666, 57949119082, 58092715061, 58235711601, 58378108701, 58519906359, 58661104575, 58801703349, 58941702679, 59081102566,
  59219903009, 59358104007, 59495705561, 59632707670, 59769110335, 59904913556, 60040117334, 60174721668, 60308726560, 60442132009,
  60574938017, 60707144584, 60838751711, 60969759399, 61100167648, 61229976459, 61359185833, 61487795771, 61615806274, 61743217342,
  61870028977, 61996241178, 62121853947, 62246867284, 62371281189, 62495095662, 62618310704, 62740926315, 62862942494, 62984359241,
  63105176556, 63225394437, 63345012884, 63464031895, 63582451469, 63700271604, 63817492298, 63934113547, 64050135349, 64165557701,
  64280380599, 64394604038, 64508228014, 64621252521, 64733677553, 64845503104, 64956729166, 65067355732, 65177382793, 65286810339,
  65395638361, 65503866847, 65611495786, 65718525165, 65824954971, 65930785191, 66036015811, 66140646816, 66244678191, 66348109922,
  66450941993, 66553174389, 66654807093, 66755840090, 66856273364, 66956106898, 67055340676, 67153974683, 67252008902, 67349443317,
  67446277912, 67542512672, 67638147581, 67733182623, 67827617784, 67921453048, 68014688402, 68107323831, 68199359321, 68290794859,
  68381630432, 68471866027, 68561501632, 68650537236, 68738972827, 68826808395, 68914043930, 69000679423, 69086714864, 69172150246,
  69256985560, 69341220800, 69424855959, 69507891032, 69590326014, 69672160900, 69753395686, 69834030370, 69914064949, 69993499422,
  70072333787, 70150568045, 70228202197, 70305236244, 70381670188, 70457504032, 70532737779, 70607371434, 70681405003, 70754838491,
  70827671905, 70899905252, 70971538541, 71042571781, 71113004981, 71182838152, 71252071305, 71320704452, 71388737606, 71456170780,
  71523003989, 71589237247, 71654870570, 71719903974, 71784337476, 71848171093, 71911404844, 71974038748, 72036072824, 72097507092,
  72158341573, 72218576288, 72278211259, 72337246509, 72395682061, 72453517938, 72510754164, 72567390764, 72623427764, 72678865188,
  72733703063, 72787941415, 72841580272, 72894619660, 72947059607, 72998900140, 73050141288, 73100783080, 73150825543, 73200268707,
  73249112600, 73297357252, 73345002691, 73392048947, 73438496049, 73484344025, 73529592905, 73574242718, 73618293492, 73661745256,
  73704598038, 73746851866, 73788506768, 73829562771, 73870019902, 73909878188, 73949137654, 73987798326, 74025860228, 74063323384,
  74100187817, 74136453550, 74172120604, 74207189000, 74241658758, 74275529896, 74308802432, 74341476382, 74373551761, 74405028583,
  74435906860, 74466186603, 74495867822, 74524950524, 74553434716, 74581320402, 74608607584, 74635296262, 74661386435, 74686878100,
  74711771250, 74736065877, 74759761970, 74782859516, 74805358499, 74827258901, 74848560699, 74869263869, 74889368384, 74908874212,
  74927781318, 74946089665, 74963799210, 74980909908, 74997421709, 75013334559, 75028648399, 75043363167, 75057478794, 75070995207,
  75083912328, 75096230072, 75107948350, 75119067066, 75129586117, 75139505394, 75148824780, 75157544151, 75165663374, 75173182308,
  75180100801, 75186418712, 75192135909, 75197252267, 75201767673, 75205682024, 75208995228, 75211707198, 75213817857, 75215327134,
  75216234967, 75216541301, 75216246087, 75215349285, 75213850860, 75211750785, 75209049040, 75205745611, 75201840490, 75197333675,
  75192225170, 75186514985, 75180203137, 75173289647, 75165774542, 75157657854, 75148939621, 75139619886, 75129698698, 75119176111,
  75108052182, 75096326973, 75084000551, 75071072987, 75057544355, 75043414734, 75028684207, 75013352859, 74997420780, 74980888063,
  74963754805, 74946021104, 74927687063, 74908752789, 74889218389, 74869083975, 74848349660, 74827015559, 74805081793, 74782548482,
  74759415748, 74735683715, 74711352509, 74686422258, 74660893090, 74634765136, 74608038528, 74580713398, 74552789879, 74524268107,
  74495148216, 74465430342, 74435114622, 74404201192, 74372690188, 74340581747, 74307876006, 74274573102, 74240673170, 74206176346,
  74171082764, 74135392559, 74099105864, 74062222811, 74024743531, 73986668155, 73947996810, 73908729623, 73868866719, 73828408221,
  73787354250, 73745704926, 73703460368, 73660620698, 73617186037, 73573156501, 73528532203, 73483313253, 73437499758, 73391091819,
  73344089535, 73296493004, 73248302318, 73199517565, 73150138829, 73100166188, 73049599715, 72998439478, 72946685541, 72894337960,
  72841396787, 72787862068, 72733733843, 72679012145, 72623697001, 72567788432, 72511286451, 72454191067, 72396502282, 72338220089,
  72279344475, 72219875418, 72159812887, 72099156844, 72037907241, 71976064023, 71913627124, 71850596469, 71786971973, 71722753542,
  71657941071, 71592534445, 71526533538, 71459938214, 71392748324, 71324963707, 71256584191, 71187609590, 71118039707, 71047874330,
  70977113234, 70905756179, 70833802912, 70761253164, 70688106651, 70614363072, 70540022111, 70465083434, 70389546690, 70313411509,
  70236677503, 70159344264, 70081411364, 70002878355, 69923744767, 69844010107, 69763673859, 69682735483, 69601194413, 69519050057,
  69436301794, 69352948976, 69268990924, 69184426927, 69099256242, 69013478091, 68927091658, 68840096089, 68752490488, 68664273916,
  68575445388, 68486003868, 68395948267, 68305277438, 68213990172, 68122085192, 68029561145, 67936416595, 67842650012, 67748259758,
  67653244065, 67557604333, 67461341944, 67364458261, 67266954989, 67168833982, 67070096532, 66970743913, 66870777355, 66770198095,
  66669007353, 66567206330, 66464796209, 66361778129, 66258153237, 66153922662, 66049087514, 65943648886, 65837607825, 65730965334,
  65623722451, 65515880250, 65407439678, 65298401635, 65188767115, 65078537064, 64967712439, 64856294316, 64744283557, 64631680977,
  64518487401, 64404703692, 64290330636, 64175369002, 64059819539, 63943682977, 63826960028, 63709651413, 63591757835, 63473279948,
  63354218386, 63234573794, 63114346799, 62993538069, 62872148190, 62750177635, 62627626919, 62504496538, 62380787516, 62256499850,
  62131634008, 62006190437, 61880169563, 61753571793, 61626397512, 61498647084, 61370320853, 61241419106, 61111942145, 60981890249,
  60851263676, 60720062663, 60588287423, 60455938113, 60323014902, 60189517938, 60055447346, 59920803228, 59785585624, 59649794589,
  59513430156, 59376492333, 59238981103, 59100896426, 58962238237, 58823006446, 58683200898, 58542821452, 58401867942, 58260340176,
  58118237936, 57975560976, 57832309538, 57688484261, 57544084720, 57399110549, 57253561265, 57107436357, 56960735373, 56813457740,
  56665602856, 56517170642, 56368160428, 56218571512, 56068403159, 55917654602, 55766325038, 55614413632, 55461919611, 55308842068,
  55155180058, 55000932600, 54846098779, 54690677535, 54534667771, 54378068456, 54220878409, 54063096743, 53904722303, 53745753774,
  53586189797, 53426028967, 53265269830, 53103911007, 52941950946, 52779388042, 52616220641, 52452447032, 52288065581, 52123074465,
  51957471802, 51791255650, 51624424205, 51456975502, 51288907207, 51120217235, 50950903359, 50780963148, 50610394336, 50439194318,
  50267360712, 50094890714, 49921781661, 49748030736, 49573635017, 49398591507, 49222897082, 49046548489, 48869542383, 48691875300,
  48513543652, 48334543733, 48154871671, 47974523591, 47793495317, 47611782512, 47429380667, 47246285090, 47062490893, 46877992983,
  46692786041, 46506864514, 46320222592, 46132854256, 45944753100, 45755912394, 45566325055, 45375983609, 45184880153, 44993006312,
  44800353180, 44606911286, 44412670443, 44217619696, 44021747203, 43825040075, 43627484189, 43429063904, 43229761708, 43029557693,
  42828427903, 42626912044, 42425008384, 42222715183, 42020092280, 41817166920, 41613844683, 41410123766, 41205998080, 41001470051,
  40796537819, 40591199503, 40385453204, 40179292613, 39972720182, 39765733951, 39558331937, 39350512139, 39142268012, 38933592925,
  38724493922, 38514978129, 38305024934, 38094627479, 37883802312, 37672542540, 37460850703, 37248748491, 37036200128, 36823198470,
  36609746009, 36395850172, 36181498754, 35966689325, 35751419416, 35535686551, 35319488209, 35102826944, 34885700208, 34668100247,
  34450024405, 34231475270, 34012450153, 33792956975, 33572982353, 33352507301, 33131539757, 32910076838, 32688209236, 32465762648,
  32242817357, 32019370349, 31795418567, 31570958914, 31345988248, 31120503384, 30894501093, 30667972196, 30440919277, 30213338965,
  29985227840, 29756582430, 29527399212, 29297668421, 29067392625, 28836568139, 28605191234, 28373258098, 28140758404, 27907694708,
  27674063042, 27439859345, 27205079505, 26969719342, 26733774609, 26497240985, 26260107150, 26022375573, 25784041711, 25545100941,
  25305548557, 25065379772, 24824677487, 24583510075, 24341696191, 24099245443, 23856137545, 23612366991, 23367943562, 23122846164,
  22877068997, 22630701171, 22383641487, 22135883757, 21887421698, 21638248865, 21388358695, 21137744502, 20886416577, 20634350748,
  20381539886, 20127976666, 19873671634, 19618599101, 19362751267, 19106138830, 18848734843, 18590588489, 18331652897, 18071899802,
  17811320186, 17549904760, 17287644016, 17024549051, 16760588940, 16495753389, 16230031844, 15963413409, 15695909381, 15427485730,
  15158130584, 14887831738, 14616610916, 14344438949, 14071250436, 13797085905, 13521918862, 13245712172, 12968491671, 12690197174,
  12410864081, 12130417970, 11848880015, 11566221396, 11282421258, 10997463660, 10711324294, 10423977647, 10135404783, 9845582027,
  9554484836, 9262089440, 8968363478, 8673302861, 8376852201, 8078979608, 7779651458, 7478831945, 7176482797, 6872564149,
  6567032353, 6259841881, 5950943281, 5640294981, 5327824978, 5013471314, 4697166783, 4378837657, 4058403012, 3735774145,
  3410852171, 3083531138, 2753679475, 2421155619, 2085796700, 1747412110, 1405777895, 1060620247, 711603805, 358300941,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 1000 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 870 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118678581 119598570 1000000 tailC_130_1024 870 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 815704432306 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    815704432306 * 919989 ^ 300 ≤ 12 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 12 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 1000, (runPrimalTours 1000 130 1024 300 (gsInitList180 1000)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 1000) (b := 130) (epsP := 1024) (s_sub_b := 870) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118678581) (bp := 119598570) (p := 919989) (q := 1000000)
    (D := 1000000000) (A := 815704432306) (B := 12) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 1000 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 830) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 1000 170 44000 9 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 830) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 1000 170 44000 23 u130 = c170_out := by
  have ha0 : runPrimalTours 1000 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 1000 170 44000 23 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 1000 170 44000 t u130) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 1000 170 44000 14 9 u130).trans
        ((congrArg (runPrimalTours 1000 170 44000 9) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 1000 171 44000 4 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 829) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 1000 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 1000 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 298063726 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 1000 W14_D_FIN W14_EPS_172 (runCone 1000 w14OuterCone c171_out) = 298063726 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 298063726 D24 (72083665 * 72083665) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 1000 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 1000 1000 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 1000 1000 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 1000, (gsSchedUQ24_180 1000 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 1000 w14OuterStages = (runPrimalTours 1000 171 W14_EPS_172 4 (runPrimalTours 1000 170 W14_EPS_172 23 (runPrimalTours 1000 130 W14_EPS_PRE 300 (gsInitList180 1000)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 1000 w14OuterStages = (runPrimalTours 1000 171 44000 4 (runPrimalTours 1000 170 44000 23 (runPrimalTours 1000 130 1024 300 (gsInitList180 1000)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 1000, (runPrimalTours 1000 170 44000 23 (runPrimalTours 1000 130 1024 300 (gsInitList180 1000))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 1000 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 1000) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 1000) (le_refl 1000)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 1000) (le_refl 1000)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 298063726 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 1000 W14_D_FIN W14_EPS_172
            (runCone 1000 w14OuterCone (gsSchedUQ24_180 1000 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 1000 W14_D_FIN W14_EPS_172 (runCone 1000 w14OuterCone c171_out) := hmono_n
      _ = 298063726 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((298063726 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((72083665 * 72083665 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
