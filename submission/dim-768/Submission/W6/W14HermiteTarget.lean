import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 768` Hermite Multiplier (`gamma = 8972671 / 10000 = 897.267100`)

Certifies the complete Wave-16 outer schedule (`130x200 -> 169x1 -> 170x11 -> 171x3 -> 172x10` + 3-sweep `172`-cone [514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `228148399` (`gamma_exact = 897.265800 <= 897.267100`).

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
def W14_GAMMA_NUM : Nat := 8972671
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 200 W14_EPS_PRE
  , .primal 169 1 W14_EPS_172
  , .primal 170 11 W14_EPS_172
  , .primal 171 3 W14_EPS_172
  , .primal 172 10 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨514, 172, W14_EPS_172⟩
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
[0, 1937356096, 3869660416, 5796912960, 7719113728, 9636262720, 11548359936, 13455405376, 15357399040, 17254340928,
  19146231040, 21033069376, 22914855936, 24791590720, 26663273728, 28529904960, 30391484416, 32248012096, 34099488000, 35945912128,
  37787284480, 39623605056, 41454873856, 43281090880, 45102256128, 46918369600, 48729431296, 50535441216, 52336399360, 54132305728,
  55923160320, 57708963136, 59489714176, 61265413440, 63036060928, 64801656640, 66562200576, 68317692736, 70068133120, 71813521728,
  73553858560, 75289143616, 77019376896, 78744558400, 80464688128, 82179766080, 83889792256, 85594766656, 87294689280, 88989560128,
  90679379200, 92364146496, 94043862016, 95718525760, 97388137728, 99052697920, 100712206336, 102366662976, 104016067840, 105660420928,
  107299722240, 108933971776, 110563169536, 112187315520, 113806409728, 115420452160, 117029442816, 118633381696, 120232268800, 121826104128,
  123414887680, 124998619456, 126577299456, 128150927680, 129719504128, 131283028800, 132841501696, 134394922816, 135943292160, 137486609728,
  139024875520, 140558089536, 142086251776, 143609362240, 145127420928, 146640427840, 148148382976, 149651286336, 151149137920, 152641937728,
  154129685760, 155612382016, 157090026496, 158562619200, 160030160128, 161492649280, 162950086656, 164402472256, 165849806080, 167292088128,
  168729318400, 170161496896, 171588623616, 173010698560, 174427721728, 175839693120, 177246612736, 178648480576, 180045296640, 181437060928,
  182823773440, 184205434176, 185582043136, 186953600320, 188320105728, 189681559360, 191037961216, 192389311296, 193735609600, 195076856128,
  196413050880, 197744193856, 199070285056, 200391324480, 201707312128, 203018248000, 204324132096, 205624964416, 206920744960, 208211473728,
  209497150720, 210777775936, 212053349376, 213323871040, 214589340928, 215849759040, 217105125376, 218355439936, 219600702720, 220840913728,
  222076072960, 223306180416, 224531236096, 225751240000, 226966192128, 228176092480, 229380941056, 230580737856, 231775482880, 232965176128,
  234149817600, 235329407296, 236503945216, 237673431360, 238837865728, 239997248320, 241151579136, 242300858176, 243445085440, 244584260928,
  245718384640, 246847456576, 247971476736, 249090445120, 250204361728, 251313226560, 252417039616, 253515800896, 254609510400, 255698168128,
  256781774080, 257860328256, 258933830656, 260002281280, 261065680128, 262124027200, 263177322496, 264225566016, 265268757760, 266306897728,
  267339985920, 268368022336, 269391006976, 270408939840, 271421820928, 272429650240, 273432427776, 274430153536, 275422827520, 276410449728,
  277393020160, 278370538816, 279343005696, 280310420800, 281272784128, 282230095680, 283182355456, 284129563456, 285071719680, 286008824128,
  286940876800, 287867877696, 288789826816, 289706724160, 290618569728, 291525363520, 292427105536, 293323795776, 294215434240, 295102020928,
  295983555840, 296860038976, 297731470336, 298597849920, 299459177728, 300315453760, 301166678016, 302012850496, 302853971200, 303690040128,
  304521057280, 305347022656, 306167936256, 306983798080, 307794608128, 308600366400, 309401072896, 310196727616, 310987330560, 311772881728,
  312553381120, 313328828736, 314099224576, 314864568640, 315624860928, 316380101440, 317130290176, 317875427136, 318615512320, 319350545728,
  320080527360, 320805457216, 321525335296, 322240161600, 322949936128, 323654658880, 324354329856, 325048949056, 325738516480, 326423032128,
  327102496000, 327776908096, 328446268416, 329110576960, 329769833728, 330424038720, 331073191936, 331717293376, 332356343040, 332990340928,
  333619287040, 334243181376, 334862023936, 335475814720, 336084553728, 336688240960, 337286876416, 337880460096, 338468992000, 339052472128,
  339630900480, 340204277056, 340772601856, 341335874880, 341894096128, 342447265600, 342995383296, 343538449216, 344076463360, 344609425728,
  345137336320, 345660195136, 346178002176, 346690757440, 347198460928, 347701112640, 348198712576, 348691260736, 349178757120, 349661201728,
  350138594560, 350610935616, 351078224896, 351540462400, 351997648128, 352449782080, 352896864256, 353338894656, 353775873280, 354207800128,
  354634675200, 355056498496, 355473270016, 355884989760, 356291657728, 356693273920, 357089838336, 357481350976, 357867811840, 358249220928,
  358625578240, 358996883776, 359363137536, 359724339520, 360080489728, 360431588160, 360777634816, 361118629696, 361454572800, 361785464128,
  362111303680, 362432091456, 362747827456, 363058511680, 363364144128, 363664724800, 363960253696, 364250730816, 364536156160, 364816529728,
  365091851520, 365362121536, 365627339776, 365887506240, 366142620928, 366392683840, 366637694976, 366877654336, 367112561920, 367342417728,
  367567221760, 367786974016, 368001674496, 368211323200, 368415920128, 368615465280, 368809958656, 368999400256, 369183790080, 369363128128,
  369537414400, 369706648896, 369870831616, 370029962560, 370184041728, 370333069120, 370477044736, 370615968576, 370749840640, 370878660928,
  371002429440, 371121146176, 371234811136, 371343424320, 371446985728, 371545495360, 371638953216, 371727359296, 371810713600, 371889016128,
  371962266880, 372030465856, 372093613056, 372151708480, 372204752128, 372252744000, 372295684096, 372333572416, 372366408960, 372394193728,
  372416926720, 372434607936, 372447237376, 372454815040, 372457340928, 372454815040, 372447237376, 372434607936, 372416926720, 372394193728,
  372366408960, 372333572416, 372295684096, 372252744000, 372204752128, 372151708480, 372093613056, 372030465856, 371962266880, 371889016128,
  371810713600, 371727359296, 371638953216, 371545495360, 371446985728, 371343424320, 371234811136, 371121146176, 371002429440, 370878660928,
  370749840640, 370615968576, 370477044736, 370333069120, 370184041728, 370029962560, 369870831616, 369706648896, 369537414400, 369363128128,
  369183790080, 368999400256, 368809958656, 368615465280, 368415920128, 368211323200, 368001674496, 367786974016, 367567221760, 367342417728,
  367112561920, 366877654336, 366637694976, 366392683840, 366142620928, 365887506240, 365627339776, 365362121536, 365091851520, 364816529728,
  364536156160, 364250730816, 363960253696, 363664724800, 363364144128, 363058511680, 362747827456, 362432091456, 362111303680, 361785464128,
  361454572800, 361118629696, 360777634816, 360431588160, 360080489728, 359724339520, 359363137536, 358996883776, 358625578240, 358249220928,
  357867811840, 357481350976, 357089838336, 356693273920, 356291657728, 355884989760, 355473270016, 355056498496, 354634675200, 354207800128,
  353775873280, 353338894656, 352896864256, 352449782080, 351997648128, 351540462400, 351078224896, 350610935616, 350138594560, 349661201728,
  349178757120, 348691260736, 348198712576, 347701112640, 347198460928, 346690757440, 346178002176, 345660195136, 345137336320, 344609425728,
  344076463360, 343538449216, 342995383296, 342447265600, 341894096128, 341335874880, 340772601856, 340204277056, 339630900480, 339052472128,
  338468992000, 337880460096, 337286876416, 336688240960, 336084553728, 335475814720, 334862023936, 334243181376, 333619287040, 332990340928,
  332356343040, 331717293376, 331073191936, 330424038720, 329769833728, 329110576960, 328446268416, 327776908096, 327102496000, 326423032128,
  325738516480, 325048949056, 324354329856, 323654658880, 322949936128, 322240161600, 321525335296, 320805457216, 320080527360, 319350545728,
  318615512320, 317875427136, 317130290176, 316380101440, 315624860928, 314864568640, 314099224576, 313328828736, 312553381120, 311772881728,
  310987330560, 310196727616, 309401072896, 308600366400, 307794608128, 306983798080, 306167936256, 305347022656, 304521057280, 303690040128,
  302853971200, 302012850496, 301166678016, 300315453760, 299459177728, 298597849920, 297731470336, 296860038976, 295983555840, 295102020928,
  294215434240, 293323795776, 292427105536, 291525363520, 290618569728, 289706724160, 288789826816, 287867877696, 286940876800, 286008824128,
  285071719680, 284129563456, 283182355456, 282230095680, 281272784128, 280310420800, 279343005696, 278370538816, 277393020160, 276410449728,
  275422827520, 274430153536, 273432427776, 272429650240, 271421820928, 270408939840, 269391006976, 268368022336, 267339985920, 266306897728,
  265268757760, 264225566016, 263177322496, 262124027200, 261065680128, 260002281280, 258933830656, 257860328256, 256781774080, 255698168128,
  254609510400, 253515800896, 252417039616, 251313226560, 250204361728, 249090445120, 247971476736, 246847456576, 245718384640, 244584260928,
  243445085440, 242300858176, 241151579136, 239997248320, 238837865728, 237673431360, 236503945216, 235329407296, 234149817600, 232965176128,
  231775482880, 230580737856, 229380941056, 228176092480, 226966192128, 225751240000, 224531236096, 223306180416, 222076072960, 220840913728,
  219600702720, 218355439936, 217105125376, 215849759040, 214589340928, 213323871040, 212053349376, 210777775936, 209497150720, 208211473728,
  206920744960, 205624964416, 204324132096, 203018248000, 201707312128, 200391324480, 199070285056, 197744193856, 196413050880, 195076856128,
  193735609600, 192389311296, 191037961216, 189681559360, 188320105728, 186953600320, 185582043136, 184205434176, 182823773440, 181437060928,
  180045296640, 178648480576, 177246612736, 175839693120, 174427721728, 173010698560, 171588623616, 170161496896, 168729318400, 167292088128,
  165849806080, 164402472256, 162950086656, 161492649280, 160030160128, 158562619200, 157090026496, 155612382016, 154129685760, 152641937728,
  151149137920, 149651286336, 148148382976, 146640427840, 145127420928, 143609362240, 142086251776, 140558089536, 139024875520, 137486609728,
  135943292160, 134394922816, 132841501696, 131283028800, 129719504128, 128150927680, 126577299456, 124998619456, 123414887680, 121826104128,
  120232268800, 118633381696, 117029442816, 115420452160, 113806409728, 112187315520, 110563169536, 108933971776, 107299722240, 105660420928,
  104016067840, 102366662976, 100712206336, 99052697920, 97388137728, 95718525760, 94043862016, 92364146496, 90679379200, 88989560128,
  87294689280, 85594766656, 83889792256, 82179766080, 80464688128, 78744558400, 77019376896, 75289143616, 73553858560, 71813521728,
  70068133120, 68317692736, 66562200576, 64801656640, 63036060928, 61265413440, 59489714176, 57708963136, 55923160320, 54132305728,
  52336399360, 50535441216, 48729431296, 46918369600, 45102256128, 43281090880, 41454873856, 39623605056, 37787284480, 35945912128,
  34099488000, 32248012096, 30391484416, 28529904960, 26663273728, 24791590720, 22914855936, 21033069376, 19146231040, 17254340928,
  15357399040, 13455405376, 11548359936, 9636262720, 7719113728, 5796912960, 3869660416, 1937356096, 0]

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
[0, 276673071, 552626640, 827860707, 1102375273, 1376170337, 1649245900, 1921601963, 2193238525, 2464155587,
  2734353149, 3003831211, 3272589773, 3540628836, 3807948399, 4074548463, 4340429028, 4605590093, 4870031659, 5133753726,
  5396756294, 5659039363, 5920602933, 6181447004, 6441571575, 6700976647, 6959662220, 7217628293, 7474874866, 7731401939,
  7987209512, 8242297585, 8496666157, 8750315228, 9003244798, 9255454866, 9506945432, 9757716496, 10007768057, 10257100115,
  10505712669, 10753605719, 11000779264, 11247233304, 11492967839, 11737982868, 11982278390, 12225854405, 12468710912, 12710847911,
  12952265401, 13192963382, 13432941853, 13672200814, 13910740264, 14148560203, 14385660630, 14622041544, 14857702945, 15092644832,
  15326867205, 15560370063, 15793153406, 16025217234, 16256561546, 16487186341, 16717091620, 16946277382, 17174743626, 17402490352,
  17629517560, 17855825250, 18081413422, 18306282075, 18530431209, 18753860825, 18976570922, 19198561500, 19419832559, 19640384099,
  19860216121, 20079328625, 20297721611, 20515395079, 20732349030, 20948583464, 21164098381, 21378893782, 21592969668, 21806326039,
  22018962896, 22230880240, 22442078072, 22652556392, 22862315201, 23071354501, 23279674292, 23487274576, 23694155353, 23900316625,
  24105758393, 24310480658, 24514483422, 24717766686, 24920330451, 25122174719, 25323299491, 25523704769, 25723390554, 25922356848,
  26120603652, 26318130968, 26514938798, 26711027143, 26906396004, 27101045383, 27294975282, 27488185702, 27680676644, 27872448110,
  28063500101, 28253832618, 28443445662, 28632339235, 28820513337, 29007967969, 29194703132, 29380718826, 29566015051, 29750591808,
  29934449097, 30117586918, 30300005270, 30481704153, 30662683566, 30842943509, 31022483981, 31201304980, 31379406505, 31556788555,
  31733451128, 31909394223, 32084617838, 32259121970, 32432906618, 32605971779, 32778317450, 32949943630, 33120850315, 33291037503,
  33460505191, 33629253375, 33797282053, 33964591222, 34131180879, 34297051020, 34462201643, 34626632743, 34790344318, 34953336365,
  35115608880, 35277161859, 35437995300, 35598109199, 35757503554, 35916178361, 36074133617, 36231369319, 36387885464, 36543682049,
  36698759072, 36853116530, 37006754421, 37159672742, 37311871491, 37463350667, 37614110267, 37764150290, 37913470735, 38062071600,
  38209952884, 38357114587, 38503556708, 38649279246, 38794282202, 38938565576, 39082129368, 39224973578, 39367098208, 39508503259,
  39649188732, 39789154629, 39928400952, 40066927703, 40204734885, 40341822500, 40478190552, 40613839044, 40748767980, 40882977364,
  41016467200, 41149237492, 41281288245, 41412619465, 41543231156, 41673123324, 41802295975, 41930749115, 42058482750, 42185496887,
  42311791532, 42437366693, 42562222376, 42686358589, 42809775339, 42932472634, 43054450481, 43175708888, 43296247863, 43416067415,
  43535167551, 43653548279, 43771209607, 43888151544, 44004374097, 44119877275, 44234661085, 44348725535, 44462070633, 44574696386,
  44686602801, 44797789885, 44908257645, 45018006087, 45127035216, 45235345038, 45342935558, 45449806781, 45555958710, 45661391348,
  45766104698, 45870098761, 45973373538, 46075929029, 46177765233, 46278882148, 46379279771, 46478958098, 46577917122, 46676156837,
  46773677234, 46870478302, 46966560030, 47061922404, 47156565408, 47250489027, 47343693243, 47436178037, 47527943390, 47618989281,
  47709315690, 47798922595, 47887809974, 47975977805, 48063426066, 48150154734, 48236163787, 48321453202, 48406022958, 48489873032,
  48573003403, 48655414049, 48737104950, 48818076086, 48898327438, 48977858987, 49056670716, 49134762607, 49212134644, 49288786813,
  49364719099, 49439931489, 49514423972, 49588196536, 49661249173, 49733581874, 49805194632, 49876087441, 49946260297, 50015713196,
  50084446138, 50152459121, 50219752147, 50286325219, 50352178340, 50417311516, 50481724754, 50545418063, 50608391453, 50670644936,
  50732178525, 50792992234, 50853086080, 50912460080, 50971114254, 51029048622, 51086263205, 51142758028, 51198533114, 51253588490,
  51307924182, 51361540219, 51414436630, 51466613446, 51518070698, 51568808419, 51618826643, 51668125404, 51716704737, 51764564679,
  51811705266, 51858126536, 51903828526, 51948811276, 51993074824, 52036619210, 52079444474, 52121550655, 52162937793, 52203605928,
  52243555100, 52282785349, 52321296714, 52359089233, 52396162946, 52432517890, 52468154102, 52503071618, 52537270474, 52570750704,
  52603512340, 52635555414, 52666879956, 52697485995, 52727373557, 52756542666, 52784993345, 52812725614, 52839739491, 52866034991,
  52891612126, 52916470905, 52940611334, 52964033416, 52986737150, 53008722531, 53029989550, 53050538193, 53070368443, 53089480277,
  53107873667, 53125548581, 53142504979, 53158742817, 53174262043, 53189062600, 53203144423, 53216507440, 53229151571, 53241076728,
  53252282813, 53262769720, 53272537334, 53281585528, 53289914165, 53297523095, 53304412158, 53310581179, 53316029969, 53320758324,
  53324766024, 53328052831, 53330618524, 53332462901, 53333585778, 53333986987, 53333666374, 53332623804, 53330859160, 53328372337,
  53325163244, 53321231805, 53316577957, 53311201653, 53305102857, 53298281546, 53290737711, 53282471354, 53273482489, 53263771140,
  53253337344, 53242181147, 53230302606, 53217701788, 53204378768, 53190333631, 53175566471, 53160077390, 53143866498, 53126933913,
  53109279759, 53090904168, 53071807278, 53051989234, 53031450186, 53010190291, 52988209709, 52965508606, 52942087152, 52917945521,
  52893083892, 52867502445, 52841201371, 52814180871, 52786441149, 52757982410, 52728804859, 52698908702, 52668294145, 52636961394,
  52604910655, 52572142137, 52538656047, 52504452592, 52469531976, 52433894399, 52397540059, 52360469150, 52322681864, 52284178388,
  52244958906, 52205023595, 52164372629, 52123006176, 52080924397, 52038127450, 51994615484, 51950388645, 51905447072, 51859790896,
  51813420240, 51766335217, 51718535932, 51670022479, 51620794944, 51570853401, 51520197913, 51468828531, 51416745295, 51363948233,
  51310437359, 51256212674, 51201274166, 51145621809, 51089255561, 51032175363, 50974381142, 50915872806, 50856650246, 50796713335,
  50736061927, 50674695857, 50612614938, 50549818963, 50486307703, 50422080906, 50357138297, 50291479576, 50225104417, 50158012469,
  50090203351, 50021676655, 49952431944, 49882468749, 49811786571, 49740384875, 49668263092, 49595420616, 49521856802, 49447570966,
  49372562380, 49296830274, 49220373830, 49143192183, 49065284417, 48986649560, 48907286584, 48827194399, 48746371852, 48664817720,
  48582530708, 48499509441, 48415752459, 48331258212, 48246025048, 48160051206, 48073334805, 47985873827, 47897666104, 47808709291,
  47719000833, 47628542854, 47537337521, 47445386882, 47352692823, 47259257277, 47165082141, 47070169993, 46974522051, 46878140142,
  46781026055, 46683181542, 46584608318, 46485308060, 46385282408, 46284532965, 46183061251, 46080868794, 45977957084, 45874327573,
  45769981676, 45664920770, 45559146146, 45452659104, 45345460908, 45237552781, 45128935909, 45019611389, 44909580329, 44798843798,
  44687402826, 44575258404, 44462411481, 44348862969, 44234613738, 44119664564, 44004016237, 43887669506, 43770625078, 43652883619,
  43534445752, 43415312735, 43295486341, 43174966934, 43053754951, 42931850667, 42809254315, 42685966200, 42561986463, 42437315199,
  42311953188, 42185900426, 42059156861, 41931722394, 41803596875, 41674780107, 41545271843, 41415071915, 41284179973, 41152595614,
  41020318381, 40887347902, 40753683612, 40619324888, 40484271195, 40348521796, 40212076337, 40074934106, 39937094180, 39798555574,
  39659317238, 39519378058, 39378737013, 39237392854, 39095344261, 38952589843, 38809128136, 38664957775, 38520077144, 38374484547,
  38228178209, 38081156534, 37933417715, 37784959457, 37635779793, 37485876567, 37335247356, 37183889954, 37031801708, 36878980259,
  36725422694, 36571126285, 36416088103, 36260305083, 36103774059, 35946491705, 35788454522, 35629658895, 35470101054, 35309777069,
  35148682858, 34986814123, 34824166567, 34660735500, 34496516024, 34331503020, 34165691134, 33999074759, 33831648026, 33663404775,
  33494338544, 33324442542, 33153709711, 32982132495, 32809702920, 32636412557, 32462252478, 32287213202, 32111284642, 31934456028,
  31756715863, 31578051729, 31398450220, 31217896785, 31036375527, 30853868960, 30670357643, 30485819732, 30300230316, 30113559699,
  29926413433, 29738799442, 29550704345, 29362109159, 29173021825, 28983439462, 28793452766, 28602887437, 28411823760, 28220258723,
  28028189274, 27835612318, 27642524716, 27448923287, 27254804804, 27060160092, 26864991739, 26669296377, 26473070588, 26276310905,
  26079013809, 25881169537, 25682780662, 25483843503, 25284354334, 25084309347, 24883698220, 24682523512, 24480781259, 24278467405,
  24075577842, 23872108395, 23668054820, 23463412802, 23258171026, 23052331965, 22845891081, 22638843755, 22431185288, 22222910897,
  22014103489, 21804831443, 21594913419, 21384359030, 21173147997, 20961274820, 20748749286, 20535550307, 20321672089, 20107203749,
  19892044095, 19676186946, 19459626026, 19242354898, 19024367006, 18805655672, 18586231194, 18366069410, 18145163198, 17923505241,
  17701106095, 17477940080, 17253999405, 17029294779, 16803799264, 16577562053, 16350536287, 16122693710, 15894025317, 15664521831,
  15434173754, 15202992197, 14970946249, 14738025629, 14504219795, 14269517868, 14033931158, 13797425652, 13559989494, 13321610495,
  13082310397, 12842060049, 12600794069, 12358553006, 12115310386, 11871029095, 11625734992, 11379367917, 11131963295, 10883446729,
  10633839421, 10383112579, 10131245380, 9878221915, 9624017910, 9368607887, 9111972950, 8854089464, 8594932929, 8334479621,
  8072697229, 7809581717, 7545077754, 7279153511, 7011775430, 6742907777, 6472512357, 6200549390, 5926975322, 5651744726,
  5374808265, 5096124491, 4815621542, 4533237618, 4248905691, 3962552240, 3674096575, 3383450270, 3090514764, 2795184497,
  2497328374, 2196805431, 1893453564, 1587083188, 1277471783, 964347687, 647379123, 326145624, 0]

private def eVec130 : List Nat :=
[0, 5326892, 10645878, 15956877, 21259809, 26554596, 31841159, 37119417, 42389293, 47650708,
  52903585, 58147844, 63383409, 68610202, 73828146, 79037164, 84237180, 89428118, 94609901, 99782453,
  104945699, 110099565, 115243974, 120378852, 125504125, 130619719, 135725560, 140821574, 145907688, 150983830,
  156049925, 161105902, 166151688, 171187213, 176212403, 181227188, 186231497, 191225258, 196208402, 201180858,
  206142557, 211093428, 216033402, 220962411, 225880385, 230787256, 235682956, 240567417, 245440571, 250302352,
  255152691, 259991523, 264818781, 269634399, 274438311, 279230451, 284010755, 288779157, 293535593, 298279998,
  303012309, 307732461, 312440392, 317136038, 321819336, 326490224, 331148640, 335794522, 340427808, 345048437,
  349656349, 354251481, 358833775, 363403169, 367959605, 372503022, 377033363, 381550567, 386054577, 390545335,
  395022781, 399486860, 403937514, 408374685, 412798317, 417208355, 421604742, 425987422, 430356340, 434711441,
  439052671, 443379975, 447693299, 451992589, 456277792, 460548855, 464805726, 469048350, 473276678, 477490656,
  481690233, 485875359, 490045982, 494202052, 498343518, 502470332, 506582442, 510679801, 514762360, 518830069,
  522882880, 526920746, 530943620, 534951453, 538944199, 542921811, 546884244, 550831451, 554763386, 558680005,
  562581263, 566467114, 570337514, 574192421, 578031789, 581855576, 585663739, 589456234, 593233021, 596994057,
  600739299, 604468708, 608182241, 611879859, 615561521, 619227186, 622876816, 626510371, 630127812, 633729101,
  637314198, 640883067, 644435668, 647971967, 651491924, 654995503, 658482669, 661953385, 665407615, 668845325,
  672266479, 675671043, 679058982, 682430262, 685784850, 689122712, 692443816, 695748129, 699035618, 702306252,
  705559999, 708796828, 712016707, 715219607, 718405497, 721574347, 724726128, 727860810, 730978364, 734078762,
  737161976, 740227978, 743276740, 746308235, 749322436, 752319317, 755298851, 758261013, 761205778, 764133119,
  767043013, 769935434, 772810359, 775667764, 778507625, 781329919, 784134624, 786921717, 789691175, 792442978,
  795177104, 797893531, 800592240, 803273208, 805936418, 808581848, 811209479, 813819292, 816411269, 818985392,
  821541641, 824080000, 826600451, 829102977, 831587561, 834054187, 836502839, 838933501, 841346158, 843740795,
  846117397, 848475950, 850816439, 853138852, 855443174, 857729393, 859997496, 862247470, 864479303, 866692985,
  868888502, 871065845, 873225003, 875365965, 877488720, 879593260, 881679575, 883747655, 885797493, 887829078,
  889842404, 891837463, 893814246, 895772747, 897712959, 899634875, 901538489, 903423795, 905290788, 907139462,
  908969812, 910781834, 912575523, 914350875, 916107887, 917846555, 919566875, 921268845, 922952463, 924617727,
  926264634, 927893182, 929503371, 931095200, 932668668, 934223774, 935760519, 937278902, 938778925, 940260588,
  941723892, 943168839, 944595431, 946003669, 947393557, 948765097, 950118292, 951453145, 952769660, 954067842,
  955347694, 956609222, 957852429, 959077323, 960283907, 961472189, 962642174, 963793870, 964927282, 966042419,
  967139287, 968217895, 969278251, 970320364, 971344241, 972349893, 973337329, 974306558, 975257592, 976190439,
  977105111, 978001620, 978879975, 979740190, 980582275, 981406244, 982212108, 982999881, 983769576, 984521207,
  985254787, 985970330, 986667851, 987347365, 988008886, 988652430, 989278012, 989885649, 990475356, 991047151,
  991601049, 992137069, 992655226, 993155540, 993638028, 994102708, 994549598, 994978718, 995390086, 995783722,
  996159646, 996517877, 996858435, 997181342, 997486617, 997774281, 998044356, 998296864, 998531825, 998749263,
  998949199, 999131655, 999296656, 999444223, 999574379, 999687149, 999782557, 999860625, 999921379, 999964843,
  999991042, 1000000000, 999991743, 999966296, 999923686, 999863937, 999787076, 999693130, 999582124, 999454086,
  999309042, 999147021, 998968049, 998772154, 998559363, 998329706, 998083210, 997819903, 997539815, 997242974,
  996929409, 996599150, 996252226, 995888667, 995508502, 995111761, 994698476, 994268675, 993822391, 993359652,
  992880492, 992384940, 991873027, 991344787, 990800249, 990239446, 989662409, 989069172, 988459765, 987834222,
  987192576, 986534858, 985861102, 985171343, 984465613, 983743947, 983006381, 982252949, 981483688, 980698633,
  979897821, 979081289, 978249073, 977401213, 976537745, 975658707, 974764139, 973854080, 972928567, 971987643,
  971031345, 970059714, 969072791, 968070617, 967053231, 966020677, 964972995, 963910227, 962832415, 961739602,
  960631830, 959509142, 958371581, 957219190, 956052012, 954870092, 953673473, 952462199, 951236314, 949995864,
  948740892, 947471443, 946187562, 944889295, 943576687, 942249782, 940908628, 939553269, 938183751, 936800121,
  935402424, 933990707, 932565016, 931125398, 929671899, 928204566, 926723446, 925228586, 923720033, 922197833,
  920662035, 919112685, 917549831, 915973519, 914383799, 912780717, 911164320, 909534658, 907891776, 906235723,
  904566548, 902884297, 901189018, 899480761, 897759572, 896025499, 894278592, 892518896, 890746462, 888961337,
  887163569, 885353206, 883530296, 881694887, 879847029, 877986767, 876114152, 874229231, 872332052, 870422663,
  868501112, 866567448, 864621718, 862663970, 860694254, 858712615, 856719103, 854713765, 852696650, 850667804,
  848627277, 846575115, 844511366, 842436078, 840349299, 838251077, 836141458, 834020490, 831888221, 829744698,
  827589968, 825424078, 823247077, 821059010, 818859925, 816649869, 814428889, 812197031, 809954343, 807700871,
  805436661, 803161760, 800876215, 798580072, 796273377, 793956177, 791628517, 789290443, 786942002, 784583239,
  782214201, 779834965, 777445611, 775046216, 772636858, 770217613, 767788558, 765349767, 762901315, 760443278,
  757975729, 755498740, 753012385, 750516735, 748011862, 745497838, 742974731, 740442613, 737901553, 735351618,
  732792879, 730225401, 727649254, 725064502, 722471213, 719869452, 717259284, 714640774, 712013986, 709378984,
  706735831, 704084590, 701425322, 698758091, 696082956, 693399978, 690709219, 688010737, 685304593, 682590845,
  679869552, 677140771, 674404561, 671660978, 668910080, 666151922, 663386560, 660614050, 657834447, 655047805,
  652254178, 649453621, 646646186, 643831926, 641010894, 638183142, 635348722, 632507685, 629660082, 626805963,
  623945378, 621078378, 618205011, 615325327, 612439374, 609547200, 606648853, 603744381, 600833831, 597917250,
  594994683, 592066178, 589131779, 586191532, 583245482, 580293674, 577336152, 574372959, 571404140, 568429738,
  565449796, 562464356, 559473460, 556477152, 553475471, 550468460, 547456159, 544438610, 541415853, 538387927,
  535354872, 532316729, 529273535, 526225331, 523172154, 520114042, 517051035, 513983168, 510910480, 507833008,
  504750789, 501663859, 498572253, 495476010, 492375163, 489269749, 486159802, 483045357, 479926450, 476803114,
  473675383, 470543291, 467406872, 464266159, 461121186, 457971984, 454818586, 451661025, 448499332, 445333540,
  442163680, 438989784, 435811881, 432630004, 429444182, 426254446, 423060827, 419863353, 416662056, 413456964,
  410251872, 407046780, 403841688, 400636596, 397431504, 394226412, 391021320, 387816228, 384611136, 381406044,
  378200952, 374995860, 371790768, 368585676, 365380584, 362175492, 358970400, 355765308, 352560216, 349355124,
  346150032, 342944940, 339739848, 336534756, 333329664, 330124572, 326919480, 323714388, 320509296, 317304204,
  314099112, 310894020, 307688928, 304483835, 301278742, 298073649, 294868556, 291663463, 288458370, 285253277,
  282048184, 278843091, 275637998, 272432905, 269227812, 266022719, 262817626, 259612533, 256407440, 253202347,
  249997254, 246792161, 243587068, 240381975, 237176882, 233971789, 230766696, 227561603, 224356510, 221151417,
  217946324, 214741231, 211536138, 208331045, 205125952, 201920859, 198715766, 195510673, 192305580, 189100487,
  185895394, 182690301, 179485208, 176280115, 173075022, 169869929, 166664836, 163459743, 160254650, 157049557,
  153844464, 150639371, 147434278, 144229185, 141024092, 137818999, 134613906, 131408813, 128203720, 124998627,
  121793534, 118588441, 115383348, 112178255, 108973162, 105768069, 102562976, 99357883, 96152790, 92947697,
  89742604, 86537511, 83332418, 80127325, 76922232, 73717139, 70512046, 67306953, 64101860, 60896767,
  57691674, 54486581, 51281488, 48076395, 44871302, 41666209, 38461116, 35256023, 32050930, 28845837,
  25640744, 22435651, 19230558, 16025465, 12820372, 9615279, 6410186, 3205093, 0]

private def u130 : List Nat :=
[0, 276673072, 552626641, 827860708, 1102375274, 1376170338, 1649245901, 1921601964, 2193238526, 2464155588,
  2734353150, 3003831212, 3272589774, 3540628837, 3807948400, 4074548464, 4340429029, 4605590094, 4870031660, 5133753727,
  5396756295, 5659039364, 5920602934, 6181447005, 6441571576, 6700976648, 6959662221, 7217628294, 7474874867, 7731401940,
  7987209513, 8242297586, 8496666158, 8750315229, 9003244799, 9255454867, 9506945433, 9757716497, 10007768058, 10257100116,
  10505712670, 10753605720, 11000779265, 11247233305, 11492967840, 11737982869, 11982278391, 12225854406, 12468710913, 12710847912,
  12952265402, 13192963383, 13432941854, 13672200815, 13910740265, 14148560204, 14385660631, 14622041545, 14857702946, 15092644833,
  15326867206, 15560370064, 15793153407, 16025217235, 16256561547, 16487186342, 16717091621, 16946277383, 17174743627, 17402490353,
  17629517561, 17855825251, 18081413423, 18306282076, 18530431210, 18753860826, 18976570923, 19198561501, 19419832560, 19640384100,
  19860216122, 20079328626, 20297721612, 20515395080, 20732349031, 20948583465, 21164098382, 21378893783, 21592969669, 21806326040,
  22018962897, 22230880241, 22442078073, 22652556393, 22862315202, 23071354502, 23279674293, 23487274577, 23694155354, 23900316626,
  24105758394, 24310480659, 24514483423, 24717766687, 24920330452, 25122174720, 25323299492, 25523704770, 25723390555, 25922356849,
  26120603653, 26318130969, 26514938799, 26711027144, 26906396005, 27101045384, 27294975283, 27488185703, 27680676645, 27872448111,
  28063500102, 28253832619, 28443445663, 28632339236, 28820513338, 29007967970, 29194703133, 29380718827, 29566015052, 29750591809,
  29934449098, 30117586919, 30300005271, 30481704154, 30662683567, 30842943510, 31022483982, 31201304981, 31379406506, 31556788556,
  31733451129, 31909394224, 32084617839, 32259121971, 32432906619, 32605971780, 32778317451, 32949943631, 33120850316, 33291037504,
  33460505192, 33629253376, 33797282054, 33964591223, 34131180880, 34297051021, 34462201644, 34626632744, 34790344319, 34953336366,
  35115608881, 35277161860, 35437995301, 35598109200, 35757503555, 35916178362, 36074133618, 36231369320, 36387885465, 36543682050,
  36698759073, 36853116531, 37006754422, 37159672743, 37311871492, 37463350668, 37614110268, 37764150291, 37913470736, 38062071601,
  38209952885, 38357114588, 38503556709, 38649279247, 38794282203, 38938565577, 39082129369, 39224973579, 39367098209, 39508503260,
  39649188733, 39789154630, 39928400953, 40066927704, 40204734886, 40341822501, 40478190553, 40613839045, 40748767981, 40882977365,
  41016467201, 41149237493, 41281288246, 41412619466, 41543231157, 41673123325, 41802295976, 41930749116, 42058482751, 42185496888,
  42311791533, 42437366694, 42562222377, 42686358590, 42809775340, 42932472635, 43054450482, 43175708889, 43296247864, 43416067416,
  43535167552, 43653548280, 43771209608, 43888151545, 44004374098, 44119877276, 44234661086, 44348725536, 44462070634, 44574696387,
  44686602802, 44797789886, 44908257646, 45018006088, 45127035217, 45235345039, 45342935559, 45449806782, 45555958711, 45661391349,
  45766104699, 45870098762, 45973373539, 46075929030, 46177765234, 46278882149, 46379279772, 46478958099, 46577917123, 46676156838,
  46773677235, 46870478303, 46966560031, 47061922405, 47156565409, 47250489028, 47343693244, 47436178038, 47527943391, 47618989282,
  47709315691, 47798922596, 47887809975, 47975977806, 48063426067, 48150154735, 48236163788, 48321453203, 48406022959, 48489873033,
  48573003404, 48655414050, 48737104951, 48818076087, 48898327439, 48977858988, 49056670717, 49134762608, 49212134645, 49288786814,
  49364719100, 49439931490, 49514423973, 49588196537, 49661249174, 49733581875, 49805194633, 49876087442, 49946260298, 50015713197,
  50084446139, 50152459122, 50219752148, 50286325220, 50352178341, 50417311517, 50481724755, 50545418064, 50608391454, 50670644937,
  50732178526, 50792992235, 50853086081, 50912460081, 50971114255, 51029048623, 51086263206, 51142758029, 51198533115, 51253588491,
  51307924183, 51361540220, 51414436631, 51466613447, 51518070699, 51568808420, 51618826644, 51668125405, 51716704738, 51764564680,
  51811705267, 51858126537, 51903828527, 51948811277, 51993074825, 52036619211, 52079444475, 52121550656, 52162937794, 52203605929,
  52243555101, 52282785350, 52321296715, 52359089234, 52396162947, 52432517891, 52468154103, 52503071619, 52537270475, 52570750705,
  52603512341, 52635555415, 52666879957, 52697485996, 52727373558, 52756542667, 52784993346, 52812725615, 52839739492, 52866034992,
  52891612127, 52916470906, 52940611335, 52964033417, 52986737151, 53008722532, 53029989551, 53050538194, 53070368444, 53089480278,
  53107873668, 53125548582, 53142504980, 53158742818, 53174262044, 53189062601, 53203144424, 53216507441, 53229151572, 53241076729,
  53252282814, 53262769721, 53272537335, 53281585529, 53289914166, 53297523096, 53304412159, 53310581180, 53316029970, 53320758325,
  53324766025, 53328052832, 53330618525, 53332462902, 53333585779, 53333986988, 53333666375, 53332623805, 53330859161, 53328372338,
  53325163245, 53321231806, 53316577958, 53311201654, 53305102858, 53298281547, 53290737712, 53282471355, 53273482490, 53263771141,
  53253337345, 53242181148, 53230302607, 53217701789, 53204378769, 53190333632, 53175566472, 53160077391, 53143866499, 53126933914,
  53109279760, 53090904169, 53071807279, 53051989235, 53031450187, 53010190292, 52988209710, 52965508607, 52942087153, 52917945522,
  52893083893, 52867502446, 52841201372, 52814180872, 52786441150, 52757982411, 52728804860, 52698908703, 52668294146, 52636961395,
  52604910656, 52572142138, 52538656048, 52504452593, 52469531977, 52433894400, 52397540060, 52360469151, 52322681865, 52284178389,
  52244958907, 52205023596, 52164372630, 52123006177, 52080924398, 52038127451, 51994615485, 51950388646, 51905447073, 51859790897,
  51813420241, 51766335218, 51718535933, 51670022480, 51620794945, 51570853402, 51520197914, 51468828532, 51416745296, 51363948234,
  51310437360, 51256212675, 51201274167, 51145621810, 51089255562, 51032175364, 50974381143, 50915872807, 50856650247, 50796713336,
  50736061928, 50674695858, 50612614939, 50549818964, 50486307704, 50422080907, 50357138298, 50291479577, 50225104418, 50158012470,
  50090203352, 50021676656, 49952431945, 49882468750, 49811786572, 49740384876, 49668263093, 49595420617, 49521856803, 49447570967,
  49372562381, 49296830275, 49220373831, 49143192184, 49065284418, 48986649561, 48907286585, 48827194400, 48746371853, 48664817721,
  48582530709, 48499509442, 48415752460, 48331258213, 48246025049, 48160051207, 48073334806, 47985873828, 47897666105, 47808709292,
  47719000834, 47628542855, 47537337522, 47445386883, 47352692824, 47259257278, 47165082142, 47070169994, 46974522052, 46878140143,
  46781026056, 46683181543, 46584608319, 46485308061, 46385282409, 46284532966, 46183061252, 46080868795, 45977957085, 45874327574,
  45769981677, 45664920771, 45559146147, 45452659105, 45345460909, 45237552782, 45128935910, 45019611390, 44909580330, 44798843799,
  44687402827, 44575258405, 44462411482, 44348862970, 44234613739, 44119664565, 44004016238, 43887669507, 43770625079, 43652883620,
  43534445753, 43415312736, 43295486342, 43174966935, 43053754952, 42931850668, 42809254316, 42685966201, 42561986464, 42437315200,
  42311953189, 42185900427, 42059156862, 41931722395, 41803596876, 41674780108, 41545271844, 41415071916, 41284179974, 41152595615,
  41020318382, 40887347903, 40753683613, 40619324889, 40484271196, 40348521797, 40212076338, 40074934107, 39937094181, 39798555575,
  39659317239, 39519378059, 39378737014, 39237392855, 39095344262, 38952589844, 38809128137, 38664957776, 38520077145, 38374484548,
  38228178210, 38081156535, 37933417716, 37784959458, 37635779794, 37485876568, 37335247357, 37183889955, 37031801709, 36878980260,
  36725422695, 36571126286, 36416088104, 36260305084, 36103774060, 35946491706, 35788454523, 35629658896, 35470101055, 35309777070,
  35148682859, 34986814124, 34824166568, 34660735501, 34496516025, 34331503021, 34165691135, 33999074760, 33831648027, 33663404776,
  33494338545, 33324442543, 33153709712, 32982132496, 32809702921, 32636412558, 32462252479, 32287213203, 32111284643, 31934456029,
  31756715864, 31578051730, 31398450221, 31217896786, 31036375528, 30853868961, 30670357644, 30485819733, 30300230317, 30113559700,
  29926413434, 29738799443, 29550704346, 29362109160, 29173021826, 28983439463, 28793452767, 28602887438, 28411823761, 28220258724,
  28028189275, 27835612319, 27642524717, 27448923288, 27254804805, 27060160093, 26864991740, 26669296378, 26473070589, 26276310906,
  26079013810, 25881169538, 25682780663, 25483843504, 25284354335, 25084309348, 24883698221, 24682523513, 24480781260, 24278467406,
  24075577843, 23872108396, 23668054821, 23463412803, 23258171027, 23052331966, 22845891082, 22638843756, 22431185289, 22222910898,
  22014103490, 21804831444, 21594913420, 21384359031, 21173147998, 20961274821, 20748749287, 20535550308, 20321672090, 20107203750,
  19892044096, 19676186947, 19459626027, 19242354899, 19024367007, 18805655673, 18586231195, 18366069411, 18145163199, 17923505242,
  17701106096, 17477940081, 17253999406, 17029294780, 16803799265, 16577562054, 16350536288, 16122693711, 15894025318, 15664521832,
  15434173755, 15202992198, 14970946250, 14738025630, 14504219796, 14269517869, 14033931159, 13797425653, 13559989495, 13321610496,
  13082310398, 12842060050, 12600794070, 12358553007, 12115310387, 11871029096, 11625734993, 11379367918, 11131963296, 10883446730,
  10633839422, 10383112580, 10131245381, 9878221916, 9624017911, 9368607888, 9111972951, 8854089465, 8594932930, 8334479622,
  8072697230, 7809581718, 7545077755, 7279153512, 7011775431, 6742907778, 6472512358, 6200549391, 5926975323, 5651744727,
  5374808266, 5096124492, 4815621543, 4533237619, 4248905692, 3962552241, 3674096576, 3383450271, 3090514765, 2795184498,
  2497328375, 2196805432, 1893453565, 1587083189, 1277471784, 964347688, 647379124, 326145625, 0]

private def c169_out : List Nat :=
[0, 266561394, 532463117, 797704814, 1062286134, 1326206726, 1589466242, 1852064336, 2114000664, 2375274883,
  2635886654, 2895835639, 3155121501, 3413743907, 3671702524, 3928997022, 4185627073, 4441592351, 4696892531, 4951527291,
  5205496311, 5458799272, 5711435857, 5963405752, 6214708643, 6465344220, 6715312173, 6964612195, 7213243981, 7461207227,
  7708501631, 7955126892, 8201082713, 8446368797, 8690984850, 8934930578, 9178205691, 9420809899, 9662742914, 9904004450,
  10144594224, 10384511953, 10623757356, 10862330154, 11100230069, 11337456826, 11574010151, 11809889772, 12045095418, 12279626820,
  12513483711, 12746665824, 12979172896, 13211004664, 13442160868, 13672641247, 13902445545, 14131573505, 14360024872, 14587799393,
  14814896817, 15041316894, 15267059375, 15492124014, 15716510565, 15940218784, 16163248428, 16385599257, 16607271031, 16828263512,
  17048576463, 17268209648, 17487162834, 17705435789, 17923028281, 18139940081, 18356170960, 18571720692, 18786589050, 19000775810,
  19214280749, 19427103646, 19639244279, 19850702430, 20061477880, 20271570412, 20480979811, 20689705862, 20897748352, 21105107069,
  21311781801, 21517772339, 21723078474, 21927699998, 22131636705, 22334888389, 22537454845, 22739335871, 22940531264, 23141040823,
  23340864347, 23540001638, 23738452497, 23936216728, 24133294134, 24329684521, 24525387695, 24720403463, 24914731633, 25108372014,
  25301324417, 25493588653, 25685164534, 25876051874, 26066250487, 26255760188, 26444580794, 26632712123, 26820153993, 27006906223,
  27192968634, 27378341048, 27563023288, 27747015177, 27930316540, 28112927204, 28294846994, 28476075739, 28656613268, 28836459412,
  29015614001, 29194076867, 29371847844, 29548926766, 29725313469, 29901007789, 30076009564, 30250318632, 30423934833, 30596858008,
  30769087999, 30940624650, 31111467804, 31281617306, 31451073003, 31619834742, 31787902372, 31955275742, 32121954703, 32287939106,
  32453228805, 32617823653, 32781723505, 32944928218, 33107437649, 33269251655, 33430370097, 33590792834, 33750519728, 33909550642,
  34067885438, 34225523982, 34382466139, 34538711776, 34694260761, 34849112962, 35003268249, 35156726492, 35309487563, 35461551335,
  35612917682, 35763586478, 35913557598, 36062830919, 36211406318, 36359283674, 36506462865, 36652943772, 36798726275, 36943810256,
  37088195597, 37231882182, 37374869894, 37517158619, 37658748241, 37799638647, 37939829724, 38079321359, 38218113440, 38356205855,
  38493598494, 38630291247, 38766284004, 38901576655, 39036169092, 39170061206, 39303252888, 39435744031, 39567534527, 39698624269,
  39829013149, 39958701060, 40087687896, 40215973549, 40343557911, 40470440876, 40596622336, 40722102183, 40846880310, 40970956608,
  41094330968, 41217003281, 41338973436, 41460241323, 41580806830, 41700669845, 41819830256, 41938287949, 42056042812, 42173094732,
  42289443595, 42405089288, 42520031699, 42634270714, 42747806221, 42860638108, 42972766263, 43084190575, 43194910934, 43304927229,
  43414239352, 43522847194, 43630750647, 43737949605, 43844443963, 43950233616, 44055318460, 44159698393, 44263373313, 44366343121,
  44468607718, 44570167006, 44671020889, 44771169272, 44870612062, 44969349166, 45067380494, 45164705957, 45261325467, 45357238938,
  45452446285, 45546947425, 45640742277, 45733830760, 45826212796, 45917888308, 46008857221, 46099119462, 46188674958, 46277523640,
  46365665439, 46453100288, 46539828121, 46625848875, 46711162488, 46795768900, 46879668051, 46962859884, 47045344343, 47127121374,
  47208190924, 47288552941, 47368207375, 47447154178, 47525393302, 47602924700, 47679748328, 47755864142, 47831272099, 47905972158,
  47979964279, 48053248421, 48125824547, 48197692619, 48268852600, 48339304454, 48409048146, 48478083641, 48546410906, 48614029906,
  48680940609, 48747142982, 48812636993, 48877422609, 48941499798, 49004868529, 49067528769, 49129480485, 49190723645, 49251258217,
  49311084167, 49370201461, 49428610064, 49486309941, 49543301056, 49599583372, 49655156850, 49710021451, 49764177133, 49817623854,
  49870361570, 49922390235, 49973709801, 50024320217, 50074221431, 50123413388, 50171896031, 50219669299, 50266733129, 50313087454,
  50358732204, 50403667306, 50447892682, 50491408250, 50534213925, 50576309616, 50617695227, 50658370658, 50698335802, 50737590548,
  50776134777, 50813968365, 50851091180, 50887503084, 50923203929, 50958193561, 50992471815, 51026038518, 51058893487, 51091036527,
  51122467433, 51153185985, 51183191951, 51212485113, 51241065266, 51268932219, 51296085793, 51322525822, 51348252152, 51373264645,
  51397563171, 51421147611, 51444017859, 51466173818, 51487615404, 51508342541, 51528355164, 51547653219, 51566236660, 51584105450,
  51601259563, 51617698980, 51633423691, 51648433694, 51662728995, 51676309608, 51689175553, 51701326859, 51712763560, 51723485698,
  51733493320, 51742786479, 51751365235, 51759229653, 51766379803, 51772815759, 51778537602, 51783545415, 51787839286, 51791419308,
  51794285576, 51796438188, 51797877247, 51798602862, 51798615152, 51797914236, 51796500237, 51794373278, 51791533482, 51787980974,
  51783715879, 51778738321, 51773048429, 51766646331, 51759532153, 51751706021, 51743168058, 51733918386, 51723957125, 51713284393,
  51701900304, 51689804971, 51676998503, 51663481005, 51649252579, 51634313323, 51618663331, 51602302691, 51585231490, 51567449810,
  51548957726, 51529755308, 51509842618, 51489219712, 51467886640, 51445843443, 51423090155, 51399626801, 51375453397, 51350569952,
  51324976465, 51298672924, 51271659307, 51243935583, 51215501711, 51186357635, 51156503290, 51125938596, 51094663461, 51062677780,
  51029981433, 50996574287, 50962456192, 50927626982, 50892086477, 50855834477, 50818870767, 50781195113, 50742807260, 50703706935,
  50663893844, 50623367671, 50582128077, 50540174701, 50497507159, 50454125039, 50410027906, 50365215294, 50319686710, 50273441630,
  50226479499, 50178799728, 50130401694, 50081284737, 50031448160, 49980891224, 49929613148, 49877613106, 49824890223, 49771443575,
  49717272182, 49662375006, 49606750949, 49550398844, 49493317452, 49435505457, 49376961454, 49317683945, 49257671325, 49196921869,
  49135433715, 49073204836, 49010236801, 48946531216, 48882089598, 48816913344, 48751003888, 48684362640, 48616991537, 48548891474,
  48480063816, 48410509901, 48340231042, 48269228526, 48197503613, 48125057537, 48051891506, 47978006666, 47903404172, 47828085152,
  47752050708, 47675301913, 47597839814, 47519665395, 47440779648, 47361183537, 47280878000, 47199863946, 47118142217, 47035713665,
  46952579115, 46868739362, 46784195172, 46698947283, 46612996401, 46526343205, 46438988301, 46350932308, 46262175812, 46172719371,
  46082563509, 45991708721, 45900155989, 45807906693, 45714961132, 45621319661, 45526982512, 45431949883, 45336222030, 45239799082,
  45142681132, 45044868801, 44946362107, 44847161032, 44747265520, 44646675478, 44545390774, 44443411238, 44340736761, 44237367093,
  44133301942, 44028540976, 43923083926, 43816930373, 43710079855, 43602531976, 43494286182, 43385342214, 43275699537, 43165357452,
  43054315211, 42942572016, 42830127017, 42716979435, 42603128312, 42488572636, 42373311338, 42257343291, 42140667441, 42023282540,
  41905187276, 41786380274, 41666860295, 41546625935, 41425675412, 41304007193, 41181619599, 41058510741, 40934678893, 40810121985,
  40684838167, 40558825161, 40432080828, 40304602871, 40176388883, 40047436377, 39917742738, 39787305215, 39656120962, 39524187009,
  39391500260, 39258057496, 39123855326, 38988890355, 38853158881, 38716657035, 38579380774, 38441325865, 38302487877, 38162862167,
  38022443863, 37881227853, 37739208763, 37596381007, 37452738605, 37308275247, 37162984264, 37016858592, 36869890731, 36722072701,
  36573395988, 36423851503, 36273429434, 36122119194, 35969909299, 35816787212, 35662739153, 35507749816, 35351802022, 35194876206,
  35036949089, 34878632431, 34719986071, 34561037255, 34401691562, 34241947189, 34081798047, 33921246561, 33760290872, 33598929100,
  33437159344, 33274975297, 33112379410, 32949369722, 32785944252, 32622100998, 32457833414, 32293134871, 32128012411, 31962473161,
  31796496510, 31630075599, 31463226975, 31295943747, 31128228454, 30960102785, 30791530965, 30622505850, 30453029932, 30283110638,
  30112735763, 29941902877, 29770609512, 29598853190, 29426631391, 29253946670, 29080796477, 28907173059, 28733073760, 28558501168,
  28383452595, 28207935960, 28031937882, 27855439373, 27678448373, 27500961997, 27323070939, 27144600895, 26965632148, 26786161683,
  26606186445, 26425703335, 26244709212, 26063200891, 25881175143, 25698622789, 25515546414, 25331942646, 25147808064, 24963139198,
  24777932524, 24592178276, 24405879024, 24219031082, 24031630721, 23843674128, 23655150978, 23466063826, 23276408703, 23086181549,
  22895378252, 22703994633, 22512026443, 22319469362, 22126312071, 21932557038, 21738199720, 21543235493, 21347659652, 21151467410,
  20954741668, 20757550799, 20559713459, 20361239254, 20162107899, 19962313888, 19761867003, 19560746148, 19358945524, 19156554241,
  18953471100, 18749689913, 18545204397, 18340008107, 18134094480, 17927456831, 17720105449, 17512016164, 17303181846, 17093595169,
  16883266680, 16672170690, 16460299399, 16247663506, 16034236063, 15820066252, 15605107204, 15389330652, 15172727579, 14955288697,
  14737004496, 14517886074, 14297902507, 14077043500, 13855298498, 13632656607, 13409129123, 13184682016, 12959303414, 12732981111,
  12505736832, 12277541408, 12048329438, 11818141450, 11586950951, 11354720804, 11121476846, 10887158893, 10651802344, 10415332777,
  10177771366, 9939089290, 9699265696, 9458284641, 9216121818, 8972751714, 8728155393, 8482309180, 8235188533, 7986769680,
  7737020261, 7485936187, 7233462071, 6979566022, 6724214416, 6467371447, 6208998843, 5949056738, 5687501485, 5424287556,
  5159365500, 4892693744, 4624200284, 4353823164, 4081495176, 3807142594, 3530684492, 3252032169, 2971086738, 2687742249,
  2401867129, 2113319816, 1821937441, 1527529394, 1229871723, 928690618, 623650719, 314324398, 0]

private def c170_out : List Nat :=
[0, 232960844, 465319029, 697074512, 928227253, 1158777210, 1388724342, 1618068608, 1846809968, 2074948382,
  2302483811, 2529416215, 2755745555, 2981471792, 3206594888, 3431114805, 3655031505, 3878344951, 4101055106, 4323161933,
  4544665395, 4765565457, 4985862083, 5205555237, 5424644884, 5643130990, 5861013520, 6078292440, 6294967716, 6511039315,
  6726507204, 6941371350, 7155631721, 7369288284, 7582341008, 7794789861, 8006634812, 8217875830, 8428512884, 8638545944,
  8847974981, 9056799964, 9265020864, 9472637652, 9679650299, 9886058776, 10091863055, 10297063108, 10501658907, 10705650424,
  10909037632, 11111820504, 11313999013, 11515573132, 11716542835, 11916908095, 12116668886, 12315825182, 12514376958, 12712324187,
  12909666844, 13106404903, 13302538339, 13498067127, 13692991242, 13887310658, 14081025350, 14274135294, 14466640464, 14658540835,
  14849836382, 15040527080, 15230612904, 15420093828, 15608969827, 15797240876, 15984906949, 16171968020, 16358424064, 16544275054,
  16729520963, 16914161765, 17098197433, 17281627940, 17464453258, 17646673359, 17828288214, 18009297794, 18189702070, 18369501011,
  18548694587, 18727282767, 18905265518, 19082642808, 19259414604, 19435580872, 19611141577, 19786096685, 19960446162, 20134189972,
  20307328079, 20479860448, 20651787043, 20823107829, 20993822769, 21163931828, 21333434970, 21502332159, 21670623359, 21838308535,
  22005387652, 22171860675, 22337727569, 22502988299, 22667642832, 22831691133, 22995133170, 23157968909, 23320198318, 23481821365,
  23642838019, 23803248249, 23963052025, 24122249317, 24280840096, 24438824334, 24596202003, 24752973076, 24909137527, 25064695330,
  25219646460, 25373990893, 25527728606, 25680859576, 25833383782, 25985301202, 26136611817, 26287315607, 26437412554, 26586902641,
  26735785851, 26884062168, 27031731577, 27178794065, 27325249618, 27471098224, 27616339872, 27760974552, 27905002254, 28048422970,
  28191236692, 28333443414, 28475043129, 28616035833, 28756421522, 28896200193, 29035371844, 29173936474, 29311894082, 29449244669,
  29585988237, 29722124788, 29857654325, 29992576852, 30126892374, 30260600896, 30393702425, 30526196969, 30658084536, 30789365135,
  30920038775, 31050105467, 31179565222, 31308418052, 31436663970, 31564302989, 31691335124, 31817760389, 31943578800, 32068790372,
  32193395123, 32317393070, 32440784230, 32563568623, 32685746267, 32807317181, 32928281386, 33048638901, 33168389748, 33287533947,
  33406071520, 33524002489, 33641326875, 33758044701, 33874155989, 33989660761, 34104559040, 34218850848, 34332536208, 34445615143,
  34558087675, 34669953827, 34781213621, 34891867079, 35001914222, 35111355073, 35220189652, 35328417981, 35436040079, 35543055967,
  35649465664, 35755269188, 35860466558, 35965057790, 36069042902, 36172421908, 36275194824, 36377361663, 36478922437, 36579877158,
  36680225836, 36779968481, 36879105099, 36977635697, 37075560280, 37172878851, 37269591411, 37365697960, 37461198495, 37556093013,
  37650381507, 37744063968, 37837140386, 37929610748, 38021475039, 38112733240, 38203385331, 38293431288, 38382871085, 38471704692,
  38559932076, 38647553201, 38734568028, 38820976513, 38906778608, 38991974263, 39076563422, 39160546025, 39243922008, 39326691301,
  39408853831, 39490409517, 39571358275, 39651700013, 39731434634, 39810562035, 39889082105, 39966994727, 40044299775, 40120997115,
  40197086604, 40272568091, 40347441433, 40421706497, 40495363160, 40568411312, 40640850851, 40712681685, 40783903728, 40854516904,
  40924521143, 40993916385, 41062702576, 41130879671, 41198447630, 41265406422, 41331756023, 41397496416, 41462627589, 41527149538,
  41591062265, 41654365779, 41717060094, 41779145229, 41840621211, 41901488072, 41961745848, 42021394584, 42080434329, 42138865137,
  42196687066, 42253900180, 42310504548, 42366500242, 42421887339, 42476665920, 42530836070, 42584397878, 42637351438, 42689696846,
  42741434202, 42792563609, 42843085175, 42892999009, 42942305226, 42991003941, 43039095273, 43086579343, 43133456278, 43179726204,
  43225389249, 43270445543, 43314895219, 43358738412, 43401975257, 43444605893, 43486630458, 43528049093, 43568861939, 43609069139,
  43648670836, 43687667174, 43726058298, 43763844353, 43801025485, 43837601840, 43873573563, 43908940801, 43943703698, 43977862400,
  44011417052, 44044367797, 44076714779, 44108458141, 44139598024, 44170134568, 44200067912, 44229398193, 44258125547, 44286250108,
  44313772008, 44340691378, 44367008348, 44392723053, 44417835623, 44442346187, 44466254870, 44489561794, 44512267076, 44534370831,
  44555873169, 44576774199, 44597074027, 44616772752, 44635870471, 44654367273, 44672263245, 44689558466, 44706253013, 44722346955,
  44737840356, 44752733273, 44767025760, 44780717862, 44793809619, 44806301064, 44818192224, 44829483119, 44840173764, 44850264165,
  44859754321, 44868644223, 44876933852, 44884623183, 44891712182, 44898200805, 44904088998, 44909376699, 44914063836, 44918150328,
  44921636081, 44924520993, 44926804950, 44928487828, 44929569490, 44930049788, 44929928562, 44929205638, 44927880830, 44925953938,
  44923424749, 44920293035, 44916558554, 44912221048, 44907280245, 44901735856, 44895587575, 44888835079, 44881478028, 44873516063,
  44864948806, 44855775860, 44845996806, 44835611207, 44824618603, 44813018510, 44800810422, 44787993808, 44774568111, 44760532748,
  44745887107, 44730630547, 44714762398, 44698281957, 44681188488, 44663481219, 44645159342, 44626222009, 44606668330, 44586497372,
  44565708154, 44544299644, 44522270758, 44499620353, 44476347223, 44452450092, 44427927609, 44402778338, 44377000748, 44350593200,
  44323553923, 44295884352, 44267585903, 44238660336, 44209109560, 44178934919, 44148137738, 44116719297, 44084680884, 44052023768,
  44018749200, 43984858413, 43950352594, 43915232938, 43879500622, 43843156804, 43806202623, 43768639174, 43730467506, 43691688703,
  43652303884, 43612314042, 43571720122, 43530523161, 43488724151, 43446324091, 43403324103, 43359725091, 43315527913, 43270733435,
  43225342563, 43179356125, 43132774931, 43085599770, 43037831413, 42989470611, 42940518126, 42890974701, 42840841028, 42790117779,
  42738805639, 42686905272, 42634417385, 42581342601, 42527681430, 42473434423, 42418602113, 42363185562, 42307184802, 42250600335,
  42193432643, 42135682188, 42077349411, 42018434730, 41958938545, 41898861232, 41838203112, 41776964518, 41715145764, 41652747139,
  41589768911, 41526211327, 41462074573, 41397358850, 41332064337, 41266191188, 41199739536, 41132709450, 41065101016, 40996914294,
  40928149322, 40858806112, 40788884651, 40718384902, 40647306803, 40575650226, 40503415057, 40430601156, 40357208358, 40283236471,
  40208685275, 40133555039, 40057846434, 39981559059, 39904692572, 39827246514, 39749220396, 39670613790, 39591426147, 39511656885,
  39431305951, 39350372697, 39268856443, 39186756474, 39104072044, 39020802370, 38936946636, 38852504092, 38767473848, 38681854979,
  38595646522, 38508847581, 38421457116, 38333474045, 38244897356, 38155725885, 38065958764, 37975594854, 37884632857, 37793071429,
  37700909180, 37608144671, 37514776538, 37420803243, 37326223195, 37231034752, 37135236217, 37038825970, 36941802199, 36844163034,
  36745906544, 36647030936, 36547534258, 36447414183, 36346668637, 36245295402, 36143292054, 36040656337, 35937385653, 35833477627,
  35728929462, 35623738500, 35517901931, 35411416837, 35304280224, 35196488974, 35088039835, 34978929465, 34869154401, 34758711056,
  34647595724, 34535804532, 34423333604, 34310178762, 34196335665, 34081799799, 33966566467, 33850630774, 33733987618, 33616631672,
  33498557373, 33379758897, 33260230213, 33139964900, 33018956210, 32897197041, 32774679898, 32651396854, 32527339507, 32402498924,
  32276865599, 32150429309, 32023179059, 31895102961, 31766188074, 31636420216, 31505783679, 31374260874, 31241831801, 31108472389,
  30974725176, 30840588422, 30706121966, 30571353054, 30436187265, 30300622796, 30164653558, 30028281976, 29891506191, 29754324323,
  29616734471, 29478730328, 29340314345, 29201484561, 29062238995, 28922575645, 28782487965, 28641969326, 28501026770, 28359667424,
  28217870677, 28075629670, 27932960950, 27789857626, 27646322237, 27502376473, 27357984557, 27213139346, 27067843332, 26922103942,
  26775908971, 26629255990, 26482142529, 26334566111, 26186524216, 26038019399, 25889049111, 25739605598, 25589686204, 25439293516,
  25288424847, 25137088116, 24985269942, 24832951337, 24680140241, 24526833769, 24373122615, 24218832475, 24064043632, 23908753072,
  23752957738, 23596654532, 23439840314, 23282511898, 23124666054, 22966293605, 22807397134, 22647973270, 22488018592, 22327529630,
  22166502860, 22004928517, 21842809169, 21680141131, 21516920674, 21353143985, 21188800739, 21023893491, 20858418272, 20692371023,
  20525747631, 20358543916, 20190755630, 20022378453, 19853401066, 19683825937, 19513648523, 19342864200, 19171468263, 18999455925,
  18826910088, 18653899123, 18480241687, 18305947386, 18130995936, 17955381830, 17779114849, 17602173899, 17424553180, 17246341802,
  17067438565, 16887837283, 16707531671, 16526515285, 16344781562, 16162323817, 15979152339, 15795242958, 15610588544, 15425181772,
  15239033187, 15052117101, 14864425714, 14675969725, 14486722186, 14296732279, 14105953135, 13914356487, 13721933319, 13528674341,
  13334570044, 13139631526, 12943827863, 12747148760, 12549583662, 12351121675, 12151774095, 11951506892, 11750308194, 11548165796,
  11345101422, 11141085903, 10936053838, 10730045755, 10523035160, 10314984917, 10105920863, 9895782814, 9684606169, 9472316506,
  9258934999, 9044432827, 8828789137, 8611987987, 8394005069, 8174814869, 7954398453, 7732732145, 7509791402, 7285552453,
  7059982939, 6833078770, 6604784558, 6375068413, 6143896711, 5911233646, 5677040946, 5441278746, 5203903398, 4964869374,
  4724127222, 4481635370, 4237321814, 3991124598, 3742976514, 3492803836, 3240525638, 2986053219, 2729287693, 2470123108,
  2208427892, 1944060484, 1676858013, 1406629871, 1133152104, 856150903, 575290909, 290144493, 0]

private def c171_out : List Nat :=
[0, 230918816, 461239792, 690962902, 920088121, 1148615425, 1376544788, 1603876187, 1830609597, 2056744995,
  2282282357, 2507221659, 2731562878, 2955305992, 3178450977, 3400997811, 3622946472, 3844296938, 4065049187, 4285203198,
  4504758950, 4723716421, 4942075591, 5159836439, 5376998945, 5593563089, 5809528851, 6024896212, 6239665152, 6453835652,
  6667407693, 6880381257, 7092756325, 7304532879, 7515710901, 7726290373, 7936271277, 8145653596, 8354437313, 8562622411,
  8770208873, 8977196683, 9183585824, 9389376280, 9594568034, 9799161071, 10003155375, 10206550930, 10409347721, 10611545732,
  10813144948, 11014145354, 11214546934, 11414349674, 11613553559, 11812158574, 12010164703, 12207571933, 12404380248, 12600589634,
  12796200076, 12991211559, 13185624068, 13379437589, 13572652107, 13765267607, 13957284073, 14148701491, 14339519845, 14529739120,
  14719359301, 14908380372, 15096802316, 15284625118, 15471848761, 15658473228, 15844498502, 16029924566, 16214751403, 16398978994,
  16582607321, 16765636364, 16948066105, 17129896523, 17311127598, 17491759309, 17671791634, 17851224551, 18030058036, 18208292066,
  18385926616, 18562961661, 18739397175, 18915233132, 19090469505, 19265106267, 19439143390, 19612580846, 19785418607, 19957656644,
  20129294929, 20300333433, 20470772128, 20640610984, 20809849973, 20978489065, 21146528232, 21313967446, 21480806677, 21647045898,
  21812685080, 21977724195, 22142163216, 22306002115, 22469240865, 22631879440, 22793917813, 22955355959, 23116193852, 23276431468,
  23436068781, 23595105768, 23753542406, 23911378672, 24068614544, 24225250000, 24381285019, 24536719580, 24691553664, 24845787252,
  24999420326, 25152452868, 25304884861, 25456716289, 25607947136, 25758577388, 25908607030, 26058036050, 26206864435, 26355092173,
  26502719253, 26649745666, 26796171401, 26941996451, 27087220808, 27231844465, 27375867416, 27519289655, 27662111178, 27804331982,
  27945952063, 28086971420, 28227390051, 28367207956, 28506425135, 28645041590, 28783057322, 28920472334, 29057286630, 29193500213,
  29329113089, 29464125263, 29598536742, 29732347533, 29865557644, 29998167084, 30130175862, 30261583987, 30392391471, 30522598324,
  30652204559, 30781210188, 30909615224, 31037419680, 31164623572, 31291226914, 31417229721, 31542632009, 31667433795, 31791635096,
  31915235929, 32038236312, 32160636264, 32282435802, 32403634946, 32524233715, 32644232128, 32763630206, 32882427967, 33000625433,
  33118222623, 33235219557, 33351616256, 33467412740, 33582609030, 33697205146, 33811201108, 33924596936, 34037392650, 34149588270,
  34261183815, 34372179304, 34482574756, 34592370189, 34701565621, 34810161069, 34918156550, 35025552080, 35132347675, 35238543349,
  35344139116, 35449134989, 35553530980, 35657327101, 35760523361, 35863119769, 35965116333, 36066513060, 36167309954, 36267507020,
  36367104259, 36466101673, 36564499260, 36662297018, 36759494943, 36856093028, 36952091265, 37047489643, 37142288150, 37236486771,
  37330085489, 37423084284, 37515483134, 37607282014, 37698480895, 37789079747, 37879078536, 37968477225, 38057275773, 38145474136,
  38233072266, 38320070112, 38406467618, 38492264724, 38577461366, 38662057475, 38746052978, 38829447796, 38912241845, 38994435036,
  39076027273, 39157018455, 39237408474, 39317197216, 39396384559, 39474970373, 39552954521, 39630336857, 39707117225, 39783295478,
  39858871478, 39933845097, 40008216217, 40081984732, 40155150544, 40227713563, 40299673708, 40371030904, 40441785084, 40511936189,
  40581484168, 40650428977, 40718770577, 40786508938, 40853644037, 40920175856, 40986104384, 41051429616, 41116151554, 41180270205,
  41243785582, 41306697704, 41369006596, 41430712287, 41491814813, 41552314215, 41612210539, 41671503836, 41730194162, 41788281578,
  41845766148, 41902647941, 41958927030, 42014603491, 42069677406, 42124148859, 42178017938, 42231284735, 42283949345, 42336011866,
  42387472400, 42438331051, 42488587927, 42538243137, 42587296794, 42635749013, 42683599913, 42730849614, 42777498238, 42823545907,
  42868992748, 42913838887, 42958084453, 43001729576, 43044774387, 43087219019, 43129063605, 43170308280, 43210953179, 43250998438,
  43290444193, 43329290580, 43367537737, 43405185800, 43442234906, 43478685192, 43514536795, 43549789850, 43584444493, 43618500859,
  43651959081, 43684819292, 43717081625, 43748746209, 43779813174, 43810282648, 43840154756, 43869429622, 43898107368, 43926188115,
  43953671983, 43980559096, 44006849575, 44032543538, 44057641099, 44082142370, 44106047458, 44129356467, 44152069496, 44174186644,
  44195708006, 44216633671, 44236963724, 44256698245, 44275837310, 44294380987, 44312329342, 44329682434, 44346440316, 44362603035,
  44378170633, 44393143146, 44407520602, 44421303024, 44434490428, 44447082824, 44459080216, 44470482600, 44481289964, 44491502288,
  44501119544, 44510141696, 44518568699, 44526400499, 44533637033, 44540278228, 44546324001, 44551774261, 44556628906, 44560887822,
  44564550886, 44567617965, 44570088912, 44571963569, 44573241766, 44573923320, 44574008036, 44573495704, 44572386103, 44570678996,
  44568374131, 44565471243, 44561970050, 44557870255, 44553171544, 44547873586, 44541976032, 44535478515, 44528380650, 44520682032,
  44512382236, 44503480817, 44493977307, 44483871217, 44473162034, 44461849220, 44449932213, 44437410423, 44424283233, 44410549998,
  44396210041, 44381262655, 44365707100, 44349542601, 44332768345, 44315383481, 44297387117, 44278778316, 44259556096, 44239719425,
  44219267217, 44198198329, 44176511554, 44154205619, 44131279174, 44107730786, 44083558928, 44058761966, 44033338135, 44007288844,
  43980615482, 43953319421, 43925402374, 43896866204, 43867712210, 43837941674, 43807555835, 43776555938, 43744943210, 43712718860,
  43679884079, 43646440014, 43612387820, 43577728633, 43542463572, 43506593736, 43470120181, 43433043916, 43395365988, 43357087477,
  43318209338, 43278732480, 43238657902, 43197986558, 43156719412, 43114857548, 43072401834, 43029353093, 42985712156, 42941479894,
  42896657100, 42851244550, 42805242999, 42758653185, 42711475825, 42663711649, 42615361366, 42566425636, 42516905100, 42466800410,
  42416112198, 42364841140, 42312987829, 42260552743, 42207536404, 42153939315, 42099762505, 42045005979, 41989670210, 41933755652,
  41877262737, 41820191878, 41762543466, 41704317872, 41645515445, 41586136479, 41526181280, 41465650135, 41404543307, 41342861039,
  41280603550, 41217771003, 41154363573, 41090381413, 41025824654, 40960693403, 40894987706, 40828707625, 40761853197, 40694424436,
  40626421331, 40557843847, 40488691924, 40418965478, 40348664359, 40277788432, 40206337536, 40134311484, 40061710063, 39988533034,
  39914780642, 39840453532, 39765551285, 39690073539, 39614019817, 39537389612, 39460182478, 39382397847, 39304035121, 39225094226,
  39145574497, 39065475238, 38984795718, 38903535175, 38821692811, 38739267794, 38656259358, 38572666600, 38488488580, 38403724320,
  38318372911, 38232433298, 38145904387, 38058785153, 37971074419, 37882771303, 37793874654, 37704383161, 37614295470, 37523610180,
  37432325842, 37340441081, 37247954349, 37154864046, 37061168521, 36966866068, 36871955058, 36776433672, 36680300031, 36583552198,
  36486188372, 36388206594, 36289604532, 36190380106, 36090531093, 35990055066, 35888949763, 35787212583, 35684841148, 35581832658,
  35478184453, 35373893721, 35268957544, 35163372927, 35057136752, 34950245769, 34842696636, 34734485893, 34625609956, 34516065123,
  34405847524, 34294953289, 34183378246, 34071118061, 33958168229, 33844524061, 33730180673, 33615132975, 33499375652, 33382903154,
  33265709675, 33147789198, 33029135322, 32909741320, 32789600112, 32668704228, 32547045768, 32424616359, 32301407101, 32177408524,
  32052610445, 31927001913, 31800571088, 31673305084, 31545189782, 31416209544, 31286346862, 31155581830, 31023890496, 30891813092,
  30759347887, 30626493141, 30493308693, 30359821789, 30225938008, 30091655546, 29956968316, 29821878742, 29686384965, 29550485104,
  29414177260, 29277455125, 29140321150, 29002773374, 28864809816, 28726428474, 28587622802, 28448386171, 28308725623, 28168648285,
  28028133546, 27887174547, 27745787835, 27603966519, 27461713138, 27319049381, 27175939473, 27032376270, 26888362264, 26743904882,
  26598991919, 26453620945, 26307789492, 26161495082, 26014735195, 25867512386, 25719824105, 25571662599, 25423025212, 25273914532,
  25124327870, 24974273147, 24823736980, 24672700383, 24521171294, 24369146830, 24216717684, 24063709552, 23910202717, 23756194164,
  23601680838, 23446659640, 23291127429, 23135081020, 22978517184, 22821426742, 22663812279, 22505670423, 22346997753, 22187790798,
  22028046036, 21867753700, 21706916360, 21545530330, 21383591881, 21221097200, 21058035962, 20894410722, 20730217511, 20565452269,
  20400110884, 20234189177, 20067682899, 19900587730, 19732892351, 19564599230, 19395703824, 19226201509, 19056087580, 18885357250,
  18714093420, 18542364463, 18369989034, 18196976741, 18023307298, 17848975199, 17673990226, 17498331283, 17321992571, 17145063200,
  16967441971, 16789122696, 16610099092, 16430364714, 16249912999, 16068737262, 15886847792, 15704220419, 15520848012, 15336723247,
  15151856670, 14966222592, 14779813213, 14592639232, 14404673700, 14215965801, 14026468665, 13836154025, 13645012864, 13453035893,
  13260213604, 13066557094, 12872035439, 12676638344, 12480355254, 12283175275, 12085109702, 11886124507, 11686207817, 11485347426,
  11283565059, 11080831547, 10877081489, 10672355413, 10466626826, 10259858591, 10052076545, 9843220504, 9633325867, 9422318212,
  9210218713, 8996998549, 8782636867, 8567117724, 8350416813, 8132508621, 7913374212, 7692989911, 7471331176, 7248374235,
  7024086728, 6798464566, 6571452362, 6343018225, 6113128530, 5881747473, 5648836780, 5414356587, 5178263246, 4940511229,
  4701051085, 4459841241, 4216809693, 3971894485, 3725028409, 3476137739, 3225141549, 2971951138, 2716467619, 2458585042,
  2198171834, 1935086433, 1669165969, 1400219834, 1128024075, 852304882, 572726895, 288862486, 0]

private def c172_out : List Nat :=
[0, 228309266, 456026231, 683150892, 909683247, 1135623294, 1360971030, 1585726454, 1809889564, 2033460359,
  2256438837, 2478824997, 2700618837, 2921820357, 3142429556, 3362446433, 3581870988, 3800703220, 4018943129, 4236590715,
  4453645978, 4670108918, 4885979535, 5101257830, 5315943803, 5530037456, 5743538789, 5956447803, 6168764499, 6380488879,
  6591620943, 6802160694, 7012108132, 7221463260, 7430226079, 7638396591, 7845974799, 8052960704, 8259354308, 8465155613,
  8670364622, 8874981337, 9079005760, 9282437894, 9485277741, 9687525303, 9889180583, 10090243583, 10290714306, 10490592754,
  10689878929, 10888572834, 11086674471, 11284183842, 11481100950, 11677425796, 11873158382, 12068298710, 12262846782, 12456802599,
  12650166163, 12842937475, 13035116536, 13226703346, 13417697906, 13608100217, 13797910278, 13987128089, 14175753650, 14363786959,
  14551228015, 14738076817, 14924333362, 15109997647, 15295069670, 15479549427, 15663436914, 15846732126, 16029435059, 16211545706,
  16393064060, 16573990115, 16754323862, 16934065293, 17113214398, 17291771166, 17469735586, 17647107647, 17823887336, 18000074639,
  18175669543, 18350672034, 18525082098, 18698899720, 18872124885, 19044757577, 19216797781, 19388245481, 19559100660, 19729363303,
  19899033394, 20068110917, 20236595855, 20404488192, 20571787913, 20738495001, 20904609441, 21070131217, 21235060313, 21399396715,
  21563140407, 21726291375, 21888849604, 22050815081, 22212187792, 22372967723, 22533154862, 22692749197, 22851750715, 23010159406,
  23167975258, 23325198260, 23481828403, 23637865678, 23793310075, 23948161587, 24102420205, 24256085923, 24409158734, 24561638633,
  24713525614, 24864819673, 25015520806, 25165629010, 25315144282, 25464066620, 25612396024, 25760132492, 25907276025, 26053826624,
  26199784291, 26345149028, 26489920838, 26634099725, 26777685693, 26920678747, 27063078893, 27204886138, 27346100489, 27486721954,
  27626750542, 27766186262, 27905029124, 28043279139, 28180936318, 28318000674, 28454472218, 28590350965, 28725636928, 28860330122,
  28994430561, 29127938262, 29260853241, 29393175515, 29524905102, 29656042019, 29786586285, 29916537919, 30045896941, 30174663370,
  30302837228, 30430418535, 30557407313, 30683803584, 30809607371, 30934818696, 31059437582, 31183464052, 31306898131, 31429739842,
  31551989210, 31673646259, 31794711014, 31915183499, 32035063740, 32154351762, 32273047589, 32391151247, 32508662761, 32625582156,
  32741909457, 32857644689, 32972787877, 33087339044, 33201298216, 33314665416, 33427440667, 33539623993, 33651215417, 33762214961,
  33872622647, 33982438495, 34091662527, 34200294763, 34308335221, 34415783920, 34522640878, 34628906111, 34734579636, 34839661466,
  34944151616, 35048050098, 35151356923, 35254072101, 35356195641, 35457727550, 35558667834, 35659016497, 35758773541, 35857938968,
  35956512776, 36054494963, 36151885523, 36248684450, 36344891735, 36440507366, 36535531330, 36629963610, 36723804188, 36817053042,
  36909710149, 37001775481, 37093249008, 37184130697, 37274420511, 37364118411, 37453224352, 37541738288, 37629660167, 37716989935,
  37803727531, 37889872892, 37975425950, 38060386631, 38144754857, 38228530544, 38311713603, 38394303939, 38476301450, 38557706030,
  38638517563, 38718735929, 38798360997, 38877392631, 38955830685, 39033675003, 39110925438, 39187581853, 39263644119, 39339112114,
  39413985728, 39488264862, 39561949424, 39635039331, 39707534505, 39779434878, 39850740388, 39921450981, 39991566608, 40061087228,
  40130012807, 40198343317, 40266078737, 40333219051, 40399764250, 40465714330, 40531069293, 40595829148, 40659993908, 40723563591,
  40786538221, 40848917827, 40910702443, 40971892108, 41032486868, 41092486771, 41151891870, 41210702223, 41268917892, 41326538942,
  41383565442, 41439997465, 41495835088, 41551078390, 41605727456, 41659782371, 41713243225, 41766110111, 41818383125, 41870062365,
  41921147932, 41971639930, 42021538464, 42070843642, 42119555576, 42167674379, 42215200164, 42262133047, 42308473145, 42354220576,
  42399375461, 42443937921, 42487908079, 42531286058, 42574071982, 42616265976, 42657868166, 42698878677, 42739297636, 42779125170,
  42818361405, 42857006467, 42895060483, 42932523578, 42969395878, 43005677508, 43041368593, 43076469255, 43110979617, 43144899800,
  43178229924, 43210970108, 43243120469, 43274681123, 43305652183, 43336033761, 43365825966, 43395028906, 43423642690, 43451667428,
  43479103228, 43505950195, 43532208431, 43557878033, 43582959096, 43607451710, 43631355962, 43654671937, 43677399716, 43699539375,
  43721090985, 43742054612, 43762430318, 43782218159, 43801418186, 43820030444, 43838054972, 43855491804, 43872340968, 43888602485,
  43904276371, 43919362634, 43933861275, 43947772292, 43961095673, 43973831401, 43985979450, 43997539787, 44008512369, 44018897146,
  44028694059, 44037903040, 44046524012, 44054556888, 44062001573, 44068857961, 44075125935, 44080805369, 44085896125, 44090398057,
  44094311004, 44097634795, 44100369247, 44102514163, 44104069335, 44105034540, 44105409544, 44105194096, 44104387932, 44102990774,
  44101002327, 44098422281, 44095250310, 44091486071, 44087129203, 44082179326, 44076636044, 44070498940, 44063767577, 44056441498,
  44048520225, 44040003257, 44030890071, 44021180118, 44010872824, 43999967591, 43988463791, 43976360769, 43963657840, 43950354287,
  43936449361, 43921942278, 43906832218, 43891118321, 43874799688, 43857875376, 43840344396, 43822205710, 43803458226, 43784100796,
  43764132210, 43743551190, 43722356383, 43700546355, 43678119579, 43655074420, 43631409115, 43607125034, 43582223531, 43556705940,
  43530573579, 43503828105, 43476471324, 43448504483, 43419928811, 43390745494, 43360955726, 43330560683, 43299561523, 43267959386,
  43235755369, 43202950577, 43169546097, 43135542999, 43100942333, 43065745107, 43029952284, 42993564862, 42956583874, 42919010229,
  42880844789, 42842088508, 42802742295, 42762807068, 42722283865, 42681173510, 42639476782, 42597194469, 42554327398, 42510876320,
  42466841967, 42422225054, 42377026275, 42331246308, 42284885840, 42237945539, 42190426026, 42142327901, 42093651777, 42044398247,
  41994567946, 41944161429, 41893179136, 41841621552, 41789489141, 41736782892, 41683502776, 41629649229, 41575222669, 41520223492,
  41464652074, 41408508772, 41351793921, 41294507835, 41236650775, 41178223013, 41119224800, 41059656368, 40999517925, 40938809658,
  40877531697, 40815684185, 40753267244, 40690280973, 40626725447, 40562600683, 40497906710, 40432643536, 40366811145, 40300409496,
  40233438525, 40165898144, 40097788239, 40029108631, 39959859158, 39890039631, 39819649836, 39748689532, 39677158453, 39605056815,
  39532385232, 39459143258, 39385330507, 39310946477, 39235990636, 39160462514, 39084361519, 39007687029, 38930438945, 38852616579,
  38774219212, 38695246091, 38615696432, 38535569416, 38454864190, 38373579967, 38291715822, 38209270796, 38126243892, 38042634180,
  37958440586, 37873661997, 37788297369, 37702345507, 37615805509, 37528676206, 37440956271, 37352644333, 37263738974, 37174238730,
  37084142209, 36993447848, 36902154033, 36810259098, 36717761324, 36624659067, 36530950494, 36436633715, 36341706779, 36246167874,
  36150015027, 36053245898, 35955858395, 35857850285, 35759219132, 35659962664, 35560078272, 35459563568, 35358415746, 35256632139,
  35154209928, 35051146189, 34947437923, 34843082006, 34738075184, 34632414112, 34526095328, 34419115246, 34311470163, 34203156209,
  34094169513, 33984505906, 33874161055, 33763130459, 33651409434, 33538993101, 33425876377, 33312053956, 33197520297, 33082269604,
  32966295873, 32849592717, 32732153425, 32613970935, 32495037796, 32375346132, 32254887595, 32133653312, 32011633845, 31888819046,
  31765198004, 31640758922, 31515488966, 31389374073, 31262398671, 31134545327, 31005794225, 30876121526, 30746064462, 30615621329,
  30484790395, 30353569920, 30222019743, 30090167110, 29957917599, 29825269408, 29692216449, 29558761146, 29424901640, 29290636050,
  29155962477, 29020874612, 28885374907, 28749461402, 28613132114, 28476385042, 28339213641, 28201611280, 28063585003, 27925141936,
  27786261468, 27646936740, 27507184299, 27366997254, 27226378143, 27085348657, 26943873020, 26801944088, 26659564353, 26516741242,
  26373462550, 26229725847, 26085528665, 25940868526, 25795742910, 25650154371, 25504100361, 25357573126, 25210570010, 25063093601,
  24915141210, 24766720758, 24617818862, 24468416536, 24318521718, 24168131525, 24017336649, 23865962787, 23714090223, 23561715941,
  23408836886, 23255449959, 23101552019, 22947139881, 22792210316, 22636754145, 22480773953, 22324266367, 22167227968, 22009655284,
  21851544793, 21692886728, 21533683658, 21373931898, 21213627719, 21052767309, 20891340341, 20729349371, 20566790431, 20403659460,
  20239952346, 20075664910, 19910792903, 19745332005, 19579270896, 19412612046, 19245350911, 19077482867, 18909003209, 18739907150,
  18570277591, 18400182905, 18229441747, 18058063725, 17886028553, 17713330725, 17539980022, 17365955350, 17191250909, 17015955809,
  16839968851, 16663283847, 16485894514, 16307794407, 16128976963, 15949435496, 15769180297, 15588187194, 15406449058, 15223958564,
  15040726258, 14856726451, 14671951343, 14486411632, 14300080371, 14113006743, 13925143877, 13736463508, 13546956618, 13356613918,
  13165425900, 12973403661, 12780516276, 12586753452, 12392104633, 12196558924, 12000127622, 11802776697, 11604494277, 11405268157,
  11205120061, 11004020820, 10801905033, 10598813228, 10394718912, 10189584948, 9983437173, 9776215402, 9567955035, 9358581651,
  9148116422, 8936530529, 8723803117, 8509918245, 8294851605, 8078577684, 7861077546, 7642327516, 7422303051, 7200980381,
  6978327145, 6754339254, 6528961320, 6302161454, 6073906030, 5844159244, 5612882822, 5380036900, 5145577830, 4909460084,
  4671634210, 4432058637, 4190661360, 3947380422, 3702148617, 3454892218, 3205530299, 2953974159, 2700124911, 2443876604,
  2185097667, 1923646537, 1659360344, 1392048480, 1121486991, 847402069, 569458353, 287228215, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 768 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 638 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 111910596 112778120 1000000 tailC_130_1024 638 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 502703188956 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    502703188956 * 867524 ^ 200 ≤ 1 * 1000000 ^ 200 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 768, (runPrimalTours 768 130 1024 200 (gsInitList180 768)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 768) (b := 130) (epsP := 1024) (s_sub_b := 638) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 111910596) (bp := 112778120) (p := 867524) (q := 1000000)
    (D := 1000000000) (A := 502703188956) (B := 1) (t := 200)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 768 169 44000 1 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 599) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 768 170 44000 11 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 598) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 768 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 597) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_all : runPrimalTours 768 172 44000 10 c171_out = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 596) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 768 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 c172_out))) := by
  have hcone_eq : w14OuterCone = [⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 768 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 c172_out))) = 228148399 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 768 W14_D_FIN W14_EPS_172 (runCone 768 w14OuterCone c172_out) = 228148399 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 228148399 D24 (8972671 * 8972671) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 768 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 768 768 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 768 768 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 768, (gsSchedUQ24_180 768 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 768 w14OuterStages = (runPrimalTours 768 172 W14_EPS_172 10 (runPrimalTours 768 171 W14_EPS_172 3 (runPrimalTours 768 170 W14_EPS_172 11 (runPrimalTours 768 169 W14_EPS_172 1 (runPrimalTours 768 130 W14_EPS_PRE 200 (gsInitList180 768)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 768 w14OuterStages = (runPrimalTours 768 172 44000 10 (runPrimalTours 768 171 44000 3 (runPrimalTours 768 170 44000 11 (runPrimalTours 768 169 44000 1 (runPrimalTours 768 130 1024 200 (gsInitList180 768)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 768, (runPrimalTours 768 169 44000 1 (runPrimalTours 768 130 1024 200 (gsInitList180 768))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h_stage0_le r hr
  have h2 : ∀ r ≤ 768, (runPrimalTours 768 170 44000 11 (runPrimalTours 768 169 44000 1 (runPrimalTours 768 130 1024 200 (gsInitList180 768)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 11 h1 r hr
  have h3 : ∀ r ≤ 768, (runPrimalTours 768 171 44000 3 (runPrimalTours 768 170 44000 11 (runPrimalTours 768 169 44000 1 (runPrimalTours 768 130 1024 200 (gsInitList180 768))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 10 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 768 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 768) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 768) (le_refl 768)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 768) (le_refl 768)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 228148399 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 768 W14_D_FIN W14_EPS_172
            (runCone 768 w14OuterCone (gsSchedUQ24_180 768 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 768 W14_D_FIN W14_EPS_172 (runCone 768 w14OuterCone c172_out) := hmono_n
      _ = 228148399 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((228148399 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((8972671 * 8972671 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
