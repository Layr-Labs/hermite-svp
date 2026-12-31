import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 640` Hermite Multiplier (`gamma = 2914009 / 10000 = 291.400900`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 169x5 -> 170x3 -> 171x3 -> 172x17` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `190411328` (`gamma_exact = 291.400842 <= 291.400900`).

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
def W14_GAMMA_NUM : Nat := 2914009
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 169 5 W14_EPS_172
  , .primal 170 3 W14_EPS_172
  , .primal 171 3 W14_EPS_172
  , .primal 172 17 W14_EPS_172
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
[0, 1614042432, 3223033088, 4826971968, 6425859072, 8019694400, 9608477952, 11192209728, 12770889728, 14344517952,
  15913094400, 17476619072, 19035091968, 20588513088, 22136882432, 23680200000, 25218465792, 26751679808, 28279842048, 29802952512,
  31321011200, 32834018112, 34341973248, 35844876608, 37342728192, 38835528000, 40323276032, 41805972288, 43283616768, 44756209472,
  46223750400, 47686239552, 49143676928, 50596062528, 52043396352, 53485678400, 54922908672, 56355087168, 57782213888, 59204288832,
  60621312000, 62033283392, 63440203008, 64842070848, 66238886912, 67630651200, 69017363712, 70399024448, 71775633408, 73147190592,
  74513696000, 75875149632, 77231551488, 78582901568, 79929199872, 81270446400, 82606641152, 83937784128, 85263875328, 86584914752,
  87900902400, 89211838272, 90517722368, 91818554688, 93114335232, 94405064000, 95690740992, 96971366208, 98246939648, 99517461312,
  100782931200, 102043349312, 103298715648, 104549030208, 105794292992, 107034504000, 108269663232, 109499770688, 110724826368, 111944830272,
  113159782400, 114369682752, 115574531328, 116774328128, 117969073152, 119158766400, 120343407872, 121522997568, 122697535488, 123867021632,
  125031456000, 126190838592, 127345169408, 128494448448, 129638675712, 130777851200, 131911974912, 133041046848, 134165067008, 135284035392,
  136397952000, 137506816832, 138610629888, 139709391168, 140803100672, 141891758400, 142975364352, 144053918528, 145127420928, 146195871552,
  147259270400, 148317617472, 149370912768, 150419156288, 151462348032, 152500488000, 153533576192, 154561612608, 155584597248, 156602530112,
  157615411200, 158623240512, 159626018048, 160623743808, 161616417792, 162604040000, 163586610432, 164564129088, 165536595968, 166504011072,
  167466374400, 168423685952, 169375945728, 170323153728, 171265309952, 172202414400, 173134467072, 174061467968, 174983417088, 175900314432,
  176812160000, 177718953792, 178620695808, 179517386048, 180409024512, 181295611200, 182177146112, 183053629248, 183925060608, 184791440192,
  185652768000, 186509044032, 187360268288, 188206440768, 189047561472, 189883630400, 190714647552, 191540612928, 192361526528, 193177388352,
  193988198400, 194793956672, 195594663168, 196390317888, 197180920832, 197966472000, 198746971392, 199522419008, 200292814848, 201058158912,
  201818451200, 202573691712, 203323880448, 204069017408, 204809102592, 205544136000, 206274117632, 206999047488, 207718925568, 208433751872,
  209143526400, 209848249152, 210547920128, 211242539328, 211932106752, 212616622400, 213296086272, 213970498368, 214639858688, 215304167232,
  215963424000, 216617628992, 217266782208, 217910883648, 218549933312, 219183931200, 219812877312, 220436771648, 221055614208, 221669404992,
  222278144000, 222881831232, 223480466688, 224074050368, 224662582272, 225246062400, 225824490752, 226397867328, 226966192128, 227529465152,
  228087686400, 228640855872, 229188973568, 229732039488, 230270053632, 230803016000, 231330926592, 231853785408, 232371592448, 232884347712,
  233392051200, 233894702912, 234392302848, 234884851008, 235372347392, 235854792000, 236332184832, 236804525888, 237271815168, 237734052672,
  238191238400, 238643372352, 239090454528, 239532484928, 239969463552, 240401390400, 240828265472, 241250088768, 241666860288, 242078580032,
  242485248000, 242886864192, 243283428608, 243674941248, 244061402112, 244442811200, 244819168512, 245190474048, 245556727808, 245917929792,
  246274080000, 246625178432, 246971225088, 247312219968, 247648163072, 247979054400, 248304893952, 248625681728, 248941417728, 249252101952,
  249557734400, 249858315072, 250153843968, 250444321088, 250729746432, 251010120000, 251285441792, 251555711808, 251820930048, 252081096512,
  252336211200, 252586274112, 252831285248, 253071244608, 253306152192, 253536008000, 253760812032, 253980564288, 254195264768, 254404913472,
  254609510400, 254809055552, 255003548928, 255192990528, 255377380352, 255556718400, 255731004672, 255900239168, 256064421888, 256223552832,
  256377632000, 256526659392, 256670635008, 256809558848, 256943430912, 257072251200, 257196019712, 257314736448, 257428401408, 257537014592,
  257640576000, 257739085632, 257832543488, 257920949568, 258004303872, 258082606400, 258155857152, 258224056128, 258287203328, 258345298752,
  258398342400, 258446334272, 258489274368, 258527162688, 258559999232, 258587784000, 258610516992, 258628198208, 258640827648, 258648405312,
  258650931200, 258648405312, 258640827648, 258628198208, 258610516992, 258587784000, 258559999232, 258527162688, 258489274368, 258446334272,
  258398342400, 258345298752, 258287203328, 258224056128, 258155857152, 258082606400, 258004303872, 257920949568, 257832543488, 257739085632,
  257640576000, 257537014592, 257428401408, 257314736448, 257196019712, 257072251200, 256943430912, 256809558848, 256670635008, 256526659392,
  256377632000, 256223552832, 256064421888, 255900239168, 255731004672, 255556718400, 255377380352, 255192990528, 255003548928, 254809055552,
  254609510400, 254404913472, 254195264768, 253980564288, 253760812032, 253536008000, 253306152192, 253071244608, 252831285248, 252586274112,
  252336211200, 252081096512, 251820930048, 251555711808, 251285441792, 251010120000, 250729746432, 250444321088, 250153843968, 249858315072,
  249557734400, 249252101952, 248941417728, 248625681728, 248304893952, 247979054400, 247648163072, 247312219968, 246971225088, 246625178432,
  246274080000, 245917929792, 245556727808, 245190474048, 244819168512, 244442811200, 244061402112, 243674941248, 243283428608, 242886864192,
  242485248000, 242078580032, 241666860288, 241250088768, 240828265472, 240401390400, 239969463552, 239532484928, 239090454528, 238643372352,
  238191238400, 237734052672, 237271815168, 236804525888, 236332184832, 235854792000, 235372347392, 234884851008, 234392302848, 233894702912,
  233392051200, 232884347712, 232371592448, 231853785408, 231330926592, 230803016000, 230270053632, 229732039488, 229188973568, 228640855872,
  228087686400, 227529465152, 226966192128, 226397867328, 225824490752, 225246062400, 224662582272, 224074050368, 223480466688, 222881831232,
  222278144000, 221669404992, 221055614208, 220436771648, 219812877312, 219183931200, 218549933312, 217910883648, 217266782208, 216617628992,
  215963424000, 215304167232, 214639858688, 213970498368, 213296086272, 212616622400, 211932106752, 211242539328, 210547920128, 209848249152,
  209143526400, 208433751872, 207718925568, 206999047488, 206274117632, 205544136000, 204809102592, 204069017408, 203323880448, 202573691712,
  201818451200, 201058158912, 200292814848, 199522419008, 198746971392, 197966472000, 197180920832, 196390317888, 195594663168, 194793956672,
  193988198400, 193177388352, 192361526528, 191540612928, 190714647552, 189883630400, 189047561472, 188206440768, 187360268288, 186509044032,
  185652768000, 184791440192, 183925060608, 183053629248, 182177146112, 181295611200, 180409024512, 179517386048, 178620695808, 177718953792,
  176812160000, 175900314432, 174983417088, 174061467968, 173134467072, 172202414400, 171265309952, 170323153728, 169375945728, 168423685952,
  167466374400, 166504011072, 165536595968, 164564129088, 163586610432, 162604040000, 161616417792, 160623743808, 159626018048, 158623240512,
  157615411200, 156602530112, 155584597248, 154561612608, 153533576192, 152500488000, 151462348032, 150419156288, 149370912768, 148317617472,
  147259270400, 146195871552, 145127420928, 144053918528, 142975364352, 141891758400, 140803100672, 139709391168, 138610629888, 137506816832,
  136397952000, 135284035392, 134165067008, 133041046848, 131911974912, 130777851200, 129638675712, 128494448448, 127345169408, 126190838592,
  125031456000, 123867021632, 122697535488, 121522997568, 120343407872, 119158766400, 117969073152, 116774328128, 115574531328, 114369682752,
  113159782400, 111944830272, 110724826368, 109499770688, 108269663232, 107034504000, 105794292992, 104549030208, 103298715648, 102043349312,
  100782931200, 99517461312, 98246939648, 96971366208, 95690740992, 94405064000, 93114335232, 91818554688, 90517722368, 89211838272,
  87900902400, 86584914752, 85263875328, 83937784128, 82606641152, 81270446400, 79929199872, 78582901568, 77231551488, 75875149632,
  74513696000, 73147190592, 71775633408, 70399024448, 69017363712, 67630651200, 66238886912, 64842070848, 63440203008, 62033283392,
  60621312000, 59204288832, 57782213888, 56355087168, 54922908672, 53485678400, 52043396352, 50596062528, 49143676928, 47686239552,
  46223750400, 44756209472, 43283616768, 41805972288, 40323276032, 38835528000, 37342728192, 35844876608, 34341973248, 32834018112,
  31321011200, 29802952512, 28279842048, 26751679808, 25218465792, 23680200000, 22136882432, 20588513088, 19035091968, 17476619072,
  15913094400, 14344517952, 12770889728, 11192209728, 9608477952, 8019694400, 6425859072, 4826971968, 3223033088, 1614042432,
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
[0, 230773655, 460827842, 690162561, 918777811, 1146673592, 1373849904, 1600306745, 1826044115, 2051062013,
  2275360437, 2498939386, 2721798858, 2943938851, 3165359364, 3386060395, 3606041941, 3825304000, 4043846570, 4261669648,
  4478773231, 4695157317, 4910821903, 5125766986, 5339992563, 5553498631, 5766285186, 5978352226, 6189699747, 6400327746,
  6610236220, 6819425165, 7027894578, 7235644456, 7442674796, 7648985594, 7854576847, 8059448552, 8263600706, 8467033306,
  8669746349, 8871739833, 9073013754, 9273568110, 9473402899, 9672518119, 9870913767, 10068589841, 10265546340, 10461783262,
  10657300605, 10852098369, 11046176552, 11239535153, 11432174172, 11624093609, 11815293463, 12005773735, 12195534425, 12384575534,
  12572897062, 12760499011, 12947381383, 13133544178, 13318987399, 13503711049, 13687715129, 13870999643, 14053564594, 14235409985,
  14416535820, 14596942102, 14776628836, 14955596027, 15133843679, 15311371797, 15488180387, 15664269454, 15839639004, 16014289042,
  16188219576, 16361430611, 16533922155, 16705694214, 16876746796, 17047079907, 17216693555, 17385587748, 17553762493, 17721217799,
  17887953673, 18053970123, 18219267157, 18383844784, 18547703011, 18710841846, 18873261298, 19034961374, 19195942083, 19356203432,
  19515745428, 19674568079, 19832671393, 19990055376, 20146720034, 20302665374, 20457891402, 20612398123, 20766185542, 20919253663,
  21071602490, 21223232026, 21374142274, 21524333236, 21673804912, 21822557302, 21970590405, 22117904219, 22264498741, 22410373966,
  22555529889, 22699966502, 22843683797, 22986681764, 23128960390, 23270519662, 23411359565, 23551480082, 23690881196, 23829562888,
  23967525139, 24104767929, 24241291236, 24377095039, 24512179317, 24646544047, 24780189206, 24913114773, 25045320724, 25176807038,
  25307573692, 25437620664, 25566947933, 25695555478, 25823443278, 25950611313, 26077059564, 26202788012, 26327796639, 26452085429,
  26575654365, 26698503432, 26820632616, 26942041905, 27062731286, 27182700749, 27301950284, 27420479883, 27538289539, 27655379246,
  27771749000, 27887398798, 28002328638, 28116538520, 28230028445, 28342798415, 28454848434, 28566178509, 28676788646, 28786678854,
  28895849143, 29004299524, 29112030011, 29219040619, 29325331363, 29430902262, 29535753334, 29639884600, 29743296082, 29845987803,
  29947959788, 30049212062, 30149744653, 30249557588, 30348650898, 30447024612, 30544678763, 30641613383, 30737828505, 30833324164,
  30928100396, 31022157236, 31115494721, 31208112889, 31300011778, 31391191426, 31481651873, 31571393158, 31660415320, 31748718399,
  31836302436, 31923167470, 32009313541, 32094740688, 32179448951, 32263438369, 32346708980, 32429260822, 32511093932, 32592208347,
  32672604101, 32752281229, 32831239764, 32909479737, 32987001178, 33063804115, 33139888575, 33215254583, 33289902161, 33363831329,
  33437042105, 33509534504, 33581308538, 33652364216, 33722701544, 33792320525, 33861221157, 33929403436, 33996867353, 34063612895,
  34129640043, 34194948776, 34259539065, 34323410877, 34386564174, 34448998910, 34510715035, 34571712491, 34631991213, 34691551129,
  34750392159, 34808514214, 34865917198, 34922601004, 34978565516, 35033810608, 35088336143, 35142141972, 35195227933, 35247593852,
  35299239541, 35350164795, 35400369394, 35449853099, 35498615691, 35546656967, 35593976743, 35640574850, 35686451136, 35731605464,
  35776037718, 35819747793, 35862735598, 35905001057, 35946544108, 35987364702, 36027462804, 36066838392, 36105491456, 36143421998,
  36180630031, 36217115581, 36252878683, 36287919385, 36322237743, 36355833823, 36388707701, 36420859463, 36452289202, 36482997020,
  36512983027, 36542247340, 36570790084, 36598611391, 36625711400, 36652090254, 36677748105, 36702685108, 36726901425, 36750397220,
  36773172664, 36795227932, 36816563201, 36837178653, 36857074477, 36876250876, 36894708052, 36912446211, 36929465558, 36945766299,
  36961348640, 36976212788, 36990358947, 37003787327, 37016498136, 37028491580, 37039767862, 37050327183, 37060169741, 37069295731,
  37077705344, 37085398767, 37092376183, 37098637770, 37104183702, 37109014147, 37113129267, 37116529218, 37119214151, 37121184211,
  37122439537, 37122980260, 37122806503, 37121918379, 37120315992, 37117999438, 37114968802, 37111224157, 37106765567, 37101593083,
  37095706746, 37089106582, 37081792607, 37073764820, 37065023210, 37055567752, 37045398402, 37034515103, 37022917781, 37010606343,
  36997580682, 36983840669, 36969386160, 36954216988, 36938332967, 36921733890, 36904419529, 36886389631, 36867643921, 36848182099,
  36828003839, 36807108789, 36785496570, 36763166773, 36740118960, 36716352664, 36691867384, 36666662587, 36640737703, 36614092126,
  36586725211, 36558636273, 36529824586, 36500289379, 36470029834, 36439045086, 36407334218, 36374896259, 36341730181, 36307834895,
  36273209246, 36237852013, 36201761899, 36164937530, 36127377447, 36089080098, 36050043832, 36010266889, 35969747386, 35928483307,
  35886472482, 35843712567, 35800201008, 35755939927, 35710931492, 35665177751, 35618680591, 35571441944, 35523463706, 35474748456,
  35425297412, 35375112401, 35324195212, 35272547597, 35220171271, 35167067912, 35113239159, 35058686615, 35003411800, 34947416241,
  34890701429, 34833268817, 34775119819, 34716255812, 34656678086, 34596387943, 34535386645, 34473675417, 34411255444, 34348127822,
  34284293661, 34219754029, 34154509956, 34088562432, 34021912408, 33954560794, 33886508461, 33817756185, 33748304756, 33678154923,
  33607307393, 33535762832, 33463521864, 33390585746, 33316956251, 33242633743, 33167618658, 33091911273, 33015511820, 32938420604,
  32860637766, 32782163401, 32702998289, 32623142426, 32542595760, 32461358191, 32379429571, 32296809702, 32213498336, 32129495307,
  32044800264, 31959412803, 31873332468, 31786558888, 31699091496, 31610929670, 31522072876, 31432520376, 31342271816, 31251326484,
  31159683457, 31067341749, 30974300312, 30880558030, 30786113884, 30690966623, 30595114928, 30498557408, 30401292600, 30303319138,
  30204635405, 30105239707, 30005130267, 29904305491, 29802763571, 29700502211, 29597519445, 29493813118, 29389380806, 29284220302,
  29178328955, 29071704405, 28964343739, 28856244228, 28747402945, 28637816823, 28527482698, 28416397242, 28304556958, 28191958230,
  28078597287, 27964470201, 27849572889, 27733901053, 27617450395, 27500216226, 27382193648, 27263377543, 27143762556, 27023343080,
  26902113246, 26780066894, 26657197562, 26533498459, 26408962527, 26283582209, 26157349532, 26030256068, 25902292888, 25773450511,
  25643718849, 25513087134, 25381543867, 25249076632, 25115672021, 24981315484, 24845991125, 24709681457, 24572367039, 24434026026,
  24294633509, 24154159790, 24013210423, 23871793330, 23729895132, 23587496844, 23444606409, 23301220945, 23157431148, 23013062717,
  22868195939, 22722827801, 22576955251, 22430575193, 22283684490, 22136279959, 21988358375, 21839910562, 21690939108, 21541440644,
  21391411754, 21240848970, 21089748772, 20938101399, 20785909423, 20633169162, 20479876892, 20326028803, 20171614574, 20016636764,
  19861091409, 19704974453, 19548281788, 19391009239, 19233152563, 19074707443, 18915662565, 18756020403, 18595776418, 18434925991,
  18273464422, 18111386930, 17948776421, 17785701273, 17621980148, 17457622658, 17292608524, 17126932245, 16960603609, 16793601528,
  16625920209, 16457648768, 16288686013, 16119025763, 15948661742, 15777587512, 15605796518, 15433282082, 15260054502, 15086089616,
  14911380302, 14735919244, 14559716996, 14382747879, 14205004103, 14026496376, 13847197760, 13667157447, 13486328579, 13304682901,
  13122211407, 12938904819, 12754753641, 12569768983, 12383919934, 12197196212, 12009587277, 11821082248, 11631692437, 11441383829,
  11250144569, 11057962468, 10864859268, 10670805819, 10475736738, 10279692573, 10082646852, 9884562460, 9685465256, 9485295080,
  9284087356, 9081767689, 8878357279, 8673827335, 8468157035, 8261330468, 8053323361, 7844110237, 7633672198, 7421985610,
  7209025974, 6994769565, 6779184072, 6562265459, 6343958395, 6124231051, 5903049868, 5680379113, 5456180592, 5230414524,
  5003037354, 4774003657, 4543264094, 4310777219, 4076471168, 3840284142, 3602149114, 3361992561, 3119733794, 2875284387,
  2628545780, 2379412411, 2127753187, 1873427142, 1616272173, 1356098696, 1092684189, 825756992, 554985326, 279948726,
  0]

private def eVec130 : List Nat :=
[0, 6721802, 13429149, 20121903, 26799928, 33463087, 40111245, 46744267, 53362018, 59964365,
  66551176, 73122317, 79677657, 86217066, 92740413, 99247568, 105738403, 112212790, 118670600, 125111708,
  131535986, 137943310, 144333555, 150706596, 157062311, 163400576, 169721270, 176024272, 182309460, 188576715,
  194825917, 201056949, 207269693, 213464031, 219639847, 225797026, 231935452, 238055012, 244155592, 250237079,
  256299361, 262342328, 268365868, 274369871, 280354229, 286318834, 292263576, 298188350, 304093050, 309977570,
  315841805, 321685651, 327509005, 333311765, 339093828, 344855095, 350595464, 356314836, 362013112, 367690194,
  373345986, 378980390, 384593310, 390184653, 395754322, 401302226, 406828270, 412332363, 417814414, 423274333,
  428712028, 434127412, 439520396, 444890893, 450238816, 455564078, 460866595, 466146282, 471403056, 476636832,
  481847530, 487035068, 492199365, 497340340, 502457916, 507552013, 512622553, 517669460, 522692658, 527692071,
  532667625, 537619244, 542546858, 547450392, 552329775, 557184937, 562015807, 566822316, 571604395, 576361977,
  581094993, 585803379, 590487067, 595145993, 599780094, 604389305, 608973564, 613532808, 618066978, 622576012,
  627059851, 631518435, 635951706, 640359608, 644742083, 649099075, 653430529, 657736390, 662016605, 666271120,
  670499883, 674702843, 678879948, 683031149, 687156396, 691255639, 695328832, 699375927, 703396877, 707391637,
  711360162, 715302406, 719218328, 723107883, 726971030, 730807728, 734617936, 738401615, 742158725, 745889227,
  749593086, 753270263, 756920724, 760544432, 764141354, 767711456, 771254704, 774771068, 778260515, 781723015,
  785158538, 788567056, 791948539, 795302961, 798630295, 801930515, 805203596, 808449513, 811668243, 814859763,
  818024051, 821161086, 824270846, 827353312, 830408466, 833436289, 836436763, 839409871, 842355598, 845273928,
  848164847, 851028341, 853864397, 856673003, 859454147, 862207818, 864934006, 867632702, 870303898, 872947585,
  875563756, 878152405, 880713526, 883247114, 885753165, 888231674, 890682641, 893106061, 895501934, 897870259,
  900211036, 902524265, 904809948, 907068086, 909298683, 911501741, 913677266, 915825260, 917945730, 920038682,
  922104122, 924142058, 926152498, 928135450, 930090923, 932018928, 933919474, 935792574, 937638239, 939456481,
  941247314, 943010750, 944746805, 946455493, 948136829, 949790831, 951417514, 953016895, 954588993, 956133826,
  957651412, 959141773, 960604927, 962040895, 963449699, 964831361, 966185903, 967513347, 968813718, 970087039,
  971333335, 972552631, 973744953, 974910327, 976048779, 977160337, 978245029, 979302881, 980333925, 981338187,
  982315699, 983266490, 984190591, 985088033, 985958848, 986803067, 987620724, 988411852, 989176483, 989914652,
  990626393, 991311741, 991970732, 992603400, 993209783, 993789918, 994343844, 994871601, 995373230, 995848771,
  996298267, 996721761, 997119298, 997490923, 997836681, 998156619, 998450785, 998719228, 998961995, 999179137,
  999370705, 999536750, 999677324, 999792480, 999882271, 999946751, 999985976, 1000000000, 999988880, 999952673,
  999891436, 999805227, 999694104, 999558127, 999397356, 999211850, 999001670, 998766878, 998507535, 998223705,
  997915449, 997582831, 997225914, 996844764, 996439445, 996010021, 995556559, 995079125, 994577784, 994052603,
  993503651, 992930994, 992334700, 991714837, 991071475, 990404681, 989714526, 989001079, 988264410, 987504589,
  986721687, 985915774, 985086922, 984235201, 983360685, 982463443, 981543549, 980601074, 979636092, 978648675,
  977638897, 976606829, 975552547, 974476122, 973377630, 972257144, 971114738, 969950486, 968764463, 967556744,
  966327403, 965076514, 963804154, 962510397, 961195318, 959858993, 958501497, 957122906, 955723294, 954302739,
  952861315, 951399099, 949916166, 948412593, 946888455, 945343829, 943778790, 942193416, 940587781, 938961963,
  937316038, 935650081, 933964170, 932258380, 930532788, 928787470, 927022503, 925237963, 923433926, 921610468,
  919767666, 917905596, 916024334, 914123956, 912204539, 910266159, 908308891, 906332812, 904337998, 902324525,
  900292467, 898241902, 896172905, 894085552, 891979918, 889856078, 887714108, 885554084, 883376081, 881180174,
  878966437, 876734946, 874485776, 872219063, 869934942, 867633546, 865315009, 862979462, 860627036, 858257862,
  855872067, 853469780, 851051127, 848616235, 846165229, 843698232, 841215367, 838716757, 836202522, 833672783,
  831127658, 828567268, 825991728, 823401155, 820795665, 818175373, 815540393, 812890837, 810226817, 807548446,
  804855833, 802149088, 799428319, 796693635, 793945143, 791182948, 788407156, 785617872, 782815199, 779999241,
  777170100, 774327876, 771472672, 768604586, 765723717, 762830165, 759924026, 757005397, 754074375, 751131055,
  748175531, 745207898, 742228248, 739236673, 736233267, 733218119, 730191319, 727152959, 724103126, 721041908,
  717969394, 714885670, 711790822, 708684937, 705568098, 702440390, 699301898, 696152702, 692992887, 689822534,
  686641724, 683450536, 680249052, 677037350, 673815509, 670583607, 667341721, 664089928, 660828304, 657556925,
  654275866, 650985202, 647685006, 644375351, 641056311, 637727957, 634390361, 631043595, 627687729, 624322832,
  620948975, 617566225, 614174653, 610774325, 607365309, 603947671, 600521479, 597086797, 593643691, 590192226,
  586732467, 583264476, 579788318, 576304055, 572811749, 569311463, 565803257, 562287193, 558763331, 555231732,
  551692454, 548145556, 544591098, 541029138, 537459732, 533882939, 530298815, 526707417, 523108800, 519503021,
  515890134, 512270194, 508643254, 505009370, 501368595, 497720980, 494066580, 490405446, 486737630, 483063183,
  479382157, 475694602, 472007047, 468319492, 464631937, 460944382, 457256827, 453569272, 449881717, 446194162,
  442506607, 438819052, 435131497, 431443942, 427756387, 424068832, 420381277, 416693722, 413006167, 409318612,
  405631057, 401943502, 398255947, 394568392, 390880837, 387193282, 383505727, 379818172, 376130617, 372443062,
  368755507, 365067952, 361380397, 357692842, 354005287, 350317732, 346630177, 342942622, 339255067, 335567512,
  331879957, 328192402, 324504847, 320817292, 317129737, 313442182, 309754627, 306067072, 302379517, 298691962,
  295004407, 291316852, 287629297, 283941742, 280254187, 276566632, 272879077, 269191522, 265503967, 261816412,
  258128857, 254441302, 250753747, 247066192, 243378637, 239691082, 236003527, 232315972, 228628417, 224940862,
  221253307, 217565752, 213878197, 210190642, 206503087, 202815532, 199127977, 195440422, 191752867, 188065312,
  184377757, 180690202, 177002647, 173315092, 169627537, 165939982, 162252427, 158564872, 154877317, 151189762,
  147502207, 143814652, 140127097, 136439542, 132751987, 129064432, 125376877, 121689322, 118001767, 114314212,
  110626657, 106939102, 103251547, 99563992, 95876437, 92188882, 88501327, 84813772, 81126217, 77438662,
  73751107, 70063552, 66375997, 62688442, 59000887, 55313332, 51625777, 47938222, 44250667, 40563112,
  36875557, 33188002, 29500447, 25812892, 22125336, 18437780, 14750224, 11062668, 7375112, 3687556,
  0]

private def u130 : List Nat :=
[0, 230773656, 460827843, 690162562, 918777812, 1146673593, 1373849905, 1600306746, 1826044116, 2051062014,
  2275360438, 2498939387, 2721798859, 2943938852, 3165359365, 3386060396, 3606041942, 3825304001, 4043846571, 4261669649,
  4478773232, 4695157318, 4910821905, 5125766988, 5339992565, 5553498633, 5766285188, 5978352228, 6189699749, 6400327748,
  6610236222, 6819425167, 7027894580, 7235644458, 7442674798, 7648985596, 7854576849, 8059448554, 8263600708, 8467033308,
  8669746351, 8871739835, 9073013756, 9273568112, 9473402901, 9672518122, 9870913770, 10068589844, 10265546343, 10461783265,
  10657300608, 10852098372, 11046176555, 11239535156, 11432174175, 11624093612, 11815293466, 12005773738, 12195534428, 12384575537,
  12572897065, 12760499014, 12947381386, 13133544181, 13318987402, 13503711052, 13687715132, 13870999646, 14053564597, 14235409988,
  14416535824, 14596942106, 14776628840, 14955596031, 15133843683, 15311371801, 15488180391, 15664269458, 15839639008, 16014289046,
  16188219580, 16361430615, 16533922159, 16705694218, 16876746800, 17047079911, 17216693559, 17385587752, 17553762497, 17721217803,
  17887953677, 18053970127, 18219267161, 18383844788, 18547703015, 18710841850, 18873261302, 19034961378, 19195942088, 19356203437,
  19515745433, 19674568084, 19832671398, 19990055381, 20146720039, 20302665379, 20457891407, 20612398128, 20766185547, 20919253668,
  21071602495, 21223232031, 21374142279, 21524333241, 21673804917, 21822557307, 21970590410, 22117904224, 22264498746, 22410373971,
  22555529894, 22699966507, 22843683802, 22986681769, 23128960395, 23270519667, 23411359570, 23551480087, 23690881201, 23829562893,
  23967525144, 24104767935, 24241291242, 24377095045, 24512179323, 24646544053, 24780189212, 24913114779, 25045320730, 25176807044,
  25307573698, 25437620670, 25566947939, 25695555484, 25823443284, 25950611319, 26077059570, 26202788018, 26327796645, 26452085435,
  26575654371, 26698503438, 26820632622, 26942041911, 27062731292, 27182700755, 27301950290, 27420479889, 27538289545, 27655379252,
  27771749006, 27887398804, 28002328644, 28116538526, 28230028451, 28342798421, 28454848440, 28566178515, 28676788652, 28786678860,
  28895849149, 29004299530, 29112030017, 29219040625, 29325331370, 29430902269, 29535753341, 29639884607, 29743296089, 29845987810,
  29947959795, 30049212069, 30149744660, 30249557595, 30348650905, 30447024619, 30544678770, 30641613390, 30737828512, 30833324171,
  30928100403, 31022157243, 31115494728, 31208112896, 31300011785, 31391191433, 31481651880, 31571393165, 31660415327, 31748718406,
  31836302443, 31923167477, 32009313548, 32094740695, 32179448958, 32263438376, 32346708987, 32429260829, 32511093939, 32592208354,
  32672604108, 32752281236, 32831239771, 32909479744, 32987001185, 33063804122, 33139888582, 33215254590, 33289902168, 33363831336,
  33437042112, 33509534511, 33581308545, 33652364223, 33722701551, 33792320532, 33861221164, 33929403443, 33996867360, 34063612902,
  34129640050, 34194948783, 34259539072, 34323410884, 34386564181, 34448998917, 34510715042, 34571712498, 34631991220, 34691551136,
  34750392166, 34808514221, 34865917205, 34922601011, 34978565523, 35033810615, 35088336150, 35142141979, 35195227940, 35247593859,
  35299239548, 35350164802, 35400369401, 35449853106, 35498615698, 35546656974, 35593976750, 35640574857, 35686451143, 35731605471,
  35776037725, 35819747800, 35862735605, 35905001064, 35946544115, 35987364709, 36027462811, 36066838399, 36105491463, 36143422005,
  36180630038, 36217115588, 36252878690, 36287919392, 36322237750, 36355833830, 36388707708, 36420859470, 36452289209, 36482997027,
  36512983034, 36542247347, 36570790091, 36598611398, 36625711407, 36652090261, 36677748112, 36702685115, 36726901432, 36750397227,
  36773172671, 36795227939, 36816563208, 36837178660, 36857074484, 36876250883, 36894708059, 36912446218, 36929465565, 36945766306,
  36961348647, 36976212795, 36990358954, 37003787334, 37016498143, 37028491587, 37039767869, 37050327190, 37060169748, 37069295738,
  37077705351, 37085398774, 37092376190, 37098637777, 37104183709, 37109014154, 37113129274, 37116529225, 37119214158, 37121184218,
  37122439544, 37122980267, 37122806510, 37121918386, 37120315999, 37117999445, 37114968809, 37111224164, 37106765574, 37101593090,
  37095706753, 37089106589, 37081792614, 37073764827, 37065023217, 37055567759, 37045398409, 37034515110, 37022917788, 37010606350,
  36997580689, 36983840676, 36969386167, 36954216995, 36938332974, 36921733897, 36904419536, 36886389638, 36867643928, 36848182106,
  36828003846, 36807108796, 36785496577, 36763166780, 36740118967, 36716352671, 36691867391, 36666662594, 36640737710, 36614092133,
  36586725218, 36558636280, 36529824593, 36500289386, 36470029841, 36439045093, 36407334225, 36374896266, 36341730188, 36307834902,
  36273209253, 36237852020, 36201761906, 36164937537, 36127377454, 36089080105, 36050043839, 36010266896, 35969747393, 35928483314,
  35886472489, 35843712574, 35800201015, 35755939934, 35710931499, 35665177758, 35618680598, 35571441951, 35523463713, 35474748463,
  35425297418, 35375112407, 35324195218, 35272547603, 35220171277, 35167067918, 35113239165, 35058686621, 35003411806, 34947416247,
  34890701435, 34833268823, 34775119825, 34716255818, 34656678092, 34596387949, 34535386651, 34473675423, 34411255450, 34348127828,
  34284293667, 34219754035, 34154509962, 34088562438, 34021912414, 33954560800, 33886508467, 33817756191, 33748304762, 33678154929,
  33607307399, 33535762838, 33463521870, 33390585752, 33316956257, 33242633749, 33167618664, 33091911279, 33015511826, 32938420610,
  32860637772, 32782163407, 32702998295, 32623142432, 32542595766, 32461358197, 32379429577, 32296809708, 32213498342, 32129495313,
  32044800270, 31959412809, 31873332473, 31786558893, 31699091501, 31610929675, 31522072881, 31432520381, 31342271821, 31251326489,
  31159683462, 31067341754, 30974300317, 30880558035, 30786113889, 30690966628, 30595114933, 30498557413, 30401292605, 30303319143,
  30204635410, 30105239712, 30005130272, 29904305496, 29802763576, 29700502216, 29597519450, 29493813123, 29389380811, 29284220307,
  29178328960, 29071704410, 28964343744, 28856244233, 28747402950, 28637816828, 28527482703, 28416397247, 28304556963, 28191958235,
  28078597292, 27964470206, 27849572894, 27733901058, 27617450400, 27500216230, 27382193652, 27263377547, 27143762560, 27023343084,
  26902113250, 26780066898, 26657197566, 26533498463, 26408962531, 26283582213, 26157349536, 26030256072, 25902292892, 25773450515,
  25643718853, 25513087138, 25381543871, 25249076636, 25115672025, 24981315488, 24845991129, 24709681461, 24572367043, 24434026030,
  24294633513, 24154159794, 24013210427, 23871793334, 23729895136, 23587496848, 23444606413, 23301220949, 23157431152, 23013062721,
  22868195943, 22722827805, 22576955255, 22430575197, 22283684493, 22136279962, 21988358378, 21839910565, 21690939111, 21541440647,
  21391411757, 21240848973, 21089748775, 20938101402, 20785909426, 20633169165, 20479876895, 20326028806, 20171614577, 20016636767,
  19861091412, 19704974456, 19548281791, 19391009242, 19233152566, 19074707446, 18915662568, 18756020406, 18595776421, 18434925994,
  18273464425, 18111386933, 17948776424, 17785701276, 17621980151, 17457622661, 17292608527, 17126932248, 16960603612, 16793601531,
  16625920212, 16457648771, 16288686016, 16119025765, 15948661744, 15777587514, 15605796520, 15433282084, 15260054504, 15086089618,
  14911380304, 14735919246, 14559716998, 14382747881, 14205004105, 14026496378, 13847197762, 13667157449, 13486328581, 13304682903,
  13122211409, 12938904821, 12754753643, 12569768985, 12383919936, 12197196214, 12009587279, 11821082250, 11631692439, 11441383831,
  11250144571, 11057962470, 10864859270, 10670805821, 10475736740, 10279692575, 10082646854, 9884562462, 9685465258, 9485295082,
  9284087358, 9081767691, 8878357280, 8673827336, 8468157036, 8261330469, 8053323362, 7844110238, 7633672199, 7421985611,
  7209025975, 6994769566, 6779184073, 6562265460, 6343958396, 6124231052, 5903049869, 5680379114, 5456180593, 5230414525,
  5003037355, 4774003658, 4543264095, 4310777220, 4076471169, 3840284143, 3602149115, 3361992562, 3119733795, 2875284388,
  2628545781, 2379412412, 2127753188, 1873427143, 1616272174, 1356098697, 1092684190, 825756993, 554985327, 279948727,
  0]

private def c169_out : List Nat :=
[0, 201469590, 402315664, 602538053, 802136591, 1001111112, 1199461452, 1397187450, 1594288945, 1790765778,
  1986617792, 2181844832, 2376446744, 2570423376, 2763774577, 2956500200, 3148600097, 3340074123, 3530922136, 3721143994,
  3910739557, 4099708687, 4288051248, 4475767106, 4662856129, 4849318186, 5035153148, 5220360889, 5404941283, 5588894206,
  5772219537, 5954917157, 6136986947, 6318428791, 6499242575, 6679428186, 6858985514, 7037914449, 7216214884, 7393886713,
  7570929833, 7747344142, 7923129539, 8098285926, 8272813205, 8446711282, 8619980062, 8792619454, 8964629367, 9136009713,
  9306760404, 9476881355, 9646372482, 9815233703, 9983464937, 10151066104, 10318037127, 10484377930, 10650088437, 10815168575,
  10979618272, 11143437457, 11306626061, 11469184015, 11631111252, 11792407707, 11953073315, 12113108012, 12272511736, 12431284426,
  12589426021, 12746936462, 12903815691, 13060063650, 13215680282, 13370665531, 13525019342, 13678741661, 13831832433, 13984291606,
  14136119127, 14287314943, 14437879003, 14587811255, 14737111649, 14885780133, 15033816657, 15181221171, 15327993624, 15474133966,
  15619642147, 15764518116, 15908761822, 16052373214, 16195352242, 16337698853, 16479412995, 16620494616, 16760943662, 16900760079,
  17039943812, 17178494805, 17316413001, 17453698343, 17590350771, 17726370225, 17861756643, 17996509961, 18130630115, 18264117038,
  18396970661, 18529190914, 18660777725, 18791731018, 18922050717, 19051736741, 19180789009, 19309207435, 19436991931, 19564142405,
  19690658763, 19816540907, 19941788735, 20066402141, 20190381015, 20313725243, 20436434706, 20558509280, 20679948835, 20800753237,
  20920922345, 21040456013, 21159354087, 21277616406, 21395242802, 21512233098, 21628587109, 21744304660, 21859385589, 21973829748,
  22087636999, 22200807213, 22313340272, 22425236067, 22536494498, 22647115476, 22757098919, 22866444754, 22975152919, 23083223358,
  23190656024, 23297450880, 23403607894, 23509127044, 23614008315, 23718251700, 23821857199, 23924824819, 24027154574, 24128846484,
  24229900578, 24330316891, 24430095465, 24529236348, 24627739594, 24725605262, 24822833419, 24919424135, 25015377487, 25110693557,
  25205372431, 25299414202, 25392818966, 25485586824, 25577717882, 25669212251, 25760070045, 25850291383, 25939876389, 26028825189,
  26117137913, 26204814694, 26291855672, 26378260988, 26464030785, 26549165209, 26633664410, 26717528540, 26800757753, 26883352206,
  26965312058, 27046637470, 27127328606, 27207385630, 27286808708, 27365598009, 27443753702, 27521275958, 27598164948, 27674420844,
  27750043820, 27825034050, 27899391707, 27973116967, 28046210004, 28118670993, 28190500108, 28261697524, 28332263414, 28402197953,
  28471501312, 28540173663, 28608215177, 28675626023, 28742406370, 28808556384, 28874076232, 28938966087, 29003226118, 29066856492,
  29129857372, 29192228920, 29253971294, 29315084649, 29375569136, 29435424905, 29494652104, 29553250875, 29611221356, 29668563680,
  29725277977, 29781364371, 29836822982, 29891653924, 29945857306, 29999433231, 30052381797, 30104703096, 30156397214, 30207464231,
  30257904220, 30307717250, 30356903382, 30405462670, 30453395162, 30500700896, 30547379903, 30593432206, 30638857820, 30683656750,
  30727828993, 30771374536, 30814293357, 30856585424, 30898250695, 30939289118, 30979700630, 31019485158, 31058642616, 31097172907,
  31135075922, 31172351539, 31208999624, 31245020028, 31280412591, 31315177136, 31349313474, 31382821399, 31415700690, 31447951111,
  31479572408, 31510564311, 31540926532, 31570658764, 31599760682, 31628231941, 31656072175, 31683280999, 31709858005, 31735802763,
  31761114818, 31785793691, 31809838877, 31833249844, 31856026033, 31878166855, 31899671691, 31920539890, 31940770766, 31960363599,
  31979317631, 31997632065, 32015306061, 32032338735, 32048729156, 32064476342, 32079579256, 32094036804, 32107847826, 32121011094,
  32133525303, 32145389062, 32156600885, 32167159176, 32177062206, 32186311547, 32194909116, 32202856980, 32210156635, 32216809558,
  32222817180, 32228180939, 32232902253, 32236982521, 32240423122, 32243225389, 32245390663, 32246920264, 32247815493, 32248077632,
  32247707916, 32246707534, 32245077709, 32242819700, 32239934636, 32236423598, 32232287759, 32227528245, 32222146189, 32216142847,
  32209519255, 32202276401, 32194415282, 32185936933, 32176842310, 32167132350, 32156807969, 32145870063, 32134319508, 32122157190,
  32109383975, 32096000678, 32082008092, 32067407023, 32052198254, 32036382611, 32019960837, 32002933557, 31985301440, 31967065134,
  31948225819, 31928783638, 31908739206, 31888093119, 31866845949, 31844998249, 31822550548, 31799503354, 31775857152, 31751612371,
  31726769452, 31701328813, 31675290851, 31648655938, 31621424424, 31593596600, 31565172769, 31536153211, 31506538182, 31476327915,
  31445522579, 31414122358, 31382127411, 31349537873, 31316353853, 31282575434, 31248202675, 31213235608, 31177674198, 31141518425,
  31104768242, 31067423575, 31029484322, 30990950355, 30951822036, 30912100129, 30871784322, 30830874360, 30789369871, 30747270451,
  30704575758, 30661285326, 30617398658, 30572915786, 30527836145, 30482159135, 30435884124, 30389010444, 30341537393, 30293464234,
  30244790294, 30195514762, 30145636789, 30095155487, 30044070038, 29992379475, 29940082791, 29887179048, 29833667154, 29779546316,
  29724815466, 29669473377, 29613518775, 29556950338, 29499766697, 29441966556, 29383548443, 29324510835, 29264852156, 29204570773,
  29143665130, 29082133480, 29019974015, 28957184867, 28893764305, 28829710438, 28765020998, 28699693970, 28633727195, 28567118307,
  28499865107, 28431965052, 28363415824, 28294214678, 28224359011, 28153846065, 28082672975, 28010836798, 27938334465, 27865162774,
  27791318430, 27716798017, 27641597995, 27565714703, 27489144311, 27411882988, 27333926596, 27255270835, 27175911231, 27095843123,
  27015061653, 26933561754, 26851338133, 26768385257, 26684697334, 26600268361, 26515091942, 26429161355, 26342469519, 26255008958,
  26166771762, 26077749543, 25987933378, 25897313769, 25805880495, 25713622560, 25620528068, 25526584065, 25431776350, 25336089184,
  25239504938, 25142003557, 25043560894, 24944728690, 24845566784, 24746102421, 24646241181, 24545981261, 24445316572, 24344249540,
  24242778305, 24140900986, 24038615684, 23935916090, 23832804656, 23729279422, 23625338405, 23520979604, 23416196474, 23310982384,
  23205344378, 23099289582, 22992797384, 22885860926, 22778496756, 22670697981, 22562467141, 22453825926, 22344738560, 22235197899,
  22125206434, 22014771594, 21903881173, 21792532741, 21680723829, 21568451961, 21455714616, 21342514348, 21228848609, 21114709645,
  21000094800, 20885006662, 20769442542, 20653410361, 20536896736, 20419882681, 20302376134, 20184374212, 20065967607, 19946982016,
  19827497722, 19707511711, 19587020926, 19466022270, 19344512601, 19222488734, 19099947440, 18976879540, 18853287618, 18729168303,
  18604518175, 18479333762, 18353611541, 18227341747, 18100526948, 17973163459, 17845247551, 17716775412, 17587736715, 17458134016,
  17327963346, 17197220646, 17065901803, 16934002637, 16801518901, 16668446274, 16534773436, 16400502856, 16265629991, 16130150218,
  15994058830, 15857351042, 15720109754, 15582403339, 15444050452, 15305060700, 15165413799, 15025104242, 14884141810, 14742505409,
  14600189239, 14457282410, 14313683723, 14169386990, 14024385928, 13878674092, 13732244919, 13585091723, 13437224795, 13288619963,
  13139270098, 12989167875, 12838323840, 12686712303, 12534325466, 12381174026, 12227231036, 12072545679, 11917071084, 11760778986,
  11603660367, 11445705938, 11286906191, 11127272223, 10966773109, 10805398555, 10643138007, 10479980569, 10315937538, 10150974884,
  9985080735, 9818242886, 9650483061, 9481772091, 9312044575, 9141341041, 8969634995, 8796889302, 8623129798, 8448296298,
  8272424202, 8095439088, 7917362130, 7738164507, 7557825366, 7376328765, 7193650396, 7009764746, 6824652879, 6638291120,
  6450654926, 6261720527, 6071455562, 5879855942, 5686866279, 5492454683, 5296587530, 5099229014, 4900340863, 4699883212,
  4497812413, 4294082938, 4088645335, 3881458032, 3672449026, 3461556359, 3248712825, 3033844696, 2816871048, 2597703178,
  2376242201, 2152382165, 1925991499, 1696928640, 1465030718, 1230107125, 991933907, 750237256, 504681811, 254839944,
  0]

private def c170_out : List Nat :=
[0, 195319654, 390032983, 584139919, 777640395, 970534345, 1162821705, 1354502411, 1545576400, 1736043611,
  1925903983, 2115157456, 2303803972, 2491843473, 2679275903, 2866101207, 3052319330, 3237930220, 3422933824, 3607330092,
  3791118973, 3974300419, 4156874383, 4338840818, 4520199678, 4700950920, 4881094500, 5060630376, 5239558508, 5417878855,
  5595591379, 5772696043, 5949192809, 6125081643, 6300362510, 6475035376, 6649100210, 6822556980, 6995405656, 7167646209,
  7339278611, 7510302834, 7680718852, 7850526640, 8019726174, 8188317431, 8356300388, 8523675023, 8690441316, 8856599247,
  9022148798, 9187089951, 9351422688, 9515146993, 9678262851, 9840770247, 10002669167, 10163959598, 10324641526, 10484714940,
  10644179829, 10803036181, 10961283986, 11118923235, 11275953917, 11432376024, 11588189548, 11743394480, 11897990812, 12051978536,
  12205357645, 12358128132, 12510289990, 12661843211, 12812787789, 12963123717, 13112850988, 13261969595, 13410479531, 13558380788,
  13705673359, 13852357236, 13998432410, 14143898873, 14288756616, 14433005629, 14576645901, 14719677422, 14862100180, 15003914163,
  15145119358, 15285715750, 15425703324, 15565082063, 15703851950, 15842012967, 15979565093, 16116508307, 16252842586, 16388567906,
  16523684241, 16658191563, 16792089842, 16925379046, 17058059142, 17190130093, 17321591862, 17452444408, 17582687688, 17712321657,
  17841346266, 17969761464, 18097567196, 18224763405, 18351350030, 18477327007, 18602694268, 18727451741, 18851599351, 18975137017,
  19098064655, 19220382176, 19342089486, 19463186487, 19583673073, 19703549135, 19822814557, 19941469217, 20059512985, 20176945726,
  20293767296, 20409977543, 20525576308, 20640563420, 20754938720, 20868702057, 20981853293, 21094392301, 21206318964, 21317633173,
  21428334828, 21538423837, 21647900116, 21756763590, 21865014192, 21972651862, 22079676548, 22186088205, 22291886796, 22397072291,
  22501644667, 22605603907, 22708950001, 22811682946, 22913802746, 23015309410, 23116202952, 23216483394, 23316150764, 23415205095,
  23513646427, 23611474804, 23708690276, 23805292898, 23901282729, 23996659833, 24091424280, 24185576142, 24279115497, 24372042426,
  24464357015, 24556059354, 24647149536, 24737627658, 24827493821, 24916748129, 25005390689, 25093421612, 25180841011, 25267649002,
  25353845706, 25439431244, 25524405740, 25608769320, 25692522112, 25775664247, 25858195857, 25940117075, 26021428038, 26102128882,
  26182219746, 26261700769, 26340572092, 26418833856, 26496486204, 26573529279, 26649963224, 26725788183, 26801004300, 26875611719,
  26949610584, 27023001040, 27095783229, 27167957295, 27239523381, 27310481628, 27380832178, 27450575170, 27519710743, 27588239034,
  27656160179, 27723474313, 27790181568, 27856282075, 27921775965, 27986663373, 28050944432, 28114619271, 28177688016, 28240150790,
  28302007712, 28363258899, 28423904462, 28483944513, 28543379158, 28602208500, 28660432637, 28718051662, 28775065662, 28831474721,
  28887278917, 28942478322, 28997073004, 29051063023, 29104448435, 29157229290, 29209405630, 29260977492, 29311944905, 29362307895,
  29412066479, 29461220668, 29509770465, 29557715864, 29605056852, 29651793407, 29697925499, 29743453088, 29788376127, 29832694557,
  29876408311, 29919517311, 29962021470, 30003920690, 30045214863, 30085903870, 30125987579, 30165465847, 30204338519, 30242605427,
  30280266391, 30317321216, 30353769695, 30389611605, 30424846711, 30459474761, 30493495487, 30526908607, 30559713822, 30591910815,
  30623499251, 30654478778, 30684849025, 30714609600, 30743760093, 30772300071, 30800229081, 30827546647, 30854252269, 30880345423,
  30905825559, 30930692100, 30954944441, 30978581949, 31001603960, 31024009779, 31045798677, 31066969890, 31087522616, 31107456014,
  31126769203, 31145461256, 31163531200, 31180978011, 31197800612, 31213997867, 31229568578, 31244511477, 31258825221, 31272508381,
  31285559435, 31297976751, 31309758566, 31320906337, 31331421502, 31341305843, 31350561291, 31359189212, 31367190951, 31374567811,
  31381321101, 31387452111, 31392962113, 31397852361, 31402124062, 31405778433, 31408816671, 31411239954, 31413049443, 31414246252,
  31414831449, 31414806139, 31414171461, 31412928427, 31411078002, 31408621244, 31405559162, 31401892775, 31397623225, 31392751434,
  31387278279, 31381204646, 31374531459, 31367259564, 31359389790, 31350922944, 31341859815, 31332201173, 31321947798, 31311100450,
  31299659840, 31287626658, 31275001605, 31261785364, 31247978658, 31233582129, 31218596303, 31203021749, 31186859016, 31170109184,
  31152772300, 31134848884, 31116339435, 31097244431, 31077564329, 31057299565, 31036450553, 31015017686, 30993001301, 30970401748,
  30947219355, 30923454429, 30899107253, 30874178088, 30848667137, 30822574616, 30795900719, 30768645616, 30740809454, 30712392318,
  30683394308, 30653815500, 30623655945, 30592915671, 30561594679, 30529692948, 30497210429, 30464147008, 30430502586, 30396277038,
  30361470212, 30326081929, 30290111985, 30253560662, 30216428644, 30178715545, 30140421036, 30101544671, 30062085976, 30022044535,
  29981419812, 29940211239, 29898418776, 29856041788, 29813079608, 29769531534, 29725396832, 29680674733, 29635364433, 29589465194,
  29542976140, 29495896357, 29448224895, 29399960871, 29351103256, 29301650980, 29251603045, 29200958297, 29149715881, 29097874670,
  29045433377, 28992390670, 28938745171, 28884495452, 28829640161, 28774177771, 28718106704, 28661425328, 28604131957, 28546224982,
  28487702603, 28428562961, 28368804135, 28308424344, 28247421646, 28185793726, 28123538520, 28060653820, 27997137214, 27932986456,
  27868198958, 27802772356, 27736703863, 27669990832, 27602630462, 27534619846, 27465956001, 27396635817, 27326656054, 27256013379,
  27184704338, 27112725355, 27040072734, 26966742611, 26892731120, 26818034093, 26742647198, 26666565931, 26589785603, 26512301329,
  26434108018, 26355200351, 26275572773, 26195219471, 26114134422, 26032311214, 25949743109, 25866423014, 25782343442, 25697496475,
  25611873720, 25525466252, 25438264575, 25350258474, 25261436963, 25171788161, 25081299137, 24989955717, 24897742202, 24804641011,
  24710632151, 24615691561, 24520363170, 24424645238, 24328597604, 24232247514, 24135500546, 24038354898, 23940804482, 23842851722,
  23744494759, 23645731712, 23546560682, 23446975360, 23346978198, 23246567236, 23145740491, 23044495962, 22942827104, 22840727286,
  22738203552, 22635263028, 22531885103, 22428062918, 22323813020, 22219128518, 22114011950, 22008485007, 21902511913, 21796085524,
  21689208332, 21581887764, 21474111615, 21365877455, 21257182816, 21148025220, 21038402147, 20928316151, 20817764684, 20706739992,
  20595239419, 20483265553, 20370815705, 20257897796, 20144498443, 20030598660, 19916206385, 19801318735, 19686026402, 19570155083,
  19453785062, 19336913323, 19219536811, 19101652427, 18983257030, 18864347435, 18744920413, 18624966785, 18504489136, 18383484093,
  18261948237, 18139878096, 18017270148, 17894114626, 17770414099, 17646164882, 17521363246, 17396005379, 17270080954, 17143592527,
  17016536130, 16888907702, 16760703131, 16631918238, 16502548774, 16372590419, 16242031853, 16110875546, 15979116954, 15846751453,
  15713774338, 15580180822, 15446053806, 15311461663, 15176223048, 15040347569, 14903814940, 14766619655, 14628771495, 14490249366,
  14351047468, 14211254911, 14070770496, 13929588035, 13787701245, 13645103681, 13501788780, 13357749856, 13212997200, 13067506640,
  12921271047, 12774283096, 12626553333, 12478056069, 12328783504, 12178746336, 12027917618, 11876346533, 11723986210, 11570808384,
  11416804037, 11261963880, 11106278405, 10949758709, 10792373868, 10634113587, 10474967311, 10314924145, 10153995386, 9992147004,
  9829367127, 9665643550, 9500997997, 9335401299, 9168788055, 9001198793, 8832607020, 8662975599, 8492330367, 8320611139,
  8147853315, 7973982474, 7799019788, 7622936438, 7445711569, 7267329240, 7087765143, 6906993765, 6724996170, 6541748683,
  6357226761, 6171406634, 5984255941, 5795770593, 5605895202, 5414597879, 5221844998, 5027600755, 4831826876, 4634483497,
  4435526970, 4234911767, 4032588436, 3828515406, 3622620672, 3414842277, 3205113015, 2993359159, 2779499783, 2563446186,
  2345099481, 2124353717, 1901077323, 1675128736, 1446345086, 1214535765, 979476819, 740894440, 498453267, 251725672,
  0]

private def c171_out : List Nat :=
[0, 192661291, 384724013, 576188134, 767053622, 957320447, 1146988580, 1336057991, 1524528653, 1712400538,
  1899673620, 2086347874, 2272423274, 2457899797, 2642777419, 2827056119, 3010735874, 3193816665, 3376298472, 3558181276,
  3739465059, 3920149804, 4100235495, 4279722116, 4458609653, 4636898093, 4814587422, 4991677629, 5168168702, 5344060632,
  5519353408, 5694047023, 5868141468, 6041636736, 6214532821, 6386829718, 6558527422, 6729625929, 6900125235, 7070025338,
  7239326237, 7408027930, 7576130417, 7743633698, 7910537774, 8076842646, 8242548317, 8407654790, 8572162068, 8736070156,
  8899379058, 9062088779, 9224199325, 9385710702, 9546622916, 9706935975, 9866649886, 10025764656, 10184280294, 10342196808,
  10499514207, 10656232499, 10812351694, 10967871800, 11122792827, 11277114785, 11430837682, 11583961528, 11736486332, 11888412104,
  12039738853, 12190466587, 12340595316, 12490125048, 12639055791, 12787387552, 12935120340, 13082254161, 13228789021, 13374724926,
  13520061882, 13664799893, 13808938963, 13952479094, 14095420289, 14237762549, 14379505874, 14520650263, 14661195714, 14801142224,
  14940489788, 15079238401, 15217388055, 15354938741, 15491890449, 15628243167, 15763996881, 15899151576, 16033707234, 16167663835,
  16301021357, 16433779777, 16565939068, 16697499201, 16828460145, 16958821866, 17088584327, 17217747489, 17346311309, 17474275740,
  17601640734, 17728406238, 17854572196, 17980138547, 18105105227, 18229472168, 18353239298, 18476406539, 18598973810, 18720941023,
  18842308087, 18963074904, 19083241371, 19202807378, 19321772809, 19440137542, 19557901448, 19675064389, 19791626219, 19907586785,
  20022945923, 20137703479, 20251859307, 20365413272, 20478365248, 20590715122, 20702462789, 20813608151, 20924151119, 21034091612,
  21143429557, 21252164888, 21360297546, 21467827479, 21574754644, 21681079003, 21786800526, 21891919188, 21996434973, 22100347869,
  22203657871, 22306364980, 22408469204, 22509970555, 22610869051, 22711164715, 22810857577, 22909947673, 23008435043, 23106319732,
  23203601790, 23300281271, 23396358235, 23491832745, 23586704868, 23680974676, 23774642244, 23867707651, 23960170979, 24052032316,
  24143291750, 24233949375, 24324005287, 24413459586, 24502312374, 24590563756, 24678213840, 24765262735, 24851710556, 24937557418,
  25022803438, 25107448734, 25191493427, 25274937640, 25357781497, 25440025123, 25521668645, 25602712191, 25683155890, 25762999872,
  25842244268, 25920889210, 25998934829, 26076381258, 26153228630, 26229477078, 26305126735, 26380177733, 26454630205, 26528484283,
  26601740098, 26674397781, 26746457462, 26817919271, 26888783335, 26959049782, 27028718737, 27097790324, 27166264665, 27234141880,
  27301422088, 27368105406, 27434191952, 27499681845, 27564575203, 27628872141, 27692572770, 27755677198, 27818185529, 27880097864,
  27941414299, 28002134930, 28062259849, 28121789142, 28180722891, 28239061172, 28296804058, 28353951616, 28410503907, 28466460988,
  28521822910, 28576589716, 28630761446, 28684338133, 28737319803, 28789706475, 28841498163, 28892694875, 28943296612, 28993303367,
  29042715126, 29091531866, 29139753557, 29187380161, 29234411630, 29280847908, 29326688929, 29371934618, 29416584890, 29460639652,
  29504098798, 29546962214, 29589229774, 29630901342, 29671976769, 29712455896, 29752338550, 29791624547, 29830313689, 29868405765,
  29905900551, 29942797808, 29979097283, 30014798708, 30049901799, 30084406257, 30118311767, 30151617996, 30184324593, 30216431190,
  30247937400, 30278842816, 30309147011, 30338849538, 30367949928, 30396447690, 30424342310, 30451633248, 30478319940, 30504401795,
  30529878194, 30554748490, 30579012006, 30602668033, 30625715829, 30648154617, 30669983584, 30691201877, 30711808602, 30731802822,
  30751183553, 30769949761, 30788100359, 30805634202, 30822550083, 30838846727, 30854522783, 30869576817, 30884007301, 30897812599,
  30910990946, 30923543750, 30935472401, 30946778271, 30957463075, 30967528675, 30976976372, 30985807448, 30994023141, 31001624697,
  31008613345, 31014990293, 31020756733, 31025913812, 31030462686, 31034404491, 31037740346, 31040471351, 31042598562, 31044122990,
  31045045681, 31045367716, 31045090050, 31044213592, 31042739343, 31040668257, 31038001297, 31034739548, 31030883880, 31026435114,
  31021394083, 31015761658, 31009538633, 31002725783, 30995323865, 30987333616, 30978755754, 30969591009, 30959840091, 30949503660,
  30938582357, 30927076835, 30914987727, 30902315708, 30889061372, 30875225198, 30860807708, 30845809405, 30830231319, 30814073454,
  30797336284, 30780020264, 30762125826, 30743653383, 30724603327, 30704976029, 30684771838, 30663991049, 30642633969, 30620700883,
  30598192057, 30575107732, 30551448129, 30527213410, 30502403752, 30477019307, 30451060207, 30424526559, 30397418410, 30369735821,
  30341478830, 30312647451, 30283241674, 30253261464, 30222706762, 30191577484, 30159873479, 30127594613, 30094740726, 30061311632,
  30027307117, 29992726942, 29957571353, 29921840995, 29885535449, 29848654354, 29811197233, 29773163580, 29734552948, 29695364769,
  29655598446, 29615253906, 29574330484, 29532827484, 29490744176, 29448079797, 29404833550, 29361004603, 29316592191, 29271595410,
  29226013321, 29179844946, 29133089377, 29085745559, 29037812398, 28989288869, 28940173795, 28890466295, 28840165217, 28789269253,
  28737777047, 28685687199, 28632998260, 28579708855, 28525817436, 28471322405, 28416222110, 28360514845, 28304198981, 28247272700,
  28189734123, 28131581313, 28072812470, 28013425634, 27953418475, 27892788912, 27831534723, 27769653480, 27707142922, 27644000448,
  27580223680, 27515809819, 27450756205, 27385060026, 27318718364, 27251728225, 27184086490, 27115789910, 27046835143, 26977218729,
  26906937085, 26835986509, 26764363131, 26692063082, 26619082189, 26545416119, 26471060366, 26396010242, 26320260863, 26243807140,
  26166643758, 26088765167, 26010165560, 25930838922, 25850778851, 25769978621, 25688431152, 25606128973, 25523064185, 25439228417,
  25354612766, 25269207764, 25183003229, 25095988208, 25008150863, 24919478308, 24829956424, 24739569572, 24648300245, 24556128537,
  24463030497, 24369546387, 24275674476, 24181413024, 24086821870, 23991928260, 23896637773, 23800948606, 23704854670, 23608358390,
  23511457907, 23414151341, 23316436791, 23218307950, 23119767269, 23020812787, 22921442523, 22821654475, 22721442097, 22620798760,
  22519731506, 22418247462, 22316326017, 22213960312, 22111166894, 22007938872, 21904278785, 21800208322, 21695691708, 21590721799,
  21485301087, 21379436999, 21273117330, 21166339650, 21059101491, 20951400375, 20843233782, 20734604267, 20625509280, 20515941068,
  20405896975, 20295379589, 20184386222, 20072924793, 19960981921, 19848538618, 19735602824, 19622171654, 19508335802, 19393920964,
  19279007423, 19163592164, 19047672132, 18931244228, 18814305311, 18696852196, 18578881654, 18460384506, 18341363337, 18221814775,
  18101735399, 17981121739, 17859970271, 17738271229, 17616027183, 17493234447, 17369889292, 17245987905, 17121519961, 16996488015,
  16870888098, 16744716151, 16617968061, 16490639648, 16362726664, 16234224789, 16105122704, 15975422877, 15845120765, 15714211744,
  15582691109, 15450554073, 15317883537, 15184747874, 15050965740, 14916546741, 14781470592, 14645731787, 14509340108, 14372274459,
  14234529041, 14096192964, 13957165029, 13817439048, 13677008738, 13535867654, 13394009233, 13251426790, 13108130614, 12964096535,
  12819317423, 12673785952, 12527512669, 12380471885, 12232655800, 12084075113, 11934702876, 11784588271, 11633684429, 11481963083,
  11329415216, 11176031540, 11021802545, 10866739329, 10710810968, 10554007167, 10396317371, 10237730686, 10078258408, 9917866507,
  9756543111, 9594276014, 9431086941, 9266946724, 9101789960, 8935657178, 8768521885, 8600346944, 8431158192, 8260895445,
  8089594102, 7917179741, 7743673536, 7569046666, 7393278278, 7216352429, 7038244813, 6858929915, 6678388800, 6496597793,
  6313532352, 6129168705, 5943474492, 5756445624, 5568026714, 5378185871, 5186889471, 4994101708, 4799784310, 4603897411,
  4406397364, 4207238641, 4006371791, 3803755241, 3599316987, 3392995073, 3184722291, 2974424915, 2762022019, 2547424902,
  2330534677, 2111245394, 1889425480, 1664933373, 1437606204, 1207253363, 973650898, 736524999, 495540306, 250269191,
  0]

private def c172_m0 : List Nat :=
[0, 190424987, 380257824, 569498508, 758147035, 946203403, 1133667611, 1320539658, 1506819544, 1692507269,
  1877602835, 2062106243, 2246017496, 2429336597, 2612063550, 2794198360, 2975741032, 3156691572, 3337049986, 3516816282,
  3695990469, 3874572554, 4052562548, 4229960460, 4406766301, 4582980083, 4758601817, 4933631517, 5108069195, 5281914866,
  5455168544, 5627830245, 5799899984, 5971377778, 6142263643, 6312557597, 6482259658, 6651369845, 6819888176, 6987814672,
  7155149352, 7321892237, 7488043348, 7653602706, 7818570334, 7982946254, 8146730488, 8309923060, 8472523993, 8634533311,
  8795951038, 8956777199, 9117011818, 9276654920, 9435706530, 9594166673, 9752035374, 9909312659, 10065998553, 10222093081,
  10377596268, 10532508140, 10686828722, 10840558039, 10993696116, 11146242977, 11298198647, 11449563149, 11600336508, 11750518746,
  11900109887, 12049109953, 12197518966, 12345336947, 12492563916, 12639199894, 12785244900, 12930698952, 13075562068, 13219834265,
  13363515558, 13506605961, 13649105489, 13791014154, 13932331966, 14073058936, 14213195073, 14352740383, 14491694872, 14630058544,
  14767831402, 14905013446, 15041604675, 15177605086, 15313014673, 15447833430, 15582061347, 15715698413, 15848744614, 15981199933,
  16113064352, 16244337848, 16375020398, 16505111974, 16634612545, 16763522078, 16891840536, 17019567879, 17146704063, 17273249040,
  17399202759, 17524565164, 17649336195, 17773515788, 17897103874, 18020100379, 18142505225, 18264318327, 18385539596, 18506168936,
  18626206245, 18745651416, 18864504333, 18982764875, 19100432912, 19217508305, 19333990909, 19449880567, 19565177132, 19679880466,
  19793990439, 19907506929, 20020429825, 20132759027, 20244494443, 20355635988, 20466183585, 20576137165, 20685496664, 20794262028,
  20902433207, 21010010160, 21116992851, 21223381252, 21329175340, 21434375099, 21538980519, 21642991596, 21746408330, 21849230729,
  21951458805, 22053092575, 22154132062, 22254577294, 22354428305, 22453685133, 22552347821, 22650416418, 22747890975, 22844771549,
  22941058200, 23036750993, 23131849996, 23226355280, 23320266921, 23413584998, 23506309593, 23598440792, 23689978682, 23780923356,
  23871274907, 23961033433, 24050199034, 24138771812, 24226751872, 24314139319, 24400934265, 24487136821, 24572747099, 24657765214,
  24742191281, 24826025418, 24909267743, 24991918377, 25073977440, 25155445055, 25236321344, 25316606431, 25396300440, 25475403495,
  25553915722, 25631837245, 25709168190, 25785908682, 25862058845, 25937618804, 26012588683, 26086968606, 26160758695, 26233959071,
  26306569856, 26378591170, 26450023131, 26520865857, 26591119463, 26660784063, 26729859769, 26798346691, 26866244937, 26933554614,
  27000275827, 27066408687, 27131953300, 27196909769, 27261278194, 27325058671, 27388251293, 27450856149, 27512873324, 27574302902,
  27635144961, 27695399577, 27755066819, 27814146751, 27872639434, 27930544921, 27987863262, 28044594501, 28100738675, 28156295817,
  28211265952, 28265649101, 28319445276, 28372654485, 28425276728, 28477311999, 28528760287, 28579621572, 28629895827, 28679583016,
  28728683095, 28777196012, 28825121707, 28872460111, 28919211144, 28965374718, 29010950736, 29055939090, 29100339662, 29144152324,
  29187376937, 29230013352, 29272061407, 29313520929, 29354391734, 29394673623, 29434366386, 29473469799, 29511983625, 29549907612,
  29587241495, 29623984993, 29660137810, 29695699634, 29730670138, 29765048976, 29798835786, 29832030187, 29864631781, 29896640148,
  29928054851, 29958875430, 29989101406, 30018732277, 30047767516, 30076206574, 30104048876, 30131293821, 30157940780, 30183989095,
  30209438080, 30234287017, 30258535155, 30282181708, 30305225854, 30327666732, 30349503441, 30370735036, 30391360527, 30411378873,
  30430788981, 30449589702, 30467779823, 30485358065, 30502323074, 30518673414, 30534407555, 30549523861, 30564020567, 30577899041,
  30591160633, 30603806675, 30615838480, 30627257703, 30638066147, 30648265056, 30657855655, 30666839128, 30675216666, 30682989441,
  30690158608, 30696725305, 30702690626, 30708055673, 30712821530, 30716989263, 30720559921, 30723534508, 30725913984, 30727699344,
  30728891619, 30729491715, 30729500491, 30728918899, 30727747844, 30725988242, 30723641128, 30720707324, 30717187606, 30713082759,
  30708393607, 30703120899, 30697265364, 30690827714, 30683808642, 30676208822, 30668028939, 30659269659, 30649931599, 30640015358,
  30629521545, 30618450751, 30606803610, 30594580673, 30581782378, 30568409207, 30554461623, 30539940612, 30524846141, 30509178646,
  30492938541, 30476126220, 30458742058, 30440786408, 30422259603, 30403161955, 30383493722, 30363255175, 30342446563, 30321068114,
  30299120035, 30276602511, 30253515669, 30229859650, 30205634574, 30180840537, 30155477613, 30129545816, 30103045174, 30075975693,
  30048337353, 30020130113, 29991353906, 29962008641, 29932094203, 29901610411, 29870557101, 29838934081, 29806741136, 29773978023,
  29740644474, 29706740703, 29672267321, 29637223882, 29601609996, 29565425160, 29528668841, 29491340565, 29453439740, 29414965742,
  29375918469, 29336297232, 29296101310, 29255329948, 29213982360, 29172057726, 29129555191, 29086473965, 29042813123, 28998571703,
  28953748706, 28908343200, 28862354110, 28815780322, 28768620789, 28720874315, 28672539996, 28623616662, 28574102984, 28523997589,
  28473299057, 28422005923, 28370116793, 28317630103, 28264544237, 28210857527, 28156568252, 28101674767, 28046175238, 27990067773,
  27933350420, 27876021364, 27818078631, 27759519880, 27700343017, 27640545808, 27580125815, 27519080764, 27457408045, 27395105269,
  27332169628, 27268598454, 27204388926, 27139538119, 27074043032, 27007900540, 26941107387, 26873660228, 26805555598, 26736789910,
  26667359459, 26597260375, 26526488786, 26455040519, 26382911242, 26310096452, 26236591464, 26162391397, 26087491167, 26011885466,
  25935568752, 25858535229, 25780778890, 25702293348, 25623071890, 25543107452, 25462392583, 25380919405, 25298679569, 25215664201,
  25131863862, 25047268402, 24961866908, 24875647584, 24788597593, 24700702872, 24611947846, 24522315083, 24431784765, 24340333051,
  24248496973, 24156274825, 24063664876, 23970665386, 23877336194, 23783704546, 23689676021, 23595248815, 23500416841, 23405182523,
  23309544002, 23213499397, 23117046809, 23020179930, 22922901211, 22825208691, 22727100389, 22628574303, 22529623887, 22430242512,
  22330437220, 22230215138, 22129555655, 22028451912, 21926920456, 21824954396, 21722556271, 21619747770, 21516493118, 21412785171,
  21308626421, 21204024295, 21098966588, 20993450870, 20887474673, 20781035519, 20674130888, 20566763335, 20458930310, 20350624060,
  20241841929, 20132586505, 20022855099, 19912655632, 19801974721, 19690793380, 19579119547, 19466950339, 19354376449, 19241223573,
  19127571994, 19013418697, 18898760627, 18783594685, 18667917730, 18551726577, 18435017997, 18317782811, 18200023604, 18081737004,
  17962919590, 17843567891, 17723678385, 17603241305, 17482259221, 17360728447, 17238645254, 17116005829, 16992799847, 16869029863,
  16744691908, 16619781922, 16494295793, 16368229342, 16241578320, 16114338407, 15986498284, 15858060419, 15729020269, 15599373210,
  15469114537, 15338239463, 15206830889, 15074957188, 14942437016, 14809279979, 14675465792, 14540988949, 14405859232, 14270055545,
  14133572089, 13996497974, 13858732001, 13720267982, 13581099634, 13441220512, 13300624053, 13159303572, 13017269358, 12874497241,
  12730980090, 12586710581, 12441699260, 12295920438, 12149366315, 12002047590, 11853937314, 11705084671, 11555442791, 11404983407,
  11253697502, 11101575787, 10948608754, 10794807500, 10640141101, 10484599262, 10328171428, 10170846705, 10012636388, 9853506449,
  9693445015, 9532439880, 9370512769, 9207634513, 9043739711, 8878868891, 8712995560, 8546082581, 8378155791, 8209155006,
  8039115625, 7867963226, 7695718983, 7522354075, 7347847649, 7172183762, 6995338107, 6817285171, 6638006018, 6457476973,
  6275673494, 6092571809, 5908139558, 5722372652, 5535215704, 5346636823, 5156602385, 4965076584, 4772021148, 4577396211,
  4381158126, 4183261365, 3983656477, 3782301889, 3579125597, 3374065645, 3167054825, 2958019411, 2746878477, 2533543322,
  2317915059, 2099887738, 1879329786, 1656099641, 1430034433, 1200943554, 968603051, 732739114, 493016383, 249007230,
  0]

private def c172_out : List Nat :=
[0, 190414753, 380237386, 569467895, 758106277, 946152530, 1133606653, 1320468646, 1506738508, 1692416240,
  1877501844, 2061995321, 2245896674, 2429205907, 2611923023, 2794048028, 2975580927, 3156521726, 3336870432, 3516627052,
  3695791595, 3874364069, 4052344484, 4229732851, 4406529180, 4582733483, 4758345772, 4933366060, 5107794360, 5281630687,
  5454875055, 5627527480, 5799587977, 5971056563, 6141933256, 6312218072, 6481911030, 6651012149, 6819521448, 6987438946,
  7154764664, 7321498622, 7487640842, 7653191345, 7818150153, 7982517289, 8146292776, 8309476637, 8472068896, 8634069576,
  8795478702, 8956296298, 9116522389, 9276157000, 9435200156, 9593651882, 9751512204, 9908781147, 10065458736, 10221544997,
  10377039955, 10531943636, 10686256065, 10839977267, 10993107266, 11145646088, 11297593757, 11448950297, 11599715732, 11749890085,
  11899473380, 12048465638, 12196866882, 12344677133, 12491896412, 12638524739, 12784562133, 12930008612, 13074864194, 13219128896,
  13362802734, 13505885723, 13648377876, 13790279205, 13931589722, 14072309437, 14212438358, 14351976493, 14490923847, 14629280424,
  14767046227, 14904221256, 15040805511, 15176798988, 15312201683, 15447013588, 15581234694, 15714864989, 15847904460, 15980353090,
  16112210861, 16243477750, 16374153734, 16504238785, 16633732872, 16762635963, 16890948020, 17018669003, 17145798868, 17272337568,
  17398285051, 17523641261, 17648406139, 17772579621, 17896161637, 18019152114, 18141550974, 18263358132, 18384573498, 18505196977,
  18625228468, 18744667862, 18863515045, 18981769894, 19099432280, 19216502065, 19332979102, 19448863236, 19564154319, 19678852213,
  19792956788, 19906467922, 20019385505, 20131709436, 20243439623, 20354575982, 20465118435, 20575066913, 20684421353, 20793181699,
  20901347904, 21008919925, 21115897726, 21222281279, 21328070562, 21433265559, 21537866259, 21641872657, 21745284755, 21848102560,
  21950326085, 22051955347, 22152990368, 22253431177, 22353277806, 22452530295, 22551188687, 22649253029, 22746723374, 22843599778,
  22939882301, 23035571008, 23130665967, 23225167250, 23319074933, 23412389093, 23505109814, 23597237180, 23688771280, 23779712205,
  23870060050, 23959814912, 24048976891, 24137546089, 24225522610, 24312906561, 24399698053, 24485897196, 24571504103, 24656518888,
  24740941667, 24824772557, 24908011678, 24990659149, 25072715091, 25154179626, 25235052876, 25315334966, 25395026019, 25474126160,
  25552635513, 25630554204, 25707882358, 25784620099, 25860767553, 25936324844, 26011292096, 26085669432, 26159456975, 26232654846,
  26305263167, 26377282057, 26448711635, 26519552018, 26589803322, 26659465660, 26728539144, 26797023885, 26864919990, 26932227566,
  26998946719, 27065077558, 27130620190, 27195574718, 27259941242, 27323719858, 27386910659, 27449513733, 27511529166, 27572957041,
  27633797437, 27694050428, 27753716085, 27812794471, 27871285647, 27929189667, 27986506579, 28043236428, 28099379251, 28154935081,
  28209903943, 28264285857, 28318080836, 28371288887, 28423910010, 28475944200, 28527391445, 28578251726, 28628525014, 28678211274,
  28727310462, 28775822527, 28823747407, 28871085033, 28917835326, 28963998198, 29009573551, 29054561278, 29098961260, 29142773369,
  29185997466, 29228633402, 29270681016, 29312140134, 29353010571, 29393292129, 29432984597, 29472087752, 29510601356, 29548525158,
  29585858892, 29622602277, 29658755017, 29694316801, 29729287300, 29763666169, 29797453046, 29830647550, 29863249282, 29895257823,
  29926672735, 29957493559, 29987719815, 30017351001, 30046386591, 30074826034, 30102668756, 30129914156, 30156561604, 30182610444,
  30208059988, 30232909518, 30257158283, 30280805498, 30303850340, 30326291949, 30348129422, 30369361816, 30389988139, 30410007351,
  30429418359, 30448220013, 30466411101, 30483990343, 30500956386, 30517307792, 30533043033, 30548160472, 30562658344, 30576538017,
  30589800840, 30602448145, 30614481246, 30625901797, 30636711601, 30646911901, 30656503923, 30665488850, 30673867873, 30681642164,
  30688812878, 30695381152, 30701348080, 30706714764, 30711482288, 30715651718, 30719224103, 30722200446, 30724581708, 30726368883,
  30727563003, 30728164972, 30728175650, 30727595988, 30726426892, 30724669276, 30722324176, 30719392414, 30715874766, 30711772016,
  30707084989, 30701814433, 30695961078, 30689525634, 30682508795, 30674911234, 30666733637, 30657976669, 30648640947, 30638727070,
  30628235647, 30617167269, 30605522569, 30593302098, 30580506295, 30567135641, 30553190598, 30538672153, 30523580273, 30507915393,
  30491677927, 30474868270, 30457486795, 30439533856, 30421009786, 30401914898, 30382249448, 30362013707, 30341207924, 30319832327,
  30297887123, 30275372497, 30252288576, 30228635501, 30204413391, 30179622342, 30154262429, 30128333664, 30101836077, 30074769672,
  30047134430, 30018930309, 29990157242, 29960815139, 29930903884, 29900423296, 29869373210, 29837753436, 29805563757, 29772803931,
  29739473689, 29705573246, 29671103212, 29636063140, 29600452642, 29564271214, 29527518322, 29490193494, 29452296135, 29413825623,
  29374781855, 29335164142, 29294971763, 29254203964, 29212859957, 29170938923, 29128440006, 29085362417, 29041705230, 28997467483,
  28952648178, 28907246382, 28861261020, 28814690978, 28767535209, 28719792516, 28671461996, 28622542478, 28573032633, 28522931088,
  28472236424, 28420947175, 28369061947, 28316579176, 28263497245, 28209814487, 28155529181, 28100639681, 28045144154, 27989040707,
  27932327388, 27875002382, 27817063716, 27758509047, 27699336282, 27639543186, 27579127322, 27518086416, 27456417857, 27394119257,
  27331187807, 27267620839, 27203415532, 27138568961, 27073078125, 27006939898, 26940151026, 26872708162, 26804607841, 26735846477,
  26666420365, 26596325634, 26525558412, 26454114527, 26381989646, 26309179265, 26235678700, 26161483070, 26086587291, 26010986054,
  25934673818, 25857644786, 25779892952, 25701411928, 25622195001, 25542235108, 25461524797, 25380056190, 25297820938, 25214810167,
  25131014437, 25046423599, 24961026740, 24874812063, 24787766732, 24699876683, 24611126342, 24521498276, 24430972667, 24339525675,
  24247694318, 24155476892, 24062871665, 23969876897, 23876552427, 23782925500, 23688901696, 23594479212, 23499651959, 23404422363,
  23308788563, 23212748680, 23116300813, 23019438655, 22922164657, 22824476859, 22726373278, 22627851913, 22528906219, 22429529565,
  22329728995, 22229511635, 22128856873, 22027757851, 21926231117, 21824269778, 21721876374, 21619072595, 21515822665, 21412119440,
  21307965411, 21203368007, 21098315022, 20992804026, 20886832550, 20780398117, 20673498208, 20566135376, 20458307073, 20350005545,
  20241228136, 20131977434, 20022250750, 19912056005, 19801379816, 19690203196, 19578534085, 19466369599, 19353800430, 19240652275,
  19127005417, 19012856842, 18898203493, 18783042273, 18667370040, 18551183609, 18434479750, 18317249286, 18199494800, 18081212921,
  17962400228, 17843053251, 17723168466, 17602736108, 17481758745, 17360232692, 17238154220, 17115519517, 16992318256, 16868552993,
  16744219759, 16619314495, 16493833088, 16367771358, 16241125058, 16113889866, 15986054464, 15857621320, 15728585891, 15598943553,
  15468689601, 15337819249, 15206415397, 15074546418, 14942030967, 14808878651, 14675069186, 14540597065, 14405472069, 14269673104,
  14133194370, 13996124977, 13858363726, 13719904429, 13580740802, 13440866402, 13300274664, 13158958904, 13016929411, 12874162015,
  12730649586, 12586384799, 12441378200, 12295604099, 12149054697, 12001740693, 11853635139, 11704787217, 11555150058, 11404695395,
  11253414212, 11101297219, 10948334908, 10794538376, 10639876698, 10484339580, 10327916467, 10170596465, 10012390870, 9853265652,
  9693208939, 9532208526, 9370286137, 9207412603, 9043522523, 8878656425, 8712787815, 8545879558, 8377957489, 8208961425,
  8038926765, 7867779087, 7695539565, 7522179378, 7347677673, 7172018508, 6995177575, 6817129361, 6637854930, 6457330607,
  6275531849, 6092434886, 5908007357, 5722245173, 5535092946, 5346518786, 5156489069, 4964967989, 4771917274, 4577297059,
  4381063696, 4183171657, 3983571490, 3782221623, 3579050053, 3373994822, 3166988723, 2957958030, 2746821817, 2533491383,
  2317867842, 2099845242, 1879292011, 1656066588, 1430006102, 1200919945, 968584163, 732724948, 493006939, 249002508,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 640 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 510 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 105017997 105832090 1000000 tailC_130_1024 510 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 361782629471 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    361782629471 * 814093 ^ 120 ≤ 7 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 7 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 640, (runPrimalTours 640 130 1024 120 (gsInitList180 640)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 640) (b := 130) (epsP := 1024) (s_sub_b := 510) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 105017997) (bp := 105832090) (p := 814093) (q := 1000000)
    (D := 1000000000) (A := 361782629471) (B := 7) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 640 169 44000 5 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 471) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 640 170 44000 3 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 470) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 640 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 469) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 640 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 468) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 640 172 44000 3 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 468) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 640 172 44000 17 c171_out = c172_out := by
  have ha0 : runPrimalTours 640 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 640 172 44000 17 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 640 172 44000 t c171_out) (show (17 : Nat) = 14 + 3 from rfl)).trans
      ((runPrimalTours_add 640 172 44000 14 3 c171_out).trans
        ((congrArg (runPrimalTours 640 172 44000 3) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 640 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 640 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 190411328 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 640 W14_D_FIN W14_EPS_172 (runCone 640 w14OuterCone c172_out) = 190411328 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 190411328 D24 (2914009 * 2914009) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 640 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 640 640 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 640 640 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 640, (gsSchedUQ24_180 640 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 640 w14OuterStages = (runPrimalTours 640 172 W14_EPS_172 17 (runPrimalTours 640 171 W14_EPS_172 3 (runPrimalTours 640 170 W14_EPS_172 3 (runPrimalTours 640 169 W14_EPS_172 5 (runPrimalTours 640 130 W14_EPS_PRE 120 (gsInitList180 640)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 640 w14OuterStages = (runPrimalTours 640 172 44000 17 (runPrimalTours 640 171 44000 3 (runPrimalTours 640 170 44000 3 (runPrimalTours 640 169 44000 5 (runPrimalTours 640 130 1024 120 (gsInitList180 640)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 640, (runPrimalTours 640 169 44000 5 (runPrimalTours 640 130 1024 120 (gsInitList180 640))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h_stage0_le r hr
  have h2 : ∀ r ≤ 640, (runPrimalTours 640 170 44000 3 (runPrimalTours 640 169 44000 5 (runPrimalTours 640 130 1024 120 (gsInitList180 640)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  have h3 : ∀ r ≤ 640, (runPrimalTours 640 171 44000 3 (runPrimalTours 640 170 44000 3 (runPrimalTours 640 169 44000 5 (runPrimalTours 640 130 1024 120 (gsInitList180 640))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 17 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 640 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 640) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 640) (le_refl 640)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 640) (le_refl 640)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 190411328 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 640 W14_D_FIN W14_EPS_172
            (runCone 640 w14OuterCone (gsSchedUQ24_180 640 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 640 W14_D_FIN W14_EPS_172 (runCone 640 w14OuterCone c172_out) := hmono_n
      _ = 190411328 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((190411328 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2914009 * 2914009 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
