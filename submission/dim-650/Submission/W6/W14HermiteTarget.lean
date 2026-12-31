import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 650` Hermite Multiplier (`gamma = 3181065 / 10000 = 318.106500`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 169x5 -> 170x3 -> 171x4 -> 172x16` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `193353572` (`gamma_exact = 318.106263 <= 318.106500`).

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
def W14_GAMMA_NUM : Nat := 3181065
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 169 5 W14_EPS_172
  , .primal 170 3 W14_EPS_172
  , .primal 171 4 W14_EPS_172
  , .primal 172 16 W14_EPS_172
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
[0, 1639301312, 3273550848, 4902748608, 6526894592, 8145988800, 9760031232, 11369021888, 12972960768, 14571847872,
  16165683200, 17754466752, 19338198528, 20916878528, 22490506752, 24059083200, 25622607872, 27181080768, 28734501888, 30282871232,
  31826188800, 33364454592, 34897668608, 36425830848, 37948941312, 39467000000, 40980006912, 42487962048, 43990865408, 45488716992,
  46981516800, 48469264832, 49951961088, 51429605568, 52902198272, 54369739200, 55832228352, 57289665728, 58742051328, 60189385152,
  61631667200, 63068897472, 64501075968, 65928202688, 67350277632, 68767300800, 70179272192, 71586191808, 72988059648, 74384875712,
  75776640000, 77163352512, 78545013248, 79921622208, 81293179392, 82659684800, 84021138432, 85377540288, 86728890368, 88075188672,
  89416435200, 90752629952, 92083772928, 93409864128, 94730903552, 96046891200, 97357827072, 98663711168, 99964543488, 101260324032,
  102551052800, 103836729792, 105117355008, 106392928448, 107663450112, 108928920000, 110189338112, 111444704448, 112695019008, 113940281792,
  115180492800, 116415652032, 117645759488, 118870815168, 120090819072, 121305771200, 122515671552, 123720520128, 124920316928, 126115061952,
  127304755200, 128489396672, 129668986368, 130843524288, 132013010432, 133177444800, 134336827392, 135491158208, 136640437248, 137784664512,
  138923840000, 140057963712, 141187035648, 142311055808, 143430024192, 144543940800, 145652805632, 146756618688, 147855379968, 148949089472,
  150037747200, 151121353152, 152199907328, 153273409728, 154341860352, 155405259200, 156463606272, 157516901568, 158565145088, 159608336832,
  160646476800, 161679564992, 162707601408, 163730586048, 164748518912, 165761400000, 166769229312, 167772006848, 168769732608, 169762406592,
  170750028800, 171732599232, 172710117888, 173682584768, 174649999872, 175612363200, 176569674752, 177521934528, 178469142528, 179411298752,
  180348403200, 181280455872, 182207456768, 183129405888, 184046303232, 184958148800, 185864942592, 186766684608, 187663374848, 188555013312,
  189441600000, 190323134912, 191199618048, 192071049408, 192937428992, 193798756800, 194655032832, 195506257088, 196352429568, 197193550272,
  198029619200, 198860636352, 199686601728, 200507515328, 201323377152, 202134187200, 202939945472, 203740651968, 204536306688, 205326909632,
  206112460800, 206892960192, 207668407808, 208438803648, 209204147712, 209964440000, 210719680512, 211469869248, 212215006208, 212955091392,
  213690124800, 214420106432, 215145036288, 215864914368, 216579740672, 217289515200, 217994237952, 218693908928, 219388528128, 220078095552,
  220762611200, 221442075072, 222116487168, 222785847488, 223450156032, 224109412800, 224763617792, 225412771008, 226056872448, 226695922112,
  227329920000, 227958866112, 228582760448, 229201603008, 229815393792, 230424132800, 231027820032, 231626455488, 232220039168, 232808571072,
  233392051200, 233970479552, 234543856128, 235112180928, 235675453952, 236233675200, 236786844672, 237334962368, 237878028288, 238416042432,
  238949004800, 239476915392, 239999774208, 240517581248, 241030336512, 241538040000, 242040691712, 242538291648, 243030839808, 243518336192,
  244000780800, 244478173632, 244950514688, 245417803968, 245880041472, 246337227200, 246789361152, 247236443328, 247678473728, 248115452352,
  248547379200, 248974254272, 249396077568, 249812849088, 250224568832, 250631236800, 251032852992, 251429417408, 251820930048, 252207390912,
  252588800000, 252965157312, 253336462848, 253702716608, 254063918592, 254420068800, 254771167232, 255117213888, 255458208768, 255794151872,
  256125043200, 256450882752, 256771670528, 257087406528, 257398090752, 257703723200, 258004303872, 258299832768, 258590309888, 258875735232,
  259156108800, 259431430592, 259701700608, 259966918848, 260227085312, 260482200000, 260732262912, 260977274048, 261217233408, 261452140992,
  261681996800, 261906800832, 262126553088, 262341253568, 262550902272, 262755499200, 262955044352, 263149537728, 263338979328, 263523369152,
  263702707200, 263876993472, 264046227968, 264210410688, 264369541632, 264523620800, 264672648192, 264816623808, 264955547648, 265089419712,
  265218240000, 265342008512, 265460725248, 265574390208, 265683003392, 265786564800, 265885074432, 265978532288, 266066938368, 266150292672,
  266228595200, 266301845952, 266370044928, 266433192128, 266491287552, 266544331200, 266592323072, 266635263168, 266673151488, 266705988032,
  266733772800, 266756505792, 266774187008, 266786816448, 266794394112, 266796920000, 266794394112, 266786816448, 266774187008, 266756505792,
  266733772800, 266705988032, 266673151488, 266635263168, 266592323072, 266544331200, 266491287552, 266433192128, 266370044928, 266301845952,
  266228595200, 266150292672, 266066938368, 265978532288, 265885074432, 265786564800, 265683003392, 265574390208, 265460725248, 265342008512,
  265218240000, 265089419712, 264955547648, 264816623808, 264672648192, 264523620800, 264369541632, 264210410688, 264046227968, 263876993472,
  263702707200, 263523369152, 263338979328, 263149537728, 262955044352, 262755499200, 262550902272, 262341253568, 262126553088, 261906800832,
  261681996800, 261452140992, 261217233408, 260977274048, 260732262912, 260482200000, 260227085312, 259966918848, 259701700608, 259431430592,
  259156108800, 258875735232, 258590309888, 258299832768, 258004303872, 257703723200, 257398090752, 257087406528, 256771670528, 256450882752,
  256125043200, 255794151872, 255458208768, 255117213888, 254771167232, 254420068800, 254063918592, 253702716608, 253336462848, 252965157312,
  252588800000, 252207390912, 251820930048, 251429417408, 251032852992, 250631236800, 250224568832, 249812849088, 249396077568, 248974254272,
  248547379200, 248115452352, 247678473728, 247236443328, 246789361152, 246337227200, 245880041472, 245417803968, 244950514688, 244478173632,
  244000780800, 243518336192, 243030839808, 242538291648, 242040691712, 241538040000, 241030336512, 240517581248, 239999774208, 239476915392,
  238949004800, 238416042432, 237878028288, 237334962368, 236786844672, 236233675200, 235675453952, 235112180928, 234543856128, 233970479552,
  233392051200, 232808571072, 232220039168, 231626455488, 231027820032, 230424132800, 229815393792, 229201603008, 228582760448, 227958866112,
  227329920000, 226695922112, 226056872448, 225412771008, 224763617792, 224109412800, 223450156032, 222785847488, 222116487168, 221442075072,
  220762611200, 220078095552, 219388528128, 218693908928, 217994237952, 217289515200, 216579740672, 215864914368, 215145036288, 214420106432,
  213690124800, 212955091392, 212215006208, 211469869248, 210719680512, 209964440000, 209204147712, 208438803648, 207668407808, 206892960192,
  206112460800, 205326909632, 204536306688, 203740651968, 202939945472, 202134187200, 201323377152, 200507515328, 199686601728, 198860636352,
  198029619200, 197193550272, 196352429568, 195506257088, 194655032832, 193798756800, 192937428992, 192071049408, 191199618048, 190323134912,
  189441600000, 188555013312, 187663374848, 186766684608, 185864942592, 184958148800, 184046303232, 183129405888, 182207456768, 181280455872,
  180348403200, 179411298752, 178469142528, 177521934528, 176569674752, 175612363200, 174649999872, 173682584768, 172710117888, 171732599232,
  170750028800, 169762406592, 168769732608, 167772006848, 166769229312, 165761400000, 164748518912, 163730586048, 162707601408, 161679564992,
  160646476800, 159608336832, 158565145088, 157516901568, 156463606272, 155405259200, 154341860352, 153273409728, 152199907328, 151121353152,
  150037747200, 148949089472, 147855379968, 146756618688, 145652805632, 144543940800, 143430024192, 142311055808, 141187035648, 140057963712,
  138923840000, 137784664512, 136640437248, 135491158208, 134336827392, 133177444800, 132013010432, 130843524288, 129668986368, 128489396672,
  127304755200, 126115061952, 124920316928, 123720520128, 122515671552, 121305771200, 120090819072, 118870815168, 117645759488, 116415652032,
  115180492800, 113940281792, 112695019008, 111444704448, 110189338112, 108928920000, 107663450112, 106392928448, 105117355008, 103836729792,
  102551052800, 101260324032, 99964543488, 98663711168, 97357827072, 96046891200, 94730903552, 93409864128, 92083772928, 90752629952,
  89416435200, 88075188672, 86728890368, 85377540288, 84021138432, 82659684800, 81293179392, 79921622208, 78545013248, 77163352512,
  75776640000, 74384875712, 72988059648, 71586191808, 70179272192, 68767300800, 67350277632, 65928202688, 64501075968, 63068897472,
  61631667200, 60189385152, 58742051328, 57289665728, 55832228352, 54369739200, 52902198272, 51429605568, 49951961088, 48469264832,
  46981516800, 45488716992, 43990865408, 42487962048, 40980006912, 39467000000, 37948941312, 36425830848, 34897668608, 33364454592,
  31826188800, 30282871232, 28734501888, 27181080768, 25622607872, 24059083200, 22490506752, 20916878528, 19338198528, 17754466752,
  16165683200, 14571847872, 12972960768, 11369021888, 9760031232, 8145988800, 6526894592, 4902748608, 3273550848, 1639301312,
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
[0, 234357122, 467994769, 700912942, 933111643, 1164590872, 1395350630, 1625390918, 1854711737, 2083313087,
  2311194969, 2538357382, 2764800327, 2990523804, 3215527812, 3439812351, 3663377421, 3886223020, 4108349148, 4329755803,
  4550442985, 4770410692, 4989658922, 5208187673, 5425996944, 5643086733, 5859457037, 6075107854, 6290039182, 6504251018,
  6717743359, 6930516203, 7142569547, 7353903388, 7564517723, 7774412549, 7983587862, 8192043660, 8399779939, 8606796696,
  8813093928, 9018671631, 9223529802, 9427668438, 9631087535, 9833787091, 10035767102, 10237027565, 10437568477, 10637389835,
  10836491636, 11034873878, 11232536557, 11429479671, 11625703218, 11821207195, 12015991601, 12210056433, 12403401690, 12596027370,
  12787933471, 12979119992, 13169586933, 13359334292, 13548362069, 13736670264, 13924258876, 14111127906, 14297277354, 14482707221,
  14667417507, 14851408214, 15034679343, 15217230896, 15399062875, 15580175283, 15760568121, 15940241393, 16119195102, 16297429251,
  16474943843, 16651738883, 16827814375, 17003170324, 17177806734, 17351723610, 17524920958, 17697398783, 17869157090, 18040195886,
  18210515178, 18380114971, 18548995273, 18717156090, 18884597429, 19051319298, 19217321704, 19382604655, 19547168158, 19711012222,
  19874136854, 20036542062, 20198227854, 20359194239, 20519441224, 20678968817, 20837777027, 20995865861, 21153235328, 21309885435,
  21465816189, 21621027598, 21775519670, 21929292411, 22082345827, 22234679925, 22386294711, 22537190190, 22687366367, 22836823246,
  22985560831, 23133579125, 23280878131, 23427457850, 23573318284, 23718459432, 23862881293, 24006583865, 24149567145, 24291831128,
  24433375809, 24574201180, 24714307233, 24853693958, 24992361342, 25130309372, 25267538033, 25404047308, 25539837180, 25674907630,
  25809258639, 25942890187, 26075802252, 26207994813, 26339467849, 26470221337, 26600255254, 26729569579, 26858164288, 26986039360,
  27113194772, 27239630502, 27365346529, 27490342832, 27614619390, 27738176183, 27861013192, 27983130398, 28104527783, 28225205330,
  28345163024, 28464400849, 28582918791, 28700716838, 28817794977, 28934153198, 29049791491, 29164709848, 29278908262, 29392386727,
  29505145239, 29617183795, 29728502393, 29839101033, 29948979716, 30058138444, 30166577221, 30274296053, 30381294948, 30487573913,
  30593132960, 30697972099, 30802091344, 30905490710, 31008170212, 31110129869, 31211369699, 31311889723, 31411689963, 31510770442,
  31609131185, 31706772217, 31803693565, 31899895258, 31995377326, 32090139798, 32184182707, 32277506085, 32370109965, 32461994382,
  32553159372, 32643604970, 32733331213, 32822338139, 32910625786, 32998194192, 33085043397, 33171173440, 33256584360, 33341276197,
  33425248991, 33508502783, 33591037612, 33672853517, 33753950538, 33834328714, 33913988083, 33992928683, 34071150551, 34148653724,
  34225438236, 34301504122, 34376851415, 34451480146, 34525390345, 34598582040, 34671055258, 34742810024, 34813846360, 34884164286,
  34953763820, 35022644976, 35090807767, 35158252203, 35224978289, 35290986028, 35356275418, 35420846455, 35484699130, 35547833430,
  35610249336, 35671946826, 35732925873, 35793186443, 35852728498, 35911551992, 35969656875, 36027043089, 36083710569, 36139659243,
  36194889030, 36249399843, 36303191584, 36356264148, 36408617418, 36460251268, 36511165561, 36561360148, 36610834867, 36659589544,
  36707623991, 36754938003, 36801531360, 36847403823, 36892555172, 36936985206, 36980693740, 37023680605, 37065945649, 37107488735,
  37148309747, 37188408580, 37227785143, 37266439360, 37304371169, 37341580521, 37378067381, 37413831727, 37448873549, 37483192849,
  37516789640, 37549663948, 37581815808, 37613245267, 37643952383, 37673937221, 37703199857, 37731740376, 37759558872, 37786655448,
  37813030213, 37838683284, 37863614786, 37887824851, 37911313617, 37934081229, 37956127838, 37977453599, 37998058673, 38017943226,
  38037107428, 38055551454, 38073275481, 38090279691, 38106564273, 38122129430, 38136975364, 38151102281, 38164510386, 38177199885,
  38189170984, 38200423889, 38210958806, 38220775944, 38229875511, 38238257713, 38245922753, 38252870832, 38259102148, 38264616896,
  38269415266, 38273497447, 38276863621, 38279513966, 38281448656, 38282667859, 38283171737, 38282960446, 38282034136, 38280392953,
  38278037037, 38274966518, 38271181519, 38266682153, 38261468524, 38255540728, 38248898849, 38241542962, 38233473130, 38224689404,
  38215191824, 38204980418, 38194055200, 38182416171, 38170063319, 38156996619, 38143216027, 38128721486, 38113512921, 38097590241,
  38080953338, 38063602083, 38045536332, 38026755918, 38007260655, 37987050336, 37966124732, 37944483592, 37922126640, 37899053576,
  37875264074, 37850757782, 37825534320, 37799593281, 37772934226, 37745556688, 37717460166, 37688644126, 37659107999, 37628851179,
  37597873022, 37566172842, 37533749913, 37500603463, 37466732676, 37432136686, 37396814576, 37360765375, 37323988055, 37286481526,
  37248244635, 37209276160, 37169574804, 37129139193, 37087967868, 37046059277, 37003411769, 36960023583, 36915892838, 36871017517,
  36825395450, 36779024293, 36731901492, 36684029169, 36635409492, 36586044509, 36535936107, 36485086218, 36433496738, 36381170246,
  36328107960, 36274311707, 36219783276, 36164524419, 36108536851, 36051822249, 35994382254, 35936218468, 35877332411, 35817725610,
  35757399556, 35696355701, 35634595461, 35572120211, 35508931243, 35445029858, 35380417318, 35315094847, 35249063631, 35182324767,
  35114879363, 35046728489, 34977873174, 34908314408, 34838053142, 34767090286, 34695426711, 34623063193, 34550000522, 34476239447,
  34401780675, 34326624872, 34250772662, 34174225302, 34096984564, 34019050814, 33940424487, 33861105860, 33781095164, 33700392705,
  33618998624, 33536913017, 33454136663, 33370669558, 33286511650, 33201662839, 33116122977, 33029891866, 32942969258, 32855354987,
  32767048702, 32678049999, 32588358422, 32497973600, 32406894966, 32315121898, 32222653862, 32129490119, 32035630316, 31941073742,
  31845819473, 31749866523, 31653213843, 31555860319, 31457804931, 31359046428, 31259583491, 31159414729, 31058538678, 30956953974,
  30854658999, 30751652059, 30647931377, 30543495358, 30438342196, 30332469594, 30225875586, 30118558017, 30010514463, 29901742717,
  29792240127, 29682004335, 29571032426, 29459321673, 29346869148, 29233671784, 29119726417, 29005029719, 28889578193, 28773368222,
  28656396037, 28538657708, 28420149154, 28300866075, 28180804175, 28059958764, 27938324944, 27815897596, 27692671366, 27568640648,
  27443799571, 27318141976, 27191661402, 27064351057, 26936203883, 26807212323, 26677368404, 26546663698, 26415089276, 26282635657,
  26149292753, 26015049795, 25879895286, 25743816808, 25606800955, 25468833176, 25329897574, 25189976664, 25049051003, 24907098748,
  24764094989, 24620010028, 24475449419, 24330421084, 24184911644, 24038902114, 23892400437, 23745403731, 23598002692, 23450023019,
  23301544998, 23152565618, 23003081826, 22853090526, 22702588580, 22551572807, 22400039980, 22247980925, 22095398229, 21942288523,
  21788648391, 21634474365, 21479762925, 21324504310, 21168701092, 21012349589, 20855446076, 20697986745, 20539961274, 20381372222,
  20222215625, 20062487427, 19902183520, 19741299729, 19579831811, 19417775449, 19255119329, 19091865924, 18928010697, 18763549028,
  18598476217, 18432787483, 18266565732, 18099879342, 17932546974, 17764578241, 17595952864, 17426665343, 17256725465, 17086112142,
  16914819580, 16742936897, 16570362899, 16397091406, 16223116142, 16048430670, 15873028434, 15696902756, 15520063934, 15342487806,
  15164167250, 14985094950, 14805281460, 14624701101, 14443346083, 14261227113, 14078317254, 13894665699, 13710225589, 13524968669,
  13338885933, 13151968103, 12964205683, 12775609783, 12586149492, 12395814528, 12204594351, 12012478080, 11819477027, 11625557177,
  11430706675, 11234913332, 11038198890, 10840534199, 10641853876, 10442198469, 10241541506, 10039845872, 9837137426, 9633356008,
  9428537042, 9222606132, 9015584480, 8807443294, 8598161752, 8387723943, 8176105594, 7963281228, 7749231947, 7533934117,
  7317363239, 7099495587, 6880298852, 6659768996, 6437850689, 6214512103, 5989719678, 5763437681, 5535627917, 5306250607,
  5075262195, 4842617256, 4608266451, 4372168334, 4134251041, 3894452773, 3652706503, 3408938708, 3163068699, 2915008050,
  2664658201, 2411913590, 2156643123, 1898705836, 1637939625, 1374154906, 1107129157, 836590718, 562207810, 283559968,
  0]

private def eVec130 : List Nat :=
[0, 6587906, 13162087, 19722409, 26268744, 32800959, 39318927, 45822517, 52311602, 58786054,
  65245745, 71690549, 78120341, 84534994, 90934385, 97318389, 103686883, 110039744, 116376850, 122698079,
  129003311, 135292425, 141565302, 147821823, 154061868, 160285322, 166492066, 172681984, 178854960, 185010880,
  191149628, 197271091, 203375157, 209461711, 215530643, 221581841, 227615195, 233630595, 239627931, 245607096,
  251567980, 257510478, 263434482, 269339887, 275226587, 281094478, 286943456, 292773418, 298584261, 304375884,
  310148185, 315901064, 321634421, 327348157, 333042175, 338716375, 344370661, 350004936, 355619106, 361213075,
  366786748, 372340033, 377872836, 383385065, 388876629, 394347437, 399797398, 405226424, 410634426, 416021315,
  421387005, 426731408, 432054440, 437356014, 442636046, 447894453, 453131151, 458346059, 463539093, 468710174,
  473859222, 478986155, 484090897, 489173368, 494233491, 499271189, 504286387, 509279009, 514248980, 519196227,
  524120676, 529022255, 533900892, 538756517, 543589057, 548398445, 553184610, 557947485, 562687003, 567403095,
  572095697, 576764743, 581410167, 586031906, 590629897, 595204077, 599754384, 604280757, 608783135, 613261459,
  617715669, 622145706, 626551514, 630933035, 635290213, 639622992, 643931317, 648215134, 652474389, 656709030,
  660919004, 665104259, 669264746, 673400413, 677511212, 681597094, 685658010, 689693913, 693704756, 697690494,
  701651081, 705586472, 709496624, 713381493, 717241036, 721075211, 724883978, 728667295, 732425122, 736157421,
  739864152, 743545279, 747200763, 750830568, 754434659, 758013000, 761565557, 765092297, 768593186, 772068193,
  775517285, 778940432, 782337604, 785708771, 789053905, 792372978, 795665963, 798932833, 802173561, 805388124,
  808576497, 811738656, 814874578, 817984241, 821067624, 824124705, 827155465, 830159884, 833137943, 836089625,
  839014913, 841913789, 844786238, 847632245, 850451795, 853244875, 856011472, 858751573, 861465166, 864152242,
  866812789, 869446798, 872054261, 874635168, 877189513, 879717289, 882218489, 884693108, 887141142, 889562587,
  891957438, 894325693, 896667351, 898982409, 901270867, 903532725, 905767983, 907976643, 910158707, 912314176,
  914443054, 916545345, 918621054, 920670184, 922692743, 924688735, 926658169, 928601052, 930517391, 932407196,
  934270476, 936107241, 937917502, 939701269, 941458555, 943189371, 944893731, 946571649, 948223138, 949848213,
  951446890, 953019183, 954565111, 956084689, 957577935, 959044867, 960485503, 961899864, 963287968, 964649837,
  965985489, 967294948, 968578234, 969835370, 971066380, 972271285, 973450111, 974602881, 975729621, 976830356,
  977905111, 978953914, 979976790, 980973768, 981944875, 982890139, 983809590, 984703256, 985571167, 986413353,
  987229845, 988020674, 988785872, 989525469, 990239500, 990927995, 991590990, 992228517, 992840610, 993427304,
  993988634, 994524635, 995035343, 995520793, 995981024, 996416073, 996825978, 997210780, 997570519, 997905238,
  998214977, 998499780, 998759692, 998994757, 999205021, 999390530, 999551330, 999687471, 999799001, 999885968,
  999948423, 999986417, 1000000000, 999989225, 999954145, 999894812, 999811281, 999703607, 999571843, 999416046,
  999236273, 999032579, 998805022, 998553661, 998278553, 997979758, 997657334, 997311342, 996941842, 996548895,
  996132563, 995692906, 995229987, 994743869, 994234615, 993702288, 993146952, 992568671, 991967509, 991343532,
  990696805, 990027394, 989335363, 988620781, 987883713, 987124226, 986342388, 985538266, 984711927, 983863441,
  982992874, 982100297, 981185777, 980249383, 979291186, 978311254, 977309658, 976286467, 975241752, 974175583,
  973088030, 971979164, 970849057, 969697779, 968525402, 967331996, 966117635, 964882388, 963626329, 962349529,
  961052061, 959733996, 958395407, 957036366, 955656946, 954257220, 952837259, 951397138, 949936929, 948456705,
  946956539, 945436504, 943896673, 942337119, 940757916, 939159137, 937540855, 935903144, 934246077, 932569727,
  930874167, 929159472, 927425715, 925672968, 923901306, 922110802, 920301529, 918473560, 916626970, 914761831,
  912878217, 910976201, 909055857, 907117256, 905160474, 903185582, 901192654, 899181764, 897152983, 895106385,
  893042043, 890960029, 888860417, 886743278, 884608686, 882456713, 880287432, 878100914, 875897231, 873676457,
  871438664, 869183922, 866912304, 864623939, 862318958, 859997487, 857659652, 855305582, 852935399, 850549227,
  848147191, 845729412, 843296011, 840847108, 838382823, 835903273, 833408577, 830898850, 828374208, 825834767,
  823280640, 820711939, 818128778, 815531266, 812919516, 810293635, 807653733, 804999918, 802332297, 799650976,
  796956059, 794247653, 791525861, 788790785, 786042527, 783281190, 780506874, 777719679, 774919703, 772107045,
  769281803, 766444073, 763593951, 760731534, 757856915, 754970187, 752071446, 749160782, 746238287, 743304053,
  740358170, 737400727, 734431813, 731451517, 728459927, 725457128, 722443207, 719418250, 716382342, 713335566,
  710278007, 707209748, 704130870, 701041456, 697941586, 694831341, 691710801, 688580044, 685439151, 682288197,
  679127262, 675956421, 672775751, 669585327, 666385225, 663175519, 659956282, 656727589, 653489512, 650242122,
  646985493, 643719694, 640444796, 637160869, 633867984, 630566208, 627255610, 623936257, 620608219, 617271560,
  613926347, 610572647, 607210524, 603840043, 600461269, 597074265, 593679095, 590275821, 586864506, 583445212,
  580017999, 576582930, 573140064, 569689461, 566231181, 562765283, 559291826, 555810867, 552322465, 548826676,
  545323557, 541813166, 538295557, 534770786, 531238909, 527699980, 524154053, 520601182, 517041421, 513474822,
  509901439, 506321323, 502734525, 499141099, 495541094, 491934561, 488321550, 484702111, 481076294, 477444148,
  473805721, 470161062, 466516403, 462871744, 459227085, 455582426, 451937767, 448293108, 444648449, 441003790,
  437359131, 433714472, 430069813, 426425154, 422780495, 419135836, 415491177, 411846518, 408201859, 404557200,
  400912541, 397267882, 393623223, 389978564, 386333905, 382689246, 379044587, 375399928, 371755269, 368110610,
  364465951, 360821292, 357176633, 353531974, 349887315, 346242656, 342597997, 338953338, 335308679, 331664020,
  328019361, 324374702, 320730043, 317085384, 313440725, 309796066, 306151407, 302506748, 298862089, 295217430,
  291572771, 287928112, 284283453, 280638794, 276994135, 273349476, 269704817, 266060158, 262415499, 258770840,
  255126181, 251481522, 247836863, 244192204, 240547545, 236902886, 233258227, 229613568, 225968909, 222324250,
  218679591, 215034932, 211390273, 207745614, 204100955, 200456296, 196811637, 193166978, 189522319, 185877660,
  182233000, 178588340, 174943680, 171299020, 167654360, 164009700, 160365040, 156720380, 153075720, 149431060,
  145786400, 142141740, 138497080, 134852420, 131207760, 127563100, 123918440, 120273780, 116629120, 112984460,
  109339800, 105695140, 102050480, 98405820, 94761160, 91116500, 87471840, 83827180, 80182520, 76537860,
  72893200, 69248540, 65603880, 61959220, 58314560, 54669900, 51025240, 47380580, 43735920, 40091260,
  36446600, 32801940, 29157280, 25512620, 21867960, 18223300, 14578640, 10933980, 7289320, 3644660,
  0]

private def u130 : List Nat :=
[0, 234357123, 467994770, 700912943, 933111644, 1164590873, 1395350631, 1625390919, 1854711738, 2083313088,
  2311194971, 2538357384, 2764800329, 2990523806, 3215527814, 3439812353, 3663377423, 3886223022, 4108349150, 4329755805,
  4550442988, 4770410695, 4989658925, 5208187676, 5425996947, 5643086736, 5859457040, 6075107857, 6290039185, 6504251021,
  6717743363, 6930516207, 7142569551, 7353903392, 7564517727, 7774412553, 7983587866, 8192043664, 8399779943, 8606796700,
  8813093933, 9018671636, 9223529807, 9427668443, 9631087540, 9833787096, 10035767107, 10237027570, 10437568482, 10637389840,
  10836491641, 11034873884, 11232536563, 11429479677, 11625703224, 11821207201, 12015991607, 12210056439, 12403401696, 12596027376,
  12787933477, 12979119998, 13169586940, 13359334299, 13548362076, 13736670271, 13924258883, 14111127913, 14297277361, 14482707228,
  14667417514, 14851408221, 15034679350, 15217230903, 15399062883, 15580175291, 15760568129, 15940241401, 16119195110, 16297429259,
  16474943851, 16651738891, 16827814383, 17003170332, 17177806742, 17351723618, 17524920967, 17697398792, 17869157099, 18040195895,
  18210515187, 18380114980, 18548995282, 18717156099, 18884597438, 19051319307, 19217321713, 19382604664, 19547168168, 19711012232,
  19874136864, 20036542072, 20198227864, 20359194249, 20519441234, 20678968827, 20837777037, 20995865871, 21153235338, 21309885445,
  21465816199, 21621027608, 21775519681, 21929292422, 22082345838, 22234679936, 22386294722, 22537190201, 22687366378, 22836823257,
  22985560842, 23133579136, 23280878142, 23427457861, 23573318295, 23718459443, 23862881304, 24006583877, 24149567157, 24291831140,
  24433375821, 24574201192, 24714307245, 24853693970, 24992361354, 25130309384, 25267538045, 25404047320, 25539837192, 25674907642,
  25809258651, 25942890199, 26075802264, 26207994826, 26339467862, 26470221350, 26600255267, 26729569592, 26858164301, 26986039373,
  27113194785, 27239630515, 27365346542, 27490342845, 27614619403, 27738176196, 27861013205, 27983130411, 28104527796, 28225205343,
  28345163037, 28464400862, 28582918805, 28700716852, 28817794991, 28934153212, 29049791505, 29164709862, 29278908276, 29392386741,
  29505145253, 29617183809, 29728502407, 29839101047, 29948979730, 30058138458, 30166577235, 30274296067, 30381294962, 30487573927,
  30593132974, 30697972113, 30802091358, 30905490724, 31008170227, 31110129884, 31211369714, 31311889738, 31411689978, 31510770457,
  31609131200, 31706772232, 31803693580, 31899895273, 31995377341, 32090139813, 32184182722, 32277506100, 32370109980, 32461994397,
  32553159387, 32643604985, 32733331228, 32822338154, 32910625801, 32998194207, 33085043412, 33171173455, 33256584375, 33341276212,
  33425249006, 33508502798, 33591037628, 33672853533, 33753950554, 33834328730, 33913988099, 33992928699, 34071150567, 34148653740,
  34225438252, 34301504138, 34376851431, 34451480162, 34525390361, 34598582056, 34671055274, 34742810040, 34813846376, 34884164302,
  34953763836, 35022644992, 35090807783, 35158252219, 35224978305, 35290986044, 35356275434, 35420846471, 35484699146, 35547833446,
  35610249352, 35671946842, 35732925889, 35793186459, 35852728514, 35911552008, 35969656891, 36027043105, 36083710585, 36139659259,
  36194889046, 36249399859, 36303191600, 36356264164, 36408617434, 36460251284, 36511165577, 36561360164, 36610834883, 36659589560,
  36707624007, 36754938019, 36801531376, 36847403839, 36892555188, 36936985222, 36980693756, 37023680621, 37065945665, 37107488751,
  37148309763, 37188408596, 37227785159, 37266439376, 37304371185, 37341580537, 37378067397, 37413831743, 37448873565, 37483192865,
  37516789656, 37549663964, 37581815824, 37613245283, 37643952399, 37673937237, 37703199873, 37731740392, 37759558888, 37786655464,
  37813030229, 37838683300, 37863614802, 37887824867, 37911313633, 37934081245, 37956127854, 37977453615, 37998058689, 38017943242,
  38037107444, 38055551470, 38073275497, 38090279707, 38106564289, 38122129446, 38136975380, 38151102297, 38164510402, 38177199901,
  38189171000, 38200423905, 38210958822, 38220775960, 38229875527, 38238257729, 38245922769, 38252870848, 38259102164, 38264616912,
  38269415282, 38273497463, 38276863637, 38279513982, 38281448672, 38282667875, 38283171753, 38282960462, 38282034152, 38280392969,
  38278037053, 38274966534, 38271181535, 38266682169, 38261468540, 38255540744, 38248898865, 38241542978, 38233473146, 38224689420,
  38215191840, 38204980434, 38194055216, 38182416187, 38170063335, 38156996635, 38143216043, 38128721502, 38113512937, 38097590257,
  38080953354, 38063602099, 38045536348, 38026755934, 38007260671, 37987050352, 37966124748, 37944483607, 37922126655, 37899053591,
  37875264089, 37850757797, 37825534335, 37799593296, 37772934241, 37745556703, 37717460181, 37688644141, 37659108014, 37628851194,
  37597873037, 37566172857, 37533749928, 37500603478, 37466732691, 37432136701, 37396814591, 37360765390, 37323988070, 37286481541,
  37248244650, 37209276175, 37169574819, 37129139208, 37087967883, 37046059292, 37003411784, 36960023598, 36915892853, 36871017531,
  36825395464, 36779024307, 36731901506, 36684029183, 36635409506, 36586044523, 36535936121, 36485086232, 36433496752, 36381170260,
  36328107974, 36274311721, 36219783290, 36164524433, 36108536865, 36051822263, 35994382268, 35936218482, 35877332425, 35817725624,
  35757399570, 35696355715, 35634595475, 35572120225, 35508931257, 35445029871, 35380417331, 35315094860, 35249063644, 35182324780,
  35114879376, 35046728502, 34977873187, 34908314421, 34838053155, 34767090299, 34695426724, 34623063206, 34550000535, 34476239460,
  34401780688, 34326624885, 34250772675, 34174225315, 34096984577, 34019050827, 33940424500, 33861105872, 33781095176, 33700392717,
  33618998636, 33536913029, 33454136675, 33370669570, 33286511662, 33201662851, 33116122989, 33029891878, 32942969270, 32855354999,
  32767048714, 32678050011, 32588358434, 32497973612, 32406894978, 32315121910, 32222653874, 32129490131, 32035630327, 31941073753,
  31845819484, 31749866534, 31653213854, 31555860330, 31457804942, 31359046439, 31259583502, 31159414740, 31058538689, 30956953985,
  30854659010, 30751652070, 30647931388, 30543495369, 30438342207, 30332469605, 30225875597, 30118558027, 30010514473, 29901742727,
  29792240137, 29682004345, 29571032436, 29459321683, 29346869158, 29233671794, 29119726427, 29005029729, 28889578203, 28773368232,
  28656396047, 28538657718, 28420149164, 28300866085, 28180804185, 28059958774, 27938324953, 27815897605, 27692671375, 27568640657,
  27443799580, 27318141985, 27191661411, 27064351066, 26936203892, 26807212332, 26677368413, 26546663707, 26415089285, 26282635666,
  26149292762, 26015049804, 25879895295, 25743816816, 25606800963, 25468833184, 25329897582, 25189976672, 25049051011, 24907098756,
  24764094997, 24620010036, 24475449427, 24330421092, 24184911652, 24038902122, 23892400445, 23745403739, 23598002700, 23450023027,
  23301545005, 23152565625, 23003081833, 22853090533, 22702588587, 22551572814, 22400039987, 22247980932, 22095398236, 21942288530,
  21788648398, 21634474372, 21479762932, 21324504317, 21168701099, 21012349596, 20855446083, 20697986752, 20539961280, 20381372228,
  20222215631, 20062487433, 19902183526, 19741299735, 19579831817, 19417775455, 19255119335, 19091865930, 18928010703, 18763549034,
  18598476223, 18432787489, 18266565738, 18099879348, 17932546980, 17764578246, 17595952869, 17426665348, 17256725470, 17086112147,
  16914819585, 16742936902, 16570362904, 16397091411, 16223116147, 16048430675, 15873028439, 15696902761, 15520063939, 15342487811,
  15164167255, 14985094955, 14805281464, 14624701105, 14443346087, 14261227117, 14078317258, 13894665703, 13710225593, 13524968673,
  13338885937, 13151968107, 12964205687, 12775609787, 12586149496, 12395814532, 12204594355, 12012478084, 11819477031, 11625557180,
  11430706678, 11234913335, 11038198893, 10840534202, 10641853879, 10442198472, 10241541509, 10039845875, 9837137429, 9633356011,
  9428537045, 9222606135, 9015584483, 8807443297, 8598161755, 8387723946, 8176105596, 7963281230, 7749231949, 7533934119,
  7317363241, 7099495589, 6880298854, 6659768998, 6437850691, 6214512105, 5989719680, 5763437683, 5535627919, 5306250609,
  5075262197, 4842617258, 4608266453, 4372168335, 4134251042, 3894452774, 3652706504, 3408938709, 3163068700, 2915008051,
  2664658202, 2411913591, 2156643124, 1898705837, 1637939626, 1374154907, 1107129158, 836590719, 562207811, 283559969,
  0]

private def c169_out : List Nat :=
[0, 204996977, 409369958, 613118764, 816243216, 1018743137, 1220618352, 1421868686, 1622493967, 1822494023,
  2021868685, 2220617784, 2418741153, 2616238627, 2813110042, 3009355236, 3204974049, 3399966322, 3594331897, 3788070619,
  3981182334, 4173666890, 4365524136, 4556753924, 4747356106, 4937330538, 5126677076, 5315395578, 5503485904, 5690947917,
  5877781480, 6063986458, 6249562719, 6434510132, 6618828568, 6802517899, 6985578000, 7168008748, 7349810021, 7530981698,
  7711523662, 7891435796, 8070717986, 8249370119, 8427392085, 8604783774, 8781545078, 8957675892, 9133176113, 9308045638,
  9482284367, 9655892202, 9828869045, 10001214802, 10172929379, 10344012684, 10514464627, 10684285120, 10853474076, 11022031410,
  11189957038, 11357250878, 11523912851, 11689942877, 11855340879, 12020106782, 12184240511, 12347741994, 12510611159, 12672847936,
  12834452257, 12995424055, 13155763264, 13315469820, 13474543659, 13632984719, 13790792939, 13947968259, 14104510621, 14260419967,
  14415696240, 14570339385, 14724349347, 14877726072, 15030469507, 15182579600, 15334056300, 15484899555, 15635109316, 15784685533,
  15933628158, 16081937142, 16229612437, 16376653995, 16523061769, 16668835712, 16813975777, 16958481918, 17102354088, 17245592241,
  17388196330, 17530166308, 17671502129, 17812203745, 17952271109, 18091704173, 18230502889, 18368667208, 18506197080, 18643092455,
  18779353282, 18914979509, 19049971083, 19184327950, 19318050054, 19451137339, 19583589747, 19715407219, 19846589694, 19977137108,
  20107049398, 20236326496, 20364968334, 20492974841, 20620345943, 20747081565, 20873181628, 20998646051, 21123474750, 21247667638,
  21371224623, 21494145612, 21616430506, 21738079204, 21859091599, 21979467581, 22099207035, 22218309840, 22336775872, 22454605000,
  22571797087, 22688351990, 22804269559, 22919549638, 23034192063, 23148196661, 23261563250, 23374291659, 23486381730, 23597833320,
  23708646293, 23818820526, 23928355904, 24037252322, 24145509685, 24253127907, 24360106910, 24466446626, 24572146996, 24677207969,
  24781629502, 24885411561, 24988554120, 25091057160, 25192920670, 25294144647, 25394729096, 25494674027, 25593979458, 25692645415,
  25790671930, 25888059042, 25984806798, 26080915250, 26176384455, 26271214478, 26365405389, 26458957263, 26551870181, 26644144229,
  26735779498, 26826776084, 26917134088, 27006853616, 27095934777, 27184377687, 27272182464, 27359349232, 27445878118, 27531769253,
  27617022771, 27701638810, 27785617514, 27868959027, 27951663498, 28033731077, 28115161918, 28195956177, 28276114013, 28355635587,
  28434521062, 28512770604, 28590384380, 28667362560, 28743705314, 28819412814, 28894485235, 28968922751, 29042725538, 29115893773,
  29188427633, 29260327296, 29331592941, 29402224747, 29472222893, 29541587558, 29610318921, 29678417161, 29745882456, 29812714983,
  29878914920, 29944482442, 30009417724, 30073720940, 30137392262, 30200431862, 30262839911, 30324616586, 30385762060, 30446276504,
  30506160087, 30565412974, 30624035327, 30682027306, 30739389066, 30796120762, 30852222545, 30907694561, 30962536954, 31016749861,
  31070333415, 31123287745, 31175612975, 31227309224, 31278376604, 31328815223, 31378625184, 31427806583, 31476359509, 31524284047,
  31571580274, 31618248263, 31664288079, 31709699782, 31754483422, 31798639042, 31842166677, 31885066355, 31927338094, 31968981905,
  32009997788, 32050385734, 32090145725, 32129277734, 32167781723, 32205657643, 32242905436, 32279525033, 32315516352, 32350879301,
  32385613774, 32419719654, 32453196810, 32486045098, 32518264362, 32549854429, 32580815113, 32611146213, 32640847512, 32669918778,
  32698359762, 32726170197, 32753349799, 32779898265, 32805815274, 32831100485, 32855753537, 32879774048, 32903161614, 32925915808,
  32948036181, 32969522257, 32990373535, 33010589487, 33030169558, 33049113163, 33067419687, 33085088482, 33102118867, 33118510125,
  33134261503, 33149372207, 33163841401, 33177668205, 33190851691, 33203390882, 33215284745, 33226532189, 33237132058, 33247083128,
  33256384098, 33265033580, 33273030093, 33280372044, 33287057708, 33293088663, 33298466832, 33303194288, 33307272533, 33310703050,
  33313487276, 33315626654, 33317122609, 33317976545, 33318189847, 33317763854, 33316699912, 33314999347, 33312663466, 33309693556,
  33306090858, 33301856567, 33296991911, 33291498154, 33285376430, 33278627826, 33271253521, 33263254645, 33254632338, 33245387860,
  33235522253, 33225036510, 33213931633, 33202208662, 33189868558, 33176912263, 33163340699, 33149154766, 33134355346, 33118943330,
  33102919588, 33086284939, 33069040183, 33051186129, 33032723566, 33013653325, 32993976153, 32973692681, 32952803581, 32931309506,
  32909211642, 32886510135, 32863205606, 32839298654, 32814789857, 32789679771, 32763968931, 32737657848, 32710747013, 32683236858,
  32655127829, 32626420349, 32597114818, 32567211614, 32536711090, 32505613541, 32473919275, 32441628576, 32408741705, 32375258898,
  32341180328, 32306506184, 32271236629, 32235371801, 32198911814, 32161856755, 32124206686, 32085961644, 32047121597, 32007686530,
  31967656399, 31927031135, 31885810639, 31843994787, 31801583945, 31758578881, 31714979285, 31670784908, 31625995380, 31580610302,
  31534629335, 31488052016, 31440877852, 31393106880, 31344738537, 31295772228, 31246207323, 31196043158, 31145279035, 31093914219,
  31041948042, 30989379696, 30936208335, 30882433076, 30828053103, 30773067452, 30717475120, 30661275172, 30604466520, 30547048373,
  30489019668, 30430379180, 30371125638, 30311257724, 30250774072, 30189673389, 30127954206, 30065615004, 30002654208, 29939070190,
  29874861397, 29810026084, 29744562447, 29678468620, 29611742876, 29544383326, 29476387706, 29407754004, 29338480063, 29268563521,
  29198002180, 29126793502, 29054935171, 28982424445, 28909258724, 28835435252, 28760951167, 28685803529, 28609989271, 28533505195,
  28456348008, 28378514297, 28300000525, 28220803033, 28140917994, 28060341579, 27979069654, 27897097921, 27814421908, 27731036957,
  27646938212, 27562120610, 27476578860, 27390307431, 27303300534, 27215552167, 27127055939, 27037805129, 26947792658, 26857011053,
  26765452407, 26673108334, 26579969913, 26486027648, 26391271322, 26295689940, 26199271608, 26102003375, 26003871042, 25904858873,
  25804949242, 25704122095, 25602353286, 25500194936, 25397706884, 25294916376, 25191728991, 25088142926, 24984152092, 24879758914,
  24774961533, 24669758069, 24564146621, 24458120882, 24351683303, 24244831924, 24137564762, 24029879816, 23921770540, 23813230305,
  23704266154, 23594885212, 23485066869, 23374804266, 23264113951, 23152989031, 23041432046, 22929464686, 22817051175, 22704184369,
  22590866759, 22477105774, 22362889208, 22248214631, 22133079574, 22017481560, 21901418069, 21784891656, 21667899772, 21550434663,
  21432493673, 21314079390, 21195189125, 21075830798, 20955991028, 20835650827, 20714818135, 20593490068, 20471757318, 20349445582,
  20226635143, 20103322987, 19979506057, 19855181256, 19730345442, 19604995430, 19479127990, 19352733945, 19225815878, 19098370418,
  18970394144, 18841883586, 18712835220, 18583239281, 18453098337, 18322408703, 18191166650, 18059368366, 17927003524, 17794074680,
  17660577865, 17526509020, 17391864032, 17256638721, 17120828840, 16984430067, 16847431084, 16709834359, 16571635349, 16432829430,
  16293411897, 16153377964, 16012810531, 15871777970, 15730098938, 15587783041, 15444809995, 15301174293, 15156885716, 15011923170,
  14866280855, 14720047881, 14573123048, 14425500170, 14277172962, 14128134981, 13978379662, 13827900321, 13676707247, 13524776270,
  13372100260, 13218671892, 13064501712, 12909564030, 12753851047, 12597373462, 12440104327, 12282092824, 12123292084, 11963673840,
  11803229076, 11641948502, 11479822609, 11316862495, 11153037236, 10988336537, 10822749843, 10656266260, 10488897084, 10320608285,
  10151387991, 9981223997, 9810138027, 9638100912, 9465047251, 9291017572, 9115985381, 8939913543, 8762827893, 8584668248,
  8405470007, 8225158748, 8043755645, 7861231877, 7677566591, 7492743845, 7306739331, 7119527536, 6931089524, 6741401620,
  6550439281, 6358178736, 6164587626, 5969661861, 5773346053, 5575608312, 5376415014, 5175730353, 4973516057, 4769732261,
  4564335317, 4357279697, 4148515949, 3938002501, 3725667350, 3511448538, 3295278858, 3077084584, 2856784790, 2634290775,
  2409503653, 2182317472, 1952600660, 1720211656, 1484987589, 1246737851, 1005238488, 760215691, 511334101, 258166089,
  0]

private def c170_out : List Nat :=
[0, 198601029, 396595280, 593982676, 790763141, 986936601, 1182502981, 1377462208, 1571814209, 1765558913,
  1958696250, 2151226149, 2343148542, 2534463361, 2725170538, 2915270008, 3104761707, 3293645570, 3481921534, 3669589538,
  3856649520, 4043101421, 4228945183, 4414180748, 4598808059, 4782827061, 4966237700, 5149039923, 5331233678, 5512818914,
  5693795582, 5874163632, 6053923018, 6233073692, 6411615610, 6589548728, 6766873002, 6943588391, 7119694854, 7295192352,
  7470080846, 7644360299, 7818030674, 7991091936, 8163544051, 8335386987, 8506620711, 8677245192, 8847260401, 9016666308,
  9185462886, 9353650108, 9521227949, 9688196383, 9854555387, 10020304937, 10185445012, 10349975591, 10513896654, 10677208181,
  10839910155, 11002002558, 11163485373, 11324358585, 11484622179, 11644276140, 11803320456, 11961755113, 12119580100, 12276795405,
  12433401017, 12589396926, 12744783122, 12899559597, 13053726341, 13207283347, 13360230606, 13512568111, 13664295855, 13815413831,
  13965922032, 14115820452, 14265109085, 14413787925, 14561856965, 14709316200, 14856165623, 15002405228, 15148035009, 15293054960,
  15437465074, 15581265344, 15724455762, 15867036321, 16009007013, 16150367829, 16291118760, 16431259796, 16570790926, 16709712138,
  16848023421, 16985724761, 17122816145, 17259297557, 17395168980, 17530430397, 17665081789, 17799123136, 17932554416, 18065375606,
  18197586681, 18329187614, 18460178377, 18590558939, 18720329268, 18849489329, 18978039085, 19105978497, 19233307523, 19360026119,
  19486134238, 19611631829, 19736518840, 19860795214, 19984460892, 20107515811, 20229959904, 20351793101, 20473015328, 20593626505,
  20713626550, 20833015375, 20951792888, 21069958991, 21187513581, 21304456550, 21420787783, 21536507159, 21651614550, 21766109822,
  21879992833, 21993263433, 22105921463, 22217966755, 22329399150, 22440218500, 22550424668, 22660017528, 22768996965, 22877362872,
  22985115150, 23092253708, 23198778465, 23304689348, 23409986290, 23514669233, 23618738127, 23722192930, 23825033605, 23927260125,
  24028872468, 24129870619, 24230254570, 24330024320, 24429179874, 24527721243, 24625648444, 24722961500, 24819660441, 24915745302,
  25011216125, 25106072956, 25200315847, 25293944854, 25386960039, 25479361468, 25571149212, 25662323346, 25752883950, 25842831107,
  25932164905, 26020885436, 26108992795, 26196487081, 26283368397, 26369636849, 26455292547, 26540335604, 26624766134, 26708584256,
  26791790093, 26874383768, 26956365408, 27037735140, 27118493095, 27198639406, 27278174207, 27357097634, 27435409825, 27513110919,
  27590201056, 27666680379, 27742549030, 27817807153, 27892454893, 27966492395, 28039919805, 28112737269, 28184944933, 28256542944,
  28327531448, 28397910592, 28467680521, 28536841381, 28605393316, 28673336471, 28740670989, 28807397013, 28873514683, 28939024139,
  29003925520, 29068218962, 29131904600, 29194982567, 29257452997, 29319316027, 29380571792, 29441220424, 29501262051, 29560696799,
  29619524789, 29677746140, 29735360966, 29792369381, 29848771494, 29904567410, 29959757230, 30014341048, 30068318955, 30121691037,
  30174457374, 30226618041, 30278173107, 30329122636, 30379466686, 30429205309, 30478338550, 30526866448, 30574789035, 30622106339,
  30668818380, 30714925171, 30760426717, 30805323015, 30849614054, 30893299815, 30936380270, 30978855382, 31020725106, 31061989385,
  31102648155, 31142701341, 31182148858, 31220990611, 31259226493, 31296856388, 31333880167, 31370297689, 31406108802, 31441313340,
  31475911125, 31509901965, 31543285655, 31576061976, 31608230693, 31639791558, 31670744306, 31701088656, 31730824312, 31759950959,
  31788468266, 31816375882, 31843673438, 31870360546, 31896436797, 31921901761, 31946754988, 31970996004, 31994624311, 32017639388,
  32040040686, 32061827632, 32082999623, 32103556029, 32123496188, 32142819407, 32161524959, 32179612083, 32197079979, 32213927810,
  32230154695, 32245759711, 32260741887, 32275100201, 32288833579, 32301940888, 32314420931, 32326272443, 32337494082, 32348084424,
  32358041947, 32367365023, 32376051890, 32384104010, 32391522825, 32398310121, 32404467834, 32409997333, 32414899967, 32419177044,
  32422829876, 32425859758, 32428267965, 32430055754, 32431224338, 32431774937, 32431708751, 32431026963, 32429730737, 32427821191,
  32425299398, 32422166465, 32418423536, 32414071626, 32409111704, 32403544831, 32397372020, 32390594294, 32383212798, 32375228458,
  32366642155, 32357454777, 32347667252, 32337280431, 32326295145, 32314712205, 32302532404, 32289756514, 32276385319, 32262419583,
  32247860019, 32232707321, 32216962194, 32200625323, 32183697435, 32166179175, 32148071072, 32129373699, 32110087608, 32090213882,
  32069752571, 32048704199, 32027069267, 32004848256, 31982041627, 31958649818, 31934673247, 31910112310, 31884967347, 31859238711,
  31832926732, 31806031720, 31778553962, 31750493722, 31721851205, 31692626630, 31662820194, 31632432070, 31601462408, 31569911296,
  31537778836, 31505065107, 31471770164, 31437894036, 31403436728, 31368398221, 31332778469, 31296577361, 31259794800, 31222430663,
  31184484802, 31145957041, 31106847177, 31067155496, 31026882684, 30986028357, 30944592189, 30902573737, 30859972529, 30816788152,
  30773020072, 30728667724, 30683731070, 30638209478, 30592102282, 30545408784, 30498128251, 30450259918, 30401802982, 30352756708,
  30303120222, 30252892613, 30202072933, 30150660301, 30098653690, 30046052034, 29992854335, 29939059443, 29884666504, 29829674394,
  29774081828, 29717887476, 29661089962, 29603687861, 29545679823, 29487064323, 29427839784, 29368004578, 29307557020, 29246495504,
  29184818231, 29122523344, 29059608925, 28996073195, 28931914213, 28867129666, 28801717493, 28735675488, 28669001241, 28601692507,
  28533746701, 28465161461, 28395934001, 28326061677, 28255541689, 28184371133, 28112547026, 28040066262, 27966925602, 27893121714,
  27818651147, 27743510327, 27667695559, 27591202981, 27514028729, 27436168637, 27357618374, 27278373438, 27198429143, 27117780605,
  27036422734, 26954350213, 26871557489, 26788038751, 26703787978, 26618798759, 26533064358, 26446577683, 26359331249, 26271317141,
  26182526966, 26092951801, 26002582152, 25911407806, 25819417777, 25726600187, 25632942106, 25538429363, 25443046258, 25346775213,
  25249596237, 25151485270, 25052986502, 24954098193, 24854880182, 24755359715, 24655442370, 24555126345, 24454405552, 24353282415,
  24251755075, 24149821651, 24047480244, 23944724545, 23841557006, 23737975667, 23633978545, 23529563639, 23424724404, 23319454210,
  23213760099, 23107649198, 23001100896, 22894108334, 22786688059, 22678833180, 22570546235, 22461848915, 22352705444, 22243108678,
  22133061109, 22022570164, 21911623638, 21800219101, 21688354085, 21576026112, 21463232662, 21349976289, 21236254445, 21122059376,
  21007388426, 20892244183, 20776623958, 20660535672, 20543965942, 20426895782, 20309333130, 20191275103, 20072812393, 19953770697,
  19834230299, 19714188183, 19593641294, 19472586533, 19351020759, 19228940787, 19106343388, 18983219383, 18859571357, 18735395938,
  18610689705, 18485449187, 18359670862, 18233344963, 18106474059, 17979054465, 17851082452, 17722554208, 17593459406, 17463800602,
  17333573828, 17202775023, 17071400075, 16939444805, 16806904964, 16673776232, 16540047289, 16405720605, 16270791636, 16135255758,
  15999108266, 15862344373, 15725046980, 15587284460, 15448875468, 15309829612, 15170126606, 15029760944, 14888742407, 14747049901,
  14604677626, 14461714692, 14318059900, 14173707062, 14028649895, 13882881954, 13736396676, 13589187375, 13441264342, 13292603406,
  13143197436, 12993039108, 12842138968, 12690471327, 12538028385, 12384820840, 12230821745, 12076080283, 11920549583, 11764201380,
  11607026656, 11449016122, 11290160270, 11130470197, 10969914979, 10808484321, 10646167668, 10482954125, 10318854989, 10153836230,
  9987885976, 9820992022, 9653176092, 9484409017, 9314625396, 9143865757, 8972103607, 8799301809, 8625486200, 8450596595,
  8274668394, 8097627176, 7919494113, 7740240386, 7559845140, 7378292434, 7195557960, 7011616205, 6826448233, 6640030369,
  6452338070, 6263347566, 6073026496, 5881370771, 5688325003, 5493857303, 5297934045, 5100519425, 4901575169, 4701061413,
  4498934509, 4295148929, 4089655222, 3882411815, 3673346704, 3462397932, 3249498293, 3034574060, 2817544307, 2598320333,
  2376803251, 2152887110, 1926440339, 1697321375, 1465367348, 1230387650, 992158327, 750405571, 504794021, 254896049,
  0]

private def c171_out : List Nat :=
[0, 195305912, 390014181, 584124775, 777637663, 970552815, 1162870202, 1354589794, 1545711563, 1736235482,
  1926161523, 2115489661, 2304219870, 2492352125, 2679886402, 2866822678, 3053160930, 3238901137, 3424043277, 3608587331,
  3792533279, 3975881103, 4158630786, 4340782310, 4522335659, 4703290818, 4883647773, 5063406511, 5242567018, 5421129283,
  5599093295, 5776459044, 5953226520, 6129395715, 6304966622, 6479939233, 6654313543, 6828089546, 7001267238, 7173846616,
  7345827677, 7517210419, 7687994840, 7858180941, 8027768721, 8196758182, 8365149325, 8532942153, 8700136670, 8866732879,
  9032730785, 9198130393, 9362931709, 9527134740, 9690739493, 9853745976, 10016154197, 10177964166, 10339175892, 10499789386,
  10659804658, 10819221720, 10978040583, 11136261259, 11293883761, 11450908102, 11607334295, 11763162354, 11918392293, 12073024125,
  12227057866, 12380493530, 12533331131, 12685570685, 12837212206, 12988255709, 13138701209, 13288548721, 13437798260, 13586449841,
  13734503478, 13881959186, 14028816979, 14175076870, 14320738873, 14465803001, 14610269267, 14754137682, 14897408258, 15040081007,
  15182155938, 15323633061, 15464512384, 15604793916, 15744477663, 15883563632, 16022051827, 16159942253, 16297234912, 16433929805,
  16570026933, 16705526295, 16840427888, 16974731707, 17108437747, 17241546000, 17374056457, 17505969106, 17637283935, 17768000928,
  17898120067, 18027641333, 18156564704, 18284890155, 18412617659, 18539747186, 18666278704, 18792212176, 18917547564, 19042284826,
  19166423917, 19289964788, 19412907386, 19535251655, 19656997535, 19778144961, 19898693864, 20018644171, 20137995804, 20256748679,
  20374902708, 20492457796, 20609413844, 20725770746, 20841528389, 20956686655, 21071245416, 21185204539, 21298563882, 21411323294,
  21523482614, 21635041691, 21746000383, 21856358557, 21966116091, 22075272874, 22183828803, 22291783784, 22399137730, 22505890562,
  22612042209, 22717592607, 22822541701, 22926889441, 23030635784, 23133780696, 23236324147, 23338266116, 23439606588, 23540345552,
  23640483006, 23740018952, 23838953399, 23937286361, 24035017857, 24132147912, 24228676557, 24324603829, 24419929769, 24514654423,
  24608777842, 24702300082, 24795221203, 24887541269, 24979260348, 25070378512, 25160895838, 25250812404, 25340128295, 25428843597,
  25516958400, 25604472798, 25691386887, 25777700767, 25863414541, 25948528314, 26033042194, 26116956290, 26200270718, 26282985592,
  26365101029, 26446617147, 26527534067, 26607851911, 26687570804, 26766690870, 26845212236, 26923135029, 27000459379, 27077185414,
  27153313266, 27228843065, 27303774942, 27378109030, 27451845461, 27524984366, 27597525878, 27669470129, 27740817251, 27811567374,
  27881720630, 27951277148, 28020237057, 28088600485, 28156367560, 28223538407, 28290113151, 28356091915, 28421474819, 28486261983,
  28550453524, 28614049558, 28677050200, 28739455570, 28801265784, 28862480955, 28923101193, 28983126604, 29042557291, 29101393353,
  29159634885, 29217281981, 29274334731, 29330793220, 29386657528, 29441927730, 29496603897, 29550686094, 29604174380, 29657068811,
  29709369435, 29761076294, 29812189426, 29862708862, 29912634626, 29961966735, 30010705201, 30058850030, 30106401221, 30153358766,
  30199722648, 30245492842, 30290669316, 30335252029, 30379240932, 30422635966, 30465437063, 30507644146, 30549257129, 30590275915,
  30630700397, 30670530457, 30709765968, 30748406791, 30786452776, 30823903760, 30860759569, 30897020015, 30932684899, 30967754007,
  31002227112, 31036103973, 31069384335, 31102067928, 31134154465, 31165643645, 31196535149, 31226828642, 31256523771, 31285620165,
  31314117434, 31342015169, 31369312940, 31396010298, 31422106772, 31447601867, 31472495066, 31496785828, 31520473585, 31543557744,
  31566037683, 31587912753, 31609182273, 31629845532, 31649901785, 31669350253, 31688190119, 31706420528, 31724040583, 31741049344,
  31757445824, 31773228987, 31788397743, 31802950944, 31816887381, 31830205775, 31842904772, 31854982936, 31866438736, 31877270533,
  31887476558, 31897058214, 31906016883, 31914353931, 31922071065, 31929170142, 31935652454, 31941519278, 31946771845, 31951411395,
  31955439149, 31958856310, 31961664063, 31963863548, 31965455915, 31966442294, 31966823797, 31966601519, 31965776508, 31964349770,
  31962322344, 31959695306, 31956469604, 31952646141, 31948225912, 31943209865, 31937598957, 31931394267, 31924596659, 31917206949,
  31909225964, 31900654568, 31891493550, 31881743680, 31871405708, 31860480367, 31848968368, 31836870436, 31824187275, 31810919540,
  31797067867, 31782632903, 31767615275, 31752015653, 31735834626, 31719072667, 31701730293, 31683808001, 31665306817, 31646226739,
  31626568237, 31606331759, 31585517733, 31564126567, 31542158648, 31519614341, 31496493991, 31472797887, 31448526332, 31423679607,
  31398257971, 31372261662, 31345690895, 31318545828, 31290826632, 31262533455, 31233666424, 31204225642, 31174211151, 31143623007,
  31112461244, 31080725871, 31048416874, 31015534213, 30982077824, 30948047619, 30913443443, 30878265158, 30842512598, 30806185573,
  30769283866, 30731807232, 30693755914, 30655130552, 30615930723, 30576156062, 30535806088, 30494880290, 30453378217, 30411299298,
  30368642931, 30325409039, 30281596953, 30237205972, 30192235363, 30146684359, 30100552159, 30053837928, 30006540895, 29958660154,
  29910194761, 29861143735, 29811506163, 29761280987, 29710467110, 29659063502, 29607068983, 29554482668, 29501303402, 29447529872,
  29393160719, 29338194539, 29282629880, 29226465364, 29169699439, 29112330502, 29054356899, 28995776920, 28936588933, 28876791116,
  28816381587, 28755358405, 28693719767, 28631463710, 28568587900, 28505090253, 28440968543, 28376220340, 28310843379, 28244835056,
  28178192989, 28110914376, 28042996555, 27974436709, 27905231918, 27835379185, 27764875387, 27693717272, 27621901496, 27549424595,
  27476282983, 27402472955, 27327990639, 27252832161, 27176993347, 27100469859, 27023257190, 26945350649, 26866745348, 26787436195,
  26707417872, 26626684827, 26545231250, 26463051123, 26380138042, 26296485277, 26212085745, 26126931974, 26041016061, 25954329632,
  25866863782, 25778609040, 25689555220, 25599691369, 25509005644, 25417485158, 25325115788, 25231881894, 25137765966, 25042748094,
  24946804325, 24850474487, 24753756848, 24656649668, 24559212786, 24461473448, 24363337232, 24264802336, 24165862671, 24066520663,
  23966774452, 23866622157, 23766061879, 23665087309, 23563700899, 23461900689, 23359684696, 23257050919, 23153992813, 23050503747,
  22946590765, 22842260993, 22737493819, 22632282386, 22526643240, 22420569490, 22314063674, 22207147483, 22099785141, 21991969504,
  21883703064, 21774993248, 21665827851, 21556204443, 21446120556, 21335573712, 21224561391, 21113086147, 21001145432, 20888731492,
  20775841671, 20662478557, 20548639461, 20434332304, 20319543703, 20204254672, 20088473149, 19972196251, 19855514670, 19738254103,
  19620494834, 19502233847, 19383468086, 19264194454, 19144409809, 19024110966, 18903294696, 18781951820, 18660084922, 18537690631,
  18414765527, 18291306138, 18167308941, 18042764171, 17917674396, 17792035931, 17665845047, 17539097932, 17411784259, 17283906584,
  17155460939, 17026443263, 16896849444, 16766675302, 16635916590, 16504568987, 16372621173, 16240075618, 16106927777, 15973173028,
  15838806665, 15703823901, 15568307637, 15432326246, 15295698383, 15158433656, 15020511779, 14881927246, 14742689838, 14602778461,
  14462187315, 14321005510, 14179131847, 14036560138, 13893284100, 13749297288, 13604593139, 13459164967, 13313023063, 13166143255,
  13018518414, 12870141215, 12721022204, 12571135692, 12420473879, 12269047463, 12116829497, 11963869164, 11810119593, 11655552519,
  11500158924, 11343929519, 11186854796, 11028945852, 10870171762, 10710522232, 10549986708, 10388554294, 10226236287, 10062998657,
  9898829532, 9733716707, 9567681906, 9400695960, 9232693468, 9063714958, 8893733937, 8722713268, 8550678788, 8377570312,
  8203423240, 8028163150, 7851811216, 7674338618, 7495724501, 7315952924, 7134999579, 6952838953, 6769452110, 6584815375,
  6398904205, 6211694830, 6023154889, 5833280293, 5642015654, 5449329082, 5255186953, 5059553461, 4862390334, 4663657707,
  4463311932, 4261307481, 4057594902, 3852132623, 3644848641, 3435680998, 3224562488, 3011419383, 2796170759, 2578727914,
  2358991961, 2136856949, 1912191307, 1684853472, 1454680574, 1221482005, 985033811, 745062184, 501231763, 253114920,
  0]

private def c172_m0 : List Nat :=
[0, 193366657, 386141229, 578323706, 769914080, 960912343, 1151318487, 1341132505, 1530354390, 1718984137,
  1907021740, 2094467194, 2281320496, 2467581642, 2653250629, 2838327455, 3022812119, 3206704619, 3390004956, 3572713130,
  3754829142, 3936352994, 4117284689, 4297624230, 4477371621, 4656526866, 4835089971, 5013060942, 5190439786, 5367226510,
  5543421122, 5719023631, 5894034046, 6068452377, 6242278635, 6415512832, 6588154980, 6760205091, 6931663179, 7102529258,
  7272803342, 7442485447, 7611575588, 7780073782, 7947980045, 8115294395, 8282016851, 8448147431, 8613686153, 8778633038,
  8942988105, 9106751376, 9269922871, 9432502612, 9594490621, 9755886920, 9916691532, 10076904480, 10236525787, 10395555478,
  10553993576, 10711840106, 10869095093, 11025758561, 11181830535, 11337311041, 11492200104, 11646497749, 11800204001, 11953318886,
  12105842429, 12257774655, 12409115590, 12559865258, 12710023684, 12859590893, 13008566910, 13156951758, 13304745461, 13451948042,
  13598559525, 13744579931, 13890009283, 14034847602, 14179094908, 14322751221, 14465816561, 14608290946, 14750174394, 14891466921,
  15032168543, 15172279274, 15311799129, 15450728119, 15589066256, 15726813550, 15863970009, 16000535640, 16136510449, 16271894440,
  16406687615, 16540889975, 16674501519, 16807522244, 16939952145, 17071791214, 17203039443, 17333696820, 17463763330, 17593238958,
  17722123684, 17850417487, 17978120342, 18105232222, 18231753097, 18357682933, 18483021693, 18607769337, 18731925821, 18855491097,
  18978465114, 19100847816, 19222639144, 19343839033, 19464447414, 19584464213, 19703889352, 19822722747, 19940964308, 20058613939,
  20175671539, 20292136999, 20408010205, 20523291035, 20637979359, 20752075039, 20865577929, 20978487872, 21090804722, 21202528340,
  21313658596, 21424195368, 21534138546, 21643488029, 21752243726, 21860405551, 21967973428, 22074947286, 22181327064, 22287112705,
  22392304161, 22496901390, 22600904357, 22704313033, 22807127396, 22909347430, 23010973124, 23112004474, 23212441481, 23312284152,
  23411532499, 23510186540, 23608246298, 23705711801, 23802583081, 23898860178, 23994543135, 24089632000, 24184126825, 24278027666,
  24371334584, 24464047643, 24556166912, 24647692462, 24738624369, 24828962711, 24918707571, 25007859034, 25096417188, 25184382125,
  25271753939, 25358532728, 25444718592, 25530311632, 25615311953, 25699719662, 25783534869, 25866757686, 25949388225, 26031426600,
  26112872927, 26193727323, 26273989907, 26353660800, 26432740122, 26511227995, 26589124542, 26666429887, 26743144153, 26819267466,
  26894799950, 26969741730, 27044092932, 27117853680, 27191024099, 27263604314, 27335594449, 27406994627, 27477804971, 27548025603,
  27617656643, 27686698212, 27755150428, 27823013408, 27890287268, 27956972122, 28023068081, 28088575256, 28153493756, 28217823686,
  28281565153, 28344718266, 28407283131, 28469259853, 28530648530, 28591449260, 28651662135, 28711287244, 28770324671, 28828774501,
  28886636812, 28943911679, 29000599172, 29056699356, 29112212290, 29167138028, 29221476620, 29275228110, 29328392535, 29380969928,
  29432960314, 29484363713, 29535180139, 29585409599, 29635052092, 29684107614, 29732576153, 29780457689, 29827752194, 29874459633,
  29920579962, 29966113130, 30011059076, 30055417730, 30099189013, 30142372837, 30184969105, 30226977709, 30268398531, 30309231443,
  30349476306, 30389132971, 30428201276, 30466681049, 30504572104, 30541874243, 30578587256, 30614710919, 30650244995, 30685189232,
  30719543365, 30753307113, 30786480180, 30819062254, 30851053008, 30882452096, 30913259156, 30943473808, 30973095652, 31002124269,
  31030559222, 31058400052, 31085646279, 31112297400, 31138352890, 31163812199, 31188674752, 31212939947, 31236607156, 31259675722,
  31282144958, 31304014146, 31325282534, 31345949338, 31366013735, 31385474864, 31404331824, 31422583670, 31440229412, 31457268009,
  31473698369, 31489519341, 31504729714, 31519328208, 31533313469, 31546684060, 31559438453, 31571575011, 31583091969, 31593990695,
  31604272539, 31613938833, 31622990891, 31631430367, 31639259064, 31646478225, 31653089077, 31659092803, 31664490593, 31669283621,
  31673473041, 31677059991, 31680045565, 31682430865, 31684216975, 31685404961, 31685995872, 31685990712, 31685390441, 31684196055,
  31682408584, 31680028934, 31677057964, 31673496626, 31669345825, 31664606477, 31659279617, 31653366067, 31646866603, 31639782010,
  31632113112, 31623860658, 31615025378, 31605607983, 31595609166, 31585029601, 31573869973, 31562130948, 31549813143, 31536917157,
  31523443599, 31509393061, 31494766175, 31479563493, 31463785453, 31447432538, 31430505209, 31413004453, 31394930238, 31376282998,
  31357063148, 31337271083, 31316907176, 31295971781, 31274465232, 31252387840, 31229739863, 31206521572, 31182733216, 31158375023,
  31133447200, 31107949932, 31081883346, 31055247584, 31028042764, 31000268984, 30971926317, 30943014777, 30913534392, 30883485167,
  30852867084, 30821680101, 30789924151, 30757599143, 30724704962, 30691241427, 30657208374, 30622605612, 30587432924, 30551690069,
  30515376777, 30478493263, 30441040139, 30403016957, 30364423329, 30325258751, 30285522690, 30245214672, 30204334105, 30162880365,
  30120853350, 30078252371, 30035076707, 29991325603, 29946998273, 29902093897, 29856611620, 29810550652, 29763910068, 29716688906,
  29668886167, 29620500920, 29571532089, 29521978559, 29471839285, 29421113070, 29369799010, 29317895934, 29265402514, 29212317377,
  29158639104, 29104366229, 29049497358, 28994030927, 28937965320, 28881298869, 28824029853, 28766156627, 28707677357, 28648590151,
  28588893057, 28528584260, 28467661787, 28406123295, 28343966692, 28281189742, 28217790008, 28153765216, 28089112757, 28023830241,
  27957914860, 27891363946, 27824174678, 27756344131, 27687869304, 27618747071, 27548974178, 27478547279, 27407462909, 27335717481,
  27263307290, 27190228466, 27116477137, 27042049131, 26966940114, 26891145584, 26814660856, 26737481049, 26659601079, 26581015638,
  26501719185, 26421705922, 26340969844, 26259504562, 26177303364, 26094359187, 26010664579, 25926211662, 25840992087, 25754996980,
  25668216901, 25580641702, 25492260469, 25403061406, 25313031676, 25222157216, 25130422451, 25037809949, 24944299892, 24849868439,
  24755052621, 24659850734, 24564261046, 24468281817, 24371972886, 24275361499, 24178353234, 24080946289, 23983134576, 23884920519,
  23786302259, 23687277915, 23587845588, 23487998970, 23387740512, 23287068253, 23185980211, 23084474385, 22982544230, 22880183116,
  22777398085, 22674196264, 22570557042, 22466473560, 22361962365, 22257016566, 22151638702, 22045850462, 21939616071, 21832928385,
  21725789896, 21618208031, 21510170585, 21401675128, 21292719192, 21183300299, 21073415929, 20963068637, 20852255873, 20740969884,
  20629208014, 20516972851, 20404261706, 20291082500, 20177421850, 20063260770, 19948607198, 19833458251, 19717904621, 19601772005,
  19485140687, 19368007651, 19250369842, 19132224161, 19013567467, 18894396575, 18774708256, 18654493331, 18533754385, 18412488046,
  18290690893, 18168359455, 18045490210, 17922073391, 17798111567, 17673601054, 17548538121, 17422918957, 17296733236, 17169983512,
  17042665818, 16914776093, 16786310225, 16657264035, 16527633274, 16397413622, 16266593760, 16135176156, 16003156267, 15870529469,
  15737291057, 15603436244, 15469047931, 15334194491, 15198694579, 15062557803, 14925763877, 14788307295, 14650197838, 14511414412,
  14371951217, 14231897363, 14091151651, 13949707893, 13807559806, 13664700945, 13521124747, 13376824527, 13231810574, 13086058718,
  12939561828, 12792312580, 12644321520, 12495562959, 12346029097, 12195730633, 12044640618, 11892808236, 11740186617, 11586747494,
  11432481850, 11277380396, 11121433624, 10964652631, 10807006493, 10648484915, 10489077342, 10328772879, 10167582823, 10005473145,
  9842431972, 9678447098, 9513540248, 9347682253, 9180807712, 9012957153, 8844104083, 8674211365, 8503304836, 8331324312,
  8158305191, 7984173053, 7808949071, 7632604424, 7455118258, 7276474632, 7096649238, 6915616563, 6733357671, 6549848887,
  6365065669, 6178984245, 5991572255, 5802825610, 5612688922, 5421130302, 5228116124, 5033610584, 4837575408, 4639970732,
  4440752908, 4239876408, 4037291781, 3832957454, 3626801423, 3418761732, 3208771173, 2996756020, 2782635347, 2566320453,
  2347712451, 2126705390, 1903167699, 1676957815, 1447912868, 1215842250, 980522007, 741678331, 498975861, 251986969,
  0]

private def c172_out : List Nat :=
[0, 193358659, 386125255, 578299779, 769882223, 960872578, 1151270837, 1341076993, 1530291040, 1718912971,
  1906942782, 2094380468, 2281226025, 2467479450, 2653140740, 2838209893, 3022686908, 3206571784, 3389864521, 3572565119,
  3754673580, 3936189906, 4117114100, 4297446165, 4477186105, 4656333925, 4834889630, 5012853226, 5190224721, 5367004121,
  5543191435, 5718786672, 5893789841, 6068200953, 6242020018, 6415247048, 6587882055, 6759925052, 6931376053, 7102235071,
  7272502122, 7442177220, 7611260382, 7779751623, 7947650961, 8114958414, 8281674000, 8447797737, 8613329645, 8778269743,
  8942618051, 9106374590, 9269539382, 9432112448, 9594093810, 9755483490, 9916281511, 10076487897, 10236102671, 10395125857,
  10553557479, 10711397562, 10868646131, 11025303210, 11181368824, 11336842999, 11491725760, 11646017132, 11799717141, 11952825812,
  12105343170, 12257269241, 12408604050, 12559347622, 12709499983, 12859061156, 13008031166, 13156410038, 13304197795, 13451394460,
  13598000057, 13744014608, 13889438134, 14034270657, 14178512198, 14322162777, 14465222413, 14607691125, 14749568930, 14890855845,
  15031551886, 15171657067, 15311171402, 15450094904, 15588427583, 15726169450, 15863320513, 15999880780, 16135850256, 16271228945,
  16406016850, 16540213971, 16673820307, 16806835855, 16939260611, 17071094567, 17202337714, 17332990040, 17463051531, 17592522171,
  17721401941, 17849690820, 17977388783, 18104495803, 18231011849, 18356936888, 18482270883, 18607013794, 18731165577, 18854726184,
  18977695564, 19100073661, 19221860416, 19343055764, 19463659636, 19583671959, 19703092654, 19821921637, 19940158818, 20057804101,
  20174857386, 20291318564, 20407187520, 20522464132, 20637148270, 20751239797, 20864738566, 20977644421, 21089957215, 21201676809,
  21312803074, 21423335888, 21533275140, 21642620730, 21751372566, 21859530563, 21967094644, 22074064739, 22180440786, 22286222729,
  22391410520, 22496004116, 22600003483, 22703408592, 22806219420, 22908435951, 23010058175, 23111086087, 23211519689, 23311358987,
  23410603994, 23509254728, 23607311211, 23704773471, 23801641542, 23897915462, 23993595274, 24088681027, 24183172772, 24277070566,
  24370374469, 24463084546, 24555200864, 24646723496, 24737652517, 24827988006, 24917730045, 25006878719, 25095434117, 25183396330,
  25270765452, 25357541581, 25443724817, 25529315262, 25614313020, 25698718197, 25782530905, 25865751254, 25948379357, 26030415328,
  26111859283, 26192711339, 26272971615, 26352640231, 26431717308, 26510202968, 26588097334, 26665400529, 26742112678, 26818233904,
  26893764333, 26968704090, 27043053300, 27116812087, 27189980577, 27262558894, 27334547162, 27405945505, 27476754045, 27546972904,
  27616602202, 27685642060, 27754092596, 27821953927, 27889226169, 27955909435, 28022003838, 28087509488, 28152426493, 28216754959,
  28280494992, 28343646702, 28406210195, 28468185574, 28529572940, 28590372388, 28650584012, 28710207900, 28769244137, 28827692806,
  28885553987, 28942827754, 28999514177, 29055613320, 29111125243, 29166050001, 29220387642, 29274138211, 29327301745, 29379878275,
  29431867828, 29483270424, 29534086076, 29584314791, 29633956569, 29683011405, 29731479287, 29779360195, 29826654102, 29873360972,
  29919480761, 29965013417, 30009958879, 30054317078, 30098087936, 30141271363, 30183867262, 30225875526, 30267296036, 30308128664,
  30348373272, 30388029710, 30427097817, 30465577419, 30503468331, 30540770355, 30577483281, 30613606885, 30649140930, 30684085164,
  30718439321, 30752203121, 30785376267, 30817958448, 30849949336, 30881348586, 30912155835, 30942370703, 30971992790, 31001021678,
  31029456928, 31057298082, 31084544659, 31111196158, 31137252052, 31162711792, 31187574802, 31211840481, 31235508201, 31258577304,
  31281047103, 31302916880, 31324185884, 31344853329, 31364918393, 31384380216, 31403237896, 31421490488, 31439137001, 31456176395,
  31472607577, 31488429397, 31503640643, 31518240036, 31532226221, 31545597762, 31558353129, 31570490687, 31582008670, 31592908446,
  31603191365, 31612858758, 31621911939, 31630352563, 31638182432, 31645402790, 31652014862, 31658019832, 31663418890, 31668213209,
  31672403944, 31675992232, 31678979167, 31681365851, 31683153368, 31684342784, 31684935147, 31684931461, 31684332687, 31683139819,
  31681353889, 31678975801, 31676006416, 31672446684, 31668297511, 31663559812, 31658234622, 31652322764, 31645825012, 31638742153,
  31631075010, 31622824331, 31613990847, 31604575268, 31594578287, 31584000578, 31572842826, 31561105697, 31548789809, 31535895759,
  31522424157, 31508375594, 31493750703, 31478550035, 31462774029, 31446423166, 31429497908, 31411999242, 31393927136, 31375282024,
  31356064320, 31336274419, 31315912695, 31294979501, 31273475170, 31251400015, 31228754293, 31205538274, 31181752208, 31157396323,
  31132470825, 31106975899, 31080911673, 31054278287, 31027075861, 30999304491, 30970964252, 30942055156, 30912577232, 30882530485,
  30851914896, 30820730423, 30788976999, 30756654534, 30723762912, 30690301952, 30656271490, 30621671334, 30586501269, 30550761052,
  30514450414, 30477569569, 30440119129, 30402098647, 30363507734, 30324345886, 30284612570, 30244307312, 30203429519, 30161978568,
  30119954357, 30077356197, 30034183366, 29990435110, 29946110642, 29901209142, 29855729755, 29809671692, 29763034026, 29715815796,
  29668016003, 29619633715, 29570667857, 29521117314, 29470981040, 29420257839, 29368946806, 29317046771, 29264556405, 29211474335,
  29157799142, 29103529360, 29048663595, 28993200282, 28937137806, 28880474499, 28823208640, 28765338583, 28706862495, 28647778483,
  28588084595, 28527779016, 28466859773, 28405324524, 28343171175, 28280397492, 28217001037, 28152979536, 28088330379, 28023051177,
  27957139121, 27890591544, 27823405624, 27755578437, 27687106981, 27617988131, 27548218632, 27477795137, 27406714183, 27334972182,
  27262565429, 27189490054, 27115742184, 27041317648, 26966212112, 26890421074, 26813939848, 26736763554, 26658887107, 26580305200,
  26501012291, 26421002582, 26340270068, 26258808360, 26176610747, 26093670164, 26009979160, 25925529857, 25840313906, 25754322433,
  25667545998, 25579974452, 25491596882, 25402401492, 25312375444, 25221504675, 25129773612, 25037164821, 24943658484, 24849230760,
  24754418672, 24659220514, 24563634555, 24467659055, 24371353853, 24274746195, 24177741660, 24080338444, 23982530460, 23884320132,
  23785705601, 23686684986, 23587256388, 23487413499, 23387158770, 23286490240, 23185405928, 23083903832, 22981977406, 22879620021,
  22776838719, 22673640627, 22570005134, 22465925381, 22361417915, 22256475845, 22151101710, 22045317199, 21939086537, 21832402580,
  21725267820, 21617689684, 21509655967, 21401164239, 21292212032, 21182796868, 21072916227, 20962572664, 20851763629, 20740481369,
  20628723228, 20516491794, 20403784378, 20290608901, 20176951980, 20062794629, 19948144786, 19832999568, 19717449668, 19601320782,
  19484693193, 19367563886, 19249929806, 19131787854, 19013134889, 18893967726, 18774283136, 18654071940, 18533336723, 18412074113,
  18290280689, 18167952981, 18045087465, 17921674375, 17797716281, 17673209497, 17548150294, 17422534859, 17296352867, 17169606873,
  17042292908, 16914406912, 16785944773, 16656902312, 16527275280, 16397059357, 16266243224, 16134829349, 16002813189, 15870190120,
  15736955437, 15603104353, 15468719769, 15333870058, 15198373876, 15062240829, 14925450632, 14787997779, 14649892052, 14511112355,
  14371652889, 14231602764, 14090860781, 13949420752, 13807276394, 13664421262, 13520848793, 13376552302, 13231542078, 13085793951,
  12939300790, 12792055271, 12644067940, 12495313108, 12345782975, 12195488240, 12044401954, 11892573301, 11739955411, 11586520017,
  11432258102, 11277160377, 11121217334, 10964440070, 10806797661, 10648279812, 10488875968, 10328575235, 10167388908, 10005282959,
  9842245515, 9678264370, 9513361249, 9347506983, 9180636171, 9012789341, 8843940000, 8674051011, 8503148211, 8331171416,
  8158156025, 7984027616, 7808807363, 7632466445, 7454984009, 7276344112, 7096522447, 6915493501, 6733238338, 6549733283,
  6364953794, 6178876099, 5991467838, 5802724922, 5612591964, 5421037073, 5228026625, 5033524814, 4837493368, 4639892421,
  4440678326, 4239805555, 4037224657, 3832894059, 3626741757, 3418705795, 3208718965, 2996707541, 2782590597, 2566279432,
  2347675159, 2126671828, 1903137866, 1676931711, 1447890493, 1215823604, 980507091, 741667144, 498968403, 251983240,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 650 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 520 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 105689958 106509260 1000000 tailC_130_1024 520 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 371980196782 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    371980196782 * 819302 ^ 120 ≤ 16 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 16 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 650, (runPrimalTours 650 130 1024 120 (gsInitList180 650)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 650) (b := 130) (epsP := 1024) (s_sub_b := 520) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 105689958) (bp := 106509260) (p := 819302) (q := 1000000)
    (D := 1000000000) (A := 371980196782) (B := 16) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 650 169 44000 5 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 481) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 650 170 44000 3 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 480) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 650 171 44000 4 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 479) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 650 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 478) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 650 172 44000 2 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 478) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 650 172 44000 16 c171_out = c172_out := by
  have ha0 : runPrimalTours 650 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 650 172 44000 16 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 650 172 44000 t c171_out) (show (16 : Nat) = 14 + 2 from rfl)).trans
      ((runPrimalTours_add 650 172 44000 14 2 c171_out).trans
        ((congrArg (runPrimalTours 650 172 44000 2) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 650 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 650 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 193353572 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 650 W14_D_FIN W14_EPS_172 (runCone 650 w14OuterCone c172_out) = 193353572 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 193353572 D24 (3181065 * 3181065) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 650 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 650 650 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 650 650 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 650, (gsSchedUQ24_180 650 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 650 w14OuterStages = (runPrimalTours 650 172 W14_EPS_172 16 (runPrimalTours 650 171 W14_EPS_172 4 (runPrimalTours 650 170 W14_EPS_172 3 (runPrimalTours 650 169 W14_EPS_172 5 (runPrimalTours 650 130 W14_EPS_PRE 120 (gsInitList180 650)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 650 w14OuterStages = (runPrimalTours 650 172 44000 16 (runPrimalTours 650 171 44000 4 (runPrimalTours 650 170 44000 3 (runPrimalTours 650 169 44000 5 (runPrimalTours 650 130 1024 120 (gsInitList180 650)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 650, (runPrimalTours 650 169 44000 5 (runPrimalTours 650 130 1024 120 (gsInitList180 650))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h_stage0_le r hr
  have h2 : ∀ r ≤ 650, (runPrimalTours 650 170 44000 3 (runPrimalTours 650 169 44000 5 (runPrimalTours 650 130 1024 120 (gsInitList180 650)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  have h3 : ∀ r ≤ 650, (runPrimalTours 650 171 44000 4 (runPrimalTours 650 170 44000 3 (runPrimalTours 650 169 44000 5 (runPrimalTours 650 130 1024 120 (gsInitList180 650))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 16 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 650 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 650) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 650) (le_refl 650)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 650) (le_refl 650)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 193353572 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 650 W14_D_FIN W14_EPS_172
            (runCone 650 w14OuterCone (gsSchedUQ24_180 650 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 650 W14_D_FIN W14_EPS_172 (runCone 650 w14OuterCone c172_out) := hmono_n
      _ = 193353572 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((193353572 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((3181065 * 3181065 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
