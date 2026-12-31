import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 643` Hermite Multiplier (`gamma = 2991676 / 10000 = 299.167600`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 169x3 -> 170x6 -> 171x2 -> 172x17` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `191293938` (`gamma_exact = 299.167498 <= 299.167600`).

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
def W14_GAMMA_NUM : Nat := 2991676
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 6 W14_EPS_172
  , .primal 171 2 W14_EPS_172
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
[0, 1621620096, 3238188416, 4849704960, 6456169728, 8057582720, 9653943936, 11245253376, 12831511040, 14412716928,
  15988871040, 17559973376, 19126023936, 20687022720, 22242969728, 23793864960, 25339708416, 26880500096, 28416240000, 29946928128,
  31472564480, 32993149056, 34508681856, 36019162880, 37524592128, 39024969600, 40520295296, 42010569216, 43495791360, 44975961728,
  46451080320, 47921147136, 49386162176, 50846125440, 52301036928, 53750896640, 55195704576, 56635460736, 58070165120, 59499817728,
  60924418560, 62343967616, 63758464896, 65167910400, 66572304128, 67971646080, 69365936256, 70755174656, 72139361280, 73518496128,
  74892579200, 76261610496, 77625590016, 78984517760, 80338393728, 81687217920, 83030990336, 84369710976, 85703379840, 87031996928,
  88355562240, 89674075776, 90987537536, 92295947520, 93599305728, 94897612160, 96190866816, 97479069696, 98762220800, 100040320128,
  101313367680, 102581363456, 103844307456, 105102199680, 106355040128, 107602828800, 108845565696, 110083250816, 111315884160, 112543465728,
  113765995520, 114983473536, 116195899776, 117403274240, 118605596928, 119802867840, 120995086976, 122182254336, 123364369920, 124541433728,
  125713445760, 126880406016, 128042314496, 129199171200, 130350976128, 131497729280, 132639430656, 133776080256, 134907678080, 136034224128,
  137155718400, 138272160896, 139383551616, 140489890560, 141591177728, 142687413120, 143778596736, 144864728576, 145945808640, 147021836928,
  148092813440, 149158738176, 150219611136, 151275432320, 152326201728, 153371919360, 154412585216, 155448199296, 156478761600, 157504272128,
  158524730880, 159540137856, 160550493056, 161555796480, 162556048128, 163551248000, 164541396096, 165526492416, 166506536960, 167481529728,
  168451470720, 169416359936, 170376197376, 171330983040, 172280716928, 173225399040, 174165029376, 175099607936, 176029134720, 176953609728,
  177873032960, 178787404416, 179696724096, 180600992000, 181500208128, 182394372480, 183283485056, 184167545856, 185046554880, 185920512128,
  186789417600, 187653271296, 188512073216, 189365823360, 190214521728, 191058168320, 191896763136, 192730306176, 193558797440, 194382236928,
  195200624640, 196013960576, 196822244736, 197625477120, 198423657728, 199216786560, 200004863616, 200787888896, 201565862400, 202338784128,
  203106654080, 203869472256, 204627238656, 205379953280, 206127616128, 206870227200, 207607786496, 208340294016, 209067749760, 209790153728,
  210507505920, 211219806336, 211927054976, 212629251840, 213326396928, 214018490240, 214705531776, 215387521536, 216064459520, 216736345728,
  217403180160, 218064962816, 218721693696, 219373372800, 220020000128, 220661575680, 221298099456, 221929571456, 222555991680, 223177360128,
  223793676800, 224404941696, 225011154816, 225612316160, 226208425728, 226799483520, 227385489536, 227966443776, 228542346240, 229113196928,
  229678995840, 230239742976, 230795438336, 231346081920, 231891673728, 232432213760, 232967702016, 233498138496, 234023523200, 234543856128,
  235059137280, 235569366656, 236074544256, 236574670080, 237069744128, 237559766400, 238044736896, 238524655616, 238999522560, 239469337728,
  239934101120, 240393812736, 240848472576, 241298080640, 241742636928, 242182141440, 242616594176, 243045995136, 243470344320, 243889641728,
  244303887360, 244713081216, 245117223296, 245516313600, 245910352128, 246299338880, 246683273856, 247062157056, 247435988480, 247804768128,
  248168496000, 248527172096, 248880796416, 249229368960, 249572889728, 249911358720, 250244775936, 250573141376, 250896455040, 251214716928,
  251527927040, 251836085376, 252139191936, 252437246720, 252730249728, 253018200960, 253301100416, 253578948096, 253851744000, 254119488128,
  254382180480, 254639821056, 254892409856, 255139946880, 255382432128, 255619865600, 255852247296, 256079577216, 256301855360, 256519081728,
  256731256320, 256938379136, 257140450176, 257337469440, 257529436928, 257716352640, 257898216576, 258075028736, 258246789120, 258413497728,
  258575154560, 258731759616, 258883312896, 259029814400, 259171264128, 259307662080, 259439008256, 259565302656, 259686545280, 259802736128,
  259913875200, 260019962496, 260120998016, 260216981760, 260307913728, 260393793920, 260474622336, 260550398976, 260621123840, 260686796928,
  260747418240, 260802987776, 260853505536, 260898971520, 260939385728, 260974748160, 261005058816, 261030317696, 261050524800, 261065680128,
  261075783680, 261080835456, 261080835456, 261075783680, 261065680128, 261050524800, 261030317696, 261005058816, 260974748160, 260939385728,
  260898971520, 260853505536, 260802987776, 260747418240, 260686796928, 260621123840, 260550398976, 260474622336, 260393793920, 260307913728,
  260216981760, 260120998016, 260019962496, 259913875200, 259802736128, 259686545280, 259565302656, 259439008256, 259307662080, 259171264128,
  259029814400, 258883312896, 258731759616, 258575154560, 258413497728, 258246789120, 258075028736, 257898216576, 257716352640, 257529436928,
  257337469440, 257140450176, 256938379136, 256731256320, 256519081728, 256301855360, 256079577216, 255852247296, 255619865600, 255382432128,
  255139946880, 254892409856, 254639821056, 254382180480, 254119488128, 253851744000, 253578948096, 253301100416, 253018200960, 252730249728,
  252437246720, 252139191936, 251836085376, 251527927040, 251214716928, 250896455040, 250573141376, 250244775936, 249911358720, 249572889728,
  249229368960, 248880796416, 248527172096, 248168496000, 247804768128, 247435988480, 247062157056, 246683273856, 246299338880, 245910352128,
  245516313600, 245117223296, 244713081216, 244303887360, 243889641728, 243470344320, 243045995136, 242616594176, 242182141440, 241742636928,
  241298080640, 240848472576, 240393812736, 239934101120, 239469337728, 238999522560, 238524655616, 238044736896, 237559766400, 237069744128,
  236574670080, 236074544256, 235569366656, 235059137280, 234543856128, 234023523200, 233498138496, 232967702016, 232432213760, 231891673728,
  231346081920, 230795438336, 230239742976, 229678995840, 229113196928, 228542346240, 227966443776, 227385489536, 226799483520, 226208425728,
  225612316160, 225011154816, 224404941696, 223793676800, 223177360128, 222555991680, 221929571456, 221298099456, 220661575680, 220020000128,
  219373372800, 218721693696, 218064962816, 217403180160, 216736345728, 216064459520, 215387521536, 214705531776, 214018490240, 213326396928,
  212629251840, 211927054976, 211219806336, 210507505920, 209790153728, 209067749760, 208340294016, 207607786496, 206870227200, 206127616128,
  205379953280, 204627238656, 203869472256, 203106654080, 202338784128, 201565862400, 200787888896, 200004863616, 199216786560, 198423657728,
  197625477120, 196822244736, 196013960576, 195200624640, 194382236928, 193558797440, 192730306176, 191896763136, 191058168320, 190214521728,
  189365823360, 188512073216, 187653271296, 186789417600, 185920512128, 185046554880, 184167545856, 183283485056, 182394372480, 181500208128,
  180600992000, 179696724096, 178787404416, 177873032960, 176953609728, 176029134720, 175099607936, 174165029376, 173225399040, 172280716928,
  171330983040, 170376197376, 169416359936, 168451470720, 167481529728, 166506536960, 165526492416, 164541396096, 163551248000, 162556048128,
  161555796480, 160550493056, 159540137856, 158524730880, 157504272128, 156478761600, 155448199296, 154412585216, 153371919360, 152326201728,
  151275432320, 150219611136, 149158738176, 148092813440, 147021836928, 145945808640, 144864728576, 143778596736, 142687413120, 141591177728,
  140489890560, 139383551616, 138272160896, 137155718400, 136034224128, 134907678080, 133776080256, 132639430656, 131497729280, 130350976128,
  129199171200, 128042314496, 126880406016, 125713445760, 124541433728, 123364369920, 122182254336, 120995086976, 119802867840, 118605596928,
  117403274240, 116195899776, 114983473536, 113765995520, 112543465728, 111315884160, 110083250816, 108845565696, 107602828800, 106355040128,
  105102199680, 103844307456, 102581363456, 101313367680, 100040320128, 98762220800, 97479069696, 96190866816, 94897612160, 93599305728,
  92295947520, 90987537536, 89674075776, 88355562240, 87031996928, 85703379840, 84369710976, 83030990336, 81687217920, 80338393728,
  78984517760, 77625590016, 76261610496, 74892579200, 73518496128, 72139361280, 70755174656, 69365936256, 67971646080, 66572304128,
  65167910400, 63758464896, 62343967616, 60924418560, 59499817728, 58070165120, 56635460736, 55195704576, 53750896640, 52301036928,
  50846125440, 49386162176, 47921147136, 46451080320, 44975961728, 43495791360, 42010569216, 40520295296, 39024969600, 37524592128,
  36019162880, 34508681856, 32993149056, 31472564480, 29946928128, 28416240000, 26880500096, 25339708416, 23793864960, 22242969728,
  20687022720, 19126023936, 17559973376, 15988871040, 14412716928, 12831511040, 11245253376, 9653943936, 8057582720, 6456169728,
  4849704960, 3238188416, 1621620096, 0]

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
[0, 231848643, 462977817, 693387523, 923077760, 1152048529, 1380299830, 1607831662, 1834644025, 2060736919,
  2286110342, 2510764294, 2734698774, 2957913780, 3180409311, 3402185365, 3623241940, 3843579035, 4063196648, 4282094776,
  4500273417, 4717732569, 4934472229, 5150492394, 5365793062, 5580374230, 5794235895, 6007378054, 6219800704, 6431503841,
  6642487463, 6852751566, 7062296147, 7271121203, 7479226730, 7686612725, 7893279185, 8099226107, 8304453487, 8508961322,
  8712749609, 8915818345, 9118167527, 9319797152, 9520707218, 9720897721, 9920368659, 10119120030, 10317151832, 10514464062,
  10711056718, 10906929799, 11102083303, 11296517228, 11490231574, 11683226339, 11875501522, 12067057123, 12257893142, 12448009578,
  12637406432, 12826083704, 13014041395, 13201279505, 13387798036, 13573596990, 13758676367, 13943036170, 14126676402, 14309597064,
  14491798160, 14673279693, 14854041666, 15034084083, 15213406947, 15392010263, 15569894036, 15747058270, 15923502970, 16099228142,
  16274233791, 16448519923, 16622086543, 16794933659, 16967061276, 17138469402, 17309158043, 17479127207, 17648376900, 17816907130,
  17984717905, 18151809232, 18318181120, 18483833576, 18648766608, 18812980224, 18976474433, 19139249242, 19301304659, 19462640693,
  19623257351, 19783154642, 19942332573, 20100791151, 20258530384, 20415550280, 20571850845, 20727432085, 20882294007, 21036436617,
  21189859920, 21342563921, 21494548624, 21645814033, 21796360151, 21946186981, 22095294525, 22243682783, 22391351755, 22538301440,
  22684531836, 22830042940, 22974834747, 23118907252, 23262260447, 23404894324, 23546808873, 23688004081, 23828479935, 23968236420,
  24107273519, 24245591215, 24383189489, 24520068322, 24656227694, 24791667583, 24926387968, 25060388828, 25193670140, 25326231881,
  25458074030, 25589196563, 25719599459, 25849282695, 25978246249, 26106490100, 26234014227, 26360818609, 26486903226, 26612268059,
  26736913089, 26860838298, 26984043670, 27106529188, 27228294837, 27349340603, 27469666474, 27589272437, 27708158482, 27826324599,
  27943770780, 28060497018, 28176503307, 28291789643, 28406356023, 28520202445, 28633328909, 28745735416, 28857421968, 28968388569,
  29078635226, 29188161945, 29296968735, 29405055606, 29512422569, 29619069638, 29724996828, 29830204154, 29934691635, 30038459289,
  30141507137, 30243835201, 30345443504, 30446332071, 30546500927, 30645950100, 30744679617, 30842689509, 30939979805, 31036550538,
  31132401740, 31227533444, 31321945685, 31415638499, 31508611921, 31600865988, 31692400738, 31783216209, 31873312439, 31962689468,
  32051347335, 32139286079, 32226505740, 32313006359, 32398787975, 32483850628, 32568194357, 32651819202, 32734725202, 32816912395,
  32898380819, 32979130511, 33059161508, 33138473844, 33217067554, 33294942671, 33372099226, 33448537249, 33524256768, 33599257810,
  33673540400, 33747104560, 33819950310, 33892077668, 33963486649, 34034177265, 34104149525, 34173403435, 34241938998, 34309756212,
  34376855073, 34443235572, 34508897696, 34573841426, 34638066741, 34701573612, 34764362006, 34826431885, 34887783203, 34948415910,
  35008329948, 35067525252, 35126001750, 35183759362, 35240797999, 35297117565, 35352717953, 35407599047, 35461760721, 35515202838,
  35567925249, 35619927792, 35671210293, 35721772564, 35771614400, 35820735581, 35869135868, 35916815042, 35963772900, 36010009258,
  36055523947, 36100316815, 36144387725, 36187736561, 36230363218, 36272267605, 36313449646, 36353909279, 36393646455, 36432661139,
  36470953309, 36508522955, 36545370079, 36581494694, 36616896826, 36651576510, 36685533794, 36718768734, 36751281396, 36783071856,
  36814140200, 36844486521, 36874110921, 36903013510, 36931194405, 36958653731, 36985391620, 37011408211, 37036703647, 37061278080,
  37085131665, 37108264564, 37130676941, 37152368967, 37173340817, 37193592668, 37213124702, 37231937108, 37250030089, 37267403847,
  37284058588, 37299994517, 37315211840, 37329710763, 37343491493, 37356554234, 37368899196, 37380526587, 37391436613, 37401629477,
  37411105380, 37419864520, 37427907092, 37435233287, 37441843292, 37447737290, 37452915459, 37457377973, 37461125000, 37464156702,
  37466473235, 37468074750, 37468961392, 37469133300, 37468590605, 37467333430, 37465361888, 37462676083, 37459276111, 37455162057,
  37450333994, 37444791986, 37438536084, 37431566329, 37423882747, 37415485354, 37406374149, 37396549121, 37386010245, 37374757477,
  37362790760, 37350110020, 37336715164, 37322606085, 37307782654, 37292244727, 37275992137, 37259024698, 37241342203, 37222944423,
  37203831107, 37184001979, 37163456739, 37142195061, 37120216593, 37097520956, 37074107741, 37049976510, 37025126796, 36999558098,
  36973269883, 36946261581, 36918532585, 36890082252, 36860909896, 36831014791, 36800396166, 36769053203, 36736985037, 36704190751,
  36670669374, 36636419878, 36601441174, 36565732107, 36529291456, 36492117924, 36454210137, 36415566636, 36376185869, 36336066185,
  36295205824, 36253602903, 36211255406, 36168161163, 36124317830, 36079722853, 36034378354, 35988286501, 35941449342, 35893868764,
  35845546699, 35796485043, 35746686375, 35696151913, 35644883484, 35592882877, 35540151844, 35486692100, 35432505323, 35377593152,
  35321957190, 35265598957, 35208519980, 35150721750, 35092205720, 35032973304, 34973025879, 34912364735, 34850991174, 34788906458,
  34726111812, 34662608421, 34598397381, 34533479802, 34467856752, 34401529261, 34334498319, 34266764877, 34198329845, 34129194094,
  34059358400, 33988823553, 33917590302, 33845659354, 33773031375, 33699706989, 33625687453, 33550974540, 33475568614, 33399470111,
  33322679308, 33245196436, 33167021802, 33088155546, 33008597763, 32928349233, 32847409952, 32765779868, 32683458881, 32600446843,
  32516743556, 32432348772, 32347262325, 32261483864, 32175012985, 32087849232, 31999992234, 31911441424, 31822196180, 31732255968,
  31641620050, 31550288072, 31458259322, 31365532877, 31272107751, 31177982896, 31083157196, 30987629632, 30891398953, 30794463840,
  30696822902, 30598474676, 30499417796, 30399650645, 30299171529, 30197978671, 30096070477, 29993445139, 29890100361, 29786034177,
  29681244432, 29575728702, 29469484780, 29362510015, 29254802047, 29146357963, 29037175034, 28927250333, 28816580793, 28705163250,
  28592994376, 28480070674, 28366388528, 28251944167, 28136733663, 28020752933, 27903997679, 27786463603, 27668146016, 27549040020,
  27429140497, 27308442092, 27186939198, 27064625946, 26941496176, 26817543426, 26692760905, 26567141555, 26440677819, 26313361724,
  26185184842, 26056138244, 25926212449, 25795397369, 25663682236, 25531055551, 25397504898, 25263016869, 25127576914, 24991169137,
  24853776051, 24715378215, 24575953784, 24435477849, 24293920712, 24151887927, 24009387416, 23866405800, 23722924094, 23578950241,
  23434481359, 23289608144, 23144156295, 22998206099, 22851754543, 22704798575, 22557335099, 22409360978, 22260873029, 22111868027,
  21962336796, 21812281924, 21661700042, 21510587734, 21358941532, 21206757916, 21054027125, 20900751731, 20746928052, 20592552364,
  20437620857, 20282123210, 20126061982, 19969433209, 19812232835, 19654456752, 19496100785, 19337160691, 19177632153, 19017503857,
  18856778277, 18695450874, 18533517029, 18370972042, 18207811132, 18044117205, 17879958639, 17715154096, 17549713188, 17383615636,
  17216855939, 17049443885, 16881358386, 16712593649, 16543238790, 16373192617, 16202448949, 16031001510, 15858843862, 15685969450,
  15512371596, 15338060598, 15163012294, 14987219562, 14810675086, 14633389420, 14455336885, 14276509691, 14096918546, 13916536512,
  13735412781, 13553500495, 13370771399, 13187216487, 13002826481, 12817591885, 12631523809, 12444591342, 12256784202, 12068091849,
  11878503402, 11688030173, 11496638147, 11304315469, 11111049950, 10916863332, 10721726465, 10525573966, 10328446383, 10130317244,
  9931149434, 9730968812, 9529715218, 9327424076, 9124020991, 8919527163, 8713913801, 8507160083, 8299250098, 8090159573,
  7879863031, 7668341574, 7455571568, 7241528514, 7026188687, 6809519776, 6591517745, 6372127263, 6151316501, 5929051900,
  5705297727, 5480015788, 5253166302, 5024705714, 4794588599, 4562765618, 4329195325, 4093805856, 3856535412, 3617316966,
  3376076995, 3132734810, 2887201985, 2639379960, 2389163173, 2136420531, 1881011068, 1622772681, 1361515786, 1097017861,
  829007246, 557152162, 281032144, 0]

private def eVec130 : List Nat :=
[0, 6681099, 13347968, 20000470, 26638470, 33261833, 39870427, 46464118, 53042774, 59606262,
  66154452, 72687213, 79204416, 85705930, 92191628, 98661382, 105115064, 111552548, 117973709, 124378420,
  130766557, 137137997, 143492616, 149830292, 156150902, 162454327, 168740444, 175009135, 181260281, 187493762,
  193709461, 199907262, 206087047, 212248701, 218392110, 224517158, 230623732, 236711720, 242781009, 248831488,
  254863046, 260875573, 266868960, 272843098, 278797878, 284733195, 290648941, 296545010, 302421298, 308277701,
  314114114, 319930434, 325726560, 331502390, 337257824, 342992760, 348707101, 354400747, 360073601, 365725565,
  371356544, 376966441, 382555162, 388122612, 393668698, 399193327, 404696408, 410177849, 415637559, 421075450,
  426491431, 431885414, 437257313, 442607039, 447934508, 453239634, 458522331, 463782517, 469020108, 474235022,
  479427177, 484596492, 489742888, 494866284, 499966602, 505043764, 510097693, 515128313, 520135547, 525119321,
  530079560, 535016192, 539929142, 544818340, 549683714, 554525194, 559342709, 564136190, 568905570, 573650781,
  578371755, 583068427, 587740731, 592388603, 597011978, 601610794, 606184989, 610734499, 615259265, 619759226,
  624234322, 628684495, 633109687, 637509841, 641884898, 646234805, 650559505, 654858944, 659133069, 663381826,
  667605163, 671803028, 675975370, 680122140, 684243288, 688338765, 692408524, 696452515, 700470694, 704463015,
  708429431, 712369899, 716284374, 720172815, 724035178, 727871422, 731681506, 735465390, 739223035, 742954402,
  746659454, 750338152, 753990462, 757616347, 761215772, 764788703, 768335108, 771854952, 775348206, 778814836,
  782254814, 785668109, 789054693, 792414537, 795747614, 799053898, 802333363, 805585984, 808811736, 812010596,
  815182541, 818327549, 821445598, 824536669, 827600741, 830637795, 833647813, 836630777, 839586671, 842515478,
  845417183, 848291772, 851139229, 853959543, 856752701, 859518691, 862257502, 864969124, 867653547, 870310762,
  872940762, 875543538, 878119085, 880667396, 883188466, 885682291, 888148866, 890588188, 893000255, 895385066,
  897742618, 900072912, 902375947, 904651725, 906900248, 909121517, 911315535, 913482307, 915621836, 917734127,
  919819186, 921877020, 923907634, 925911037, 927887237, 929836242, 931758063, 933652708, 935520188, 937360516,
  939173703, 940959761, 942718704, 944450545, 946155298, 947832979, 949483603, 951107187, 952703746, 954273299,
  955815863, 957331456, 958820098, 960281808, 961716607, 963124514, 964505552, 965859741, 967187105, 968487666,
  969761448, 971008474, 972228769, 973422359, 974589268, 975729522, 976843148, 977930174, 978990626, 980024533,
  981031924, 982012826, 982967270, 983895286, 984796905, 985672156, 986521072, 987343684, 988140025, 988910128,
  989654025, 990371751, 991063340, 991728825, 992368242, 992981627, 993569016, 994130444, 994665951, 995175574,
  995659354, 996117331, 996549546, 996956042, 997336863, 997692052, 998021654, 998325715, 998604283, 998857403,
  999085125, 999287497, 999464569, 999616392, 999743016, 999844493, 999920877, 999972220, 999998576, 1000000000,
  999976547, 999928272, 999855233, 999757485, 999635088, 999488099, 999316576, 999120579, 998900169, 998655404,
  998386347, 998093058, 997775600, 997434035, 997068425, 996678835, 996265327, 995827966, 995366817, 994881944,
  994373413, 993841290, 993285641, 992706533, 992104032, 991478207, 990829124, 990156851, 989461458, 988743012,
  988001584, 987237241, 986450053, 985640091, 984807424, 983952124, 983074259, 982173903, 981251125, 980305997,
  979338590, 978348978, 977337230, 976303421, 975247622, 974169906, 973070345, 971949014, 970805984, 969641330,
  968455125, 967247442, 966018355, 964767939, 963496267, 962203413, 960889452, 959554458, 958198506, 956821670,
  955424025, 954005645, 952566607, 951106983, 949626851, 948126284, 946605358, 945064147, 943502728, 941921176,
  940319565, 938697971, 937056470, 935395137, 933714047, 932013276, 930292899, 928552992, 926793630, 925014888,
  923216842, 921399568, 919563140, 917707635, 915833127, 913939692, 912027404, 910096341, 908146575, 906178184,
  904191241, 902185822, 900162002, 898119856, 896059458, 893980884, 891884208, 889769505, 887636849, 885486315,
  883317978, 881131911, 878928189, 876706887, 874468077, 872211835, 869938293, 867647586, 865339845, 863015202,
  860673786, 858315726, 855941150, 853550187, 851142960, 848719596, 846280219, 843824952, 841353917, 838867235,
  836365027, 833847412, 831314509, 828766436, 826203308, 823625242, 821032353, 818424755, 815802561, 813165883,
  810514832, 807849520, 805170055, 802476547, 799769104, 797047833, 794312840, 791564232, 788802111, 786026584,
  783237752, 780435717, 777620583, 774792449, 771951415, 769097581, 766231045, 763351904, 760460257, 757556198,
  754639823, 751711228, 748770506, 745817750, 742853053, 739876507, 736888203, 733888232, 730876682, 727853644,
  724819205, 721773454, 718716477, 715648361, 712569191, 709479052, 706378029, 703266206, 700143665, 697010490,
  693866761, 690712560, 687547967, 684373063, 681187927, 677992638, 674787273, 671571910, 668346626, 665111498,
  661866600, 658612009, 655347799, 652074043, 648790816, 645498189, 642196236, 638885028, 635564637, 632235132,
  628896584, 625549063, 622192638, 618827377, 615453347, 612070618, 608679255, 605279324, 601870893, 598454025,
  595028787, 591595242, 588153455, 584703488, 581245405, 577779268, 574305139, 570823080, 567333151, 563835413,
  560329926, 556816750, 553295944, 549767567, 546231676, 542688330, 539137586, 535579501, 532014131, 528441533,
  524861762, 521274873, 517680920, 514079959, 510472043, 506857226, 503235561, 499607100, 495971895, 492330000,
  488681464, 485026339, 481364676, 477696526, 474021938, 470347350, 466672762, 462998174, 459323586, 455648998,
  451974410, 448299822, 444625234, 440950646, 437276058, 433601470, 429926882, 426252294, 422577706, 418903118,
  415228530, 411553942, 407879354, 404204766, 400530178, 396855590, 393181002, 389506414, 385831826, 382157238,
  378482650, 374808062, 371133474, 367458886, 363784298, 360109710, 356435122, 352760534, 349085946, 345411358,
  341736770, 338062182, 334387594, 330713006, 327038418, 323363830, 319689242, 316014654, 312340065, 308665476,
  304990887, 301316298, 297641709, 293967120, 290292531, 286617942, 282943353, 279268764, 275594175, 271919586,
  268244997, 264570408, 260895819, 257221230, 253546641, 249872052, 246197463, 242522874, 238848285, 235173696,
  231499107, 227824518, 224149929, 220475340, 216800751, 213126162, 209451573, 205776984, 202102395, 198427806,
  194753217, 191078628, 187404039, 183729450, 180054861, 176380272, 172705683, 169031094, 165356505, 161681916,
  158007327, 154332738, 150658149, 146983560, 143308971, 139634382, 135959793, 132285204, 128610615, 124936026,
  121261437, 117586848, 113912259, 110237670, 106563081, 102888492, 99213903, 95539314, 91864725, 88190136,
  84515547, 80840958, 77166369, 73491780, 69817191, 66142602, 62468013, 58793424, 55118835, 51444246,
  47769657, 44095068, 40420479, 36745890, 33071301, 29396712, 25722123, 22047534, 18372945, 14698356,
  11023767, 7349178, 3674589, 0]

private def u130 : List Nat :=
[0, 231848644, 462977818, 693387524, 923077761, 1152048530, 1380299831, 1607831663, 1834644026, 2060736920,
  2286110343, 2510764295, 2734698775, 2957913781, 3180409312, 3402185366, 3623241941, 3843579037, 4063196650, 4282094778,
  4500273419, 4717732571, 4934472231, 5150492396, 5365793064, 5580374232, 5794235897, 6007378056, 6219800706, 6431503843,
  6642487465, 6852751568, 7062296149, 7271121205, 7479226732, 7686612728, 7893279188, 8099226110, 8304453490, 8508961325,
  8712749612, 8915818348, 9118167530, 9319797155, 9520707221, 9720897724, 9920368662, 10119120033, 10317151835, 10514464065,
  10711056721, 10906929802, 11102083306, 11296517231, 11490231578, 11683226343, 11875501526, 12067057127, 12257893146, 12448009582,
  12637406436, 12826083708, 13014041399, 13201279509, 13387798040, 13573596994, 13758676371, 13943036174, 14126676406, 14309597068,
  14491798164, 14673279697, 14854041670, 15034084087, 15213406952, 15392010268, 15569894041, 15747058275, 15923502975, 16099228147,
  16274233796, 16448519928, 16622086548, 16794933664, 16967061281, 17138469407, 17309158048, 17479127212, 17648376905, 17816907135,
  17984717910, 18151809237, 18318181125, 18483833581, 18648766613, 18812980229, 18976474439, 19139249248, 19301304665, 19462640699,
  19623257357, 19783154648, 19942332579, 20100791157, 20258530390, 20415550286, 20571850851, 20727432091, 20882294013, 21036436623,
  21189859926, 21342563927, 21494548630, 21645814039, 21796360157, 21946186987, 22095294531, 22243682789, 22391351761, 22538301446,
  22684531843, 22830042947, 22974834754, 23118907259, 23262260454, 23404894331, 23546808880, 23688004088, 23828479942, 23968236427,
  24107273526, 24245591222, 24383189496, 24520068329, 24656227701, 24791667590, 24926387975, 25060388835, 25193670147, 25326231888,
  25458074037, 25589196570, 25719599466, 25849282702, 25978246256, 26106490107, 26234014234, 26360818616, 26486903233, 26612268067,
  26736913097, 26860838306, 26984043678, 27106529196, 27228294845, 27349340611, 27469666482, 27589272445, 27708158490, 27826324607,
  27943770788, 28060497026, 28176503315, 28291789651, 28406356031, 28520202453, 28633328917, 28745735424, 28857421976, 28968388577,
  29078635234, 29188161953, 29296968743, 29405055614, 29512422577, 29619069646, 29724996836, 29830204162, 29934691643, 30038459297,
  30141507145, 30243835209, 30345443512, 30446332079, 30546500935, 30645950108, 30744679625, 30842689518, 30939979814, 31036550547,
  31132401749, 31227533453, 31321945694, 31415638508, 31508611930, 31600865997, 31692400747, 31783216218, 31873312448, 31962689477,
  32051347344, 32139286088, 32226505749, 32313006368, 32398787984, 32483850637, 32568194366, 32651819211, 32734725211, 32816912404,
  32898380828, 32979130520, 33059161517, 33138473853, 33217067563, 33294942680, 33372099235, 33448537258, 33524256777, 33599257819,
  33673540409, 33747104569, 33819950319, 33892077677, 33963486658, 34034177274, 34104149534, 34173403444, 34241939007, 34309756221,
  34376855082, 34443235581, 34508897705, 34573841435, 34638066750, 34701573621, 34764362015, 34826431894, 34887783212, 34948415919,
  35008329957, 35067525261, 35126001759, 35183759371, 35240798008, 35297117574, 35352717962, 35407599056, 35461760730, 35515202847,
  35567925258, 35619927801, 35671210302, 35721772573, 35771614409, 35820735590, 35869135877, 35916815051, 35963772909, 36010009267,
  36055523956, 36100316824, 36144387734, 36187736570, 36230363227, 36272267614, 36313449655, 36353909288, 36393646464, 36432661148,
  36470953318, 36508522964, 36545370088, 36581494703, 36616896835, 36651576519, 36685533803, 36718768743, 36751281405, 36783071865,
  36814140209, 36844486530, 36874110930, 36903013519, 36931194414, 36958653740, 36985391629, 37011408220, 37036703656, 37061278089,
  37085131674, 37108264573, 37130676950, 37152368976, 37173340826, 37193592677, 37213124711, 37231937117, 37250030098, 37267403856,
  37284058597, 37299994526, 37315211849, 37329710772, 37343491502, 37356554243, 37368899205, 37380526596, 37391436622, 37401629486,
  37411105389, 37419864529, 37427907101, 37435233296, 37441843301, 37447737299, 37452915468, 37457377982, 37461125009, 37464156711,
  37466473244, 37468074759, 37468961401, 37469133309, 37468590614, 37467333439, 37465361897, 37462676092, 37459276120, 37455162066,
  37450334003, 37444791995, 37438536093, 37431566338, 37423882756, 37415485363, 37406374158, 37396549130, 37386010254, 37374757486,
  37362790769, 37350110029, 37336715173, 37322606094, 37307782663, 37292244736, 37275992146, 37259024707, 37241342212, 37222944432,
  37203831116, 37184001988, 37163456748, 37142195070, 37120216602, 37097520965, 37074107750, 37049976519, 37025126805, 36999558107,
  36973269892, 36946261590, 36918532594, 36890082261, 36860909905, 36831014800, 36800396175, 36769053212, 36736985046, 36704190760,
  36670669383, 36636419887, 36601441183, 36565732116, 36529291465, 36492117933, 36454210146, 36415566645, 36376185877, 36336066193,
  36295205832, 36253602911, 36211255414, 36168161171, 36124317838, 36079722861, 36034378362, 35988286509, 35941449350, 35893868772,
  35845546707, 35796485051, 35746686383, 35696151921, 35644883492, 35592882885, 35540151852, 35486692108, 35432505331, 35377593160,
  35321957198, 35265598965, 35208519988, 35150721758, 35092205728, 35032973312, 34973025887, 34912364743, 34850991182, 34788906466,
  34726111820, 34662608429, 34598397389, 34533479810, 34467856760, 34401529269, 34334498327, 34266764885, 34198329853, 34129194102,
  34059358408, 33988823561, 33917590309, 33845659361, 33773031382, 33699706996, 33625687460, 33550974547, 33475568621, 33399470118,
  33322679315, 33245196443, 33167021809, 33088155553, 33008597770, 32928349240, 32847409959, 32765779875, 32683458888, 32600446850,
  32516743563, 32432348779, 32347262332, 32261483871, 32175012992, 32087849239, 31999992241, 31911441431, 31822196187, 31732255975,
  31641620057, 31550288079, 31458259329, 31365532884, 31272107758, 31177982903, 31083157203, 30987629639, 30891398960, 30794463846,
  30696822908, 30598474682, 30499417802, 30399650651, 30299171535, 30197978677, 30096070483, 29993445145, 29890100367, 29786034183,
  29681244438, 29575728708, 29469484786, 29362510021, 29254802053, 29146357969, 29037175040, 28927250339, 28816580799, 28705163256,
  28592994382, 28480070680, 28366388534, 28251944173, 28136733669, 28020752939, 27903997685, 27786463609, 27668146022, 27549040026,
  27429140503, 27308442098, 27186939203, 27064625951, 26941496181, 26817543431, 26692760910, 26567141560, 26440677824, 26313361729,
  26185184847, 26056138249, 25926212454, 25795397374, 25663682241, 25531055556, 25397504903, 25263016874, 25127576919, 24991169142,
  24853776056, 24715378220, 24575953789, 24435477854, 24293920717, 24151887932, 24009387421, 23866405805, 23722924099, 23578950246,
  23434481364, 23289608149, 23144156300, 22998206103, 22851754547, 22704798579, 22557335103, 22409360982, 22260873033, 22111868031,
  21962336800, 21812281928, 21661700046, 21510587738, 21358941536, 21206757920, 21054027129, 20900751735, 20746928056, 20592552368,
  20437620861, 20282123214, 20126061986, 19969433213, 19812232839, 19654456756, 19496100789, 19337160695, 19177632157, 19017503861,
  18856778281, 18695450878, 18533517033, 18370972045, 18207811135, 18044117208, 17879958642, 17715154099, 17549713191, 17383615639,
  17216855942, 17049443888, 16881358389, 16712593652, 16543238793, 16373192620, 16202448952, 16031001513, 15858843865, 15685969453,
  15512371599, 15338060601, 15163012297, 14987219565, 14810675089, 14633389423, 14455336888, 14276509694, 14096918549, 13916536515,
  13735412784, 13553500498, 13370771402, 13187216489, 13002826483, 12817591887, 12631523811, 12444591344, 12256784204, 12068091851,
  11878503404, 11688030175, 11496638149, 11304315471, 11111049952, 10916863334, 10721726467, 10525573968, 10328446385, 10130317246,
  9931149436, 9730968814, 9529715220, 9327424078, 9124020993, 8919527165, 8713913803, 8507160085, 8299250100, 8090159575,
  7879863033, 7668341576, 7455571570, 7241528515, 7026188688, 6809519777, 6591517746, 6372127264, 6151316502, 5929051901,
  5705297728, 5480015789, 5253166303, 5024705715, 4794588600, 4562765619, 4329195326, 4093805857, 3856535413, 3617316967,
  3376076996, 3132734811, 2887201986, 2639379961, 2389163174, 2136420532, 1881011069, 1622772682, 1361515787, 1097017862,
  829007247, 557152163, 281032145, 0]

private def c169_out : List Nat :=
[0, 210300271, 419964713, 628993044, 837384981, 1045140242, 1252258545, 1458739608, 1664583148, 1869788884,
  2074356533, 2278285812, 2481576439, 2684228132, 2886240609, 3087613587, 3288346785, 3488439921, 3687892714, 3886704883,
  4084876148, 4282406229, 4479294846, 4675541721, 4871146576, 5066109134, 5260429118, 5454106252, 5647140261, 5839530870,
  6031277807, 6222380799, 6412839574, 6602653862, 6791823394, 6980347900, 7168227114, 7355460769, 7542048600, 7727990343,
  7913285735, 8097934515, 8281936421, 8465291195, 8647998579, 8830058315, 9011470149, 9192233826, 9372349093, 9551815699,
  9730633393, 9908801926, 10086321051, 10263190522, 10439410094, 10614979524, 10789898569, 10964166989, 11137784545, 11310750999,
  11483066115, 11654729658, 11825741394, 11996101090, 12165808516, 12334863442, 12503265640, 12671014884, 12838110947, 13004553605,
  13170342635, 13335477815, 13499958925, 13663785745, 13826958057, 13989475644, 14151338290, 14312545780, 14473097900, 14632994438,
  14792235182, 14950819921, 15108748445, 15266020546, 15422636016, 15578594647, 15733896233, 15888540569, 16042527449, 16195856669,
  16348528026, 16500541317, 16651896339, 16802592889, 16952630767, 17102009770, 17250729698, 17398790350, 17546191525, 17692933022,
  17839014641, 17984436180, 18129197440, 18273298219, 18416738316, 18559517529, 18701635656, 18843092495, 18983887842, 19124021493,
  19263493244, 19402302888, 19540450219, 19677935030, 19814757111, 19950916251, 20086412239, 20221244861, 20355413902, 20488919144,
  20621760368, 20753937353, 20885449875, 21016297707, 21146480620, 21275998382, 21404850758, 21533037509, 21660558394, 21787413166,
  21913601575, 22039123367, 22163978283, 22288166059, 22411686425, 22534539106, 22656723820, 22778240279, 22899088187, 23019267240,
  23138777148, 23257617636, 23375788444, 23493289326, 23610120049, 23726280390, 23841770139, 23956589098, 24070737080, 24184213910,
  24297019424, 24409153469, 24520615903, 24631406594, 24741525421, 24850972273, 24959747049, 25067849657, 25175280015, 25282038052,
  25388123704, 25493536917, 25598277646, 25702345854, 25805741515, 25908464611, 26010515131, 26111893073, 26212598442, 26312631251,
  26411991521, 26510679279, 26608694560, 26706037405, 26802707863, 26898705988, 26994031842, 27088685492, 27182667012, 27275976482,
  27368613987, 27460579619, 27551873474, 27642495653, 27732446263, 27821725419, 27910333237, 27998269838, 28085535348, 28172129897,
  28258053619, 28343306652, 28427889139, 28511801225, 28595043058, 28677614792, 28759516582, 28840748586, 28921310966, 29001203887,
  29080427515, 29158982018, 29236867568, 29314084338, 29390632503, 29466512240, 29541723727, 29616267144, 29690142671, 29763350491,
  29835890786, 29907763739, 29978969535, 30049508358, 30119380393, 30188585825, 30257124838, 30324997616, 30392204343, 30458745205,
  30524620394, 30589830099, 30654374509, 30718253810, 30781468186, 30844017820, 30905902892, 30967123580, 31027680061, 31087572510,
  31146801099, 31205365996, 31263267365, 31320505367, 31377080159, 31432991894, 31488240720, 31542826782, 31596750218, 31650011164,
  31702609749, 31754546096, 31805820325, 31856432549, 31906382877, 31955671411, 32004298249, 32052263479, 32099567184, 32146209440,
  32192190314, 32237509866, 32282168148, 32326165204, 32369501068, 32412175767, 32454189318, 32495541728, 32536232994, 32576263105,
  32615632039, 32654339762, 32692386230, 32729771386, 32766495162, 32802557478, 32837958241, 32872697344, 32906774668, 32940190079,
  32972943428, 33005034552, 33036463272, 33067229393, 33097332704, 33126772975, 33155549960, 33183663394, 33211112993, 33237898452,
  33264019447, 33289475632, 33314266639, 33338392077, 33361851529, 33384644555, 33406770687, 33428229430, 33449020260, 33469142622,
  33488595931, 33507379568, 33525492879, 33542935172, 33559705717, 33575803742, 33591228430, 33605978918, 33620054292, 33633453584,
  33646175768, 33658219755, 33669584385, 33680268423, 33690270549, 33699589347, 33708223291, 33716170723, 33723433400, 33730013422,
  33735913040, 33741133931, 33745677753, 33749546116, 33752740637, 33755262911, 33757114513, 33758296998, 33758811873, 33758660652,
  33757844827, 33756365871, 33754225236, 33751424326, 33747964498, 33743847143, 33739073685, 33733645418, 33727563588, 33720829531,
  33713444535, 33705409896, 33696727029, 33687397129, 33677421343, 33666800826, 33655536769, 33643630284, 33631082462, 33617894374,
  33604067068, 33589601573, 33574498926, 33558760142, 33542386186, 33525378000, 33507736536, 33489462726, 33470557541, 33451021868,
  33430856477, 33410062180, 33388639767, 33366590561, 33343914844, 33320613372, 33296686879, 33272136077, 33246961655, 33221164279,
  33194744593, 33167703217, 33140040714, 33111757658, 33082854601, 33053332071, 33023190571, 32992430582, 32961052523, 32929056827,
  32896443902, 32863214131, 32829367873, 32794905423, 32759827090, 32724133158, 32687823884, 32650899501, 32613360214, 32575206203,
  32536437620, 32497054551, 32457057094, 32416445322, 32375219278, 32333378977, 32290924407, 32247856046, 32204174774, 32159880392,
  32114972760, 32069451618, 32023316675, 31976567699, 31929204336, 31881226200, 31832633433, 31783425578, 31733602144, 31683162606,
  31632106403, 31580432940, 31528141586, 31475231773, 31421702795, 31367553906, 31312784323, 31257393329, 31201380060, 31144743611,
  31087483144, 31029597668, 30971086489, 30911948639, 30852182989, 30791788363, 30730763538, 30669107240, 30606818270, 30543895252,
  30480336757, 30416141304, 30351307354, 30285833445, 30219717923, 30152959072, 30085555115, 30017504413, 29948805165, 29879455194,
  29809452575, 29738795238, 29667480905, 29595507465, 29522872462, 29449573666, 29375608419, 29300974203, 29225668346, 29149688068,
  29073030510, 28995692687, 28917671481, 28838963679, 28759565949, 28679474832, 28598686749, 28517197951, 28435004687, 28352102900,
  28268488369, 28184156698, 28099103306, 28013323413, 27926812031, 27839563942, 27751573691, 27662835563, 27573343629, 27483091571,
  27392072740, 27300280130, 27207706340, 27114343533, 27020183395, 26925217075, 26829435147, 26732827463, 26635383098, 26537090227,
  26437935967, 26337906187, 26236985219, 26135155503, 26032397052, 25928685788, 25824584983, 25720154476, 25615421513, 25510291673,
  25404763153, 25298829864, 25192494231, 25085754395, 24978608476, 24871054573, 24763086379, 24654706345, 24545912510, 24436702893,
  24327075492, 24217023761, 24106541071, 23995634464, 23884311067, 23772550269, 23660345211, 23547712440, 23434645065, 23321145625,
  23207235809, 23092879842, 22978070580, 22862810515, 22747107074, 22630948052, 22514331019, 22397253507, 22279713038, 22161707092,
  22043238224, 21924303884, 21804896319, 21685012873, 21564656134, 21443823413, 21322522631, 21200740406, 21078457750, 20955682602,
  20832412079, 20708736874, 20584482683, 20459729789, 20334475177, 20208715792, 20082448535, 19955670265, 19828377797, 19700567902,
  19572231401, 19443370879, 19313982964, 19184064235, 19053611222, 18922620401, 18791082006, 18658998607, 18526366518, 18393182010,
  18259441270, 18125133973, 17990262674, 17854823404, 17718812103, 17582224659, 17445056893, 17307304556, 17168963328, 17030021890,
  16890482710, 16750341245, 16609592871, 16468232883, 16326256494, 16183746605, 16040771589, 15897150102, 15752891750, 15607976248,
  15462398090, 15316167058, 15169262056, 15021677285, 14873501855, 14724634567, 14575069233, 14424799570, 14273819133, 14122121359,
  13969699563, 13816564034, 13662690602, 13508072136, 13352701312, 13196588676, 13039708539, 12882053101, 12723633061, 12564421471,
  12404467513, 12243724318, 12082163619, 11919776399, 11756553370, 11592485022, 11427582453, 11261814739, 11095171585, 10927642436,
  10759216398, 10589904767, 10419673513, 10248510764, 10076404314, 9903375888, 9729396317, 9554400200, 9378428065, 9201453419,
  9023439125, 8844411020, 8664308920, 8483168224, 8300914510, 8117568952, 7933102729, 7747494988, 7560729786, 7372782816,
  7183628565, 6993248097, 6801617737, 6608712943, 6414509943, 6218976377, 6022108156, 5823849893, 5624169697, 5423033944,
  5220406828, 5016250077, 4810523825, 4603184425, 4394186349, 4183480146, 3971024243, 3756746636, 3540585369, 3322473234,
  3102336505, 2880094256, 2655657786, 2428928208, 2199799572, 1968140305, 1733808845, 1496642323, 1256450129, 1013008311,
  766043059, 515219013, 260108545, 0]

private def c170_out : List Nat :=
[0, 195144976, 389686530, 583624612, 776959173, 969690165, 1161817540, 1353341251, 1544261253, 1734577501,
  1924289951, 2113398560, 2301903286, 2489804088, 2677100926, 2863793760, 3049882552, 3235367265, 3420247862, 3604524308,
  3788196569, 3971264611, 4153728403, 4335587912, 4516843109, 4697493964, 4877540448, 5056982534, 5235820196, 5414053409,
  5591682148, 5768706390, 5945126113, 6120941295, 6296151916, 6470757956, 6644759397, 6818156221, 6990948412, 7163135954,
  7334718832, 7505697033, 7676070544, 7845839352, 8015003447, 8183562818, 8351517456, 8518867352, 8685612498, 8851752887,
  9017288513, 9182219371, 9346545456, 9510266765, 9673383294, 9835895041, 9997802004, 10159104182, 10319801575, 10479894183,
  10639382007, 10798265047, 10956543306, 11114216786, 11271285490, 11427749421, 11583608582, 11738862977, 11893512611, 12047557487,
  12200997611, 12353832987, 12506063620, 12657689516, 12808710679, 12959127115, 13108938828, 13258145824, 13406748108, 13554745685,
  13702138559, 13848926735, 13995110217, 14140689008, 14285663112, 14430032531, 14573797268, 14716957325, 14859512702, 15001463400,
  15142809418, 15283550755, 15423687409, 15563219376, 15702146653, 15840469234, 15978187112, 16115300279, 16251808727, 16387712444,
  16523011419, 16657705638, 16791795085, 16925279744, 17058159595, 17190434617, 17322104787, 17453170080, 17583630468, 17713485922,
  17842736409, 17971381894, 18099422339, 18226857704, 18353687945, 18479913015, 18605532864, 18730547439, 18854956682, 18978760533,
  19101958927, 19224551795, 19346539064, 19467920656, 19588696489, 19708866475, 19828430521, 19947388530, 20065740397, 20183486013,
  20300625261, 20417158018, 20533084154, 20648403530, 20763116001, 20877221411, 20990719597, 21103610403, 21215893684, 21327569306,
  21438637147, 21549097093, 21658949040, 21768192892, 21876828560, 21984855964, 22092275032, 22199085699, 22305287909, 22410881612,
  22515866766, 22620243336, 22724011294, 22827170618, 22929721294, 23031663314, 23132996676, 23233721384, 23333837448, 23433344885,
  23532243717, 23630533971, 23728215682, 23825288889, 23921753637, 24017609975, 24112857958, 24207497645, 24301529100, 24394952391,
  24487767590, 24579974774, 24671574023, 24762565421, 24852949057, 24942725023, 25031893413, 25120454327, 25208407867, 25295754138,
  25382493249, 25468625310, 25554150434, 25639068740, 25723380347, 25807085375, 25890183948, 25972676191, 26054562231, 26135842196,
  26216516217, 26296584427, 26376046958, 26454903945, 26533155524, 26610801832, 26687843005, 26764279182, 26840110502, 26915337104,
  26989959127, 27063976710, 27137389993, 27210199116, 27282404217, 27354005435, 27425002907, 27495396772, 27565187165, 27634374223,
  27702958080, 27770938869, 27838316721, 27905091767, 27971264136, 28036833954, 28101801346, 28166166437, 28229929356, 28293090230,
  28355649181, 28417606329, 28478961791, 28539715679, 28599868104, 28659419170, 28718368982, 28776717640, 28834465240, 28891611872,
  28948157623, 29004102573, 29059446799, 29114190371, 29168333355, 29221875811, 29274817792, 29327159346, 29378900515, 29430041335,
  29480581834, 29530522035, 29579861955, 29628601604, 29676740985, 29724280093, 29771218914, 29817557427, 29863295602, 29908433401,
  29952970777, 29996907673, 30040244023, 30082979752, 30125114774, 30166648993, 30207582303, 30247914587, 30287645717, 30326775554,
  30365303946, 30403230729, 30440555727, 30477278751, 30513399597, 30548918050, 30583833879, 30618146838, 30651856667, 30684963091,
  30717465818, 30749364539, 30780658929, 30811348645, 30841433325, 30870912588, 30899786035, 30928053245, 30955713777, 30982767169,
  31009212935, 31035050567, 31060279531, 31084899267, 31108909190, 31132308686, 31155097112, 31177273795, 31198838030, 31219789079,
  31240126169, 31259848488, 31278955187, 31297445374, 31315318113, 31332572421, 31349207266, 31365221561, 31380614160, 31395383856,
  31409529371, 31423049352, 31435942362, 31448206868, 31459841229, 31470843672, 31481215633, 31490958530, 31500074123, 31508564323,
  31516430475, 31523673904, 31530295892, 31536297728, 31541680683, 31546446008, 31550594936, 31554128656, 31557048365, 31559355240,
  31561050440, 31562135106, 31562610333, 31562477171, 31561736705, 31560390056, 31558438216, 31555882133, 31552722844, 31548961342,
  31544598627, 31539635822, 31534073833, 31527913517, 31521155743, 31513801417, 31505851368, 31497306406, 31488167322, 31478434887,
  31468109854, 31457192985, 31445685024, 31433586664, 31420898579, 31407621453, 31393755952, 31379302783, 31364262572, 31348635827,
  31332423102, 31315624930, 31298242374, 31280275466, 31261724710, 31242590589, 31222873565, 31202574080, 31181692554, 31160229385,
  31138184952, 31115559576, 31092353592, 31068567313, 31044201030, 31019255012, 30993729506, 30967624700, 30940940795, 30913677970,
  30885836381, 30857416160, 30828417379, 30798840123, 30768684454, 30737950409, 30706638002, 30674747221, 30642278029, 30609230365,
  30575604101, 30541399125, 30506615298, 30471252454, 30435310403, 30398788925, 30361688290, 30324009169, 30285751163, 30246913930,
  30207497012, 30167499920, 30126922227, 30085763384, 30044022811, 30001700455, 29958795669, 29915307773, 29871236053, 29826579763,
  29781338122, 29735510314, 29689095589, 29642093059, 29594501798, 29546320844, 29497549303, 29448186134, 29398230256, 29347680658,
  29296536176, 29244795943, 29192458821, 29139523512, 29085988673, 29031852914, 28977114797, 28921772959, 28865825861, 28809271915,
  28752109478, 28694336854, 28635952423, 28576954374, 28517340837, 28457109882, 28396259717, 28334788390, 28272693574, 28209973196,
  28146625039, 28082646680, 28018035862, 27952789989, 27886906686, 27820383156, 27753216742, 27685404634, 27616943915, 27547831592,
  27478064546, 27407639527, 27336553193, 27264802081, 27192382605, 27119291060, 27045523572, 26971076267, 26895944967, 26820125331,
  26743612846, 26666402815, 26588490343, 26509870330, 26430537448, 26350486135, 26269710568, 26188204716, 26105962158, 26022976147,
  25939239581, 25854744966, 25769484376, 25683449409, 25596631131, 25509020038, 25420605907, 25331377744, 25241323660, 25150430715,
  25058684728, 24966069991, 24872568916, 24778161502, 24682823680, 24587098057, 24490982893, 24394538027, 24297790705, 24200646506,
  24103103627, 24005155979, 23906805987, 23808051792, 23708891514, 23609323252, 23509340699, 23408946306, 23308138112, 23206914136,
  23105272376, 23003206286, 22900709237, 22797788271, 22694450515, 22590675358, 22486455941, 22381808811, 22276727077, 22171213278,
  22065289104, 21958918778, 21852095157, 21744820733, 21637102933, 21528929552, 21420298161, 21311206290, 21201651462, 21091631157,
  20981147930, 20870199232, 20758777309, 20646879505, 20534508407, 20421661328, 20308346187, 20194549603, 20080252588, 19965463082,
  19850178200, 19734488636, 19618220086, 19501452833, 19384183863, 19266410119, 19148128503, 19029335875, 18910029049, 18790204795,
  18669853936, 18548979055, 18427576781, 18305643693, 18183176321, 18060171141, 17936618388, 17812520630, 17687874182, 17562675315,
  17436920216, 17310598560, 17183712902, 17056259273, 16928233614, 16799631812, 16670449687, 16540682991, 16410327404, 16279371607,
  16147818068, 16015662244, 15882899511, 15749525164, 15615534416, 15481010169, 15346020794, 15210384948, 15074112237, 14937182377,
  14799589861, 14661344470, 14522425110, 14382825981, 14242636193, 14101754546, 13960174854, 13817890832, 13674896036, 13531183903,
  13386747748, 13241597860, 13095710069, 12949077245, 12801692063, 12653565068, 12504670572, 12355000775, 12204566376, 12053340427,
  11901372110, 11748614556, 11595039498, 11440637920, 11285400532, 11129317825, 10972400897, 10814618824, 10655961311, 10496417803,
  10335977406, 10174651416, 10012405803, 9849228695, 9685107887, 9520065102, 9354071173, 9187060698, 9019074205, 8850085200,
  8680056547, 8509014083, 8336897624, 8163742569, 7989474496, 7814114579, 7637633997, 7460011897, 7281232337, 7101271009,
  6920102399, 6737707573, 6554062855, 6369143702, 6182926343, 5995378419, 5806495840, 5616223218, 5424528663, 5231378551,
  5036737076, 4840565966, 4642825356, 4443471598, 4242459164, 4039738602, 3835268340, 3628976374, 3420800748, 3210674254,
  2998523166, 2784266558, 2567815729, 2349071793, 2127928798, 1904255172, 1677909354, 1448728473, 1216521921, 981065744,
  742086133, 499247729, 252122903, 0]

private def c171_out : List Nat :=
[0, 193631921, 386665241, 579099925, 770935939, 962173250, 1152811826, 1342851636, 1532292648, 1721134833,
  1909378161, 2097022604, 2284068134, 2470514724, 2656362349, 2841610983, 3026260602, 3210311183, 3393762703, 3576615141,
  3758868475, 3940522686, 4121577754, 4302033661, 4481890390, 4661147924, 4839806248, 5017865347, 5195325207, 5372185815,
  5548447158, 5724109226, 5899172007, 6073635492, 6247499673, 6420764541, 6593430089, 6765496310, 6936963199, 7107830751,
  7278098962, 7447767828, 7616837347, 7785307517, 7953178337, 8120449806, 8287121925, 8453194694, 8618668116, 8783542192,
  8947816925, 9111492319, 9274568378, 9437045107, 9598922511, 9760200596, 9920879368, 10080958834, 10240439002, 10399319879,
  10557601473, 10715283792, 10872366845, 11028850642, 11184735191, 11340020502, 11494706585, 11648793449, 11802281105, 11955169562,
  12107458831, 12259148921, 12410239843, 12560731606, 12710624221, 12859917697, 13008612043, 13156707268, 13304203382, 13451100392,
  13597398307, 13743097135, 13888196882, 14032697555, 14176599159, 14319901700, 14462605182, 14604709609, 14746214983, 14887121306,
  15027428579, 15167136802, 15306245973, 15444756089, 15582667147, 15719979141, 15856692064, 15992805908, 16128320663, 16263236318,
  16397552859, 16531270271, 16664388537, 16796907638, 16928827553, 17060148258, 17190869727, 17320991932, 17450514841, 17579438422,
  17707762637, 17835487448, 17962612812, 18089138683, 18215065012, 18340391747, 18465118832, 18589246207, 18712773808, 18835701567,
  18958029411, 19079757264, 19200885044, 19321412664, 19441340031, 19560667049, 19679393614, 19797519616, 19915044940, 20031969463,
  20148293055, 20264015579, 20379136889, 20493656830, 20607575239, 20720891961, 20833606850, 20945719772, 21057230605, 21168139233,
  21278445551, 21388149461, 21497250873, 21605749705, 21713645882, 21820939337, 21927630010, 22033717849, 22139202808, 22244084849,
  22348363940, 22452040056, 22555113177, 22657583291, 22759450392, 22860714479, 22961375557, 23061433637, 23160888735, 23259740874,
  23357990082, 23455636392, 23552679843, 23649120478, 23744958345, 23840193496, 23934825988, 24028855882, 24122283242, 24215108138,
  24307330643, 24398950834, 24489968790, 24580384596, 24670198338, 24759410107, 24848019997, 24936028105, 25023434530, 25110239373,
  25196442740, 25282044739, 25367045481, 25451445076, 25535243639, 25618441285, 25701038131, 25783034296, 25864429902, 25945225070,
  26025419923, 26105014586, 26184009185, 26262403845, 26340198694, 26417393860, 26493989470, 26569985653, 26645382538, 26720180253,
  26794378928, 26867978690, 26940979667, 27013381988, 27085185779, 27156391166, 27226998275, 27297007230, 27366418155, 27435231171,
  27503446399, 27571063958, 27638083965, 27704506535, 27770331781, 27835559817, 27900190761, 27964224727, 28027661827, 28090502169,
  28152745858, 28214392995, 28275443678, 28335898000, 28395756055, 28455017931, 28513683712, 28571753477, 28629227301, 28686105253,
  28742387397, 28798073793, 28853164495, 28907659550, 28961559001, 29014862885, 29067571233, 29119684068, 29171201408, 29222123264,
  29272449642, 29322180541, 29371315952, 29419855859, 29467800238, 29515149057, 29561902275, 29608059843, 29653621702, 29698587786,
  29742958018, 29786732312, 29829910571, 29872492690, 29914478552, 29955868030, 29996660986, 30036857271, 30076456723, 30115459169,
  30153864422, 30191672284, 30228882542, 30265494972, 30301509333, 30336925371, 30371742817, 30405961386, 30439580778, 30472600676,
  30505020747, 30536840639, 30568059983, 30598678390, 30628695453, 30658110744, 30686923816, 30715134199, 30742741400, 30769744905,
  30796144174, 30821938641, 30847127715, 30871710777, 30895687179, 30919056242, 30941817258, 30963969484, 30985512143, 31006444421,
  31026765465, 31046474380, 31065570229, 31084052027, 31101918741, 31119169283, 31135802508, 31151817208, 31167212108, 31181985857,
  31196137020, 31209664070, 31222565370, 31234839155, 31246486836, 31257509807, 31267909444, 31277687463, 31286845731, 31295385551,
  31303308208, 31310614945, 31317307010, 31323385635, 31328852032, 31333707395, 31337952875, 31341589630, 31344618800, 31347041506,
  31348858852, 31350071897, 31350681654, 31350689172, 31350095536, 31348901703, 31347108586, 31344717187, 31341728464, 31338143383,
  31333963032, 31329188283, 31323819961, 31317858901, 31311305977, 31304161985, 31296427704, 31288103892, 31279191290, 31269690619,
  31259602611, 31248927978, 31237667384, 31225821472, 31213390898, 31200376297, 31186778347, 31172597644, 31157834670, 31142489949,
  31126563987, 31110057816, 31092971444, 31075305347, 31057059981, 31038235781, 31018833163, 30998852521, 30978294228, 30957158637,
  30935446044, 30913156758, 30890291068, 30866849241, 30842831521, 30818238131, 30793069236, 30767325013, 30741005619, 30714111186,
  30686641825, 30658597584, 30629978527, 30600784694, 30571016102, 30540672742, 30509754581, 30478261563, 30446193605, 30413550560,
  30380332295, 30346538652, 30312169446, 30277224467, 30241703477, 30205606725, 30168934857, 30131687457, 30093864165, 30055464507,
  30016487978, 29976934133, 29936802407, 29896092205, 29854803455, 29812935494, 29770487628, 29727459129, 29683849236, 29639657154,
  29594882053, 29549523169, 29503579601, 29457050411, 29409934624, 29362231332, 29313939483, 29265057984, 29215585813, 29165521794,
  29114865048, 29063614425, 29011768618, 28959326274, 28906285993, 28852646329, 28798405908, 28743563185, 28688116562, 28632064389,
  28575404963, 28518136656, 28460257650, 28401766070, 28342659979, 28282937580, 28222596914, 28161635652, 28100051715, 28037842882,
  27975006728, 27911540993, 27847443078, 27782710606, 27717340779, 27651330939, 27584678275, 27517379871, 27449432735, 27380833749,
  27311579665, 27241667144, 27171092726, 27099852829, 27027943754, 26955361632, 26882102595, 26808162472, 26733536930, 26658221466,
  26582211394, 26505501829, 26428087685, 26349963648, 26271124169, 26191563443, 26111275456, 26030253808, 25948491774, 25865982274,
  25782717840, 25698690574, 25613892106, 25528313535, 25441945394, 25354777501, 25266798906, 25177997770, 25088361210, 24997875108,
  24906523827, 24814289861, 24721153304, 24627090207, 24532641040, 24437804072, 24342577563, 24247021352, 24151162685, 24054907141,
  23958252916, 23861193923, 23763732586, 23665867046, 23567595422, 23468915815, 23369821917, 23270316179, 23170396640, 23070061319,
  22969308214, 22868130779, 22766522385, 22664490074, 22562040973, 22459154471, 22355823709, 22252065234, 22147872155, 22043247011,
  21938211491, 21832729820, 21726794854, 21620409085, 21513579940, 21406295214, 21298552477, 21190349261, 21081683088, 20972551438,
  20862956866, 20752896822, 20642363553, 20531354403, 20419871960, 20307913535, 20195487049, 20082579119, 19969170759, 19855269907,
  19740873680, 19626072771, 19510692876, 19394814278, 19278433962, 19161548873, 19044155912, 18926251938, 18807833766, 18688898167,
  18569435962, 18449449736, 18328936117, 18207891684, 18086312966, 17964196441, 17841532342, 17718323239, 17594565446, 17470255234,
  17345388790, 17219955789, 17093958786, 16967393812, 16840256807, 16712543659, 16584250189, 16455372148, 16325905216, 16195838074,
  16065173190, 15933906021, 15802031943, 15669546251, 15536444158, 15402808565, 15268707845, 15133960653, 14998576597, 14862535391,
  14725831529, 14588474793, 14450444087, 14311733612, 14172432478, 14032439486, 13891748448, 13750353081, 13608246940, 13465423462,
  13321875962, 13177614729, 13032615593, 12886871423, 12740374895, 12593136555, 12445130714, 12296349572, 12146803828, 11996466533,
  11845386871, 11693517972, 11540831569, 11387318645, 11232969911, 11077775859, 10921747586, 10764854168, 10607085310, 10448430457,
  10288878715, 10128441379, 9967084421, 9804795968, 9641563814, 9477409684, 9312304409, 9146182588, 8979084749, 8810984399,
  8641844401, 8471690592, 8300462788, 8128196388, 7954816970, 7780345708, 7604753781, 7428020336, 7250129430, 7071056756,
  6890776801, 6709270629, 6526514565, 6342484067, 6157155363, 5970496093, 5782502168, 5593118201, 5402312301, 5210050843,
  5016298023, 4821015567, 4624163611, 4425698507, 4225574727, 4023742820, 3820161213, 3614757902, 3407470931, 3198233092,
  2986970659, 2773602706, 2558040532, 2340185250, 2119930909, 1897145938, 1671688774, 1443396547, 1212078649, 977511127,
  739420171, 497470421, 251234249, 0]

private def c172_m0 : List Nat :=
[0, 191309013, 382025885, 572150610, 761683184, 950623603, 1138971863, 1326727961, 1513891895, 1700463664,
  1886443267, 2071830703, 2256625973, 2440829078, 2624440020, 2807458802, 2989885427, 3171719898, 3352962221, 3533612400,
  3713670442, 3893136353, 4072010141, 4250291813, 4427981379, 4605078847, 4781584228, 4957497533, 5132818773, 5307547960,
  5481685107, 5655230227, 5828183334, 6000544442, 6172313567, 6343490725, 6514075931, 6684069203, 6853470559, 7022280016,
  7190497593, 7358123309, 7525157183, 7691599236, 7857449488, 8022707960, 8187374673, 8351449650, 8514932913, 8677824485,
  8840124389, 9001832648, 9162949286, 9323474327, 9483407796, 9642749717, 9801500115, 9959659015, 10117226442, 10274202421,
  10430586978, 10586380137, 10741581925, 10896192366, 11050211486, 11203639310, 11356475862, 11508721168, 11660375252, 11811438139,
  11961909852, 12111790416, 12261079853, 12409778187, 12557885439, 12705401632, 12852326787, 12998660924, 13144404064, 13289556226,
  13434117428, 13578087687, 13721467020, 13864255443, 14006452971, 14148059617, 14289075393, 14429500311, 14569334381, 14708577611,
  14847230008, 14985291578, 15122762324, 15259642250, 15395931355, 15531629639, 15666737098, 15801253728, 15935179521, 16068514468,
  16201258558, 16333411776, 16464974106, 16595945529, 16726326024, 16856115565, 16985314126, 17113921676, 17241938182, 17369363606,
  17496197909, 17622441046, 17748092970, 17873153629, 17997622968, 18121500927, 18244787441, 18367482442, 18489585856, 18611097604,
  18732017602, 18852345760, 18972081983, 19091226169, 19209778210, 19327737991, 19445105390, 19561880277, 19678062515, 19793651957,
  19908648446, 20023051836, 20136861988, 20250078773, 20362702068, 20474731763, 20586167758, 20697009960, 20807258285, 20916912656,
  21025973003, 21134439263, 21242311381, 21349589308, 21456273002, 21562362428, 21667857557, 21772758367, 21877064842, 21980776971,
  22083894750, 22186418180, 22288347268, 22389682027, 22490422474, 22590568632, 22690120528, 22789078196, 22887441675, 22985211008,
  23082386243, 23178967432, 23274954631, 23370347901, 23465147307, 23559352916, 23652964800, 23745983035, 23838407699, 23930238875,
  24021476648, 24112121107, 24202172343, 24291630450, 24380495526, 24468767670, 24556446985, 24643533575, 24730027547, 24815929011,
  24901238079, 24985954863, 25070079477, 25153612037, 25236552661, 25318901467, 25400658575, 25481824106, 25562398183, 25642380928,
  25721772464, 25800572916, 25878782409, 25956401067, 26033429015, 26109866379, 26185713283, 26260969853, 26335636213, 26409712486,
  26483198797, 26556095268, 26628402021, 26700119176, 26771246854, 26841785173, 26911734251, 26981094203, 27049865142, 27118047181,
  27185640431, 27252644999, 27319060991, 27384888514, 27450127678, 27514778589, 27578841350, 27642316061, 27705202818, 27767501715,
  27829212840, 27890336278, 27950872112, 28010820422, 28070181283, 28128954764, 28187140930, 28244739840, 28301751549, 28358176106,
  28414013555, 28469263934, 28523927274, 28578003602, 28631492938, 28684395295, 28736710680, 28788439093, 28839580529, 28890134976,
  28940102415, 28989482818, 29038276149, 29086482364, 29134101412, 29181133233, 29227577756, 29273434903, 29318704586, 29363386707,
  29407481159, 29450987823, 29493906571, 29536237265, 29577979756, 29619133881, 29659699468, 29699676332, 29739064275, 29777863086,
  29816072542, 29853692405, 29890722424, 29927162334, 29963011854, 29998270687, 30032938523, 30067015033, 30100499872, 30133392677,
  30165693068, 30197400646, 30228514993, 30259035670, 30288962219, 30318294159, 30347030988, 30375172181, 30402717188, 30429665433,
  30456016316, 30481769208, 30506923451, 30531478359, 30555433214, 30578787264, 30601539724, 30623689772, 30645236548, 30666179150,
  30686516633, 30706248006, 30725372230, 30743888211, 30761794800, 30779090784, 30795774884, 30811845746, 30827301934, 30842141918,
  30856364063, 30869966603, 30882950907, 30895318324, 30907070185, 30918207805, 30928732838, 30938647088, 30947951798, 30956648194,
  30964737459, 30972220784, 30979099341, 30985374286, 30991046757, 30996117847, 31000588658, 31004460275, 31007733764, 31010410173,
  31012490507, 31013975726, 31014866825, 31015164835, 31014870661, 31013985163, 31012509293, 31010443956, 31007790067, 31004548662,
  31000720563, 30996306546, 30991307396, 30985723937, 30979556918, 30972807069, 30965475101, 30957561707, 30949067561, 30939993348,
  30930339734, 30920107336, 30909296753, 30897908595, 30885943452, 30873401958, 30860284664, 30846592009, 30832324474, 30817482522,
  30802067139, 30786078293, 30769516419, 30752381932, 30734675225, 30716396673, 30697546630, 30678125429, 30658133382, 30637570746,
  30616437792, 30594734770, 30572461908, 30549619412, 30526207468, 30502226202, 30477675757, 30452556251, 30426867781, 30400610421,
  30373784185, 30346389100, 30318425173, 30289892384, 30260790691, 30231120028, 30200880304, 30170071404, 30138693147, 30106745369,
  30074227878, 30041140459, 30007482869, 29973254840, 29938456586, 29903088718, 29867150790, 29830642413, 29793563083, 29755912266,
  29717689490, 29678894162, 29639525658, 29599583876, 29559068127, 29517977690, 29476311811, 29434069703, 29391250546, 29347853485,
  29303877731, 29259322358, 29214186404, 29168468870, 29122168825, 29075285194, 29027816862, 28979762782, 28931121759, 28881892888,
  28832074999, 28781666764, 28730666809, 28679073715, 28626886016, 28574102319, 28520721059, 28466740621, 28412159337, 28356975486,
  28301187422, 28244793311, 28187791262, 28130179322, 28071955677, 28013118353, 27953665008, 27893593549, 27832901742, 27771587148,
  27709647494, 27647080170, 27583882787, 27520052537, 27455586751, 27390482609, 27324737186, 27258347481, 27191310368, 27123622593,
  27055280809, 26986281552, 26916621235, 26846296153, 26775302436, 26703636211, 26631293307, 26558269391, 26484559960, 26410160328,
  26335065615, 26259270737, 26182770387, 26105559022, 26027630845, 25948979851, 25869599651, 25789483533, 25708624434, 25627014902,
  25544647059, 25461512556, 25377602519, 25292907509, 25207417376, 25121121208, 25034007208, 24946062539, 24857273138, 24767623431,
  24677095984, 24585670980, 24493324579, 24400593813, 24307476978, 24213972342, 24120078165, 24025854286, 23931327951, 23836404738,
  23741082845, 23645356183, 23549227178, 23452693970, 23355754678, 23258407403, 23160645836, 23062472429, 22963885222, 22864882232,
  22765461458, 22665616355, 22565340292, 22464640313, 22363523544, 22261969373, 22159970943, 22057544800, 21954684053, 21851391240,
  21747688052, 21643538713, 21538936079, 21433882642, 21328385829, 21222433435, 21116023030, 21009152146, 20901818305, 20794018987,
  20685756746, 20577029034, 20467828097, 20358151279, 20248001168, 20137375075, 20026280921, 19914705323, 19802629295, 19690060775,
  19576996880, 19463528302, 19349480738, 19234934472, 19119886488, 19004333730, 18888273101, 18771701459, 18654615619, 18537012352,
  18418882479, 18300228585, 18181047297, 18061335196, 17941088810, 17820304616, 17698972849, 17577096077, 17454670615, 17331692734,
  17208158622, 17084057952, 16959393280, 16834160638, 16708355965, 16581975149, 16455014010, 16327468301, 16199333701, 16070598890,
  15941266338, 15811331500, 15680789754, 15549636394, 15417866633, 15285563372, 15152794984, 15019380124, 14885328400, 14750619526,
  14615247996, 14479223591, 14342525217, 14205147074, 14067178272, 13928517612, 13789158906, 13649095871, 13508322062, 13366830916,
  13224615747, 13081686846, 12938020041, 12793608203, 12648444007, 12502537999, 12355864490, 12208415680, 12060202267, 11911197304,
  11761449974, 11610913406, 11459559335, 11307378743, 11154362341, 11000500621, 10845804680, 10690243593, 10533807066, 10376484545,
  10218265134, 10059160130, 9899135503, 9738179381, 9576279559, 9413457761, 9249684818, 9084895329, 8919129822, 8752361804,
  8584554138, 8415732661, 8245837188, 8074903119, 7902856033, 7729717102, 7555457507, 7380056393, 7203497819, 7025757477,
  6846809854, 6666636014, 6485212282, 6302514115, 6118517743, 5933190805, 5746529212, 5558477576, 5369004007, 5178074881,
  4985654392, 4791704268, 4596184644, 4399051872, 4200260424, 3999760848, 3797511572, 3593440593, 3387485953, 3179580446,
  2969650344, 2757614723, 2543384881, 2326861931, 2107939922, 1886487283, 1662362451, 1435402556, 1205416990, 972181799,
  735423175, 494805757, 249901917, 0]

private def c172_out : List Nat :=
[0, 191297748, 382003387, 572116912, 761638318, 950567602, 1138904760, 1326649789, 1513802688, 1700363455,
  1886332089, 2071708591, 2256492961, 2440685200, 2624285311, 2807293296, 2989709158, 3171532902, 3352764532, 3533404054,
  3713451474, 3892906799, 4071770037, 4250041195, 4427720283, 4604807310, 4781302286, 4957205223, 5132516131, 5307235023,
  5481361912, 5654896812, 5827839736, 6000190699, 6171949717, 6343116805, 6513691980, 6683675259, 6853066660, 7021866201,
  7190073900, 7357689777, 7524713851, 7691146143, 7856986673, 8022235462, 8186892532, 8350957906, 8514431605, 8677313653,
  8839604073, 9001302888, 9162410123, 9322925801, 9482849947, 9642182586, 9800923743, 9959073442, 10116631709, 10273598570,
  10429974049, 10585758172, 10740950965, 10895552453, 11049562661, 11202981615, 11355809340, 11508045860, 11659691200, 11810745385,
  11961208439, 12111080386, 12260361249, 12409051051, 12557149814, 12704657561, 12851574312, 12997900089, 13143634911, 13288778798,
  13433331768, 13577293839, 13720665028, 13863445350, 14005634820, 14147233452, 14288241258, 14428658250, 14568484437, 14707719828,
  14846364430, 14984418249, 15121881289, 15258753553, 15395035041, 15530725752, 15665825683, 15800334829, 15934253183, 16067580735,
  16200317475, 16332463388, 16464018458, 16594982666, 16725355990, 16855138406, 16984329887, 17112930402, 17240939918, 17368358398,
  17495185801, 17621422084, 17747067200, 17872121096, 17996583717, 18120455004, 18243734892, 18366423312, 18488520191, 18610025450,
  18730939004, 18851260765, 18970990636, 19090128516, 19208674297, 19326627864, 19443989095, 19560757861, 19676934023, 19792517435,
  19907507941, 20021905394, 20135709656, 20248920596, 20361538093, 20473562036, 20584992325, 20695828868, 20806071580, 20915720384,
  21024775211, 21133235997, 21241102687, 21348375233, 21455053593, 21561137731, 21666627619, 21771523234, 21875824560, 21979531587,
  22082644310, 22185162731, 22287086856, 22388416698, 22489152275, 22589293609, 22688840728, 22787793665, 22886152459, 22983917154,
  23081087797, 23177664440, 23273647140, 23369035957, 23463830956, 23558032204, 23651639774, 23744653741, 23837074183, 23928901183,
  24020134826, 24110775201, 24200822399, 24290276514, 24379137644, 24467405888, 24555081349, 24642164131, 24728654340, 24814552087,
  24899857484, 24984570642, 25068691676, 25152220702, 25235157837, 25317503199, 25399256909, 25480419088, 25560989857, 25640969340,
  25720357660, 25799154941, 25877361307, 25954976884, 26032001796, 26108436168, 26184280126, 26259533794, 26334197297, 26408270758,
  26481754301, 26554648049, 26626952123, 26698666645, 26769791734, 26840327508, 26910274085, 26979631580, 27048400107, 27116579778,
  27184170703, 27251172991, 27317586747, 27383412078, 27448649093, 27513297898, 27577358597, 27640831290, 27703716073, 27766013038,
  27827722275, 27888843868, 27949377901, 28009324453, 28068683598, 28127455406, 28185639942, 28243237265, 28300247430, 28356670486,
  28412506476, 28467755438, 28522417404, 28576492400, 28629980446, 28682881555, 28735195734, 28786922983, 28838063297, 28888616664,
  28938583064, 28987962470, 29036754846, 29084960148, 29132578324, 29179609313, 29226053046, 29271909444, 29317178419, 29361859873,
  29405953698, 29449459777, 29492377980, 29534708170, 29576450197, 29617603899, 29658169103, 29698145624, 29737533264, 29776331813,
  29814541046, 29852160726, 29889190602, 29925630408, 29961479863, 29996738672, 30031406522, 30065483086, 30098968018, 30131860956,
  30164161519, 30195869307, 30226983903, 30257504867, 30287431742, 30316764047, 30345501280, 30373642914, 30401188400, 30428137163,
  30454488602, 30480242087, 30505396962, 30529952539, 30553908101, 30577262896, 30600016138, 30622167006, 30643714638, 30664658134,
  30684996548, 30704728889, 30723854117, 30742371140, 30760278807, 30777575906, 30794261157, 30810333207, 30825790619, 30840631863,
  30854855304, 30868459176, 30881444847, 30893813667, 30905566967, 30916706061, 30927232603, 30937148396, 30946454684, 30955152692,
  30963243603, 30970728608, 30977608880, 30983885573, 30989559825, 30994632729, 30999105388, 31002978885, 31006254286, 31008932640,
  31011014951, 31012502179, 31013395319, 31013695401, 31013403331, 31012519969, 31011046265, 31008983125, 31006331464, 31003092318,
  30999266508, 30994854810, 30989858009, 30984276929, 30978112319, 30971364908, 30964035407, 30956124509, 30947632888, 30938561229,
  30928910198, 30918680412, 30907872469, 30896486979, 30884524532, 30871985762, 30858871220, 30845181344, 30830916616, 30816077498,
  30800664976, 30784679018, 30768120059, 30750988512, 30733284773, 30715009215, 30696162192, 30676744036, 30656755060, 30636195521,
  30615065690, 30593365816, 30571096127, 30548256829, 30524848108, 30500870090, 30476322917, 30451206708, 30425521559, 30399267544,
  30372444677, 30345052986, 30317092476, 30288563128, 30259464900, 30229797725, 30199561512, 30168756146, 30137381446, 30105437248,
  30072923360, 30039839566, 30006185624, 29971961265, 29937166703, 29901802549, 29865868357, 29829363738, 29792288187, 29754641171,
  29716422217, 29677630732, 29638266093, 29598328197, 29557816355, 29516729846, 29475067915, 29432829776, 29390014608, 29346621557,
  29302649833, 29258098510, 29212966626, 29167253182, 29120957247, 29074077745, 29026613561, 28978563649, 28929926813, 28880702149,
  28830888486, 28780484495, 28729488803, 28677899991, 28625716593, 28572937215, 28519560293, 28465584210, 28411007300, 28355827841,
  28300044187, 28243654504, 28186656900, 28129049423, 28070830259, 28011997434, 27952548605, 27892481679, 27831794422, 27770484395,
  27708549325, 27645986602, 27582793837, 27518968221, 27454507086, 27389407612, 27323666873, 27257281867, 27190249470, 27122566427,
  27054229391, 26985234898, 26915579361, 26845259075, 26774270169, 26702608771, 26630270709, 26557251651, 26483547092, 26409152348,
  26334062538, 26258272579, 26181777162, 26104570745, 26026647531, 25948001514, 25868626306, 25788515195, 25707661116, 25626056619,
  25543693825, 25460564386, 25376659427, 25291969508, 25206484481, 25120193432, 25033084565, 24945145043, 24856360802, 24766716268,
  24676194009, 24584774206, 24492433019, 24399707467, 24306595846, 24213096424, 24119207461, 24024988796, 23930467674, 23835549675,
  23740232996, 23644511548, 23548387757, 23451859763, 23354925685, 23257583623, 23159827270, 23061659077, 22963077084, 22864079308,
  22764663748, 22664823859, 22564553010, 22463858245, 22362746690, 22261197733, 22159204516, 22056783587, 21953928053, 21850640454,
  21746942480, 21642798355, 21538200935, 21433152711, 21327661112, 21221713932, 21115308741, 21008443070, 20901114442, 20793320338,
  20685063311, 20576340813, 20467145090, 20357473486, 20247328589, 20136707710, 20025618770, 19914048386, 19801977571, 19689414265,
  19576355584, 19462892220, 19348849870, 19234308817, 19119266047, 19003718503, 18887663088, 18771096660, 18654016034, 18536417980,
  18418293321, 18299644640, 18180468566, 18060761678, 17940520506, 17819741526, 17698414973, 17576543415, 17454123167, 17331150500,
  17207621602, 17083526146, 16958866688, 16833639259, 16707839800, 16581464198, 16454508273, 16326967778, 16198838391, 16070108794,
  15940781455, 15810851831, 15680315298, 15549167151, 15417402604, 15285104557, 15152341383, 15018931737, 14884885226, 14750181566,
  14614815250, 14478796059, 14342102899, 14204729970, 14066766382, 13928110936, 13788757444, 13648699622, 13507931027, 13366445094,
  13224235139, 13081311451, 12937649860, 12793243236, 12648084254, 12502183460, 12355515164, 12208071567, 12059863368, 11910863619,
  11761121502, 11610590148, 11459241290, 11307065912, 11154054724, 11000198218, 10845507491, 10689951618, 10533520305, 10376202997,
  10217988800, 10058889010, 9898869597, 9737918689, 9576024081, 9413207497, 9249439768, 9084655493, 8918895200, 8752132395,
  8584329943, 8415513679, 8245623420, 8074694565, 7902652692, 7729518975, 7555264593, 7379868693, 7203315333, 7025580205,
  6846637796, 6666469170, 6485050652, 6302357699, 6118366541, 5933044817, 5746388438, 5558342016, 5368873661, 5177949749,
  4985534474, 4791589564, 4596075154, 4398947596, 4200161362, 3999667000, 3797422938, 3593357173, 3387407747, 3179507453,
  2969582565, 2757552157, 2543327528, 2326809792, 2107892997, 1886445571, 1662325953, 1435371272, 1205390920, 972160943,
  735407533, 494795329, 249896703, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 643 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 513 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 105222462 106038140 1000000 tailC_130_1024 513 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 364826638299 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    364826638299 * 815678 ^ 120 ≤ 9 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 9 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 643, (runPrimalTours 643 130 1024 120 (gsInitList180 643)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 643) (b := 130) (epsP := 1024) (s_sub_b := 513) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 105222462) (bp := 106038140) (p := 815678) (q := 1000000)
    (D := 1000000000) (A := 364826638299) (B := 9) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 643 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 474) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 643 170 44000 6 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 473) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 643 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 472) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 643 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 471) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 643 172 44000 3 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 471) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 643 172 44000 17 c171_out = c172_out := by
  have ha0 : runPrimalTours 643 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 643 172 44000 17 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 643 172 44000 t c171_out) (show (17 : Nat) = 14 + 3 from rfl)).trans
      ((runPrimalTours_add 643 172 44000 14 3 c171_out).trans
        ((congrArg (runPrimalTours 643 172 44000 3) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 643 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 643 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 191293938 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 643 W14_D_FIN W14_EPS_172 (runCone 643 w14OuterCone c172_out) = 191293938 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 191293938 D24 (2991676 * 2991676) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 643 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 643 643 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 643 643 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 643, (gsSchedUQ24_180 643 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 643 w14OuterStages = (runPrimalTours 643 172 W14_EPS_172 17 (runPrimalTours 643 171 W14_EPS_172 2 (runPrimalTours 643 170 W14_EPS_172 6 (runPrimalTours 643 169 W14_EPS_172 3 (runPrimalTours 643 130 W14_EPS_PRE 120 (gsInitList180 643)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 643 w14OuterStages = (runPrimalTours 643 172 44000 17 (runPrimalTours 643 171 44000 2 (runPrimalTours 643 170 44000 6 (runPrimalTours 643 169 44000 3 (runPrimalTours 643 130 1024 120 (gsInitList180 643)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 643, (runPrimalTours 643 169 44000 3 (runPrimalTours 643 130 1024 120 (gsInitList180 643))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 643, (runPrimalTours 643 170 44000 6 (runPrimalTours 643 169 44000 3 (runPrimalTours 643 130 1024 120 (gsInitList180 643)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h1 r hr
  have h3 : ∀ r ≤ 643, (runPrimalTours 643 171 44000 2 (runPrimalTours 643 170 44000 6 (runPrimalTours 643 169 44000 3 (runPrimalTours 643 130 1024 120 (gsInitList180 643))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 17 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 643 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 643) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 643) (le_refl 643)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 643) (le_refl 643)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 191293938 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 643 W14_D_FIN W14_EPS_172
            (runCone 643 w14OuterCone (gsSchedUQ24_180 643 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 643 W14_D_FIN W14_EPS_172 (runCone 643 w14OuterCone c172_out) := hmono_n
      _ = 191293938 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((191293938 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2991676 * 2991676 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
