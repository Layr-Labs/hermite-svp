import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 518` Hermite Multiplier (`gamma = 1004278 / 10000 = 100.427800`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 170x5 -> 171x2 -> 172x24` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `154667077` (`gamma_exact = 100.427703 <= 100.427800`).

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
def W14_GAMMA_NUM : Nat := 1004278
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 170 5 W14_EPS_172
  , .primal 171 2 W14_EPS_172
  , .primal 172 24 W14_EPS_172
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
[0, 1305884096, 2606716416, 3902496960, 5193225728, 6478902720, 7759527936, 9035101376, 10305623040, 11571092928,
  12831511040, 14086877376, 15337191936, 16582454720, 17822665728, 19057824960, 20287932416, 21512988096, 22732992000, 23947944128,
  25157844480, 26362693056, 27562489856, 28757234880, 29946928128, 31131569600, 32311159296, 33485697216, 34655183360, 35819617728,
  36979000320, 38133331136, 39282610176, 40426837440, 41566012928, 42700136640, 43829208576, 44953228736, 46072197120, 47186113728,
  48294978560, 49398791616, 50497552896, 51591262400, 52679920128, 53763526080, 54842080256, 55915582656, 56984033280, 58047432128,
  59105779200, 60159074496, 61207318016, 62250509760, 63288649728, 64321737920, 65349774336, 66372758976, 67390691840, 68403572928,
  69411402240, 70414179776, 71411905536, 72404579520, 73392201728, 74374772160, 75352290816, 76324757696, 77292172800, 78254536128,
  79211847680, 80164107456, 81111315456, 82053471680, 82990576128, 83922628800, 84849629696, 85771578816, 86688476160, 87600321728,
  88507115520, 89408857536, 90305547776, 91197186240, 92083772928, 92965307840, 93841790976, 94713222336, 95579601920, 96440929728,
  97297205760, 98148430016, 98994602496, 99835723200, 100671792128, 101502809280, 102328774656, 103149688256, 103965550080, 104776360128,
  105582118400, 106382824896, 107178479616, 107969082560, 108754633728, 109535133120, 110310580736, 111080976576, 111846320640, 112606612928,
  113361853440, 114112042176, 114857179136, 115597264320, 116332297728, 117062279360, 117787209216, 118507087296, 119221913600, 119931688128,
  120636410880, 121336081856, 122030701056, 122720268480, 123404784128, 124084248000, 124758660096, 125428020416, 126092328960, 126751585728,
  127405790720, 128054943936, 128699045376, 129338095040, 129972092928, 130601039040, 131224933376, 131843775936, 132457566720, 133066305728,
  133669992960, 134268628416, 134862212096, 135450744000, 136034224128, 136612652480, 137186029056, 137754353856, 138317626880, 138875848128,
  139429017600, 139977135296, 140520201216, 141058215360, 141591177728, 142119088320, 142641947136, 143159754176, 143672509440, 144180212928,
  144682864640, 145180464576, 145673012736, 146160509120, 146642953728, 147120346560, 147592687616, 148059976896, 148522214400, 148979400128,
  149431534080, 149878616256, 150320646656, 150757625280, 151189552128, 151616427200, 152038250496, 152455022016, 152866741760, 153273409728,
  153675025920, 154071590336, 154463102976, 154849563840, 155230972928, 155607330240, 155978635776, 156344889536, 156706091520, 157062241728,
  157413340160, 157759386816, 158100381696, 158436324800, 158767216128, 159093055680, 159413843456, 159729579456, 160040263680, 160345896128,
  160646476800, 160942005696, 161232482816, 161517908160, 161798281728, 162073603520, 162343873536, 162609091776, 162869258240, 163124372928,
  163374435840, 163619446976, 163859406336, 164094313920, 164324169728, 164548973760, 164768726016, 164983426496, 165193075200, 165397672128,
  165597217280, 165791710656, 165981152256, 166165542080, 166344880128, 166519166400, 166688400896, 166852583616, 167011714560, 167165793728,
  167314821120, 167458796736, 167597720576, 167731592640, 167860412928, 167984181440, 168102898176, 168216563136, 168325176320, 168428737728,
  168527247360, 168620705216, 168709111296, 168792465600, 168870768128, 168944018880, 169012217856, 169075365056, 169133460480, 169186504128,
  169234496000, 169277436096, 169315324416, 169348160960, 169375945728, 169398678720, 169416359936, 169428989376, 169436567040, 169439092928,
  169436567040, 169428989376, 169416359936, 169398678720, 169375945728, 169348160960, 169315324416, 169277436096, 169234496000, 169186504128,
  169133460480, 169075365056, 169012217856, 168944018880, 168870768128, 168792465600, 168709111296, 168620705216, 168527247360, 168428737728,
  168325176320, 168216563136, 168102898176, 167984181440, 167860412928, 167731592640, 167597720576, 167458796736, 167314821120, 167165793728,
  167011714560, 166852583616, 166688400896, 166519166400, 166344880128, 166165542080, 165981152256, 165791710656, 165597217280, 165397672128,
  165193075200, 164983426496, 164768726016, 164548973760, 164324169728, 164094313920, 163859406336, 163619446976, 163374435840, 163124372928,
  162869258240, 162609091776, 162343873536, 162073603520, 161798281728, 161517908160, 161232482816, 160942005696, 160646476800, 160345896128,
  160040263680, 159729579456, 159413843456, 159093055680, 158767216128, 158436324800, 158100381696, 157759386816, 157413340160, 157062241728,
  156706091520, 156344889536, 155978635776, 155607330240, 155230972928, 154849563840, 154463102976, 154071590336, 153675025920, 153273409728,
  152866741760, 152455022016, 152038250496, 151616427200, 151189552128, 150757625280, 150320646656, 149878616256, 149431534080, 148979400128,
  148522214400, 148059976896, 147592687616, 147120346560, 146642953728, 146160509120, 145673012736, 145180464576, 144682864640, 144180212928,
  143672509440, 143159754176, 142641947136, 142119088320, 141591177728, 141058215360, 140520201216, 139977135296, 139429017600, 138875848128,
  138317626880, 137754353856, 137186029056, 136612652480, 136034224128, 135450744000, 134862212096, 134268628416, 133669992960, 133066305728,
  132457566720, 131843775936, 131224933376, 130601039040, 129972092928, 129338095040, 128699045376, 128054943936, 127405790720, 126751585728,
  126092328960, 125428020416, 124758660096, 124084248000, 123404784128, 122720268480, 122030701056, 121336081856, 120636410880, 119931688128,
  119221913600, 118507087296, 117787209216, 117062279360, 116332297728, 115597264320, 114857179136, 114112042176, 113361853440, 112606612928,
  111846320640, 111080976576, 110310580736, 109535133120, 108754633728, 107969082560, 107178479616, 106382824896, 105582118400, 104776360128,
  103965550080, 103149688256, 102328774656, 101502809280, 100671792128, 99835723200, 98994602496, 98148430016, 97297205760, 96440929728,
  95579601920, 94713222336, 93841790976, 92965307840, 92083772928, 91197186240, 90305547776, 89408857536, 88507115520, 87600321728,
  86688476160, 85771578816, 84849629696, 83922628800, 82990576128, 82053471680, 81111315456, 80164107456, 79211847680, 78254536128,
  77292172800, 76324757696, 75352290816, 74374772160, 73392201728, 72404579520, 71411905536, 70414179776, 69411402240, 68403572928,
  67390691840, 66372758976, 65349774336, 64321737920, 63288649728, 62250509760, 61207318016, 60159074496, 59105779200, 58047432128,
  56984033280, 55915582656, 54842080256, 53763526080, 52679920128, 51591262400, 50497552896, 49398791616, 48294978560, 47186113728,
  46072197120, 44953228736, 43829208576, 42700136640, 41566012928, 40426837440, 39282610176, 38133331136, 36979000320, 35819617728,
  34655183360, 33485697216, 32311159296, 31131569600, 29946928128, 28757234880, 27562489856, 26362693056, 25157844480, 23947944128,
  22732992000, 21512988096, 20287932416, 19057824960, 17822665728, 16582454720, 15337191936, 14086877376, 12831511040, 11571092928,
  10305623040, 9035101376, 7759527936, 6478902720, 5193225728, 3902496960, 2606716416, 1305884096, 0]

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
[0, 187097742, 373476144, 559135192, 744074871, 928295164, 1111796054, 1294577522, 1476639549, 1657982114,
  1838605197, 2018508776, 2197692829, 2376157334, 2553902269, 2730927611, 2907233338, 3082819428, 3257685858, 3431832606,
  3605259651, 3777966972, 3949954548, 4121222359, 4291770385, 4461598609, 4630707012, 4799095577, 4966764289, 5133713132,
  5299942092, 5465451156, 5630240313, 5794309552, 5957658863, 6120288238, 6282197670, 6443387153, 6603856683, 6763606257,
  6922635873, 7080945531, 7238535231, 7395404977, 7551554772, 7706984622, 7861694534, 8015684517, 8168954581, 8321504738,
  8473335001, 8624445384, 8774835904, 8924506579, 9073457427, 9221688469, 9369199727, 9515991224, 9662062984, 9807415034,
  9952047400, 10095960111, 10239153196, 10381626686, 10523380613, 10664415009, 10804729907, 10944325342, 11083201349, 11221357965,
  11358795226, 11495513170, 11631511835, 11766791259, 11901351482, 12035192542, 12168314480, 12300717335, 12432401147, 12563365956,
  12693611802, 12823138725, 12951946764, 13080035958, 13207406345, 13334057963, 13459990849, 13585205039, 13709700569, 13833477473,
  13956535783, 14078875532, 14200496749, 14321399462, 14441583698, 14561049482, 14679796836, 14797825780, 14915136331, 15031728505,
  15147602314, 15262757767, 15377194871, 15490913627, 15603914035, 15716196090, 15827759783, 15938605100, 16048732024, 16158140532,
  16266830597, 16374802185, 16482055257, 16588589769, 16694405670, 16799502902, 16903881400, 17007541091, 17110481896, 17212703727,
  17314206486, 17414990068, 17515054356, 17614399224, 17713024535, 17810930140, 17908115877, 18004581572, 18100327036, 18195352066,
  18289656441, 18383239922, 18476102289, 18568243341, 18659662893, 18750360776, 18840336838, 18929590942, 19018122972, 19105932823,
  19193020404, 19279385639, 19365028466, 19449948836, 19534146714, 19617622078, 19700374918, 19782405235, 19863713044, 19944298369,
  20024161247, 20103301724, 20181719857, 20259415713, 20336389367, 20412640904, 20488170418, 20562978012, 20637063794, 20710427883,
  20783070403, 20854991486, 20926191270, 20996669900, 21066427527, 21135464306, 21203780398, 21271375969, 21338251189, 21404406232,
  21469841277, 21534556505, 21598552105, 21661828280, 21724385232, 21786223167, 21847342290, 21907742807, 21967424924, 22026388847,
  22084634782, 22142162938, 22198973523, 22255066742, 22310442800, 22365101897, 22419044231, 22472269996, 22524779384, 22576572583,
  22627649775, 22678011138, 22727656846, 22776587067, 22824801963, 22872301690, 22919086398, 22965156233, 23010511334, 23055151833,
  23099077851, 23142289503, 23184786892, 23226570114, 23267639253, 23307994384, 23347635570, 23386562862, 23424776300, 23462275912,
  23499061712, 23535133701, 23570491867, 23605136184, 23639066610, 23672283087, 23704785540, 23736573878, 23767647992, 23798007755,
  23827653022, 23856583626, 23884799381, 23912300080, 23939085494, 23965155372, 23990509438, 24015147391, 24039068907, 24062273633,
  24084761189, 24106531168, 24127583131, 24147916611, 24167531107, 24186426085, 24204600976, 24222055174, 24238788034, 24254798872,
  24270086961, 24284651529, 24298491760, 24311606788, 24323995696, 24335657513, 24346591211, 24356795700, 24366269827, 24375012369,
  24383022031, 24390297438, 24396837130, 24402639557, 24407703067, 24412025899, 24415606172, 24418441869, 24420530820, 24421870681,
  24422458897, 24422297592, 24421388933, 24419734968, 24417337583, 24414198712, 24410320250, 24405704776, 24400353508, 24394268273,
  24387450860, 24379903021, 24371626471, 24362622887, 24352893910, 24342441142, 24331266102, 24319370319, 24306755283, 24293422446,
  24279373223, 24264608991, 24249131041, 24232940674, 24216039152, 24198427699, 24180107501, 24161079655, 24141345269, 24120905412,
  24099761115, 24077913367, 24055363119, 24032111281, 24008158724, 23983506224, 23958154571, 23932104514, 23905356760, 23877911975,
  23849770783, 23820934440, 23791404720, 23761181988, 23730266679, 23698659070, 23666359392, 23633367951, 23599684888, 23565310298,
  23530244962, 23494488874, 23458041984, 23420904191, 23383075347, 23344555254, 23305343664, 23265440411, 23224845143, 23183557458,
  23141576899, 23098903095, 23055535479, 23011473429, 22966716411, 22921263686, 22875114901, 22828269345, 22780726094, 22732484162,
  22683542500, 22633899994, 22583555624, 22532508139, 22480756220, 22428298476, 22375133443, 22321259756, 22266675799, 22211379876,
  22155370212, 22098645211, 22041203067, 21983041483, 21924158493, 21864551941, 21804219404, 21743158676, 21681367104, 21618842329,
  21555581438, 21491581703, 21426840195, 21361353849, 21295119499, 21228133819, 21160393310, 21091894357, 21022633190, 20952605879,
  20881808343, 20810236282, 20737885400, 20664751007, 20590828205, 20516111875, 20440596663, 20364276963, 20287146904, 20209200327,
  20130430771, 20050831444, 19970395288, 19889114746, 19806981845, 19723988156, 19640124751, 19555382150, 19469750264, 19383218324,
  19295774833, 19207407373, 19118102538, 19027845777, 18936621193, 18844411300, 18751196657, 18656955420, 18561662678, 18465288735,
  18368439143, 18271121826, 18173323403, 18075024891, 17976234231, 17876948543, 17777258521, 17676989866, 17576222863, 17474954501,
  17373181726, 17270901444, 17168110516, 17064805761, 16960983952, 16856635915, 16751764236, 16646365548, 16540436433, 16433973425,
  16326973003, 16219425406, 16111333205, 16002692720, 15893500225, 15783751912, 15673437459, 15562559425, 15451113846, 15339096666,
  15226503777, 15113331004, 14999574103, 14885228759, 14770283657, 14654741270, 14538597060, 14421846409, 14304484616, 14186506900,
  14067996167, 13949020795, 13829399445, 13709141730, 13588227371, 13466650868, 13344422008, 13221519703, 13097938159, 12973766493,
  12848903513, 12723343038, 12597078792, 12470104338, 12342413120, 12213998460, 12084870656, 11955005546, 11824396008, 11693034726,
  11560932254, 11428062913, 11294418912, 11160010960, 11024812119, 10888871582, 10752142490, 10614596587, 10476224868, 10337018056,
  10196966654, 10056081772, 9914332498, 9771708552, 9628199392, 9483794139, 9338504103, 9192295271, 9045155787, 8897073462,
  8748070038, 8598116364, 8447147058, 8295202669, 8142256723, 7988272106, 7833274678, 7677204278, 7520096330, 7361876438,
  7202565804, 7042135636, 6880565111, 6717838320, 6553930989, 6388817640, 6222479377, 6054892565, 5886032704, 5715876070,
  5544390353, 5371571515, 5197364226, 5021736657, 4844655250, 4666084271, 4485985525, 4304319232, 4121041838, 3936107917,
  3749468130, 3561081030, 3370874755, 3178787505, 2984752252, 2788695475, 2590536484, 2390186853, 2187548021, 1982514428,
  1774954979, 1564728710, 1351673517, 1135599816, 916285085, 693457664, 466785774, 235848950, 0]

private def eVec130 : List Nat :=
[0, 8906344, 17783161, 26630200, 35447211, 44233947, 52990163, 61715615, 70410062, 79073264,
  87704984, 96304987, 104873039, 113408908, 121912365, 130383183, 138821137, 147226003, 155597560, 163935589,
  172239873, 180510197, 188746347, 196948114, 205115289, 213247665, 221345037, 229407204, 237433965, 245425122,
  253380478, 261299841, 269183018, 277029819, 284840058, 292613549, 300350108, 308049555, 315711710, 323336398,
  330923442, 338472671, 345983913, 353457002, 360891770, 368288053, 375645690, 382964520, 390244387, 397485134,
  404686607, 411848656, 418971132, 426053886, 433096774, 440099653, 447062382, 453984823, 460866838, 467708292,
  474509054, 481268992, 487987978, 494665887, 501302592, 507897972, 514451907, 520964278, 527434970, 533863867,
  540250857, 546595831, 552898680, 559159297, 565377579, 571553423, 577686728, 583777397, 589825332, 595830440,
  601792627, 607711803, 613587879, 619420768, 625210386, 630956649, 636659475, 642318787, 647934505, 653506555,
  659034862, 664519355, 669959964, 675356620, 680709257, 686017809, 691282215, 696502413, 701678343, 706809948,
  711897172, 716939961, 721938262, 726892025, 731801200, 736665741, 741485601, 746260737, 750991107, 755676670,
  760317386, 764913219, 769464132, 773970093, 778431067, 782847025, 787217936, 791543774, 795824511, 800060124,
  804250589, 808395885, 812495991, 816550889, 820560562, 824524994, 828444172, 832318082, 836146713, 839930056,
  843668103, 847360846, 851008281, 854610408, 858167227, 861678742, 865144960, 868565891, 871941546, 875271939,
  878557087, 881797009, 884991726, 888141264, 891245646, 894304903, 897319065, 900288164, 903212236, 906091318,
  908925448, 911714670, 914459024, 917158558, 919813318, 922423354, 924988716, 927509458, 929985635, 932417302,
  934804518, 937147344, 939445841, 941700073, 943910105, 946076003, 948197835, 950275673, 952309587, 954299649,
  956245936, 958148521, 960007483, 961822900, 963594853, 965323422, 967008691, 968650743, 970249663, 971805539,
  973318457, 974788508, 976215780, 977600365, 978942356, 980241846, 981498930, 982713703, 983886262, 985016704,
  986105129, 987151635, 988156324, 989119297, 990040657, 990920507, 991758950, 992556093, 993312041, 994026900,
  994700779, 995333786, 995926029, 996477618, 996988665, 997459279, 997889574, 998279661, 998629654, 998939667,
  999209814, 999440210, 999630972, 999782214, 999894055, 999966611, 1000000000, 999994341, 999949752, 999866354,
  999744265, 999583606, 999384498, 999147062, 998871419, 998557692, 998206003, 997816474, 997389229, 996924390,
  996422083, 995882430, 995305556, 994691586, 994040645, 993352858, 992628351, 991867249, 991069678, 990235765,
  989365636, 988459417, 987517236, 986539219, 985525493, 984476187, 983391427, 982271341, 981116056, 979925702,
  978700405, 977440294, 976145498, 974816144, 973452360, 972054276, 970622020, 969155720, 967655505, 966121503,
  964553844, 962952786, 961318587, 959651500, 957951779, 956219676, 954455438, 952659314, 950831548, 948972385,
  947082065, 945160828, 943208913, 941226554, 939213987, 937171443, 935099153, 932997346, 930866250, 928706088,
  926517086, 924299464, 922053443, 919779242, 917477077, 915147163, 912789713, 910404941, 907993055, 905554264,
  903088775, 900596794, 898078525, 895534168, 892963927, 890367998, 887746581, 885099870, 882428062, 879731347,
  877009920, 874263968, 871493681, 868699247, 865880851, 863038677, 860172908, 857283725, 854371310, 851435840,
  848477492, 845496444, 842492869, 839466940, 836418831, 833348710, 830256749, 827143114, 824007972, 820851489,
  817673829, 814475154, 811255627, 808015408, 804754657, 801473530, 798172184, 794850777, 791509460, 788148389,
  784767714, 781367586, 777948156, 774509571, 771051979, 767575527, 764080358, 760566618, 757034449, 753483992,
  749915390, 746328780, 742724302, 739102093, 735462289, 731805026, 728130438, 724438659, 720729820, 717004053,
  713261488, 709502254, 705726479, 701934292, 698125817, 694301181, 690460507, 686603919, 682731539, 678843490,
  674939890, 671020861, 667086520, 663136986, 659172375, 655192803, 651198386, 647189237, 643165471, 639127198,
  635074532, 631007582, 626926458, 622831270, 618722126, 614599133, 610462398, 606312026, 602148122, 597970791,
  593780135, 589576257, 585359259, 581129242, 576886305, 572630549, 568362072, 564080971, 559787345, 555481289,
  551175233, 546869177, 542563121, 538257065, 533951009, 529644953, 525338897, 521032841, 516726785, 512420729,
  508114673, 503808617, 499502561, 495196505, 490890449, 486584393, 482278337, 477972281, 473666225, 469360169,
  465054113, 460748057, 456442001, 452135945, 447829889, 443523833, 439217777, 434911721, 430605665, 426299609,
  421993553, 417687497, 413381441, 409075385, 404769329, 400463273, 396157217, 391851161, 387545105, 383239049,
  378932993, 374626937, 370320881, 366014825, 361708769, 357402713, 353096657, 348790601, 344484545, 340178489,
  335872433, 331566377, 327260321, 322954265, 318648209, 314342153, 310036097, 305730041, 301423985, 297117929,
  292811873, 288505817, 284199761, 279893705, 275587648, 271281591, 266975534, 262669477, 258363420, 254057363,
  249751306, 245445249, 241139192, 236833135, 232527078, 228221021, 223914964, 219608907, 215302850, 210996793,
  206690736, 202384679, 198078622, 193772565, 189466508, 185160451, 180854394, 176548337, 172242280, 167936223,
  163630166, 159324109, 155018052, 150711995, 146405938, 142099881, 137793824, 133487767, 129181710, 124875653,
  120569596, 116263539, 111957482, 107651425, 103345368, 99039311, 94733254, 90427197, 86121140, 81815083,
  77509026, 73202969, 68896912, 64590855, 60284798, 55978741, 51672684, 47366627, 43060570, 38754513,
  34448456, 30142399, 25836342, 21530285, 17224228, 12918171, 8612114, 4306057, 0]

private def u130 : List Nat :=
[0, 187097743, 373476145, 559135193, 744074872, 928295165, 1111796055, 1294577523, 1476639550, 1657982115,
  1838605198, 2018508777, 2197692830, 2376157335, 2553902270, 2730927612, 2907233339, 3082819429, 3257685859, 3431832607,
  3605259652, 3777966973, 3949954549, 4121222360, 4291770386, 4461598610, 4630707013, 4799095578, 4966764290, 5133713133,
  5299942093, 5465451157, 5630240314, 5794309553, 5957658864, 6120288239, 6282197671, 6443387154, 6603856684, 6763606258,
  6922635874, 7080945533, 7238535233, 7395404979, 7551554774, 7706984624, 7861694536, 8015684519, 8168954583, 8321504740,
  8473335003, 8624445386, 8774835906, 8924506581, 9073457429, 9221688471, 9369199729, 9515991226, 9662062986, 9807415036,
  9952047402, 10095960113, 10239153198, 10381626688, 10523380615, 10664415011, 10804729909, 10944325344, 11083201351, 11221357967,
  11358795228, 11495513172, 11631511837, 11766791261, 11901351484, 12035192544, 12168314482, 12300717337, 12432401149, 12563365958,
  12693611804, 12823138727, 12951946766, 13080035960, 13207406347, 13334057965, 13459990851, 13585205041, 13709700571, 13833477475,
  13956535785, 14078875534, 14200496752, 14321399465, 14441583701, 14561049485, 14679796839, 14797825783, 14915136334, 15031728508,
  15147602317, 15262757770, 15377194874, 15490913630, 15603914038, 15716196093, 15827759786, 15938605103, 16048732027, 16158140535,
  16266830600, 16374802188, 16482055260, 16588589772, 16694405673, 16799502905, 16903881403, 17007541094, 17110481899, 17212703730,
  17314206489, 17414990071, 17515054359, 17614399227, 17713024538, 17810930143, 17908115880, 18004581575, 18100327039, 18195352069,
  18289656444, 18383239925, 18476102292, 18568243344, 18659662896, 18750360779, 18840336841, 18929590945, 19018122975, 19105932826,
  19193020407, 19279385642, 19365028469, 19449948839, 19534146717, 19617622081, 19700374921, 19782405238, 19863713047, 19944298372,
  20024161250, 20103301727, 20181719860, 20259415716, 20336389370, 20412640907, 20488170421, 20562978015, 20637063797, 20710427886,
  20783070406, 20854991489, 20926191273, 20996669903, 21066427530, 21135464309, 21203780401, 21271375972, 21338251192, 21404406235,
  21469841280, 21534556508, 21598552108, 21661828283, 21724385235, 21786223170, 21847342293, 21907742810, 21967424927, 22026388850,
  22084634785, 22142162941, 22198973526, 22255066745, 22310442803, 22365101900, 22419044234, 22472269999, 22524779387, 22576572586,
  22627649778, 22678011141, 22727656849, 22776587070, 22824801966, 22872301693, 22919086401, 22965156236, 23010511337, 23055151836,
  23099077854, 23142289506, 23184786895, 23226570117, 23267639256, 23307994387, 23347635573, 23386562865, 23424776303, 23462275915,
  23499061715, 23535133704, 23570491870, 23605136187, 23639066613, 23672283090, 23704785543, 23736573881, 23767647995, 23798007758,
  23827653025, 23856583629, 23884799384, 23912300083, 23939085497, 23965155375, 23990509441, 24015147394, 24039068910, 24062273636,
  24084761192, 24106531171, 24127583134, 24147916614, 24167531110, 24186426088, 24204600979, 24222055177, 24238788037, 24254798875,
  24270086964, 24284651532, 24298491763, 24311606791, 24323995699, 24335657516, 24346591214, 24356795703, 24366269830, 24375012372,
  24383022034, 24390297441, 24396837133, 24402639560, 24407703070, 24412025902, 24415606175, 24418441872, 24420530823, 24421870684,
  24422458900, 24422297595, 24421388936, 24419734971, 24417337586, 24414198715, 24410320253, 24405704779, 24400353511, 24394268276,
  24387450863, 24379903024, 24371626474, 24362622890, 24352893913, 24342441145, 24331266105, 24319370322, 24306755286, 24293422449,
  24279373226, 24264608994, 24249131044, 24232940677, 24216039155, 24198427702, 24180107504, 24161079658, 24141345272, 24120905415,
  24099761118, 24077913370, 24055363122, 24032111284, 24008158727, 23983506227, 23958154574, 23932104517, 23905356763, 23877911978,
  23849770786, 23820934443, 23791404723, 23761181991, 23730266682, 23698659073, 23666359395, 23633367954, 23599684891, 23565310301,
  23530244965, 23494488877, 23458041987, 23420904194, 23383075350, 23344555257, 23305343667, 23265440414, 23224845146, 23183557461,
  23141576902, 23098903098, 23055535482, 23011473432, 22966716414, 22921263689, 22875114904, 22828269348, 22780726097, 22732484165,
  22683542503, 22633899997, 22583555627, 22532508142, 22480756223, 22428298479, 22375133446, 22321259759, 22266675802, 22211379879,
  22155370215, 22098645214, 22041203070, 21983041486, 21924158496, 21864551944, 21804219407, 21743158679, 21681367107, 21618842332,
  21555581441, 21491581706, 21426840198, 21361353852, 21295119502, 21228133822, 21160393313, 21091894360, 21022633193, 20952605882,
  20881808346, 20810236285, 20737885403, 20664751009, 20590828207, 20516111877, 20440596665, 20364276965, 20287146906, 20209200329,
  20130430773, 20050831446, 19970395290, 19889114748, 19806981847, 19723988158, 19640124753, 19555382152, 19469750266, 19383218326,
  19295774835, 19207407375, 19118102540, 19027845779, 18936621195, 18844411302, 18751196659, 18656955422, 18561662680, 18465288737,
  18368439145, 18271121828, 18173323405, 18075024893, 17976234233, 17876948545, 17777258523, 17676989868, 17576222865, 17474954503,
  17373181728, 17270901446, 17168110518, 17064805763, 16960983954, 16856635917, 16751764238, 16646365550, 16540436435, 16433973427,
  16326973005, 16219425408, 16111333207, 16002692722, 15893500227, 15783751914, 15673437461, 15562559427, 15451113848, 15339096668,
  15226503779, 15113331006, 14999574105, 14885228761, 14770283659, 14654741272, 14538597062, 14421846411, 14304484618, 14186506902,
  14067996169, 13949020797, 13829399447, 13709141732, 13588227373, 13466650870, 13344422010, 13221519705, 13097938161, 12973766495,
  12848903515, 12723343039, 12597078793, 12470104339, 12342413121, 12213998461, 12084870657, 11955005547, 11824396009, 11693034727,
  11560932255, 11428062914, 11294418913, 11160010961, 11024812120, 10888871583, 10752142491, 10614596588, 10476224869, 10337018057,
  10196966655, 10056081773, 9914332499, 9771708553, 9628199393, 9483794140, 9338504104, 9192295272, 9045155788, 8897073463,
  8748070039, 8598116365, 8447147059, 8295202670, 8142256724, 7988272107, 7833274679, 7677204279, 7520096331, 7361876439,
  7202565805, 7042135637, 6880565112, 6717838321, 6553930990, 6388817641, 6222479378, 6054892566, 5886032705, 5715876071,
  5544390354, 5371571516, 5197364227, 5021736658, 4844655251, 4666084272, 4485985526, 4304319233, 4121041839, 3936107918,
  3749468131, 3561081031, 3370874756, 3178787506, 2984752253, 2788695476, 2590536485, 2390186854, 2187548022, 1982514429,
  1774954980, 1564728711, 1351673518, 1135599817, 916285086, 693457665, 466785775, 235848951, 0]

private def c170_out : List Nat :=
[0, 158978439, 317346662, 475104503, 632251791, 788788348, 944713990, 1100028527, 1254731762, 1408823489,
  1562303494, 1715171556, 1867427462, 2019071010, 2170102010, 2320520285, 2470325669, 2619518003, 2768097138, 2916062935,
  3063415263, 3210153999, 3356279030, 3501790250, 3646687563, 3790970879, 3934640116, 4077695202, 4220136070, 4361962661,
  4503174924, 4643772814, 4783756294, 4923125333, 5061879906, 5200019995, 5337545589, 5474456683, 5610753279, 5746435385,
  5881503013, 6015956182, 6149794916, 6283019244, 6415629199, 6547624821, 6679006153, 6809773243, 6939926144, 7069464913,
  7198389612, 7326700305, 7454397063, 7581479958, 7707949068, 7833804473, 7959046257, 8083674507, 8207689315, 8331090775,
  8453878982, 8576054035, 8697616035, 8818565086, 8938901294, 9058624767, 9177735615, 9296233950, 9414119886, 9531393537,
  9648055021, 9764104455, 9879541959, 9994367653, 10108581657, 10222184094, 10335175085, 10447554754, 10559323223, 10670480615,
  10781027054, 10890962662, 11000287562, 11109001877, 11217105729, 11324599238, 11431482525, 11537755709, 11643418908, 11748472239,
  11852915817, 11956749755, 12059974169, 12162589178, 12264594897, 12365991440, 12466778918, 12566957438, 12666527105, 12765488020,
  12863840281, 12961583985, 13058719225, 13155246090, 13251164665, 13346475029, 13441177258, 13535271422, 13628757587, 13721635814,
  13813906158, 13905568668, 13996623388, 14087070357, 14176909607, 14266141164, 14354765048, 14442781273, 14530189848, 14616990773,
  14703184042, 14788769640, 14873747545, 14958117726, 15041880144, 15125034752, 15207581494, 15289520303, 15370851105, 15451573815,
  15531688338, 15611194569, 15690092392, 15768381683, 15846062303, 15923134102, 15999596920, 16075450583, 16150694904, 16225329683,
  16299354708, 16372769752, 16445574573, 16517768915, 16589352506, 16660325059, 16730686271, 16800435820, 16869573368, 16938098559,
  17006011018, 17073310350, 17139996141, 17206067956, 17271525338, 17336367808, 17400594864, 17464205979, 17527200601, 17589578150,
  17651338020, 17712479576, 17773002152, 17832905051, 17892187542, 17950848860, 18008888202, 18066304727, 18123097551, 18179265747,
  18234808341, 18289724309, 18344012574, 18397671999, 18450701386, 18503099467, 18554864898, 18605996251, 18656492004, 18706350526,
  18755570054, 18804152066, 18852098020, 18899409719, 18946089114, 18992137590, 19037556513, 19082347205, 19126510995, 19170049194,
  19212963092, 19255253962, 19296923031, 19337971535, 19378400690, 19418211694, 19457405725, 19495983916, 19533947355, 19571297164,
  19608034501, 19644160396, 19679675833, 19714581886, 19748879584, 19782569964, 19815654184, 19848133185, 19880007861, 19911279115,
  19941947889, 19972015046, 20001481431, 20030347870, 20058615168, 20086284112, 20113355498, 20139830104, 20165708656, 20190991861,
  20215680437, 20239775082, 20263276536, 20286185457, 20308502386, 20330227909, 20351362590, 20371907525, 20391862777, 20411228881,
  20430006352, 20448195682, 20465797344, 20482811789, 20499239446, 20515080724, 20530335974, 20545005560, 20559089826, 20572589092,
  20585503656, 20597833795, 20609579725, 20620741676, 20631319857, 20641314451, 20650725620, 20659553463, 20667798093, 20675459600,
  20682538049, 20689033481, 20694945912, 20700275333, 20705021709, 20709184939, 20712764937, 20715761592, 20718174764, 20720004288,
  20721249972, 20721912111, 20721991402, 20721487471, 20720400002, 20718728563, 20716472690, 20713631981, 20710205911, 20706193925,
  20701595996, 20696411500, 20690639781, 20684280151, 20677331887, 20669794232, 20661666394, 20652947646, 20643637123, 20633733924,
  20623237110, 20612145809, 20600459003, 20588175634, 20575294714, 20561815102, 20547735953, 20533056151, 20517774420, 20501889439,
  20485399840, 20468304207, 20450601198, 20432289297, 20413366936, 20393832494, 20373684295, 20352920741, 20331540042, 20309540348,
  20286919750, 20263676477, 20239808596, 20215313802, 20190190041, 20164435116, 20138046624, 20111022329, 20083359653, 20055056241,
  20026109316, 19996516240, 19966274222, 19935380365, 19903831694, 19871625109, 19838757379, 19805225180, 19771025069, 19736153477,
  19700606718, 19664380937, 19627472277, 19589876578, 19551589517, 19512606599, 19472923145, 19432534278, 19391434914, 19349619744,
  19307083222, 19263819543, 19219822692, 19175086266, 19129603535, 19083367414, 19036370425, 18988604658, 18940061728, 18890732717,
  18840608138, 18789677785, 18737930678, 18685354945, 18631937662, 18577664665, 18522520260, 18466486875, 18409544525, 18351669156,
  18293405986, 18234753275, 18175770862, 18116485993, 18056804247, 17996723821, 17936238626, 17875351087, 17814059345, 17752361520,
  17690255711, 17627735611, 17564803671, 17501457930, 17437696407, 17373517100, 17308913463, 17243878867, 17178420354, 17112545051,
  17046232347, 16979475383, 16912290706, 16844671425, 16776620079, 16708158357, 16639250484, 16569889316, 16500077345, 16429821998,
  16359111070, 16287942131, 16216312713, 16144220338, 16071662486, 15998641712, 15925155466, 15851195995, 15776760643, 15701851998,
  15626467372, 15550614684, 15474280553, 15397445991, 15320118938, 15242296509, 15164069398, 15085263301, 15005958501, 14926151983,
  14845840692, 14765021529, 14683691353, 14601846979, 14519485178, 14436596771, 14353184343, 14269244522, 14184773887, 14099768968,
  14014226241, 13928135940, 13841500635, 13754316640, 13666580226, 13578287580, 13489428377, 13400005172, 13310013996, 13219450790,
  13128311441, 13036591769, 12944287526, 12851394392, 12757901048, 12663809962, 12569116591, 12473816311, 12377904417, 12281376122,
  12184314327, 12086787405, 11988614012, 11889803754, 11790336346, 11690206283, 11589423345, 11487966437, 11385829760, 11283102424,
  11179683230, 11075565990, 10970744421, 10865212078, 10758962398, 10651988696, 10544301261, 10435875923, 10326705552, 10216782822,
  10106118280, 9994686237, 9882478893, 9769506947, 9655743451, 9541237587, 9425942486, 9309829881, 9192890756, 9075115821,
  8956495567, 8837041092, 8716721472, 8595526412, 8473445357, 8350467413, 8226603876, 8101820716, 7976106061, 7849447705,
  7721867373, 7593335897, 7463787874, 7333263833, 7201737281, 7069171081, 6935591070, 6800937064, 6665244462, 6528438842,
  6390541378, 6251523249, 6111363602, 5970046494, 5827547619, 5683841462, 5538909088, 5392726822, 5245270122, 5096515216,
  4946429744, 4795009617, 4642199448, 4487967346, 4332279687, 4175100665, 4016392008, 3856113850, 3694222544, 3530672562,
  3365414453, 3198406644, 3029577131, 2858863958, 2686199917, 2511511282, 2334717127, 2155728751, 1974447267, 1790766725,
  1604555552, 1415672186, 1223953758, 1029209658, 831215934, 629698776, 424322824, 214660450, 0]

private def c171_out : List Nat :=
[0, 156577834, 312555861, 467933943, 622711937, 776889691, 930467046, 1083443836, 1235819885, 1387595009,
  1538769032, 1689341789, 1839313125, 1988682897, 2137450971, 2285617222, 2433181533, 2580143794, 2726503904, 2872261770,
  3017417307, 3161970437, 3305921089, 3449269200, 3592014713, 3734157580, 3875697757, 4016635209, 4156969906, 4296701825,
  4435830949, 4574357267, 4712280773, 4849601468, 4986319359, 5122434458, 5257946783, 5392856357, 5527163209, 5660867371,
  5793968881, 5926467781, 6058364118, 6189657942, 6320349309, 6450438277, 6579924910, 6708809274, 6837091439, 6964771479,
  7091849472, 7218325498, 7344199642, 7469471990, 7594142632, 7718211659, 7841679170, 7964545261, 8086810032, 8208473585,
  8329536024, 8449997455, 8569857985, 8689117725, 8807776785, 8925835277, 9043293316, 9160151016, 9276408492, 9392065862,
  9507123243, 9621580753, 9735438511, 9848696635, 9961355244, 10073414458, 10184874395, 10295735174, 10405996913, 10515659730,
  10624723743, 10733189068, 10841055821, 10948324116, 11054994067, 11161065786, 11266539383, 11371414967, 11475692646, 11579372524,
  11682454708, 11784939308, 11886826430, 11988116179, 12088808655, 12188903955, 12288402174, 12387303402, 12485607726, 12583315233,
  12680426003, 12776940114, 12872857639, 12968178646, 13062903197, 13157031351, 13250563160, 13343498673, 13435837932, 13527580972,
  13618727825, 13709278515, 13799233061, 13888591475, 13977353762, 14065519923, 14153089952, 14240063834, 14326441549, 14412223066,
  14497408349, 14581997352, 14665990021, 14749386293, 14832186097, 14914389350, 14995995963, 15077005835, 15157418855, 15237234902,
  15316453845, 15395075543, 15473099842, 15550526576, 15627355568, 15703586627, 15779219551, 15854254124, 15928690118, 16002527288,
  16075765377, 16148404112, 16220443205, 16291882353, 16362721236, 16432959517, 16502596841, 16571632835, 16640067109, 16707899252,
  16775128833, 16841755402, 16907778487, 16973197593, 17038012201, 17102221770, 17165825731, 17228823491, 17291214428, 17352997892,
  17414173202, 17474739647, 17534696483, 17594042930, 17652778171, 17710901352, 17768411576, 17825307904, 17881589349, 17937254876,
  17992303396, 18046733761, 18100544763, 18153735124, 18206303492, 18258248431, 18309568411, 18360261795, 18410326815, 18459764889,
  18508577414, 18556765772, 18604331684, 18651277021, 18697603091, 18743311185, 18788402549, 18832878437, 18876740085, 18919988710,
  18962625511, 19004651643, 19046068269, 19086876533, 19127077561, 19166672462, 19205662298, 19244048088, 19281830885, 19319011778,
  19355591729, 19391571655, 19426952563, 19461735414, 19495921179, 19529510950, 19562505603, 19594905968, 19626712884, 19657927228,
  19688549802, 19718581387, 19748022747, 19776874627, 19805137751, 19832812855, 19859900656, 19886401821, 19912316998, 19937646846,
  19962392004, 19986553154, 20010130896, 20033125715, 20055538140, 20077368680, 20098618372, 20119287226, 20139375722, 20158884321,
  20177813461, 20196163562, 20213935021, 20231128215, 20247743499, 20263781174, 20279241553, 20294124928, 20308431570, 20322161726,
  20335315622, 20347893427, 20359895322, 20371321466, 20382171996, 20392447025, 20402146605, 20411270804, 20419819664, 20427793205,
  20435191422, 20442014286, 20448261743, 20453933715, 20459030056, 20463550638, 20467495305, 20470863876, 20473656143, 20475871872,
  20477511314, 20478575119, 20479062874, 20478974222, 20478308692, 20477065781, 20475245049, 20472845933, 20469867840, 20466310702,
  20462173859, 20457456619, 20452158257, 20446278015, 20439815101, 20432768689, 20425138016, 20416922185, 20408120260, 20398731269,
  20388754307, 20378188324, 20367032231, 20355285007, 20342945481, 20330012774, 20316485741, 20302363076, 20287643429, 20272325403,
  20256407554, 20239888511, 20222766731, 20205040619, 20186708528, 20167768757, 20148219680, 20128059483, 20107286292, 20085898173,
  20063893331, 20041269810, 20018025283, 19994157674, 19969664765, 19944544132, 19918793517, 19892410324, 19865392178, 19837736284,
  19809439986, 19780500476, 19750914839, 19720680086, 19689793101, 19658250639, 19626049361, 19593185812, 19559656411, 19525457460,
  19490585094, 19455035446, 19418804348, 19381887469, 19344280308, 19305978180, 19266976204, 19227269294, 19186852139, 19145719193,
  19103864653, 19061282506, 19017966354, 18973909474, 18929104789, 18883544832, 18837221708, 18790127047, 18742251952, 18693586956,
  18644121881, 18593845778, 18542746810, 18490812096, 18438027519, 18384377445, 18329844369, 18274408388, 18218045553, 18161296649,
  18104159944, 18046633698, 17988777750, 17930619345, 17872064063, 17813110101, 17753751370, 17693990296, 17633825019, 17573253658,
  17512274314, 17450880678, 17389075202, 17326855926, 17264220867, 17201168024, 17137690852, 17073782720, 17009450672, 16944701834,
  16879515594, 16813885094, 16747826882, 16681334065, 16614409183, 16547073926, 16479292518, 16411057815, 16342372309, 16273243427,
  16203658964, 16133616490, 16063113536, 15992147626, 15920716239, 15848821929, 15776462148, 15703629142, 15630320255, 15556538075,
  15482279913, 15407553690, 15332346023, 15256637926, 15180437337, 15103741373, 15026640726, 14948961093, 14870782757, 14792102704,
  14712917877, 14633225179, 14553021468, 14472303559, 14391068223, 14309306281, 14227020317, 14144206960, 14060862790, 13976984335,
  13892568072, 13807604236, 13722095395, 13636037864, 13549427914, 13462261733, 13374528994, 13286232253, 13197367542, 13107930800,
  13017917915, 12927324707, 12836146929, 12744380260, 12652013380, 12559048758, 12465481851, 12371308036, 12276522607, 12181120777,
  12085185447, 11988784990, 11891738061, 11794054268, 11695713325, 11596709726, 11497053252, 11396722809, 11295712597, 11194111726,
  11091818997, 10988828222, 10885133118, 10780727240, 10675604025, 10569756787, 10463195817, 10355896943, 10247853036, 10139056771,
  10029518694, 9919213116, 9808132237, 9696286755, 9583649723, 9470270324, 9356101687, 9241115547, 9125302886, 9008654415,
  8891160626, 8772832616, 8653639460, 8533570864, 8412616274, 8290764794, 8168027721, 8044371025, 7919782834, 7794250943,
  7667797076, 7540392064, 7411970506, 7282572930, 7152172842, 7020733107, 6888279561, 6754752019, 6620185881, 6484506725,
  6347735725, 6209844061, 6070810878, 5930620235, 5789247824, 5646668132, 5502862223, 5357806422, 5211476186, 5063847745,
  4914888738, 4764595076, 4612911371, 4459805733, 4305244538, 4149191980, 3991609787, 3832458094, 3671693253, 3509269736,
  3345138091, 3179256746, 3011553698, 2841966989, 2670429413, 2496867242, 2321199552, 2143337640, 1963182621, 1780628543,
  1595543835, 1407786934, 1217194970, 1023577335, 826710075, 626319382, 422069895, 213533986, 0]

private def c172_m0 : List Nat :=
[0, 154667927, 308743408, 462226305, 615116472, 767413753, 919118000, 1070229075, 1220746849, 1370671200,
  1520002016, 1668739198, 1816882653, 1964432297, 2111388053, 2257749851, 2403517628, 2548691329, 2693270905, 2837256315,
  2980647523, 3123444500, 3265647224, 3407255678, 3548269853, 3688689744, 3828515352, 3967746684, 4106383752, 4244426574,
  4381875173, 4518729577, 4654989818, 4790655936, 4925727974, 5060205979, 5194090004, 5327380105, 5460076342, 5592178780,
  5723687487, 5854602535, 5984923999, 6114651958, 6243786494, 6372327692, 6500275641, 6627630432, 6754392159, 6880560920,
  7006136815, 7131119945, 7255510415, 7379308331, 7502513805, 7625126947, 7747147870, 7868576687, 7989413515, 8109658471,
  8229311673, 8348373242, 8466843298, 8584721964, 8702009362, 8818705615, 8934810848, 9050325185, 9165248751, 9279581671,
  9393324070, 9506476072, 9619037803, 9731009387, 9842390948, 9953182610, 10063384494, 10172996723, 10282019418, 10390452698,
  10498296682, 10605551486, 10712217227, 10818294018, 10923781971, 11028681196, 11132991802, 11236713894, 11339847578, 11442392965,
  11544350160, 11645719267, 11746500385, 11846693610, 11946299036, 12045316751, 12143746840, 12241589386, 12338844469, 12435512163,
  12531592537, 12627085656, 12721991580, 12816310363, 12910042054, 13003186697, 13095744329, 13187714982, 13279098682, 13369895450,
  13460105298, 13549728233, 13638764255, 13727213359, 13815075532, 13902350755, 13989039001, 14075140234, 14160654409, 14245581475,
  14329921372, 14413674029, 14496839368, 14579417300, 14661407728, 14742810543, 14823625628, 14903852854, 14983492083, 15062543165,
  15141005939, 15218880231, 15296165857, 15372862618, 15448970303, 15524488689, 15599417538, 15673756599, 15747505606, 15820664278,
  15893232319, 15965209418, 16036595246, 16107389458, 16177591691, 16247201565, 16316218681, 16384642619, 16452472942, 16519709190,
  16586350884, 16652397521, 16717848575, 16782703497, 16846961711, 16910622616, 16973685583, 17036149954, 17098015043, 17159280131,
  17219944467, 17280007266, 17339467705, 17398324924, 17456578021, 17514226051, 17571268023, 17627702897, 17683529580, 17738746922,
  17793353711, 17847348667, 17900730436, 17953497581, 18005648573, 18057181776, 18108095425, 18158390887, 18208069512, 18257132631,
  18305581558, 18353417947, 18400643601, 18447259764, 18493267660, 18538668473, 18583463394, 18627653595, 18671240231, 18714224439,
  18756607312, 18798389953, 18839573445, 18880158855, 18920147230, 18959539575, 18998336850, 19036540049, 19074150204, 19111168219,
  19147594954, 19183431360, 19218678342, 19253336816, 19287407817, 19320892166, 19353790639, 19386104021, 19417833136, 19448978732,
  19479541539, 19509522269, 19538921613, 19567740246, 19595978852, 19623638097, 19650718599, 19677220955, 19703145775, 19728493650,
  19753265212, 19777461013, 19801081492, 19824127129, 19846598387, 19868496252, 19889820692, 19910572141, 19930751014, 19950357704,
  19969392586, 19987856013, 20005748318, 20023069814, 20039820757, 20056001417, 20071612045, 20086652868, 20101124092, 20115025903,
  20128358427, 20141121806, 20153316158, 20164941580, 20175998146, 20186485870, 20196404779, 20205754878, 20214536149, 20222748549,
  20230392012, 20237466446, 20243971736, 20249907702, 20255274178, 20260070974, 20264297873, 20267954632, 20271040983, 20273557140,
  20275503714, 20276880259, 20277686385, 20277921588, 20277585335, 20276677153, 20275196448, 20273142597, 20270515498, 20267314461,
  20263538765, 20259187656, 20254260347, 20248756017, 20242673812, 20236012942, 20228772481, 20220951467, 20212548901, 20203563852,
  20193995244, 20183841962, 20173102960, 20161777041, 20149863301, 20137360570, 20124267519, 20110582775, 20096304918, 20081432482,
  20065964074, 20049898129, 20033233031, 20015967112, 19998098651, 19979626003, 19960547333, 19940860750, 19920564301, 19899656171,
  19878134387, 19855996606, 19833240735, 19809864540, 19785865582, 19761241588, 19735989947, 19710108271, 19683593751, 19656443719,
  19628655354, 19600225730, 19571151846, 19541430578, 19511058670, 19480032775, 19448349430, 19416005047, 19382995921, 19349318182,
  19314967957, 19279941074, 19244233200, 19207839832, 19170756285, 19132977678, 19094498928, 19055314726, 19015419530, 18974807542,
  18933472758, 18891408788, 18848608921, 18805066092, 18760772851, 18715721319, 18669903147, 18623309460, 18575930820, 18527757077,
  18478777317, 18428979744, 18378351522, 18326878587, 18274545364, 18221334421, 18167225940, 18112196080, 18056781855, 18000981561,
  17944793466, 17888215830, 17831308492, 17774098697, 17716492025, 17658486673, 17600076552, 17541264088, 17482047421, 17422424670,
  17362393936, 17301948910, 17241092044, 17179821378, 17118134929, 17056030696, 16993502134, 16930542612, 16867159174, 16803358946,
  16739121316, 16674439426, 16609329824, 16543785617, 16477809345, 16411422698, 16344589900, 16277303807, 16209566911, 16141386639,
  16072750786, 16003656922, 15934102578, 15864085278, 15793602501, 15722656801, 15651245630, 15579361234, 15507000957, 15434167387,
  15360857835, 15287080222, 15212821165, 15138061678, 15062809699, 14987062345, 14910910308, 14834179285, 14756949559, 14679218116,
  14600981899, 14522237811, 14442982710, 14363213411, 14282926685, 14202113353, 14120775999, 14038911252, 13956515692, 13873585847,
  13790118194, 13706102968, 13621542737, 13536433816, 13450772476, 13364554905, 13277770776, 13190422645, 13102506543, 13014018411,
  12924954136, 12835309538, 12745080370, 12654262311, 12562844041, 12470828029, 12378209732, 12284984527, 12191147708, 12096694488,
  12001707768, 11906255921, 11810157602, 11713422419, 11616030086, 11517975097, 11419267233, 11319885400, 11219823798, 11119171537,
  11017827418, 10915785253, 10813038759, 10709581491, 10605406886, 10500508258, 10394895898, 10288545634, 10181450337, 10073602682,
  9965013215, 9855656247, 9745523978, 9634627106, 9522938684, 9410507895, 9297287868, 9183250338, 9068386287, 8952686426,
  8836141247, 8718761847, 8600517301, 8481397315, 8361391335, 8240488465, 8118700002, 7995991916, 7872352335, 7747769054,
  7622263797, 7495807395, 7368334447, 7239885481, 7110434003, 6979942878, 6848437942, 6715859010, 6582241482, 6447510936,
  6311688546, 6174745491, 6036660918, 5897418885, 5756995084, 5615364002, 5472506703, 5328399512, 5183017886, 5036338055,
  4888327658, 4738982606, 4588247511, 4436090483, 4282477898, 4127373950, 3970740367, 3812537284, 3652721053, 3491246146,
  3328063111, 3163130376, 2996375938, 2827737839, 2657148873, 2484535312, 2309816232, 2132902930, 1953696521, 1772091053,
  1587954955, 1401146664, 1211503310, 1018834285, 822915635, 623473552, 420172675, 212585376, 0]

private def c172_out : List Nat :=
[0, 154667080, 308741718, 462223776, 615113107, 767409556, 919112975, 1070223226, 1220740180, 1370663714,
  1519993718, 1668730092, 1816872743, 1964421587, 2111376547, 2257737553, 2403504542, 2548677459, 2693256255, 2837240889,
  2980631325, 3123427534, 3265629494, 3407237189, 3548250608, 3688669747, 3828494608, 3967725197, 4106361527, 4244403615,
  4381851484, 4518705161, 4654964680, 4790630080, 4925701404, 5060178700, 5194062020, 5327351420, 5460046961, 5592148707,
  5723656727, 5854571092, 5984891877, 6114619161, 6243753027, 6372293559, 6500240846, 6627594980, 6754356054, 6880524167,
  7006099418, 7131081909, 7255471744, 7379269029, 7502473876, 7625086396, 7747106701, 7868534905, 7989371124, 8109615475,
  8229268077, 8348329050, 8466798515, 8584676594, 8701963409, 8818659084, 8934763743, 9050277511, 9165200512, 9279532872,
  9393274715, 9506426166, 9618987350, 9730958392, 9842339415, 9953130543, 10063331899, 10172943604, 10281965779, 10390398543,
  10498242016, 10605496314, 10712161553, 10818237846, 10923725306, 11028624043, 11132934164, 11236655776, 11339788985, 11442333901,
  11544290630, 11645659275, 11746439936, 11846632709, 11946237686, 12045254957, 12143684606, 12241526717, 12338781369, 12435448636,
  12531528588, 12627021290, 12721926801, 12816245175, 12909976462, 13003120705, 13095677942, 13187648204, 13279031518, 13369827904,
  13460037374, 13549659936, 13638695589, 13727144328, 13815006142, 13902281010, 13988968905, 14075069791, 14160583624, 14245510352,
  14329849915, 14413602243, 14496767257, 14579344869, 14661334980, 14742737484, 14823552262, 14903779185, 14983418115, 15062468903,
  15140931387, 15218805394, 15296090738, 15372787221, 15448894633, 15524412750, 15599341335, 15673680136, 15747428887, 15820587308,
  15893155102, 15965131958, 16036517547, 16107311525, 16177513528, 16247123176, 16316140070, 16384563791, 16452393900, 16519629939,
  16586271428, 16652317865, 16717768723, 16782623452, 16846881478, 16910542199, 16973604986, 17036069182, 17097934099, 17159199020,
  17219863193, 17279925833, 17339386117, 17398243185, 17456496135, 17514144022, 17571185855, 17627620594, 17683447146, 17738664361,
  17793271027, 17847265864, 17900647518, 17953414553, 18005565439, 18057098540, 18108012091, 18158307459, 18207985993, 18257049026,
  18305497871, 18353334182, 18400559761, 18447175853, 18493183682, 18538584432, 18583379293, 18627569438, 18671156022, 18714140181,
  18756523010, 18798305610, 18839489065, 18880074441, 18920062786, 18959455105, 18998252357, 19036455537, 19074065676, 19111083679,
  19147510405, 19183346806, 19218593786, 19253252261, 19287323266, 19320807623, 19353706107, 19386019504, 19417748637, 19448894255,
  19479457087, 19509437844, 19538837219, 19567655886, 19595894530, 19623553816, 19650634362, 19677136765, 19703061636, 19728409564,
  19753181183, 19777377044, 19800997585, 19824043288, 19846514615, 19868412552, 19889737067, 19910488594, 19930667547, 19950274321,
  19969309290, 19987772807, 20005665205, 20022986796, 20039737837, 20055918598, 20071529329, 20086570258, 20101041591, 20114943514,
  20128276153, 20141039649, 20153234121, 20164859666, 20175916358, 20186404210, 20196323250, 20205673483, 20214454890, 20222667429,
  20230311033, 20237385611, 20243891048, 20249827163, 20255193791, 20259990741, 20264217796, 20267874715, 20270961228, 20273477549,
  20275424290, 20276801004, 20277607301, 20277842678, 20277506601, 20276598597, 20275118073, 20273064405, 20270437491, 20267236642,
  20263461136, 20259110219, 20254183105, 20248678972, 20242596966, 20235936297, 20228696040, 20220875232, 20212472875, 20203488036,
  20193919640, 20183766573, 20173027788, 20161702088, 20149788570, 20137286062, 20124193236, 20110508719, 20096231092, 20081358888,
  20065890714, 20049825005, 20033160145, 20015894466, 19998026247, 19979553843, 19960475419, 19940789083, 19920492883, 19899585005,
  19878063475, 19855925950, 19833170337, 19809794401, 19785795704, 19761171973, 19735920597, 19710039188, 19683524937, 19656375175,
  19628587082, 19600157732, 19571084125, 19541363135, 19510991506, 19479965893, 19448282831, 19415938733, 19382929894, 19349252443,
  19314902508, 19279875917, 19244168337, 19207775265, 19170692015, 19132913707, 19094435257, 19055251357, 19015356464, 18974744782,
  18933410305, 18891346644, 18848547087, 18805004570, 18760711642, 18715660425, 18669842569, 18623249201, 18575870880, 18527697458,
  18478718021, 18428920773, 18378292877, 18326820269, 18274487375, 18221276762, 18167168612, 18112139085, 18056725193, 18000925232,
  17944737470, 17888160167, 17831253162, 17774043701, 17716437363, 17658432344, 17600022557, 17541210426, 17481994092, 17422371674,
  17362341273, 17301896581, 17241040049, 17179769716, 17118083601, 17055979701, 16993451472, 16930492284, 16867109179, 16803309284,
  16739071988, 16674390432, 16609281163, 16543737290, 16477761352, 16411375038, 16344542573, 16277256813, 16209520250, 16141340311,
  16072704791, 16003611260, 15934057250, 15864040283, 15793557839, 15722612473, 15651201635, 15579317572, 15506957628, 15434124391,
  15360815172, 15287037892, 15212779168, 15138020014, 15062768368, 14987021347, 14910869643, 14834138954, 14756909562, 14679178452,
  14600942569, 14522198814, 14442944046, 14363175080, 14282888687, 14202075688, 14120738668, 14038874255, 13956479028, 13873549516,
  13790082197, 13706067304, 13621507407, 13536398820, 13450737813, 13364520575, 13277736780, 13190388982, 13102473214, 13013985415,
  12924921473, 12835277209, 12745048374, 12654230648, 12562812712, 12470797034, 12378179071, 12284954199, 12191117713, 12096664826,
  12001678439, 11906226925, 11810128939, 11713394089, 11616002089, 11517947433, 11419239902, 11319858402, 11219797133, 11119145205,
  11017801419, 10915759587, 10813013426, 10709556491, 10605382219, 10500483925, 10394871898, 10288521968, 10181427004, 10073579682,
  9964990548, 9855633913, 9745501977, 9634605439, 9522917350, 9410486894, 9297267201, 9183230004, 9068366286, 8952666758,
  8836121912, 8718742845, 8600498633, 8481378981, 8361373334, 8240470798, 8118682668, 7995974916, 7872335669, 7747752721,
  7622247797, 7495791728, 7368319113, 7239870480, 7110419336, 6979928544, 6848423941, 6715845343, 6582228149, 6447497937,
  6311675881, 6174733160, 6036648920, 5897407220, 5756983752, 5615353003, 5472496037, 5328389179, 5183007887, 5036328389,
  4888318325, 4738973606, 4588238845, 4436082151, 4282469899, 4127366285, 3970733035, 3812530285, 3652714387, 3491239813,
  3328057112, 3163124711, 2996370606, 2827732841, 2657144208, 2484530981, 2309812234, 2132899266, 1953693190, 1772088055,
  1587952290, 1401144332, 1211501311, 1018832619, 822914303, 623472553, 420172009, 212585043, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 518 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 388 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 94001268 94729960 1000000 tailC_130_1024 388 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 248495351084 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    248495351084 * 728692 ^ 80 ≤ 3 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 3 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 518, (runPrimalTours 518 130 1024 80 (gsInitList180 518)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 518) (b := 130) (epsP := 1024) (s_sub_b := 388) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 94001268) (bp := 94729960) (p := 728692) (q := 1000000)
    (D := 1000000000) (A := 248495351084) (B := 3) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 518 170 44000 5 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 348) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 518 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 347) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 518 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 346) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 518 172 44000 10 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 346) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 518 172 44000 24 c171_out = c172_out := by
  have ha0 : runPrimalTours 518 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 518 172 44000 24 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 518 172 44000 t c171_out) (show (24 : Nat) = 14 + 10 from rfl)).trans
      ((runPrimalTours_add 518 172 44000 14 10 c171_out).trans
        ((congrArg (runPrimalTours 518 172 44000 10) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 518 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 518 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 154667077 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 518 W14_D_FIN W14_EPS_172 (runCone 518 w14OuterCone c172_out) = 154667077 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 154667077 D24 (1004278 * 1004278) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 518 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 518 518 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 518 518 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 518, (gsSchedUQ24_180 518 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 518 w14OuterStages = (runPrimalTours 518 172 W14_EPS_172 24 (runPrimalTours 518 171 W14_EPS_172 2 (runPrimalTours 518 170 W14_EPS_172 5 (runPrimalTours 518 130 W14_EPS_PRE 80 (gsInitList180 518))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 518 w14OuterStages = (runPrimalTours 518 172 44000 24 (runPrimalTours 518 171 44000 2 (runPrimalTours 518 170 44000 5 (runPrimalTours 518 130 1024 80 (gsInitList180 518))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 518, (runPrimalTours 518 170 44000 5 (runPrimalTours 518 130 1024 80 (gsInitList180 518))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h_stage0_le r hr
  have h2 : ∀ r ≤ 518, (runPrimalTours 518 171 44000 2 (runPrimalTours 518 170 44000 5 (runPrimalTours 518 130 1024 80 (gsInitList180 518)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 24 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 518 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 518) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 518) (le_refl 518)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 518) (le_refl 518)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 154667077 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 518 W14_D_FIN W14_EPS_172
            (runCone 518 w14OuterCone (gsSchedUQ24_180 518 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 518 W14_D_FIN W14_EPS_172 (runCone 518 w14OuterCone c172_out) := hmono_n
      _ = 154667077 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((154667077 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1004278 * 1004278 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
