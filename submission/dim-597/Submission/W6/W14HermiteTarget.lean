import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 597` Hermite Multiplier (`gamma = 1999502 / 10000 = 199.950200`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 169x3 -> 170x4 -> 171x2 -> 172x20` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `177773615` (`gamma_exact = 199.949850 <= 199.950200`).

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
def W14_GAMMA_NUM : Nat := 1999502
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 4 W14_EPS_172
  , .primal 171 2 W14_EPS_172
  , .primal 172 20 W14_EPS_172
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
[0, 1505429248, 3005806720, 4501132416, 5991406336, 7476628480, 8956798848, 10431917440, 11901984256, 13366999296,
  14826962560, 16281874048, 17731733760, 19176541696, 20616297856, 22051002240, 23480654848, 24905255680, 26324804736, 27739302016,
  29148747520, 30553141248, 31952483200, 33346773376, 34736011776, 36120198400, 37499333248, 38873416320, 40242447616, 41606427136,
  42965354880, 44319230848, 45668055040, 47011827456, 48350548096, 49684216960, 51012834048, 52336399360, 53654912896, 54968374656,
  56276784640, 57580142848, 58878449280, 60171703936, 61459906816, 62743057920, 64021157248, 65294204800, 66562200576, 67825144576,
  69083036800, 70335877248, 71583665920, 72826402816, 74064087936, 75296721280, 76524302848, 77746832640, 78964310656, 80176736896,
  81384111360, 82586434048, 83783704960, 84975924096, 86163091456, 87345207040, 88522270848, 89694282880, 90861243136, 92023151616,
  93180008320, 94331813248, 95478566400, 96620267776, 97756917376, 98888515200, 100015061248, 101136555520, 102252998016, 103364388736,
  104470727680, 105572014848, 106668250240, 107759433856, 108845565696, 109926645760, 111002674048, 112073650560, 113139575296, 114200448256,
  115256269440, 116307038848, 117352756480, 118393422336, 119429036416, 120459598720, 121485109248, 122505568000, 123520974976, 124531330176,
  125536633600, 126536885248, 127532085120, 128522233216, 129507329536, 130487374080, 131462366848, 132432307840, 133397197056, 134357034496,
  135311820160, 136261554048, 137206236160, 138145866496, 139080445056, 140009971840, 140934446848, 141853870080, 142768241536, 143677561216,
  144581829120, 145481045248, 146375209600, 147264322176, 148148382976, 149027392000, 149901349248, 150770254720, 151634108416, 152492910336,
  153346660480, 154195358848, 155039005440, 155877600256, 156711143296, 157539634560, 158363074048, 159181461760, 159994797696, 160803081856,
  161606314240, 162404494848, 163197623680, 163985700736, 164768726016, 165546699520, 166319621248, 167087491200, 167850309376, 168608075776,
  169360790400, 170108453248, 170851064320, 171588623616, 172321131136, 173048586880, 173770990848, 174488343040, 175200643456, 175907892096,
  176610088960, 177307234048, 177999327360, 178686368896, 179368358656, 180045296640, 180717182848, 181384017280, 182045799936, 182702530816,
  183354209920, 184000837248, 184642412800, 185278936576, 185910408576, 186536828800, 187158197248, 187774513920, 188385778816, 188991991936,
  189593153280, 190189262848, 190780320640, 191366326656, 191947280896, 192523183360, 193094034048, 193659832960, 194220580096, 194776275456,
  195326919040, 195872510848, 196413050880, 196948539136, 197478975616, 198004360320, 198524693248, 199039974400, 199550203776, 200055381376,
  200555507200, 201050581248, 201540603520, 202025574016, 202505492736, 202980359680, 203450174848, 203914938240, 204374649856, 204829309696,
  205278917760, 205723474048, 206162978560, 206597431296, 207026832256, 207451181440, 207870478848, 208284724480, 208693918336, 209098060416,
  209497150720, 209891189248, 210280176000, 210664110976, 211042994176, 211416825600, 211785605248, 212149333120, 212508009216, 212861633536,
  213210206080, 213553726848, 213892195840, 214225613056, 214553978496, 214877292160, 215195554048, 215508764160, 215816922496, 216120029056,
  216418083840, 216711086848, 216999038080, 217281937536, 217559785216, 217832581120, 218100325248, 218363017600, 218620658176, 218873246976,
  219120784000, 219363269248, 219600702720, 219833084416, 220060414336, 220282692480, 220499918848, 220712093440, 220919216256, 221121287296,
  221318306560, 221510274048, 221697189760, 221879053696, 222055865856, 222227626240, 222394334848, 222555991680, 222712596736, 222864150016,
  223010651520, 223152101248, 223288499200, 223419845376, 223546139776, 223667382400, 223783573248, 223894712320, 224000799616, 224101835136,
  224197818880, 224288750848, 224374631040, 224455459456, 224531236096, 224601960960, 224667634048, 224728255360, 224783824896, 224834342656,
  224879808640, 224920222848, 224955585280, 224985895936, 225011154816, 225031361920, 225046517248, 225056620800, 225061672576, 225061672576,
  225056620800, 225046517248, 225031361920, 225011154816, 224985895936, 224955585280, 224920222848, 224879808640, 224834342656, 224783824896,
  224728255360, 224667634048, 224601960960, 224531236096, 224455459456, 224374631040, 224288750848, 224197818880, 224101835136, 224000799616,
  223894712320, 223783573248, 223667382400, 223546139776, 223419845376, 223288499200, 223152101248, 223010651520, 222864150016, 222712596736,
  222555991680, 222394334848, 222227626240, 222055865856, 221879053696, 221697189760, 221510274048, 221318306560, 221121287296, 220919216256,
  220712093440, 220499918848, 220282692480, 220060414336, 219833084416, 219600702720, 219363269248, 219120784000, 218873246976, 218620658176,
  218363017600, 218100325248, 217832581120, 217559785216, 217281937536, 216999038080, 216711086848, 216418083840, 216120029056, 215816922496,
  215508764160, 215195554048, 214877292160, 214553978496, 214225613056, 213892195840, 213553726848, 213210206080, 212861633536, 212508009216,
  212149333120, 211785605248, 211416825600, 211042994176, 210664110976, 210280176000, 209891189248, 209497150720, 209098060416, 208693918336,
  208284724480, 207870478848, 207451181440, 207026832256, 206597431296, 206162978560, 205723474048, 205278917760, 204829309696, 204374649856,
  203914938240, 203450174848, 202980359680, 202505492736, 202025574016, 201540603520, 201050581248, 200555507200, 200055381376, 199550203776,
  199039974400, 198524693248, 198004360320, 197478975616, 196948539136, 196413050880, 195872510848, 195326919040, 194776275456, 194220580096,
  193659832960, 193094034048, 192523183360, 191947280896, 191366326656, 190780320640, 190189262848, 189593153280, 188991991936, 188385778816,
  187774513920, 187158197248, 186536828800, 185910408576, 185278936576, 184642412800, 184000837248, 183354209920, 182702530816, 182045799936,
  181384017280, 180717182848, 180045296640, 179368358656, 178686368896, 177999327360, 177307234048, 176610088960, 175907892096, 175200643456,
  174488343040, 173770990848, 173048586880, 172321131136, 171588623616, 170851064320, 170108453248, 169360790400, 168608075776, 167850309376,
  167087491200, 166319621248, 165546699520, 164768726016, 163985700736, 163197623680, 162404494848, 161606314240, 160803081856, 159994797696,
  159181461760, 158363074048, 157539634560, 156711143296, 155877600256, 155039005440, 154195358848, 153346660480, 152492910336, 151634108416,
  150770254720, 149901349248, 149027392000, 148148382976, 147264322176, 146375209600, 145481045248, 144581829120, 143677561216, 142768241536,
  141853870080, 140934446848, 140009971840, 139080445056, 138145866496, 137206236160, 136261554048, 135311820160, 134357034496, 133397197056,
  132432307840, 131462366848, 130487374080, 129507329536, 128522233216, 127532085120, 126536885248, 125536633600, 124531330176, 123520974976,
  122505568000, 121485109248, 120459598720, 119429036416, 118393422336, 117352756480, 116307038848, 115256269440, 114200448256, 113139575296,
  112073650560, 111002674048, 109926645760, 108845565696, 107759433856, 106668250240, 105572014848, 104470727680, 103364388736, 102252998016,
  101136555520, 100015061248, 98888515200, 97756917376, 96620267776, 95478566400, 94331813248, 93180008320, 92023151616, 90861243136,
  89694282880, 88522270848, 87345207040, 86163091456, 84975924096, 83783704960, 82586434048, 81384111360, 80176736896, 78964310656,
  77746832640, 76524302848, 75296721280, 74064087936, 72826402816, 71583665920, 70335877248, 69083036800, 67825144576, 66562200576,
  65294204800, 64021157248, 62743057920, 61459906816, 60171703936, 58878449280, 57580142848, 56276784640, 54968374656, 53654912896,
  52336399360, 51012834048, 49684216960, 48350548096, 47011827456, 45668055040, 44319230848, 42965354880, 41606427136, 40242447616,
  38873416320, 37499333248, 36120198400, 34736011776, 33346773376, 31952483200, 30553141248, 29148747520, 27739302016, 26324804736,
  24905255680, 23480654848, 22051002240, 20616297856, 19176541696, 17731733760, 16281874048, 14826962560, 13366999296, 11901984256,
  10431917440, 8956798848, 7476628480, 5991406336, 4501132416, 3005806720, 1505429248, 0]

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
[0, 215368404, 430017238, 643946501, 857156190, 1069646304, 1281416841, 1492467799, 1702799177, 1912410975,
  2121303191, 2329475825, 2536928877, 2743662346, 2949676233, 3154970538, 3359545262, 3563400405, 3766535969, 3968951955,
  4170648365, 4371625201, 4571882466, 4771420161, 4970238290, 5168336856, 5365715862, 5562375311, 5758315208, 5953535557,
  6148036363, 6341817630, 6534879363, 6727221568, 6918844250, 7109747415, 7299931068, 7489395217, 7678139867, 7866165026,
  8053470700, 8240056896, 8425923622, 8611070885, 8795498693, 8979207053, 9162195974, 9344465463, 9526015528, 9706846177,
  9886957419, 10066349261, 10245021711, 10422974778, 10600208469, 10776722793, 10952517757, 11127593368, 11301949634, 11475586563,
  11648504161, 11820702434, 11992181389, 12162941032, 12332981368, 12502302402, 12670904138, 12838786580, 13005949731, 13172393594,
  13338118170, 13503123461, 13667409466, 13830976184, 13993823613, 14155951750, 14317360590, 14478050128, 14638020356, 14797271266,
  14955802848, 15113615089, 15270707976, 15427081494, 15582735626, 15737670355, 15891885662, 16045381528, 16198157933, 16350214855,
  16501552273, 16652170166, 16802068511, 16951247285, 17099706467, 17247446033, 17394465962, 17540766231, 17686346818, 17831207702,
  17975348862, 18118770277, 18261471927, 18403453793, 18544715856, 18685258098, 18825080502, 18964183053, 19102565735, 19240228534,
  19377171438, 19513394434, 19648897512, 19783680662, 19917743876, 20051087147, 20183710469, 20315613838, 20446797251, 20577260706,
  20707004203, 20836027743, 20964331328, 21091914962, 21218778651, 21344922403, 21470346226, 21595050130, 21719034126, 21842298228,
  21964842451, 22086666810, 22207771324, 22328156011, 22447820892, 22566765989, 22684991325, 22802496925, 22919282814, 23035349020,
  23150695570, 23265322495, 23379229824, 23492417590, 23604885825, 23716634562, 23827663836, 23937973683, 24047564138, 24156435238,
  24264587021, 24372019525, 24478732788, 24584726850, 24690001750, 24794557527, 24898394221, 25001511873, 25103910522, 25205590208,
  25306550970, 25406792848, 25506315881, 25605120107, 25703205564, 25800572289, 25897220319, 25993149688, 26088360431, 26182852581,
  26276626169, 26369681225, 26462017777, 26553635852, 26644535475, 26734716668, 26824179451, 26912923842, 27000949855, 27088257503,
  27174846796, 27260717739, 27345870335, 27430304582, 27514020476, 27597018008, 27679297165, 27760857928, 27841700276, 27921824180,
  28001229607, 28079916519, 28157884870, 28235134610, 28311665681, 28387478018, 28462571549, 28536946193, 28610601863, 28683538462,
  28755755883, 28827254010, 28898032717, 28968091867, 29037431311, 29106050887, 29173950421, 29241129725, 29307588594, 29373326808,
  29438344128, 29502640334, 29566215225, 29629068616, 29691200338, 29752610239, 29813298182, 29873264051, 29932507741, 29991029161,
  30048828235, 30105904901, 30162259110, 30217890827, 30272800030, 30326986709, 30380450866, 30433192514, 30485211679, 30536508396,
  30587082713, 30636934686, 30686064381, 30734471874, 30782157251, 30829120605, 30875362038, 30920881660, 30965679588, 31009755947,
  31053110869, 31095744492, 31137656961, 31178848427, 31219319045, 31259068976, 31298098386, 31336407445, 31373996328, 31410865212,
  31447014279, 31482443718, 31517153732, 31551144523, 31584416297, 31616969259, 31648803615, 31679919571, 31710317334, 31739997108,
  31768959103, 31797203527, 31824730586, 31851540483, 31877633419, 31903009592, 31927669197, 31951612425, 31974839463, 31997350494,
  32019145696, 32040225243, 32060589303, 32080238038, 32099171604, 32117390151, 32134893825, 32151682766, 32167757104, 32183116962,
  32197762453, 32211693681, 32224910742, 32237413720, 32249202690, 32260277715, 32270638846, 32280286123, 32289219574, 32297439214,
  32304945042, 32311737047, 32317815204, 32323179469, 32327829785, 32331766078, 32334988255, 32337496209, 32339289811, 32340368917,
  32340733360, 32340382954, 32339317492, 32337536745, 32335040462, 32331828367, 32327900160, 32323255515, 32317894080, 32311815476,
  32305019294, 32297505096, 32289272415, 32280320750, 32270649568, 32260258299, 32249146336, 32237313036, 32224757713, 32211479641,
  32197478049, 32182752119, 32167300986, 32151123733, 32134219389, 32116586926, 32098225255, 32079133221, 32059309603, 32038753104,
  32017462350, 31995435882, 31972672148, 31949169497, 31924926169, 31899940281, 31874209817, 31847732607, 31820506307, 31792528363,
  31763800897, 31734326077, 31704105951, 31673142406, 31641437374, 31608992751, 31575811116, 31541893687, 31507242291, 31471858717,
  31435744717, 31398902006, 31361332262, 31323037124, 31284018195, 31244276995, 31203815051, 31162633854, 31120734857, 31078119474,
  31034789081, 30990744970, 30945988442, 30900520759, 30854343146, 30807456787, 30759862780, 30711562233, 30662556216, 30612845758,
  30562431849, 30511315440, 30459497441, 30406978723, 30353760062, 30299842248, 30245226030, 30189912115, 30133901169, 30077193816,
  30019791313, 29961695433, 29902906540, 29843425070, 29783251300, 29722385461, 29660827859, 29598578635, 29535637885, 29472006388,
  29407684140, 29342671089, 29276967135, 29210572130, 29143485876, 29075708125, 29007238711, 28938077283, 28868223437, 28797676717,
  28726436752, 28654502975, 28581874764, 28508551585, 28434532700, 28359817754, 28284406037, 28208296625, 28131488532, 28053980710,
  27975772043, 27896861512, 27817247866, 27736929786, 27655905881, 27574174688, 27491734841, 27408584723, 27324722640, 27240146815,
  27154855654, 27068847349, 26982119604, 26894670453, 26806497741, 26717599044, 26627972155, 26537614423, 26446523488, 26354696436,
  26262130540, 26168822872, 26074770365, 25979969855, 25884418014, 25788111345, 25691046232, 25593218904, 25494625432, 25395261735,
  25295123513, 25194206470, 25092505916, 24990016953, 24886734462, 24782653090, 24677767229, 24572071009, 24465558271, 24358222554,
  24250057066, 24141054749, 24031208046, 23920508984, 23808949135, 23696519570, 23583210808, 23469012761, 23353914661, 23237905009,
  23120971388, 23003100392, 22884277470, 22764486726, 22643710673, 22521929870, 22399122472, 22275263570, 22150323466, 22024907714,
  21899024236, 21772659653, 21645794980, 21518438160, 21390586311, 21262330129, 21133495313, 21004162149, 20874327626, 20743988691,
  20613142248, 20481785160, 20349914244, 20217526274, 20084612076, 19951174237, 19817209388, 19682714113, 19547684944, 19412118361,
  19276004603, 19139346242, 19002139596, 18864380940, 18726066466, 18587185852, 18447741657, 18307729917, 18167146576, 18025987526,
  17884248592, 17741925531, 17599014026, 17455502763, 17311394216, 17166683846, 17021367034, 16875439080, 16728895203, 16581818309,
  16434276776, 16286089265, 16137265389, 15987784869, 15837642205, 15686847184, 15535378718, 15383231013, 15230493187, 15077064046,
  14922937411, 14768107005, 14612566390, 14456309011, 14299328190, 14141634225, 13983202954, 13824027255, 13664099812, 13503431179,
  13341995677, 13179785516, 13016811404, 12853046402, 12688539704, 12523244451, 12357132388, 12190194509, 12022421536, 11853803973,
  11684352930, 11514037496, 11342847389, 11170772069, 10997800655, 10823944459, 10649169466, 10473463821, 10296815335, 10119245750,
  9940725916, 9761190450, 9580679900, 9399167794, 9216617017, 9033053428, 8848416867, 8662742758, 8475956706, 8288079911,
  8099083582, 7908946897, 7717653945, 7525180453, 7331500944, 7136596520, 6940443547, 6743017526, 6544294732, 6344242854,
  6142857856, 5940084407, 5735890678, 5530243110, 5323105970, 5114441063, 4904208610, 4692365055, 4478864973, 4263659025,
  4046705765, 3827933329, 3607279918, 3384678505, 3160055567, 2933330415, 2704414623, 2473209631, 2239609877, 2003484267,
  1764691837, 1523070483, 1278430621, 1030549729, 779156147, 523918096, 264415111, 0]

private def eVec130 : List Nat :=
[0, 7362838, 14707422, 22033585, 29341159, 36629977, 43899874, 51150687, 58382251, 65594403,
  72786984, 79959830, 87112785, 94245688, 101358381, 108450710, 115522517, 122573648, 129603949, 136613269,
  143601454, 150568354, 157513820, 164437704, 171339856, 178220130, 185078382, 191914465, 198728237, 205519555,
  212288276, 219034261, 225757369, 232457462, 239134403, 245788054, 252418280, 259024947, 265607920, 272167068,
  278702258, 285213361, 291700246, 298162785, 304600851, 311014317, 317403058, 323766949, 330105867, 336419690,
  342708296, 348971565, 355209377, 361421615, 367608160, 373768898, 379903712, 386012488, 392095113, 398151476,
  404181464, 410184968, 416161878, 422112087, 428035488, 433931973, 439801440, 445643782, 451458898, 457246685,
  463007043, 468739871, 474445071, 480122544, 485772194, 491393924, 496987640, 502553249, 508090656, 513599770,
  519080500, 524532757, 529956451, 535351494, 540717800, 546055283, 551363858, 556643441, 561893950, 567115302,
  572307417, 577470216, 582603620, 587707551, 592781934, 597826691, 602841750, 607827037, 612782480, 617708008,
  622603550, 627469038, 632304403, 637109579, 641884501, 646629103, 651343322, 656027095, 660680361, 665303059,
  669895131, 674456518, 678987162, 683487009, 687956002, 692394088, 696801214, 701177328, 705522380, 709836320,
  714119099, 718370671, 722590987, 726780004, 730937676, 735063962, 739158817, 743222202, 747254076, 751254400,
  755223136, 759160247, 763065697, 766939452, 770781478, 774591741, 778370210, 782116854, 785831644, 789514551,
  793165546, 796784604, 800371699, 803926805, 807449900, 810940960, 814399965, 817826892, 821221723, 824584438,
  827915020, 831213452, 834479718, 837713804, 840915694, 844085377, 847222840, 850328072, 853401063, 856441803,
  859450285, 862426501, 865370443, 868282108, 871161489, 874008584, 876823389, 879605903, 882356124, 885074051,
  887759686, 890413031, 893034086, 895622857, 898179346, 900703558, 903195500, 905655178, 908082599, 910477772,
  912840705, 915171409, 917469893, 919736171, 921970253, 924172153, 926341885, 928479463, 930584903, 932658221,
  934699433, 936708558, 938685614, 940630619, 942543595, 944424561, 946273539, 948090551, 949875619, 951628768,
  953350021, 955039403, 956696940, 958322658, 959916584, 961478746, 963009172, 964507890, 965974931, 967410325,
  968814102, 970186296, 971526938, 972836065, 974113714, 975359920, 976574724, 977758166, 978910287, 980031129,
  981120738, 982179156, 983206432, 984202611, 985167744, 986101878, 987005065, 987877356, 988718804, 989529462,
  990309387, 991058632, 991777255, 992465313, 993122866, 993749971, 994346690, 994913084, 995449215, 995955145,
  996430939, 996876661, 997292376, 997678150, 998034051, 998360145, 998656501, 998923189, 999160277, 999367837,
  999545939, 999694655, 999814057, 999904219, 999965214, 999997116, 1000000000, 999973941, 999919016, 999835300,
  999722872, 999581807, 999412185, 999214083, 998987581, 998732758, 998449695, 998138471, 997799167, 997431865,
  997036646, 996613593, 996162787, 995684311, 995178249, 994644684, 994083701, 993495382, 992879814, 992237080,
  991567265, 990870457, 990146739, 989396198, 988618921, 987814993, 986984503, 986127536, 985244180, 984334523,
  983398652, 982436655, 981448621, 980434638, 979394793, 978329177, 977237877, 976120983, 974978583, 973810768,
  972617627, 971399248, 970155722, 968887139, 967593588, 966275160, 964931945, 963564032, 962171512, 960754475,
  959313012, 957847213, 956357169, 954842970, 953304707, 951742470, 950156351, 948546439, 946912825, 945255601,
  943574857, 941870684, 940143171, 938392411, 936618494, 934821510, 933001550, 931158705, 929293065, 927404721,
  925493764, 923560283, 921604369, 919626113, 917625605, 915602935, 913558193, 911491469, 909402854, 907292437,
  905160385, 903006866, 900832044, 898636083, 896419147, 894181395, 891922989, 889644087, 887344847, 885025425,
  882685977, 880326657, 877947617, 875549009, 873130984, 870693691, 868237278, 865761892, 863267680, 860754786,
  858223354, 855673526, 853105444, 850519249, 847915079, 845293073, 842653368, 839996101, 837321406, 834629417,
  831920268, 829194090, 826451015, 823691172, 820914691, 818121699, 815312323, 812486690, 809644924, 806787150,
  803913491, 801024069, 798119005, 795198419, 792262431, 789311160, 786344723, 783363236, 780366816, 777355576,
  774329633, 771289097, 768234082, 765164699, 762081059, 758983271, 755871443, 752745685, 749606103, 746452803,
  743285892, 740105473, 736911651, 733704528, 730484208, 727250791, 724004379, 720745070, 717472965, 714188162,
  710890759, 707580852, 704258538, 700923912, 697577069, 694218103, 690847106, 687464173, 684069393, 680662860,
  677244662, 673814890, 670373632, 666920978, 663457015, 659981829, 656495507, 652998135, 649489798, 645970580,
  642440565, 638899835, 635348474, 631786562, 628214182, 624631414, 621038337, 617435031, 613821575, 610198047,
  606564523, 602921082, 599267799, 595604750, 591932010, 588249654, 584557756, 580856388, 577145625, 573425538,
  569696198, 565957678, 562210048, 558453377, 554687736, 550913193, 547129817, 543337675, 539536836, 535727366,
  531909331, 528082798, 524247831, 520404496, 516552857, 512692978, 508824922, 504948753, 501064532, 497180311,
  493296090, 489411869, 485527648, 481643427, 477759206, 473874985, 469990764, 466106543, 462222322, 458338101,
  454453880, 450569659, 446685438, 442801217, 438916996, 435032775, 431148554, 427264333, 423380112, 419495891,
  415611670, 411727449, 407843228, 403959007, 400074786, 396190565, 392306344, 388422123, 384537902, 380653681,
  376769460, 372885239, 369001018, 365116797, 361232576, 357348355, 353464134, 349579913, 345695692, 341811471,
  337927250, 334043029, 330158808, 326274587, 322390366, 318506145, 314621924, 310737703, 306853482, 302969261,
  299085040, 295200819, 291316598, 287432377, 283548156, 279663935, 275779714, 271895493, 268011272, 264127051,
  260242830, 256358609, 252474388, 248590167, 244705946, 240821725, 236937504, 233053283, 229169062, 225284841,
  221400620, 217516399, 213632178, 209747957, 205863736, 201979515, 198095294, 194211073, 190326852, 186442631,
  182558410, 178674189, 174789968, 170905747, 167021526, 163137305, 159253084, 155368863, 151484642, 147600421,
  143716200, 139831979, 135947758, 132063537, 128179316, 124295095, 120410874, 116526653, 112642432, 108758211,
  104873990, 100989769, 97105548, 93221327, 89337106, 85452884, 81568662, 77684440, 73800218, 69915996,
  66031774, 62147552, 58263330, 54379108, 50494886, 46610664, 42726442, 38842220, 34957998, 31073776,
  27189554, 23305332, 19421110, 15536888, 11652666, 7768444, 3884222, 0]

private def u130 : List Nat :=
[0, 215368405, 430017239, 643946502, 857156191, 1069646305, 1281416842, 1492467800, 1702799178, 1912410977,
  2121303193, 2329475827, 2536928879, 2743662348, 2949676235, 3154970540, 3359545264, 3563400408, 3766535972, 3968951958,
  4170648368, 4371625204, 4571882469, 4771420164, 4970238293, 5168336860, 5365715866, 5562375315, 5758315212, 5953535561,
  6148036367, 6341817634, 6534879367, 6727221572, 6918844255, 7109747420, 7299931073, 7489395222, 7678139872, 7866165031,
  8053470705, 8240056901, 8425923627, 8611070891, 8795498699, 8979207059, 9162195980, 9344465469, 9526015534, 9706846183,
  9886957425, 10066349267, 10245021718, 10422974785, 10600208476, 10776722800, 10952517764, 11127593375, 11301949641, 11475586570,
  11648504168, 11820702441, 11992181397, 12162941040, 12332981376, 12502302410, 12670904146, 12838786588, 13005949739, 13172393602,
  13338118178, 13503123469, 13667409475, 13830976193, 13993823622, 14155951759, 14317360599, 14478050137, 14638020365, 14797271275,
  14955802857, 15113615098, 15270707986, 15427081504, 15582735636, 15737670365, 15891885672, 16045381538, 16198157943, 16350214865,
  16501552283, 16652170176, 16802068521, 16951247295, 17099706478, 17247446044, 17394465973, 17540766242, 17686346829, 17831207713,
  17975348873, 18118770288, 18261471938, 18403453804, 18544715867, 18685258109, 18825080514, 18964183065, 19102565747, 19240228546,
  19377171450, 19513394446, 19648897524, 19783680674, 19917743888, 20051087159, 20183710481, 20315613850, 20446797263, 20577260719,
  20707004216, 20836027756, 20964331341, 21091914975, 21218778664, 21344922416, 21470346239, 21595050143, 21719034139, 21842298241,
  21964842464, 22086666823, 22207771337, 22328156025, 22447820906, 22566766003, 22684991339, 22802496939, 22919282828, 23035349034,
  23150695584, 23265322509, 23379229838, 23492417604, 23604885839, 23716634576, 23827663850, 23937973697, 24047564152, 24156435253,
  24264587036, 24372019540, 24478732803, 24584726865, 24690001765, 24794557542, 24898394236, 25001511888, 25103910537, 25205590223,
  25306550985, 25406792863, 25506315896, 25605120122, 25703205579, 25800572304, 25897220334, 25993149703, 26088360447, 26182852597,
  26276626185, 26369681241, 26462017793, 26553635868, 26644535491, 26734716684, 26824179467, 26912923858, 27000949871, 27088257519,
  27174846812, 27260717755, 27345870351, 27430304598, 27514020492, 27597018024, 27679297181, 27760857944, 27841700292, 27921824196,
  28001229623, 28079916535, 28157884886, 28235134626, 28311665698, 28387478035, 28462571566, 28536946210, 28610601880, 28683538479,
  28755755900, 28827254027, 28898032734, 28968091884, 29037431328, 29106050904, 29173950438, 29241129742, 29307588611, 29373326825,
  29438344145, 29502640351, 29566215242, 29629068633, 29691200355, 29752610256, 29813298199, 29873264068, 29932507758, 29991029178,
  30048828252, 30105904918, 30162259127, 30217890844, 30272800047, 30326986726, 30380450883, 30433192531, 30485211696, 30536508413,
  30587082730, 30636934703, 30686064398, 30734471891, 30782157268, 30829120622, 30875362055, 30920881677, 30965679605, 31009755964,
  31053110886, 31095744509, 31137656978, 31178848444, 31219319062, 31259068993, 31298098403, 31336407462, 31373996345, 31410865229,
  31447014296, 31482443735, 31517153749, 31551144540, 31584416314, 31616969276, 31648803632, 31679919588, 31710317351, 31739997125,
  31768959120, 31797203544, 31824730603, 31851540500, 31877633436, 31903009609, 31927669214, 31951612442, 31974839480, 31997350511,
  32019145713, 32040225260, 32060589320, 32080238055, 32099171621, 32117390168, 32134893842, 32151682783, 32167757121, 32183116979,
  32197762470, 32211693698, 32224910759, 32237413737, 32249202707, 32260277732, 32270638863, 32280286140, 32289219591, 32297439231,
  32304945059, 32311737064, 32317815221, 32323179486, 32327829802, 32331766095, 32334988272, 32337496226, 32339289828, 32340368934,
  32340733377, 32340382971, 32339317509, 32337536762, 32335040479, 32331828384, 32327900177, 32323255532, 32317894097, 32311815493,
  32305019311, 32297505113, 32289272432, 32280320767, 32270649585, 32260258316, 32249146353, 32237313053, 32224757730, 32211479658,
  32197478066, 32182752136, 32167301002, 32151123749, 32134219405, 32116586942, 32098225271, 32079133237, 32059309619, 32038753120,
  32017462366, 31995435898, 31972672164, 31949169513, 31924926185, 31899940297, 31874209833, 31847732623, 31820506323, 31792528379,
  31763800913, 31734326093, 31704105967, 31673142422, 31641437390, 31608992767, 31575811132, 31541893703, 31507242307, 31471858733,
  31435744733, 31398902021, 31361332277, 31323037139, 31284018210, 31244277010, 31203815066, 31162633869, 31120734872, 31078119489,
  31034789096, 30990744985, 30945988457, 30900520774, 30854343161, 30807456802, 30759862795, 30711562248, 30662556231, 30612845773,
  30562431864, 30511315455, 30459497456, 30406978738, 30353760076, 30299842262, 30245226044, 30189912129, 30133901183, 30077193830,
  30019791327, 29961695447, 29902906554, 29843425084, 29783251314, 29722385475, 29660827873, 29598578649, 29535637899, 29472006402,
  29407684154, 29342671103, 29276967149, 29210572144, 29143485889, 29075708138, 29007238724, 28938077296, 28868223450, 28797676730,
  28726436765, 28654502988, 28581874777, 28508551598, 28434532713, 28359817767, 28284406050, 28208296638, 28131488545, 28053980723,
  27975772056, 27896861525, 27817247878, 27736929798, 27655905893, 27574174700, 27491734853, 27408584735, 27324722652, 27240146827,
  27154855666, 27068847361, 26982119616, 26894670465, 26806497753, 26717599056, 26627972167, 26537614435, 26446523500, 26354696447,
  26262130551, 26168822883, 26074770376, 25979969866, 25884418025, 25788111356, 25691046243, 25593218915, 25494625443, 25395261746,
  25295123524, 25194206481, 25092505927, 24990016964, 24886734473, 24782653101, 24677767239, 24572071019, 24465558281, 24358222564,
  24250057076, 24141054759, 24031208056, 23920508994, 23808949145, 23696519580, 23583210818, 23469012771, 23353914671, 23237905019,
  23120971398, 23003100401, 22884277479, 22764486735, 22643710682, 22521929879, 22399122481, 22275263579, 22150323475, 22024907723,
  21899024245, 21772659662, 21645794989, 21518438169, 21390586320, 21262330138, 21133495321, 21004162157, 20874327634, 20743988699,
  20613142256, 20481785168, 20349914252, 20217526282, 20084612084, 19951174245, 19817209396, 19682714121, 19547684952, 19412118369,
  19276004611, 19139346249, 19002139603, 18864380947, 18726066473, 18587185859, 18447741664, 18307729924, 18167146583, 18025987533,
  17884248599, 17741925538, 17599014033, 17455502770, 17311394223, 17166683853, 17021367041, 16875439086, 16728895209, 16581818315,
  16434276782, 16286089271, 16137265395, 15987784875, 15837642211, 15686847190, 15535378724, 15383231019, 15230493193, 15077064052,
  14922937417, 14768107011, 14612566395, 14456309016, 14299328195, 14141634230, 13983202959, 13824027260, 13664099817, 13503431184,
  13341995682, 13179785521, 13016811409, 12853046407, 12688539709, 12523244456, 12357132393, 12190194513, 12022421540, 11853803977,
  11684352934, 11514037500, 11342847393, 11170772073, 10997800659, 10823944463, 10649169470, 10473463825, 10296815339, 10119245754,
  9940725920, 9761190454, 9580679903, 9399167797, 9216617020, 9033053431, 8848416870, 8662742761, 8475956709, 8288079914,
  8099083585, 7908946900, 7717653948, 7525180456, 7331500947, 7136596523, 6940443550, 6743017528, 6544294734, 6344242856,
  6142857858, 5940084409, 5735890680, 5530243112, 5323105972, 5114441065, 4904208612, 4692365057, 4478864975, 4263659027,
  4046705767, 3827933331, 3607279919, 3384678506, 3160055568, 2933330416, 2704414624, 2473209632, 2239609878, 2003484268,
  1764691838, 1523070484, 1278430622, 1030549730, 779156148, 523918097, 264415112, 0]

private def c169_out : List Nat :=
[0, 193818320, 387000489, 579546223, 771455241, 962727262, 1153362007, 1343359198, 1532718558, 1721439813,
  1909522689, 2096966914, 2283772217, 2469938328, 2655464980, 2840351906, 3024598841, 3208205522, 3391171685, 3573497070,
  3755181418, 3936224469, 4116625967, 4296385657, 4475503283, 4653978593, 4831811335, 5009001258, 5185548112, 5361451650,
  5536711624, 5711327788, 5885299897, 6058627708, 6231310978, 6403349465, 6574742928, 6745491127, 6915593824, 7085050780,
  7253861758, 7422026522, 7589544836, 7756416465, 7922641174, 8088218730, 8253148899, 8417431449, 8581066147, 8744052761,
  8906391060, 9068080812, 9229121785, 9389513749, 9549256473, 9708349726, 9866793276, 10024586892, 10181730343, 10338223396,
  10494065820, 10649257381, 10803797847, 10957686983, 11110924554, 11263510325, 11415444059, 11566725518, 11717354463, 11867330654,
  12016653849, 12165323805, 12313340276, 12460703016, 12607411776, 12753466304, 12898866348, 13043611651, 13187701955, 13331136998,
  13473916515, 13616040239, 13757507899, 13898319219, 14038473920, 14177971718, 14316812325, 14454995448, 14592520789, 14729388043,
  14865596900, 15001147042, 15136038145, 15270269876, 15403841916, 15536753961, 15669005723, 15800596927, 15931527311, 16061796623,
  16191404625, 16320351090, 16448635803, 16576258559, 16703219167, 16829517444, 16955153219, 17080126333, 17204436635, 17328083986,
  17451068256, 17573389325, 17695047083, 17816041430, 17936372273, 18056039530, 18175043128, 18293383001, 18411059096, 18528071365,
  18644419770, 18760104279, 18875124871, 18989481529, 19103174247, 19216203023, 19328567864, 19440268784, 19551305803, 19661678947,
  19771388250, 19880433752, 19988815498, 20096533540, 20203587936, 20309978749, 20415706048, 20520769907, 20625170405, 20728907629,
  20831981667, 20934392613, 21036140566, 21137225628, 21237647905, 21337407508, 21436504552, 21534939156, 21632711441, 21729821532,
  21826269558, 21922055650, 22017179943, 22111642574, 22205443682, 22298583409, 22391061900, 22482879301, 22574035760, 22664531427,
  22754366454, 22843540993, 22932055199, 23019909227, 23107103233, 23193637374, 23279511809, 23364726695, 23449282190, 23533178453,
  23616415642, 23698993915, 23780913431, 23862174349, 23942776834, 24022721051, 24102007161, 24180635326, 24258605703, 24335918450,
  24412573721, 24488571668, 24563912443, 24638596196, 24712623072, 24785993215, 24858706763, 24930763852, 25002164613, 25072909175,
  25142997661, 25212430189, 25281206874, 25349327826, 25416793149, 25483602943, 25549757301, 25615256312, 25680100060, 25744288624,
  25807822076, 25870700480, 25932923895, 25994492371, 26055405952, 26115664674, 26175268565, 26234217644, 26292511921, 26350151399,
  26407136071, 26463465921, 26519140922, 26574161038, 26628526224, 26682236423, 26735291567, 26787691576, 26839436358, 26890525809,
  26940959813, 26990738241, 27039860949, 27088327780, 27136138563, 27183293111, 27229791223, 27275632681, 27320817250, 27365344679,
  27409214699, 27452427021, 27494981339, 27536877325, 27578114634, 27618692897, 27658611723, 27697870699, 27736469386, 27774407322,
  27811684016, 27848298952, 27884251583, 27919541334, 27954167597, 27988129731, 28021427060, 28054058871, 28086024412, 28117322890,
  28147953466, 28177915256, 28207207325, 28235828683, 28263778284, 28291055016, 28317657699, 28343585077, 28368835808, 28393408456,
  28417301474, 28440513184, 28463045311, 28484899926, 28506079248, 28526584925, 28546418583, 28565581804, 28584076175, 28601903261,
  28619064608, 28635561741, 28651396139, 28666569286, 28681082647, 28694937665, 28708135764, 28720678320, 28732566662, 28743802153,
  28754386190, 28764320039, 28773604918, 28782242137, 28790232957, 28797578646, 28804280593, 28810339967, 28815757888, 28820535484,
  28824673920, 28828174283, 28831037638, 28833265030, 28834857483, 28835815999, 28836141590, 28835835247, 28834897909, 28833330494,
  28831133930, 28828309123, 28824857021, 28820778487, 28816074266, 28810745147, 28804791896, 28798215811, 28791017152, 28783196652,
  28774755022, 28765692950, 28756011102, 28745710122, 28734790631, 28723253227, 28711098450, 28698326852, 28684938963, 28670935288,
  28656316310, 28641082487, 28625234218, 28608771913, 28591695959, 28574006718, 28555704528, 28536789663, 28517262412, 28497123037,
  28476371775, 28455008838, 28433034412, 28410448655, 28387251701, 28363443614, 28339024474, 28313994333, 28288353214, 28262101114,
  28235238001, 28207764334, 28179680973, 28150987701, 28121684358, 28091770665, 28061246313, 28030111052, 27998364509, 27966006279,
  27933036486, 27899454655, 27865260278, 27830452811, 27795031676, 27758996259, 27722345912, 27685080049, 27647197947, 27608698843,
  27569581937, 27529846494, 27489491634, 27448516433, 27406920039, 27364701443, 27321859934, 27278394528, 27234304079, 27189587395,
  27144243236, 27098270314, 27051667412, 27004433139, 26956566050, 26908064648, 26858927379, 26809152765, 26758739136, 26707684761,
  26655987848, 26603646743, 26550659630, 26497024316, 26442738862, 26387801182, 26332208984, 26275960142, 26219052187, 26161482873,
  26103249528, 26044349620, 25984780462, 25924539260, 25863623141, 25802029106, 25739754023, 25676794666, 25613147688, 25548809617,
  25483776861, 25418045657, 25351612240, 25284472541, 25216622324, 25148057182, 25078772520, 25008763544, 24938025253, 24866552418,
  24794339570, 24721380981, 24647670710, 24573202426, 24497969468, 24421964817, 24345181060, 24267610348, 24189244353, 24110074214,
  24030090492, 23949283028, 23867640884, 23785152223, 23701804152, 23617582526, 23532471666, 23446454001, 23359509533, 23271614172,
  23183329270, 23094714666, 23005797605, 22916483667, 22826771049, 22736653662, 22646133932, 22555209999, 22463879982, 22372141981,
  22279989689, 22187425557, 22094447625, 22001053910, 21907242411, 21813006583, 21718339795, 21623249091, 21527741597, 21431796701,
  21335407545, 21238590677, 21141339204, 21043655666, 20945561753, 20847021689, 20748028330, 20648584167, 20548696629, 20448353510,
  20347552380, 20246290770, 20144566203, 20042376160, 19939723194, 19836604757, 19733013095, 19628945552, 19524404716, 19419387898,
  19313903019, 19207936696, 19101469942, 18994510697, 18887056077, 18779196774, 18670758485, 18561821493, 18452382784, 18342439301,
  18231987947, 18121025580, 18009549015, 17897555022, 17785034424, 17671989804, 17558417791, 17444314964, 17329677853, 17214502934,
  17098780442, 16982512945, 16865696758, 16748328152, 16630403315, 16511911920, 16392856523, 16273233155, 16153037757, 16032266216,
  15910914352, 15788977918, 15666452593, 15543327057, 15419603779, 15295278216, 15170345744, 15044801658, 14918641172, 14791947186,
  14664788073, 14536982488, 14408540038, 14279440439, 14149678184, 14019263054, 13888173955, 13756405087, 13624045560, 13490994175,
  13357244744, 13222790984, 13087626450, 12951744578, 12815138684, 12677819058, 12539761528, 12400958965, 12261404044, 12121107311,
  11980043076, 11838203540, 11695599402, 11552203714, 11408065658, 11263138365, 11117393568, 10970822251, 10823415124, 10675162679,
  10526076013, 10376124201, 10225296949, 10073583703, 9920973567, 9767477838, 9613062486, 9457715639, 9301425092, 9144212569,
  8986048901, 8826868687, 8666712455, 8505553711, 8343355320, 8180143117, 8015856919, 7850532125, 7684094313, 7516564657,
  7347914336, 7178122497, 7007173198, 6835042131, 6661703783, 6487139218, 6311324761, 6134235869, 5955848772, 5776131109,
  5595078791, 5412636430, 5228772136, 5043452285, 4856641071, 4668300222, 4478389873, 4286866376, 4093684203, 3898793902,
  3702153901, 3503692197, 3303346832, 3101050599, 2896729772, 2690303425, 2481682857, 2270769182, 2057456448, 1841613083,
  1623097526, 1401746906, 1177370615, 949744699, 718595350, 483587207, 244292642, 0]

private def c170_out : List Nat :=
[0, 182246544, 363886442, 544919657, 725346153, 905165894, 1084378845, 1262984973, 1440984245, 1618376629,
  1795162095, 1971340612, 2146912152, 2321876686, 2496234186, 2669984626, 2843127979, 3015664220, 3187593324, 3358915267,
  3529630026, 3699737577, 3869237898, 4038130966, 4206416760, 4374095259, 4541166442, 4707630288, 4873486777, 5038735889,
  5203377603, 5367411900, 5530838760, 5693658164, 5855870092, 6017474524, 6178471440, 6338860821, 6498642646, 6657816894,
  6816383545, 6974342577, 7131693968, 7288437697, 7444573740, 7600102074, 7755022675, 7909335518, 8063040577, 8216137825,
  8368627235, 8520508777, 8671782422, 8822448138, 8972505893, 9121955653, 9270797382, 9419031043, 9566656598, 9713674006,
  9860083225, 10005884210, 10151076915, 10295661291, 10439637287, 10583004849, 10725763922, 10867914447, 11009456362, 11150389603,
  11290714103, 11430429790, 11569536591, 11708034427, 11845923217, 11983202876, 12119873314, 12255934437, 12391386146, 12526228338,
  12660460904, 12794083731, 12927096700, 13059499685, 13191292555, 13322475172, 13453047391, 13583009059, 13712360016, 13841100092,
  13969229109, 14096746899, 14223653303, 14349948173, 14475631375, 14600702782, 14725162278, 14849009754, 14972245110, 15094868254,
  15216879104, 15338277583, 15459063625, 15579237169, 15698798163, 15817746562, 15936082328, 16053805431, 16170915847, 16287413559,
  16403298556, 16518570835, 16633230397, 16747277251, 16860711411, 16973532897, 17085741736, 17197337961, 17308321610, 17418692725,
  17528451355, 17637597553, 17746131377, 17854052889, 17961362156, 18068059249, 18174144243, 18279617218, 18384478258, 18488727450,
  18592364884, 18695390656, 18797804864, 18899607610, 19000798998, 19101379136, 19201348133, 19300706106, 19399453171, 19497589445,
  19595115050, 19692030108, 19788334744, 19884029085, 19979113260, 20073587400, 20167451636, 20260706102, 20353350932, 20445386262,
  20536812229, 20627628970, 20717836623, 20807435328, 20896425223, 20984806448, 21072579142, 21159743445, 21246299497, 21332247436,
  21417587401, 21502319531, 21586443963, 21669960834, 21752870279, 21835172433, 21916867430, 21997955401, 22078436476, 22158310784,
  22237578452, 22316239607, 22394294381, 22471742902, 22548585295, 22624821683, 22700452185, 22775476918, 22849895993, 22923709519,
  22996917603, 23069520349, 23141517856, 23212910218, 23283697525, 23353879862, 23423457308, 23492429938, 23560797822, 23628561023,
  23695719599, 23762273603, 23828223081, 23893568072, 23958308611, 24022444724, 24085976433, 24148903753, 24211226692, 24272945249,
  24334059416, 24394569177, 24454474508, 24513775376, 24572471739, 24630563545, 24688050734, 24744933236, 24801210972, 24856883851,
  24911951773, 24966414627, 25020272291, 25073524632, 25126171504, 25178212750, 25229648199, 25280477669, 25330700963, 25380317871,
  25429328169, 25477731619, 25525527967, 25572716943, 25619298263, 25665271625, 25710636711, 25755393184, 25799540690, 25843078855,
  25886007286, 25928325570, 25970033274, 26011129942, 26051615096, 26091488235, 26130748832, 26169396335, 26207430166, 26244849719,
  26281654359, 26317843420, 26353416205, 26388371983, 26422709989, 26456429420, 26489529433, 26522009145, 26553867627, 26585103905,
  26615716955, 26645705697, 26675068994, 26703805646, 26731914384, 26759393864, 26786242655, 26812459234, 26838041968, 26862989092,
  26887302064, 26910982322, 26934031650, 26956451979, 26978244675, 26999411084, 27019952510, 27039870262, 27059165631, 27077839890,
  27095894292, 27113330047, 27130148371, 27146350461, 27161937497, 27176910640, 27191271004, 27205019659, 27218157710, 27230686297,
  27242606431, 27253919079, 27264625298, 27274726099, 27284222502, 27293115648, 27301406461, 27309095818, 27316184605, 27322673746,
  27328564089, 27333856463, 27338551676, 27342650517, 27346153757, 27349062175, 27351376533, 27353097542, 27354225892, 27354762286,
  27354707406, 27354061977, 27352826640, 27351001922, 27348588393, 27345586602, 27341997629, 27337821523, 27333058804, 27327709971,
  27321775502, 27315255855, 27308151466, 27300462751, 27292190102, 27283333857, 27273894367, 27263871959, 27253266941, 27242079596,
  27230310187, 27217958916, 27205026001, 27191511635, 27177415989, 27162739210, 27147481384, 27131642611, 27115222968, 27098222506,
  27080641253, 27062479212, 27043736361, 27024412652, 27004507971, 26984022219, 26962955272, 26941306979, 26919077161, 26896265613,
  26872872619, 26848898863, 26824343959, 26799207579, 26773489278, 26747188581, 26720305073, 26692838218, 26664787449, 26636152726,
  26606933415, 26577128848, 26546738325, 26515761111, 26484196438, 26452043503, 26419301567, 26385969755, 26352047154, 26317532813,
  26282425850, 26246725236, 26210429903, 26173538851, 26136050928, 26097965279, 26059280777, 26019996136, 25980110024, 25939621062,
  25898527824, 25856828958, 25814522937, 25771608183, 25728083065, 25683945898, 25639195072, 25593828788, 25547845187, 25501242349,
  25454018493, 25406171677, 25357699585, 25308600155, 25258871180, 25208510247, 25157515110, 25105883182, 25053612100, 25000699076,
  24947141464, 24892936463, 24838081167, 24782572592, 24726407629, 24669583038, 24612095486, 24553941521, 24495117566, 24435619926,
  24375444736, 24314588131, 24253045943, 24190813840, 24127887319, 24064261692, 23999932073, 23934893371, 23869140268, 23802667209,
  23735468382, 23667537763, 23598868942, 23529455180, 23459289383, 23388364066, 23316671312, 23244202727, 23170949386, 23096901794,
  23022049736, 22946382226, 22869887384, 22792552278, 22714362735, 22635303056, 22555355660, 22474500555, 22392713680, 22310539004,
  22227974787, 22145080868, 22061884493, 21978291241, 21894299309, 21809902608, 21725103563, 21639900315, 21554290984, 21468273669,
  21381842063, 21294998617, 21207741370, 21120068341, 21031977528, 20943462385, 20854516283, 20765146264, 20675359455, 20585135245,
  20494466775, 20403370592, 20311839805, 20219876953, 20127503725, 20034684346, 19941411672, 19847688195, 19753521342, 19658898908,
  19563818463, 19468277539, 19372273658, 19275804300, 19178872020, 19081474268, 18983603291, 18885256433, 18786436282, 18687140149,
  18587375955, 18487130318, 18386384250, 18285145690, 18183411755, 18081273138, 17978555535, 17875339229, 17771621205, 17667398408,
  17562667739, 17457426057, 17351670177, 17245396870, 17138596957, 17031273023, 16923421696, 16815039555, 16706123130, 16596668897,
  16486667090, 16376120279, 16265024778, 16153376858, 16041172706, 15928401997, 15815067286, 15701164604, 15586689891, 15471639035,
  15356007857, 15239792108, 15122987468, 15005582618, 14887580026, 14768975149, 14649763363, 14529939963, 14409500162, 14288526861,
  14167088433, 14045003534, 13922281770, 13798902856, 13674861286, 13550166842, 13424798428, 13298750245, 13172111403, 13044780703,
  12916751957, 12788018882, 12658575033, 12528413847, 12397528639, 12265929698, 12133592854, 12000510976, 11866676740, 11732100692,
  11596757143, 11460638293, 11323754841, 11186079839, 11047662469, 10908455862, 10768431751, 10627581119, 10485894678, 10343362918,
  10199996937, 10055765811, 9910659245, 9764666684, 9617777234, 9470002191, 9321307525, 9171681364, 9021111502, 8869619664,
  8717176681, 8563717152, 8409281605, 8253843547, 8097365841, 7939874324, 7781308812, 7621704704, 7460987578, 7299178608,
  7136248973, 6972177820, 6806949206, 6640538824, 6472921161, 6304077281, 6133983509, 5962615303, 5789948891, 5615951913,
  5440620280, 5263898605, 5085754997, 4906155832, 4725065304, 4542445141, 4358255477, 4172452665, 3984991177, 3795821562,
  3604902247, 3412161228, 3217536549, 3020961002, 2822360861, 2621655200, 2418755318, 2213562328, 2005970280, 1795847601,
  1583052729, 1367422795, 1148767189, 926861959, 701433295, 472145837, 238571957, 0]

private def c171_out : List Nat :=
[0, 180195252, 359791013, 538787273, 717184022, 894981252, 1072178953, 1248777118, 1424775740, 1600174813,
  1774974331, 1949174288, 2122774679, 2295775501, 2468176749, 2639978420, 2811180511, 2981783019, 3151785942, 3321189278,
  3489993026, 3658197184, 3825801750, 3992806723, 4159212102, 4325017886, 4490224075, 4654830667, 4818837661, 4982245056,
  5145052851, 5307261044, 5468869633, 5629878617, 5790287993, 5950097759, 6109307911, 6267918445, 6425929358, 6583340644,
  6740152298, 6896364313, 7051976683, 7206989399, 7361402453, 7515215835, 7668429534, 7821043537, 7973057832, 8124472404,
  8275287236, 8425502312, 8575117612, 8724133116, 8872548802, 9020364646, 9167580622, 9314196702, 9460212856, 9605629052,
  9750445255, 9894661429, 10038277534, 10181293529, 10323709369, 10465525006, 10606740390, 10747355468, 10887370182, 11026784473,
  11165598276, 11303811523, 11441424143, 11578436061, 11714847196, 11850657464, 11985866776, 12120475038, 12254482150, 12387888008,
  12520692501, 12652895513, 12784496920, 12915496594, 13045894397, 13175690185, 13304883806, 13433475099, 13561463893, 13688850027,
  13815633350, 13941813720, 14067391008, 14192365094, 14316735866, 14440503221, 14563667062, 14686227302, 14808183860, 14929536664,
  15050285649, 15170430757, 15289971938, 15408909148, 15527242350, 15644971514, 15762096616, 15878617639, 15994534572, 16109847409,
  16224556152, 16338660807, 16452161386, 16565057907, 16677350395, 16789038879, 16900123393, 17010603977, 17120480675, 17229753535,
  17338422611, 17446487961, 17553949645, 17660807730, 17767062285, 17872713384, 17977761104, 18082205525, 18186046732, 18289284812,
  18391919857, 18493951960, 18595381218, 18696207731, 18796431600, 18896052932, 18995071835, 19093488417, 19191302790, 19288515067,
  19385125364, 19481133798, 19576540487, 19671345552, 19765549114, 19859151296, 19952152221, 20044552014, 20136350800, 20227548706,
  20318145858, 20408142384, 20497538410, 20586334064, 20674529474, 20762124766, 20849120067, 20935515504, 21021311203, 21106507289,
  21191103887, 21275101120, 21358499111, 21441297981, 21523497849, 21605098834, 21686101052, 21766504618, 21846309644, 21925516244,
  22004124535, 22082134631, 22159546644, 22236360681, 22312576846, 22388195241, 22463215964, 22537639108, 22611464766, 22684693026,
  22757323972, 22829357684, 22900794236, 22971633698, 23041876134, 23111521604, 23180570161, 23249021855, 23316876728, 23384134817,
  23450796153, 23516860760, 23582328656, 23647199853, 23711474358, 23775152170, 23838233281, 23900717676, 23962605331, 24023896214,
  24084590285, 24144687497, 24204187792, 24263091103, 24321397355, 24379106462, 24436218330, 24492732853, 24548649916, 24603969392,
  24658691146, 24712815028, 24766340878, 24819268524, 24871597781, 24923328451, 24974460323, 25024993173, 25074926763, 25124260839,
  25172995134, 25221129364, 25268663231, 25315596419, 25361928596, 25407659412, 25452788499, 25497315471, 25541239921, 25584561423,
  25627279531, 25669393777, 25710903671, 25751808698, 25792108321, 25831801976, 25870889073, 25909368995, 25947241096, 25984504699,
  26021159097, 26057203550, 26092637281, 26127459479, 26161669292, 26195265828, 26228248151, 26260615279, 26292366179, 26323499766,
  26354014897, 26383910367, 26413184901, 26441837151, 26469865685, 26497268976, 26524045390, 26550193164, 26575713716, 26600608446,
  26624878736, 26648526310, 26671553040, 26693960237, 26715749191, 26736921151, 26757477373, 26777419093, 26796747530, 26815463885,
  26833569315, 26851064984, 26867952037, 26884231603, 26899904790, 26914972664, 26929436244, 26943296585, 26956554777, 26969211783,
  26981268522, 26992726002, 27003585187, 27013847048, 27023512679, 27032582957, 27041058713, 27048940788, 27056230060, 27062927332,
  27069033388, 27074548992, 27079474889, 27083811807, 27087560482, 27090721632, 27093295926, 27095284013, 27096686553, 27097504186,
  27097737596, 27097387384, 27096454037, 27094938085, 27092840038, 27090160933, 27086900782, 27083060067, 27078639249, 27073638769,
  27068059046, 27061900480, 27055163448, 27047848307, 27039955359, 27031484918, 27022437277, 27012812708, 27002611459, 26991833758,
  26980479774, 26968549690, 26956043666, 26942961840, 26929304326, 26915071178, 26900262463, 26884878226, 26868918488, 26852383244,
  26835272467, 26817586103, 26799324075, 26780486239, 26761072468, 26741082606, 26720516474, 26699373865, 26677654546, 26655358769,
  26632487185, 26609039381, 26585015003, 26560413579, 26535234608, 26509477650, 26483142144, 26456227498, 26428733644, 26400659924,
  26372005647, 26342770088, 26312952491, 26282552064, 26251567982, 26219999484, 26187845672, 26155105612, 26121778333, 26087862931,
  26053358357, 26018263522, 25982577407, 25946298840, 25909426945, 25871960577, 25833898431, 25795239157, 25755981360, 25716123597,
  25675664497, 25634602518, 25592936066, 25550663495, 25507783104, 25464293269, 25420192176, 25375477952, 25330148664, 25284202517,
  25237637557, 25190451457, 25142642142, 25094207394, 25045144791, 24995452076, 24945126652, 24894166147, 24842567765, 24790328851,
  24737446598, 24683918093, 24629740345, 24574910241, 24519424536, 24463279892, 24406472854, 24348999842, 24290857160, 24232040942,
  24172547322, 24112372133, 24051511045, 23989959557, 23927712985, 23864766449, 23801114864, 23736752919, 23671675068, 23605875509,
  23539348231, 23472086836, 23404084601, 23335334450, 23265828917, 23195560107, 23124519652, 23052698654, 22980087648, 22906676455,
  22832454127, 22757408829, 22681527680, 22604796564, 22527199846, 22448720023, 22369337192, 22289027405, 22208331549, 22127247892,
  22045774694, 21963971794, 21881866437, 21799364203, 21716463289, 21633157606, 21549449580, 21465337351, 21380819038, 21295892742,
  21210552154, 21124799726, 21038633498, 20952051487, 20865051692, 20777627568, 20689772484, 20601493484, 20512797694, 20423664502,
  20334087050, 20244081886, 20153642117, 20062770283, 19971488074, 19879759714, 19787578059, 19694945600, 19601869766, 19508338351,
  19414348925, 19319899019, 19224986156, 19129607817, 19033766555, 18937459822, 18840679864, 18743424025, 18645694893, 18547489779,
  18448816604, 18349661985, 18250006936, 18149859395, 18049216479, 17948168880, 17846542295, 17744417007, 17641790002, 17538658223,
  17435018573, 17330867910, 17226203049, 17121020761, 17015311867, 16909078951, 16802318642, 16695027519, 16587202112, 16478838897,
  16369928109, 16260472316, 16150467833, 16039910931, 15928797798, 15817118107, 15704874414, 15592062750, 15478679056, 15364719219,
  15250179059, 15135054329, 15019340708, 14903026876, 14786115302, 14668601443, 14550480675, 14431748293, 14312399511, 14192517229,
  14072169820, 13951175939, 13829545193, 13707257298, 13584306747, 13460703321, 13336425926, 13211468762, 13085920939, 12959681258,
  12832743531, 12705101475, 12576748645, 12447678478, 12317884288, 12187376366, 12056130540, 11924139681, 11791396464, 11657911435,
  11523658904, 11388631072, 11252838638, 11116254654, 10978928303, 10840812714, 10701879622, 10562120009, 10421524586, 10280083845,
  10137808883, 9994668775, 9850653227, 9705751685, 9559953253, 9413269228, 9265665580, 9117130437, 8967651594, 8817250775,
  8665898811, 8513530301, 8360185773, 8205838733, 8050452046, 7894051547, 7736577053, 7578063963, 7418437855, 7257719903,
  7095881286, 6932901151, 6768763556, 6603444193, 6436917549, 6269164688, 6100161935, 5929884747, 5758309354, 5585403395,
  5411162781, 5235532124, 5058479534, 4879971387, 4699971877, 4518442732, 4335344087, 4150632294, 3964261825, 3776183228,
  3586354931, 3394704931, 3201171270, 3005686741, 2808177618, 2608562976, 2406754112, 2202652141, 1996151111, 1787119451,
  1575415598, 1360876682, 1143312095, 922497883, 698160238, 469963799, 237480938, 0]

private def c172_m0 : List Nat :=
[0, 177781100, 354970520, 531568283, 707574413, 882988933, 1057811867, 1232043239, 1405683073, 1578731394,
  1751188227, 1923053597, 2094327529, 2265010049, 2435101181, 2604600951, 2773509385, 2941826507, 3109552343, 3276686919,
  3443230259, 3609182388, 3774543330, 3939313110, 4103491753, 4267079281, 4430075719, 4592481089, 4754295413, 4915518714,
  5076151012, 5236192328, 5395642683, 5554502095, 5712770583, 5870448165, 6027534857, 6184030675, 6339935633, 6495249745,
  6649973024, 6804105480, 6957647124, 7110597964, 7262958007, 7414727259, 7565905724, 7716493405, 7866490302, 8015896413,
  8164711736, 8312936266, 8460569995, 8607612915, 8754065013, 8899926276, 9045196687, 9189876228, 9333964877, 9477462609,
  9620369397, 9762685210, 9904410015, 10045543775, 10186086450, 10326037996, 10465398365, 10604167506, 10742345363, 10879931876,
  11016926981, 11153330609, 11289142686, 11424363134, 11558991868, 11693028799, 11826473831, 11959326862, 12091587785, 12223256484,
  12354332838, 12484816717, 12614707982, 12744006488, 12872712078, 13000824605, 13128343930, 13255269924, 13381602465, 13507341442,
  13632486755, 13757038312, 13880996028, 14004359826, 14127129637, 14249305397, 14370887051, 14491874551, 14612267854, 14732066925,
  14851271736, 14969882264, 15087898492, 15205320411, 15322148016, 15438381308, 15554020294, 15669064987, 15783515404, 15897371567,
  16010633505, 16123301251, 16235374843, 16346854325, 16457739745, 16568031154, 16677728610, 16786832172, 16895341905, 17003257877,
  17110580160, 17217308829, 17323443963, 17428985644, 17533933958, 17638288993, 17742050840, 17845219593, 17947795350, 18049778211,
  18151168278, 18251965655, 18352170448, 18451782769, 18550802728, 18649230438, 18747066013, 18844309569, 18940961223, 19037021094,
  19132489302, 19227365968, 19321651214, 19415345162, 19508447936, 19600959661, 19692880460, 19784210459, 19874949782, 19965098555,
  20054656902, 20143624949, 20232002820, 20319790638, 20406988527, 20493596610, 20579615009, 20665043844, 20749883235, 20834133301,
  20917794159, 21000865924, 21083348711, 21165242631, 21246547794, 21327264309, 21407392281, 21486931817, 21565883027, 21644246016,
  21722020888, 21799207743, 21875806677, 21951817783, 22027241150, 22102076862, 22176325003, 22249985652, 22323058884, 22395544768,
  22467443369, 22538754747, 22609478956, 22679616045, 22749166058, 22818129032, 22886504999, 22954293986, 23021496012, 23088111091,
  23154139229, 23219580427, 23284434679, 23348701973, 23412382290, 23475475602, 23537981873, 23599901060, 23661233110, 23721977963,
  23782135550, 23841705791, 23900688598, 23959083874, 24016891511, 24074111391, 24130743385, 24186787355, 24242243152, 24297110614,
  24351389567, 24405079827, 24458181196, 24510693463, 24562616404, 24613949782, 24664693346, 24714846829, 24764409952, 24813382418,
  24861763915, 24909554115, 24956752673, 25003359227, 25049373396, 25094794780, 25139622962, 25183857502, 25227497943, 25270543804,
  25312994582, 25354849752, 25396108764, 25436771043, 25476835988, 25516302970, 25555171331, 25593440385, 25631109413, 25668177665,
  25704644354, 25740508659, 25775769719, 25810426632, 25844478454, 25877924193, 25910762810, 25942993211, 25974614247, 26005624705,
  26036023306, 26065808696, 26094979439, 26123534005, 26151470757, 26178787931, 26205486895, 26231568998, 26257035572, 26281887931,
  26306127729, 26329756768, 26352776293, 26375187529, 26396991659, 26418189874, 26438783347, 26458773232, 26478160667, 26496946746,
  26515132570, 26532719224, 26549707774, 26566099268, 26581894711, 26597095062, 26611701316, 26625714505, 26639135533, 26651965260,
  26664204638, 26675854572, 26686915976, 26697389887, 26707277126, 26716578469, 26725294701, 26733426647, 26740975054, 26747940653,
  26754324154, 26760126251, 26765347617, 26769988937, 26774050877, 26777534055, 26780439069, 26782766528, 26784517023, 26785691187,
  26786289572, 26786312615, 26785760799, 26784634586, 26782934962, 26780661895, 26777815819, 26774397149, 26770406280, 26765843585,
  26760709418, 26755004111, 26748727977, 26741881274, 26734464271, 26726477219, 26717920345, 26708793856, 26699097937, 26688832715,
  26677998331, 26666594904, 26654622531, 26642081286, 26628971183, 26615292249, 26601044490, 26586227887, 26570842397, 26554887954,
  26538364467, 26521271821, 26503609835, 26485378344, 26466577158, 26447206060, 26427264808, 26406753133, 26385671249, 26364019768,
  26341798242, 26319006283, 26295643387, 26271709021, 26247202711, 26222123864, 26196471857, 26170246588, 26143447368, 26116073475,
  26088124155, 26059598621, 26030496053, 26000815596, 25970556460, 25939717720, 25908298414, 25876297543, 25843714176, 25810547236,
  25776795610, 25742458251, 25707533962, 25672021840, 25635920714, 25599229255, 25561946090, 25524069800, 25485598919, 25446532054,
  25406867639, 25366604059, 25325739647, 25284272681, 25242201515, 25199524316, 25156239191, 25112344189, 25067837494, 25022717134,
  24976980765, 24930626295, 24883651489, 24836053909, 24787831282, 24738980997, 24689500665, 24639387478, 24588638768, 24537251714,
  24485223391, 24432550797, 24379230808, 24325260168, 24270635531, 24215353433, 24159410286, 24102802386, 24045525863, 23987576843,
  23928951156, 23869644468, 23809652276, 23748969894, 23687592442, 23625514837, 23562731770, 23499237699, 23435026827, 23370093149,
  23304430276, 23238031495, 23170889743, 23102997569, 23034347095, 22964929971, 22894737324, 22823759714, 22751986991, 22679408243,
  22606011673, 22531784444, 22456712493, 22380780246, 22303970270, 22226262746, 22147633835, 22068620559, 21989221213, 21909434067,
  21829257379, 21748750989, 21667942143, 21586736420, 21505132017, 21423122845, 21340711329, 21257895610, 21174673808, 21091044022,
  21006999945, 20922544028, 20837674311, 20752388811, 20666685527, 20580557914, 20493999341, 20407016852, 20319617572, 20231780891,
  20143499950, 20054791297, 19965648039, 19876072716, 19786087018, 19695655169, 19604770025, 19513434077, 19421654754, 19329419850,
  19236726935, 19143573540, 19049957188, 18955875360, 18861330609, 18766320387, 18670836940, 18574877612, 18478444991, 18381536388,
  18284159723, 18186301615, 18087943076, 17989092046, 17889745641, 17789994553, 17689664479, 17588835702, 17487505208, 17385669940,
  17283326801, 17180472649, 17077104299, 16973218521, 16868806138, 16763869733, 16658405935, 16552411323, 16445882427, 16338815723,
  16231201446, 16123042164, 16014334192, 15905073801, 15795257179, 15684873999, 15573926817, 15462411664, 15350324481, 15237661155,
  15124417506, 15010589287, 14896172176, 14781154855, 14665539792, 14549322444, 14432498187, 14315062316, 14197010045, 14078424274,
  13959373375, 13839676005, 13719341770, 13598350386, 13476696346, 13354389431, 13231408547, 13107747894, 12983496582, 12858553411,
  12732912195, 12606566649, 12479510330, 12351736673, 12223238994, 12094027582, 11964078267, 11833383919, 11701937213, 11569748695,
  11436792675, 11303061354, 11168565431, 11033277958, 10897248117, 10760429039, 10622792457, 10484329355, 10345030443, 10204886212,
  10063907760, 9922064163, 9779345126, 9635740094, 9491238173, 9345850659, 9199543522, 9052304890, 8904122558, 8755018250,
  8604962797, 8453890798, 8301842781, 8148792252, 7994702076, 7839598088, 7683420105, 7526203526, 7367873929, 7208452488,
  7047910382, 6886226758, 6723385674, 6559362822, 6394132689, 6227676339, 6059970097, 5890989420, 5720710537, 5549101089,
  5376156986, 5201822840, 5026066761, 4848855125, 4670152126, 4489919492, 4308117358, 4124702076, 3939628118, 3752846032,
  3564314246, 3373960757, 3181723607, 2987535589, 2791322977, 2593004845, 2392492492, 2189687032, 1984482513, 1776747363,
  1566340021, 1353097616, 1136829540, 917311839, 694270705, 467370777, 236184427, 0]

private def c172_out : List Nat :=
[0, 177774054, 354956452, 531547217, 707546372, 882953941, 1057769948, 1231994417, 1405627373, 1578668840,
  1751118844, 1922977409, 2094244561, 2264920325, 2435004727, 2604497792, 2773399545, 2941710012, 3109429219, 3276557190,
  3443093951, 3609039527, 3774393942, 3939157221, 4103329389, 4266910469, 4429900484, 4592299458, 4754107412, 4915324369,
  5075950351, 5235985378, 5395429470, 5554282646, 5712544925, 5870216325, 6027296863, 6183786554, 6339685413, 6494993453,
  6649710688, 6803837128, 6957372783, 7110317663, 7262671774, 7414435122, 7565607711, 7716189544, 7866180621, 8015580941,
  8164390501, 8312609297, 8460237321, 8607274564, 8753721014, 8899576658, 9044841479, 9189515459, 9333598576, 9477090805,
  9619992119, 9762302488, 9904021878, 10045150253, 10185687572, 10325633792, 10464988864, 10603752738, 10741925358, 10879506664,
  11016496592, 11152895073, 11288702033, 11423917394, 11558541071, 11692572975, 11826013010, 11958861075, 12091117062, 12222780856,
  12353852335, 12484331369, 12614217821, 12743511544, 12872212381, 13000320186, 13127834821, 13254756155, 13381084067, 13506818446,
  13631959192, 13756506213, 13880459424, 14003818748, 14126584115, 14248755463, 14370332736, 14491315886, 14611704871, 14731499655,
  14850700210, 14969306513, 15087318548, 15204736305, 15321559779, 15437788972, 15553423890, 15668464546, 15782910958, 15896763148,
  16010021144, 16122684979, 16234754692, 16346230327, 16457111931, 16567399556, 16677093258, 16786193098, 16894699141, 17002611454,
  17109930110, 17216655183, 17322786753, 17428324902, 17533269715, 17637621280, 17741379689, 17844545036, 17947117418, 18049096935,
  18150483690, 18251277786, 18351479330, 18451088433, 18550105206, 18648529761, 18746362212, 18843602676, 18940251269, 19036308111,
  19131773321, 19226647020, 19320929330, 19414620374, 19507720275, 19600229157, 19692147145, 19783474364, 19874210939, 19964356994,
  20053912655, 20142878046, 20231253292, 20319038517, 20406233844, 20492839396, 20578855294, 20664281660, 20749118613, 20833366271,
  20917024752, 21000094171, 21082574642, 21164466277, 21245769186, 21326483477, 21406609256, 21486146630, 21565095708, 21643456596,
  21721229397, 21798414211, 21875011135, 21951020261, 22026441678, 22101275471, 22175521723, 22249180513, 22322251916, 22394736001,
  22466632833, 22537942472, 22608664971, 22678800380, 22748348743, 22817310097, 22885684474, 22953471900, 23020672395, 23087285972,
  23153312638, 23218752393, 23283605232, 23347871143, 23411550105, 23474642092, 23537147067, 23599064987, 23660395800, 23721139445,
  23781295852, 23840864943, 23899846629, 23958240812, 24016047385, 24073266230, 24129897218, 24185940210, 24241395058, 24296261599,
  24350539660, 24404229056, 24457329589, 24509841049, 24561763211, 24613095838, 24663838679, 24713991468, 24763553924, 24812525751,
  24860906637, 24908696254, 24955894257, 25002500283, 25048513952, 25093934864, 25138762601, 25182996724, 25226636775, 25269682273,
  25312132716, 25353987578, 25395246309, 25435908334, 25475973052, 25515439833, 25554308021, 25592576928, 25630245836, 25667313995,
  25703780618, 25739644883, 25774905929, 25809562855, 25843614716, 25877060521, 25909899230, 25942129750, 25973750930, 26004761559,
  26035160357, 26064945970, 26094116961, 26122671800, 26150608852, 26177926352, 26204625667, 26230708146, 26256175121, 26281027906,
  26305268155, 26328897671, 26351917697, 26374329458, 26396134138, 26417332927, 26437926998, 26457917505, 26477305586, 26496092334,
  26514278851, 26531866221, 26548855510, 26565247767, 26581043995, 26596245154, 26610852239, 26624866281, 26638288185, 26651118811,
  26663359109, 26675009985, 26686072354, 26696547251, 26706435498, 26715737871, 26724455154, 26732588172, 26740137673, 26747104386,
  26753489023, 26759292276, 26764514819, 26769157336, 26773220494, 26776704910, 26779611182, 26781939919, 26783691712, 26784867194,
  26785466917, 26785491318, 26784940879, 26783816062, 26782117854, 26779846222, 26777001600, 26773584403, 26769595025, 26765033840,
  26759901202, 26754197443, 26747922876, 26741077757, 26733662357, 26725676925, 26717121690, 26707996858, 26698302613, 26688039083,
  26677206409, 26665804709, 26653834081, 26641294598, 26628186273, 26614509135, 26600263188, 26585448414, 26570064770, 26554112190,
  26537590583, 26520499833, 26502839760, 26484610198, 26465810957, 26446441820, 26426502545, 26405992863, 26384912988, 26363263531,
  26341044045, 26318254142, 26294893317, 26270961037, 26246456829, 26221380099, 26195730224, 26169507102, 26142710044, 26115338327,
  26087391198, 26058867870, 26029767523, 26000089301, 25969832415, 25938995939, 25907578911, 25875580333, 25842999272, 25809834653,
  25776085361, 25741750350, 25706828423, 25671318677, 25635219940, 25598530884, 25561250136, 25523376276, 25484907838, 25445843429,
  25406181483, 25365920385, 25325058468, 25283594010, 25241525365, 25198850700, 25155568122, 25111675679, 25067171556, 25022053779,
  24976320007, 24929968146, 24882995961, 24835401014, 24787181032, 24738333404, 24688855741, 24638745235, 24587999218, 24536614869,
  24484589262, 24431919396, 24378602146, 24324634257, 24270012382, 24214733057, 24158792695, 24102187591, 24044913875, 23986967674,
  23928344816, 23869040968, 23809051627, 23748372107, 23686997528, 23624922806, 23562142633, 23498651467, 23434443510, 23369512757,
  23303852819, 23237456985, 23170318190, 23102428983, 23033781485, 22964367348, 22894177698, 22823203095, 22751433389, 22678857668,
  22605464134, 22531239952, 22456171057, 22380241876, 22303434975, 22225730536, 22147104719, 22068094537, 21988698286, 21908914234,
  21828740641, 21748237346, 21667431595, 21586228966, 21504627657, 21422621579, 21340213158, 21257400534, 21174181826, 21090555135,
  21006514152, 20922061329, 20837194706, 20751912300, 20666212110, 20580087591, 20493532112, 20406552717, 20319156532, 20231322945,
  20143045098, 20054339539, 19965199376, 19875627147, 19785644543, 19695215788, 19604333738, 19513000885, 19421224656, 19328992846,
  19236303025, 19143152725, 19049539468, 18955460734, 18860919077, 18765911949, 18670431596, 18574475362, 18478045835, 18381140326,
  18283766756, 18185911742, 18087556298, 17988708362, 17889365051, 17789617057, 17689290077, 17588464395, 17487136995, 17385304821,
  17282964776, 17180113718, 17076748462, 16972865779, 16868456490, 16763523179, 16658062475, 16552070958, 16445545156, 16338481546,
  16230870363, 16122714175, 16014009297, 15904752000, 15794938472, 15684558386, 15573614298, 15462102240, 15350018151, 15237357919,
  15124117364, 15010292239, 14895878223, 14780863996, 14665252027, 14549037773, 14432216611, 14314783835, 14196734658, 14078151981,
  13959104177, 13839409901, 13719078761, 13598090471, 13476439525, 13354135704, 13231157914, 13107500355, 12983252137, 12858312061,
  12732673939, 12606331488, 12479278263, 12351507701, 12223013116, 12093804799, 11963858578, 11833167324, 11701723712, 11569538288,
  11436585363, 11302857137, 11168364308, 11033079929, 10897053183, 10760237199, 10622603712, 10484143704, 10344847886, 10204706750,
  10063731393, 9921890890, 9779174947, 9635573010, 9491074183, 9345689763, 9199385720, 9052150182, 8903970944, 8754869730,
  8604817371, 8453748466, 8301703543, 8148656109, 7994569027, 7839468134, 7683293245, 7526079760, 7367753257, 7208334910,
  7047795899, 6886115369, 6723277379, 6559257621, 6394030582, 6227577326, 6059874178, 5890896595, 5720620807, 5549014453,
  5376073444, 5201742392, 5025989407, 4848780865, 4670080960, 4489851420, 4308052380, 4124640192, 3939569328, 3752790336,
  3564261644, 3373911249, 3181677193, 2987492270, 2791282752, 2592967715, 2392458457, 2189656091, 1984454666, 1776722611,
  1566318363, 1353079052, 1136814070, 917299463, 694261423, 467364589, 236181333, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 597 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 467 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 101786547 102575590 1000000 tailC_130_1024 467 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 319501340810 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    319501340810 * 789043 ^ 100 ≤ 17 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 17 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 597, (runPrimalTours 597 130 1024 100 (gsInitList180 597)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 597) (b := 130) (epsP := 1024) (s_sub_b := 467) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 101786547) (bp := 102575590) (p := 789043) (q := 1000000)
    (D := 1000000000) (A := 319501340810) (B := 17) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 597 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 428) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 597 170 44000 4 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 427) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 597 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 426) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 597 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 425) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 597 172 44000 6 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 425) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 597 172 44000 20 c171_out = c172_out := by
  have ha0 : runPrimalTours 597 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 597 172 44000 20 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 597 172 44000 t c171_out) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 597 172 44000 14 6 c171_out).trans
        ((congrArg (runPrimalTours 597 172 44000 6) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 597 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 597 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 177773615 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 597 W14_D_FIN W14_EPS_172 (runCone 597 w14OuterCone c172_out) = 177773615 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 177773615 D24 (1999502 * 1999502) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 597 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 597 597 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 597 597 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 597, (gsSchedUQ24_180 597 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 597 w14OuterStages = (runPrimalTours 597 172 W14_EPS_172 20 (runPrimalTours 597 171 W14_EPS_172 2 (runPrimalTours 597 170 W14_EPS_172 4 (runPrimalTours 597 169 W14_EPS_172 3 (runPrimalTours 597 130 W14_EPS_PRE 100 (gsInitList180 597)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 597 w14OuterStages = (runPrimalTours 597 172 44000 20 (runPrimalTours 597 171 44000 2 (runPrimalTours 597 170 44000 4 (runPrimalTours 597 169 44000 3 (runPrimalTours 597 130 1024 100 (gsInitList180 597)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 597, (runPrimalTours 597 169 44000 3 (runPrimalTours 597 130 1024 100 (gsInitList180 597))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 597, (runPrimalTours 597 170 44000 4 (runPrimalTours 597 169 44000 3 (runPrimalTours 597 130 1024 100 (gsInitList180 597)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h1 r hr
  have h3 : ∀ r ≤ 597, (runPrimalTours 597 171 44000 2 (runPrimalTours 597 170 44000 4 (runPrimalTours 597 169 44000 3 (runPrimalTours 597 130 1024 100 (gsInitList180 597))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 597 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 597) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 597) (le_refl 597)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 597) (le_refl 597)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 177773615 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 597 W14_D_FIN W14_EPS_172
            (runCone 597 w14OuterCone (gsSchedUQ24_180 597 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 597 W14_D_FIN W14_EPS_172 (runCone 597 w14OuterCone c172_out) := hmono_n
      _ = 177773615 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((177773615 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1999502 * 1999502 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
