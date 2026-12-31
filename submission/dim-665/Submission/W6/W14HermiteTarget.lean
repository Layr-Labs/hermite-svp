import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 665` Hermite Multiplier (`gamma = 3628255 / 10000 = 362.825500`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 169x5 -> 170x4 -> 171x4 -> 172x15` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `197766945` (`gamma_exact = 362.822688 <= 362.825500`).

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
def W14_GAMMA_NUM : Nat := 3628255
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 169 5 W14_EPS_172
  , .primal 170 4 W14_EPS_172
  , .primal 171 4 W14_EPS_172
  , .primal 172 15 W14_EPS_172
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
[0, 1677189632, 3349327488, 5016413568, 6678447872, 8335430400, 9987361152, 11634240128, 13276067328, 14912842752,
  16544566400, 18171238272, 19792858368, 21409426688, 23020943232, 24627408000, 26228820992, 27825182208, 29416491648, 31002749312,
  32583955200, 34160109312, 35731211648, 37297262208, 38858260992, 40414208000, 41965103232, 43510946688, 45051738368, 46587478272,
  48118166400, 49643802752, 51164387328, 52679920128, 54190401152, 55695830400, 57196207872, 58691533568, 60181807488, 61667029632,
  63147200000, 64622318592, 66092385408, 67557400448, 69017363712, 70472275200, 71922134912, 73366942848, 74806699008, 76241403392,
  77671056000, 79095656832, 80515205888, 81929703168, 83339148672, 84743542400, 86142884352, 87537174528, 88926412928, 90310599552,
  91689734400, 93063817472, 94432848768, 95796828288, 97155756032, 98509632000, 99858456192, 101202228608, 102540949248, 103874618112,
  105203235200, 106526800512, 107845314048, 109158775808, 110467185792, 111770544000, 113068850432, 114362105088, 115650307968, 116933459072,
  118211558400, 119484605952, 120752601728, 122015545728, 123273437952, 124526278400, 125774067072, 127016803968, 128254489088, 129487122432,
  130714704000, 131937233792, 133154711808, 134367138048, 135574512512, 136776835200, 137974106112, 139166325248, 140353492608, 141535608192,
  142712672000, 143884684032, 145051644288, 146213552768, 147370409472, 148522214400, 149668967552, 150810668928, 151947318528, 153078916352,
  154205462400, 155326956672, 156443399168, 157554789888, 158661128832, 159762416000, 160858651392, 161949835008, 163035966848, 164117046912,
  165193075200, 166264051712, 167329976448, 168390849408, 169446670592, 170497440000, 171543157632, 172583823488, 173619437568, 174649999872,
  175675510400, 176695969152, 177711376128, 178721731328, 179727034752, 180727286400, 181722486272, 182712634368, 183697730688, 184677775232,
  185652768000, 186622708992, 187587598208, 188547435648, 189502221312, 190451955200, 191396637312, 192336267648, 193270846208, 194200372992,
  195124848000, 196044271232, 196958642688, 197867962368, 198772230272, 199671446400, 200565610752, 201454723328, 202338784128, 203217793152,
  204091750400, 204960655872, 205824509568, 206683311488, 207537061632, 208385760000, 209229406592, 210068001408, 210901544448, 211730035712,
  212553475200, 213371862912, 214185198848, 214993483008, 215796715392, 216594896000, 217388024832, 218176101888, 218959127168, 219737100672,
  220510022400, 221277892352, 222040710528, 222798476928, 223551191552, 224298854400, 225041465472, 225779024768, 226511532288, 227238988032,
  227961392000, 228678744192, 229391044608, 230098293248, 230800490112, 231497635200, 232189728512, 232876770048, 233558759808, 234235697792,
  234907584000, 235574418432, 236236201088, 236892931968, 237544611072, 238191238400, 238832813952, 239469337728, 240100809728, 240727229952,
  241348598400, 241964915072, 242576179968, 243182393088, 243783554432, 244379664000, 244970721792, 245556727808, 246137682048, 246713584512,
  247284435200, 247850234112, 248410981248, 248966676608, 249517320192, 250062912000, 250603452032, 251138940288, 251669376768, 252194761472,
  252715094400, 253230375552, 253740604928, 254245782528, 254745908352, 255240982400, 255731004672, 256215975168, 256695893888, 257170760832,
  257640576000, 258105339392, 258565051008, 259019710848, 259469318912, 259913875200, 260353379712, 260787832448, 261217233408, 261641582592,
  262060880000, 262475125632, 262884319488, 263288461568, 263687551872, 264081590400, 264470577152, 264854512128, 265233395328, 265607226752,
  265976006400, 266339734272, 266698410368, 267052034688, 267400607232, 267744128000, 268082596992, 268416014208, 268744379648, 269067693312,
  269385955200, 269699165312, 270007323648, 270310430208, 270608484992, 270901488000, 271189439232, 271472338688, 271750186368, 272022982272,
  272290726400, 272553418752, 272811059328, 273063648128, 273311185152, 273553670400, 273791103872, 274023485568, 274250815488, 274473093632,
  274690320000, 274902494592, 275109617408, 275311688448, 275508707712, 275700675200, 275887590912, 276069454848, 276246267008, 276418027392,
  276584736000, 276746392832, 276902997888, 277054551168, 277201052672, 277342502400, 277478900352, 277610246528, 277736540928, 277857783552,
  277973974400, 278085113472, 278191200768, 278292236288, 278388220032, 278479152000, 278565032192, 278645860608, 278721637248, 278792362112,
  278858035200, 278918656512, 278974226048, 279024743808, 279070209792, 279110624000, 279145986432, 279176297088, 279201555968, 279221763072,
  279236918400, 279247021952, 279252073728, 279252073728, 279247021952, 279236918400, 279221763072, 279201555968, 279176297088, 279145986432,
  279110624000, 279070209792, 279024743808, 278974226048, 278918656512, 278858035200, 278792362112, 278721637248, 278645860608, 278565032192,
  278479152000, 278388220032, 278292236288, 278191200768, 278085113472, 277973974400, 277857783552, 277736540928, 277610246528, 277478900352,
  277342502400, 277201052672, 277054551168, 276902997888, 276746392832, 276584736000, 276418027392, 276246267008, 276069454848, 275887590912,
  275700675200, 275508707712, 275311688448, 275109617408, 274902494592, 274690320000, 274473093632, 274250815488, 274023485568, 273791103872,
  273553670400, 273311185152, 273063648128, 272811059328, 272553418752, 272290726400, 272022982272, 271750186368, 271472338688, 271189439232,
  270901488000, 270608484992, 270310430208, 270007323648, 269699165312, 269385955200, 269067693312, 268744379648, 268416014208, 268082596992,
  267744128000, 267400607232, 267052034688, 266698410368, 266339734272, 265976006400, 265607226752, 265233395328, 264854512128, 264470577152,
  264081590400, 263687551872, 263288461568, 262884319488, 262475125632, 262060880000, 261641582592, 261217233408, 260787832448, 260353379712,
  259913875200, 259469318912, 259019710848, 258565051008, 258105339392, 257640576000, 257170760832, 256695893888, 256215975168, 255731004672,
  255240982400, 254745908352, 254245782528, 253740604928, 253230375552, 252715094400, 252194761472, 251669376768, 251138940288, 250603452032,
  250062912000, 249517320192, 248966676608, 248410981248, 247850234112, 247284435200, 246713584512, 246137682048, 245556727808, 244970721792,
  244379664000, 243783554432, 243182393088, 242576179968, 241964915072, 241348598400, 240727229952, 240100809728, 239469337728, 238832813952,
  238191238400, 237544611072, 236892931968, 236236201088, 235574418432, 234907584000, 234235697792, 233558759808, 232876770048, 232189728512,
  231497635200, 230800490112, 230098293248, 229391044608, 228678744192, 227961392000, 227238988032, 226511532288, 225779024768, 225041465472,
  224298854400, 223551191552, 222798476928, 222040710528, 221277892352, 220510022400, 219737100672, 218959127168, 218176101888, 217388024832,
  216594896000, 215796715392, 214993483008, 214185198848, 213371862912, 212553475200, 211730035712, 210901544448, 210068001408, 209229406592,
  208385760000, 207537061632, 206683311488, 205824509568, 204960655872, 204091750400, 203217793152, 202338784128, 201454723328, 200565610752,
  199671446400, 198772230272, 197867962368, 196958642688, 196044271232, 195124848000, 194200372992, 193270846208, 192336267648, 191396637312,
  190451955200, 189502221312, 188547435648, 187587598208, 186622708992, 185652768000, 184677775232, 183697730688, 182712634368, 181722486272,
  180727286400, 179727034752, 178721731328, 177711376128, 176695969152, 175675510400, 174649999872, 173619437568, 172583823488, 171543157632,
  170497440000, 169446670592, 168390849408, 167329976448, 166264051712, 165193075200, 164117046912, 163035966848, 161949835008, 160858651392,
  159762416000, 158661128832, 157554789888, 156443399168, 155326956672, 154205462400, 153078916352, 151947318528, 150810668928, 149668967552,
  148522214400, 147370409472, 146213552768, 145051644288, 143884684032, 142712672000, 141535608192, 140353492608, 139166325248, 137974106112,
  136776835200, 135574512512, 134367138048, 133154711808, 131937233792, 130714704000, 129487122432, 128254489088, 127016803968, 125774067072,
  124526278400, 123273437952, 122015545728, 120752601728, 119484605952, 118211558400, 116933459072, 115650307968, 114362105088, 113068850432,
  111770544000, 110467185792, 109158775808, 107845314048, 106526800512, 105203235200, 103874618112, 102540949248, 101202228608, 99858456192,
  98509632000, 97155756032, 95796828288, 94432848768, 93063817472, 91689734400, 90310599552, 88926412928, 87537174528, 86142884352,
  84743542400, 83339148672, 81929703168, 80515205888, 79095656832, 77671056000, 76241403392, 74806699008, 73366942848, 71922134912,
  70472275200, 69017363712, 67557400448, 66092385408, 64622318592, 63147200000, 61667029632, 60181807488, 58691533568, 57196207872,
  55695830400, 54190401152, 52679920128, 51164387328, 49643802752, 48118166400, 46587478272, 45051738368, 43510946688, 41965103232,
  40414208000, 38858260992, 37297262208, 35731211648, 34160109312, 32583955200, 31002749312, 29416491648, 27825182208, 26228820992,
  24627408000, 23020943232, 21409426688, 19792858368, 18171238272, 16544566400, 14912842752, 13276067328, 11634240128, 9987361152,
  8335430400, 6678447872, 5016413568, 3349327488, 1677189632, 0]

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
[0, 239733339, 478747181, 717041527, 954616379, 1191471738, 1427607606, 1663023984, 1897720874, 2131698278,
  2364956197, 2597494632, 2829313585, 3060413058, 3290793052, 3520453568, 3749394608, 3977616173, 4205118264, 4431900882,
  4657964029, 4883307705, 5107931911, 5331836648, 5555021916, 5777487715, 5999234046, 6220260909, 6440568304, 6660156230,
  6879024687, 7097173674, 7314603191, 7531313237, 7747303810, 7962574909, 8177126533, 8390958680, 8604071349, 8816464538,
  9028138244, 9239092466, 9449327201, 9658842446, 9867638200, 10075714459, 10283071221, 10489708483, 10695626241, 10900824493,
  11105303236, 11309062467, 11512102182, 11714422379, 11916023053, 12116904202, 12317065823, 12516507912, 12715230465, 12913233480,
  13110516953, 13307080882, 13502925263, 13698050093, 13892455369, 14086141088, 14279107247, 14471353844, 14662880876, 14853688341,
  15043776236, 15233144559, 15421793309, 15609722483, 15796932080, 15983422099, 16169192538, 16354243396, 16538574673, 16722186368,
  16905078480, 17087251010, 17268703958, 17449437324, 17629451108, 17808745312, 17987319937, 18165174984, 18342310455, 18518726352,
  18694422677, 18869399433, 19043656622, 19217194248, 19390012314, 19562110824, 19733489782, 19904149192, 20074089058, 20243309385,
  20411810179, 20579591444, 20746653186, 20912995411, 21078618125, 21243521334, 21407705045, 21571169264, 21733913999, 21895939256,
  22057245043, 22217831367, 22377698236, 22536845657, 22695273638, 22852982187, 23009971313, 23166241023, 23321791325, 23476622227,
  23630733738, 23784125865, 23936798617, 24088752001, 24239986025, 24390500697, 24540296024, 24689372013, 24837728671, 24985366005,
  25132284021, 25278482724, 25423962120, 25568722214, 25712763011, 25856084514, 25998686726, 26140569650, 26281733287, 26422177638,
  26561902703, 26700908481, 26839194970, 26976762167, 27113610068, 27249738666, 27385147955, 27519837926, 27653808568, 27787059870,
  27919591818, 28051404396, 28182497589, 28312871379, 28442525747, 28571460674, 28699676139, 28827172122, 28953948601, 29080005554,
  29205342959, 29329960794, 29453859036, 29577037663, 29699496652, 29821235982, 29942255630, 30062555575, 30182135795, 30300996270,
  30419136980, 30536557906, 30653259029, 30769240332, 30884501797, 30999043408, 31112865151, 31225967011, 31338348975, 31450011032,
  31560953170, 31671175381, 31780677656, 31889459988, 31997522371, 32104864801, 32211487274, 32317389789, 32422572346, 32527034946,
  32630777591, 32733800286, 32836103036, 32937685848, 33038548731, 33138691695, 33238114752, 33336817915, 33434801198, 33532064618,
  33628608192, 33724431940, 33819535882, 33913920039, 34007584435, 34100529095, 34192754045, 34284259311, 34375044922, 34465110907,
  34554457297, 34643084123, 34730991418, 34818179216, 34904647551, 34990396458, 35075425974, 35159736135, 35243326979, 35326198543,
  35408350867, 35489783989, 35570497949, 35650492787, 35729768542, 35808325254, 35886162963, 35963281709, 36039681532, 36115362471,
  36190324564, 36264567851, 36338092369, 36410898155, 36482985245, 36554353675, 36625003479, 36694934689, 36764147337, 36832641453,
  36900417066, 36967474202, 37033812885, 37099433138, 37164334981, 37228518432, 37291983506, 37354730215, 37416758568, 37478068571,
  37538660227, 37598533535, 37657688490, 37716125083, 37773843300, 37830843124, 37887124532, 37942687496, 37997531984, 38051657956,
  38105065368, 38157754168, 38209724299, 38260975696, 38311508287, 38361321992, 38410416723, 38458792382, 38506448863, 38553386051,
  38599603819, 38645102030, 38689880534, 38733939171, 38777277766, 38819896130, 38861794059, 38902971333, 38943427714, 38983162981,
  39022176932, 39060469383, 39098040166, 39134889127, 39171016130, 39206421060, 39241103811, 39275064292, 39308302427, 39340818153,
  39372611423, 39403682201, 39434030464, 39463656203, 39492559420, 39520740129, 39548198354, 39574934132, 39600947509, 39626238542,
  39650807298, 39674653852, 39697778289, 39720180703, 39741861196, 39762819878, 39783056867, 39802572287, 39821366270, 39839438954,
  39856790484, 39873421010, 39889330689, 39904519681, 39918988152, 39932736272, 39945764215, 39958072159, 39969660286, 39980528786,
  39990677860, 40000107712, 40008818547, 40016810570, 40024083986, 40030639003, 40036475826, 40041594661, 40045995717, 40049679201,
  40052645320, 40054894278, 40056426275, 40057241509, 40057340174, 40056722462, 40055388560, 40053338652, 40050572915, 40047091523,
  40042894644, 40037982439, 40032355066, 40026012674, 40018955409, 40011183410, 40002696808, 39993495726, 39983580277, 39972950566,
  39961606687, 39949548726, 39936776757, 39923290843, 39909091035, 39894177373, 39878549885, 39862208585, 39845153474, 39827384540,
  39808901757, 39789705083, 39769794459, 39749169812, 39727831050, 39705778064, 39683010727, 39659528893, 39635332396, 39610421051,
  39584794650, 39558452964, 39531395741, 39503622706, 39475133559, 39445927974, 39416005600, 39385366056, 39354008934, 39321933797,
  39289140176, 39255627572, 39221395450, 39186443241, 39150770339, 39114376099, 39077259837, 39039420825, 39000858293, 38961571423,
  38921559350, 38880821158, 38839355875, 38797162473, 38754239862, 38710586889, 38666202331, 38621084892, 38575233198, 38528645790,
  38481321117, 38433257527, 38384453259, 38334906432, 38284615028, 38233576879, 38181789640, 38129250756, 38075962351, 38021926592,
  37967145527, 37911621042, 37855355070, 37798349507, 37740606932, 37682128564, 37622916229, 37562971716, 37502296777, 37440893127,
  37378762443, 37315906365, 37252326496, 37188024356, 37123001473, 37057259337, 36990799400, 36923623077, 36855731745, 36787126695,
  36717809227, 36647780605, 36577042052, 36505594754, 36433439808, 36360578322, 36287011365, 36212739967, 36137765119, 36062087770,
  35985708832, 35908629174, 35830849574, 35752370821, 35673193664, 35593318810, 35512746925, 35431478632, 35349515189, 35266858369,
  35183508536, 35099466127, 35014731417, 34929304639, 34843186098, 34756375935, 34668874245, 34580681808, 34491798620, 34402224629,
  34311959736, 34221003791, 34129356597, 34037017907, 33943987553, 33850265185, 33755850400, 33660742741, 33564941836, 33468447120,
  33371257970, 33273373851, 33174794026, 33075518141, 32975545484, 32874875132, 32773506100, 32671437338, 32568667732, 32465196261,
  32361021676, 32256142656, 32150557812, 32044265679, 31937264892, 31829553835, 31721130812, 31611994048, 31502141947, 31391572702,
  31280284018, 31168273927, 31055540275, 30942080638, 30827892810, 30712974138, 30597322263, 30480934272, 30363807437, 30245938829,
  30127325383, 30007963933, 29887851152, 29766983543, 29645357490, 29522969223, 29399814812, 29275890175, 29151191014, 29025713032,
  28899451539, 28772401637, 28644558207, 28515915895, 28386469094, 28256211935, 28125138258, 27993241601, 27860515173, 27726951916,
  27592544274, 27457284273, 27321163484, 27184172979, 27046303277, 26907544290, 26767885250, 26627314659, 26485820099, 26343388164,
  26200004303, 26055652619, 25910315626, 25763973883, 25616605546, 25468185704, 25318684661, 25168707969, 25018263551, 24867338028,
  24715912416, 24563994656, 24411581867, 24258764745, 24105368990, 23951474887, 23797079424, 23642179549, 23486772167, 23330854139,
  23174422284, 23017473375, 22859998237, 22701999458, 22543473670, 22384417455, 22224827346, 22064699824, 21904025126, 21742805825,
  21581038240, 21418718645, 21255843232, 21092401678, 20928396544, 20763823865, 20598679585, 20432959596, 20266659723, 20099775722,
  19932303278, 19764231076, 19595561589, 19426290279, 19256412527, 19085923634, 18914818817, 18743180983, 18571078510, 18398330060,
  18224945245, 18050903786, 17876200183, 17700844223, 17524814818, 17348106174, 17170807408, 16992817328, 16814129753, 16634738407,
  16454636853, 16273818534, 16092276774, 15910021870, 15727029660, 15543293021, 15358804638, 15173575066, 14987578625, 14800807524,
  14613272472, 14424946531, 14235878894, 14046022702, 13855349699, 13663850880, 13471516967, 13278338464, 13084326481, 12889450107,
  12693699061, 12497062801, 12299530448, 12101113312, 11901777380, 11701510796, 11500301371, 11298170846, 11095090072, 10890993666,
  10685922177, 10479849131, 10272737414, 10064612885, 9855415384, 9645180335, 9433833343, 9221395609, 9007838341, 8793140716,
  8577286825, 8360252394, 8142011945, 7922546582, 7701832670, 7479845709, 7256561975, 7031949157, 6806003219, 6578668830,
  6349914161, 6119705654, 5888007575, 5654781729, 5419988336, 5183583842, 4945522820, 4705755933, 4464241733, 4220908358,
  3975694008, 3728531655, 3479347778, 3228061687, 2974584956, 2718819024, 2460658331, 2199971782, 1936618413, 1670436120,
  1401235318, 1128793487, 852838965, 573039975, 288976050, 0]

private def eVec130 : List Nat :=
[0, 6396504, 12780286, 19151222, 25509191, 31854071, 38185739, 44504077, 50808963, 57100278,
  63377903, 69641720, 75891610, 82127456, 88349142, 94556551, 100749567, 106928075, 113091961, 119241110,
  125375410, 131494747, 137599008, 143688083, 149761859, 155820227, 161863076, 167890296, 173901779, 179897417,
  185877101, 191840724, 197788180, 203719363, 209634167, 215532488, 221414221, 227279262, 233127508, 238958857,
  244773207, 250570457, 256350505, 262113252, 267858598, 273586444, 279296691, 284989243, 290664001, 296320870,
  301959753, 307580555, 313183181, 318767537, 324333530, 329881066, 335410054, 340920401, 346412017, 351884811,
  357338694, 362773575, 368189367, 373585981, 378963331, 384321328, 389659888, 394978925, 400278354, 405558090,
  410818051, 416058152, 421278312, 426478449, 431658482, 436818330, 441957914, 447077153, 452175971, 457254289,
  462312029, 467349114, 472365470, 477361019, 482335689, 487289403, 492222090, 497133676, 502024089, 506893256,
  511741109, 516567575, 521372585, 526156071, 530917964, 535658196, 540376700, 545073409, 549748259, 554401183,
  559032116, 563640996, 568227759, 572792342, 577334683, 581854721, 586352395, 590827645, 595280412, 599710636,
  604118260, 608503226, 612865477, 617204957, 621521611, 625815383, 630086219, 634334065, 638558868, 642760576,
  646939137, 651094500, 655226614, 659335429, 663420897, 667482968, 671521594, 675536728, 679528323, 683496334,
  687440713, 691361418, 695258403, 699131625, 702981040, 706806606, 710608283, 714386027, 718139799, 721869559,
  725575268, 729256887, 732914377, 736547702, 740156824, 743741707, 747302315, 750838614, 754350570, 757838147,
  761301313, 764740036, 768154282, 771544022, 774909224, 778249858, 781565895, 784857304, 788124060, 791366133,
  794583496, 797776124, 800943990, 804087070, 807205338, 810298772, 813367347, 816411042, 819429834, 822423702,
  825392625, 828336584, 831255559, 834149532, 837018483, 839862396, 842681255, 845475042, 848243742, 850987341,
  853705824, 856399178, 859067389, 861710446, 864328336, 866921049, 869488573, 872030901, 874548021, 877039926,
  879506608, 881948060, 884364274, 886755245, 889120967, 891461436, 893776648, 896066599, 898331285, 900570705,
  902784857, 904973740, 907137353, 909275697, 911388772, 913476579, 915539121, 917576400, 919588418, 921575181,
  923536691, 925472954, 927383975, 929269760, 931130316, 932965650, 934775769, 936560683, 938320399, 940054927,
  941764278, 943448461, 945107488, 946741370, 948350120, 949933750, 951492273, 953025704, 954534056, 956017345,
  957475586, 958908794, 960316986, 961700180, 963058392, 964391640, 965699943, 966983320, 968241791, 969475374,
  970684091, 971867963, 973027011, 974161256, 975270722, 976355431, 977415406, 978450671, 979461251, 980447170,
  981408453, 982345126, 983257215, 984144746, 985007747, 985846244, 986660266, 987449840, 988214996, 988955762,
  989672169, 990364245, 991032021, 991675529, 992294798, 992889861, 993460750, 994007496, 994530133, 995028694,
  995503212, 995953721, 996380255, 996782849, 997161537, 997516356, 997847341, 998154528, 998437953, 998697653,
  998933667, 999146034, 999334793, 999499984, 999641650, 999759831, 999854571, 999925914, 999973903, 999998583,
  1000000000, 999978200, 999933231, 999865140, 999773974, 999659784, 999522618, 999362526, 999179560, 998973770,
  998745209, 998493928, 998219980, 997923420, 997604300, 997262676, 996898602, 996512134, 996103328, 995672240,
  995218927, 994743446, 994245855, 993726212, 993184576, 992621006, 992035560, 991428300, 990799284, 990148573,
  989476229, 988782312, 988066884, 987330007, 986571743, 985792154, 984991304, 984169254, 983326070, 982461814,
  981576550, 980670343, 979743256, 978795355, 977826705, 976837370, 975827417, 974796910, 973745916, 972674501,
  971582730, 970470670, 969338388, 968185951, 967013426, 965820879, 964608377, 963375989, 962123782, 960851824,
  959560182, 958248924, 956918118, 955567833, 954198137, 952809098, 951400785, 949973266, 948526610, 947060885,
  945576161, 944072507, 942549991, 941008682, 939448649, 937869962, 936272690, 934656902, 933022666, 931370054,
  929699132, 928009972, 926302642, 924577212, 922833751, 921072328, 919293012, 917495874, 915680982, 913848406,
  911998215, 910130478, 908245265, 906342645, 904422687, 902485460, 900531033, 898559476, 896570857, 894565246,
  892542711, 890503322, 888447147, 886374254, 884284714, 882178594, 880055962, 877916888, 875761440, 873589686,
  871401694, 869197533, 866977271, 864740975, 862488714, 860220555, 857936566, 855636815, 853321423, 850990510,
  848644196, 846282598, 843905836, 841514024, 839107280, 836685718, 834249451, 831798594, 829333258, 826853555,
  824359594, 821851487, 819329341, 816793265, 814243365, 811679749, 809102522, 806511787, 803907650, 801290214,
  798659580, 796015850, 793359125, 790689505, 788007089, 785311975, 782604262, 779884046, 777151423, 774406488,
  771649338, 768880064, 766098761, 763305521, 760500437, 757683598, 754855096, 752015020, 749163459, 746300502,
  743426236, 740540749, 737644126, 734736453, 731817815, 728888297, 725947983, 722996954, 720035295, 717063086,
  714080408, 711087343, 708083970, 705070368, 702046617, 699012793, 695968975, 692915240, 689851663, 686778321,
  683695289, 680602640, 677500450, 674388791, 671267737, 668137359, 664997730, 661848920, 658691000, 655524041,
  652348111, 649163280, 645969616, 642767188, 639556062, 636336305, 633107985, 629871166, 626625914, 623372294,
  620110371, 616840208, 613561868, 610275415, 606980911, 603678418, 600367997, 597049709, 593723615, 590389775,
  587048249, 583699095, 580342372, 576978139, 573606453, 570227371, 566840951, 563447249, 560046321, 556638222,
  553223008, 549800734, 546371453, 542935220, 539492087, 536042109, 532585338, 529121826, 525651625, 522174786,
  518691360, 515201399, 511704952, 508202069, 504692800, 501177194, 497655300, 494127166, 490592839, 487052369,
  483505801, 479953183, 476394561, 472829982, 469259491, 465683134, 462100957, 458518780, 454936603, 451354426,
  447772249, 444190072, 440607894, 437025716, 433443538, 429861360, 426279182, 422697004, 419114826, 415532648,
  411950470, 408368292, 404786114, 401203936, 397621758, 394039580, 390457402, 386875224, 383293046, 379710868,
  376128690, 372546512, 368964334, 365382156, 361799978, 358217800, 354635622, 351053444, 347471266, 343889088,
  340306910, 336724732, 333142554, 329560376, 325978198, 322396020, 318813842, 315231664, 311649486, 308067308,
  304485130, 300902952, 297320774, 293738596, 290156418, 286574240, 282992062, 279409884, 275827706, 272245528,
  268663350, 265081172, 261498994, 257916816, 254334638, 250752460, 247170282, 243588104, 240005926, 236423748,
  232841570, 229259392, 225677214, 222095036, 218512858, 214930680, 211348502, 207766324, 204184146, 200601968,
  197019790, 193437612, 189855434, 186273256, 182691078, 179108900, 175526722, 171944544, 168362366, 164780188,
  161198010, 157615832, 154033654, 150451476, 146869298, 143287120, 139704942, 136122764, 132540586, 128958408,
  125376230, 121794052, 118211874, 114629696, 111047518, 107465340, 103883162, 100300984, 96718806, 93136628,
  89554450, 85972272, 82390094, 78807916, 75225738, 71643560, 68061382, 64479204, 60897026, 57314848,
  53732670, 50150492, 46568314, 42986136, 39403958, 35821780, 32239602, 28657424, 25075246, 21493068,
  17910890, 14328712, 10746534, 7164356, 3582178, 0]

private def u130 : List Nat :=
[0, 239733340, 478747182, 717041528, 954616381, 1191471740, 1427607608, 1663023987, 1897720877, 2131698281,
  2364956200, 2597494636, 2829313589, 3060413062, 3290793057, 3520453573, 3749394613, 3977616179, 4205118270, 4431900888,
  4657964035, 4883307712, 5107931918, 5331836655, 5555021924, 5777487723, 5999234054, 6220260917, 6440568313, 6660156239,
  6879024696, 7097173684, 7314603201, 7531313247, 7747303820, 7962574920, 8177126544, 8390958691, 8604071360, 8816464550,
  9028138256, 9239092478, 9449327214, 9658842459, 9867638213, 10075714472, 10283071235, 10489708497, 10695626255, 10900824507,
  11105303251, 11309062482, 11512102197, 11714422394, 11916023069, 12116904218, 12317065839, 12516507929, 12715230482, 12913233497,
  13110516970, 13307080900, 13502925281, 13698050111, 13892455387, 14086141107, 14279107266, 14471353863, 14662880895, 14853688361,
  15043776256, 15233144579, 15421793329, 15609722504, 15796932101, 15983422120, 16169192559, 16354243418, 16538574695, 16722186390,
  16905078502, 17087251032, 17268703981, 17449437347, 17629451131, 17808745335, 17987319961, 18165175008, 18342310479, 18518726376,
  18694422702, 18869399458, 19043656647, 19217194273, 19390012339, 19562110850, 19733489808, 19904149218, 20074089084, 20243309412,
  20411810206, 20579591471, 20746653213, 20912995438, 21078618153, 21243521362, 21407705073, 21571169292, 21733914027, 21895939285,
  22057245072, 22217831396, 22377698265, 22536845687, 22695273668, 22852982217, 23009971343, 23166241053, 23321791356, 23476622258,
  23630733769, 23784125896, 23936798648, 24088752032, 24239986057, 24390500729, 24540296056, 24689372045, 24837728703, 24985366038,
  25132284054, 25278482757, 25423962153, 25568722247, 25712763045, 25856084548, 25998686760, 26140569684, 26281733321, 26422177672,
  26561902738, 26700908516, 26839195005, 26976762202, 27113610103, 27249738701, 27385147991, 27519837962, 27653808604, 27787059906,
  27919591854, 28051404432, 28182497626, 28312871416, 28442525784, 28571460711, 28699676176, 28827172159, 28953948639, 29080005592,
  29205342997, 29329960832, 29453859074, 29577037701, 29699496690, 29821236021, 29942255669, 30062555614, 30182135834, 30300996309,
  30419137019, 30536557945, 30653259069, 30769240372, 30884501837, 30999043448, 31112865191, 31225967051, 31338349015, 31450011072,
  31560953211, 31671175422, 31780677697, 31889460029, 31997522412, 32104864842, 32211487315, 32317389830, 32422572388, 32527034988,
  32630777633, 32733800328, 32836103078, 32937685890, 33038548773, 33138691737, 33238114795, 33336817958, 33434801241, 33532064661,
  33628608235, 33724431983, 33819535925, 33913920082, 34007584478, 34100529138, 34192754089, 34284259355, 34375044966, 34465110951,
  34554457341, 34643084167, 34730991462, 34818179260, 34904647595, 34990396502, 35075426018, 35159736180, 35243327024, 35326198588,
  35408350912, 35489784034, 35570497994, 35650492832, 35729768587, 35808325299, 35886163008, 35963281754, 36039681577, 36115362516,
  36190324610, 36264567897, 36338092415, 36410898201, 36482985291, 36554353721, 36625003525, 36694934735, 36764147383, 36832641499,
  36900417112, 36967474248, 37033812931, 37099433184, 37164335027, 37228518478, 37291983552, 37354730261, 37416758615, 37478068618,
  37538660274, 37598533582, 37657688537, 37716125130, 37773843347, 37830843171, 37887124579, 37942687543, 37997532031, 38051658003,
  38105065415, 38157754215, 38209724346, 38260975743, 38311508334, 38361322039, 38410416770, 38458792429, 38506448910, 38553386098,
  38599603866, 38645102077, 38689880581, 38733939218, 38777277813, 38819896177, 38861794106, 38902971380, 38943427761, 38983163028,
  39022176979, 39060469430, 39098040213, 39134889174, 39171016177, 39206421107, 39241103858, 39275064339, 39308302474, 39340818200,
  39372611470, 39403682248, 39434030511, 39463656250, 39492559467, 39520740176, 39548198401, 39574934179, 39600947556, 39626238589,
  39650807345, 39674653899, 39697778336, 39720180750, 39741861243, 39762819925, 39783056914, 39802572334, 39821366317, 39839439001,
  39856790531, 39873421057, 39889330736, 39904519728, 39918988199, 39932736319, 39945764262, 39958072206, 39969660333, 39980528833,
  39990677907, 40000107759, 40008818594, 40016810617, 40024084033, 40030639050, 40036475873, 40041594708, 40045995764, 40049679248,
  40052645367, 40054894325, 40056426322, 40057241556, 40057340220, 40056722508, 40055388606, 40053338698, 40050572961, 40047091569,
  40042894690, 40037982485, 40032355112, 40026012720, 40018955455, 40011183456, 40002696854, 39993495772, 39983580323, 39972950612,
  39961606733, 39949548772, 39936776802, 39923290888, 39909091080, 39894177418, 39878549930, 39862208630, 39845153519, 39827384585,
  39808901802, 39789705128, 39769794504, 39749169857, 39727831095, 39705778109, 39683010772, 39659528937, 39635332440, 39610421095,
  39584794694, 39558453008, 39531395785, 39503622750, 39475133603, 39445928018, 39416005644, 39385366100, 39354008978, 39321933840,
  39289140219, 39255627615, 39221395493, 39186443284, 39150770382, 39114376142, 39077259880, 39039420868, 39000858336, 38961571466,
  38921559392, 38880821200, 38839355917, 38797162515, 38754239904, 38710586931, 38666202373, 38621084934, 38575233240, 38528645832,
  38481321158, 38433257568, 38384453300, 38334906473, 38284615069, 38233576920, 38181789681, 38129250797, 38075962392, 38021926632,
  37967145567, 37911621082, 37855355110, 37798349547, 37740606972, 37682128604, 37622916269, 37562971756, 37502296816, 37440893166,
  37378762482, 37315906404, 37252326535, 37188024395, 37123001512, 37057259376, 36990799439, 36923623115, 36855731783, 36787126733,
  36717809265, 36647780643, 36577042090, 36505594792, 36433439846, 36360578359, 36287011402, 36212740004, 36137765156, 36062087807,
  35985708869, 35908629211, 35830849611, 35752370857, 35673193700, 35593318846, 35512746961, 35431478668, 35349515225, 35266858405,
  35183508571, 35099466162, 35014731452, 34929304674, 34843186133, 34756375970, 34668874280, 34580681842, 34491798654, 34402224663,
  34311959770, 34221003825, 34129356631, 34037017941, 33943987586, 33850265218, 33755850433, 33660742774, 33564941869, 33468447153,
  33371258003, 33273373883, 33174794058, 33075518173, 32975545516, 32874875164, 32773506132, 32671437370, 32568667763, 32465196292,
  32361021707, 32256142687, 32150557843, 32044265710, 31937264923, 31829553865, 31721130842, 31611994078, 31502141977, 31391572732,
  31280284048, 31168273956, 31055540304, 30942080667, 30827892839, 30712974167, 30597322292, 30480934301, 30363807465, 30245938857,
  30127325411, 30007963961, 29887851180, 29766983571, 29645357517, 29522969250, 29399814839, 29275890202, 29151191041, 29025713059,
  28899451566, 28772401663, 28644558233, 28515915921, 28386469120, 28256211961, 28125138284, 27993241626, 27860515198, 27726951941,
  27592544299, 27457284298, 27321163509, 27184173003, 27046303301, 26907544314, 26767885274, 26627314683, 26485820123, 26343388187,
  26200004326, 26055652642, 25910315649, 25763973906, 25616605569, 25468185726, 25318684683, 25168707991, 25018263573, 24867338050,
  24715912438, 24563994677, 24411581888, 24258764766, 24105369011, 23951474908, 23797079445, 23642179569, 23486772187, 23330854159,
  23174422304, 23017473395, 22859998257, 22701999477, 22543473689, 22384417474, 22224827365, 22064699843, 21904025145, 21742805843,
  21581038258, 21418718663, 21255843250, 21092401696, 20928396562, 20763823882, 20598679602, 20432959613, 20266659740, 20099775739,
  19932303294, 19764231092, 19595561605, 19426290295, 19256412543, 19085923650, 18914818832, 18743180998, 18571078525, 18398330075,
  18224945260, 18050903801, 17876200197, 17700844237, 17524814832, 17348106188, 17170807422, 16992817342, 16814129766, 16634738420,
  16454636866, 16273818547, 16092276787, 15910021883, 15727029672, 15543293033, 15358804650, 15173575078, 14987578637, 14800807536,
  14613272483, 14424946542, 14235878905, 14046022713, 13855349710, 13663850891, 13471516977, 13278338474, 13084326491, 12889450117,
  12693699071, 12497062811, 12299530457, 12101113321, 11901777389, 11701510805, 11500301380, 11298170855, 11095090080, 10890993674,
  10685922185, 10479849139, 10272737422, 10064612893, 9855415391, 9645180342, 9433833350, 9221395616, 9007838348, 8793140723,
  8577286831, 8360252400, 8142011951, 7922546588, 7701832676, 7479845715, 7256561980, 7031949162, 6806003224, 6578668835,
  6349914166, 6119705659, 5888007579, 5654781733, 5419988340, 5183583846, 4945522824, 4705755937, 4464241736, 4220908361,
  3975694011, 3728531658, 3479347781, 3228061690, 2974584958, 2718819026, 2460658333, 2199971784, 1936618415, 1670436122,
  1401235319, 1128793488, 852838966, 573039976, 288976051, 0]

private def c169_out : List Nat :=
[0, 210302347, 419980106, 629033088, 837461104, 1045263965, 1252441485, 1458993476, 1664919754, 1870220133,
  2074894430, 2278942461, 2482364045, 2685159002, 2887327152, 3088868316, 3289782317, 3490068980, 3689728129, 3888759592,
  4087163196, 4284938771, 4482086147, 4678605156, 4874495633, 5069757412, 5264390330, 5458394225, 5651768937, 5844514307,
  6036630179, 6228116396, 6418972805, 6609199254, 6798795593, 6987761673, 7176097346, 7363802468, 7550876895, 7737320485,
  7923133098, 8108314596, 8292864842, 8476783702, 8660071043, 8842726734, 9024750645, 9206142650, 9386902622, 9567030438,
  9746525976, 9925389116, 10103619740, 10281217731, 10458182975, 10634515359, 10810214772, 10985281105, 11159714250, 11333514102,
  11506680558, 11679213515, 11851112874, 12022378536, 12193010404, 12363008384, 12532372383, 12701102309, 12869198073, 13036659586,
  13203486763, 13369679519, 13535237771, 13700161438, 13864450440, 14028104700, 14191124141, 14353508688, 14515258269, 14676372811,
  14836852245, 14996696502, 15155905515, 15314479219, 15472417549, 15629720442, 15786387837, 15942419674, 16097815894, 16252576439,
  16406701253, 16560190281, 16713043469, 16865260763, 17016842112, 17167787465, 17318096772, 17467769984, 17616807052, 17765207930,
  17912972571, 18060100930, 18206592961, 18352448621, 18497667865, 18642250651, 18786196935, 18929506676, 19072179832, 19214216362,
  19355616224, 19496379377, 19636505781, 19775995395, 19914848178, 20053064089, 20190643088, 20327585134, 20463890185, 20599558200,
  20734589137, 20868982953, 21002739605, 21135859050, 21268341243, 21400186139, 21531393692, 21661963855, 21791896579, 21921191816,
  22049849514, 22177869622, 22305252086, 22431996851, 22558103859, 22683573053, 22808404371, 22932597751, 23056153128, 23179070434,
  23301349599, 23422990551, 23543993215, 23664357512, 23784083361, 23903170677, 24021619371, 24139429352, 24256600523, 24373132785,
  24489026033, 24604280158, 24718895045, 24832870575, 24946206624, 25058903060, 25170959747, 25282376541, 25393153291, 25503289839,
  25612786018, 25721641653, 25829856578, 25937430642, 26044363706, 26150655642, 26256306332, 26361315668, 26465683550, 26569409889,
  26672494605, 26774937627, 26876738893, 26977898350, 27078415952, 27178291664, 27277525457, 27376117311, 27474067214, 27571375161,
  27668041156, 27764065208, 27859447335, 27954187562, 28048285919, 28141742446, 28234557188, 28326730198, 28418261534, 28509151260,
  28599399447, 28689006171, 28777971514, 28866295562, 28953978409, 29041020151, 29127420891, 29213180737, 29298299800, 29382778197,
  29466616049, 29549813481, 29632370623, 29714287609, 29795564576, 29876201664, 29956199018, 30035556789, 30114275127, 30192354187,
  30269794126, 30346595103, 30422757282, 30498280828, 30573165908, 30647412692, 30721021352, 30793992062, 30866324998, 30938020336,
  31009078256, 31079498938, 31149282563, 31218429313, 31286939371, 31354812922, 31422050150, 31488651240, 31554616377, 31619945747,
  31684639535, 31748697926, 31812121106, 31874909260, 31937062571, 31998581223, 32059465398, 32119715277, 32179331041, 32238312868,
  32296660936, 32354375423, 32411456512, 32467904382, 32523719211, 32578901174, 32633450443, 32687367186, 32740651569, 32793303754,
  32845323902, 32896712170, 32947468711, 32997593675, 33047087205, 33095949441, 33144180518, 33191780566, 33238749710, 33285088070,
  33330795759, 33375872886, 33420319553, 33464135857, 33507321888, 33549877729, 33591803459, 33633099151, 33673764869, 33713800671,
  33753206606, 33791982715, 33830129031, 33867645580, 33904532377, 33940789429, 33976416734, 34011414280, 34045782046, 34079519999,
  34112628098, 34145106290, 34176954512, 34208172689, 34238760734, 34268718548, 34298046019, 34326743022, 34354809420, 34382245062,
  34409049782, 34435223399, 34460765719, 34485676531, 34509955608, 34533602707, 34556617568, 34578999912, 34600749443, 34621865845,
  34642348783, 34662197902, 34681412826, 34699993157, 34717938474, 34735248333, 34751922264, 34767959772, 34783360336, 34798123405,
  34812248401, 34825734713, 34838581701, 34850788689, 34862354966, 34873279783, 34883562353, 34893201846, 34902197387, 34910548055,
  34918252877, 34925310827, 34931720818, 34937481701, 34942592257, 34947051191, 34950857121, 34954008571, 34956503953, 34958341548,
  34959522943, 34960050070, 34959925011, 34959149276, 34957724357, 34955651700, 34952932756, 34949568959, 34945561721, 34940912435,
  34935622449, 34929693117, 34923125774, 34915921735, 34908082295, 34899608703, 34890502161, 34880763906, 34870395210, 34859397215,
  34847771016, 34835517800, 34822638705, 34809134878, 34795007587, 34780257881, 34764886761, 34748895237, 34732284356, 34715055087,
  34697208380, 34678745163, 34659666344, 34639972812, 34619665465, 34598745181, 34577212786, 34555069087, 34532314900, 34508951021,
  34484978288, 34460397455, 34435209160, 34409414082, 34383012881, 34356006748, 34328395838, 34300180777, 34271362172, 34241940608,
  34211916647, 34181290830, 34150063675, 34118235679, 34085807281, 34052778933, 34019151065, 33984924083, 33950098371, 33914674289,
  33878652137, 33842032230, 33804814858, 33767000288, 33728588762, 33689580460, 33649975576, 33609774279, 33568976713, 33527582997,
  33485593226, 33443007467, 33399825762, 33356048086, 33311674428, 33266704751, 33221138991, 33174977055, 33128218824, 33080864670,
  33032915366, 32984370609, 32935230154, 32885493637, 32835160665, 32784230903, 32732703895, 32680579152, 32627856716, 32574536030,
  32520616504, 32466097513, 32410978399, 32355258468, 32298936991, 32242013304, 32184486604, 32126356051, 32067620767, 32008279940,
  31948332612, 31887777784, 31826614526, 31764841755, 31702458684, 31639464255, 31575857248, 31511636398, 31446800390, 31381347863,
  31315277529, 31248587924, 31181277532, 31113344784, 31044788056, 30975605800, 30905796275, 30835357681, 30764288157, 30692585980,
  30620249266, 30547275754, 30473663438, 30399410165, 30324513576, 30248971478, 30172781336, 30095940840, 30018447251, 29940297974,
  29861490257, 29782021242, 29701887992, 29621087446, 29539616408, 29457471590, 29374649583, 29291146853, 29206959746, 29122084439,
  29036517107, 28950253619, 28863289681, 28775620824, 28687242395, 28598149542, 28508337205, 28417800096, 28326532689, 28234529198,
  28141783625, 28048289582, 27954040352, 27859028860, 27763247637, 27666688778, 27569343901, 27471204089, 27372259849, 27272500968,
  27171916454, 27070494417, 26968221909, 26865084734, 26761067160, 26656151563, 26550317893, 26443542009, 26336376584, 26228881457,
  26121083874, 26012889413, 25904296272, 25795298362, 25685898109, 25576093653, 25465883113, 25355264590, 25244231775, 25132787120,
  25020928665, 24908654427, 24795962405, 24682846054, 24569298743, 24455327516, 24340939499, 24226114080, 24110844401, 23995147010,
  23879015015, 23762450954, 23645476518, 23528055931, 23410182049, 23291857364, 23173089303, 23053865661, 22934184008, 22814041876,
  22693436787, 22572366221, 22450832732, 22328833772, 22206361587, 22083413521, 21959992162, 21836094821, 21711729419, 21586882573,
  21461535297, 21335695529, 21209360386, 21082620560, 20955301748, 20827484234, 20699165002, 20570340996, 20441009119, 20311166229,
  20180809141, 20049934626, 19918533505, 19786608362, 19654155826, 19521172477, 19387654843, 19253599401, 19118996386, 18983848366,
  18848151656, 18711902527, 18575097167, 18437725249, 18299789329, 18161285439, 18022209518, 17882557454, 17742325067, 17601508110,
  17460102262, 17318096203, 17175492403, 17032286317, 16888473323, 16744048715, 16599007706, 16453433197, 16307393561, 16160707453,
  16013384481, 15865404359, 15716761581, 15567465928, 15417496306, 15266846915, 15115606865, 14963674957, 14811045003, 14657710720,
  14503665663, 14348903269, 14193416852, 14037216703, 13880278650, 13722595564, 13564160120, 13404982864, 13245038107, 13084318049,
  12922833388, 12760557177, 12597538599, 12433730783, 12269105464, 12103653624, 11937365974, 11770233006, 11602265817, 11433433482,
  11263725707, 11093131938, 10921641279, 10749265027, 10575969152, 10401741782, 10226570712, 10050477666, 9873433475, 9695372738,
  9516335983, 9336296717, 9155217803, 8973125078, 8789958357, 8605753040, 8420434705, 8234024526, 8046493683, 7857821321,
  7667991499, 7476979909, 7284761038, 7091315950, 6896620970, 6700651555, 6503383935, 6304785749, 6104852908, 5903530024,
  5700785207, 5496584833, 5290893096, 5083671724, 4874880852, 4664476832, 4452414136, 4238643312, 4023122788, 3805780561,
  3586554673, 3365377918, 3142176568, 2916869699, 2689368609, 2459574411, 2227381154, 1992657267, 1755261187, 1515030044,
  1271773230, 1025266791, 775236919, 521348253, 263173165, 0]

private def c170_out : List Nat :=
[0, 202392639, 404180748, 605364262, 805943115, 1005917241, 1205286575, 1404051053, 1602210610, 1799765182,
  1996714705, 2193059116, 2388798353, 2583932353, 2778461054, 2972384396, 3165702318, 3358414760, 3550521663, 3742022969,
  3932918620, 4123208559, 4312892730, 4501971078, 4690443548, 4878310086, 5065570640, 5252225157, 5438273587, 5623715879,
  5808551984, 5992781853, 6176405439, 6359422696, 6541833578, 6723638041, 6904836041, 7085427535, 7265412482, 7444790842,
  7623562575, 7801727643, 7979286009, 8156237636, 8332582489, 8508320534, 8683451737, 8857976066, 9031893491, 9205203981,
  9377907507, 9550004041, 9721493557, 9892376028, 10062651430, 10232319739, 10401380932, 10569834988, 10737681885, 10904921604,
  11071554126, 11237579434, 11402997510, 11567808339, 11732011906, 11895608197, 12058597198, 12220978898, 12382753285, 12543920349,
  12704480081, 12864432472, 13023777514, 13182515200, 13340645524, 13498168480, 13655084064, 13811392273, 13967093103, 14122186552,
  14276672618, 14430551300, 14583822597, 14736486510, 14888543040, 15039992187, 15190833954, 15341068342, 15490695354, 15639714994,
  15788127264, 15935932168, 16083129710, 16229719894, 16375702725, 16521078206, 16665846343, 16810007140, 16953560602, 17096506733,
  17238845538, 17380577021, 17521701187, 17662218040, 17802127583, 17941429821, 18080124756, 18218212391, 18355692728, 18492565768,
  18628831513, 18764489963, 18899541117, 19033984975, 19167821534, 19301050791, 19433672743, 19565687384, 19697094708, 19827894707,
  19958087373, 20087672695, 20216650662, 20345021260, 20472784475, 20599940290, 20726488687, 20852429645, 20977763142, 21102489153,
  21226607652, 21350118609, 21473021993, 21595317770, 21717005903, 21838086352, 21958559074, 22078424024, 22197681153, 22316330408,
  22434371733, 22551805069, 22668630352, 22784847514, 22900456484, 23015457185, 23129849535, 23243633449, 23356808835, 23469375597,
  23581333632, 23692682832, 23803423082, 23913554260, 24023076238, 24131988879, 24240292038, 24347985563, 24455069291, 24561543068,
  24667406751, 24772660208, 24877303319, 24981335972, 25084758065, 25187569504, 25289770202, 25391360082, 25492339074, 25592707116,
  25692464154, 25791610140, 25890145035, 25988068807, 26085381430, 26182082886, 26278173163, 26373652256, 26468520165, 26562776899,
  26656422470, 26749456897, 26841880206, 26933692428, 27024893600, 27115483765, 27205462971, 27294831271, 27383588722, 27471735388,
  27559271335, 27646196636, 27732511366, 27818215605, 27903309438, 27987792952, 28071666240, 28154929397, 28237582523, 28319625719,
  28401059093, 28481882753, 28562096812, 28641701384, 28720696587, 28799082544, 28876859378, 28954027213, 29030586177, 29106536399,
  29181878011, 29256611145, 29330735937, 29404252523, 29477161041, 29549461630, 29621154430, 29692239582, 29762717228, 29832587511,
  29901850574, 29970506560, 30038555614, 30105997880, 30172833502, 30239062624, 30304685390, 30369701943, 30434112426, 30497916981,
  30561115750, 30623708873, 30685696490, 30747078738, 30807855755, 30868027675, 30927594632, 30986556757, 31044914181, 31102667034,
  31159815450, 31216359559, 31272299491, 31327635370, 31382367317, 31436495451, 31490019887, 31542940735, 31595258105, 31646972102,
  31698082827, 31748590376, 31798494840, 31847796306, 31896494855, 31944590563, 31992083501, 32038973734, 32085261321, 32130946315,
  32176028764, 32220508708, 32264386182, 32307661213, 32350333824, 32392404031, 32433871842, 32474737257, 32515000268, 32554660860,
  32593719008, 32632174679, 32670027832, 32707278415, 32743926368, 32779971621, 32815414094, 32850253696, 32884490327, 32918123875,
  32951154219, 32983581224, 33015404744, 33046624621, 33077240684, 33107252750, 33136660621, 33165464087, 33193662922, 33221256887,
  33248245727, 33274629172, 33300406936, 33325578716, 33350144192, 33374103026, 33397454863, 33420199328, 33442336026, 33463864542,
  33484784442, 33505095268, 33524796541, 33543887757, 33562368388, 33580237881, 33597495655, 33614141103, 33630173587, 33645592440,
  33660396962, 33674586421, 33688160049, 33701117041, 33713456552, 33725177696, 33736279543, 33746761116, 33756621388, 33765859278,
  33774473646, 33782463289, 33789826936, 33796563239, 33802670767, 33808147992, 33812993279, 33817204861, 33820784184, 33823732676,
  33826052109, 33827744403, 33828810913, 33829252975, 33829071881, 33828268930, 33826845403, 33824802561, 33822141647, 33818863860,
  33814970406, 33810462472, 33805341228, 33799607823, 33793263362, 33786308905, 33778745546, 33770574416, 33761796516, 33752412803,
  33742424324, 33731832080, 33720637081, 33708840458, 33696443127, 33683445954, 33669849816, 33655655628, 33640864229, 33625476437,
  33609493052, 33592914854, 33575742603, 33557977071, 33539619010, 33520669122, 33501128089, 33480996603, 33460275339, 33438965012,
  33417066255, 33394579586, 33371505567, 33347844738, 33323598171, 33298765905, 33273348452, 33247346303, 33220759928, 33193589777,
  33165836277, 33137499835, 33108580837, 33079079612, 33048996502, 33018331827, 32987085886, 32955258956, 32922851290, 32889863084,
  32856294546, 32822145863, 32787417198, 32752108691, 32716220419, 32679752476, 32642704930, 32605077826, 32566871184, 32528084999,
  32488719241, 32448773856, 32408248723, 32367143736, 32325458763, 32283193646, 32240348199, 32196922210, 32152915956, 32108330115,
  32063164293, 32017418155, 31971091249, 31924183094, 31876693268, 31828621228, 31779966401, 31730728740, 31680907604, 31630502319,
  31579512178, 31527936440, 31475774331, 31423025040, 31369687823, 31315761798, 31261246047, 31206139612, 31150441604, 31094150989,
  31037266692, 30979787707, 30921712876, 30863041338, 30803771960, 30743903450, 30683434470, 30622363636, 30560689516, 30498410751,
  30435525809, 30372033106, 30307931006, 30243217817, 30177891924, 30111951523, 30045394748, 29978219674, 29910424515, 29842007323,
  29772965778, 29703297811, 29633001210, 29562073557, 29490512600, 29418315747, 29345480630, 29272004455, 29197884571, 29123118173,
  29047702348, 28971634109, 28894910341, 28817527799, 28739483144, 28660772920, 28581393544, 28501341317, 28420612369, 28339202831,
  28257108529, 28174325127, 28090848116, 28006672803, 27921794299, 27836207507, 27749907105, 27662887533, 27575142974, 27486667401,
  27397454397, 27307497220, 27216788772, 27125321563, 27033087670, 26940078697, 26846285713, 26751699219, 26656308996, 26560104053,
  26463072506, 26365201419, 26266476615, 26166882390, 26066401159, 25965012926, 25862693625, 25759986523, 25656889880, 25553463535,
  25449734734, 25345609056, 25241084698, 25136155571, 25030824100, 24925088426, 24818946669, 24712396928, 24605432896, 24498057024,
  24390267351, 24282061896, 24173438657, 24064391088, 23954912560, 23845010115, 23734690880, 23623934244, 23512733348, 23401104740,
  23289041527, 23176546249, 23063640596, 22950288792, 22836483692, 22722227789, 22607528510, 22492373650, 22376760780, 22260687430,
  22144151123, 22027149339, 21909684633, 21791754456, 21673351054, 21554471771, 21435119194, 21315290636, 21194994016, 21074215953,
  20952937459, 20831166474, 20708900113, 20586229070, 20462979041, 20339230309, 20214979860, 20090224637, 19964961543, 19839187436,
  19712899131, 19586093398, 19458761060, 19330904700, 19202520947, 19073606380, 18944157529, 18814170870, 18683636638, 18552557401,
  18420929474, 18288749128, 18156012550, 18022709415, 17888842278, 17754407170, 17619400032, 17483816751, 17347653147, 17210904972,
  17073567906, 16935630630, 16797095612, 16657958309, 16518214097, 16377858271, 16236886044, 16095380318, 15953409464, 15810792139,
  15667537949, 15523626610, 15379052615, 15233825745, 15087924906, 14941344298, 14794173031, 14646309905, 14497748734, 14348483233,
  14198506958, 14047813346, 13896395712, 13744264345, 13591395075, 13437780772, 13283414111, 13128305638, 12972429663, 12815778387,
  12658362509, 12500155081, 12341205285, 12181466252, 12020909715, 11859526658, 11697307791, 11534243605, 11370345198, 11205581646,
  11039942654, 10873417667, 10705995791, 10537688322, 10368461230, 10198302643, 10027200356, 9855176093, 9682200685, 9508208731,
  9333240759, 9157270275, 8980260144, 8802236201, 8623138263, 8443001729, 8261752177, 8079410781, 7895948720, 7711345141,
  7525584102, 7338641295, 7150491206, 6961114901, 6770488704, 6578588072, 6385389234, 6190859831, 5994995773, 5797741672,
  5599065638, 5398934047, 5197311093, 4994158504, 4789436415, 4583101178, 4375107265, 4165405224, 3953953483, 3740680038,
  3525522933, 3308414960, 3089282393, 2868044306, 2644611998, 2418886583, 2190762109, 1960107004, 1726779707, 1490617347,
  1251429316, 1008991660, 763030570, 513210687, 259104382, 0]

private def c171_out : List Nat :=
[0, 199635520, 398674020, 597115468, 794959830, 992207075, 1188857170, 1384910083, 1580365782, 1775224235,
  1969485412, 2163149281, 2356215813, 2548684977, 2740556743, 2931831083, 3122507968, 3312587370, 3502069261, 3690953615,
  3879240405, 4066929605, 4254021190, 4440515136, 4626411419, 4811710015, 4996410902, 5180514059, 5364019464, 5546927096,
  5729236937, 5910948967, 6092063168, 6272579523, 6452498015, 6631818629, 6810541349, 6988666162, 7166193054, 7343122012,
  7519453025, 7695186081, 7870321171, 8044858285, 8218797415, 8392138553, 8564881692, 8737026826, 8908573950, 9079523060,
  9249874152, 9419627223, 9588782271, 9757339295, 9925298294, 10092659269, 10259422221, 10425587152, 10591154064, 10756122961,
  10920493847, 11084266726, 11247441604, 11410018488, 11571997384, 11733378299, 11894161242, 12054346221, 12213933246, 12372922327,
  12531313475, 12689106700, 12846302015, 13002899432, 13158898964, 13314300624, 13469104427, 13623310386, 13776918516, 13929928833,
  14082341352, 14234156088, 14385373058, 14535992278, 14686013765, 14835437536, 14984263607, 15132491996, 15280122720, 15427155796,
  15573591242, 15719429075, 15864669312, 16009311970, 16153357066, 16296804616, 16439654638, 16581907147, 16723562160, 16864619692,
  17005079759, 17144942375, 17284207554, 17422875310, 17560945655, 17698418602, 17835294163, 17971572348, 18107253167, 18242336629,
  18376822742, 18510711513, 18644002948, 18776697051, 18908793826, 19040293274, 19171195397, 19301500193, 19431207660, 19560317793,
  19688830587, 19816746034, 19944064125, 20070784848, 20196908189, 20322434133, 20447362661, 20571693753, 20695427386, 20818563534,
  20941102169, 21063043260, 21184386773, 21305132670, 21425280911, 21544831452, 21663784246, 21782139241, 21899896383, 22017055612,
  22133616866, 22249580077, 22364945173, 22479712076, 22593880705, 22707450973, 22820422786, 22932796046, 23044570649, 23155746483,
  23266323430, 23376301365, 23485680155, 23594459659, 23702639727, 23810220200, 23917200928, 24023581770, 24129362594, 24234543278,
  24339123712, 24443103795, 24546483433, 24649262541, 24751441040, 24853018861, 24953995940, 25054372222, 25154147658, 25253322207,
  25351895834, 25449868511, 25547240217, 25644010937, 25740180662, 25835749389, 25930717122, 26025083869, 26118849645, 26212014470,
  26304578370, 26396541375, 26487903523, 26578664856, 26668825420, 26758385266, 26847344451, 26935703034, 27023461080, 27110618658,
  27197175839, 27283132700, 27368489321, 27453245785, 27537402180, 27620958595, 27703915124, 27786271864, 27868028915, 27949186379,
  28029744362, 28109702971, 28189062316, 28267822513, 28345983675, 28423545920, 28500509366, 28576874133, 28652640344, 28727808122,
  28802377592, 28876348881, 28949722116, 29022497426, 29094674940, 29166254789, 29237237103, 29307622013, 29377409651, 29446600149,
  29515193638, 29583190251, 29650590119, 29717393373, 29783600144, 29849210563, 29914224758, 29978642859, 30042464994, 30105691289,
  30168321869, 30230356859, 30291796380, 30352640553, 30412889498, 30472543331, 30531602166, 30590066120, 30647935311, 30705209854,
  30761889863, 30817975446, 30873466709, 30928363755, 30982666682, 31036375584, 31089490555, 31142011684, 31193939055, 31245272748,
  31296012838, 31346159394, 31395712481, 31444672158, 31493038478, 31540811490, 31587991236, 31634577752, 31680571068, 31725971208,
  31770778189, 31814992021, 31858612710, 31901640254, 31944074643, 31985915861, 32027163882, 32067818672, 32107880190, 32147348386,
  32186223201, 32224504566, 32262192402, 32299286623, 32335787131, 32371693818, 32407006565, 32441725244, 32475849716, 32509379830,
  32542315422, 32574656316, 32606402325, 32637553247, 32668108869, 32698068963, 32727433286, 32756201582, 32784373580, 32811948993,
  32838927519, 32865308838, 32891092613, 32916278491, 32940866100, 32964855049, 32988244928, 33011035306, 33033225733, 33054815737,
  33075804822, 33096192470, 33115978139, 33135161260, 33153741238, 33171717452, 33189089250, 33205855951, 33222016843, 33237571181,
  33252518183, 33266857032, 33280586872, 33293706805, 33306215890, 33318113139, 33329397514, 33340067925, 33350123223, 33359562197,
  33368383567, 33376585979, 33384167995, 33391128083, 33397464604, 33403175787, 33408263032, 33412727720, 33416571213, 33419795216,
  33422401583, 33424391605, 33425766555, 33426527663, 33426676166, 33426213282, 33425140212, 33423458138, 33421168200, 33418271543,
  33414769296, 33410662568, 33405952452, 33400639994, 33394726197, 33388212098, 33381098771, 33373387161, 33365078170, 33356172790,
  33346671967, 33336576656, 33325887934, 33314606662, 33302733654, 33290269735, 33277215768, 33263572538, 33249340814, 33234521344,
  33219114857, 33203122065, 33186543689, 33169380431, 33151632945, 33133301864, 33114387833, 33094891477, 33074813465, 33054154383,
  33032914703, 33011094939, 32988695587, 32965717670, 32942161186, 32918026601, 32893314362, 32868024896, 32842158608, 32815715882,
  32788697083, 32761102554, 32732932582, 32704187468, 32674867490, 32644972907, 32614503954, 32583460846, 32551843737, 32519652797,
  32486888173, 32453549990, 32419638349, 32385153290, 32350094868, 32314463115, 32278258039, 32241479623, 32204127826, 32166202582,
  32127703802, 32088631329, 32048985023, 32008764717, 31967970219, 31926601310, 31884657745, 31842139764, 31799048006, 31755382046,
  31711141518, 31666325939, 31620934796, 31574967638, 31528423891, 31481302953, 31433604744, 31385328594, 31336473801, 31287039630,
  31237025313, 31186430047, 31135252995, 31083493386, 31031150312, 30978222827, 30924709950, 30870610766, 30815924215, 30760649198,
  30704784685, 30648329494, 30591282739, 30533643263, 30475409752, 30416580846, 30357155140, 30297131180, 30236507586, 30175282806,
  30113455235, 30051023218, 29987985044, 29924339079, 29860083500, 29795216424, 29729735908, 29663640148, 29596927180, 29529594669,
  29461640530, 29393062535, 29323858253, 29254025418, 29183561425, 29112463891, 29040730012, 28968357125, 28895342412, 28821682952,
  28747375746, 28672417672, 28596805475, 28520535810, 28443605212, 28366010094, 28287746750, 28208811306, 28129199888, 28048908320,
  27967932265, 27886267213, 27803908472, 27720851153, 27637090163, 27552620184, 27467435661, 27381530785, 27294899536, 27207535508,
  27119431971, 27030581841, 26940977645, 26850611479, 26759474968, 26667559206, 26574854721, 26481351326, 26387038066, 26291903099,
  26195933535, 26099115252, 26001432607, 25902868090, 25803401791, 25703009755, 25602231649, 25501065743, 25399510296, 25297625146,
  25195437540, 25092853057, 24989869894, 24886481962, 24782691686, 24678497207, 24573896645, 24468888099, 24363465262, 24257630585,
  24151382108, 24044717848, 23937635804, 23830129431, 23722192098, 23613830849, 23505052810, 23395837369, 23286177668, 23176090255,
  23065568237, 22954614154, 22843249696, 22731439087, 22619175183, 22506460475, 22393302392, 22279688728, 22165617053, 22051084898,
  21936089786, 21820629198, 21704705687, 21588316705, 21471454498, 21354116410, 21236305029, 21118017666, 20999262241, 20880025373,
  20760288074, 20640058284, 20519333119, 20398203271, 20276494437, 20154286900, 20031577646, 19908363618, 19784641719, 19660408807,
  19535661697, 19410397159, 19284606016, 19158290851, 19031448293, 18904074921, 18776167265, 18647721801, 18518728764, 18389190722,
  18259103990, 18128464839, 17997269457, 17865507517, 17733181575, 17600287662, 17466821719, 17332779633, 17198157224, 17062950245,
  16927154374, 16790758293, 16653764470, 16516168362, 16377965345, 16239150714, 16099719683, 15959755152, 15819325493, 15678249363,
  15536536368, 15394166224, 15251133424, 15107447749, 14963088105, 14818048692, 14672418620, 14526096690, 14379076714, 14231352408,
  14082917329, 13933764912, 13783888473, 13633298301, 13481970226, 13329897118, 13177071652, 13023504374, 12869169594, 12714059513,
  12558184830, 12401518597, 12244109996, 12085912158, 11926896816, 11767054954, 11606377282, 11444854291, 11282497080, 11119274723,
  10955176926, 10790193134, 10624312453, 10457546179, 10289860282, 10121242890, 9951681798, 9781198730, 9609764517, 9437313758,
  9263886981, 9089457692, 8913988756, 8737506008, 8559949265, 8381353926, 8201645569, 8020845368, 7838924502, 7655862118,
  7471642274, 7286240662, 7099631769, 6911796659, 6722711657, 6532352220, 6340694577, 6147706369, 5953383506, 5757670600,
  5560535761, 5361945365, 5161863606, 4960252212, 4757071318, 4552277276, 4345824558, 4137663712, 3927753166, 3716020917,
  3502405007, 3286838229, 3069246857, 2849549965, 2627658852, 2403474632, 2176891353, 1947777443, 1715991341, 1481370176,
  1243723340, 1002826879, 758406985, 510128297, 257563187, 0]

private def c172_m0 : List Nat :=
[0, 197781024, 394970137, 591567326, 787572576, 982985873, 1177807204, 1372036555, 1565673912, 1758719263,
  1951172595, 2143033896, 2334303154, 2524980357, 2715065494, 2904558555, 3093459529, 3281768407, 3469485179, 3656609837,
  3843142372, 4029082777, 4214431045, 4399187169, 4583351143, 4766922962, 4949902621, 5132290116, 5314085444, 5495288602,
  5675899588, 5855918400, 6035345037, 6214179499, 6392421787, 6570071902, 6747129846, 6923595621, 7099469231, 7274750679,
  7449439970, 7623537110, 7797042104, 7969954959, 8142275683, 8314004283, 8485140769, 8655685150, 8825637435, 8994997636,
  9163765764, 9331941831, 9499525850, 9666517834, 9832917798, 9998725755, 10163941721, 10328565712, 10492597744, 10656037834,
  10818886000, 10981142260, 11142806632, 11303879135, 11464359789, 11624248614, 11783545630, 11942250859, 12100364322, 12257886041,
  12414816039, 12571154338, 12726900962, 12882055934, 13036619277, 13190591016, 13343971176, 13496759780, 13648956854, 13800562423,
  13951576512, 14101999146, 14251830350, 14401070150, 14549718571, 14697775638, 14845241377, 14992115813, 15138398970, 15284090874,
  15429191549, 15573701020, 15717619310, 15860946444, 16003682444, 16145827334, 16287381136, 16428343872, 16568715563, 16708496230,
  16847685892, 16986284569, 17124292280, 17261709041, 17398534870, 17534769782, 17670413792, 17805466914, 17939929160, 18073800541,
  18207081067, 18339770746, 18471869586, 18603377592, 18734294769, 18864621118, 18994356641, 19123501336, 19252055200, 19380018228,
  19507390413, 19634171746, 19760362215, 19885961806, 20010970503, 20135388287, 20259215136, 20382451026, 20505095929, 20627149815,
  20748612651, 20869484399, 20989765020, 21109454469, 21228552699, 21347059658, 21464975291, 21582299538, 21699032334, 21815173611,
  21930723295, 22045681307, 22160047563, 22273821974, 22387004444, 22499594871, 22611593147, 22722999158, 22833812781, 22944033887,
  23053662337, 23162697986, 23271140677, 23378990263, 23486246605, 23592909574, 23698979048, 23804454917, 23909337080, 24013625445,
  24117319927, 24220420449, 24322926942, 24424839343, 24526157596, 24626881653, 24727011472, 24826547017, 24925488260, 25023835179,
  25121587757, 25218745984, 25315309856, 25411279374, 25506654545, 25601435381, 25695621900, 25789214125, 25882212083, 25974615808,
  26066425339, 26157640719, 26248261995, 26338289220, 26427722451, 26516561748, 26604807175, 26692458800, 26779516696, 26865980938,
  26951851604, 27037128777, 27121812542, 27205902988, 27289400206, 27372304290, 27454615338, 27536333450, 27617458728, 27697991277,
  27777931202, 27857278615, 27936033627, 28014196350, 28091766899, 28168745389, 28245131938, 28320926665, 28396129690, 28470741133,
  28544761117, 28618189765, 28691027200, 28763273546, 28834928928, 28905993471, 28976467300, 29046350540, 29115643316, 29184345753,
  29252457975, 29319980107, 29386912272, 29453254593, 29519007191, 29584170188, 29648743703, 29712727855, 29776122761, 29838928537,
  29901145297, 29962773152, 30023812213, 30084262589, 30144124385, 30203397708, 30262082667, 30320179369, 30377687917, 30434608411,
  30490940947, 30546685619, 30601842515, 30656411720, 30710393317, 30763787386, 30816594002, 30868813234, 30920445147, 30971489800,
  31021947248, 31071817541, 31121100722, 31169796829, 31217905893, 31265427941, 31312362993, 31358711063, 31404472157, 31449646275,
  31494233412, 31538233557, 31581646689, 31624472782, 31666711799, 31708363697, 31749428425, 31789905921, 31829796116, 31869098932,
  31907814280, 31945942062, 31983482171, 32020434489, 32056798888, 32092575229, 32127763363, 32162363129, 32196374353, 32229796850,
  32262630423, 32294874861, 32326529940, 32357595423, 32388071059, 32417956582, 32447251711, 32475956150, 32504069588, 32531591697,
  32558522132, 32584860530, 32610606511, 32635759676, 32660319606, 32684285863, 32707657988, 32730435501, 32752617901, 32774204661,
  32795195231, 32815589037, 32835385477, 32854583923, 32873183718, 32891184174, 32908584574, 32925384166, 32941582165, 32957177749,
  32972170058, 32986558190, 33000341200, 33013518097, 33026087841, 33038049340, 33049401443, 33060142939, 33070272548, 33079788916,
  33088690607, 33096976092, 33104643734, 33111691769, 33118121564, 33123934469, 33129131816, 33133714919, 33137685433, 33141045160,
  33143795344, 33145937211, 33147471945, 33148400736, 33148724757, 33148445164, 33147563093, 33146079639, 33143995904, 33141312971,
  33138031908, 33134153763, 33129679540, 33124610199, 33118946735, 33112690180, 33105841439, 33098401371, 33090370928, 33081751016,
  33072542550, 33062746565, 33052363884, 33041395282, 33029841545, 33017703497, 33004981886, 32991677443, 32977790878, 32963322885,
  32948274137, 32932645320, 32916437100, 32899650094, 32882284901, 32864342130, 32845822372, 32826726261, 32807054348, 32786807071,
  32765984912, 32744588334, 32722618323, 32700074847, 32676958341, 32653269219, 32629007876, 32604174686, 32578770002, 32552794158,
  32526247466, 32499130183, 32471442580, 32443184907, 32414357391, 32384960240, 32354993639, 32324457714, 32293352608, 32261678439,
  32229435304, 32196623277, 32163242372, 32129292617, 32094774017, 32059686554, 32024030185, 31987804844, 31951010440, 31913646858,
  31875713917, 31837211453, 31798139275, 31758497167, 31718284886, 31677502164, 31636149215, 31594226651, 31551734025, 31508670948,
  31465036916, 31420831396, 31376053915, 31330703880, 31284780667, 31238284175, 31191213714, 31143568564, 31095347970, 31046551145,
  30997177269, 30947225488, 30896695012, 30845584915, 30793894236, 30741621976, 30688767203, 30635328842, 30581305778, 30526696966,
  30471501208, 30415717602, 30359344976, 30302382002, 30244827307, 30186679471, 30127937029, 30068598587, 30008662581, 29948127395,
  29886991362, 29825252760, 29762909944, 29699961080, 29636404276, 29572237580, 29507459177, 29442067094, 29376058989, 29309432768,
  29242186197, 29174316838, 29105822418, 29036700327, 28966948175, 28896563155, 28825542598, 28753883684, 28681583487, 28608639006,
  28535047117, 28460804564, 28385908001, 28310353963, 28234138864, 28157258999, 28079710498, 28001489488, 27922591797, 27843013093,
  27762748872, 27681794450, 27600144945, 27517795275, 27434740131, 27350973971, 27266490998, 27181285206, 27095350207, 27008679289,
  26921265389, 26833101055, 26744178408, 26654489101, 26564024259, 26472774442, 26380729502, 26287878525, 26194209715, 26099710235,
  26004366021, 25908161500, 25811079239, 25713099420, 25614198202, 25514912620, 25415240968, 25315181515, 25214732521, 25113953825,
  25012872673, 24911394644, 24809517935, 24707236457, 24604552635, 24501464610, 24397970502, 24294068410, 24189752027, 24085023804,
  23979881780, 23874323974, 23768348384, 23661948464, 23555117585, 23447862789, 23340191203, 23232082216, 23123528969, 23014548009,
  22905132445, 22795284816, 22685026811, 22574322655, 22463165204, 22351556950, 22239505320, 22126998109, 22014032887, 21900607186,
  21786718528, 21672364393, 21557547336, 21442264807, 21326509053, 21210277418, 21093572490, 20976391581, 20858742610, 20740612196,
  20621981351, 20502858015, 20383239303, 20263215909, 20142613529, 20021512446, 19899909645, 19777802071, 19655186625, 19532060166,
  19408419509, 19284261425, 19159576736, 19034368025, 18908631921, 18782365003, 18655563801, 18528224791, 18400338208, 18271906620,
  18142926342, 18013393645, 17883304716, 17752649230, 17621429742, 17489642283, 17357282794, 17224347162, 17090831207, 16956730681,
  16822041264, 16686751637, 16550864268, 16414374614, 16277278051, 16139569874, 16001245296, 15862387219, 15723064014, 15583094338,
  15442487797, 15301224106, 15159297760, 15016718539, 14873465349, 14729532389, 14585008771, 14439793294, 14293879771, 14147261919,
  13999933293, 13851887330, 13703117345, 13553633627, 13403412006, 13252445352, 13100726340, 12948265515, 12795037189, 12641033562,
  12486265333, 12330705554, 12174403407, 12017312023, 11859403135, 11700667727, 11541096509, 11380679972, 11219429214, 11057313311,
  10894321968, 10730444630, 10565670403, 10400010583, 10233431140, 10065920202, 9897465563, 9728088948, 9557761189, 9386416883,
  9214096560, 9040773725, 8866411242, 8691034948, 8514584659, 8337095774, 8158493871, 7978800124, 7797985712, 7616029782,
  7432916392, 7248621234, 7063118794, 6876390138, 6688411590, 6499158607, 6308607418, 6116725664, 5923509254, 5728902802,
  5532874417, 5335390475, 5136415170, 4935910230, 4733835790, 4530148202, 4324801937, 4117747545, 3908943453, 3698317657,
  3485808201, 3271347877, 3054862959, 2836272521, 2615487862, 2392410096, 2166933271, 1938925815, 1708246167, 1474731456,
  1238191073, 998401066, 755087625, 507915390, 256456733, 0]

private def c172_out : List Nat :=
[0, 197775581, 394959266, 591551041, 787550892, 982958805, 1177774766, 1371998762, 1565630780, 1758670806,
  1951118829, 2142974836, 2334238815, 2524910755, 2714990644, 2904478473, 3093374231, 3281677908, 3469389495, 3656508984,
  3843036367, 4028971635, 4214314782, 4399065802, 4583224689, 4766791437, 4949766042, 5132148499, 5313938806, 5495136959,
  5675742957, 5855756798, 6035178481, 6214008007, 6392245375, 6569890588, 6746943647, 6923404554, 7099273313, 7274549928,
  7449234404, 7623326746, 7796826960, 7969735053, 8142051032, 8313774906, 8484906683, 8655446373, 8825393986, 8994749532,
  9163513024, 9331684473, 9499263892, 9666251295, 9832646696, 9998450109, 10163661549, 10328281033, 10492308577, 10655744197,
  10818587912, 10980839739, 11142499697, 11303567806, 11464044084, 11623928552, 11783221231, 11941922142, 12100031306, 12257548746,
  12414474484, 12570808542, 12726550944, 12881701714, 13036260875, 13190228451, 13343604467, 13496388948, 13648581918, 13800183402,
  13951193426, 14101612015, 14251439194, 14400674989, 14549319425, 14697372527, 14844834321, 14991704832, 15137984085, 15283672104,
  15428768915, 15573274542, 15717189008, 15860512338, 16003244555, 16145385682, 16286935742, 16427894756, 16568262745, 16708039731,
  16847225733, 16985820770, 17123824861, 17261238024, 17398060275, 17534291630, 17669932104, 17804981710, 17939440461, 18073308368,
  18206585441, 18339271688, 18471367117, 18602871733, 18733785540, 18864108541, 18993840736, 19122982125, 19251532704, 19379492468,
  19506861410, 19633639521, 19759826789, 19885423201, 20010428740, 20134843387, 20258667120, 20381899915, 20504541745, 20626592579,
  20748052384, 20868921123, 20989198756, 21108885238, 21227980522, 21346484557, 21464397287, 21581718653, 21698448590, 21814587029,
  21930133896, 22045089113, 22159452595, 22273224253, 22386403992, 22498991710, 22610987299, 22722390643, 22833201621, 22943420103,
  23053045952, 23162079020, 23270519152, 23378366201, 23485620028, 23592280503, 23698347505, 23803820923, 23908700657, 24012986614,
  24116678710, 24219776868, 24322281018, 24424191098, 24525507052, 24626228831, 24726356394, 24825889705, 24924828736, 25023173464,
  25120923873, 25218079952, 25314641698, 25410609111, 25505982199, 25600760974, 25694945453, 25788535659, 25881531620, 25973933370,
  26065740947, 26156954394, 26247573760, 26337599096, 26427030459, 26515867909, 26604111511, 26691761333, 26778817447, 26865279928,
  26951148855, 27036424310, 27121106378, 27205195148, 27288690712, 27371593163, 27453902600, 27535619122, 27616742831, 27697273831,
  27777212229, 27856558137, 27935311664, 28013472924, 28091042030, 28168019099, 28244404248, 28320197595, 28395399261, 28470009367,
  28544028035, 28617455387, 28690291547, 28762536639, 28834190788, 28905254119, 28975726756, 29045608825, 29114900451, 29183601758,
  29251712871, 29319233915, 29386165012, 29452506285, 29518257856, 29583419846, 29647992375, 29711975561, 29775369522, 29838174373,
  29900390228, 29962017199, 30023055396, 30083504928, 30143365900, 30202638419, 30261322595, 30319418534, 30376926339, 30433846110,
  30490177943, 30545921931, 30601078163, 30655646724, 30709627698, 30763021163, 30815827194, 30868045861, 30919677229, 30970721357,
  31021178300, 31071048106, 31120330820, 31169026479, 31217135116, 31264656756, 31311591419, 31357939119, 31403699862, 31448873649,
  31493460474, 31537460326, 31580873185, 31623699023, 31665937805, 31707589487, 31748654017, 31789131334, 31829021369, 31868324043,
  31907039268, 31945166946, 31982706970, 32019659222, 32056023573, 32091799885, 32126988008, 32161587781, 32195599031, 32229021573,
  32261855208, 32294099727, 32325754905, 32356820505, 32387296276, 32417181952, 32446477253, 32475181882, 32503295528, 32530817863,
  32557748541, 32584087201, 32609833461, 32634986923, 32659547168, 32683513757, 32706886232, 32729664113, 32751846898, 32773434061,
  32794425052, 32814819296, 32834616191, 32853815109, 32872415393, 32890416356, 32907817280, 32924617413, 32940815970, 32956412129,
  32971405030, 32985793771, 32999577407, 33012754947, 33025325351, 33037287526, 33048640322, 33059382528, 33069512863, 33079029974,
  33087932425, 33096218686, 33103887120, 33110935963, 33117366583, 33123180329, 33128378534, 33132962511, 33136933914, 33140294546,
  33143045651, 33145188455, 33146724141, 33147653900, 33147978904, 33147700309, 33146819251, 33145336825, 33143254133, 33140572259,
  33137292269, 33133415212, 33128942091, 33123873867, 33118211535, 33111956126, 33105108545, 33097669652, 33089640398, 33081021689,
  33071814440, 33062019686, 33051638250, 33040670907, 33029118442, 33016981680, 33004261369, 32990958238, 32977072999, 32962606345,
  32947558950, 32931931499, 32915724658, 32898939044, 32881575255, 32863633902, 32845115575, 32826020907, 32806350449, 32786104640,
  32765283962, 32743888877, 32721920371, 32699378413, 32676263436, 32652575856, 32628316067, 32603484442, 32578081336, 32552107081,
  32525561990, 32498446320, 32470760342, 32442504305, 32413678437, 32384282945, 32354318014, 32323783771, 32292680357, 32261007892,
  32228766472, 32195956171, 32162577003, 32128628996, 32094112155, 32059026461, 32023371872, 31987148322, 31950355719, 31912993949,
  31875062831, 31836562200, 31797491865, 31757851610, 31717641193, 31676860345, 31635509280, 31593588610, 31551097887, 31508036724,
  31464404616, 31420201030, 31375425492, 31330077410, 31284156160, 31237661640, 31190593161, 31142950002, 31094731408, 31045936593,
  30996564737, 30946614985, 30896086547, 30844978497, 30793289874, 30741019679, 30688166980, 30634730702, 30580709730, 30526103018,
  30470909370, 30415127882, 30358757383, 30301796544, 30244243993, 30186098310, 30127358029, 30068021757, 30008087929, 29947554929,
  29886421090, 29824684691, 29762344086, 29699397441, 29635842864, 29571678403, 29506902243, 29441512411, 29375506565, 29308882611,
  29241638315, 29173771239, 29105279109, 29036159316, 28966409470, 28896026763, 28825008527, 28753351941, 28681054080, 28608111942,
  28534522403, 28460282208, 28385388010, 28309836345, 28233623626, 28156746148, 28079200041, 28000981432, 27922086149, 27842509860,
  27762248061, 27681296067, 27599648998, 27517301770, 27434249075, 27350485371, 27266004860, 27180801538, 27094869015, 27008200580,
  26920789169, 26832627331, 26743707187, 26654020389, 26563558062, 26472310767, 26380268354, 26287419911, 26193753641, 26099256707,
  26003915046, 25907713084, 25810633388, 25712656140, 25613757500, 25514474495, 25414805420, 25314748544, 25214302127, 25113526008,
  25012447433, 24910971981, 24809097849, 24706818948, 24604137703, 24501052255, 24397560724, 24293661209, 24189347403, 24084621757,
  23979482310, 23873927081, 23767954068, 23661556725, 23554728423, 23447476205, 23339807196, 23231700786, 23123150116, 23014171734,
  22904758747, 22794913695, 22684658268, 22573956690, 22462801817, 22351196140, 22239147087, 22126642454, 22013679810, 21900256686,
  21786370605, 21672019047, 21557204567, 21441924616, 21326171440, 21209942383, 21093240033, 20976061701, 20858415307, 20740287470,
  20621659202, 20502538443, 20382922309, 20262901492, 20142301689, 20021203183, 19899602960, 19777497963, 19654885095, 19531761214,
  19408123135, 19283967628, 19159285516, 19034079382, 18908345855, 18782081514, 18655282889, 18527946456, 18400062450, 18271633439,
  18142655738, 18013125618, 17883039267, 17752386358, 17621169447, 17489384565, 17357027653, 17224094598, 17090581220, 16956483272,
  16821796432, 16686509382, 16550624590, 16414137513, 16277043527, 16139337927, 16001015927, 15862160427, 15722839799, 15582872700,
  15442268736, 15301007623, 15159083854, 15016507210, 14873256597, 14729326215, 14584805174, 14439592274, 14293681329, 14147066054,
  13999740006, 13851696620, 13702929212, 13553448071, 13403229027, 13252264950, 13100548515, 12948090268, 12794864519, 12640863469,
  12486097817, 12330540615, 12174241045, 12017152238, 11859245927, 11700513096, 11540944455, 11380530495, 11219282314, 11057168988,
  10894180222, 10730305461, 10565533811, 10399876568, 10233299702, 10065791341, 9897339280, 9727965243, 9557640061, 9386298333,
  9213980587, 9040660329, 8866300424, 8690926707, 8514478995, 8336992687, 8158393361, 7978702191, 7797890356, 7615937003,
  7432826190, 7248533609, 7063033747, 6876307668, 6688331697, 6499081291, 6308532679, 6116653502, 5923439670, 5728835795,
  5532809987, 5335328622, 5136355894, 4935853531, 4733781668, 4530096657, 4324752970, 4117701155, 3908899640, 3698276422,
  3485769543, 3271311796, 3054829455, 2836241594, 2615459512, 2392384323, 2166910075, 1938905196, 1708228125, 1474715991,
  1238178186, 998390756, 755079892, 507910235, 256454156, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 665 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 535 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 106647912 107474640 1000000 tailC_130_1024 535 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 387533389464 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    387533389464 * 826728 ^ 120 ≤ 47 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 47 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 665, (runPrimalTours 665 130 1024 120 (gsInitList180 665)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 665) (b := 130) (epsP := 1024) (s_sub_b := 535) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 106647912) (bp := 107474640) (p := 826728) (q := 1000000)
    (D := 1000000000) (A := 387533389464) (B := 47) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 665 169 44000 5 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 496) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 665 170 44000 4 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 495) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 665 171 44000 4 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 494) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 665 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 493) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 665 172 44000 1 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 493) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 665 172 44000 15 c171_out = c172_out := by
  have ha0 : runPrimalTours 665 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 665 172 44000 15 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 665 172 44000 t c171_out) (show (15 : Nat) = 14 + 1 from rfl)).trans
      ((runPrimalTours_add 665 172 44000 14 1 c171_out).trans
        ((congrArg (runPrimalTours 665 172 44000 1) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 665 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 665 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 197766945 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 665 W14_D_FIN W14_EPS_172 (runCone 665 w14OuterCone c172_out) = 197766945 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 197766945 D24 (3628255 * 3628255) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 665 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 665 665 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 665 665 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 665, (gsSchedUQ24_180 665 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 665 w14OuterStages = (runPrimalTours 665 172 W14_EPS_172 15 (runPrimalTours 665 171 W14_EPS_172 4 (runPrimalTours 665 170 W14_EPS_172 4 (runPrimalTours 665 169 W14_EPS_172 5 (runPrimalTours 665 130 W14_EPS_PRE 120 (gsInitList180 665)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 665 w14OuterStages = (runPrimalTours 665 172 44000 15 (runPrimalTours 665 171 44000 4 (runPrimalTours 665 170 44000 4 (runPrimalTours 665 169 44000 5 (runPrimalTours 665 130 1024 120 (gsInitList180 665)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 665, (runPrimalTours 665 169 44000 5 (runPrimalTours 665 130 1024 120 (gsInitList180 665))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h_stage0_le r hr
  have h2 : ∀ r ≤ 665, (runPrimalTours 665 170 44000 4 (runPrimalTours 665 169 44000 5 (runPrimalTours 665 130 1024 120 (gsInitList180 665)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h1 r hr
  have h3 : ∀ r ≤ 665, (runPrimalTours 665 171 44000 4 (runPrimalTours 665 170 44000 4 (runPrimalTours 665 169 44000 5 (runPrimalTours 665 130 1024 120 (gsInitList180 665))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 15 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 665 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 665) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 665) (le_refl 665)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 665) (le_refl 665)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 197766945 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 665 W14_D_FIN W14_EPS_172
            (runCone 665 w14OuterCone (gsSchedUQ24_180 665 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 665 W14_D_FIN W14_EPS_172 (runCone 665 w14OuterCone c172_out) := hmono_n
      _ = 197766945 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((197766945 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((3628255 * 3628255 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
