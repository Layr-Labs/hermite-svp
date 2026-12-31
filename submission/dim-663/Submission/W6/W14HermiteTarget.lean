import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 663` Hermite Multiplier (`gamma = 3565172 / 10000 = 356.517200`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 170x9 -> 171x4 -> 172x15` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `197178483` (`gamma_exact = 356.515144 <= 356.517200`).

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
def W14_GAMMA_NUM : Nat := 3565172
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 170 9 W14_EPS_172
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
[0, 1672137856, 3339223936, 5001258240, 6658240768, 8310171520, 9957050496, 11598877696, 13235653120, 14867376768,
  16494048640, 18115668736, 19732237056, 21343753600, 22950218368, 24551631360, 26147992576, 27739302016, 29325559680, 30906765568,
  32482919680, 34054022016, 35620072576, 37181071360, 38737018368, 40287913600, 41833757056, 43374548736, 44910288640, 46440976768,
  47966613120, 49487197696, 51002730496, 52513211520, 54018640768, 55519018240, 57014343936, 58504617856, 59989840000, 61470010368,
  62945128960, 64415195776, 65880210816, 67340174080, 68795085568, 70244945280, 71689753216, 73129509376, 74564213760, 75993866368,
  77418467200, 78838016256, 80252513536, 81661959040, 83066352768, 84465694720, 85859984896, 87249223296, 88633409920, 90012544768,
  91386627840, 92755659136, 94119638656, 95478566400, 96832442368, 98181266560, 99525038976, 100863759616, 102197428480, 103526045568,
  104849610880, 106168124416, 107481586176, 108789996160, 110093354368, 111391660800, 112684915456, 113973118336, 115256269440, 116534368768,
  117807416320, 119075412096, 120338356096, 121596248320, 122849088768, 124096877440, 125339614336, 126577299456, 127809932800, 129037514368,
  130260044160, 131477522176, 132689948416, 133897322880, 135099645568, 136296916480, 137489135616, 138676302976, 139858418560, 141035482368,
  142207494400, 143374454656, 144536363136, 145693219840, 146845024768, 147991777920, 149133479296, 150270128896, 151401726720, 152528272768,
  153649767040, 154766209536, 155877600256, 156983939200, 158085226368, 159181461760, 160272645376, 161358777216, 162439857280, 163515885568,
  164586862080, 165652786816, 166713659776, 167769480960, 168820250368, 169865968000, 170906633856, 171942247936, 172972810240, 173998320768,
  175018779520, 176034186496, 177044541696, 178049845120, 179050096768, 180045296640, 181035444736, 182020541056, 183000585600, 183975578368,
  184945519360, 185910408576, 186870246016, 187825031680, 188774765568, 189719447680, 190659078016, 191593656576, 192523183360, 193447658368,
  194367081600, 195281453056, 196190772736, 197095040640, 197994256768, 198888421120, 199777533696, 200661594496, 201540603520, 202414560768,
  203283466240, 204147319936, 205006121856, 205859872000, 206708570368, 207552216960, 208390811776, 209224354816, 210052846080, 210876285568,
  211694673280, 212508009216, 213316293376, 214119525760, 214917706368, 215710835200, 216498912256, 217281937536, 218059911040, 218832832768,
  219600702720, 220363520896, 221121287296, 221874001920, 222621664768, 223364275840, 224101835136, 224834342656, 225561798400, 226284202368,
  227001554560, 227713854976, 228421103616, 229123300480, 229820445568, 230512538880, 231199580416, 231881570176, 232558508160, 233230394368,
  233897228800, 234559011456, 235215742336, 235867421440, 236514048768, 237155624320, 237792148096, 238423620096, 239050040320, 239671408768,
  240287725440, 240898990336, 241505203456, 242106364800, 242702474368, 243293532160, 243879538176, 244460492416, 245036394880, 245607245568,
  246173044480, 246733791616, 247289486976, 247840130560, 248385722368, 248926262400, 249461750656, 249992187136, 250517571840, 251037904768,
  251553185920, 252063415296, 252568592896, 253068718720, 253563792768, 254053815040, 254538785536, 255018704256, 255493571200, 255963386368,
  256428149760, 256887861376, 257342521216, 257792129280, 258236685568, 258676190080, 259110642816, 259540043776, 259964392960, 260383690368,
  260797936000, 261207129856, 261611271936, 262010362240, 262404400768, 262793387520, 263177322496, 263556205696, 263930037120, 264298816768,
  264662544640, 265021220736, 265374845056, 265723417600, 266066938368, 266405407360, 266738824576, 267067190016, 267390503680, 267708765568,
  268021975680, 268330134016, 268633240576, 268931295360, 269224298368, 269512249600, 269795149056, 270072996736, 270345792640, 270613536768,
  270876229120, 271133869696, 271386458496, 271633995520, 271876480768, 272113914240, 272346295936, 272573625856, 272795904000, 273013130368,
  273225304960, 273432427776, 273634498816, 273831518080, 274023485568, 274210401280, 274392265216, 274569077376, 274740837760, 274907546368,
  275069203200, 275225808256, 275377361536, 275523863040, 275665312768, 275801710720, 275933056896, 276059351296, 276180593920, 276296784768,
  276407923840, 276514011136, 276615046656, 276711030400, 276801962368, 276887842560, 276968670976, 277044447616, 277115172480, 277180845568,
  277241466880, 277297036416, 277347554176, 277393020160, 277433434368, 277468796800, 277499107456, 277524366336, 277544573440, 277559728768,
  277569832320, 277574884096, 277574884096, 277569832320, 277559728768, 277544573440, 277524366336, 277499107456, 277468796800, 277433434368,
  277393020160, 277347554176, 277297036416, 277241466880, 277180845568, 277115172480, 277044447616, 276968670976, 276887842560, 276801962368,
  276711030400, 276615046656, 276514011136, 276407923840, 276296784768, 276180593920, 276059351296, 275933056896, 275801710720, 275665312768,
  275523863040, 275377361536, 275225808256, 275069203200, 274907546368, 274740837760, 274569077376, 274392265216, 274210401280, 274023485568,
  273831518080, 273634498816, 273432427776, 273225304960, 273013130368, 272795904000, 272573625856, 272346295936, 272113914240, 271876480768,
  271633995520, 271386458496, 271133869696, 270876229120, 270613536768, 270345792640, 270072996736, 269795149056, 269512249600, 269224298368,
  268931295360, 268633240576, 268330134016, 268021975680, 267708765568, 267390503680, 267067190016, 266738824576, 266405407360, 266066938368,
  265723417600, 265374845056, 265021220736, 264662544640, 264298816768, 263930037120, 263556205696, 263177322496, 262793387520, 262404400768,
  262010362240, 261611271936, 261207129856, 260797936000, 260383690368, 259964392960, 259540043776, 259110642816, 258676190080, 258236685568,
  257792129280, 257342521216, 256887861376, 256428149760, 255963386368, 255493571200, 255018704256, 254538785536, 254053815040, 253563792768,
  253068718720, 252568592896, 252063415296, 251553185920, 251037904768, 250517571840, 249992187136, 249461750656, 248926262400, 248385722368,
  247840130560, 247289486976, 246733791616, 246173044480, 245607245568, 245036394880, 244460492416, 243879538176, 243293532160, 242702474368,
  242106364800, 241505203456, 240898990336, 240287725440, 239671408768, 239050040320, 238423620096, 237792148096, 237155624320, 236514048768,
  235867421440, 235215742336, 234559011456, 233897228800, 233230394368, 232558508160, 231881570176, 231199580416, 230512538880, 229820445568,
  229123300480, 228421103616, 227713854976, 227001554560, 226284202368, 225561798400, 224834342656, 224101835136, 223364275840, 222621664768,
  221874001920, 221121287296, 220363520896, 219600702720, 218832832768, 218059911040, 217281937536, 216498912256, 215710835200, 214917706368,
  214119525760, 213316293376, 212508009216, 211694673280, 210876285568, 210052846080, 209224354816, 208390811776, 207552216960, 206708570368,
  205859872000, 205006121856, 204147319936, 203283466240, 202414560768, 201540603520, 200661594496, 199777533696, 198888421120, 197994256768,
  197095040640, 196190772736, 195281453056, 194367081600, 193447658368, 192523183360, 191593656576, 190659078016, 189719447680, 188774765568,
  187825031680, 186870246016, 185910408576, 184945519360, 183975578368, 183000585600, 182020541056, 181035444736, 180045296640, 179050096768,
  178049845120, 177044541696, 176034186496, 175018779520, 173998320768, 172972810240, 171942247936, 170906633856, 169865968000, 168820250368,
  167769480960, 166713659776, 165652786816, 164586862080, 163515885568, 162439857280, 161358777216, 160272645376, 159181461760, 158085226368,
  156983939200, 155877600256, 154766209536, 153649767040, 152528272768, 151401726720, 150270128896, 149133479296, 147991777920, 146845024768,
  145693219840, 144536363136, 143374454656, 142207494400, 141035482368, 139858418560, 138676302976, 137489135616, 136296916480, 135099645568,
  133897322880, 132689948416, 131477522176, 130260044160, 129037514368, 127809932800, 126577299456, 125339614336, 124096877440, 122849088768,
  121596248320, 120338356096, 119075412096, 117807416320, 116534368768, 115256269440, 113973118336, 112684915456, 111391660800, 110093354368,
  108789996160, 107481586176, 106168124416, 104849610880, 103526045568, 102197428480, 100863759616, 99525038976, 98181266560, 96832442368,
  95478566400, 94119638656, 92755659136, 91386627840, 90012544768, 88633409920, 87249223296, 85859984896, 84465694720, 83066352768,
  81661959040, 80252513536, 78838016256, 77418467200, 75993866368, 74564213760, 73129509376, 71689753216, 70244945280, 68795085568,
  67340174080, 65880210816, 64415195776, 62945128960, 61470010368, 59989840000, 58504617856, 57014343936, 55519018240, 54018640768,
  52513211520, 51002730496, 49487197696, 47966613120, 46440976768, 44910288640, 43374548736, 41833757056, 40287913600, 38737018368,
  37181071360, 35620072576, 34054022016, 32482919680, 30906765568, 29325559680, 27739302016, 26147992576, 24551631360, 22950218368,
  21343753600, 19732237056, 18115668736, 16494048640, 14867376768, 13235653120, 11598877696, 9957050496, 8310171520, 6658240768,
  5001258240, 3339223936, 1672137856, 0]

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
[0, 239016438, 477313382, 714890833, 951748793, 1187887264, 1423306246, 1658005742, 1891985753, 2125246280,
  2357787325, 2589608890, 2820710976, 3051093584, 3280756716, 3509700373, 3737924556, 3965429267, 4192214506, 4418280274,
  4643626572, 4868253401, 5092160761, 5315348652, 5537817075, 5759566030, 5980595517, 6200905535, 6420496084, 6639367163,
  6857518772, 7074950910, 7291663575, 7507656767, 7722930483, 7937484723, 8151319484, 8364434765, 8576830563, 8788506877,
  8999463704, 9209701042, 9419218888, 9628017239, 9836096093, 10043455447, 10250095298, 10456015643, 10661216478, 10865697801,
  11069459609, 11272501898, 11474824665, 11676427906, 11877311619, 12077475800, 12276920446, 12475645553, 12673651119, 12870937140,
  13067503613, 13263350535, 13458477903, 13652885714, 13846573965, 14039542654, 14231791778, 14423321335, 14614131322, 14804221738,
  14993592580, 15182243846, 15370175535, 15557387646, 15743880177, 15929653128, 16114706497, 16299040284, 16482654489, 16665549111,
  16847724151, 17029179609, 17209915486, 17389931782, 17569228499, 17747805638, 17925663201, 18102801190, 18279219607, 18454918455,
  18629897737, 18804157455, 18977697614, 19150518216, 19322619266, 19494000768, 19664662726, 19834605146, 20003828032, 20172331389,
  20340115223, 20507179540, 20673524346, 20839149647, 21004055450, 21168241762, 21331708589, 21494455938, 21656483817, 21817792233,
  21978381194, 22138250707, 22297400780, 22455831422, 22613542640, 22770534442, 22926806836, 23082359831, 23237193434, 23391307654,
  23544702498, 23697377974, 23849334091, 24000570855, 24151088274, 24300886355, 24449965105, 24598324531, 24745964639, 24892885435,
  25039086924, 25184569111, 25329332000, 25473375595, 25616699899, 25759304915, 25901190644, 26042357087, 26182804245, 26322532116,
  26461540698, 26599829987, 26737399980, 26874250671, 27010382052, 27145794115, 27280486849, 27414460243, 27547714283, 27680248954,
  27812064239, 27943160121, 28073536581, 28203193600, 28332131157, 28460349232, 28587847803, 28714626848, 28840686345, 28966026272,
  29090646606, 29214547325, 29337728407, 29460189829, 29581931569, 29702953606, 29823255919, 29942838487, 30061701290, 30179844308,
  30297267524, 30413970919, 30529954476, 30645218180, 30759762015, 30873585967, 30986690024, 31099074173, 31210738404, 31321682707,
  31431907074, 31541411498, 31650195973, 31758260495, 31865605061, 31972229669, 32078134319, 32183319011, 32287783749, 32391528536,
  32494553378, 32596858282, 32698443257, 32799308313, 32899453462, 32998878717, 33097584093, 33195569605, 33292835272, 33389381112,
  33485207146, 33580313396, 33674699885, 33768366637, 33861313679, 33953541037, 34045048740, 34135836817, 34225905299, 34315254218,
  34403883606, 34491793496, 34578983923, 34665454922, 34751206530, 34836238783, 34920551719, 35004145376, 35087019792, 35169175007,
  35250611059, 35331327989, 35411325836, 35490604640, 35569164441, 35647005279, 35724127194, 35800530225, 35876214411, 35951179790,
  36025426400, 36098954278, 36171763461, 36243853983, 36315225879, 36385879181, 36455813922, 36525030131, 36593527836, 36661307064,
  36728367840, 36794710186, 36860334122, 36925239665, 36989426831, 37052895632, 37115646077, 37177678173, 37238991921, 37299587321,
  37359464368, 37418623053, 37477063362, 37534785278, 37591788778, 37648073835, 37703640415, 37758488479, 37812617983, 37866028876,
  37918721100, 37970694590, 38021949273, 38072485070, 38122301893, 38171399644, 38219778218, 38267437498, 38314377358, 38360597661,
  38406098258, 38450878987, 38494939674, 38538280130, 38580900152, 38622799519, 38663977992, 38704435351, 38744171395, 38783185939,
  38821478814, 38859049868, 38895898964, 38932025986, 38967430829, 39002113402, 39036073629, 39069311448, 39101826810, 39133619680,
  39164690036, 39195037868, 39224663177, 39253565978, 39281746296, 39309204166, 39335939635, 39361952760, 39387243608, 39411812254,
  39435658783, 39458783289, 39481185875, 39502866649, 39523825730, 39544063242, 39563579317, 39582374093, 39600447715, 39617800334,
  39634432105, 39650343189, 39665533752, 39680003964, 39693753999, 39706784036, 39719094256, 39730684848, 39741556015, 39751707959,
  39761140886, 39769855001, 39777850510, 39785127619, 39791686534, 39797527461, 39802650609, 39807056186, 39810744398, 39813715448,
  39815969537, 39817506863, 39818327620, 39818432000, 39817820191, 39816492375, 39814448730, 39811689430, 39808214643, 39804024531,
  39799119250, 39793498950, 39787163777, 39780113870, 39772349361, 39763870372, 39754677016, 39744769397, 39734147611, 39722811742,
  39710761865, 39697998043, 39684520327, 39670328757, 39655423361, 39639804153, 39623471134, 39606424292, 39588663602, 39570189020,
  39551000489, 39531097934, 39510481264, 39489150370, 39467105125, 39444345384, 39420870980, 39396681727, 39371777418, 39346157824,
  39319822694, 39292771752, 39265004697, 39236521205, 39207320923, 39177403471, 39146768442, 39115415397, 39083343869, 39050553357,
  39017043327, 38982813210, 38947862400, 38912190253, 38875796083, 38838679164, 38800838724, 38762273947, 38722983967, 38682967867,
  38642224676, 38600753366, 38558552847, 38515621966, 38471959500, 38427564154, 38382434553, 38336569237, 38289966656, 38242625158,
  38194542982, 38145718247, 38096148936, 38045832879, 37994767732, 37942950940, 37890384627, 37837070960, 37783011987, 37728209594,
  37672665715, 37616382245, 37559361763, 37501605487, 37443115244, 37383892823, 37323939976, 37263258418, 37201849826, 37139715841,
  37076858065, 37013278017, 36948977226, 36883957182, 36818219337, 36751765106, 36684595866, 36616712908, 36548117533, 36478811003,
  36408794542, 36338069336, 36266636482, 36194497088, 36121652224, 36048102919, 35973850163, 35898894907, 35823238061, 35746880496,
  35669822988, 35592066327, 35513611262, 35434458500, 35354608707, 35274062507, 35192821156, 35110886428, 35028258688, 34944938371,
  34860925754, 34776221068, 34690824619, 34604736548, 34517956950, 34430486606, 34342325511, 34253473613, 34163930812, 34073696960,
  33982771859, 33891155261, 33798847000, 33705846724, 33612154031, 33517768464, 33422689652, 33326917028, 33230449970, 33133287944,
  33035430211, 32936876418, 32837625854, 32737677595, 32637030655, 32535683985, 32433636471, 32330887093, 32227434600, 32123277673,
  32018414921, 31912844880, 31806566185, 31699577220, 31591876289, 31483461617, 31374331608, 31264484456, 31153917864, 31042629866,
  30930618307, 30817880762, 30704415026, 30590218446, 30475288663, 30359622764, 30243218021, 30126071505, 30008180151, 29889540793,
  29770150105, 29650004589, 29529100628, 29407434453, 29285002134, 29161799590, 29037822521, 28913066631, 28787527230, 28661199420,
  28534078082, 28406157862, 28277433154, 28147898087, 28017546502, 27886371938, 27754367603, 27621526439, 27487840889, 27353302980,
  27217904284, 27081635871, 26944488262, 26806451368, 26667514420, 26527665921, 26386893453, 26245183610, 26102521841, 25958892249,
  25814277349, 25668657698, 25522011453, 25374313704, 25225534753, 25076280153, 24926557828, 24776354398, 24625650878, 24474455210,
  24322764514, 24170669485, 24017995822, 23864823811, 23711150441, 23556972658, 23402287368, 23247091432, 23091381669, 22935154852,
  22778401807, 22621125120, 22463321424, 22304987301, 22146119285, 21986713855, 21826761250, 21666264042, 21505218549, 21343621046,
  21181467725, 21018748264, 20855465222, 20691614635, 20527192447, 20362194550, 20196616769, 20030454860, 19863704508, 19696354398,
  19528407003, 19359857785, 19190702126, 19020935325, 18850552601, 18679636860, 18508256480, 18336230122, 18163567399, 17990248032,
  17816266521, 17641632653, 17466325340, 17290338788, 17113762115, 16936494127, 16758528644, 16579859390, 16400479928, 16220383702,
  16039564034, 15858031222, 15675761104, 15492746558, 15308980268, 15124472788, 14939198439, 14753149430, 14566336470, 14378732621,
  14190387076, 14001252976, 13811302066, 13620525340, 13428913520, 13236457110, 13043167220, 12849012938, 12653983984, 12458069816,
  12261259555, 12063564512, 11864950672, 11665406180, 11464918847, 11263510415, 11061151733, 10857777420, 10653428023, 10448077070,
  10241687445, 10034285009, 9825809601, 9616296645, 9405671745, 9193956103, 8981120927, 8767145394, 8552013595, 8335701256,
  8118182899, 7899439628, 7679447808, 7458182940, 7235621298, 7011730573, 6786506727, 6559894430, 6331861854, 6102375439,
  5871399452, 5638895698, 5404824398, 5169141996, 4931803067, 4692758272, 4451966165, 4209354882, 3964862624, 3718422363,
  3469960578, 3219396579, 2966641940, 2711598101, 2454159500, 2194195043, 1931563766, 1666103565, 1397624856, 1125905117,
  850672688, 571595790, 288253958, 0]

private def eVec130 : List Nat :=
[0, 6421400, 12829950, 19225526, 25608004, 31977260, 38333174, 44675624, 51004487, 57319644,
  63620974, 69908358, 76181677, 82440812, 88685646, 94916062, 101131942, 107333171, 113519632, 119691212,
  125847796, 131989269, 138115518, 144226431, 150321896, 156401801, 162466035, 168514487, 174547048, 180563609,
  186564061, 192548296, 198516207, 204467686, 210402627, 216320925, 222222474, 228107170, 233974910, 239825589,
  245659105, 251475356, 257274241, 263055658, 268819508, 274565690, 280294105, 286004656, 291697243, 297371771,
  303028142, 308666260, 314286030, 319887358, 325470148, 331034307, 336579744, 342106364, 347614077, 353102791,
  358572416, 364022862, 369454041, 374865863, 380258241, 385631087, 390984315, 396317838, 401631572, 406925431,
  412199332, 417453191, 422686925, 427900452, 433093690, 438266559, 443418978, 448550868, 453662149, 458752743,
  463822574, 468871562, 473899633, 478906710, 483892718, 488857583, 493801231, 498723588, 503624582, 508504142,
  513362196, 518198673, 523013503, 527806618, 532577948, 537327425, 542054983, 546760553, 551444071, 556105471,
  560744688, 565361658, 569956318, 574528604, 579078454, 583605808, 588110603, 592592781, 597052280, 601489043,
  605903011, 610294126, 614662331, 619007571, 623329788, 627628929, 631904938, 636157763, 640387349, 644593644,
  648776597, 652936155, 657072270, 661184890, 665273966, 669339450, 673381293, 677399448, 681393869, 685364510,
  689311323, 693234266, 697133294, 701008362, 704859428, 708686450, 712489386, 716268195, 720022836, 723753270,
  727459457, 731141358, 734798936, 738432153, 742040973, 745625359, 749185276, 752720688, 756231563, 759717865,
  763179561, 766616620, 770029010, 773416699, 776779657, 780117853, 783431259, 786719846, 789983586, 793222451,
  796436415, 799625452, 802789536, 805928643, 809042748, 812131828, 815195860, 818234821, 821248691, 824237449,
  827201073, 830139545, 833052846, 835940957, 838803860, 841641540, 844453978, 847241160, 850003071, 852739696,
  855451022, 858137035, 860797722, 863433073, 866043076, 868627720, 871186996, 873720893, 876229405, 878712522,
  881170237, 883602544, 886009437, 888390909, 890746957, 893077576, 895382762, 897662513, 899916826, 902145700,
  904349133, 906527125, 908679676, 910806787, 912908459, 914984694, 917035494, 919060863, 921060805, 923035324,
  924984424, 926908111, 928806392, 930679273, 932526761, 934348864, 936145590, 937916949, 939662949, 941383602,
  943078917, 944748906, 946393581, 948012953, 949607037, 951175844, 952719390, 954237688, 955730754, 957198603,
  958641251, 960058715, 961451012, 962818159, 964160176, 965477079, 966768889, 968035625, 969277308, 970493957,
  971685594, 972852242, 973993921, 975110654, 976202465, 977269377, 978311415, 979328601, 980320963, 981288524,
  982231311, 983149350, 984042668, 984911292, 985755250, 986574569, 987369279, 988139408, 988884986, 989606042,
  990302607, 990974711, 991622385, 992245661, 992844570, 993419145, 993969419, 994495423, 994997193, 995474762,
  995928163, 996357431, 996762602, 997143711, 997500792, 997833883, 998143020, 998428239, 998689580, 998927080,
  999140780, 999330720, 999496941, 999639486, 999758398, 999853719, 999925494, 999973769, 999998589, 1000000000,
  999978050, 999932786, 999864256, 999772510, 999657598, 999519569, 999358474, 999174365, 998967295, 998737314,
  998484477, 998208838, 997910450, 997589368, 997245647, 996879343, 996490513, 996079213, 995645499, 995189430,
  994711064, 994210459, 993687674, 993142768, 992575801, 991986833, 991375924, 990743135, 990088528, 989412164,
  988714104, 987994412, 987253149, 986490378, 985706163, 984900567, 984073654, 983225488, 982356133, 981465653,
  980554114, 979621581, 978668119, 977693794, 976698671, 975682817, 974646297, 973589178, 972511528, 971413412,
  970294897, 969156052, 967996943, 966817638, 965618205, 964398711, 963159224, 961899814, 960620547, 959321492,
  958002719, 956664295, 955306289, 953928771, 952531808, 951115471, 949679829, 948224950, 946750903, 945257760,
  943745588, 942214457, 940664437, 939095598, 937508009, 935901740, 934276860, 932633440, 930971548, 929291256,
  927592633, 925875749, 924140673, 922387476, 920616227, 918826996, 917019853, 915194869, 913352112, 911491653,
  909613561, 907717906, 905804759, 903874188, 901926263, 899961055, 897978632, 895979064, 893962421, 891928772,
  889878186, 887810733, 885726482, 883625502, 881507863, 879373633, 877222881, 875055676, 872872087, 870672183,
  868456033, 866223704, 863975266, 861710786, 859430333, 857133975, 854821835, 852494034, 850150691, 847791928,
  845417862, 843028612, 840624293, 838205022, 835770914, 833322084, 830858643, 828380705, 825888382, 823381783,
  820861019, 818326198, 815777430, 813214820, 810638476, 808048503, 805445006, 802828089, 800197856, 797554408,
  794897847, 792228275, 789545791, 786850495, 784142484, 781421858, 778688713, 775943145, 773185250, 770415123,
  767632858, 764838547, 762032285, 759214162, 756384271, 753542701, 750689542, 747824884, 744948814, 742061422,
  739162793, 736253015, 733332173, 730400352, 727457636, 724504110, 721539857, 718564958, 715579497, 712583553,
  709577209, 706560544, 703533636, 700496566, 697449411, 694392249, 691325157, 688248210, 685161486, 682065059,
  678959004, 675843394, 672718304, 669583806, 666439973, 663286877, 660124588, 656953177, 653772715, 650583272,
  647384915, 644177715, 640961738, 637737053, 634503727, 631261825, 628011414, 624752559, 621485326, 618209778,
  614925980, 611633995, 608333886, 605025716, 601709547, 598385439, 595053455, 591713654, 588366098, 585010845,
  581647955, 578277486, 574899497, 571514046, 568121190, 564720986, 561313490, 557898759, 554476849, 551047814,
  547611709, 544168589, 540718508, 537261519, 533797675, 530327029, 526849634, 523365541, 519874802, 516377468,
  512873590, 509363217, 505846401, 502323190, 498793634, 495257782, 491715682, 488167381, 484612929, 481052371,
  477485756, 473913129, 470334537, 466750026, 463159642, 459569258, 455978874, 452388490, 448798106, 445207722,
  441617338, 438026954, 434436570, 430846186, 427255802, 423665418, 420075034, 416484650, 412894266, 409303882,
  405713498, 402123114, 398532730, 394942346, 391351962, 387761578, 384171194, 380580810, 376990425, 373400040,
  369809655, 366219270, 362628885, 359038500, 355448115, 351857730, 348267345, 344676960, 341086575, 337496190,
  333905805, 330315420, 326725035, 323134650, 319544265, 315953880, 312363495, 308773110, 305182725, 301592340,
  298001955, 294411570, 290821185, 287230800, 283640415, 280050030, 276459645, 272869260, 269278875, 265688490,
  262098105, 258507720, 254917335, 251326950, 247736565, 244146180, 240555795, 236965410, 233375025, 229784640,
  226194255, 222603870, 219013485, 215423100, 211832715, 208242330, 204651945, 201061560, 197471175, 193880790,
  190290405, 186700020, 183109635, 179519250, 175928865, 172338480, 168748095, 165157710, 161567325, 157976940,
  154386555, 150796170, 147205785, 143615400, 140025015, 136434630, 132844245, 129253860, 125663475, 122073090,
  118482705, 114892320, 111301935, 107711550, 104121165, 100530780, 96940395, 93350010, 89759625, 86169240,
  82578855, 78988470, 75398085, 71807700, 68217315, 64626930, 61036545, 57446160, 53855775, 50265390,
  46675005, 43084620, 39494235, 35903850, 32313465, 28723080, 25132695, 21542310, 17951925, 14361540,
  10771155, 7180770, 3590385, 0]

private def u130 : List Nat :=
[0, 239016439, 477313383, 714890834, 951748795, 1187887266, 1423306248, 1658005744, 1891985756, 2125246283,
  2357787328, 2589608893, 2820710980, 3051093588, 3280756720, 3509700377, 3737924561, 3965429272, 4192214511, 4418280279,
  4643626578, 4868253407, 5092160767, 5315348658, 5537817082, 5759566037, 5980595524, 6200905542, 6420496092, 6639367171,
  6857518780, 7074950918, 7291663584, 7507656776, 7722930492, 7937484732, 8151319494, 8364434775, 8576830573, 8788506887,
  8999463715, 9209701053, 9419218899, 9628017250, 9836096105, 10043455459, 10250095310, 10456015655, 10661216490, 10865697814,
  11069459622, 11272501911, 11474824678, 11676427920, 11877311633, 12077475814, 12276920460, 12475645568, 12673651134, 12870937155,
  13067503628, 13263350550, 13458477919, 13652885730, 13846573981, 14039542670, 14231791795, 14423321352, 14614131339, 14804221755,
  14993592597, 15182243864, 15370175553, 15557387664, 15743880195, 15929653146, 16114706516, 16299040303, 16482654508, 16665549130,
  16847724171, 17029179629, 17209915506, 17389931802, 17569228519, 17747805659, 17925663222, 18102801211, 18279219628, 18454918476,
  18629897759, 18804157477, 18977697636, 19150518238, 19322619288, 19494000791, 19664662749, 19834605169, 20003828055, 20172331412,
  20340115246, 20507179564, 20673524370, 20839149671, 21004055474, 21168241786, 21331708614, 21494455963, 21656483842, 21817792258,
  21978381219, 22138250733, 22297400806, 22455831448, 22613542666, 22770534468, 22926806862, 23082359858, 23237193461, 23391307681,
  23544702525, 23697378001, 23849334118, 24000570883, 24151088302, 24300886383, 24449965133, 24598324559, 24745964667, 24892885464,
  25039086953, 25184569140, 25329332029, 25473375624, 25616699928, 25759304945, 25901190674, 26042357117, 26182804275, 26322532146,
  26461540728, 26599830017, 26737400011, 26874250702, 27010382083, 27145794146, 27280486880, 27414460274, 27547714315, 27680248986,
  27812064271, 27943160153, 28073536613, 28203193632, 28332131189, 28460349264, 28587847836, 28714626881, 28840686378, 28966026305,
  29090646639, 29214547358, 29337728440, 29460189863, 29581931603, 29702953640, 29823255953, 29942838521, 30061701324, 30179844342,
  30297267558, 30413970954, 30529954511, 30645218215, 30759762050, 30873586002, 30986690059, 31099074208, 31210738439, 31321682742,
  31431907110, 31541411534, 31650196009, 31758260531, 31865605097, 31972229705, 32078134355, 32183319047, 32287783785, 32391528573,
  32494553415, 32596858319, 32698443294, 32799308350, 32899453499, 32998878754, 33097584130, 33195569642, 33292835309, 33389381149,
  33485207184, 33580313434, 33674699923, 33768366675, 33861313717, 33953541075, 34045048778, 34135836855, 34225905337, 34315254256,
  34403883644, 34491793535, 34578983962, 34665454961, 34751206569, 34836238822, 34920551758, 35004145415, 35087019831, 35169175046,
  35250611098, 35331328028, 35411325875, 35490604679, 35569164480, 35647005318, 35724127234, 35800530265, 35876214451, 35951179830,
  36025426440, 36098954318, 36171763501, 36243854023, 36315225919, 36385879221, 36455813962, 36525030171, 36593527876, 36661307104,
  36728367880, 36794710226, 36860334162, 36925239705, 36989426872, 37052895673, 37115646118, 37177678214, 37238991962, 37299587362,
  37359464409, 37418623094, 37477063403, 37534785319, 37591788819, 37648073876, 37703640456, 37758488520, 37812618024, 37866028917,
  37918721141, 37970694631, 38021949314, 38072485111, 38122301934, 38171399685, 38219778259, 38267437539, 38314377399, 38360597702,
  38406098299, 38450879028, 38494939715, 38538280171, 38580900193, 38622799560, 38663978033, 38704435392, 38744171436, 38783185980,
  38821478855, 38859049909, 38895899005, 38932026027, 38967430870, 39002113443, 39036073670, 39069311489, 39101826851, 39133619721,
  39164690077, 39195037909, 39224663218, 39253566019, 39281746337, 39309204207, 39335939676, 39361952801, 39387243649, 39411812295,
  39435658824, 39458783330, 39481185916, 39502866690, 39523825771, 39544063283, 39563579358, 39582374134, 39600447756, 39617800375,
  39634432146, 39650343230, 39665533793, 39680004005, 39693754040, 39706784077, 39719094297, 39730684889, 39741556056, 39751708000,
  39761140927, 39769855042, 39777850551, 39785127660, 39791686575, 39797527502, 39802650650, 39807056227, 39810744439, 39813715489,
  39815969578, 39817506904, 39818327661, 39818432041, 39817820232, 39816492416, 39814448770, 39811689470, 39808214683, 39804024571,
  39799119290, 39793498990, 39787163817, 39780113910, 39772349401, 39763870412, 39754677056, 39744769437, 39734147651, 39722811782,
  39710761905, 39697998083, 39684520367, 39670328797, 39655423401, 39639804192, 39623471173, 39606424331, 39588663641, 39570189059,
  39551000528, 39531097973, 39510481303, 39489150409, 39467105164, 39444345423, 39420871019, 39396681766, 39371777457, 39346157863,
  39319822733, 39292771790, 39265004735, 39236521243, 39207320961, 39177403509, 39146768480, 39115415435, 39083343907, 39050553395,
  39017043365, 38982813248, 38947862438, 38912190291, 38875796120, 38838679201, 38800838761, 38762273984, 38722984004, 38682967904,
  38642224713, 38600753403, 38558552884, 38515622003, 38471959537, 38427564191, 38382434589, 38336569273, 38289966692, 38242625194,
  38194543018, 38145718283, 38096148972, 38045832915, 37994767768, 37942950976, 37890384663, 37837070995, 37783012022, 37728209629,
  37672665750, 37616382280, 37559361798, 37501605522, 37443115279, 37383892858, 37323940011, 37263258452, 37201849860, 37139715875,
  37076858099, 37013278051, 36948977260, 36883957216, 36818219371, 36751765140, 36684595900, 36616712941, 36548117566, 36478811036,
  36408794575, 36338069369, 36266636515, 36194497121, 36121652257, 36048102952, 35973850195, 35898894939, 35823238093, 35746880528,
  35669823020, 35592066359, 35513611294, 35434458532, 35354608739, 35274062538, 35192821187, 35110886459, 35028258719, 34944938402,
  34860925785, 34776221099, 34690824650, 34604736578, 34517956980, 34430486636, 34342325541, 34253473643, 34163930842, 34073696990,
  33982771889, 33891155290, 33798847029, 33705846753, 33612154060, 33517768493, 33422689681, 33326917057, 33230449999, 33133287972,
  33035430239, 32936876446, 32837625882, 32737677623, 32637030683, 32535684013, 32433636499, 32330887120, 32227434627, 32123277700,
  32018414948, 31912844907, 31806566212, 31699577247, 31591876316, 31483461643, 31374331634, 31264484482, 31153917890, 31042629892,
  30930618333, 30817880788, 30704415051, 30590218471, 30475288688, 30359622789, 30243218046, 30126071530, 30008180176, 29889540817,
  29770150129, 29650004613, 29529100652, 29407434477, 29285002158, 29161799614, 29037822545, 28913066654, 28787527253, 28661199443,
  28534078105, 28406157885, 28277433177, 28147898110, 28017546524, 27886371960, 27754367625, 27621526461, 27487840911, 27353303002,
  27217904306, 27081635892, 26944488283, 26806451389, 26667514441, 26527665942, 26386893474, 26245183631, 26102521861, 25958892269,
  25814277369, 25668657718, 25522011473, 25374313724, 25225534772, 25076280172, 24926557847, 24776354417, 24625650897, 24474455229,
  24322764533, 24170669503, 24017995840, 23864823829, 23711150459, 23556972676, 23402287386, 23247091450, 23091381686, 22935154869,
  22778401824, 22621125137, 22463321441, 22304987318, 22146119302, 21986713871, 21826761266, 21666264058, 21505218565, 21343621062,
  21181467741, 21018748280, 20855465237, 20691614650, 20527192462, 20362194565, 20196616784, 20030454875, 19863704522, 19696354412,
  19528407017, 19359857799, 19190702140, 19020935339, 18850552615, 18679636873, 18508256493, 18336230135, 18163567412, 17990248045,
  17816266534, 17641632666, 17466325352, 17290338800, 17113762127, 16936494139, 16758528656, 16579859402, 16400479940, 16220383713,
  16039564045, 15858031233, 15675761115, 15492746569, 15308980279, 15124472799, 14939198449, 14753149440, 14566336480, 14378732631,
  14190387086, 14001252986, 13811302075, 13620525349, 13428913529, 13236457119, 13043167229, 12849012947, 12653983993, 12458069824,
  12261259563, 12063564520, 11864950680, 11665406188, 11464918855, 11263510423, 11061151740, 10857777427, 10653428030, 10448077077,
  10241687452, 10034285016, 9825809608, 9616296651, 9405671751, 9193956109, 8981120933, 8767145400, 8552013601, 8335701262,
  8118182904, 7899439633, 7679447813, 7458182945, 7235621303, 7011730578, 6786506731, 6559894434, 6331861858, 6102375443,
  5871399456, 5638895702, 5404824402, 5169141999, 4931803070, 4692758275, 4451966168, 4209354885, 3964862627, 3718422366,
  3469960580, 3219396581, 2966641942, 2711598103, 2454159502, 2194195045, 1931563768, 1666103566, 1397624857, 1125905118,
  850672689, 571595791, 288253959, 0]

private def c170_out : List Nat :=
[0, 201470939, 402338067, 602601323, 802260647, 1001315980, 1199767262, 1397614434, 1594857437, 1791496212,
  1987530702, 2182960850, 2377786599, 2572007892, 2765624674, 2958636890, 3151044485, 3342847406, 3534045599, 3724639013,
  3914627596, 4104011297, 4292790066, 4480963853, 4668532611, 4855496292, 5041854849, 5227608236, 5412756409, 5597299323,
  5781236935, 5964569203, 6147296086, 6329417544, 6510933537, 6691844027, 6872148977, 7051848350, 7230942111, 7409430226,
  7587312661, 7764589384, 7941260364, 8117325570, 8292784973, 8467638545, 8641886258, 8815528087, 8988564006, 9160993991,
  9332818018, 9504036066, 9674648113, 9844654139, 10014054125, 10182848053, 10351035905, 10518617666, 10685593320, 10851962852,
  11017726250, 11182883500, 11347434591, 11511379513, 11674718255, 11837450809, 11999577167, 12161097321, 12322011265, 12482318994,
  12642020503, 12801115788, 12959604846, 13117487674, 13274764271, 13431434636, 13587498769, 13742956670, 13897808341, 14052053783,
  14205692998, 14358725990, 14511152761, 14662973316, 14814187659, 14964795795, 15114797729, 15264193466, 15412983013, 15561166375,
  15708743559, 15855714571, 16002079418, 16147838107, 16292990645, 16437537038, 16581477294, 16724811420, 16867539422, 17009661307,
  17151177081, 17292086751, 17432390322, 17572087800, 17711179190, 17849664497, 17987543725, 18124816877, 18261483956, 18397544965,
  18532999905, 18667848777, 18802091580, 18935728313, 19068758974, 19201183559, 19333002064, 19464214483, 19594820808, 19724821031,
  19854215142, 19983003130, 20111184981, 20238760679, 20365730208, 20492093549, 20617850681, 20743001580, 20867546221, 20991484577,
  21114816617, 21237542308, 21359661614, 21481174497, 21602080916, 21722380825, 21842074177, 21961160921, 22079641002, 22197514361,
  22314780935, 22431440658, 22547493458, 22662939260, 22777777984, 22892009545, 23005633852, 23118650809, 23231060315, 23342862261,
  23454056534, 23564643013, 23674621570, 23783992069, 23892754366, 24000908308, 24108453734, 24215390490, 24321718434, 24427437434,
  24532547370, 24637048132, 24740939617, 24844221731, 24946894388, 25048957510, 25150411028, 25251254880, 25351489011, 25451113374,
  25550127930, 25648532646, 25746327497, 25843512464, 25940087535, 26036052704, 26131407972, 26226153346, 26320288839, 26413814470,
  26506730263, 26599036249, 26690732464, 26781818951, 26872295757, 26962162935, 27051420541, 27140068638, 27228107292, 27315536573,
  27402356557, 27488567323, 27574168954, 27659161538, 27743545165, 27827319930, 27910485931, 27993043269, 28074992050, 28156332382,
  28237064376, 28317188145, 28396703806, 28475611480, 28553911289, 28631603356, 28708687807, 28785164771, 28861034377, 28936296757,
  29010952044, 29085000374, 29158441882, 29231276706, 29303504985, 29375126858, 29446142465, 29516551948, 29586355448, 29655553108,
  29724145069, 29792131474, 29859512465, 29926288185, 29992458775, 30058024377, 30122985132, 30187341181, 30251092663, 30314239716,
  30376782478, 30438721086, 30500055673, 30560786373, 30620913318, 30680436637, 30739356458, 30797672909, 30855386123, 30912496228,
  30969003351, 31024907614, 31080209136, 31134908034, 31189004421, 31242498404, 31295390091, 31347679585, 31399366985, 31450452385,
  31500935874, 31550817536, 31600097449, 31648775688, 31696852321, 31744327411, 31791201014, 31837473182, 31883143959, 31928213384,
  31972681489, 32016548299, 32059813834, 32102478108, 32144541126, 32186002886, 32226863378, 32267122583, 32306780475, 32345837018,
  32384292168, 32422145872, 32459398066, 32496048678, 32532097626, 32567544816, 32602390145, 32636633499, 32670274754, 32703313773,
  32735750407, 32767584496, 32798815866, 32829444331, 32859469690, 32888891731, 32917710226, 32945924933, 32973535594, 33000541936,
  33026943671, 33052740493, 33077932080, 33102518091, 33126498168, 33149871933, 33172638989, 33194798919, 33216351285, 33237295627,
  33257631463, 33277358286, 33296475566, 33314982747, 33332879245, 33350164450, 33366837722, 33382898390, 33398345753, 33413179075,
  33427397586, 33441000478, 33453986903, 33466355973, 33478106755, 33489238269, 33499749485, 33509639319, 33518906629, 33527550209,
  33535568785, 33542961007, 33549725440, 33555860554, 33561364711, 33566236141, 33570476285, 33574086565, 33577068746, 33579424744,
  33581155908, 33582263568, 33582749011, 33582613530, 33581858400, 33580484877, 33578494199, 33575887560, 33572666160, 33568831181,
  33564383787, 33559325122, 33553656286, 33547378334, 33540492355, 33532999473, 33524900686, 33516196945, 33506889292, 33496978723,
  33486466243, 33475352979, 33463639841, 33451327690, 33438417399, 33424909878, 33410805960, 33396106459, 33380812170, 33364923868,
  33348442310, 33331368262, 33313702471, 33295445634, 33276598429, 33257161545, 33237135650, 33216521456, 33195319591, 33173530569,
  33151154946, 33128193260, 33104646577, 33080514932, 33055798833, 33030498766, 33004615197, 32978148572, 32951099314, 32923467825,
  32895254487, 32866459625, 32837083576, 32807126658, 32776589165, 32745471369, 32713773520, 32681495809, 32648638441, 32615201599,
  32581185441, 32546590103, 32511415660, 32475662200, 32439329789, 32402418467, 32364928250, 32326859130, 32288211073, 32248984022,
  32209177851, 32168792451, 32127827686, 32086283394, 32044159386, 32001455446, 31958171848, 31914309266, 31869867302, 31824845618,
  31779243759, 31733061240, 31686297635, 31638952399, 31591024954, 31542515250, 31493422643, 31443746455, 31393485977, 31342640464,
  31291209138, 31239191186, 31186585860, 31133392274, 31079609507, 31025236599, 30970272657, 30914716644, 30858567481, 30801824160,
  30744485520, 30686550696, 30628018552, 30568887794, 30509157080, 30448825023, 30387890188, 30326351214, 30264206565, 30201454654,
  30138093842, 30074122435, 30009538815, 29944341174, 29878527644, 29812096297, 29745045344, 29677372835, 29609076446, 29540154105,
  29470603598, 29400422504, 29329608569, 29258159198, 29186072020, 29113344239, 29039973200, 28965956096, 28891290012, 28815971956,
  28739998813, 28663367334, 28586074179, 28508115888, 28429488876, 28350189441, 28270213711, 28189557814, 28108217574, 28026188652,
  27943466537, 27860046534, 27775923750, 27691093087, 27605549220, 27519286587, 27432299368, 27344581534, 27256126666, 27166928019,
  27076978493, 26986270596, 26894796403, 26802547514, 26709514998, 26615689352, 26521060355, 26425617014, 26329347443, 26232238704,
  26134276618, 26035445478, 25935727697, 25835103277, 25733548151, 25631605224, 25529272756, 25426610586, 25323645960, 25220284456,
  25116524272, 25012359320, 24907792024, 24802820525, 24697442942, 24591657376, 24485457518, 24378845820, 24271820322, 24164379041,
  24056519976, 23948236582, 23839522228, 23730383958, 23620828898, 23510836436, 23400399715, 23289535281, 23178236243, 23066505139,
  22954363660, 22841776030, 22728735105, 22615243377, 22501308273, 22386917588, 22272068892, 22156759717, 22040987585, 21924749976,
  21808049444, 21690883441, 21573244213, 21455129104, 21336540702, 21217476318, 21097943873, 20977929984, 20857415665, 20736408854,
  20614906668, 20492999799, 20370513944, 20247529387, 20124043112, 20000052064, 19875553144, 19750543211, 19625019080, 19498977522,
  19372409358, 19245317173, 19117697594, 18989547202, 18860862525, 18731640040, 18601869982, 18471554919, 18340691166, 18209274994,
  18077302591, 17944763630, 17811660667, 17677989734, 17543746770, 17408927663, 17273528233, 17137544233, 17000971342, 16863798240,
  16726027397, 16587654269, 16448674232, 16309082581, 16168874529, 16028132977, 15886926298, 15745073147, 15602583132, 15459435967,
  15315626146, 15171163450, 15026026785, 14880210351, 14733803258, 14586704307, 14438907310, 14290405984, 14141193884, 13991264447,
  13840610987, 13689243795, 13537138699, 13384288570, 13230686083, 13076341784, 12921229984, 12765342883, 12608691179, 12451247925,
  12293062304, 12134087445, 11974295083, 11813676200, 11652221507, 11489921496, 11326787264, 11162787886, 10997913069, 10832152257,
  10665494555, 10497951260, 10329488342, 10160093929, 9989755816, 9818495727, 9646284493, 9473056713, 9298852915, 9123646606,
  8947400649, 8770140881, 8591807117, 8412434757, 8231949380, 8050372158, 7867674272, 7683834867, 7498838002, 7312659369,
  7125273455, 6936661324, 6746799301, 6555662843, 6363228180, 6169462951, 5974363067, 5777873140, 5579961280, 5380593863,
  5179735084, 4977346669, 4773388754, 4567817691, 4360587952, 4151650085, 3940962519, 3728453249, 3514060318, 3297716520,
  3079348127, 2858874215, 2636206082, 2411244841, 2183884541, 1953993611, 1721430488, 1486032302, 1247608445, 1005934963,
  760738048, 511682339, 258340208, 0]

private def c171_out : List Nat :=
[0, 198947690, 397298572, 595052614, 792209785, 988770054, 1184733391, 1380099766, 1574869149, 1769041510,
  1962616821, 2155595052, 2347976175, 2539760163, 2730946988, 2921536623, 3111529042, 3300924220, 3489722131, 3677922750,
  3865526054, 4052532019, 4238940623, 4424751844, 4609965660, 4794582050, 4978600995, 5162022475, 5344846472, 5527072968,
  5708701946, 5889733390, 6070167285, 6250003615, 6429242367, 6607883528, 6785927085, 6963373027, 7140221342, 7316472022,
  7492125056, 7667180437, 7841638157, 8015498209, 8188760588, 8361425288, 8533492305, 8704961636, 8875833278, 9046107229,
  9215783488, 9384862054, 9553342928, 9721226111, 9888511606, 10055199414, 10221289540, 10386781987, 10551676761, 10715973867,
  10879673311, 11042775100, 11205279242, 11367185745, 11528494618, 11689205870, 11849319512, 12008835555, 12167754009, 12326074887,
  12483798202, 12640923966, 12797452193, 12953382897, 13108716093, 13263451795, 13417590019, 13571130781, 13724074097, 13876419983,
  14028168456, 14179319533, 14329873231, 14479829568, 14629188561, 14777950228, 14926114587, 15073681655, 15220651450, 15367023990,
  15512799293, 15657977377, 15802558258, 15946541955, 16089928484, 16232717862, 16374910105, 16516505230, 16657503252, 16797904186,
  16937708046, 17076914847, 17215524602, 17353537324, 17490953025, 17627771716, 17763993407, 17899618107, 18034645825, 18169076568,
  18302910342, 18436147152, 18568787002, 18700829894, 18832275829, 18963124806, 19093376823, 19223031876, 19352089960, 19480551067,
  19608415188, 19735682312, 19862352425, 19988425512, 20113901555, 20238780534, 20363062426, 20486747205, 20609834843, 20732325310,
  20854218571, 20975514589, 21096213324, 21216314733, 21335818768, 21454725378, 21573034508, 21690746099, 21807860089, 21924376410,
  22040294990, 22155615752, 22270338614, 22384463489, 22497990284, 22610918901, 22723249235, 22834981175, 22946114603, 23056649394,
  23166585415, 23275922525, 23384660575, 23492799405, 23600338865, 23707278814, 23813619120, 23919359661, 24024500327, 24129041017,
  24232981637, 24336322102, 24439062333, 24541202260, 24642741820, 24743680957, 24844019622, 24943757774, 25042895379, 25141432408,
  25239368839, 25336704658, 25433439855, 25529574427, 25625108378, 25720041716, 25814374456, 25908106617, 26001238224, 26093769308,
  26185699906, 26277030060, 26367759816, 26457889225, 26547418342, 26636347228, 26724675946, 26812404565, 26899533156, 26986061796,
  27071990564, 27157319543, 27242048819, 27326178483, 27409708627, 27492639348, 27574970746, 27656702923, 27737835983, 27818370034,
  27898305185, 27977641551, 28056379245, 28134518384, 28212059087, 28289001473, 28365345663, 28441091781, 28516239952, 28590790301,
  28664742956, 28738098044, 28810855694, 28883016036, 28954579200, 29025545317, 29095914518, 29165686934, 29234862697, 29303441937,
  29371424786, 29438811374, 29505601832, 29571796289, 29637394875, 29702397717, 29766804943, 29830616678, 29893833048, 29956454175,
  30018480182, 30079911188, 30140747312, 30200988669, 30260635374, 30319687542, 30378145291, 30436008736, 30493277989, 30549953158,
  30606034348, 30661521662, 30716415196, 30770715045, 30824421302, 30877534054, 30930053386, 30981979376, 31033312098, 31084051622,
  31134198010, 31183751322, 31232711611, 31281078924, 31328853302, 31376034781, 31422623390, 31468619152, 31514022084, 31558832195,
  31603049490, 31646673966, 31689705613, 31732144414, 31773990342, 31815243363, 31855903435, 31895970507, 31935444518, 31974325400,
  32012613073, 32050307449, 32087408431, 32123915909, 32159829764, 32195149867, 32229876079, 32264008246, 32297546205, 32330489779,
  32362838780, 32394593006, 32425752241, 32456316258, 32486284814, 32515657651, 32544434497, 32572615065, 32600199051, 32627186135,
  32653575980, 32679368231, 32704562516, 32729158443, 32753155600, 32776553557, 32799351862, 32821550042, 32843147602, 32864144022,
  32884538759, 32904331243, 32923520880, 32942107046, 32960089089, 32977466328, 32994238049, 33010403506, 33025961917, 33040912465,
  33055254291, 33068986498, 33082108143, 33094618238, 33106515745, 33117799572, 33128468569, 33138521524, 33147957158, 33156774115,
  33164970956, 33172546148, 33179498051, 33185824895, 33191528076, 33196608975, 33201068952, 33204909710, 33208133102, 33210740417,
  33212732927, 33214111860, 33214878451, 33215033917, 33214579457, 33213516252, 33211845440, 33209568165, 33206685554, 33203198715,
  33199108739, 33194416672, 33189123514, 33183230301, 33176738105, 33169647871, 33161960498, 33153676977, 33144798253, 33135325280,
  33125259133, 33114600672, 33103350709, 33091510068, 33079079610, 33066060120, 33052452364, 33038257090, 33023475026, 33008106881,
  32992153376, 32975615211, 32958493039, 32940787491, 32922499212, 32903628825, 32884176998, 32864144315, 32843531247, 32822338308,
  32800565992, 32778215320, 32755286289, 32731779365, 32707694993, 32683033598, 32657795584, 32631981335, 32605591214, 32578625563,
  32551084668, 32522968828, 32494278322, 32465013406, 32435174314, 32404761259, 32373774396, 32342213893, 32310079896, 32277372528,
  32244091889, 32210238019, 32175810971, 32140810776, 32105237441, 32069090948, 32032371255, 31995078296, 31957211979, 31918772147,
  31879758659, 31840171347, 31800010018, 31759274451, 31717964401, 31676080106, 31633622205, 31590590272, 31546983940, 31502802724,
  31458046111, 31412713649, 31366804763, 31320318849, 31273255827, 31225615026, 31177395743, 31128597242, 31079218754, 31029259475,
  30978718568, 30927595260, 30875888642, 30823597768, 30770721655, 30717259388, 30663209906, 30608572109, 30553344966, 30497527294,
  30441118206, 30384116545, 30326520995, 30268330196, 30209542742, 30150157178, 30090172123, 30029586024, 29968397276, 29906604222,
  29844205151, 29781198428, 29717582229, 29653354671, 29588513810, 29523057841, 29456984798, 29390292346, 29322978400, 29255040731,
  29186476907, 29117284660, 29047461386, 28977004700, 28905911798, 28834180016, 28761806536, 28688788435, 28615122714, 28540806249,
  28465835786, 28390207979, 28313919362, 28236966347, 28159345227, 28081052129, 28002083177, 27922434194, 27842100842, 27761078611,
  27679362808, 27596948544, 27513830725, 27430004032, 27345462910, 27260201549, 27174213928, 27087493641, 27000033957, 26911827791,
  26822867669, 26733145687, 26642653469, 26551382109, 26459322134, 26366463357, 26272794822, 26178304685, 26082980057, 25986806814,
  25889769315, 25791850047, 25693029100, 25593282518, 25493149867, 25392629415, 25291719422, 25190479727, 25088937576, 24986998547,
  24884660838, 24781918361, 24678773540, 24575224516, 24471269408, 24366906317, 24262128934, 24156939711, 24051336688, 23945317882,
  23838881292, 23732020373, 23624728495, 23517012700, 23408880115, 23300310129, 23191295883, 23081853924, 22971977361, 22861668732,
  22750949728, 22639784573, 22528166123, 22416096870, 22303584241, 22190616031, 22077189810, 21963303110, 21848953453, 21734138319,
  21618860262, 21503116734, 21386899981, 21270207347, 21153041420, 21035399511, 20917289541, 20798698127, 20679606283, 20560021947,
  20439942236, 20319457842, 20198394462, 20076832380, 19954768580, 19832200007, 19709123562, 19585536104, 19461434448, 19336815365,
  19211669676, 19085999966, 18959802863, 18833074946, 18705812744, 18578012735, 18449665152, 18320772564, 18191331286, 18061337589,
  17930787661, 17799671175, 17667990687, 17535742229, 17402921740, 17269525108, 17135548154, 17000986629, 16865836213, 16730085586,
  16593737218, 16456786565, 16319229003, 16181059827, 16042274250, 15902955173, 15763170969, 15622740293, 15481672753, 15339948063,
  15197560717, 15054520496, 14910806306, 14766412347, 14621427729, 14475751253, 14329376731, 14182297880, 14034508255, 13886001293,
  13736770308, 13586825591, 13436142971, 13284715317, 13132535305, 12979613481, 12825924156, 12671459530, 12516230301, 12360209522,
  12203446376, 12045893992, 11887524105, 11728327697, 11568295479, 11407417943, 11245706186, 11083129284, 10919676942, 10755338605,
  10590103378, 10423982558, 10256942115, 10088970177, 9920054539, 9750216925, 9579428166, 9407622861, 9234841538, 9061057704,
  8886234222, 8710396929, 8533485640, 8355535755, 8176472853, 7996318106, 7815042695, 7632625765, 7449051375, 7264295217,
  7078331778, 6891142122, 6702702574, 6512988591, 6321976403, 6129633649, 5935956240, 5740888788, 5544399404, 5346454462,
  5147018158, 4946052218, 4743516778, 4539368190, 4333560926, 4126045534, 3916780443, 3705693648, 3492723192, 3277801869,
  3060855952, 2841804515, 2620558857, 2397020091, 2171082266, 1942613811, 1711473163, 1477497452, 1240496070, 1000245063,
  756470623, 508837389, 256917733, 0]

private def c172_m0 : List Nat :=
[0, 197191558, 393791182, 589798857, 785214569, 980038306, 1174270053, 1367909798, 1560957528, 1753413231,
  1945276895, 2136548509, 2327228061, 2517315541, 2706810939, 2895714245, 3084025449, 3271744543, 3458871519, 3645406369,
  3831349087, 4016699665, 4201458098, 4385624380, 4569198507, 4752180475, 4934570280, 5116367919, 5297573390, 5478186692,
  5658207824, 5837636786, 6016473578, 6194718202, 6372370659, 6549430952, 6725899084, 6901775059, 7077058882, 7251750558,
  7425850093, 7599357494, 7772272768, 7944595924, 8116326970, 8287465915, 8458012770, 8627967545, 8797330252, 8966100903,
  9134279511, 9301866089, 9468860651, 9635263212, 9801073786, 9966292390, 10130919040, 10294953753, 10458396547, 10621247439,
  10783506448, 10945173593, 11106248894, 11266732371, 11426624045, 11585923936, 11744632066, 11902748458, 12060273133, 12217206114,
  12373547425, 12529297089, 12684455130, 12839021572, 12992996439, 13146379756, 13299171548, 13451371839, 13602980655, 13753998021,
  13904423963, 14054258506, 14203501675, 14352153495, 14500213992, 14647683191, 14794561117, 14940847795, 15086543249, 15231647504,
  15376160584, 15520082512, 15663413312, 15806153007, 15948301619, 16089859170, 16230825681, 16371201173, 16510985666, 16650179180,
  16788781732, 16926793340, 17064214021, 17201043791, 17337282664, 17472930653, 17607987772, 17742454031, 17876329440, 18009614008,
  18142307742, 18274410648, 18405922729, 18536843988, 18667174426, 18796914042, 18926062832, 19054620792, 19182587914, 19309964189,
  19436749605, 19562944149, 19688547804, 19813560551, 19937982369, 20061813233, 20185053116, 20307701987, 20429759813, 20551226557,
  20672102178, 20792386633, 20912079874, 21031181850, 21149692505, 21267611779, 21384939608, 21501675923, 21617820651, 21733373712,
  21848335023, 21962704493, 22076482028, 22189667525, 22302260877, 22414261969, 22525670678, 22636486875, 22746710422, 22856341173,
  22965378971, 23073823670, 23181675131, 23288933224, 23395597828, 23501668831, 23607146134, 23712029644, 23816319277, 23920014955,
  24023116609, 24125624176, 24227537601, 24328856835, 24429581836, 24529712569, 24629249006, 24728191124, 24826538906, 24924292343,
  25021451430, 25118016168, 25213986564, 25309362631, 25404144386, 25498331852, 25591925057, 25684924034, 25777328822, 25869139464,
  25960356008, 26050978507, 26141007016, 26230441596, 26319282312, 26407529232, 26495182428, 26582241975, 26668707951, 26754580439,
  26839859525, 26924545297, 27008637846, 27092137267, 27175043657, 27257357116, 27339077746, 27420205652, 27500740940, 27580683721,
  27660034106, 27738792207, 27816958139, 27894532018, 27971513961, 28047904086, 28123702514, 28198909366, 28273524764, 28347548831,
  28420981690, 28493823465, 28566074281, 28637734263, 28708803536, 28779282225, 28849170456, 28918468353, 28987176040, 29055293642,
  29122821282, 29189759082, 29256107165, 29321865651, 29387034661, 29451614313, 29515604724, 29579006010, 29641818284, 29704041659,
  29765676245, 29826722150, 29887179480, 29947048342, 30006328845, 30065021096, 30123125198, 30180641251, 30237569351, 30293909591,
  30349662060, 30404826843, 30459404023, 30513393680, 30566795888, 30619610717, 30671838232, 30723478493, 30774531553, 30824997462,
  30874876264, 30924167997, 30972872692, 31020990376, 31068521069, 31115464783, 31161821526, 31207591298, 31252774094, 31297369902,
  31341378703, 31384800469, 31427635164, 31469882744, 31511543158, 31552616346, 31593102237, 31633000753, 31672311806, 31711035298,
  31749171121, 31786719158, 31823679280, 31860051349, 31895835215, 31931030717, 31965637682, 31999655925, 32033085247, 32065925439,
  32098176276, 32129837522, 32160908925, 32191390220, 32221281125, 32250581345, 32279290568, 32307408466, 32334934695, 32361868891,
  32388210674, 32413959645, 32439115386, 32463677458, 32487645403, 32511018740, 32533796968, 32555979560, 32577565967, 32598555614,
  32618947899, 32638742194, 32657937842, 32676534156, 32694530417, 32711925875, 32728719744, 32744911202, 32760499389, 32775483403,
  32789862299, 32803635086, 32816800725, 32829358122, 32841306128, 32852643531, 32863369051, 32873481334, 32882978944, 32891860351,
  32900123920, 32907767885, 32914793614, 32921202457, 32926995746, 32932174795, 32936741259, 32940696940, 32944043082, 32946780911,
  32948911610, 32950436370, 32951356364, 32951672747, 32951386656, 32950499185, 32949011437, 32946924495, 32944239426, 32940957278,
  32937079056, 32932605720, 32927538265, 32921877722, 32915624996, 32908780947, 32901346527, 32893322641, 32884710204, 32875510252,
  32865723607, 32855351044, 32844393349, 32832851346, 32820725784, 32808017393, 32794726884, 32780854949, 32766402263, 32751369511,
  32735757359, 32719566424, 32702797305, 32685450612, 32667526935, 32649026907, 32629951080, 32610299893, 32590073827, 32569273344,
  32547899432, 32525952058, 32503431656, 32480338641, 32456673408, 32432436331, 32407627763, 32382248038, 32356297467, 32329776309,
  32302684833, 32275023290, 32246791907, 32217990892, 32188620429, 32158680645, 32128171682, 32097093659, 32065446673, 32033230798,
  32000446047, 31967092449, 31933170009, 31898678708, 31863618504, 31827989330, 31791791096, 31755023687, 31717686922, 31679780636,
  31641304638, 31602258712, 31562642616, 31522456081, 31481699322, 31440372950, 31398476518, 31356009638, 31312971806, 31269362488,
  31225181211, 31180427382, 31135100378, 31089200097, 31042725850, 30995676915, 30948052539, 30899851935, 30851074282, 30801718726,
  30751784477, 30701270610, 30650176163, 30598500137, 30546241600, 30493399477, 30439972654, 30385960084, 30331360571, 30276173211,
  30220396834, 30164030111, 30107071668, 30049520087, 29991373902, 29932631719, 29873291974, 29813353051, 29752813282, 29691670947,
  29629924400, 29567571807, 29504611276, 29441040854, 29376858728, 29312062924, 29246651099, 29180621161, 29113970875, 29046697803,
  28978799671, 28910273870, 28841118010, 28771329283, 28700905021, 28629842404, 28558138506, 28485790326, 28412794739, 28339148490,
  28264848233, 28189890503, 28114271714, 28037988161, 27961035973, 27883411278, 27805109904, 27726127518, 27646459617, 27566101516,
  27485048335, 27403294989, 27320836171, 27237666339, 27153779695, 27069170235, 26983831569, 26897756986, 26810939422, 26723371425,
  26635045118, 26545952152, 26456083652, 26365430179, 26273981584, 26181726954, 26088654492, 25994751362, 25900003500, 25804395332,
  25707909425, 25610525962, 25512221102, 25413531877, 25314456583, 25214993488, 25115140852, 25014958514, 24914473719, 24813592047,
  24712311695, 24610626574, 24508539110, 24406047443, 24303149692, 24199843957, 24096123931, 23991992065, 23887446399, 23782484950,
  23677105717, 23571302155, 23465067633, 23358409195, 23251333967, 23143821337, 23035864447, 22927479845, 22818660638, 22709409366,
  22599747719, 22489639921, 22379078828, 22268066931, 22156611659, 22044700806, 21932331942, 21819502598, 21706210297, 21592452520,
  21478231820, 21363545649, 21248386253, 21132750976, 21016642406, 20900057854, 20783005241, 20665471184, 20547436696, 20428909717,
  20309887363, 20190460326, 20070454303, 19949949577, 19828943134, 19707431917, 19585412829, 19462882728, 19339838429, 19216276702,
  19092188370, 18967576016, 18842436269, 18716765708, 18590560863, 18463818210, 18336527984, 18208692753, 18080308832, 17951372492,
  17821879921, 17691820792, 17561197661, 17430006559, 17298243427, 17165904152, 17032984554, 16899480386, 16765387326, 16630694056,
  16495403044, 16359509747, 16223009541, 16085897721, 15948169501, 15809907781, 15671180934, 15531807615, 15391797431, 15251130098,
  15109800109, 14967817245, 14825160412, 14681823810, 14537896549, 14393277430, 14247960265, 14101938770, 13955206502, 13807756896,
  13659583268, 13510695907, 13361070643, 13210700346, 13059577691, 12907713224, 12755081255, 12601673985, 12447502113, 12292538691,
  12136832901, 11980337874, 11823025343, 11664886292, 11505911431, 11346091252, 11185436852, 11023917306, 10861522320, 10698241339,
  10534063469, 10369000006, 10203016920, 10036102339, 9868244058, 9699463801, 9529732399, 9358984451, 9187260485, 9014534007,
  8840767882, 8665987945, 8490134013, 8313241485, 8135235939, 7956138549, 7775920494, 7594560921, 7412043888, 7228345087,
  7043439005, 6857306706, 6669924515, 6481267889, 6291313058, 6100027661, 5907407609, 5713397514, 5517965486, 5321077901,
  5122698953, 4922790370, 4721312287, 4518221056, 4313471149, 4107013114, 3898805379, 3688775941, 3476862842, 3262998875,
  3047110314, 2829116233, 2608927931, 2386446522, 2161566054, 1934154955, 1704071664, 1471153310, 1235209285, 996015635,
  753298552, 506722675, 255860376, 0]

private def c172_out : List Nat :=
[0, 197186492, 393781063, 589783699, 785194386, 980013111, 1174239861, 1367874622, 1560917383, 1753368131,
  1945226854, 2136493541, 2327168181, 2517250763, 2706741277, 2895639714, 3083946064, 3271660319, 3458782471, 3645312512,
  3831250435, 4016596234, 4201349903, 4385511436, 4569080829, 4752058079, 4934443181, 5116236133, 5297436933, 5478045579,
  5658062071, 5837486409, 6016318593, 6194558624, 6372206505, 6549262238, 6725725826, 6901597273, 7076876584, 7251563765,
  7425658821, 7599161760, 7772072588, 7944391314, 8116117947, 8287252496, 8457794972, 8627745385, 8797103747, 8965870070,
  9134044367, 9301626651, 9468616936, 9635015237, 9800821569, 9966035948, 10130658390, 10294688913, 10458127534, 10620974271,
  10783229142, 10944892167, 11105963366, 11266442758, 11426330365, 11585626207, 11744330306, 11902442684, 12059963364, 12216892368,
  12373229720, 12528975443, 12684129561, 12838692098, 12992663078, 13146042527, 13298830469, 13451026929, 13602631932, 13753645504,
  13904067670, 14053898455, 14203137885, 14351785985, 14499842780, 14647308296, 14794182558, 14940465590, 15086157417, 15231258064,
  15375767555, 15519685913, 15663013162, 15805749325, 15947894424, 16089448481, 16230411517, 16370783554, 16510564611, 16649754707,
  16788353861, 16926362090, 17063779411, 17200605840, 17336841392, 17472486080, 17607539916, 17742002912, 17875875078, 18009156422,
  18141846952, 18273946673, 18405455589, 18536373703, 18666701015, 18796437524, 18925583227, 19054138119, 19182102193, 19309475440,
  19436257848, 19562449403, 19688050089, 19813059887, 19937478776, 20061306731, 20184543724, 20307189725, 20429244701, 20550708615,
  20671581426, 20791863091, 20911553562, 21030652788, 21149160713, 21267077277, 21384402416, 21501136061, 21617278139, 21732828570,
  21847787271, 21962154152, 22075929117, 22189112065, 22301702887, 22413701469, 22525107689, 22635921417, 22746142515, 22855770837,
  22964806227, 23073248537, 23181097630, 23288353375, 23395015651, 23501084346, 23606559361, 23711440604, 23815727989, 23919421440,
  24022520887, 24125026268, 24226937527, 24328254615, 24428977490, 24529106118, 24628640469, 24727580521, 24825926258, 24923677670,
  25020834752, 25117397505, 25213365936, 25308740058, 25403519889, 25497705451, 25591296772, 25684293885, 25776696829, 25868505647,
  25959720388, 26050341103, 26140367849, 26229800686, 26318639678, 26406884894, 26494536406, 26581594289, 26668058622, 26753929487,
  26839206969, 26923891157, 27007982142, 27091480019, 27174384885, 27256696840, 27338415986, 27419542427, 27500076270, 27580017626,
  27659366605, 27738123320, 27816287886, 27893860418, 27970841034, 28047229852, 28123026993, 28198232577, 28272846727, 28346869565,
  28420301215, 28493141800, 28565391446, 28637050277, 28708118419, 28778595996, 28848483134, 28917779957, 28986486590, 29054603157,
  29122129781, 29189066585, 29255413690, 29321171218, 29386339288, 29450918019, 29514907529, 29578307932, 29641119343, 29703341874,
  29764975635, 29826020734, 29886477277, 29946345370, 30005625123, 30064316643, 30122420032, 30179935391, 30236862816, 30293202400,
  30348954231, 30404118395, 30458694975, 30512684050, 30566085695, 30618899979, 30671126967, 30722766719, 30773819289, 30824284726,
  30874163074, 30923454371, 30972158649, 31020275934, 31067806245, 31114749596, 31161105994, 31206875439, 31252057926, 31296653443,
  31340661970, 31384083480, 31426917937, 31469165297, 31510825509, 31551898512, 31592384236, 31632282603, 31671593524, 31710316901,
  31748452627, 31786000584, 31822960644, 31859332668, 31895116507, 31930311999, 31964918971, 31998937238, 32032366602, 32065206852,
  32097457765, 32129119104, 32160190617, 32190672038, 32220563087, 32249863467, 32278572867, 32306690959, 32334217398, 32361151821,
  32387493848, 32413243080, 32438399098, 32462961464, 32486929719, 32510303383, 32533081954, 32555264906, 32576851689, 32597841728,
  32618234421, 32638029140, 32657225228, 32675821998, 32693818732, 32711214679, 32728009053, 32744201032, 32759789755, 32774774321,
  32789153785, 32802927156, 32816093394, 32828651407, 32840600044, 32851938093, 32862664275, 32872777236, 32882275539, 32891157655,
  32899421947, 32907066651, 32914093135, 32920502748, 32926296822, 32931476671, 32936043949, 32940000459, 32943347445, 32946086132,
  32948217704, 32949743352, 32950664248, 32950981547, 32950696387, 32949809861, 32948323071, 32946237102, 32943553020, 32940271873,
  32936394665, 32931922357, 32926855943, 32921196455, 32914944797, 32908101830, 32900668504, 32892645726, 32884034410, 32874835592,
  32865050094, 32854678691, 32843722169, 32832181352, 32820056988, 32807349807, 32794060521, 32780189822, 32765738384, 32750706892,
  32735096013, 32718906363, 32702138541, 32684793156, 32666870800, 32648372105, 32629297623, 32609647792, 32589423094, 32568623991,
  32547251470, 32525305498, 32502786510, 32479694921, 32456031124, 32431795494, 32406988385, 32381610129, 32355661039, 32329141372,
  32302051399, 32274391369, 32246161510, 32217362029, 32187993111, 32158054884, 32127547488, 32096471042, 32064825643, 32032611366,
  31999828223, 31966476243, 31932555431, 31898065768, 31863007212, 31827379697, 31791183131, 31754417400, 31717082322, 31679177733,
  31640703442, 31601659233, 31562044864, 31521860065, 31481105052, 31439780435, 31397885767, 31355420660, 31312384610, 31268777084,
  31224597608, 31179845589, 31134520404, 31088621951, 31042149541, 30995102452, 30947479931, 30899281190, 30850505409, 30801151734,
  30751219375, 30700707406, 30649614865, 30597940754, 30545684140, 30492843949, 30439419065, 30385408443, 30330810886, 30275625491,
  30219851086, 30163486343, 30106529889, 30048980305, 29990836124, 29932095954, 29872758229, 29812821334, 29752283601, 29691143310,
  29629398814, 29567048280, 29504089815, 29440521468, 29376341423, 29311547708, 29246137980, 29180110146, 29113461971, 29046191017,
  28978295011, 28909771342, 28840617622, 28770831042, 28700408934, 28629348478, 28557646748, 28485300743, 28412307338, 28338663278,
  28264365217, 28189409690, 28113793110, 28037511772, 27960561806, 27882939340, 27804640201, 27725660057, 27645994405, 27565638559,
  27484587639, 27402836561, 27320380017, 27237212465, 27153328108, 27068720941, 26983384575, 26897312297, 26810497045, 26722931366,
  26634607383, 26545516747, 26455650583, 26364999452, 26273553205, 26181300929, 26088230827, 25994330062, 25899584571, 25803978780,
  25707495256, 25610114181, 25511811715, 25413124884, 25314051984, 25214591283, 25114741041, 25014561097, 24914078696, 24813199418,
  24711921460, 24610238733, 24508153663, 24405664390, 24302769033, 24199465693, 24095748061, 23991618589, 23887075317, 23782116262,
  23676739423, 23570938255, 23464706127, 23358050083, 23250977249, 23143467013, 23035512517, 22927130309, 22818313496, 22709064618,
  22599405365, 22489299961, 22378741262, 22267731759, 22156278881, 22044370422, 21932003952, 21819177002, 21705887095, 21592131712,
  21477913406, 21363229629, 21248072627, 21132439744, 21016333568, 20899751410, 20782701191, 20665169528, 20547137435, 20428612850,
  20309592890, 20190168247, 20070164618, 19949662286, 19828658237, 19707149414, 19585132720, 19462605013, 19339563108, 19216003776,
  19091917838, 18967307878, 18842170525, 18716502358, 18590299907, 18463559648, 18336271816, 18208438979, 18080057452, 17951123506,
  17821633329, 17691576594, 17560955857, 17429767149, 17298006411, 17165669530, 17032752326, 16899250552, 16765159887, 16630469011,
  16495180393, 16359289490, 16222791678, 16085682252, 15947956426, 15809697100, 15670972647, 15531601722, 15391593932, 15250928993,
  15109601398, 14967620928, 14824966489, 14681632281, 14537707414, 14393090689, 14247775918, 14101756818, 13955026944, 13807579733,
  13659408499, 13510523533, 13360900663, 13210532760, 13059412499, 12907550426, 12754920851, 12601515975, 12447346497, 12292385469,
  12136682074, 11980189441, 11822879305, 11664742648, 11505770181, 11345952396, 11185300390, 11023783238, 10861390646, 10698112060,
  10533936584, 10368875515, 10202894823, 10035982636, 9868126749, 9699348886, 9529619878, 9358874324, 9187152752, 9014428668,
  8840664937, 8665887394, 8490035856, 8313145722, 8135142570, 7956047574, 7775831913, 7594474734, 7411960095, 7228263688,
  7043360000, 6857230095, 6669850298, 6481196066, 6291243629, 6099960626, 5907342968, 5713335267, 5517905633, 5321020442,
  5122643888, 4922737699, 4721262010, 4518173173, 4313425660, 4106970019, 3898764678, 3688737634, 3476826929, 3262965357,
  3047079190, 2829087504, 2608901596, 2386422581, 2161544507, 1934135803, 1704054906, 1471138946, 1235197315, 996006059,
  753291370, 506717887, 255857982, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 663 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 533 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 106523556 107349320 1000000 tailC_130_1024 533 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 385441644281 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    385441644281 * 825764 ^ 120 ≤ 41 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 41 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 663, (runPrimalTours 663 130 1024 120 (gsInitList180 663)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 663) (b := 130) (epsP := 1024) (s_sub_b := 533) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 106523556) (bp := 107349320) (p := 825764) (q := 1000000)
    (D := 1000000000) (A := 385441644281) (B := 41) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 663 170 44000 9 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 493) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 663 171 44000 4 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 492) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 663 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 491) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 663 172 44000 1 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 491) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 663 172 44000 15 c171_out = c172_out := by
  have ha0 : runPrimalTours 663 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 663 172 44000 15 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 663 172 44000 t c171_out) (show (15 : Nat) = 14 + 1 from rfl)).trans
      ((runPrimalTours_add 663 172 44000 14 1 c171_out).trans
        ((congrArg (runPrimalTours 663 172 44000 1) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 663 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 663 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 197178483 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 663 W14_D_FIN W14_EPS_172 (runCone 663 w14OuterCone c172_out) = 197178483 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 197178483 D24 (3565172 * 3565172) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 663 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 663 663 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 663 663 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 663, (gsSchedUQ24_180 663 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 663 w14OuterStages = (runPrimalTours 663 172 W14_EPS_172 15 (runPrimalTours 663 171 W14_EPS_172 4 (runPrimalTours 663 170 W14_EPS_172 9 (runPrimalTours 663 130 W14_EPS_PRE 120 (gsInitList180 663))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 663 w14OuterStages = (runPrimalTours 663 172 44000 15 (runPrimalTours 663 171 44000 4 (runPrimalTours 663 170 44000 9 (runPrimalTours 663 130 1024 120 (gsInitList180 663))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 663, (runPrimalTours 663 170 44000 9 (runPrimalTours 663 130 1024 120 (gsInitList180 663))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 9 h_stage0_le r hr
  have h2 : ∀ r ≤ 663, (runPrimalTours 663 171 44000 4 (runPrimalTours 663 170 44000 9 (runPrimalTours 663 130 1024 120 (gsInitList180 663)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 15 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 663 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 663) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 663) (le_refl 663)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 663) (le_refl 663)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 197178483 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 663 W14_D_FIN W14_EPS_172
            (runCone 663 w14OuterCone (gsSchedUQ24_180 663 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 663 W14_D_FIN W14_EPS_172 (runCone 663 w14OuterCone c172_out) := hmono_n
      _ = 197178483 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((197178483 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((3565172 * 3565172 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
