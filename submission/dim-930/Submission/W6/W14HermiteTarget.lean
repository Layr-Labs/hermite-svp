import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 930` Hermite Multiplier (`gamma = 38135098 / 10000 = 3813.509800`)

Certifies the complete Wave-16 outer schedule (`130x250 -> 169x1 -> 170x18 -> 171x5 -> 172x2` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `276700075` (`gamma_exact = 3813.508230 <= 3813.509800`).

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
def W14_GAMMA_NUM : Nat := 38135098
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 250 W14_EPS_PRE
  , .primal 169 1 W14_EPS_172
  , .primal 170 18 W14_EPS_172
  , .primal 171 5 W14_EPS_172
  , .primal 172 2 W14_EPS_172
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
[0, 2346549952, 4688048128, 7024494528, 9355889152, 11682232000, 14003523072, 16319762368, 18630949888, 20937085632,
  23238169600, 25534201792, 27825182208, 30111110848, 32391987712, 34667812800, 36938586112, 39204307648, 41464977408, 43720595392,
  45971161600, 48216676032, 50457138688, 52692549568, 54922908672, 57148216000, 59368471552, 61583675328, 63793827328, 65998927552,
  68198976000, 70393972672, 72583917568, 74768810688, 76948652032, 79123441600, 81293179392, 83457865408, 85617499648, 87772082112,
  89921612800, 92066091712, 94205518848, 96339894208, 98469217792, 100593489600, 102712709632, 104826877888, 106935994368, 109040059072,
  111139072000, 113233033152, 115321942528, 117405800128, 119484605952, 121558360000, 123627062272, 125690712768, 127749311488, 129802858432,
  131851353600, 133894796992, 135933188608, 137966528448, 139994816512, 142018052800, 144036237312, 146049370048, 148057451008, 150060480192,
  152058457600, 154051383232, 156039257088, 158022079168, 159999849472, 161972568000, 163940234752, 165902849728, 167860412928, 169812924352,
  171760384000, 173702791872, 175640147968, 177572452288, 179499704832, 181421905600, 183339054592, 185251151808, 187158197248, 189060190912,
  190957132800, 192849022912, 194735861248, 196617647808, 198494382592, 200366065600, 202232696832, 204094276288, 205950803968, 207802279872,
  209648704000, 211490076352, 213326396928, 215157665728, 216983882752, 218805048000, 220621161472, 222432223168, 224238233088, 226039191232,
  227835097600, 229625952192, 231411755008, 233192506048, 234968205312, 236738852800, 238504448512, 240264992448, 242020484608, 243770924992,
  245516313600, 247256650432, 248991935488, 250722168768, 252447350272, 254167480000, 255882557952, 257592584128, 259297558528, 260997481152,
  262692352000, 264382171072, 266066938368, 267746653888, 269421317632, 271090929600, 272755489792, 274414998208, 276069454848, 277718859712,
  279363212800, 281002514112, 282636763648, 284265961408, 285890107392, 287509201600, 289123244032, 290732234688, 292336173568, 293935060672,
  295528896000, 297117679552, 298701411328, 300280091328, 301853719552, 303422296000, 304985820672, 306544293568, 308097714688, 309646084032,
  311189401600, 312727667392, 314260881408, 315789043648, 317312154112, 318830212800, 320343219712, 321851174848, 323354078208, 324851929792,
  326344729600, 327832477632, 329315173888, 330792818368, 332265411072, 333732952000, 335195441152, 336652878528, 338105264128, 339552597952,
  340994880000, 342432110272, 343864288768, 345291415488, 346713490432, 348130513600, 349542484992, 350949404608, 352351272448, 353748088512,
  355139852800, 356526565312, 357908226048, 359284835008, 360656392192, 362022897600, 363384351232, 364740753088, 366092103168, 367438401472,
  368779648000, 370115842752, 371446985728, 372773076928, 374094116352, 375410104000, 376721039872, 378026923968, 379327756288, 380623536832,
  381914265600, 383199942592, 384480567808, 385756141248, 387026662912, 388292132800, 389552550912, 390807917248, 392058231808, 393303494592,
  394543705600, 395778864832, 397008972288, 398234027968, 399454031872, 400668984000, 401878884352, 403083732928, 404283529728, 405478274752,
  406667968000, 407852609472, 409032199168, 410206737088, 411376223232, 412540657600, 413700040192, 414854371008, 416003650048, 417147877312,
  418287052800, 419421176512, 420550248448, 421674268608, 422793236992, 423907153600, 425016018432, 426119831488, 427218592768, 428312302272,
  429400960000, 430484565952, 431563120128, 432636622528, 433705073152, 434768472000, 435826819072, 436880114368, 437928357888, 438971549632,
  440009689600, 441042777792, 442070814208, 443093798848, 444111731712, 445124612800, 446132442112, 447135219648, 448132945408, 449125619392,
  450113241600, 451095812032, 452073330688, 453045797568, 454013212672, 454975576000, 455932887552, 456885147328, 457832355328, 458774511552,
  459711616000, 460643668672, 461570669568, 462492618688, 463409516032, 464321361600, 465228155392, 466129897408, 467026587648, 467918226112,
  468804812800, 469686347712, 470562830848, 471434262208, 472300641792, 473161969600, 474018245632, 474869469888, 475715642368, 476556763072,
  477392832000, 478223849152, 479049814528, 479870728128, 480686589952, 481497400000, 482303158272, 483103864768, 483899519488, 484690122432,
  485475673600, 486256172992, 487031620608, 487802016448, 488567360512, 489327652800, 490082893312, 490833082048, 491578219008, 492318304192,
  493053337600, 493783319232, 494508249088, 495228127168, 495942953472, 496652728000, 497357450752, 498057121728, 498751740928, 499441308352,
  500125824000, 500805287872, 501479699968, 502149060288, 502813368832, 503472625600, 504126830592, 504775983808, 505420085248, 506059134912,
  506693132800, 507322078912, 507945973248, 508564815808, 509178606592, 509787345600, 510391032832, 510989668288, 511583251968, 512171783872,
  512755264000, 513333692352, 513907068928, 514475393728, 515038666752, 515596888000, 516150057472, 516698175168, 517241241088, 517779255232,
  518312217600, 518840128192, 519362987008, 519880794048, 520393549312, 520901252800, 521403904512, 521901504448, 522394052608, 522881548992,
  523363993600, 523841386432, 524313727488, 524781016768, 525243254272, 525700440000, 526152573952, 526599656128, 527041686528, 527478665152,
  527910592000, 528337467072, 528759290368, 529176061888, 529587781632, 529994449600, 530396065792, 530792630208, 531184142848, 531570603712,
  531952012800, 532328370112, 532699675648, 533065929408, 533427131392, 533783281600, 534134380032, 534480426688, 534821421568, 535157364672,
  535488256000, 535814095552, 536134883328, 536450619328, 536761303552, 537066936000, 537367516672, 537663045568, 537953522688, 538238948032,
  538519321600, 538794643392, 539064913408, 539330131648, 539590298112, 539845412800, 540095475712, 540340486848, 540580446208, 540815353792,
  541045209600, 541270013632, 541489765888, 541704466368, 541914115072, 542118712000, 542318257152, 542512750528, 542702192128, 542886581952,
  543065920000, 543240206272, 543409440768, 543573623488, 543732754432, 543886833600, 544035860992, 544179836608, 544318760448, 544452632512,
  544581452800, 544705221312, 544823938048, 544937603008, 545046216192, 545149777600, 545248287232, 545341745088, 545430151168, 545513505472,
  545591808000, 545665058752, 545733257728, 545796404928, 545854500352, 545907544000, 545955535872, 545998475968, 546036364288, 546069200832,
  546096985600, 546119718592, 546137399808, 546150029248, 546157606912, 546160132800, 546157606912, 546150029248, 546137399808, 546119718592,
  546096985600, 546069200832, 546036364288, 545998475968, 545955535872, 545907544000, 545854500352, 545796404928, 545733257728, 545665058752,
  545591808000, 545513505472, 545430151168, 545341745088, 545248287232, 545149777600, 545046216192, 544937603008, 544823938048, 544705221312,
  544581452800, 544452632512, 544318760448, 544179836608, 544035860992, 543886833600, 543732754432, 543573623488, 543409440768, 543240206272,
  543065920000, 542886581952, 542702192128, 542512750528, 542318257152, 542118712000, 541914115072, 541704466368, 541489765888, 541270013632,
  541045209600, 540815353792, 540580446208, 540340486848, 540095475712, 539845412800, 539590298112, 539330131648, 539064913408, 538794643392,
  538519321600, 538238948032, 537953522688, 537663045568, 537367516672, 537066936000, 536761303552, 536450619328, 536134883328, 535814095552,
  535488256000, 535157364672, 534821421568, 534480426688, 534134380032, 533783281600, 533427131392, 533065929408, 532699675648, 532328370112,
  531952012800, 531570603712, 531184142848, 530792630208, 530396065792, 529994449600, 529587781632, 529176061888, 528759290368, 528337467072,
  527910592000, 527478665152, 527041686528, 526599656128, 526152573952, 525700440000, 525243254272, 524781016768, 524313727488, 523841386432,
  523363993600, 522881548992, 522394052608, 521901504448, 521403904512, 520901252800, 520393549312, 519880794048, 519362987008, 518840128192,
  518312217600, 517779255232, 517241241088, 516698175168, 516150057472, 515596888000, 515038666752, 514475393728, 513907068928, 513333692352,
  512755264000, 512171783872, 511583251968, 510989668288, 510391032832, 509787345600, 509178606592, 508564815808, 507945973248, 507322078912,
  506693132800, 506059134912, 505420085248, 504775983808, 504126830592, 503472625600, 502813368832, 502149060288, 501479699968, 500805287872,
  500125824000, 499441308352, 498751740928, 498057121728, 497357450752, 496652728000, 495942953472, 495228127168, 494508249088, 493783319232,
  493053337600, 492318304192, 491578219008, 490833082048, 490082893312, 489327652800, 488567360512, 487802016448, 487031620608, 486256172992,
  485475673600, 484690122432, 483899519488, 483103864768, 482303158272, 481497400000, 480686589952, 479870728128, 479049814528, 478223849152,
  477392832000, 476556763072, 475715642368, 474869469888, 474018245632, 473161969600, 472300641792, 471434262208, 470562830848, 469686347712,
  468804812800, 467918226112, 467026587648, 466129897408, 465228155392, 464321361600, 463409516032, 462492618688, 461570669568, 460643668672,
  459711616000, 458774511552, 457832355328, 456885147328, 455932887552, 454975576000, 454013212672, 453045797568, 452073330688, 451095812032,
  450113241600, 449125619392, 448132945408, 447135219648, 446132442112, 445124612800, 444111731712, 443093798848, 442070814208, 441042777792,
  440009689600, 438971549632, 437928357888, 436880114368, 435826819072, 434768472000, 433705073152, 432636622528, 431563120128, 430484565952,
  429400960000, 428312302272, 427218592768, 426119831488, 425016018432, 423907153600, 422793236992, 421674268608, 420550248448, 419421176512,
  418287052800, 417147877312, 416003650048, 414854371008, 413700040192, 412540657600, 411376223232, 410206737088, 409032199168, 407852609472,
  406667968000, 405478274752, 404283529728, 403083732928, 401878884352, 400668984000, 399454031872, 398234027968, 397008972288, 395778864832,
  394543705600, 393303494592, 392058231808, 390807917248, 389552550912, 388292132800, 387026662912, 385756141248, 384480567808, 383199942592,
  381914265600, 380623536832, 379327756288, 378026923968, 376721039872, 375410104000, 374094116352, 372773076928, 371446985728, 370115842752,
  368779648000, 367438401472, 366092103168, 364740753088, 363384351232, 362022897600, 360656392192, 359284835008, 357908226048, 356526565312,
  355139852800, 353748088512, 352351272448, 350949404608, 349542484992, 348130513600, 346713490432, 345291415488, 343864288768, 342432110272,
  340994880000, 339552597952, 338105264128, 336652878528, 335195441152, 333732952000, 332265411072, 330792818368, 329315173888, 327832477632,
  326344729600, 324851929792, 323354078208, 321851174848, 320343219712, 318830212800, 317312154112, 315789043648, 314260881408, 312727667392,
  311189401600, 309646084032, 308097714688, 306544293568, 304985820672, 303422296000, 301853719552, 300280091328, 298701411328, 297117679552,
  295528896000, 293935060672, 292336173568, 290732234688, 289123244032, 287509201600, 285890107392, 284265961408, 282636763648, 281002514112,
  279363212800, 277718859712, 276069454848, 274414998208, 272755489792, 271090929600, 269421317632, 267746653888, 266066938368, 264382171072,
  262692352000, 260997481152, 259297558528, 257592584128, 255882557952, 254167480000, 252447350272, 250722168768, 248991935488, 247256650432,
  245516313600, 243770924992, 242020484608, 240264992448, 238504448512, 236738852800, 234968205312, 233192506048, 231411755008, 229625952192,
  227835097600, 226039191232, 224238233088, 222432223168, 220621161472, 218805048000, 216983882752, 215157665728, 213326396928, 211490076352,
  209648704000, 207802279872, 205950803968, 204094276288, 202232696832, 200366065600, 198494382592, 196617647808, 194735861248, 192849022912,
  190957132800, 189060190912, 187158197248, 185251151808, 183339054592, 181421905600, 179499704832, 177572452288, 175640147968, 173702791872,
  171760384000, 169812924352, 167860412928, 165902849728, 163940234752, 161972568000, 159999849472, 158022079168, 156039257088, 154051383232,
  152058457600, 150060480192, 148057451008, 146049370048, 144036237312, 142018052800, 139994816512, 137966528448, 135933188608, 133894796992,
  131851353600, 129802858432, 127749311488, 125690712768, 123627062272, 121558360000, 119484605952, 117405800128, 115321942528, 113233033152,
  111139072000, 109040059072, 106935994368, 104826877888, 102712709632, 100593489600, 98469217792, 96339894208, 94205518848, 92066091712,
  89921612800, 87772082112, 85617499648, 83457865408, 81293179392, 79123441600, 76948652032, 74768810688, 72583917568, 70393972672,
  68198976000, 65998927552, 63793827328, 61583675328, 59368471552, 57148216000, 54922908672, 52692549568, 50457138688, 48216676032,
  45971161600, 43720595392, 41464977408, 39204307648, 36938586112, 34667812800, 32391987712, 30111110848, 27825182208, 25534201792,
  23238169600, 20937085632, 18630949888, 16319762368, 14003523072, 11682232000, 9355889152, 7024494528, 4688048128, 2346549952,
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
[0, 334823617, 668927729, 1002312336, 1334977437, 1666923033, 1998149123, 2328655708, 2658442788, 2987510362,
  3315858431, 3643486994, 3970396052, 4296585604, 4622055651, 4946806192, 5270837228, 5594148758, 5916740783, 6238613302,
  6559766316, 6880199824, 7199913827, 7518908324, 7837183316, 8154738802, 8471574783, 8787691258, 9103088228, 9417765693,
  9731723652, 10044962106, 10357481054, 10669280497, 10980360435, 11290720867, 11600361794, 11909283216, 12217485133, 12524967544,
  12831730450, 13137773851, 13443097747, 13747702138, 14051587024, 14354752405, 14657198281, 14958924652, 15259931518, 15560218880,
  15859786737, 16158635089, 16456763937, 16754173280, 17050863118, 17346833452, 17642084281, 17936615606, 18230427426, 18523519742,
  18815892554, 19107545861, 19398479664, 19688693963, 19978188758, 20266964049, 20555019835, 20842356117, 21128972895, 21414870169,
  21700047939, 21984506205, 22268244967, 22551264225, 22833563979, 23115144229, 23396004975, 23676146216, 23955567953, 24234270186,
  24512252915, 24789516140, 25066059861, 25341884077, 25616988789, 25891373997, 26165039700, 26437985899, 26710212594, 26981719784,
  27252507469, 27522575650, 27791924326, 28060553497, 28328463163, 28595653324, 28862123980, 29127875131, 29392906777, 29657218918,
  29920811553, 30183684683, 30445838307, 30707272426, 30967987039, 31227982146, 31487257747, 31745813842, 32003650431, 32260767514,
  32517165090, 32772843160, 33027801723, 33282040780, 33535560330, 33788360373, 34040440909, 34291801938, 34542443460, 34792365475,
  35041567983, 35290050984, 35537814477, 35784858463, 36031182942, 36276787913, 36521673377, 36765839333, 37009285782, 37252012723,
  37494020157, 37735308083, 37975876502, 38215725413, 38454854817, 38693264713, 38930955102, 39167925984, 39404177358, 39639709225,
  39874521585, 40108614438, 40341987785, 40574641625, 40806575959, 41037790786, 41268286107, 41498061922, 41727118231, 41955455035,
  42183072333, 42409970126, 42636148414, 42861607197, 43086346476, 43310366250, 43533666520, 43756247287, 43978108550, 44199250310,
  44419672567, 44639375321, 44858358573, 45076622323, 45294166571, 45510991317, 45727096562, 45942482305, 46157148547, 46371095289,
  46584322530, 46796830271, 47008618512, 47219687253, 47430036494, 47639666236, 47848576478, 48056767221, 48264238465, 48470990209,
  48677022454, 48882335200, 49086928447, 49290802195, 49493956444, 49696391194, 49898106444, 50099102195, 50299378447, 50498935199,
  50697772451, 50895890203, 51093288455, 51289967207, 51485926458, 51681166208, 51875686457, 52069487204, 52262568449, 52454930192,
  52646572432, 52837495169, 53027698402, 53217182131, 53405946355, 53593991074, 53781316288, 53967921996, 54153808197, 54338974891,
  54523422077, 54707149755, 54890157924, 55072446584, 55254015734, 55434865374, 55614995503, 55794406121, 55973097227, 56151068820,
  56328320900, 56504853466, 56680666518, 56855760055, 57030134077, 57203788584, 57376723575, 57548939049, 57720435007, 57891211448,
  58061268371, 58230605776, 58399223663, 58567122032, 58734300883, 58900760215, 59066500028, 59231520323, 59395821099, 59559402356,
  59722264094, 59884406313, 60045829014, 60206532197, 60366515862, 60525780009, 60684324639, 60842149752, 60999255348, 61155641428,
  61311307993, 61466255043, 61620482579, 61773990602, 61926779113, 62078848112, 62230197600, 62380827579, 62530738049, 62679929012,
  62828400468, 62976152419, 63123184866, 63269497810, 63415091253, 63559965196, 63704119640, 63847554587, 63990270038, 64132265995,
  64273542459, 64414099432, 64553936915, 64693054910, 64831453419, 64969132443, 65106091983, 65242332041, 65377852619, 65512653718,
  65646735339, 65780097484, 65912740154, 66044663350, 66175867073, 66306351325, 66436116106, 66565161417, 66693487259, 66821093632,
  66947980536, 67074147972, 67199595940, 67324324440, 67448333471, 67571623033, 67694193125, 67816043747, 67937174898, 68057586576,
  68177278780, 68296251509, 68414504761, 68532038535, 68648852829, 68764947640, 68880322967, 68994978807, 69108915157, 69222132016,
  69334629380, 69446407247, 69557465614, 69667804477, 69777423834, 69886323682, 69994504018, 70101964838, 70208706140, 70314727919,
  70420030173, 70524612899, 70628476093, 70731619751, 70834043871, 70935748449, 71036733483, 71136998969, 71236544904, 71335371285,
  71433478109, 71530865373, 71627533075, 71723481212, 71818709782, 71913218782, 72007008210, 72100078065, 72192428344, 72284059046,
  72374970170, 72465161714, 72554633677, 72643386059, 72731418859, 72818732076, 72905325711, 72991199764, 73076354235, 73160789124,
  73244504433, 73327500163, 73409776315, 73491332891, 73572169893, 73652287323, 73731685184, 73810363478, 73888322209, 73965561380,
  74042080995, 74117881058, 74192961573, 74267322544, 74340963976, 74413885875, 74486088245, 74557571092, 74628334422, 74698378241,
  74767702555, 74836307371, 74904192695, 74971358535, 75037804897, 75103531789, 75168539218, 75232827192, 75296395718, 75359244804,
  75421374458, 75482784689, 75543475504, 75603446911, 75662698918, 75721231534, 75779044766, 75836138623, 75892513112, 75948168241,
  76003104018, 76057320450, 76110817544, 76163595307, 76215653746, 76266992867, 76317612675, 76367513176, 76416694375, 76465156277,
  76512898885, 76559922202, 76606226231, 76651810973, 76696676429, 76740822599, 76784249482, 76826957076, 76868945378, 76910214384,
  76950764087, 76990594481, 77029705557, 77068097304, 77105769711, 77142722764, 77178956447, 77214470745, 77249265640, 77283341113,
  77316697145, 77349333715, 77381250803, 77412448387, 77442926445, 77472684955, 77501723895, 77530043242, 77557642974, 77584523068,
  77610683503, 77636124256, 77660845306, 77684846631, 77708128211, 77730690026, 77752532057, 77773654285, 77794056693, 77813739263,
  77832701979, 77850944827, 77868467792, 77885270861, 77901354023, 77916717266, 77931360582, 77945283962, 77958487399, 77970970887,
  77982734422, 77993778000, 78004101620, 78013705282, 78022588987, 78030752737, 78038196537, 78044920392, 78050924309, 78056208297,
  78060772366, 78064616528, 78067740796, 78070145184, 78071829709, 78072794388, 78073039241, 78072564288, 78071369550, 78069455051,
  78066820816, 78063466870, 78059393241, 78054599957, 78049087047, 78042854542, 78035902473, 78028230873, 78019839776, 78010729216,
  78000899228, 77990349849, 77979081115, 77967093064, 77954385733, 77940959162, 77926813389, 77911948454, 77896364396, 77880061256,
  77863039073, 77845297887, 77826837738, 77807658666, 77787760710, 77767143908, 77745808300, 77723753923, 77700980814, 77677489009,
  77653278544, 77628349453, 77602701768, 77576335521, 77549250742, 77521447460, 77492925701, 77463685489, 77433726847, 77403049795,
  77371654351, 77339540530, 77306708344, 77273157802, 77238888910, 77203901671, 77168196084, 77131772144, 77094629842, 77056769164,
  77018190093, 76978892606, 76938876675, 76898142268, 76856689345, 76814517862, 76771627767, 76728019003, 76683691505, 76638645201,
  76592880011, 76546395846, 76499192610, 76451270196, 76402628489, 76353267362, 76303186677, 76252386286, 76200866028, 76148625728,
  76095665197, 76041984231, 75987582610, 75932460096, 75876616468, 75820051524, 75762765080, 75704756967, 75646027033, 75586575141,
  75526401176, 75465505032, 75403886618, 75341545858, 75278482689, 75214697064, 75150188947, 75084958315, 75019005159, 74952329481,
  74884931295, 74816810625, 74747967508, 74678401990, 74608114128, 74537103989, 74465371648, 74392917190, 74319740709, 74245842307,
  74171222094, 74095880188, 74019816713, 73943031801, 73865525590, 73787298225, 73708349856, 73628680640, 73548290737, 73467180313,
  73385349538, 73302798586, 73219527635, 73135536867, 73050826472, 72965396651, 72879247608, 72792379547, 72704792675, 72616487196,
  72527463318, 72437721246, 72347261185, 72256083345, 72164187934, 72071575158, 71978245221, 71884198323, 71789434662, 71693954432,
  71597757825, 71500845028, 71403216225, 71304871593, 71205811306, 71106035531, 71005544431, 70904338163, 70802416876, 70699780716,
  70596429822, 70492364325, 70387584348, 70282090004, 70175881398, 70068958624, 69961321768, 69852970904, 69743906095, 69634127392,
  69523634835, 69412428452, 69300508257, 69187874251, 69074526422, 68960464744, 68845689175, 68730199656, 68613996114, 68497078457,
  68379446576, 68261100344, 68142039615, 68022264223, 67901773983, 67780568687, 67658648106, 67536011988, 67412660058, 67288592016,
  67163807536, 67038306267, 66912087828, 66785151811, 66657497779, 66529125263, 66400033764, 66270222747, 66139691643, 66008439846,
  65876466711, 65743771554, 65610353647, 65476212220, 65341346455, 65205755487, 65069438400, 64932394222, 64794621924, 64656120418,
  64516888550, 64376925097, 64236228763, 64094798174, 63952631871, 63809728302, 63666085817, 63521702654, 63376576932, 63230706633,
  63084089589, 62936723455, 62788605676, 62639738375, 62490123721, 62339763761, 62188660381, 62036815514, 61884231056, 61730909586,
  61576852323, 61422061093, 61266537685, 61110283851, 60953301306, 60795591727, 60637156754, 60477997990, 60318116955, 60157515177,
  59996194146, 59834155314, 59671400096, 59507929869, 59343745924, 59178849561, 59013242044, 58846924596, 58679898403, 58512164562,
  58343724181, 58174578329, 58004728036, 57834174292, 57662918048, 57490960215, 57318301662, 57144943167, 56970885519, 56796129466,
  56620675717, 56444524937, 56267677749, 56090135411, 55911899696, 55732970968, 55553349664, 55373036059, 55192030386, 55010332950,
  54827943892, 54644863307, 54461091975, 54276629892, 54091477006, 53905633218, 53719098378, 53531872289, 53343954704, 53155345455,
  52966044192, 52776050512, 52585363958, 52393984158, 52201910547, 52009142502, 51815679488, 51621520768, 51426665988, 51231114436,
  51034865189, 50837917262, 50640269605, 50441921104, 50242870738, 50043117258, 49842659343, 49641495603, 49439624575, 49237044893,
  49033754941, 48829753023, 48625037364, 48419606368, 48213458228, 48006590649, 47799001663, 47590689116, 47381650584, 47171883861,
  46961386294, 46750155524, 46538188638, 46325482908, 46112035405, 45897843063, 45682902718, 45467211042, 45250764538, 45033559590,
  44815592428, 44596859122, 44377355590, 44157077534, 43936020656, 43714180268, 43491551471, 43268129146, 43043907939, 42818882243,
  42593046189, 42366393617, 42138918065, 41910612742, 41681470590, 41451484053, 41220645156, 40988945472, 40756376072, 40522927475,
  40288589593, 40053351658, 39817202172, 39580128717, 39342117886, 39103155130, 38863224551, 38622308663, 38380388025, 38137440793,
  37893442056, 37648362118, 37402806531, 37156783218, 36910278800, 36663274293, 36415777638, 36167785954, 35919389937, 35670415286,
  35420942288, 35170967930, 34920489160, 34669502883, 34418005960, 34165995210, 33913467406, 33660413373, 33406835699, 33152731016,
  32898095906, 32642926902, 32387220485, 32130966892, 31874168696, 31616822216, 31358923726, 31100469418, 30841448969, 30581864940,
  30321713366, 30060990191, 29799691307, 29537812539, 29275349643, 29012298304, 28748647207, 28484398825, 28219548620, 27954091973,
  27688024185, 27421340473, 27154123744, 26886442376, 26618115031, 26349151321, 26079530967, 25809248469, 25538313614, 25266705314,
  24994417775, 24721540114, 24447971139, 24173704669, 23898734428, 23623053979, 23346656765, 23069536110, 22791702311, 22513131205,
  22233815671, 21953748393, 21672939926, 21391364590, 21109014594, 20825900647, 20541995811, 20257349279, 19971914192, 19685662294,
  19398584580, 19110671772, 18821914374, 18532323496, 18241868227, 17950538286, 17658323131, 17365211883, 17071215852, 16776301025,
  16480455546, 16183667226, 15885957806, 15587298137, 15287622836, 14986972452, 14685320511, 14382629899, 14078926475, 13774150079,
  13468336135, 13161410248, 12853393619, 12544257456, 12233980936, 11922548150, 11609934824, 11296115480, 10981071222, 10664778415,
  10347212559, 10028349930, 9708158217, 9386633384, 9063720100, 8739386536, 8413599134, 8086322160, 7757517419, 7427145131,
  7095161742, 6761521825, 6426176043, 6089082948, 5750170678, 5409377433, 5066636185, 4721873413, 4375008427, 4025952801,
  3674607974, 3320868386, 2964602942, 2605670678, 2243909490, 1879129793, 1511109067, 1139575650, 764197765, 384554945,
  0]

private def eVec130 : List Nat :=
[0, 4208020, 8411800, 12611297, 16806464, 20997258, 25183634, 29365547, 33542955, 37715812,
  41884075, 46047699, 50206641, 54360857, 58510303, 62654936, 66794713, 70929590, 75059524, 79184471,
  83304389, 87419235, 91528966, 95633539, 99732912, 103827042, 107915887, 111999404, 116077551, 120150286,
  124217567, 128279353, 132335601, 136386269, 140431317, 144470702, 148504384, 152532320, 156554471, 160570794,
  164581250, 168585796, 172584393, 176577000, 180563576, 184544081, 188518474, 192486716, 196448767, 200404586,
  204354134, 208297370, 212234256, 216164752, 220088819, 224006417, 227917507, 231822050, 235720007, 239611340,
  243496010, 247373977, 251245205, 255109654, 258967286, 262818063, 266661947, 270498900, 274328885, 278151864,
  281967799, 285776653, 289578389, 293372969, 297160357, 300940516, 304713408, 308478998, 312237248, 315988123,
  319731585, 323467599, 327196129, 330917139, 334630592, 338336454, 342034689, 345725261, 349408134, 353083275,
  356750647, 360410216, 364061948, 367705806, 371341757, 374969766, 378589800, 382201823, 385805802, 389401703,
  392989492, 396569135, 400140599, 403703851, 407258856, 410805583, 414343998, 417874068, 421395760, 424909041,
  428413880, 431910244, 435398100, 438877417, 442348162, 445810304, 449263810, 452708650, 456144792, 459572204,
  462990856, 466400716, 469801754, 473193938, 476577238, 479951623, 483317064, 486673529, 490020989, 493359413,
  496688773, 500009038, 503320178, 506622164, 509914967, 513198558, 516472907, 519737987, 522993767, 526240219,
  529477316, 532705027, 535923327, 539132185, 542331575, 545521468, 548701837, 551872654, 555033893, 558185525,
  561327523, 564459862, 567582513, 570695450, 573798647, 576892077, 579975714, 583049532, 586113504, 589167606,
  592211811, 595246093, 598270428, 601284790, 604289153, 607283494, 610267786, 613242006, 616206129, 619160129,
  622103984, 625037669, 627961159, 630874431, 633777462, 636670227, 639552704, 642424868, 645286697, 648138168,
  650979258, 653809944, 656630204, 659440015, 662239354, 665028201, 667806532, 670574326, 673331562, 676078216,
  678814270, 681539700, 684254485, 686958606, 689652040, 692334768, 695006769, 697668021, 700318506, 702958203,
  705587091, 708205152, 710812365, 713408711, 715994170, 718568723, 721132352, 723685037, 726226759, 728757500,
  731277241, 733785964, 736283651, 738770283, 741245843, 743710312, 746163674, 748605911, 751037004, 753456938,
  755865695, 758263259, 760649612, 763024737, 765388620, 767741242, 770082588, 772412642, 774731388, 777038811,
  779334894, 781619623, 783892981, 786154955, 788405529, 790644688, 792872417, 795088702, 797293529, 799486883,
  801668750, 803839116, 805997968, 808145292, 810281074, 812405300, 814517959, 816619036, 818708520, 820786396,
  822852652, 824907277, 826950257, 828981580, 831001235, 833009210, 835005492, 836990071, 838962934, 840924072,
  842873471, 844811122, 846737013, 848651135, 850553476, 852444025, 854322774, 856189711, 858044827, 859888112,
  861719555, 863539149, 865346883, 867142748, 868926735, 870698835, 872459040, 874207340, 875943728, 877668194,
  879380731, 881081331, 882769986, 884446688, 886111429, 887764202, 889405000, 891033815, 892650641, 894255470,
  895848296, 897429113, 898997913, 900554691, 902099440, 903632155, 905152829, 906661457, 908158034, 909642553,
  911115010, 912575399, 914023715, 915459954, 916884111, 918296182, 919696161, 921084045, 922459830, 923823511,
  925175084, 926514547, 927841895, 929157126, 930460235, 931751220, 933030078, 934296806, 935551400, 936793860,
  938024182, 939242364, 940448404, 941642301, 942824051, 943993654, 945151108, 946296412, 947429564, 948550563,
  949659409, 950756100, 951840636, 952913017, 953973242, 955021310, 956057222, 957080978, 958092577, 959092021,
  960079310, 961054444, 962017424, 962968251, 963906927, 964833451, 965747826, 966650053, 967540134, 968418070,
  969283864, 970137517, 970979032, 971808410, 972625655, 973430768, 974223754, 975004614, 975773351, 976529969,
  977274471, 978006861, 978727142, 979435317, 980131391, 980815368, 981487251, 982147045, 982794755, 983430384,
  984053938, 984665421, 985264839, 985852196, 986427498, 986990750, 987541957, 988081125, 988608261, 989123368,
  989626455, 990117526, 990596589, 991063649, 991518714, 991961789, 992392882, 992812000, 993219149, 993614337,
  993997571, 994368859, 994728208, 995075627, 995411122, 995734702, 996046375, 996346149, 996634032, 996910034,
  997174162, 997426425, 997666833, 997895394, 998112117, 998317012, 998510088, 998691353, 998860819, 999018495,
  999164390, 999298515, 999420879, 999531493, 999630367, 999717511, 999792937, 999856654, 999908674, 999949008,
  999977666, 999994659, 1000000000, 999993699, 999975768, 999946219, 999905063, 999852312, 999787979, 999712075,
  999624614, 999525606, 999415066, 999293005, 999159436, 999014373, 998857828, 998689814, 998510346, 998319435,
  998117097, 997903344, 997678191, 997441651, 997193738, 996934467, 996663853, 996381908, 996088649, 995784089,
  995468244, 995141129, 994802758, 994453148, 994092312, 993720267, 993337028, 992942612, 992537033, 992120307,
  991692452, 991253482, 990803415, 990342266, 989870053, 989386792, 988892499, 988387192, 987870887, 987343602,
  986805354, 986256160, 985696039, 985125006, 984543081, 983950280, 983346622, 982732125, 982106807, 981470686,
  980823781, 980166109, 979497690, 978818542, 978128685, 977428136, 976716915, 975995040, 975262532, 974519409,
  973765691, 973001397, 972226547, 971441161, 970645257, 969838857, 969021979, 968194645, 967356874, 966508686,
  965650102, 964781142, 963901827, 963012177, 962112213, 961201956, 960281426, 959350645, 958409633, 957458411,
  956497002, 955525425, 954543702, 953551855, 952549906, 951537875, 950515784, 949483656, 948441511, 947389372,
  946327260, 945255199, 944173208, 943081312, 941979532, 940867890, 939746408, 938615110, 937474017, 936323152,
  935162537, 933992196, 932812151, 931622424, 930423039, 929214018, 927995384, 926767161, 925529371, 924282038,
  923025184, 921758833, 920483008, 919197732, 917903029, 916598922, 915285436, 913962595, 912630422, 911288942,
  909938180, 908578161, 907208909, 905830450, 904442809, 903046011, 901640082, 900225048, 898800935, 897367768,
  895925574, 894474379, 893014210, 891545093, 890067054, 888580121, 887084321, 885579679, 884066225, 882543984,
  881012984, 879473253, 877924819, 876367707, 874801948, 873227567, 871644594, 870053056, 868452981, 866844397,
  865227333, 863601816, 861967876, 860325540, 858674837, 857015795, 855348444, 853672811, 851988925, 850296815,
  848596511, 846888039, 845171431, 843446713, 841713916, 839973068, 838224199, 836467337, 834702511, 832929750,
  831149085, 829360543, 827564153, 825759946, 823947950, 822128194, 820300708, 818465521, 816622662, 814772160,
  812914044, 811048344, 809175090, 807294309, 805406032, 803510288, 801607105, 799696514, 797778543, 795853222,
  793920579, 791980644, 790033447, 788079015, 786117379, 784148567, 782172609, 780189533, 778199368, 776202145,
  774197891, 772186635, 770168407, 768143235, 766111148, 764072176, 762026346, 759973687, 757914229, 755848000,
  753775029, 751695343, 749608973, 747515945, 745416290, 743310034, 741197208, 739077838, 736951953, 734819582,
  732680752, 730535492, 728383830, 726225794, 724061412, 721890712, 719713721, 717530469, 715340981, 713145286,
  710943413, 708735387, 706521237, 704300991, 702074676, 699842318, 697603946, 695359587, 693109267, 690853015,
  688590856, 686322818, 684048929, 681769232, 679483772, 677192595, 674895743, 672593261, 670285192, 667971578,
  665652463, 663327889, 660997897, 658662530, 656321829, 653975834, 651624587, 649268128, 646906497, 644539734,
  642167878, 639790969, 637409045, 635022145, 632630307, 630233569, 627831969, 625425544, 623014332, 620598369,
  618177692, 615752337, 613322339, 610887736, 608448561, 606004851, 603556640, 601103963, 598646854, 596185347,
  593719477, 591249276, 588774778, 586296016, 583813023, 581325831, 578834473, 576338981, 573839386, 571335720,
  568828015, 566316301, 563800609, 561280970, 558757415, 556229973, 553698674, 551163548, 548624625, 546081933,
  543535502, 540985360, 538431536, 535874058, 533312954, 530748253, 528179982, 525608168, 523032838, 520454021,
  517871741, 515286027, 512696905, 510104400, 507508539, 504909347, 502306851, 499701075, 497092045, 494479786,
  491864323, 489245680, 486623882, 483998953, 481370918, 478739799, 476105621, 473468408, 470828182, 468184967,
  465538786, 462889661, 460237616, 457582673, 454924853, 452264180, 449600675, 446934360, 444265256, 441593386,
  438918770, 436241429, 433561384, 430878657, 428193267, 425505236, 422814583, 420121329, 417425494, 414727097,
  412026159, 409322698, 406616735, 403908288, 401197377, 398484021, 395768238, 393050047, 390329467, 387606515,
  384881211, 382153572, 379423616, 376691362, 373956826, 371220026, 368480981, 365739706, 362996219, 360250538,
  357502678, 354752658, 352002638, 349252618, 346502598, 343752578, 341002558, 338252538, 335502518, 332752498,
  330002478, 327252458, 324502438, 321752418, 319002398, 316252378, 313502358, 310752338, 308002318, 305252298,
  302502278, 299752258, 297002238, 294252218, 291502198, 288752178, 286002158, 283252138, 280502118, 277752098,
  275002078, 272252058, 269502038, 266752018, 264001998, 261251978, 258501958, 255751938, 253001918, 250251898,
  247501878, 244751858, 242001838, 239251818, 236501798, 233751778, 231001758, 228251738, 225501718, 222751698,
  220001678, 217251658, 214501638, 211751617, 209001596, 206251575, 203501554, 200751533, 198001512, 195251491,
  192501470, 189751449, 187001428, 184251407, 181501386, 178751365, 176001344, 173251323, 170501302, 167751281,
  165001260, 162251239, 159501218, 156751197, 154001176, 151251155, 148501134, 145751113, 143001092, 140251071,
  137501050, 134751029, 132001008, 129250987, 126500966, 123750945, 121000924, 118250903, 115500882, 112750861,
  110000840, 107250819, 104500798, 101750777, 99000756, 96250735, 93500714, 90750693, 88000672, 85250651,
  82500630, 79750609, 77000588, 74250567, 71500546, 68750525, 66000504, 63250483, 60500462, 57750441,
  55000420, 52250399, 49500378, 46750357, 44000336, 41250315, 38500294, 35750273, 33000252, 30250231,
  27500210, 24750189, 22000168, 19250147, 16500126, 13750105, 11000084, 8250063, 5500042, 2750021,
  0]

private def u130 : List Nat :=
[0, 334823618, 668927730, 1002312337, 1334977438, 1666923034, 1998149124, 2328655709, 2658442789, 2987510363,
  3315858433, 3643486996, 3970396054, 4296585606, 4622055653, 4946806194, 5270837230, 5594148760, 5916740785, 6238613304,
  6559766318, 6880199827, 7199913830, 7518908327, 7837183319, 8154738805, 8471574786, 8787691261, 9103088231, 9417765696,
  9731723655, 10044962110, 10357481058, 10669280501, 10980360439, 11290720871, 11600361798, 11909283220, 12217485137, 12524967548,
  12831730454, 13137773856, 13443097752, 13747702143, 14051587029, 14354752410, 14657198286, 14958924657, 15259931523, 15560218885,
  15859786742, 16158635094, 16456763943, 16754173286, 17050863124, 17346833458, 17642084287, 17936615612, 18230427432, 18523519748,
  18815892560, 19107545867, 19398479671, 19688693970, 19978188765, 20266964056, 20555019842, 20842356124, 21128972902, 21414870176,
  21700047946, 21984506212, 22268244974, 22551264233, 22833563987, 23115144237, 23396004983, 23676146224, 23955567961, 24234270194,
  24512252923, 24789516148, 25066059869, 25341884085, 25616988798, 25891374006, 26165039709, 26437985908, 26710212603, 26981719793,
  27252507478, 27522575659, 27791924335, 28060553506, 28328463172, 28595653333, 28862123990, 29127875141, 29392906787, 29657218928,
  29920811563, 30183684693, 30445838317, 30707272436, 30967987049, 31227982156, 31487257757, 31745813853, 32003650442, 32260767525,
  32517165101, 32772843171, 33027801734, 33282040791, 33535560341, 33788360384, 34040440920, 34291801949, 34542443471, 34792365487,
  35041567995, 35290050996, 35537814489, 35784858475, 36031182954, 36276787925, 36521673389, 36765839345, 37009285794, 37252012735,
  37494020169, 37735308096, 37975876515, 38215725426, 38454854830, 38693264726, 38930955115, 39167925997, 39404177371, 39639709238,
  39874521598, 40108614451, 40341987798, 40574641638, 40806575973, 41037790800, 41268286121, 41498061936, 41727118245, 41955455049,
  42183072347, 42409970140, 42636148428, 42861607211, 43086346490, 43310366264, 43533666534, 43756247301, 43978108565, 44199250325,
  44419672582, 44639375336, 44858358588, 45076622338, 45294166586, 45510991332, 45727096577, 45942482320, 46157148562, 46371095304,
  46584322545, 46796830287, 47008618528, 47219687269, 47430036510, 47639666252, 47848576494, 48056767237, 48264238481, 48470990225,
  48677022470, 48882335216, 49086928463, 49290802211, 49493956460, 49696391210, 49898106461, 50099102212, 50299378464, 50498935216,
  50697772468, 50895890220, 51093288472, 51289967224, 51485926475, 51681166225, 51875686474, 52069487221, 52262568466, 52454930209,
  52646572449, 52837495186, 53027698420, 53217182149, 53405946373, 53593991092, 53781316306, 53967922014, 54153808215, 54338974909,
  54523422095, 54707149773, 54890157942, 55072446602, 55254015752, 55434865392, 55614995521, 55794406139, 55973097246, 56151068839,
  56328320919, 56504853485, 56680666537, 56855760074, 57030134096, 57203788603, 57376723594, 57548939068, 57720435026, 57891211467,
  58061268390, 58230605795, 58399223682, 58567122051, 58734300902, 58900760234, 59066500048, 59231520343, 59395821119, 59559402376,
  59722264114, 59884406333, 60045829034, 60206532217, 60366515882, 60525780029, 60684324659, 60842149772, 60999255368, 61155641448,
  61311308013, 61466255063, 61620482599, 61773990622, 61926779133, 62078848132, 62230197621, 62380827600, 62530738070, 62679929033,
  62828400489, 62976152440, 63123184887, 63269497831, 63415091274, 63559965217, 63704119661, 63847554608, 63990270059, 64132266016,
  64273542480, 64414099453, 64553936936, 64693054931, 64831453440, 64969132464, 65106092004, 65242332062, 65377852641, 65512653740,
  65646735361, 65780097506, 65912740176, 66044663372, 66175867095, 66306351347, 66436116128, 66565161439, 66693487281, 66821093654,
  66947980558, 67074147994, 67199595962, 67324324462, 67448333493, 67571623055, 67694193147, 67816043769, 67937174920, 68057586598,
  68177278802, 68296251531, 68414504783, 68532038557, 68648852852, 68764947663, 68880322990, 68994978830, 69108915180, 69222132039,
  69334629403, 69446407270, 69557465637, 69667804500, 69777423857, 69886323705, 69994504041, 70101964861, 70208706163, 70314727942,
  70420030196, 70524612922, 70628476116, 70731619774, 70834043894, 70935748472, 71036733506, 71136998992, 71236544927, 71335371308,
  71433478132, 71530865396, 71627533098, 71723481235, 71818709805, 71913218805, 72007008233, 72100078088, 72192428367, 72284059070,
  72374970194, 72465161738, 72554633701, 72643386083, 72731418883, 72818732100, 72905325735, 72991199788, 73076354259, 73160789148,
  73244504457, 73327500187, 73409776339, 73491332915, 73572169917, 73652287347, 73731685208, 73810363502, 73888322233, 73965561404,
  74042081019, 74117881082, 74192961597, 74267322568, 74340964000, 74413885899, 74486088269, 74557571116, 74628334446, 74698378265,
  74767702579, 74836307395, 74904192719, 74971358559, 75037804921, 75103531813, 75168539242, 75232827216, 75296395742, 75359244828,
  75421374482, 75482784713, 75543475528, 75603446935, 75662698942, 75721231558, 75779044790, 75836138647, 75892513136, 75948168265,
  76003104042, 76057320474, 76110817568, 76163595331, 76215653770, 76266992891, 76317612699, 76367513200, 76416694399, 76465156301,
  76512898909, 76559922226, 76606226255, 76651810997, 76696676453, 76740822623, 76784249506, 76826957100, 76868945402, 76910214408,
  76950764111, 76990594505, 77029705581, 77068097328, 77105769735, 77142722788, 77178956471, 77214470769, 77249265664, 77283341137,
  77316697169, 77349333739, 77381250827, 77412448411, 77442926469, 77472684979, 77501723919, 77530043266, 77557642998, 77584523092,
  77610683527, 77636124280, 77660845330, 77684846655, 77708128235, 77730690050, 77752532081, 77773654309, 77794056717, 77813739287,
  77832702003, 77850944851, 77868467816, 77885270885, 77901354047, 77916717290, 77931360606, 77945283986, 77958487423, 77970970911,
  77982734446, 77993778024, 78004101644, 78013705306, 78022589011, 78030752761, 78038196561, 78044920416, 78050924333, 78056208321,
  78060772390, 78064616552, 78067740820, 78070145208, 78071829733, 78072794412, 78073039265, 78072564312, 78071369574, 78069455075,
  78066820840, 78063466894, 78059393265, 78054599981, 78049087071, 78042854566, 78035902497, 78028230897, 78019839800, 78010729240,
  78000899252, 77990349873, 77979081139, 77967093088, 77954385757, 77940959186, 77926813413, 77911948478, 77896364420, 77880061280,
  77863039097, 77845297911, 77826837762, 77807658690, 77787760734, 77767143932, 77745808324, 77723753947, 77700980838, 77677489033,
  77653278568, 77628349477, 77602701792, 77576335545, 77549250766, 77521447484, 77492925725, 77463685513, 77433726871, 77403049818,
  77371654374, 77339540553, 77306708367, 77273157825, 77238888933, 77203901694, 77168196107, 77131772167, 77094629865, 77056769187,
  77018190116, 76978892629, 76938876698, 76898142291, 76856689368, 76814517885, 76771627790, 76728019026, 76683691528, 76638645224,
  76592880034, 76546395869, 76499192633, 76451270219, 76402628512, 76353267385, 76303186700, 76252386309, 76200866051, 76148625751,
  76095665220, 76041984254, 75987582633, 75932460119, 75876616491, 75820051546, 75762765102, 75704756989, 75646027055, 75586575163,
  75526401198, 75465505054, 75403886640, 75341545880, 75278482711, 75214697086, 75150188969, 75084958337, 75019005181, 74952329503,
  74884931317, 74816810647, 74747967530, 74678402012, 74608114150, 74537104011, 74465371670, 74392917212, 74319740731, 74245842329,
  74171222116, 74095880210, 74019816735, 73943031823, 73865525611, 73787298246, 73708349877, 73628680661, 73548290758, 73467180334,
  73385349559, 73302798607, 73219527656, 73135536888, 73050826493, 72965396672, 72879247629, 72792379568, 72704792696, 72616487217,
  72527463339, 72437721267, 72347261206, 72256083366, 72164187955, 72071575179, 71978245242, 71884198344, 71789434683, 71693954452,
  71597757845, 71500845048, 71403216245, 71304871613, 71205811326, 71106035551, 71005544451, 70904338183, 70802416896, 70699780736,
  70596429842, 70492364345, 70387584368, 70282090024, 70175881418, 70068958644, 69961321788, 69852970924, 69743906115, 69634127412,
  69523634855, 69412428472, 69300508276, 69187874270, 69074526441, 68960464763, 68845689194, 68730199675, 68613996133, 68497078476,
  68379446595, 68261100363, 68142039634, 68022264242, 67901774002, 67780568706, 67658648125, 67536012007, 67412660077, 67288592035,
  67163807555, 67038306286, 66912087846, 66785151829, 66657497797, 66529125281, 66400033782, 66270222765, 66139691661, 66008439864,
  65876466729, 65743771572, 65610353665, 65476212238, 65341346473, 65205755505, 65069438418, 64932394240, 64794621942, 64656120436,
  64516888568, 64376925115, 64236228780, 64094798191, 63952631888, 63809728319, 63666085834, 63521702671, 63376576949, 63230706650,
  63084089606, 62936723472, 62788605693, 62639738392, 62490123738, 62339763778, 62188660398, 62036815531, 61884231073, 61730909603,
  61576852339, 61422061109, 61266537701, 61110283867, 60953301322, 60795591743, 60637156770, 60477998006, 60318116971, 60157515193,
  59996194162, 59834155330, 59671400112, 59507929885, 59343745940, 59178849577, 59013242060, 58846924612, 58679898418, 58512164577,
  58343724196, 58174578344, 58004728051, 57834174307, 57662918063, 57490960230, 57318301677, 57144943182, 56970885534, 56796129481,
  56620675732, 56444524952, 56267677764, 56090135426, 55911899711, 55732970982, 55553349678, 55373036073, 55192030400, 55010332964,
  54827943906, 54644863321, 54461091989, 54276629906, 54091477020, 53905633232, 53719098392, 53531872303, 53343954718, 53155345469,
  52966044206, 52776050525, 52585363971, 52393984171, 52201910560, 52009142515, 51815679501, 51621520781, 51426666001, 51231114449,
  51034865202, 50837917275, 50640269618, 50441921117, 50242870751, 50043117271, 49842659356, 49641495615, 49439624587, 49237044905,
  49033754953, 48829753035, 48625037376, 48419606380, 48213458240, 48006590661, 47799001675, 47590689128, 47381650596, 47171883873,
  46961386306, 46750155536, 46538188650, 46325482919, 46112035416, 45897843074, 45682902729, 45467211053, 45250764549, 45033559601,
  44815592439, 44596859133, 44377355601, 44157077545, 43936020667, 43714180279, 43491551482, 43268129157, 43043907950, 42818882253,
  42593046199, 42366393627, 42138918075, 41910612752, 41681470600, 41451484063, 41220645166, 40988945482, 40756376082, 40522927485,
  40288589603, 40053351668, 39817202182, 39580128727, 39342117895, 39103155139, 38863224560, 38622308672, 38380388034, 38137440802,
  37893442065, 37648362127, 37402806540, 37156783227, 36910278809, 36663274302, 36415777647, 36167785963, 35919389946, 35670415294,
  35420942296, 35170967938, 34920489168, 34669502891, 34418005968, 34165995218, 33913467414, 33660413381, 33406835707, 33152731024,
  32898095914, 32642926910, 32387220493, 32130966900, 31874168703, 31616822223, 31358923733, 31100469425, 30841448976, 30581864947,
  30321713373, 30060990198, 29799691314, 29537812546, 29275349650, 29012298311, 28748647214, 28484398832, 28219548627, 27954091980,
  27688024191, 27421340479, 27154123750, 26886442382, 26618115037, 26349151327, 26079530973, 25809248475, 25538313620, 25266705320,
  24994417781, 24721540120, 24447971145, 24173704675, 23898734434, 23623053984, 23346656770, 23069536115, 22791702316, 22513131210,
  22233815676, 21953748398, 21672939931, 21391364595, 21109014599, 20825900652, 20541995816, 20257349284, 19971914197, 19685662299,
  19398584584, 19110671776, 18821914378, 18532323500, 18241868231, 17950538290, 17658323135, 17365211887, 17071215856, 16776301029,
  16480455550, 16183667230, 15885957810, 15587298141, 15287622840, 14986972455, 14685320514, 14382629902, 14078926478, 13774150082,
  13468336138, 13161410251, 12853393622, 12544257459, 12233980939, 11922548153, 11609934827, 11296115483, 10981071225, 10664778418,
  10347212561, 10028349932, 9708158219, 9386633386, 9063720102, 8739386538, 8413599136, 8086322162, 7757517421, 7427145133,
  7095161744, 6761521827, 6426176045, 6089082950, 5750170680, 5409377434, 5066636186, 4721873414, 4375008428, 4025952802,
  3674607975, 3320868387, 2964602943, 2605670679, 2243909491, 1879129794, 1511109068, 1139575651, 764197766, 384554946,
  0]

private def c169_out : List Nat :=
[0, 324711768, 648763864, 972155934, 1294887627, 1616958592, 1938368482, 2259116951, 2579203655, 2898628253,
  3217390405, 3535489773, 3852926022, 4169698819, 4485807831, 4801252729, 5116033186, 5430148875, 5743599473, 6056384658,
  6368504109, 6679957509, 6990744541, 7300864891, 7610318246, 7919104296, 8227222732, 8534673246, 8841455534, 9147569292,
  9453014219, 9757790015, 10061896381, 10365333022, 10668099642, 10970195949, 11271621652, 11572376462, 11872460091, 12171872253,
  12470612664, 12768681041, 13066077103, 13362800571, 13658851168, 13954228617, 14248932644, 14542962977, 14836319344, 15129001476,
  15421009105, 15712341964, 16002999789, 16292982317, 16582289285, 16870920434, 17158875506, 17446154243, 17732756390, 18018681693,
  18303929899, 18588500757, 18872394018, 19155609434, 19438146758, 19720005745, 20001186151, 20281687734, 20561510253, 20840653469,
  21119117144, 21396901042, 21674004927, 21950428565, 22226171724, 22501234173, 22775615683, 23049316025, 23322334972, 23594672299,
  23866327781, 24137301196, 24407592322, 24677200939, 24946126827, 25214369769, 25481929549, 25748805952, 26014998763, 26280507771,
  26545332764, 26809473532, 27072929866, 27335701558, 27597788403, 27859190195, 28119906731, 28379937808, 28639283224, 28897942779,
  29155916274, 29413203512, 29669804296, 29925718430, 30180945720, 30435485972, 30689338995, 30942504598, 31194982591, 31446772786,
  31697874995, 31948289032, 32198014711, 32447051849, 32695400262, 32943059768, 33190030187, 33436311339, 33681903045, 33926805127,
  34171017409, 34414539715, 34657371871, 34899513703, 35140965039, 35381725707, 35621795537, 35861174359, 36099862005, 36337858308,
  36575163101, 36811776219, 37047697497, 37282926772, 37517463881, 37751308663, 37984460957, 38216920603, 38448687442, 38679761317,
  38910142070, 39139829546, 39368823589, 39597124045, 39824730761, 40051643585, 40277862364, 40503386949, 40728217189, 40952352935,
  41175794040, 41398540356, 41620591736, 41841948036, 42062609110, 42282574815, 42501845008, 42720419546, 42938298288, 43155481094,
  43371967824, 43587758338, 43802852499, 44017250170, 44230951214, 44443955495, 44656262878, 44867873229, 45078786415, 45289002303,
  45498520762, 45707341660, 45915464867, 46122890254, 46329617691, 46535647051, 46740978207, 46945611032, 47149545400, 47352781186,
  47555318266, 47757156517, 47958295815, 48158736039, 48358477067, 48557518779, 48755861055, 48953503775, 49150446822, 49346690077,
  49542233424, 49737076746, 49931219928, 50124662855, 50317405412, 50509447487, 50700788966, 50891429738, 51081369691, 51270608714,
  51459146697, 51646983531, 51834119108, 52020553319, 52206286058, 52391317218, 52575646692, 52759274376, 52942200165, 53124423955,
  53305945643, 53486765126, 53666882302, 53846297070, 54025009330, 54203018981, 54380325924, 54556930061, 54732831293, 54908029523,
  55082524654, 55256316589, 55429405233, 55601790492, 55773472270, 55944450474, 56114725011, 56284295788, 56453162713, 56621325695,
  56788784643, 56955539466, 57121590075, 57286936380, 57451578293, 57615515726, 57778748591, 57941276801, 58103100269, 58264218910,
  58424632638, 58584341367, 58743345013, 58901643492, 59059236720, 59216124614, 59372307091, 59527784068, 59682555464, 59836621196,
  59989981184, 60142635346, 60294583602, 60445825872, 60596362076, 60746192134, 60895315967, 61043733496, 61191444643, 61338449330,
  61484747479, 61630339012, 61775223852, 61919401922, 62062873146, 62205637448, 62347694751, 62489044980, 62629688060, 62769623916,
  62908852474, 63047373659, 63185187397, 63322293615, 63458692240, 63594383199, 63729366420, 63863641830, 63997209358, 64130068932,
  64262220482, 64393663937, 64524399227, 64654426282, 64783745032, 64912355409, 65040257344, 65167450769, 65293935617, 65419711820,
  65544779311, 65669138024, 65792787893, 65915728852, 66037960837, 66159483783, 66280297626, 66400402302, 66519797748, 66638483902,
  66756460702, 66873728086, 66990285993, 67106134362, 67221273133, 67335702247, 67449421645, 67562431269, 67674731060, 67786320961,
  67897200915, 68007370866, 68116830759, 68225580538, 68333620148, 68440949535, 68547568646, 68653477427, 68758675826, 68863163791,
  68966941271, 69070008215, 69172364572, 69274010293, 69374945328, 69475169629, 69574683147, 69673485835, 69771577645, 69868958531,
  69965628447, 70061587347, 70156835185, 70251371917, 70345197499, 70438311887, 70530715037, 70622406906, 70713387452, 70803656633,
  70893214406, 70982060731, 71070195566, 71157618870, 71244330603, 71330330725, 71415619196, 71500195977, 71584061028, 71667214310,
  71749655783, 71831385409, 71912403150, 71992708966, 72072302819, 72151184671, 72229354483, 72306812216, 72383557832, 72459591291,
  72534912555, 72609521585, 72683418342, 72756602786, 72829074877, 72900834574, 72971881837, 73042216624, 73111838893, 73180748602,
  73248945708, 73316430167, 73383201933, 73449260961, 73514607204, 73579240614, 73643161143, 73706368740, 73768863354, 73830644934,
  73891713429, 73952068785, 74011710950, 74070639870, 74128855493, 74186357764, 74243146630, 74299222038, 74354583934, 74409232265,
  74463166977, 74516388018, 74568895336, 74620688879, 74671768596, 74722134435, 74771786347, 74820724283, 74868948193, 74916458030,
  74963253747, 75009335298, 75054702637, 75099355720, 75143294504, 75186518946, 75229029006, 75270824643, 75311905819, 75352272495,
  75391924635, 75430862204, 75469085167, 75506593492, 75543387147, 75579466101, 75614830325, 75649479791, 75683414473, 75716634346,
  75749139386, 75780929571, 75812004880, 75842365293, 75872010792, 75900941360, 75929156982, 75956657643, 75983443330, 76009514031,
  76034869736, 76059510435, 76083436121, 76106646786, 76129142425, 76150923032, 76171988604, 76192339139, 76211974635, 76230895091,
  76249100507, 76266590884, 76283366224, 76299426529, 76314771803, 76329402050, 76343317274, 76356517480, 76369002674, 76380772862,
  76391828050, 76402168244, 76411793451, 76420703679, 76428898934, 76436379223, 76443144552, 76449194929, 76454530359, 76459150849,
  76463056404, 76466247028, 76468722726, 76470483502, 76471529358, 76471860295, 76471476314, 76470377414, 76468563593, 76466034847,
  76462791171, 76458832558, 76454158999, 76448770483, 76442666997, 76435848525, 76428315050, 76420066551, 76411103005, 76401424385,
  76391030662, 76379921802, 76368097769, 76355558522, 76342304017, 76328334204, 76313649031, 76298248439, 76282132365, 76265300740,
  76247753489, 76229490533, 76210511784, 76190817150, 76170406529, 76149279814, 76127436888, 76104877627, 76081601897, 76057609555,
  76032900448, 76007474410, 75981331266, 75954470826, 75926892887, 75898597260, 75869583768, 75839852250, 75809402555, 75778234546,
  75746348096, 75713743096, 75680419443, 75646377047, 75611615829, 75576135719, 75539936660, 75503018604, 75465381513, 75427025359,
  75387950123, 75348155795, 75307642374, 75266409868, 75224458292, 75181787671, 75138398036, 75094289427, 75049461889, 75003915476,
  74957650248, 74910666270, 74862963615, 74814542362, 74765402594, 74715544400, 74664967874, 74613673115, 74561660228, 74508929319,
  74455480500, 74401313887, 74346429599, 74290827758, 74234508489, 74177471923, 74119718203, 74061247471, 74002059871, 73942155549,
  73881534651, 73820197324, 73758143715, 73695373970, 73631888239, 73567686672, 73502769416, 73437136619, 73370788425, 73303724977,
  73235946416, 73167452881, 73098244507, 73028321427, 72957683770, 72886331663, 72814265227, 72741484581, 72667989838, 72593781107,
  72518858494, 72443222100, 72366872020, 72289808344, 72212031153, 72133540522, 72054336520, 71974419208, 71893788638, 71812444854,
  71730387891, 71647617775, 71564134524, 71479938145, 71395028634, 71309405978, 71223070154, 71136021124, 71048258840, 70959783241,
  70870594252, 70780691785, 70690075738, 70598745994, 70506702421, 70413944870, 70320473178, 70226287162, 70131386624, 70035771345,
  69939441089, 69842395598, 69744634594, 69646157777, 69546964826, 69447055395, 69346429115, 69245085592, 69143024405, 69040245104,
  68936747212, 68832530221, 68727593590, 68621936747, 68515559083, 68408459954, 68300638676, 68192094527, 68082826741, 67972834505,
  67862116961, 67750673198, 67638502250, 67525603095, 67411974649, 67297615759, 67182525200, 67066701670, 66950143779, 66832850041,
  66714818866, 66596048543, 66476537223, 66356282894, 66235287137, 66113551572, 65991077730, 65867867020, 65743920890, 65619240763,
  65493828589, 65367685276, 65240812202, 65113210718, 64984882149, 64855827795, 64726048929, 64595546797, 64464322620, 64332377556,
  64199712773, 64066329410, 63932228581, 63797411373, 63661878844, 63525631989, 63388671812, 63250999291, 63112615373, 62973520980,
  62833716965, 62693204192, 62551983498, 62410055688, 62267421541, 62124081804, 61980037196, 61835288406, 61689836053, 61543680764,
  61396823139, 61249263744, 61101003116, 60952041760, 60802380668, 60652021231, 60500963759, 60349208617, 60196756048, 60043606260,
  59889759519, 59735215964, 59579975699, 59424039355, 59267406960, 59110078505, 58952053945, 58793333196, 58633916137, 58473802607,
  58312992507, 58151485597, 57989281594, 57826380175, 57662781082, 57498483904, 57333488189, 57167793549, 57001399441, 56834305614,
  56666511543, 56498016538, 56328819860, 56158920720, 55988318277, 55817011760, 55645000221, 55472282656, 55298858005, 55124725149,
  54949883043, 54774330448, 54598066061, 54421088514, 54243396578, 54064988856, 53885863575, 53706019210, 53525454090, 53344166334,
  53162154225, 52979415700, 52795948918, 52611751609, 52426821641, 52241156725, 52054754463, 51867612375, 51679727854, 51491098156,
  51301720443, 51111591753, 50920708997, 50729068964, 50536668270, 50343503528, 50149571043, 49954866954, 49759387224, 49563127629,
  49366083743, 49168250931, 48969624329, 48770198832, 48569969073, 48368929471, 48167074055, 47964396521, 47760890208, 47556548058,
  47351362578, 47145325795, 46938429201, 46730663714, 46522019529, 46312486065, 46102051845, 45890704339, 45678429772, 45465212845,
  45251036386, 45035880836, 44819722923, 44603175468, 44386298311, 44169118698, 43951542208, 43733567038, 43515187099, 43296404816,
  43077218330, 42857625761, 42637625208, 42417210364, 42196383680, 41975143196, 41753486929, 41531412878, 41308914498, 41085985158,
  40862631902, 40638861855, 40414654407, 40190002699, 39964923279, 39739409254, 39513463164, 39287106699, 39060304083, 38833048172,
  38605341457, 38377191367, 38148585696, 37919522014, 37689997852, 37460010733, 37229558138, 36998642620, 36767261631, 36535407417,
  36303077322, 36070273934, 35836994564, 35603247132, 35369018257, 35134288951, 34899067154, 34663349982, 34427228127, 34190527286,
  33953327742, 33715626481, 33477420446, 33238706540, 32999481621, 32759742504, 32519485959, 32278702809, 32037395637, 31795561072,
  31553195693, 31310296030, 31066858559, 30822873515, 30578343466, 30333264727, 30087633569, 29841446180, 29594692233, 29347374284,
  29099488364, 28851030414, 28601996321, 28352381905, 28102182919, 27851395041, 27600006953, 27348021123, 27095433008, 26842237984,
  26588431346, 26334008308, 26079051770, 25823630104, 25567561967, 25310856965, 25053494814, 24795470007, 24536792325, 24277440674,
  24017409254, 23756787175, 23495473237, 23233461254, 22970744941, 22707317855, 22443173431, 22178304985, 21912722806, 21646402724,
  21379337609, 21111520136, 20842960851, 20573634064, 20303531976, 20032665286, 19761007046, 19488606438, 19215416593, 18941409244,
  18666575375, 18390905696, 18114390698, 17837041479, 17558827115, 17279737311, 16999761512, 16718888824, 16437130543, 16154452639,
  15870843240, 15586290141, 15300815066, 15014388846, 14726946080, 14438527296, 14149106000, 13858645057, 13567170302, 13274621552,
  12981034206, 12686333842, 12390541634, 12093628761, 11795574370, 11496362519, 11195968900, 10894368000, 10591540883, 10287463874,
  9982112430, 9675462780, 9367482565, 9058167695, 8747462782, 8435335936, 8121753533, 7806679767, 7490076366, 7171903465,
  6852117416, 6530672691, 6207519838, 5882617285, 5555893029, 5227285112, 4896726327, 4564142948, 4229454049, 3892570929,
  3553394702, 3211819416, 2867713499, 2520935390, 2171322218, 1818683375, 1462794907, 1103383006, 740112311, 372555194,
  0]

private def c170_m0 : List Nat :=
[0, 283390822, 566177935, 848361284, 1129940815, 1410916475, 1691288211, 1971055969, 2250219697, 2528779341,
  2806734848, 3084086166, 3360833243, 3636976026, 3912514464, 4187448504, 4461778095, 4735503185, 5008623723, 5281139658,
  5553050938, 5824357513, 6095059333, 6365156346, 6634648503, 6903535753, 7171818047, 7439495335, 7706567567, 7973034694,
  8238896667, 8504153436, 8768804953, 9032851170, 9296292038, 9559127509, 9821357535, 10082982068, 10344001060, 10604414465,
  10864222234, 11123424321, 11382020679, 11640011262, 11897396023, 12154174916, 12410347894, 12665914912, 12920875924, 13175230885,
  13428979750, 13682122473, 13934659010, 14186589316, 14437913347, 14688631058, 14938742405, 15188247345, 15437145833, 15685437827,
  15933123283, 16180202158, 16426674409, 16672539993, 16917798868, 17162450991, 17406496321, 17649934815, 17892766432, 18134991130,
  18376608867, 18617619603, 18858023296, 19097819905, 19337009390, 19575591710, 19813566825, 20050934695, 20287695279, 20523848538,
  20759394432, 20994332921, 21228663966, 21462387527, 21695503566, 21928012043, 22159912919, 22391206156, 22621891714, 22851969556,
  23081439642, 23310301935, 23538556396, 23766202987, 23993241670, 24219672407, 24445495160, 24670709891, 24895316563, 25119315138,
  25342705579, 25565487849, 25787661910, 26009227725, 26230185257, 26450534469, 26670275325, 26889407787, 27107931819, 27325847385,
  27543154448, 27759852972, 27975942921, 28191424258, 28406296948, 28620560955, 28834216243, 29047262777, 29259700521, 29471529440,
  29682749499, 29893360663, 30103362897, 30312756166, 30521540436, 30729715673, 30937281842, 31144238909, 31350586841, 31556325603,
  31761455162, 31965975485, 32169886538, 32373188289, 32575880705, 32777963753, 32979437401, 33180301616, 33380556367, 33580201622,
  33779237349, 33977663517, 34175480095, 34372687052, 34569284358, 34765271982, 34960649894, 35155418064, 35349576462, 35543125059,
  35736063826, 35928392734, 36120111754, 36311220858, 36501720018, 36691609206, 36880888395, 37069557557, 37257616666, 37445065695,
  37631904617, 37818133407, 38003752038, 38188760486, 38373158725, 38556946730, 38740124477, 38922691941, 39104649099, 39285995927,
  39466732402, 39646858500, 39826374200, 40005279478, 40183574313, 40361258684, 40538332568, 40714795945, 40890648795, 41065891097,
  41240522831, 41414543977, 41587954516, 41760754429, 41932943697, 42104522302, 42275490226, 42445847452, 42615593962, 42784729739,
  42953254766, 43121169027, 43288472506, 43455165187, 43621247055, 43786718094, 43951578290, 44115827629, 44279466096, 44442493678,
  44604910361, 44766716131, 44927910976, 45088494883, 45248467839, 45407829833, 45566580852, 45724720885, 45882249921, 46039167948,
  46195474956, 46351170934, 46506255871, 46660729758, 46814592584, 46967844339, 47120485014, 47272514600, 47423933087, 47574740466,
  47724936728, 47874521864, 48023495865, 48171858723, 48319610429, 48466750975, 48613280353, 48759198554, 48904505570, 49049201392,
  49193286013, 49336759424, 49479621617, 49621872583, 49763512314, 49904540801, 50044958036, 50184764010, 50323958714, 50462542139,
  50600514275, 50737875114, 50874624645, 51010762858, 51146289742, 51281205287, 51415509482, 51549202315, 51682283775, 51814753848,
  51946612522, 52077859783, 52208495617, 52338520009, 52467932943, 52596734403, 52724924372, 52852502833, 52979469768, 53105825159,
  53231568987, 53356701234, 53481221880, 53605130906, 53728428292, 53851114019, 53973188067, 54094650417, 54215501049, 54335739943,
  54455367080, 54574382440, 54692786005, 54810577755, 54927757672, 55044325737, 55160281932, 55275626240, 55390358643, 55504479124,
  55617987667, 55730884256, 55843168876, 55954841511, 56065902147, 56176350770, 56286187367, 56395411926, 56504024434, 56612024880,
  56719413254, 56826189546, 56932353746, 57037905846, 57142845839, 57247173717, 57350889475, 57453993107, 57556484609, 57658363977,
  57759631208, 57860286300, 57960329251, 58059760062, 58158578733, 58256785266, 58354379663, 58451361927, 58547732062, 58643490073,
  58738635966, 58833169747, 58927091424, 59020401006, 59113098502, 59205183923, 59296657280, 59387518585, 59477767850, 59567405090,
  59656430319, 59744843553, 59832644808, 59919834102, 60006411452, 60092376878, 60177730399, 60262472036, 60346601811, 60430119745,
  60513025861, 60595320183, 60677002736, 60758073544, 60838532634, 60918380032, 60997615765, 61076239861, 61154252349, 61231653259,
  61308442620, 61384620463, 61460186819, 61535141719, 61609485196, 61683217283, 61756338013, 61828847420, 61900745538, 61972032401,
  62042708044, 62112772503, 62182225813, 62251068010, 62319299130, 62386919209, 62453928283, 62520326389, 62586113563, 62651289842,
  62715855263, 62779809862, 62843153675, 62905886739, 62968009090, 63029520763, 63090421794, 63150712219, 63210392072, 63269461388,
  63327920201, 63385768544, 63443006451, 63499633953, 63555651082, 63611057868, 63665854342, 63720040532, 63773616467, 63826582174,
  63878937678, 63930683004, 63981818176, 64032343216, 64082258145, 64131562983, 64180257747, 64228342453, 64275817116, 64322681749,
  64368936362, 64414580965, 64459615564, 64504040163, 64547854765, 64591059370, 64633653975, 64675638575, 64717013163, 64757777727,
  64797932254, 64837476726, 64876411124, 64914735424, 64952449599, 64989553619, 65026047448, 65061931048, 65097204376, 65131867385,
  65165920023, 65199362233, 65232193953, 65264415116, 65296025649, 65327025474, 65357414505, 65387192651, 65416359814, 65444915889,
  65472860762, 65500194311, 65526916407, 65553026909, 65578525686, 65603412617, 65627687592, 65651350513, 65674401291, 65696839844,
  65718666099, 65739879991, 65760481463, 65780470466, 65799846959, 65818610907, 65836762284, 65854301070, 65871227252, 65887540825,
  65903241790, 65918330154, 65932805931, 65946669141, 65959919809, 65972557968, 65984583655, 65995996914, 66006797793, 66016986348,
  66026562640, 66035526734, 66043878700, 66051618613, 66058746553, 66065262604, 66071166855, 66076459398, 66081140329, 66085209749,
  66088667763, 66091514478, 66093750005, 66095374460, 66096387960, 66096790627, 66096582586, 66095763964, 66094334891, 66092295499,
  66089645925, 66086386307, 66082516784, 66078037497, 66072948590, 66067250209, 66060942500, 66054025612, 66046499695, 66038364900,
  66029621380, 66020269288, 66010308778, 65999740005, 65988563124, 65976778292, 65964385664, 65951385397, 65937777648, 65923562573,
  65908740328, 65893311068, 65877274949, 65860632126, 65843382752, 65825526980, 65807064962, 65787996849, 65768322790, 65748042932,
  65727157422, 65705666404, 65683570020, 65660868411, 65637561718, 65613650085, 65589133653, 65564012561, 65538286944, 65511956934,
  65485022658, 65457484241, 65429341804, 65400595465, 65371245340, 65341291538, 65310734165, 65279573322, 65247809104, 65215441601,
  65182470898, 65148897075, 65114720205, 65079940356, 65044557591, 65008571965, 64971983527, 64934792320, 64896998379, 64858601736,
  64819602414, 64780000429, 64739795789, 64698988494, 64657578536, 64615565898, 64572950556, 64529732474, 64485911609, 64441487908,
  64396461308, 64350831736, 64304599109, 64257763332, 64210324302, 64162281904, 64113636010, 64064386480, 64014533163, 63964075895,
  63913014498, 63861348782, 63809078542, 63756203560, 63702723602, 63648638419, 63593947747, 63538651307, 63482748801, 63426239915,
  63369124317, 63311401657, 63253071566, 63194133655, 63134587515, 63074432716, 63013668807, 62952295313, 62890311736, 62827717553,
  62764512216, 62700695150, 62636265751, 62571223388, 62505567397, 62439297085, 62372411724, 62304910550, 62236792763, 62168057523,
  62098703949, 62028731115, 61958138048, 61886923726, 61815087072, 61742626950, 61669542162, 61595831441, 61521493443, 61446526741,
  61370929812, 61294701024, 61217838614, 61140344028, 61062218693, 60983464380, 60904083010, 60824075937, 60743444496, 60662189979,
  60580313684, 60497816892, 60414700863, 60330966840, 60246616022, 60161649614, 60076068803, 59989874757, 59903068626, 59815651515,
  59727624482, 59638988622, 59549745064, 59459894810, 59369438815, 59278378127, 59186713746, 59094446682, 59001578066, 58908108812,
  58814039787, 58719371868, 58624105969, 58528242927, 58431783561, 58334728670, 58237079034, 58138835414, 58039998580, 57940569284,
  57840548227, 57739936091, 57638733568, 57536941332, 57434560098, 57331590499, 57228033052, 57123888318, 57019156838, 56913839683,
  56807936892, 56701448976, 56594376426, 56486719712, 56378479282, 56269655565, 56160248966, 56050259871, 55939688608, 55828535520,
  55716800926, 55604485125, 55491588393, 55378110984, 55264053092, 55149414926, 55034196672, 54918398492, 54802020526, 54685062852,
  54567525562, 54449408724, 54330712383, 54211436559, 54091581247, 53971146416, 53850132012, 53728537913, 53606364013, 53483610180,
  53360276255, 53236362053, 53111867361, 52986792456, 52861138014, 52734903642, 52608089005, 52480693651, 52352717097, 52224158922,
  52095018583, 51965295506, 51834989644, 51704100355, 51572626966, 51440568769, 51307925023, 51174694953, 51040877749, 50906472666,
  50771478821, 50635895296, 50499721133, 50362955443, 50225597192, 50087645304, 49949098773, 49809956441, 49670217446, 49529880656,
  49388944777, 49247408472, 49105270357, 48962528999, 48819183039, 48675230945, 48530671132, 48385501964, 48239721749, 48093328872,
  47946321528, 47798697852, 47650455918, 47501593939, 47352109968, 47202001684, 47051267018, 46899903758, 46747909485, 46595281948,
  46442018554, 46288116934, 46133574296, 45978387987, 45822555202, 45666073028, 45508938477, 45351148435, 45192699656, 45033588802,
  44873812415, 44713366913, 44552248596, 44390453595, 44227978039, 44064817755, 43900968406, 43736425484, 43571184296, 43405239951,
  43238587353, 43071221179, 42903135870, 42734325608, 42564784366, 42394505727, 42223482948, 42051708932, 41879176187, 41705876792,
  41531802349, 41356943928, 41181292029, 41004836433, 40827566149, 40649469293, 40470532929, 40290742879, 40110083439, 39928537025,
  39746083639, 39562699217, 39378926994, 39194765230, 39010273764, 38825479841, 38640289041, 38454699561, 38268705312, 38082308719,
  37895507923, 37708301044, 37520686181, 37332657027, 37144216033, 36955361239, 36766090662, 36576402301, 36386289611, 36195745961,
  36004778395, 35813394039, 35621572281, 35429306263, 35236612533, 35043484198, 34849923798, 34655953023, 34461536097, 34266665876,
  34071344851, 33875580451, 33679360470, 33482682478, 33285544006, 33087942577, 32889875672, 32691345844, 32492350545, 32292882021,
  32092937616, 31892519918, 31691626238, 31490264497, 31288421312, 31086077696, 30883241589, 30679910107, 30476173942, 30271858791,
  30067044937, 29861729366, 29655909021, 29449580805, 29242741576, 29035388149, 28827517294, 28619119834, 28410198352, 28200749477,
  27990769788, 27780255815, 27569204034, 27357604680, 27145460321, 26932767272, 26719521804, 26505720105, 26291351848, 26076419589,
  25860919359, 25644847099, 25428198696, 25210969970, 24993156674, 24774754486, 24555752088, 24336151948, 24115949523, 23895140189,
  23673719241, 23451681893, 23229111045, 23006075070, 22782392623, 22558073311, 22333096850, 22107457733, 21881165741, 21654199780,
  21426554050, 21198317661, 20969389414, 20739763121, 20509432498, 20278391102, 20046632368, 19814149612, 19580953123, 19347018731,
  19112339306, 18876907523, 18640733928, 18403792831, 18166076433, 17927595433, 17688322883, 17448307965, 17207503810, 16965882151,
  16723433972, 16480149983, 16236020676, 15991057148, 15745228474, 15498524360, 15250934251, 15002447253, 14753074662, 14502782448,
  14251558739, 13999391330, 13746301945, 13492261415, 13237204339, 12981171245, 12724135639, 12466060386, 12206971321, 11946808261,
  11685606605, 11423291931, 11159885413, 10895358230, 10629689529, 10362863368, 10094855439, 9825640229, 9555198802, 9283507483,
  9010541729, 8736277770, 8460683245, 8183754065, 7905434842, 7625693686, 7344496973, 7061808897, 6777591186, 6491803975,
  6204403616, 5915344581, 5624577418, 5332060555, 5037721989, 4741499762, 4443326667, 4143128978, 3840825769, 3536328339,
  3229537802, 2920348206, 2608627979, 2294235560, 1977008078, 1656754925, 1333252147, 1006225936, 675340931, 340169504,
  0]

private def c170_out : List Nat :=
[0, 280797621, 560994961, 840591991, 1119588684, 1397985011, 1675780946, 1952976460, 2229571527, 2505566119,
  2780960208, 3055753768, 3329946772, 3603539192, 3876531002, 4148922175, 4420712684, 4691902502, 4962491604, 5232479962,
  5501867551, 5770654344, 6038840315, 6306425439, 6573409689, 6839793040, 7105575466, 7370756941, 7635337441, 7899316939,
  8162695411, 8425472831, 8687649175, 8949224417, 9210198533, 9470571498, 9730343288, 9989513878, 10248083244, 10506051361,
  10763418206, 11020183755, 11276347983, 11531910867, 11786872384, 12041232510, 12294991221, 12548148494, 12800704306, 13052658634,
  13304011455, 13554762746, 13804912485, 14054460649, 14303407215, 14551752161, 14799495465, 15046637105, 15293177059, 15539115304,
  15784451819, 16029186582, 16273319572, 16516850767, 16759780146, 17002107688, 17243833371, 17484957174, 17725479076, 17965399057,
  18204717095, 18443433170, 18681547262, 18919059349, 19155969412, 19392277430, 19627983382, 19863087249, 20097589010, 20331488645,
  20564786135, 20797481459, 21029574597, 21261065530, 21491954238, 21722240701, 21951924900, 22181006814, 22409486424, 22637363711,
  22864638655, 23091311236, 23317381435, 23542849232, 23767714608, 23991977544, 24215638019, 24438696015, 24661151512, 24883004490,
  25104254930, 25324902813, 25544948119, 25764390829, 25983230923, 26201468382, 26419103187, 26636135319, 26852564758, 27068391484,
  27283615479, 27498236723, 27712255197, 27925670882, 28138483758, 28350693807, 28562301009, 28773305346, 28983706798, 29193505346,
  29402700972, 29611293656, 29819283380, 30026670125, 30233453872, 30439634603, 30645212299, 30850186942, 31054558513, 31258326994,
  31461492366, 31664054612, 31866013713, 32067369652, 32268122410, 32468271970, 32667818314, 32866761425, 33065101285, 33262837877,
  33459971184, 33656501188, 33852427873, 34047751222, 34242471219, 34436587847, 34630101089, 34823010930, 35015317353, 35207020343,
  35398119883, 35588615959, 35778508555, 35967797655, 36156483245, 36344565310, 36532043836, 36718918808, 36905190211, 37090858032,
  37275922257, 37460382872, 37644239863, 37827493218, 38010142923, 38192188966, 38373631334, 38554470015, 38734704996, 38914336266,
  39093363813, 39271787625, 39449607691, 39626824000, 39803436541, 39979445304, 40154850279, 40329651455, 40503848823, 40677442372,
  40850432094, 41022817979, 41194600019, 41365778205, 41536352528, 41706322981, 41875689555, 42044452243, 42212611037, 42380165930,
  42547116915, 42713463985, 42879207133, 43044346354, 43208881641, 43372812988, 43536140390, 43698863841, 43860983336, 44022498870,
  44183410439, 44343718037, 44503421660, 44662521304, 44821016965, 44978908639, 45136196323, 45292880013, 45448959705, 45604435396,
  45759307084, 45913574765, 46067238437, 46220298096, 46372753741, 46524605369, 46675852977, 46826496563, 46976536125, 47125971661,
  47274803169, 47423030647, 47570654092, 47717673503, 47864088878, 48009900215, 48155107511, 48299710765, 48443709975, 48587105138,
  48729896252, 48872083315, 49013666324, 49154645276, 49295020169, 49434791000, 49573957765, 49712520461, 49850479085, 49987833632,
  50124584098, 50260730479, 50396272770, 50531210965, 50665545059, 50799275046, 50932400919, 51064922671, 51196840294, 51328153780,
  51458863121, 51588968306, 51718469326, 51847366170, 51975658826, 52103347281, 52230431523, 52356911537, 52482787310, 52608058826,
  52732726070, 52856789027, 52980247680, 53103102014, 53225352012, 53346997657, 53468038932, 53588475820, 53708308305, 53827536369,
  53946159995, 54064179166, 54181593865, 54298404076, 54414609782, 54530210966, 54645207613, 54759599706, 54873387230, 54986570169,
  55099148509, 55211122235, 55322491333, 55433255789, 55543415590, 55652970723, 55761921176, 55870266937, 55978007995, 56085144339,
  56191675960, 56297602848, 56402924994, 56507642391, 56611755030, 56715262905, 56818166010, 56920464340, 57022157890, 57123246656,
  57223730635, 57323609824, 57422884222, 57521553828, 57619618642, 57717078664, 57813933896, 57910184340, 58005829999, 58100870877,
  58195306979, 58289138310, 58382364876, 58474986685, 58567003744, 58658416062, 58749223648, 58839426513, 58929024667, 59018018123,
  59106406893, 59194190990, 59281370429, 59367945224, 59453915391, 59539280947, 59624041909, 59708198294, 59791750121, 59874697410,
  59957040180, 60038778452, 60119912248, 60200441589, 60280366498, 60359686998, 60438403113, 60516514867, 60594022286, 60670925395,
  60747224220, 60822918788, 60898009126, 60972495262, 61046377224, 61119655041, 61192328742, 61264398356, 61335863913, 61406725442,
  61476982975, 61546636541, 61615686172, 61684131899, 61751973752, 61819211763, 61885845964, 61951876385, 62017303058, 62082126015,
  62146345286, 62209960903, 62272972896, 62335381296, 62397186134, 62458387440, 62518985244, 62578979575, 62638370462, 62697157934,
  62755342019, 62812922744, 62869900136, 62926274220, 62982045022, 63037212566, 63091776876, 63145737974, 63199095881, 63251850618,
  63304002205, 63355550659, 63406495997, 63456838234, 63506577384, 63555713459, 63604246471, 63652176428, 63699503337, 63746227204,
  63792348033, 63837865824, 63882780578, 63927092291, 63970800958, 64013906571, 64056409119, 64098308590, 64139604968, 64180298235,
  64220388368, 64259875343, 64298759132, 64337039703, 64374717021, 64411791047, 64448261738, 64484129047, 64519392922, 64554053308,
  64588110144, 64621563365, 64654412901, 64686658676, 64718300608, 64749338609, 64779772587, 64809602440, 64838828062, 64867449338,
  64895466146, 64922878355, 64949685826, 64975888410, 65001485966, 65026478364, 65050865484, 65074647219, 65097823469, 65120394143,
  65142359158, 65163718439, 65184471919, 65204619538, 65224161245, 65243096995, 65261426750, 65279150480, 65296268162, 65312779779,
  65328685321, 65343984784, 65358678170, 65372765489, 65386246755, 65399121988, 65411391214, 65423054464, 65434111776, 65444563194,
  65454408766, 65463648546, 65472282592, 65480310966, 65487733737, 65494550976, 65500762758, 65506369164, 65511370278, 65515766188,
  65519556985, 65522742765, 65525323626, 65527299670, 65528671002, 65529437730, 65529599967, 65529157826, 65528111424, 65526460879,
  65524206316, 65521347859, 65517885633, 65513819767, 65509150391, 65503877636, 65498001636, 65491522525, 65484440440, 65476755519,
  65468467899, 65459577720, 65450085123, 65439990248, 65429293237, 65417994232, 65406093374, 65393590806, 65380486671, 65366781110,
  65352474265, 65337566278, 65322057290, 65305947440, 65289236868, 65271925713, 65254014112, 65235502201, 65216390115, 65196677987,
  65176365948, 65155454128, 65133942655, 65111831655, 65089121254, 65065811581, 65041902764, 65017394925, 64992288186, 64966582662,
  64940278468, 64913375712, 64885874500, 64857774937, 64829077122, 64799781151, 64769887114, 64739395096, 64708305179, 64676617437,
  64644331940, 64611448753, 64577967935, 64543889538, 64509213610, 64473940191, 64438069315, 64401601010, 64364535296, 64326872190,
  64288611699, 64249753825, 64210298561, 64170245891, 64129595792, 64088348233, 64046503173, 64004060563, 63961020344, 63917382447,
  63873146795, 63828313299, 63782881861, 63736852372, 63690224713, 63642998754, 63595174351, 63546751351, 63497729586, 63448108877,
  63397889032, 63347069845, 63295651097, 63243632553, 63191013965, 63137795069, 63083975586, 63029555221, 62974533662, 62918910580,
  62862685628, 62805858441, 62748428634, 62690395804, 62631759526, 62572519356, 62512674827, 62452225450, 62391170711, 62329510073,
  62267242973, 62204368820, 62140886997, 62076796856, 62012097720, 61946788880, 61880869593, 61814339081, 61747196528, 61679441081,
  61611071842, 61542087872, 61472488183, 61402271738, 61331437444, 61259984152, 61187910649, 61115215653, 61041897806, 60967955665,
  60893387693, 60818192244, 60742367540, 60665915001, 60588836029, 60511132370, 60432805919, 60353858005, 60274289938, 60194102985,
  60113298420, 60031877499, 59949841458, 59867191516, 59783928847, 59700054632, 59615570035, 59530476201, 59444774256, 59358465280,
  59271550310, 59184030416, 59095906706, 59007180158, 58917851705, 58827922371, 58737393135, 58646264984, 58554539027, 58462216156,
  58369297216, 58275783062, 58181674586, 58086972605, 57991677916, 57895791296, 57799313505, 57702245281, 57604587375, 57506340517,
  57407505388, 57308082650, 57208072974, 57107477014, 57006295464, 56904528938, 56802177932, 56699242988, 56595724627, 56491623900,
  56386940827, 56281675900, 56175829591, 56069402350, 55962394607, 55854806770, 55746639228, 55637892346, 55528566435, 55418661818,
  55308178798, 55197117654, 55085478644, 54973262003, 54860467909, 54747096552, 54633148101, 54518622700, 54403520472, 54287841476,
  54171585788, 54054753460, 53937344518, 53819358965, 53700796779, 53581657914, 53461942298, 53341649793, 53220780276, 53099333598,
  52977309585, 52854708034, 52731528718, 52607771896, 52483438230, 52358527310, 52233038785, 52106972188, 51980327021, 51853102847,
  51725299107, 51596915212, 51467951100, 51338406114, 51208279565, 51077570731, 50946278856, 50814403150, 50681942789, 50548897013,
  50415264925, 50281045592, 50146238042, 50010841372, 49874854532, 49738276434, 49601106058, 49463342231, 49324984078, 49186030452,
  49046480047, 48906331512, 48765583448, 48624234410, 48482283026, 48339727749, 48196566983, 48052799077, 47908422327, 47763435105,
  47617835593, 47471621913, 47324792126, 47177344433, 47029276874, 46880587116, 46731273077, 46581332533, 46430763053, 46279562373,
  46127727888, 45975257218, 45822147557, 45668396242, 45514000455, 45358957272, 45203263693, 45046916592, 44889912711, 44732248701,
  44573921093, 44414926294, 44255260591, 44094920105, 43933900954, 43772198953, 43609809754, 43446728838, 43282951502, 43118472843,
  42953287755, 42787390905, 42620776722, 42453439378, 42285372834, 42116570664, 41947026115, 41776732079, 41605681054, 41433865108,
  41261275833, 41087904290, 40913740968, 40738775638, 40562997299, 40386394057, 40208952967, 40030659841, 39851498965, 39671452745,
  39490501174, 39308620178, 39126351381, 38943693043, 38760705003, 38577414507, 38393727133, 38209641079, 38025150257, 37840257091,
  37654959722, 37469256269, 37283144833, 37096619105, 36909681537, 36722330169, 36534563018, 36346378083, 36157768819, 35968728595,
  35779264455, 35589383525, 35399065194, 35208302603, 35017112299, 34825487391, 34633430417, 34440963068, 34248049568, 34054682773,
  33860865175, 33666604201, 33471887646, 33276713080, 33081078035, 32884980033, 32688416554, 32491390152, 32293898279, 32095933181,
  31897492202, 31698577930, 31499187676, 31299329361, 31098989602, 30898149413, 30696816732, 30494988676, 30292755937, 30089944212,
  29886633785, 29682821640, 29478504722, 29273679932, 29068344129, 28862494128, 28656126700, 28449232666, 28241814611, 28033869162,
  27825392900, 27616382353, 27406833999, 27196738071, 26986097138, 26774907515, 26563165473, 26350867200, 26138002369, 25924573536,
  25710576733, 25496007899, 25280862922, 25065137622, 24848827752, 24631928991, 24414430019, 24196333306, 23977634308, 23758328401,
  23538410880, 23317876958, 23096809536, 22875276987, 22653097966, 22430282081, 22206809046, 21982673355, 21757884789, 21532422254,
  21306279950, 21079546987, 20852122166, 20623999299, 20395172103, 20165634133, 19935378826, 19704399496, 19472706434, 19240275468,
  19007099469, 18773171112, 18538500943, 18303063273, 18066850302, 17829872728, 17592103604, 17353592113, 17114291384, 16874173152,
  16633228399, 16391447836, 16148821955, 15905361853, 15661036605, 15415835918, 15169749236, 14922765664, 14674896499, 14426107711,
  14176387428, 13925723445, 13674137486, 13421600382, 13168046732, 12913517064, 12657984885, 12401413058, 12143827420, 11885167786,
  11625469556, 11364658309, 11102755217, 10839731461, 10575566186, 10310243451, 10043738948, 9776027164, 9507089163, 9236901270,
  8965438942, 8692678409, 8418587310, 8143161556, 7866345759, 7588108030, 7308414743, 7027230094, 6744515809, 6460232024,
  6174335091, 5886779482, 5597515745, 5306502309, 5013667169, 4718948368, 4422278700, 4123584437, 3822784655, 3519790652,
  3214503541, 2906817371, 2596600571, 2283711578, 1967987522, 1649237795, 1327238443, 1001715658, 672334079, 338666078,
  0]

private def c171_out : List Nat :=
[0, 278624959, 556653568, 834085810, 1110921668, 1387161126, 1662804166, 1937850773, 2212300929, 2486154618,
  2759411824, 3032072530, 3304136719, 3575604376, 3846475484, 4116750027, 4386427989, 4655509354, 4923994106, 5191882229,
  5459173707, 5725868524, 5991966665, 6257468114, 6522372855, 6786680873, 7050392152, 7313506677, 7576024433, 7837945404,
  8099269575, 8359996932, 8620127459, 8879661141, 9138597963, 9396937910, 9654680968, 9911827122, 10168376357, 10424328659,
  10679684013, 10934442405, 11188603821, 11442168246, 11695135666, 11947506067, 12199279435, 12450455756, 12701035016, 12951017202,
  13200402299, 13449190294, 13697381173, 13944974923, 14191971530, 14438370981, 14684173263, 14929378362, 15173986265, 15417996959,
  15661410430, 15904226666, 16146445654, 16388067380, 16629091832, 16869518997, 17109348862, 17348581414, 17587216641, 17825254530,
  18062695068, 18299538243, 18535784042, 18771432453, 19006483463, 19240937060, 19474793231, 19708051964, 19940713246, 20172777065,
  20404243408, 20635112263, 20865383618, 21095057459, 21324133775, 21552612553, 21780493780, 22007777444, 22234463532, 22460552032,
  22686042931, 22910936216, 23135231875, 23358929895, 23582030263, 23804532966, 24026437992, 24247745328, 24468454960, 24688566876,
  24908081063, 25126997508, 25345316198, 25563037120, 25780160260, 25996685606, 26212613145, 26427942863, 26642674747, 26856808785,
  27070344963, 27283283268, 27495623686, 27707366205, 27918510811, 28129057491, 28339006232, 28548357021, 28757109845, 28965264691,
  29172821545, 29379780395, 29586141227, 29791904028, 29997068786, 30201635487, 30405604119, 30608974669, 30811747124, 31013921471,
  31215497698, 31416475791, 31616855739, 31816637529, 32015821148, 32214406585, 32412393827, 32609782861, 32806573676, 33002766260,
  33198360601, 33393356687, 33587754507, 33781554049, 33974755302, 34167358254, 34359362894, 34550769211, 34741577195, 34931786834,
  35121398118, 35310411036, 35498825578, 35686641734, 35873859493, 36060478846, 36246499783, 36431922295, 36616746371, 36800972003,
  36984599182, 37167627898, 37350058143, 37531889909, 37713123187, 37893757968, 38073794245, 38253232010, 38432071255, 38610311972,
  38787954155, 38964997796, 39141442888, 39317289425, 39492537400, 39667186807, 39841237639, 40014689891, 40187543557, 40359798631,
  40531455108, 40702512983, 40872972251, 41042832907, 41212094947, 41380758366, 41548823160, 41716289325, 41883156857, 42049425752,
  42215096007, 42380167619, 42544640584, 42708514900, 42871790564, 43034467573, 43196545925, 43358025617, 43518906647, 43679189014,
  43838872715, 43997957749, 44156444114, 44314331809, 44471620832, 44628311183, 44784402860, 44939895862, 45094790188, 45249085837,
  45402782809, 45555881102, 45708380717, 45860281652, 46011583907, 46162287481, 46312392374, 46461898585, 46610806114, 46759114960,
  46906825123, 47053936602, 47200449396, 47346363504, 47491678926, 47636395660, 47780513706, 47924033062, 48066953726, 48209275697,
  48350998974, 48492123554, 48632649435, 48772576615, 48911905090, 49050634858, 49188765915, 49326298258, 49463231882, 49599566783,
  49735302955, 49870440394, 50004979093, 50138919046, 50272260246, 50405002685, 50537146355, 50668691247, 50799637351, 50929984657,
  51059733153, 51188882828, 51317433668, 51445385660, 51572738791, 51699493045, 51825648408, 51951204865, 52076162399, 52200520995,
  52324280636, 52447441305, 52570002986, 52691965662, 52813329316, 52934093931, 53054259489, 53173825974, 53292793368, 53411161655,
  53528930818, 53646100840, 53762671704, 53878643395, 53994015896, 54108789192, 54222963267, 54336538106, 54449513695, 54561890019,
  54673667065, 54784844818, 54895423266, 55005402397, 55114782199, 55223562660, 55331743769, 55439325516, 55546307891, 55652690885,
  55758474490, 55863658697, 55968243500, 56072228892, 56175614867, 56278401419, 56380588545, 56482176240, 56583164502, 56683553328,
  56783342716, 56882532665, 56981123176, 57079114248, 57176505884, 57273298085, 57369490854, 57465084195, 57560078112, 57654472610,
  57748267696, 57841463375, 57934059656, 58026056546, 58117454054, 58208252191, 58298450966, 58388050391, 58477050477, 58565451237,
  58653252685, 58740454834, 58827057700, 58913061297, 58998465642, 59083270752, 59167476644, 59251083336, 59334090846, 59416499194,
  59498308400, 59579518485, 59660129469, 59740141375, 59819554224, 59898368039, 59976582844, 60054198662, 60131215518, 60207633436,
  60283452442, 60358672561, 60433293820, 60507316244, 60580739861, 60653564698, 60725790781, 60797418139, 60868446799, 60938876789,
  61008708137, 61077940871, 61146575020, 61214610612, 61282047675, 61348886238, 61415126328, 61480767974, 61545811203, 61610256043,
  61674102522, 61737350667, 61800000505, 61862052062, 61923505364, 61984360437, 62044617305, 62104275993, 62163336525, 62221798924,
  62279663213, 62336929413, 62393597545, 62449667628, 62505139682, 62560013724, 62614289771, 62667967838, 62721047939, 62773530088,
  62825414296, 62876700573, 62927388927, 62977479366, 63026971895, 63075866517, 63124163233, 63171862044, 63218962946, 63265465936,
  63311371006, 63356678147, 63401387348, 63445498594, 63489011869, 63531927153, 63574244423, 63615963654, 63657084818, 63697607882,
  63737532811, 63776859566, 63815588104, 63853718378, 63891250338, 63928183929, 63964519091, 64000255760, 64035393868, 64069933340,
  64103874097, 64137216054, 64169959121, 64202103200, 64233648188, 64264593975, 64294940443, 64324687467, 64353834913, 64382382639,
  64410330493, 64437678333, 64464426024, 64490573442, 64516120472, 64541067012, 64565412967, 64589158250, 64612302783, 64634846494,
  64656789319, 64678131203, 64698872096, 64719011956, 64738550748, 64757488444, 64775825022, 64793560468, 64810694772, 64827227932,
  64843159950, 64858490836, 64873220605, 64887349277, 64900876878, 64913803439, 64926128997, 64937853594, 64948977278, 64959500101,
  64969422120, 64978743395, 64987463992, 64995583981, 65003103436, 65010022433, 65016341054, 65022059384, 65027177512, 65031695529,
  65035613530, 65038931614, 65041649881, 65043768437, 65045287389, 65046206847, 65046526922, 65046247729, 65045369387, 65043892016,
  65041815736, 65039140670, 65035866942, 65031994679, 65027524009, 65022455061, 65016787965, 65010522853, 65003659857, 64996199110,
  64988140746, 64979484900, 64970231707, 64960381301, 64949933819, 64938889395, 64927248166, 64915010266, 64902175830, 64888744992,
  64874717886, 64860094644, 64844875399, 64829060282, 64812649422, 64795642948, 64778040987, 64759843665, 64741051105, 64721663429,
  64701680756, 64681103205, 64659930894, 64638163944, 64615802474, 64592846599, 64569296431, 64545152078, 64520413646, 64495081235,
  64469154943, 64442634866, 64415521095, 64387813717, 64359512814, 64330618463, 64301130736, 64271049700, 64240375416, 64209107941,
  64177247325, 64144793612, 64111746840, 64078107042, 64043874244, 64009048465, 63973629717, 63937618007, 63901013336, 63863815697,
  63826025074, 63787641444, 63748664775, 63709095028, 63668932154, 63628176095, 63586826785, 63544884148, 63502348097, 63459218537,
  63415495362, 63371178455, 63326267689, 63280762927, 63234664018, 63187970801, 63140683102, 63092800734, 63044323497, 62995251179,
  62945583554, 62895320381, 62844461405, 62793006356, 62740954948, 62688306880, 62635061834, 62581219475, 62526779450, 62471741388,
  62416104900, 62359869577, 62303034989, 62245600687, 62187566200, 62128931034, 62069694671, 62009856570, 61949416164, 61888372859,
  61826726033, 61764475037, 61701619191, 61638157783, 61574090068, 61509415266, 61444132561, 61378241098, 61311739979, 61244628264,
  61176904966, 61108569049, 61039619422, 60970054937, 60899874384, 60829076484, 60757659883, 60685623144, 60612964736, 60539683020,
  60465776226, 60391245753, 60316092979, 60240319266, 60163926317, 60086915985, 60009289558, 59931048309, 59852193466, 59772726264,
  59692647920, 59611959634, 59530662587, 59448757915, 59366246764, 59283130261, 59199409514, 59115085614, 59030159606, 58944632491,
  58858505306, 58771779122, 58684454884, 58596533492, 58508015937, 58418903163, 58329196124, 58238895896, 58148003339, 58056519266,
  57964444499, 57871779901, 57778526256, 57684684330, 57590254871, 57495238608, 57399636250, 57303448517, 57206676110, 57109319681,
  57011379863, 56912857300, 56813752615, 56714066476, 56613799468, 56512952061, 56411524769, 56309518086, 56206933034, 56103769610,
  56000028279, 55895709487, 55790813659, 55685341199, 55579292491, 55472667898, 55365467762, 55257692369, 55149342019, 55040416990,
  54930917538, 54820843898, 54710196283, 54598974847, 54487179759, 54374811165, 54261869188, 54148353928, 54034265425, 53919603733,
  53804368882, 53688560879, 53572179706, 53455225322, 53337697660, 53219596628, 53100922070, 52981673844, 52861851783, 52741455694,
  52620485356, 52498940524, 52376821436, 52254128731, 52130861983, 52007020825, 51882604773, 51757613313, 51632045993, 51505902239,
  51379181446, 51251883535, 51124007835, 50995553642, 50866520221, 50736906802, 50606712583, 50475936725, 50344578457, 50212636868,
  50080111014, 49946999911, 49813302644, 49679018152, 49544145335, 49408683163, 49272630453, 49135986317, 48998749598, 48860918981,
  48722493106, 48583470566, 48443849907, 48303629748, 48162808535, 48021384664, 47879356478, 47736722267, 47593480395, 47449629038,
  47305166312, 47160090275, 47014399121, 46868090885, 46721163231, 46573614074, 46425441186, 46276642134, 46127214652, 45977156134,
  45826464196, 45675136034, 45523168983, 45370560226, 45217306840, 45063405826, 44908854060, 44753648288, 44597785164, 44441261222,
  44284072874, 44126216414, 43967687967, 43808483659, 43648599312, 43488030589, 43326772979, 43164821790, 43002172132, 42838818912,
  42674756810, 42509980272, 42344483487, 42178260435, 42011304710, 41843609581, 41675167963, 41505972382, 41336014934, 41165287243,
  40993780403, 40821484941, 40648390669, 40474486633, 40299760988, 40124200845, 39947792081, 39770519054, 39592364251, 39413307763,
  39233325634, 39052957435, 38872201435, 38691055894, 38509580651, 38327802952, 38145628376, 37963055120, 37780077095, 37596696726,
  37412912154, 37228721499, 37044122860, 36859109930, 36673685160, 36487846589, 36301592236, 36114920099, 35927823632, 35740296206,
  35552344863, 35363976730, 35175171196, 34985921402, 34796243895, 34606131784, 34415587608, 34224633056, 34033232353, 33841378355,
  33649073554, 33456325377, 33263121619, 33069459850, 32875337602, 32680752397, 32485701715, 32290188111, 32094209035, 31897756734,
  31700828552, 31503427077, 31305549620, 31107204102, 30908377141, 30709049749, 30509229866, 30308914607, 30108194666, 29906895739,
  29705098109, 29502798761, 29299994640, 29096682647, 28892859641, 28688522437, 28483667806, 28278286569, 28072381311, 27865948660,
  27658985195, 27451487446, 27243451889, 27034868758, 26825740623, 26616063798, 26405834554, 26195049078, 25983697045, 25771781010,
  25559297004, 25346240967, 25132608787, 24918396285, 24703599212, 24488213248, 24272227074, 24055643158, 23838456957, 23620663847,
  23402259123, 23183237998, 22963683373, 22743663621, 22522997398, 22301694310, 22079734072, 21857111178, 21633835410, 21409885672,
  21185256165, 20960035999, 20734123975, 20507513905, 20280199506, 20052174333, 19823431823, 19593965291, 19363785026, 19132866858,
  18901203656, 18668788096, 18435630724, 18201705851, 17967005677, 17731540901, 17495284575, 17258285881, 17020497950, 16781892515,
  16542460559, 16302192794, 16061079710, 15819132405, 15576319955, 15332632065, 15088058180, 14842587406, 14596231039, 14348955049,
  14100747564, 13851596378, 13601523216, 13350498909, 13098458056, 12845441185, 12591421803, 12336362773, 12080289932, 11823143096,
  11564957664, 11305659214, 11045268920, 10783757961, 10521105484, 10257295546, 9992303840, 9726104853, 9458679649, 9190004553,
  8920055023, 8648807287, 8376228985, 8102316028, 7827013029, 7550288097, 7272107608, 6992435756, 6711234269, 6428463281,
  6144079145, 5858036333, 5570285394, 5280784755, 4989462412, 4696256409, 4401099538, 4103918073, 3804631088, 3503149882,
  3199375568, 2893202196, 2584498193, 2273121997, 1958910739, 1641673809, 1321187255, 997177267, 669308485, 337153281,
  0]

private def c172_out : List Nat :=
[0, 277806822, 555019383, 831637663, 1107661645, 1383091309, 1657926637, 1932167610, 2205814210, 2478866419,
  2751324218, 3023187589, 3294456514, 3565130975, 3835210953, 4104696431, 4373587391, 4641883815, 4909585685, 5176692984,
  5443205694, 5709123798, 5974447278, 6239176117, 6503310298, 6766849803, 7029794616, 7292144719, 7553900096, 7815060730,
  8075626604, 8335597701, 8594974005, 8853755499, 9111942167, 9369533992, 9626530958, 9882933049, 10138740249, 10393952542,
  10648569912, 10902592344, 11156019821, 11408852328, 11661089849, 11912732369, 12163779872, 12414232343, 12664089767, 12913352128,
  13162019412, 13410091603, 13657568687, 13904450648, 14150737472, 14396429144, 14641525650, 14886026975, 15129933104, 15373244023,
  15615959717, 15858080172, 16099605374, 16340535309, 16580869963, 16820609321, 17059753370, 17298302095, 17536255483, 17773613520,
  18010376192, 18246543485, 18482115385, 18717091879, 18951472953, 19185258593, 19418448785, 19651043516, 19883042772, 20114446540,
  20345254806, 20575467556, 20805084777, 21034106455, 21262532576, 21490363127, 21717598094, 21944237463, 22170281220, 22395729352,
  22620581845, 22844838685, 23068499858, 23291565351, 23514035149, 23735909239, 23957187607, 24177870239, 24397957120, 24617448237,
  24836343576, 25054643123, 25272346864, 25489454785, 25705966871, 25921883109, 26137203484, 26351927983, 26566056591, 26779589294,
  26992526079, 27204866931, 27416611836, 27627760780, 27838313749, 28048270728, 28257631704, 28466396663, 28674565591, 28882138474,
  29089115298, 29295496049, 29501280714, 29706469278, 29911061728, 30115058050, 30318458231, 30521262257, 30723470115, 30925081791,
  31126097271, 31326516543, 31526339593, 31725566408, 31924196976, 32122231283, 32319669316, 32516511063, 32712756511, 32908405647,
  33103458459, 33297914935, 33491775063, 33685038830, 33877706225, 34069777235, 34261251849, 34452130056, 34642411844, 34832097202,
  35021186119, 35209678583, 35397574584, 35584874111, 35771577154, 35957683702, 36143193746, 36328107275, 36512424279, 36696144749,
  36879268675, 37061796048, 37243726858, 37425061097, 37605798756, 37785939826, 37965484298, 38144432165, 38322783418, 38500538050,
  38677696053, 38854257419, 39030222141, 39205590212, 39380361625, 39554536374, 39728114452, 39901095852, 40073480568, 40245268595,
  40416459927, 40587054558, 40757052482, 40926453695, 41095258191, 41263465966, 41431077015, 41598091334, 41764508918, 41930329764,
  42095553867, 42260181223, 42424211829, 42587645682, 42750482778, 42912723114, 43074366688, 43235413496, 43395863536, 43555716805,
  43714973301, 43873633021, 44031695963, 44189162125, 44346031506, 44502304103, 44657979915, 44813058939, 44967541175, 45121426620,
  45274715273, 45427407133, 45579502198, 45731000466, 45881901937, 46032206609, 46181914480, 46331025549, 46479539814, 46627457274,
  46774777927, 46921501772, 47067628807, 47213159030, 47358092438, 47502429030, 47646168803, 47789311755, 47931857883, 48073807184,
  48215159655, 48355915293, 48496074094, 48635636054, 48774601168, 48912969432, 49050740841, 49187915389, 49324493071, 49460473880,
  49595857809, 49730644851, 49864834998, 49998428241, 50131424571, 50263823978, 50395626452, 50526831981, 50657440553, 50787452156,
  50916866775, 51045684396, 51173905005, 51301528586, 51428555123, 51554984600, 51680817000, 51806052306, 51930690501, 52054731567,
  52178175487, 52301022243, 52423271817, 52544924191, 52665979347, 52786437267, 52906297933, 53025561327, 53144227431, 53262296228,
  53379767700, 53496641830, 53612918600, 53728597995, 53843679997, 53958164591, 54072051761, 54185341491, 54298033767, 54410128574,
  54521625897, 54632525724, 54742828041, 54852532835, 54961640095, 55070149809, 55178061966, 55285376556, 55392093568, 55498212994,
  55603734825, 55708659054, 55812985673, 55916714675, 56019846055, 56122379808, 56224315929, 56325654414, 56426395260, 56526538465,
  56626084027, 56725031946, 56823382221, 56921134852, 57018289842, 57114847192, 57210806905, 57306168984, 57400933434, 57495100259,
  57588669466, 57681641061, 57774015051, 57865791444, 57956970249, 58047551476, 58137535134, 58226921235, 58315709789, 58403900810,
  58491494310, 58578490302, 58664888801, 58750689822, 58835893380, 58920499491, 59004508173, 59087919442, 59170733317, 59252949816,
  59334568958, 59415590762, 59496015249, 59575842440, 59655072356, 59733705019, 59811740451, 59889178674, 59966019712, 60042263588,
  60117910327, 60192959952, 60267412488, 60341267960, 60414526393, 60487187812, 60559252243, 60630719712, 60701590244, 60771863866,
  60841540603, 60910620481, 60979103527, 61046989766, 61114279225, 61180971929, 61247067904, 61312567175, 61377469767, 61441775705,
  61505485014, 61568597717, 61631113839, 61693033403, 61754356431, 61815082946, 61875212969, 61934746521, 61993683622, 62052024291,
  62109768546, 62166916405, 62223467885, 62279423001, 62334781767, 62389544197, 62443710303, 62497280095, 62550253582, 62602630772,
  62654411672, 62705596286, 62756184617, 62806176667, 62855572434, 62904371916, 62952575109, 63000182006, 63047192597, 63093606872,
  63139424817, 63184646415, 63229271648, 63273300493, 63316732927, 63359568922, 63401808447, 63443451468, 63484497948, 63524947846,
  63564801118, 63604057715, 63642717584, 63680780669, 63718246909, 63755116238, 63791388585, 63827063875, 63862142027, 63896622955,
  63930506566, 63963792763, 63996481440, 64028572486, 64060065782, 64090961202, 64121258612, 64150957868, 64180058817, 64208561316,
  64236465230, 64263770433, 64290476809, 64316584254, 64342092672, 64367001974, 64391312079, 64415022914, 64438134413, 64460646518,
  64482559178, 64503872348, 64524585990, 64544700074, 64564214575, 64583129475, 64601444762, 64619160431, 64636276482, 64652792920,
  64668709758, 64684027012, 64698744705, 64712862864, 64726381523, 64739300720, 64751620500, 64763340910, 64774462003, 64784983837,
  64794906473, 64804229977, 64812954418, 64821079869, 64828606408, 64835534115, 64841863075, 64847593374, 64852725104, 64857258358,
  64861193234, 64864529831, 64867268253, 64869408604, 64870950992, 64871895527, 64872242323, 64871991495, 64871143159, 64869697433,
  64867654437, 64865014292, 64861777122, 64857943050, 64853512203, 64848484707, 64842860689, 64836640278, 64829823603, 64822410794,
  64814401981, 64805797294, 64796596864, 64786800821, 64776409296, 64765422419, 64753840320, 64741663129, 64728890974, 64715523983,
  64701562283, 64687006001, 64671855262, 64656110190, 64639770906, 64622837532, 64605310186, 64587188986, 64568474047, 64549165482,
  64529263405, 64508767932, 64487679178, 64465997253, 64443722265, 64420854317, 64397393511, 64373339943, 64348693705, 64323454890,
  64297623584, 64271199870, 64244183827, 64216575527, 64188375038, 64159582423, 64130197739, 64100221039, 64069652370, 64038491771,
  64006739278, 63974394920, 63941458718, 63907930689, 63873810842, 63839099180, 63803795701, 63767900394, 63731413242, 63694334217,
  63656663286, 63618400406, 63579545525, 63540098584, 63500059514, 63459428235, 63418204660, 63376388691, 63333980220, 63290979128,
  63247385287, 63203198557, 63158418786, 63113045812, 63067079459, 63020519539, 62973365853, 62925618186, 62877276311, 62828339988,
  62778808960, 62728682958, 62677961695, 62626644871, 62574732168, 62522223251, 62469117768, 62415415349, 62361115605, 62306218129,
  62250722493, 62194628249, 62137934927, 62080642036, 62022749060, 61964255461, 61905160674, 61845464109, 61785165148, 61724263145,
  61662757423, 61600647276, 61537931963, 61474610709, 61410682704, 61346147097, 61281002998, 61215249474, 61148885544, 61081910180,
  61014322300, 60946120764, 60877304372, 60807871856, 60737821872, 60667152996, 60595863709, 60523952386, 60451417274, 60378259764,
  60304481231, 60230083030, 60155066499, 60079433317, 60003185310, 59926323745, 59848849872, 59770764897, 59692070034, 59612766479,
  59532855410, 59452337986, 59371215325, 59289488551, 59207158770, 59124227071, 59040694524, 58956562156, 58871830948, 58786501918,
  58700576118, 58614054474, 58526937868, 58439227272, 58350923613, 58262027827, 58172540970, 58082463885, 57991797369, 57900542227,
  57808699303, 57716269367, 57623253168, 57529651438, 57435464889, 57340694215, 57245340121, 57149403292, 57052884365, 56955783958,
  56858102700, 56759841200, 56661000111, 56561580003, 56461581333, 56361004602, 56259850290, 56158119403, 56055811926, 55952928313,
  55849468996, 55745434387, 55640824878, 55535640841, 55429882627, 55323550565, 55216644930, 55109166011, 55001114074, 54892489364,
  54783292105, 54673522500, 54563180692, 54452266839, 54340781077, 54228723520, 54116094258, 54002893320, 53889120752, 53774776575,
  53659860786, 53544373359, 53428314243, 53311683364, 53194480622, 53076705852, 52958358905, 52839439605, 52719947752, 52599883119,
  52479245452, 52358034981, 52236252332, 52113897073, 51990968830, 51867467114, 51743391407, 51618741249, 51493516063, 51367715239,
  51241338690, 51114385741, 50986855685, 50858747782, 50730061259, 50600795309, 50470949092, 50340521832, 50209512617, 50077920499,
  49945744493, 49812983680, 49679636999, 49545703348, 49411181694, 49276070854, 49140369937, 49004077785, 48867193083, 48729714470,
  48591640540, 48452969840, 48313700989, 48173832435, 48033362575, 47892289753, 47750612261, 47608328465, 47465436544, 47321934618,
  47177820746, 47033093126, 46887749797, 46741788428, 46595206937, 46448003102, 46300174496, 46151718858, 46002633589, 45852916311,
  45702564228, 45551574682, 45399944864, 45247671860, 45094752680, 44941184210, 44786963206, 44632086332, 44476550135, 44320351039,
  44163485350, 44005949208, 43847738751, 43688849818, 43529278086, 43369019063, 43208068073, 43046420247, 42884070511, 42721013567,
  42557243884, 42392755674, 42227542942, 42061599309, 41894918073, 41727492180, 41559314189, 41390376230, 41220669966, 41050186531,
  40878916495, 40706849719, 40533975299, 40360281448, 40185755338, 40010382915, 39834148615, 39657035014, 39479022302, 39300086649,
  39120766631, 38941060544, 38760966656, 38580483227, 38399670096, 38218554509, 38037042044, 37855130899, 37672814986, 37490096729,
  37306974269, 37123445725, 36939509198, 36755158379, 36570395720, 36385219261, 36199627019, 36013616993, 35827182638, 35640317324,
  35453028093, 35265322072, 35077178650, 34888590968, 34699575573, 34510125574, 34320243509, 34129951069, 33939212478, 33748020592,
  33556377903, 33364291838, 33171750192, 32978750535, 32785290399, 32591367306, 32396978736, 32202127243, 32006810279, 31811020090,
  31614754020, 31418014657, 31220799312, 31023115906, 30824951056, 30626285776, 30427128004, 30227474857, 30027417027, 29826780211,
  29625644693, 29424007457, 29221865448, 29019215567, 28816054673, 28612379581, 28408187062, 28203467937, 27998224791, 27792454252,
  27586152899, 27379317261, 27171943816, 26964022797, 26755556773, 26546542060, 26336974927, 26126851563, 25916161641, 25704907717,
  25493085823, 25280691898, 25067721830, 24854171440, 24640036479, 24425312627, 24209988565, 23994066761, 23777542672, 23560411674,
  23342669062, 23124310049, 22905417536, 22686059896, 22466055784, 22245414808, 22024116682, 21802155900, 21579542243, 21356254617,
  21132287222, 20907729168, 20682479256, 20456531298, 20229879011, 20002515950, 19774435552, 19545631131, 19316112978, 19085856922,
  18854855832, 18623102384, 18390607124, 18157344363, 17923306301, 17688503637, 17452909422, 17216572840, 16979447021, 16741503698,
  16502733854, 16263128200, 16022677228, 15781392035, 15539241697, 15296215919, 15052304146, 14807495483, 14561801227, 14315187349,
  14067641975, 13819152901, 13569741851, 13319379656, 13068000915, 12815646156, 12562288886, 12307891968, 12052481239, 11795996514,
  11538473193, 11279836855, 11020108672, 10759259825, 10497269459, 10234121633, 9969792039, 9704255164, 9437492072, 9169479088,
  8900191669, 8629606045, 8357689855, 8084439010, 7809798122, 7533735302, 7256216924, 6977207184, 6696667808, 6414558932,
  6130836908, 5845456208, 5558367381, 5269528854, 4978868623, 4686324732, 4391829973, 4095310620, 3796685747, 3495866653,
  3192754451, 2887243190, 2579201299, 2268487215, 1954938068, 1638363250, 1318538807, 995190931, 667984261, 336491169,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 930 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 800 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117129162 118037140 1000000 tailC_130_1024 800 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 713447281676 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    713447281676 * 907978 ^ 250 ≤ 24 * 1000000 ^ 250 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 24 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 930, (runPrimalTours 930 130 1024 250 (gsInitList180 930)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 930) (b := 130) (epsP := 1024) (s_sub_b := 800) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117129162) (bp := 118037140) (p := 907978) (q := 1000000)
    (D := 1000000000) (A := 713447281676) (B := 24) (t := 250)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 930 169 44000 1 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 761) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 930 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 760) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 930 170 44000 4 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 760) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 930 170 44000 18 c169_out = c170_out := by
  have ha0 : runPrimalTours 930 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 930 170 44000 18 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 930 170 44000 t c169_out) (show (18 : Nat) = 14 + 4 from rfl)).trans
      ((runPrimalTours_add 930 170 44000 14 4 c169_out).trans
        ((congrArg (runPrimalTours 930 170 44000 4) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 930 171 44000 5 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 759) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_all : runPrimalTours 930 172 44000 2 c171_out = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 758) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 930 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 930 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) = 276700075 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 930 W14_D_FIN W14_EPS_172 (runCone 930 w14OuterCone c172_out) = 276700075 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 276700075 D24 (38135098 * 38135098) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 930 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 930 930 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 930 930 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 930, (gsSchedUQ24_180 930 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 930 w14OuterStages = (runPrimalTours 930 172 W14_EPS_172 2 (runPrimalTours 930 171 W14_EPS_172 5 (runPrimalTours 930 170 W14_EPS_172 18 (runPrimalTours 930 169 W14_EPS_172 1 (runPrimalTours 930 130 W14_EPS_PRE 250 (gsInitList180 930)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 930 w14OuterStages = (runPrimalTours 930 172 44000 2 (runPrimalTours 930 171 44000 5 (runPrimalTours 930 170 44000 18 (runPrimalTours 930 169 44000 1 (runPrimalTours 930 130 1024 250 (gsInitList180 930)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 930, (runPrimalTours 930 169 44000 1 (runPrimalTours 930 130 1024 250 (gsInitList180 930))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h_stage0_le r hr
  have h2 : ∀ r ≤ 930, (runPrimalTours 930 170 44000 18 (runPrimalTours 930 169 44000 1 (runPrimalTours 930 130 1024 250 (gsInitList180 930)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 18 h1 r hr
  have h3 : ∀ r ≤ 930, (runPrimalTours 930 171 44000 5 (runPrimalTours 930 170 44000 18 (runPrimalTours 930 169 44000 1 (runPrimalTours 930 130 1024 250 (gsInitList180 930))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 930 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 930) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 930) (le_refl 930)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 930) (le_refl 930)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 276700075 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 930 W14_D_FIN W14_EPS_172
            (runCone 930 w14OuterCone (gsSchedUQ24_180 930 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 930 W14_D_FIN W14_EPS_172 (runCone 930 w14OuterCone c172_out) := hmono_n
      _ = 276700075 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((276700075 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((38135098 * 38135098 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
