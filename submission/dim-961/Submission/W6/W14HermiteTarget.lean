import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 961` Hermite Multiplier (`gamma = 50497762 / 10000 = 5049.776200`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 170x20 -> 171x7` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `286121970` (`gamma_exact = 5049.776138 <= 5049.776200`).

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
def W14_GAMMA_NUM : Nat := 50497762
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 170 20 W14_EPS_172
  , .primal 171 7 W14_EPS_172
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
[0, 2424852480, 4844653184, 7259402112, 9669099264, 12073744640, 14473338240, 16867880064, 19257370112, 21641808384,
  24021194880, 26395529600, 28764812544, 31129043712, 33488223104, 35842350720, 38191426560, 40535450624, 42874422912, 45208343424,
  47537212160, 49861029120, 52179794304, 54493507712, 56802169344, 59105779200, 61404337280, 63697843584, 65986298112, 68269700864,
  70548051840, 72821351040, 75089598464, 77352794112, 79610937984, 81864030080, 84112070400, 86355058944, 88592995712, 90825880704,
  93053713920, 95276495360, 97494225024, 99706902912, 101914529024, 104117103360, 106314625920, 108507096704, 110694515712, 112876882944,
  115054198400, 117226462080, 119393673984, 121555834112, 123712942464, 125864999040, 128012003840, 130153956864, 132290858112, 134422707584,
  136549505280, 138671251200, 140787945344, 142899587712, 145006178304, 147107717120, 149204204160, 151295639424, 153382022912, 155463354624,
  157539634560, 159610862720, 161677039104, 163738163712, 165794236544, 167845257600, 169891226880, 171932144384, 173968010112, 175998824064,
  178024586240, 180045296640, 182060955264, 184071562112, 186077117184, 188077620480, 190073072000, 192063471744, 194048819712, 196029115904,
  198004360320, 199974552960, 201939693824, 203899782912, 205854820224, 207804805760, 209749739520, 211689621504, 213624451712, 215554230144,
  217478956800, 219398631680, 221313254784, 223222826112, 225127345664, 227026813440, 228921229440, 230810593664, 232694906112, 234574166784,
  236448375680, 238317532800, 240181638144, 242040691712, 243894693504, 245743643520, 247587541760, 249426388224, 251260182912, 253088925824,
  254912616960, 256731256320, 258544843904, 260353379712, 262156863744, 263955296000, 265748676480, 267537005184, 269320282112, 271098507264,
  272871680640, 274639802240, 276402872064, 278160890112, 279913856384, 281661770880, 283404633600, 285142444544, 286875203712, 288602911104,
  290325566720, 292043170560, 293755722624, 295463222912, 297165671424, 298863068160, 300555413120, 302242706304, 303924947712, 305602137344,
  307274275200, 308941361280, 310603395584, 312260378112, 313912308864, 315559187840, 317201015040, 318837790464, 320469514112, 322096185984,
  323717806080, 325334374400, 326945890944, 328552355712, 330153768704, 331750129920, 333341439360, 334927697024, 336508902912, 338085057024,
  339656159360, 341222209920, 342783208704, 344339155712, 345890050944, 347435894400, 348976686080, 350512425984, 352043114112, 353568750464,
  355089335040, 356604867840, 358115348864, 359620778112, 361121155584, 362616481280, 364106755200, 365591977344, 367072147712, 368547266304,
  370017333120, 371482348160, 372942311424, 374397222912, 375847082624, 377291890560, 378731646720, 380166351104, 381596003712, 383020604544,
  384440153600, 385854650880, 387264096384, 388668490112, 390067832064, 391462122240, 392851360640, 394235547264, 395614682112, 396988765184,
  398357796480, 399721776000, 401080703744, 402434579712, 403783403904, 405127176320, 406465896960, 407799565824, 409128182912, 410451748224,
  411770261760, 413083723520, 414392133504, 415695491712, 416993798144, 418287052800, 419575255680, 420858406784, 422136506112, 423409553664,
  424677549440, 425940493440, 427198385664, 428451226112, 429699014784, 430941751680, 432179436800, 433412070144, 434639651712, 435862181504,
  437079659520, 438292085760, 439499460224, 440701782912, 441899053824, 443091272960, 444278440320, 445460555904, 446637619712, 447809631744,
  448976592000, 450138500480, 451295357184, 452447162112, 453593915264, 454735616640, 455872266240, 457003864064, 458130410112, 459251904384,
  460368346880, 461479737600, 462586076544, 463687363712, 464783599104, 465874782720, 466960914560, 468041994624, 469118022912, 470188999424,
  471254924160, 472315797120, 473371618304, 474422387712, 475468105344, 476508771200, 477544385280, 478574947584, 479600458112, 480620916864,
  481636323840, 482646679040, 483651982464, 484652234112, 485647433984, 486637582080, 487622678400, 488602722944, 489577715712, 490547656704,
  491512545920, 492472383360, 493427169024, 494376902912, 495321585024, 496261215360, 497195793920, 498125320704, 499049795712, 499969218944,
  500883590400, 501792910080, 502697177984, 503596394112, 504490558464, 505379671040, 506263731840, 507142740864, 508016698112, 508885603584,
  509749457280, 510608259200, 511462009344, 512310707712, 513154354304, 513992949120, 514826492160, 515654983424, 516478422912, 517296810624,
  518110146560, 518918430720, 519721663104, 520519843712, 521312972544, 522101049600, 522884074880, 523662048384, 524434970112, 525202840064,
  525965658240, 526723424640, 527476139264, 528223802112, 528966413184, 529703972480, 530436480000, 531163935744, 531886339712, 532603691904,
  533315992320, 534023240960, 534725437824, 535422582912, 536114676224, 536801717760, 537483707520, 538160645504, 538832531712, 539499366144,
  540161148800, 540817879680, 541469558784, 542116186112, 542757761664, 543394285440, 544025757440, 544652177664, 545273546112, 545889862784,
  546501127680, 547107340800, 547708502144, 548304611712, 548895669504, 549481675520, 550062629760, 550638532224, 551209382912, 551775181824,
  552335928960, 552891624320, 553442267904, 553987859712, 554528399744, 555063888000, 555594324480, 556119709184, 556640042112, 557155323264,
  557665552640, 558170730240, 558670856064, 559165930112, 559655952384, 560140922880, 560620841600, 561095708544, 561565523712, 562030287104,
  562489998720, 562944658560, 563394266624, 563838822912, 564278327424, 564712780160, 565142181120, 565566530304, 565985827712, 566400073344,
  566809267200, 567213409280, 567612499584, 568006538112, 568395524864, 568779459840, 569158343040, 569532174464, 569900954112, 570264681984,
  570623358080, 570976982400, 571325554944, 571669075712, 572007544704, 572340961920, 572669327360, 572992641024, 573310902912, 573624113024,
  573932271360, 574235377920, 574533432704, 574826435712, 575114386944, 575397286400, 575675134080, 575947929984, 576215674112, 576478366464,
  576736007040, 576988595840, 577236132864, 577478618112, 577716051584, 577948433280, 578175763200, 578398041344, 578615267712, 578827442304,
  579034565120, 579236636160, 579433655424, 579625622912, 579812538624, 579994402560, 580171214720, 580342975104, 580509683712, 580671340544,
  580827945600, 580979498880, 581126000384, 581267450112, 581403848064, 581535194240, 581661488640, 581782731264, 581898922112, 582010061184,
  582116148480, 582217184000, 582313167744, 582404099712, 582489979904, 582570808320, 582646584960, 582717309824, 582782982912, 582843604224,
  582899173760, 582949691520, 582995157504, 583035571712, 583070934144, 583101244800, 583126503680, 583146710784, 583161866112, 583171969664,
  583177021440, 583177021440, 583171969664, 583161866112, 583146710784, 583126503680, 583101244800, 583070934144, 583035571712, 582995157504,
  582949691520, 582899173760, 582843604224, 582782982912, 582717309824, 582646584960, 582570808320, 582489979904, 582404099712, 582313167744,
  582217184000, 582116148480, 582010061184, 581898922112, 581782731264, 581661488640, 581535194240, 581403848064, 581267450112, 581126000384,
  580979498880, 580827945600, 580671340544, 580509683712, 580342975104, 580171214720, 579994402560, 579812538624, 579625622912, 579433655424,
  579236636160, 579034565120, 578827442304, 578615267712, 578398041344, 578175763200, 577948433280, 577716051584, 577478618112, 577236132864,
  576988595840, 576736007040, 576478366464, 576215674112, 575947929984, 575675134080, 575397286400, 575114386944, 574826435712, 574533432704,
  574235377920, 573932271360, 573624113024, 573310902912, 572992641024, 572669327360, 572340961920, 572007544704, 571669075712, 571325554944,
  570976982400, 570623358080, 570264681984, 569900954112, 569532174464, 569158343040, 568779459840, 568395524864, 568006538112, 567612499584,
  567213409280, 566809267200, 566400073344, 565985827712, 565566530304, 565142181120, 564712780160, 564278327424, 563838822912, 563394266624,
  562944658560, 562489998720, 562030287104, 561565523712, 561095708544, 560620841600, 560140922880, 559655952384, 559165930112, 558670856064,
  558170730240, 557665552640, 557155323264, 556640042112, 556119709184, 555594324480, 555063888000, 554528399744, 553987859712, 553442267904,
  552891624320, 552335928960, 551775181824, 551209382912, 550638532224, 550062629760, 549481675520, 548895669504, 548304611712, 547708502144,
  547107340800, 546501127680, 545889862784, 545273546112, 544652177664, 544025757440, 543394285440, 542757761664, 542116186112, 541469558784,
  540817879680, 540161148800, 539499366144, 538832531712, 538160645504, 537483707520, 536801717760, 536114676224, 535422582912, 534725437824,
  534023240960, 533315992320, 532603691904, 531886339712, 531163935744, 530436480000, 529703972480, 528966413184, 528223802112, 527476139264,
  526723424640, 525965658240, 525202840064, 524434970112, 523662048384, 522884074880, 522101049600, 521312972544, 520519843712, 519721663104,
  518918430720, 518110146560, 517296810624, 516478422912, 515654983424, 514826492160, 513992949120, 513154354304, 512310707712, 511462009344,
  510608259200, 509749457280, 508885603584, 508016698112, 507142740864, 506263731840, 505379671040, 504490558464, 503596394112, 502697177984,
  501792910080, 500883590400, 499969218944, 499049795712, 498125320704, 497195793920, 496261215360, 495321585024, 494376902912, 493427169024,
  492472383360, 491512545920, 490547656704, 489577715712, 488602722944, 487622678400, 486637582080, 485647433984, 484652234112, 483651982464,
  482646679040, 481636323840, 480620916864, 479600458112, 478574947584, 477544385280, 476508771200, 475468105344, 474422387712, 473371618304,
  472315797120, 471254924160, 470188999424, 469118022912, 468041994624, 466960914560, 465874782720, 464783599104, 463687363712, 462586076544,
  461479737600, 460368346880, 459251904384, 458130410112, 457003864064, 455872266240, 454735616640, 453593915264, 452447162112, 451295357184,
  450138500480, 448976592000, 447809631744, 446637619712, 445460555904, 444278440320, 443091272960, 441899053824, 440701782912, 439499460224,
  438292085760, 437079659520, 435862181504, 434639651712, 433412070144, 432179436800, 430941751680, 429699014784, 428451226112, 427198385664,
  425940493440, 424677549440, 423409553664, 422136506112, 420858406784, 419575255680, 418287052800, 416993798144, 415695491712, 414392133504,
  413083723520, 411770261760, 410451748224, 409128182912, 407799565824, 406465896960, 405127176320, 403783403904, 402434579712, 401080703744,
  399721776000, 398357796480, 396988765184, 395614682112, 394235547264, 392851360640, 391462122240, 390067832064, 388668490112, 387264096384,
  385854650880, 384440153600, 383020604544, 381596003712, 380166351104, 378731646720, 377291890560, 375847082624, 374397222912, 372942311424,
  371482348160, 370017333120, 368547266304, 367072147712, 365591977344, 364106755200, 362616481280, 361121155584, 359620778112, 358115348864,
  356604867840, 355089335040, 353568750464, 352043114112, 350512425984, 348976686080, 347435894400, 345890050944, 344339155712, 342783208704,
  341222209920, 339656159360, 338085057024, 336508902912, 334927697024, 333341439360, 331750129920, 330153768704, 328552355712, 326945890944,
  325334374400, 323717806080, 322096185984, 320469514112, 318837790464, 317201015040, 315559187840, 313912308864, 312260378112, 310603395584,
  308941361280, 307274275200, 305602137344, 303924947712, 302242706304, 300555413120, 298863068160, 297165671424, 295463222912, 293755722624,
  292043170560, 290325566720, 288602911104, 286875203712, 285142444544, 283404633600, 281661770880, 279913856384, 278160890112, 276402872064,
  274639802240, 272871680640, 271098507264, 269320282112, 267537005184, 265748676480, 263955296000, 262156863744, 260353379712, 258544843904,
  256731256320, 254912616960, 253088925824, 251260182912, 249426388224, 247587541760, 245743643520, 243894693504, 242040691712, 240181638144,
  238317532800, 236448375680, 234574166784, 232694906112, 230810593664, 228921229440, 227026813440, 225127345664, 223222826112, 221313254784,
  219398631680, 217478956800, 215554230144, 213624451712, 211689621504, 209749739520, 207804805760, 205854820224, 203899782912, 201939693824,
  199974552960, 198004360320, 196029115904, 194048819712, 192063471744, 190073072000, 188077620480, 186077117184, 184071562112, 182060955264,
  180045296640, 178024586240, 175998824064, 173968010112, 171932144384, 169891226880, 167845257600, 165794236544, 163738163712, 161677039104,
  159610862720, 157539634560, 155463354624, 153382022912, 151295639424, 149204204160, 147107717120, 145006178304, 142899587712, 140787945344,
  138671251200, 136549505280, 134422707584, 132290858112, 130153956864, 128012003840, 125864999040, 123712942464, 121555834112, 119393673984,
  117226462080, 115054198400, 112876882944, 110694515712, 108507096704, 106314625920, 104117103360, 101914529024, 99706902912, 97494225024,
  95276495360, 93053713920, 90825880704, 88592995712, 86355058944, 84112070400, 81864030080, 79610937984, 77352794112, 75089598464,
  72821351040, 70548051840, 68269700864, 65986298112, 63697843584, 61404337280, 59105779200, 56802169344, 54493507712, 52179794304,
  49861029120, 47537212160, 45208343424, 42874422912, 40535450624, 38191426560, 35842350720, 33488223104, 31129043712, 28764812544,
  26395529600, 24021194880, 21641808384, 19257370112, 16867880064, 14473338240, 12073744640, 9669099264, 7259402112, 4844653184,
  2424852480, 0]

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
[0, 345956155, 691192805, 1035709950, 1379507590, 1722585725, 2064944355, 2406583481, 2747503102, 3087703218,
  3427183829, 3765944935, 4103986536, 4441308632, 4777911223, 5113794309, 5448957890, 5783401965, 6117126535, 6450131600,
  6782417160, 7113983215, 7444829765, 7774956810, 8104364350, 8433052385, 8761020914, 9088269938, 9414799457, 9740609471,
  10065699979, 10390070982, 10713722480, 11036654472, 11358866959, 11680359941, 12001133417, 12321187388, 12640521854, 12959136814,
  13277032269, 13594208218, 13910664662, 14226401600, 14541419033, 14855716961, 15169295383, 15482154300, 15794293711, 16105713617,
  16416414017, 16726394912, 17035656301, 17344198185, 17652020563, 17959123436, 18265506803, 18571170665, 18876115021, 19180339872,
  19483845217, 19786631057, 20088697391, 20390044220, 20690671544, 20990579362, 21289767675, 21588236483, 21885985785, 22183015582,
  22479325874, 22774916661, 23069787943, 23363939720, 23657371992, 23950084759, 24242078021, 24533351778, 24823906030, 25113740777,
  25402856019, 25691251756, 25978927989, 26265884717, 26552121941, 26837639660, 27122437874, 27406516584, 27689875789, 27972515490,
  28254435687, 28535636379, 28816117567, 29095879251, 29374921431, 29653244106, 29930847277, 30207730944, 30483895107, 30759339766,
  31034064921, 31308070571, 31581356717, 31853923359, 32125770497, 32396898131, 32667306261, 32936994887, 33205964009, 33474213627,
  33741743741, 34008554351, 34274645456, 34540017057, 34804669154, 35068601747, 35331814835, 35594308419, 35856082499, 36117137074,
  36377472145, 36637087711, 36895983772, 37154160329, 37411617381, 37668354928, 37924372970, 38179671507, 38434250539, 38688110066,
  38941250087, 39193670603, 39445371613, 39696353118, 39946615117, 40196157610, 40444980598, 40693084080, 40940468056, 41187132525,
  41433077488, 41678302945, 41922808895, 42166595339, 42409662276, 42652009706, 42893637630, 43134546047, 43374734957, 43614204360,
  43852954256, 44090984644, 44328295525, 44564886899, 44800758765, 45035911124, 45270343976, 45504057320, 45737051157, 45969325486,
  46200880308, 46431715622, 46661831429, 46891227728, 47119904520, 47347861804, 47575099581, 47801617850, 48027416612, 48252495867,
  48476855615, 48700495856, 48923416590, 49145617817, 49367099538, 49587861752, 49807904460, 50027227662, 50245831358, 50463715548,
  50680880232, 50897325411, 51113051084, 51328057252, 51542343916, 51755911075, 51968758730, 52180886881, 52392295528, 52602984672,
  52812954312, 53022204449, 53230735084, 53438546216, 53645637846, 53852009974, 54057662600, 54262595725, 54466809349, 54670303472,
  54873078094, 55075133216, 55276468837, 55477084958, 55676981580, 55876158702, 56074616324, 56272354447, 56469373070, 56665672194,
  56861251819, 57056111945, 57250252572, 57443673700, 57636375329, 57828357458, 58019620088, 58210163219, 58399986851, 58589090983,
  58777475616, 58965140749, 59152086382, 59338312515, 59523819147, 59708606278, 59892673908, 60076022037, 60258650664, 60440559789,
  60621749412, 60802219532, 60981970149, 61161001262, 61339312871, 61516904976, 61693777576, 61869930670, 62045364258, 62220078340,
  62394072915, 62567347982, 62739903541, 62911739591, 63082856132, 63253253163, 63422930684, 63591888694, 63760127192, 63927646178,
  64094445651, 64260525611, 64425886058, 64590526991, 64754448409, 64917650312, 65080132699, 65241895570, 65402938925, 65563262763,
  65722867084, 65881751888, 66039917174, 66197362942, 66354089192, 66510095923, 66665383136, 66819950830, 66973799005, 67126927661,
  67279336798, 67431026417, 67581996517, 67732247099, 67881778162, 68030589707, 68178681735, 68326054245, 68472707238, 68618640715,
  68763854676, 68908349122, 69052124053, 69195179470, 69337515374, 69479131765, 69620028645, 69760206014, 69899663873, 70038402224,
  70176421067, 70313720404, 70450300236, 70586160564, 70721301389, 70855722712, 70989424535, 71122406860, 71254669688, 71386213020,
  71517036858, 71647141203, 71776526057, 71905191421, 72033137297, 72160363686, 72286870590, 72412658011, 72537725950, 72662074408,
  72785703387, 72908612889, 73030802914, 73152273464, 73273024541, 73393056145, 73512368277, 73630960938, 73748834129, 73865987851,
  73982422104, 74098136889, 74213132206, 74327408054, 74440964434, 74553801345, 74665918787, 74777316760, 74887995262, 74997954293,
  75107193852, 75215713937, 75323514547, 75430595680, 75536957335, 75642599509, 75747522201, 75851725408, 75955209128, 76057973359,
  76160018098, 76261343343, 76361949090, 76461835337, 76561002081, 76659449319, 76757177048, 76854185264, 76950473965, 77046043147,
  77140892807, 77235022942, 77328433548, 77421124622, 77513096161, 77604348162, 77694880621, 77784693535, 77873786901, 77962160716,
  78049814977, 78136749681, 78222964826, 78308460408, 78393236426, 78477292876, 78560629757, 78643247066, 78725144801, 78806322961,
  78886781544, 78966520548, 79045539973, 79123839817, 79201420079, 79278280759, 79354421857, 79429843373, 79504545306, 79578527657,
  79651790427, 79724333617, 79796157227, 79867261260, 79937645717, 80007310600, 80076255911, 80144481652, 80211987827, 80278774439,
  80344841491, 80410188987, 80474816930, 80538725325, 80601914177, 80664383490, 80726133269, 80787163520, 80847474248, 80907065459,
  80965937159, 81024089354, 81081522050, 81138235255, 81194228975, 81249503218, 81304057990, 81357893299, 81411009153, 81463405560,
  81515082527, 81566040062, 81616278173, 81665796868, 81714596156, 81762676044, 81810036541, 81856677654, 81902599391, 81947801761,
  81992284771, 82036048429, 82079092742, 82121417717, 82163023361, 82203909680, 82244076681, 82283524370, 82322252752, 82360261832,
  82397551614, 82434122102, 82469973300, 82505105209, 82539517832, 82573211169, 82606185220, 82638439984, 82669975459, 82700791642,
  82730888528, 82760266112, 82788924386, 82816863342, 82844082970, 82870583257, 82896364190, 82921425754, 82945767932, 82969390707,
  82992294060, 83014477972, 83035942423, 83056687391, 83076712855, 83096018794, 83114605185, 83132472006, 83149619234, 83166046847,
  83181754822, 83196743137, 83211011770, 83224560700, 83237389906, 83249499367, 83260889063, 83271558975, 83281509084, 83290739372,
  83299249823, 83307040420, 83314111148, 83320461994, 83326092944, 83331003986, 83335195110, 83338666306, 83341417566, 83343448883,
  83344760251, 83345351666, 83345223125, 83344374626, 83342806169, 83340517755, 83337509386, 83333781067, 83329332803, 83324164601,
  83318276470, 83311668420, 83304340462, 83296292610, 83287524879, 83278037285, 83267829845, 83256902578, 83245255505, 83232888648,
  83219802030, 83205995676, 83191469611, 83176223863, 83160258459, 83143573430, 83126168806, 83108044618, 83089200899, 83069637682,
  83049355002, 83028352895, 83006631396, 82984190542, 82961030371, 82937150921, 82912552230, 82887234338, 82861197284, 82834441107,
  82806965847, 82778771545, 82749858240, 82720225972, 82689874780, 82658804704, 82627015783, 82594508055, 82561281558, 82527336330,
  82492672406, 82457289821, 82421188610, 82384368806, 82346830440, 82308573542, 82269598140, 82229904261, 82189491930, 82148361169,
  82106511998, 82063944435, 82020658495, 81976654190, 81931931529, 81886490518, 81840331160, 81793453454, 81745857394, 81697542972,
  81648510175, 81598758985, 81548289379, 81497101329, 81445194802, 81392569760, 81339226157, 81285163943, 81230383060, 81174883443,
  81118665020, 81061727711, 81004071427, 80945696072, 80886601539, 80826787712, 80766254465, 80705001661, 80643029151, 80580336774,
  80516924355, 80452791705, 80387938620, 80322364880, 80256070246, 80189054499, 80121317436, 80052858873, 79983678641, 79913776588,
  79843152577, 79771806492, 79699738228, 79626947694, 79553434814, 79479199526, 79404241781, 79328561544, 79252158793, 79175033518,
  79097185721, 79018615415, 78939322626, 78859307389, 78778569752, 78697109771, 78614927512, 78532023052, 78448396475, 78364047875,
  78278977354, 78193185022, 78106670996, 78019435401, 77931478369, 77842800039, 77753400555, 77663280067, 77572438731, 77480876709,
  77388594166, 77295591272, 77201868201, 77107425131, 77012262244, 76916379729, 76819777789, 76722456627, 76624416447, 76525657455,
  76426179857, 76325983859, 76225069668, 76123437488, 76021087529, 75918019999, 75814235104, 75709733047, 75604514029, 75498578248,
  75391925899, 75284557173, 75176472257, 75067671334, 74958154582, 74847922175, 74736974281, 74625311062, 74512932675, 74399839269,
  74286030990, 74171507977, 74056270361, 73940318265, 73823651802, 73706271076, 73588176183, 73469367208, 73349844225, 73229607296,
  73108656473, 72986991797, 72864613295, 72741520981, 72617714855, 72493194906, 72367961109, 72242013420, 72115351782, 71987976121,
  71859886344, 71731082344, 71601563992, 71471331144, 71340383633, 71208721273, 71076343858, 70943251158, 70809442921, 70674918872,
  70539678711, 70403722112, 70267048723, 70129658165, 69991550029, 69852723877, 69713179242, 69572915623, 69431932487, 69290229264,
  69147805348, 69004660094, 68860792817, 68716202791, 68570889245, 68424851361, 68278088274, 68130599067, 67982382770, 67833438353,
  67683764728, 67533360741, 67382225169, 67230356716, 67077754008, 66924415586, 66770339898, 66615525293, 66459970011, 66303672169,
  66146629751, 65988840587, 65830302334, 65671012436, 65510973016, 65350186242, 65188654162, 65026378663, 64863361677, 64699605100,
  64535111511, 64369882129, 64203918779, 64037223251, 63869797298, 63701642633, 63532760935, 63363153843, 63192822960, 63021769806,
  62849995908, 62677502757, 62504291806, 62330364469, 62155722123, 61980366058, 61804297576, 61627517939, 61450028372, 61271830060,
  61092924100, 60913311600, 60732993629, 60551971217, 60370245354, 60187816991, 60004687038, 59820856366, 59636325752, 59451095985,
  59265167813, 59078541944, 58891219044, 58703199737, 58514485280, 58325077446, 58134976599, 57944183175, 57752697451, 57560519659,
  57367650104, 57174088927, 56979836223, 56784892772, 56589258570, 56392933565, 56195917657, 55998210698, 55799812490, 55600722785,
  55400941417, 55200468035, 54999302235, 54797443562, 54594891643, 54391645912, 54187705748, 53983070615, 53777739776, 53571712877,
  53364989206, 53157567840, 52949447794, 52740628018, 52531107398, 52320884913, 52109959314, 51898329280, 51685993421, 51472950274,
  51259198473, 51044736402, 50829562365, 50613674586, 50397071471, 50179751212, 49961711513, 49742950408, 49523465742, 49303255091,
  49082316248, 48860646562, 48638243673, 48415104668, 48191226818, 47966607196, 47741242735, 47515130271, 47288266476, 47060647853,
  46832270786, 46603131504, 46373226079, 46142550428, 45911100253, 45678871256, 45445858748, 45212057831, 44977463387, 44742070061,
  44505872246, 44268864073, 44031039382, 43792391711, 43552914269, 43312599998, 43071441342, 42829430326, 42586558523, 42342817004,
  42098196288, 41852686287, 41606276233, 41358954628, 41110709054, 40861526104, 40611391228, 40360288530, 40108200523, 39855107766,
  39600988415, 39345817559, 39089565501, 38832837795, 38575642363, 38317965826, 38059789200, 37801120426, 37541956623, 37282388487,
  37022241717, 36761596600, 36500450123, 36238799234, 35976640837, 35713971795, 35450788925, 35187089002, 34922862850, 34658113057,
  34392836254, 34127029025, 33860687902, 33593809366, 33326383654, 33058413339, 32789894740, 32520824131, 32251197703, 31981005135,
  31710248986, 31438925292, 31167029998, 30894558995, 30621508107, 30347873092, 30073649633, 29798826417, 29523405916, 29247383592,
  28970754826, 28693514918, 28415659087, 28137270239, 27858416752, 27578917288, 27298781459, 27017988986, 26736534368, 26454427393,
  26171646973, 25888187315, 25604137535, 25319396441, 25033957852, 24747815492, 24460962923, 24173393590, 23885100816, 23596094898,
  23306351673, 23015864020, 22724624623, 22432644037, 22139896581, 21846374466, 21552088400, 21257011445, 20961192794, 20664585588,
  20367161571, 20068911738, 19769826811, 19469897294, 19169134297, 18867506909, 18565004848, 18261617574, 17957334206, 17652166056,
  17346079110, 17039061511, 16731101071, 16422219532, 16112387744, 15801540324, 15489717820, 15176893760, 14863031029, 14548155486,
  14232206971, 13915220908, 13597122902, 13277934153, 12957625871, 12636177232, 12313572326, 11989786880, 11664795417, 11338579039,
  11011114112, 10682376137, 10352341389, 10020977557, 9688280605, 9354195202, 9018689519, 8681729998, 8343280905, 8003304045,
  7661759638, 7318604129, 6973792093, 6627274191, 6279008977, 5928924587, 5576959223, 5223045856, 4867110964, 4509073858,
  4148846113, 3786329167, 3421417460, 3053979897, 2683875513, 2310942206, 1934990390, 1555797544, 1173092008, 786542004,
  395727065, 0]

private def eVec130 : List Nat :=
[0, 4044530, 8085247, 12122109, 16155077, 20184109, 24209167, 28230210, 32247198, 36260091,
  40268849, 44273432, 48273800, 52269915, 56261737, 60249225, 64232341, 68211045, 72185299, 76155063,
  80120298, 84080965, 88037025, 91988440, 95935170, 99877178, 103814425, 107746872, 111674481, 115597214,
  119515033, 123427899, 127335774, 131238622, 135136403, 139029081, 142916617, 146798975, 150676116, 154548003,
  158414599, 162275868, 166131771, 169982272, 173827335, 177666921, 181500995, 185329520, 189152460, 192969777,
  196781437, 200587402, 204387636, 208182104, 211970770, 215753597, 219530550, 223301593, 227066691, 230825809,
  234578910, 238325961, 242066925, 245801767, 249530453, 253252948, 256969217, 260679225, 264382939, 268080322,
  271771342, 275455964, 279134153, 282805876, 286471099, 290129787, 293781908, 297427427, 301066311, 304698527,
  308324041, 311942821, 315554832, 319160042, 322758418, 326349927, 329934537, 333512215, 337082929, 340646645,
  344203333, 347752959, 351295492, 354830899, 358359150, 361880211, 365394052, 368900641, 372399947, 375891938,
  379376583, 382853851, 386323712, 389786133, 393241085, 396688537, 400128458, 403560817, 406985586, 410402732,
  413812227, 417214041, 420608142, 423994503, 427373092, 430743881, 434106840, 437461940, 440809151, 444148445,
  447479792, 450803164, 454118533, 457425868, 460725142, 464016327, 467299393, 470574314, 473841061, 477099605,
  480349920, 483591977, 486825749, 490051209, 493268328, 496477081, 499677439, 502869375, 506052864, 509227877,
  512394389, 515552372, 518701801, 521842649, 524974890, 528098498, 531213446, 534319710, 537417262, 540506079,
  543586134, 546657401, 549719857, 552773475, 555818230, 558854098, 561881054, 564899073, 567908131, 570908204,
  573899266, 576881294, 579854265, 582818153, 585772935, 588718588, 591655088, 594582411, 597500534, 600409435,
  603309089, 606199475, 609080569, 611952348, 614814790, 617667873, 620511573, 623345870, 626170741, 628986163,
  631792116, 634588577, 637375525, 640152938, 642920795, 645679075, 648427756, 651166818, 653896241, 656616002,
  659326081, 662026459, 664717115, 667398028, 670069178, 672730546, 675382111, 678023855, 680655756, 683277796,
  685889956, 688492216, 691084557, 693666961, 696239407, 698801878, 701354356, 703896820, 706429254, 708951639,
  711463957, 713966190, 716458320, 718940329, 721412200, 723873915, 726325458, 728766810, 731197955, 733618876,
  736029556, 738429978, 740820126, 743199983, 745569534, 747928760, 750277648, 752616181, 754944342, 757262117,
  759569489, 761866444, 764152966, 766429040, 768694651, 770949783, 773194423, 775428555, 777652166, 779865240,
  782067763, 784259721, 786441101, 788611888, 790772068, 792921628, 795060555, 797188835, 799306454, 801413400,
  803509660, 805595221, 807670070, 809734194, 811787581, 813830219, 815862096, 817883199, 819893516, 821893036,
  823881747, 825859637, 827826695, 829782909, 831728269, 833662764, 835586381, 837499112, 839400944, 841291868,
  843171872, 845040948, 846899084, 848746270, 850582498, 852407756, 854222035, 856025326, 857817619, 859598906,
  861369176, 863128421, 864876633, 866613802, 868339919, 870054977, 871758967, 873451881, 875133710, 876804447,
  878464083, 880112612, 881750025, 883376316, 884991476, 886595498, 888188376, 889770103, 891340671, 892900074,
  894448306, 895985360, 897511230, 899025909, 900529391, 902021671, 903502743, 904972601, 906431240, 907878654,
  909314838, 910739786, 912153494, 913555957, 914947170, 916327128, 917695827, 919053263, 920399430, 921734326,
  923057946, 924370285, 925671341, 926961110, 928239587, 929506771, 930762657, 932007242, 933240523, 934462498,
  935673163, 936872517, 938060556, 939237278, 940402680, 941556761, 942699519, 943830952, 944951057, 946059834,
  947157280, 948243395, 949318177, 950381625, 951433737, 952474514, 953503954, 954522056, 955528821, 956524247,
  957508335, 958481083, 959442493, 960392564, 961331296, 962258691, 963174747, 964079466, 964972849, 965854896,
  966725609, 967584988, 968433035, 969269750, 970095136, 970909194, 971711926, 972503333, 973283417, 974052181,
  974809626, 975555756, 976290572, 977014077, 977726273, 978427164, 979116752, 979795041, 980462033, 981117732,
  981762142, 982395265, 983017105, 983627666, 984226953, 984814969, 985391717, 985957204, 986511432, 987054406,
  987586131, 988106612, 988615853, 989113860, 989600637, 990076190, 990540524, 990993645, 991435557, 991866267,
  992285781, 992694104, 993091242, 993477202, 993851989, 994215611, 994568073, 994909383, 995239547, 995558571,
  995866463, 996163230, 996448879, 996723417, 996986851, 997239190, 997480441, 997710611, 997929708, 998137741,
  998334717, 998520645, 998695532, 998859388, 999012221, 999154039, 999284851, 999404666, 999513493, 999611341,
  999698219, 999774136, 999839102, 999893127, 999936219, 999968389, 999989646, 1000000000, 999999462, 999988040,
  999965747, 999932591, 999888584, 999833735, 999768056, 999691557, 999604249, 999506142, 999397249, 999277580,
  999147146, 999005959, 998854030, 998691371, 998517993, 998333908, 998139128, 997933665, 997717531, 997490738,
  997253299, 997005226, 996746531, 996477227, 996197328, 995906845, 995605791, 995294181, 994972026, 994639340,
  994296137, 993942431, 993578233, 993203560, 992818423, 992422838, 992016818, 991600377, 991173530, 990736291,
  990288675, 989830696, 989362368, 988883707, 988394727, 987895444, 987385872, 986866027, 986335924, 985795579,
  985245007, 984684223, 984113244, 983532085, 982940762, 982339292, 981727690, 981105972, 980474155, 979832256,
  979180290, 978518276, 977846228, 977164164, 976472102, 975770057, 975058047, 974336090, 973604203, 972862402,
  972110706, 971349132, 970577698, 969796421, 969005319, 968204411, 967393714, 966573246, 965743026, 964903072,
  964053402, 963194035, 962324989, 961446282, 960557934, 959659964, 958752389, 957835230, 956908504, 955972232,
  955026432, 954071124, 953106326, 952132059, 951148342, 950155193, 949152634, 948140683, 947119360, 946088686,
  945048680, 943999361, 942940751, 941872868, 940795734, 939709369, 938613792, 937509024, 936395086, 935271997,
  934139779, 932998453, 931848038, 930688555, 929520026, 928342470, 927155910, 925960365, 924755858, 923542407,
  922320036, 921088765, 919848616, 918599608, 917341765, 916075106, 914799654, 913515430, 912222455, 910920751,
  909610340, 908291242, 906963480, 905627076, 904282050, 902928426, 901566224, 900195468, 898816180, 897428381,
  896032096, 894627347, 893214156, 891792547, 890362544, 888924170, 887477448, 886022402, 884559056, 883087434,
  881607560, 880119459, 878623154, 877118670, 875606032, 874085264, 872556391, 871019438, 869474430, 867921392,
  866360349, 864791327, 863214350, 861629444, 860036635, 858435948, 856827409, 855211043, 853586876, 851954935,
  850315244, 848667831, 847012720, 845349939, 843679513, 842001468, 840315831, 838622627, 836921885, 835213628,
  833497885, 831774682, 830044044, 828305999, 826560573, 824807793, 823047685, 821280276, 819505592, 817723661,
  815934509, 814138162, 812334648, 810523994, 808706225, 806881369, 805049452, 803210502, 801364545, 799511607,
  797651717, 795784900, 793911183, 792030594, 790143158, 788248903, 786347856, 784440043, 782525491, 780604227,
  778676277, 776741669, 774800428, 772852583, 770898158, 768937182, 766969680, 764995680, 763015207, 761028289,
  759034952, 757035222, 755029127, 753016691, 750997943, 748972908, 746941612, 744904082, 742860345, 740810426,
  738754352, 736692148, 734623842, 732549459, 730469025, 728382566, 726290108, 724191678, 722087301, 719977002,
  717860808, 715738745, 713610838, 711477112, 709337595, 707192310, 705041283, 702884541, 700722108, 698554010,
  696380271, 694200918, 692015976, 689825469, 687629423, 685427862, 683220813, 681008298, 678790345, 676566976,
  674338218, 672104094, 669864630, 667619849, 665369793, 663114502, 660854017, 658588378, 656317623, 654041794,
  651760927, 649475063, 647184240, 644888496, 642587868, 640282395, 637972113, 635657060, 633337272, 631012786,
  628683638, 626349863, 624011498, 621668577, 619321136, 616969209, 614612831, 612252037, 609886859, 607517333,
  605143491, 602765366, 600382991, 597996400, 595605625, 593210697, 590811648, 588408512, 586001318, 583590098,
  581174883, 578755704, 576332591, 573905575, 571474685, 569039951, 566601404, 564159071, 561712983, 559263168,
  556809656, 554352473, 551891649, 549427212, 546959189, 544487608, 542012496, 539533881, 537051789, 534566248,
  532077283, 529584921, 527089189, 524590111, 522087715, 519582024, 517073066, 514560864, 512045445, 509526831,
  507005049, 504480123, 501952076, 499420932, 496886717, 494349452, 491809162, 489265870, 486719599, 484170371,
  481618211, 479063139, 476505179, 473944353, 471380683, 468814190, 466244897, 463672825, 461097995, 458520429,
  455940147, 453357171, 450771521, 448183218, 445592282, 442998734, 440402593, 437803879, 435202613, 432598814,
  429992501, 427383694, 424772412, 422158674, 419542498, 416923904, 414302911, 411679536, 409053798, 406425715,
  403795306, 401162587, 398527578, 395890295, 393250755, 390608978, 387964978, 385318775, 382670384, 380019822,
  377367107, 374712254, 372055280, 369396202, 366735035, 364071796, 361406501, 358739165, 356069804, 353398434,
  350725070, 348049728, 345372423, 342695118, 340017813, 337340508, 334663203, 331985898, 329308593, 326631288,
  323953983, 321276678, 318599373, 315922068, 313244763, 310567458, 307890153, 305212848, 302535543, 299858238,
  297180933, 294503628, 291826323, 289149018, 286471713, 283794408, 281117103, 278439798, 275762493, 273085188,
  270407883, 267730578, 265053273, 262375968, 259698663, 257021358, 254344053, 251666748, 248989443, 246312138,
  243634833, 240957528, 238280223, 235602918, 232925613, 230248308, 227571003, 224893698, 222216393, 219539088,
  216861783, 214184478, 211507173, 208829868, 206152562, 203475256, 200797950, 198120644, 195443338, 192766032,
  190088726, 187411420, 184734114, 182056808, 179379502, 176702196, 174024890, 171347584, 168670278, 165992972,
  163315666, 160638360, 157961054, 155283748, 152606442, 149929136, 147251830, 144574524, 141897218, 139219912,
  136542606, 133865300, 131187994, 128510688, 125833382, 123156076, 120478770, 117801464, 115124158, 112446852,
  109769546, 107092240, 104414934, 101737628, 99060322, 96383016, 93705710, 91028404, 88351098, 85673792,
  82996486, 80319180, 77641874, 74964568, 72287262, 69609956, 66932650, 64255344, 61578038, 58900732,
  56223426, 53546120, 50868814, 48191508, 45514202, 42836896, 40159590, 37482284, 34804978, 32127672,
  29450366, 26773060, 24095754, 21418448, 18741142, 16063836, 13386530, 10709224, 8031918, 5354612,
  2677306, 0]

private def u130 : List Nat :=
[0, 345956156, 691192806, 1035709951, 1379507591, 1722585726, 2064944356, 2406583482, 2747503103, 3087703219,
  3427183830, 3765944936, 4103986537, 4441308633, 4777911224, 5113794310, 5448957891, 5783401966, 6117126536, 6450131601,
  6782417161, 7113983216, 7444829766, 7774956811, 8104364351, 8433052386, 8761020915, 9088269939, 9414799458, 9740609472,
  10065699980, 10390070983, 10713722481, 11036654473, 11358866960, 11680359942, 12001133418, 12321187389, 12640521855, 12959136815,
  13277032270, 13594208219, 13910664663, 14226401601, 14541419034, 14855716962, 15169295384, 15482154301, 15794293712, 16105713618,
  16416414018, 16726394913, 17035656302, 17344198186, 17652020564, 17959123437, 18265506804, 18571170666, 18876115022, 19180339873,
  19483845218, 19786631058, 20088697392, 20390044221, 20690671545, 20990579363, 21289767676, 21588236484, 21885985786, 22183015583,
  22479325875, 22774916662, 23069787944, 23363939721, 23657371993, 23950084760, 24242078022, 24533351779, 24823906031, 25113740778,
  25402856020, 25691251757, 25978927990, 26265884718, 26552121942, 26837639661, 27122437875, 27406516585, 27689875790, 27972515491,
  28254435688, 28535636380, 28816117568, 29095879252, 29374921432, 29653244107, 29930847278, 30207730945, 30483895108, 30759339767,
  31034064922, 31308070572, 31581356718, 31853923360, 32125770498, 32396898132, 32667306262, 32936994888, 33205964010, 33474213628,
  33741743742, 34008554352, 34274645457, 34540017058, 34804669155, 35068601748, 35331814836, 35594308420, 35856082500, 36117137075,
  36377472146, 36637087712, 36895983773, 37154160330, 37411617382, 37668354929, 37924372971, 38179671508, 38434250540, 38688110067,
  38941250088, 39193670604, 39445371614, 39696353119, 39946615118, 40196157611, 40444980599, 40693084082, 40940468058, 41187132527,
  41433077490, 41678302947, 41922808897, 42166595341, 42409662278, 42652009708, 42893637632, 43134546049, 43374734959, 43614204362,
  43852954258, 44090984646, 44328295527, 44564886901, 44800758767, 45035911126, 45270343978, 45504057322, 45737051159, 45969325488,
  46200880310, 46431715624, 46661831431, 46891227730, 47119904522, 47347861806, 47575099583, 47801617852, 48027416614, 48252495869,
  48476855617, 48700495858, 48923416592, 49145617819, 49367099540, 49587861754, 49807904462, 50027227664, 50245831360, 50463715550,
  50680880234, 50897325413, 51113051086, 51328057254, 51542343918, 51755911077, 51968758732, 52180886883, 52392295530, 52602984674,
  52812954314, 53022204451, 53230735086, 53438546218, 53645637848, 53852009976, 54057662602, 54262595727, 54466809351, 54670303474,
  54873078096, 55075133218, 55276468839, 55477084960, 55676981582, 55876158704, 56074616326, 56272354449, 56469373072, 56665672196,
  56861251821, 57056111947, 57250252574, 57443673702, 57636375331, 57828357460, 58019620090, 58210163221, 58399986853, 58589090985,
  58777475618, 58965140751, 59152086384, 59338312517, 59523819149, 59708606280, 59892673910, 60076022039, 60258650666, 60440559791,
  60621749414, 60802219534, 60981970151, 61161001264, 61339312873, 61516904978, 61693777578, 61869930672, 62045364260, 62220078342,
  62394072917, 62567347984, 62739903543, 62911739593, 63082856134, 63253253165, 63422930686, 63591888696, 63760127194, 63927646180,
  64094445653, 64260525613, 64425886060, 64590526993, 64754448411, 64917650314, 65080132701, 65241895572, 65402938927, 65563262765,
  65722867086, 65881751890, 66039917176, 66197362944, 66354089194, 66510095925, 66665383138, 66819950832, 66973799007, 67126927663,
  67279336800, 67431026419, 67581996519, 67732247101, 67881778164, 68030589709, 68178681737, 68326054247, 68472707240, 68618640717,
  68763854678, 68908349124, 69052124055, 69195179472, 69337515376, 69479131767, 69620028647, 69760206016, 69899663875, 70038402226,
  70176421069, 70313720406, 70450300238, 70586160566, 70721301391, 70855722714, 70989424537, 71122406862, 71254669690, 71386213022,
  71517036860, 71647141205, 71776526059, 71905191423, 72033137299, 72160363688, 72286870592, 72412658013, 72537725952, 72662074410,
  72785703389, 72908612891, 73030802916, 73152273466, 73273024543, 73393056147, 73512368279, 73630960940, 73748834131, 73865987853,
  73982422106, 74098136891, 74213132208, 74327408056, 74440964436, 74553801347, 74665918789, 74777316762, 74887995264, 74997954295,
  75107193854, 75215713939, 75323514549, 75430595682, 75536957337, 75642599511, 75747522203, 75851725410, 75955209130, 76057973361,
  76160018100, 76261343345, 76361949092, 76461835339, 76561002083, 76659449321, 76757177050, 76854185266, 76950473967, 77046043149,
  77140892809, 77235022944, 77328433550, 77421124624, 77513096163, 77604348164, 77694880623, 77784693537, 77873786903, 77962160718,
  78049814979, 78136749683, 78222964828, 78308460410, 78393236428, 78477292878, 78560629759, 78643247068, 78725144803, 78806322963,
  78886781546, 78966520550, 79045539975, 79123839819, 79201420081, 79278280761, 79354421859, 79429843375, 79504545308, 79578527659,
  79651790429, 79724333619, 79796157229, 79867261262, 79937645719, 80007310602, 80076255913, 80144481654, 80211987829, 80278774441,
  80344841493, 80410188989, 80474816932, 80538725327, 80601914179, 80664383492, 80726133271, 80787163522, 80847474250, 80907065461,
  80965937161, 81024089356, 81081522052, 81138235257, 81194228977, 81249503220, 81304057992, 81357893301, 81411009155, 81463405562,
  81515082529, 81566040064, 81616278175, 81665796870, 81714596158, 81762676046, 81810036543, 81856677656, 81902599393, 81947801763,
  81992284773, 82036048431, 82079092744, 82121417719, 82163023363, 82203909682, 82244076683, 82283524372, 82322252754, 82360261834,
  82397551616, 82434122104, 82469973302, 82505105211, 82539517834, 82573211171, 82606185222, 82638439986, 82669975461, 82700791644,
  82730888530, 82760266114, 82788924388, 82816863344, 82844082972, 82870583259, 82896364192, 82921425756, 82945767934, 82969390709,
  82992294062, 83014477974, 83035942425, 83056687393, 83076712857, 83096018796, 83114605187, 83132472008, 83149619236, 83166046849,
  83181754824, 83196743139, 83211011772, 83224560702, 83237389908, 83249499369, 83260889065, 83271558977, 83281509086, 83290739374,
  83299249825, 83307040422, 83314111150, 83320461996, 83326092946, 83331003988, 83335195112, 83338666308, 83341417568, 83343448885,
  83344760253, 83345351668, 83345223127, 83344374628, 83342806171, 83340517757, 83337509388, 83333781069, 83329332805, 83324164603,
  83318276472, 83311668422, 83304340464, 83296292612, 83287524881, 83278037287, 83267829847, 83256902580, 83245255507, 83232888650,
  83219802032, 83205995678, 83191469613, 83176223865, 83160258461, 83143573432, 83126168808, 83108044620, 83089200901, 83069637684,
  83049355004, 83028352897, 83006631398, 82984190544, 82961030373, 82937150923, 82912552232, 82887234340, 82861197286, 82834441109,
  82806965849, 82778771547, 82749858242, 82720225974, 82689874782, 82658804706, 82627015785, 82594508057, 82561281560, 82527336332,
  82492672408, 82457289823, 82421188612, 82384368808, 82346830442, 82308573544, 82269598142, 82229904263, 82189491932, 82148361171,
  82106512000, 82063944437, 82020658497, 81976654192, 81931931531, 81886490520, 81840331162, 81793453456, 81745857396, 81697542974,
  81648510177, 81598758987, 81548289381, 81497101331, 81445194804, 81392569762, 81339226159, 81285163945, 81230383062, 81174883445,
  81118665022, 81061727713, 81004071429, 80945696074, 80886601541, 80826787714, 80766254467, 80705001663, 80643029153, 80580336776,
  80516924357, 80452791707, 80387938622, 80322364882, 80256070248, 80189054501, 80121317438, 80052858875, 79983678643, 79913776590,
  79843152579, 79771806494, 79699738230, 79626947696, 79553434816, 79479199528, 79404241783, 79328561546, 79252158795, 79175033520,
  79097185723, 79018615417, 78939322628, 78859307391, 78778569754, 78697109773, 78614927514, 78532023054, 78448396477, 78364047877,
  78278977356, 78193185024, 78106670998, 78019435403, 77931478371, 77842800041, 77753400557, 77663280069, 77572438733, 77480876711,
  77388594168, 77295591274, 77201868203, 77107425133, 77012262246, 76916379731, 76819777791, 76722456629, 76624416449, 76525657457,
  76426179859, 76325983861, 76225069670, 76123437490, 76021087531, 75918020001, 75814235106, 75709733049, 75604514031, 75498578250,
  75391925901, 75284557175, 75176472259, 75067671336, 74958154584, 74847922177, 74736974283, 74625311064, 74512932677, 74399839271,
  74286030992, 74171507979, 74056270363, 73940318267, 73823651804, 73706271078, 73588176185, 73469367210, 73349844227, 73229607298,
  73108656475, 72986991799, 72864613297, 72741520983, 72617714857, 72493194908, 72367961111, 72242013422, 72115351784, 71987976123,
  71859886346, 71731082346, 71601563994, 71471331146, 71340383635, 71208721275, 71076343860, 70943251160, 70809442923, 70674918874,
  70539678713, 70403722114, 70267048725, 70129658167, 69991550031, 69852723879, 69713179244, 69572915625, 69431932489, 69290229266,
  69147805350, 69004660096, 68860792819, 68716202793, 68570889247, 68424851363, 68278088276, 68130599069, 67982382772, 67833438355,
  67683764730, 67533360743, 67382225171, 67230356718, 67077754010, 66924415588, 66770339900, 66615525295, 66459970013, 66303672171,
  66146629753, 65988840589, 65830302336, 65671012438, 65510973018, 65350186244, 65188654164, 65026378665, 64863361679, 64699605102,
  64535111513, 64369882131, 64203918781, 64037223253, 63869797300, 63701642635, 63532760937, 63363153845, 63192822962, 63021769808,
  62849995910, 62677502759, 62504291808, 62330364471, 62155722125, 61980366060, 61804297578, 61627517941, 61450028374, 61271830062,
  61092924102, 60913311602, 60732993631, 60551971219, 60370245356, 60187816993, 60004687040, 59820856368, 59636325754, 59451095987,
  59265167815, 59078541946, 58891219046, 58703199739, 58514485282, 58325077448, 58134976601, 57944183177, 57752697453, 57560519661,
  57367650106, 57174088929, 56979836225, 56784892774, 56589258572, 56392933567, 56195917659, 55998210700, 55799812492, 55600722787,
  55400941419, 55200468037, 54999302237, 54797443564, 54594891645, 54391645914, 54187705750, 53983070617, 53777739778, 53571712879,
  53364989208, 53157567842, 52949447796, 52740628019, 52531107399, 52320884914, 52109959315, 51898329281, 51685993422, 51472950275,
  51259198474, 51044736403, 50829562366, 50613674587, 50397071472, 50179751213, 49961711514, 49742950409, 49523465743, 49303255092,
  49082316249, 48860646563, 48638243674, 48415104669, 48191226819, 47966607197, 47741242736, 47515130272, 47288266477, 47060647854,
  46832270787, 46603131505, 46373226080, 46142550429, 45911100254, 45678871257, 45445858749, 45212057832, 44977463388, 44742070062,
  44505872247, 44268864074, 44031039383, 43792391712, 43552914270, 43312599999, 43071441343, 42829430327, 42586558524, 42342817005,
  42098196289, 41852686288, 41606276234, 41358954629, 41110709055, 40861526105, 40611391229, 40360288531, 40108200524, 39855107767,
  39600988416, 39345817560, 39089565502, 38832837796, 38575642364, 38317965827, 38059789201, 37801120427, 37541956624, 37282388488,
  37022241718, 36761596601, 36500450124, 36238799235, 35976640838, 35713971796, 35450788926, 35187089003, 34922862851, 34658113058,
  34392836255, 34127029026, 33860687903, 33593809367, 33326383655, 33058413340, 32789894741, 32520824132, 32251197704, 31981005136,
  31710248987, 31438925293, 31167029999, 30894558996, 30621508108, 30347873093, 30073649634, 29798826418, 29523405917, 29247383593,
  28970754827, 28693514919, 28415659088, 28137270240, 27858416753, 27578917289, 27298781460, 27017988987, 26736534369, 26454427394,
  26171646974, 25888187316, 25604137536, 25319396442, 25033957853, 24747815493, 24460962924, 24173393591, 23885100817, 23596094899,
  23306351674, 23015864021, 22724624624, 22432644038, 22139896582, 21846374467, 21552088401, 21257011446, 20961192795, 20664585589,
  20367161572, 20068911739, 19769826812, 19469897295, 19169134298, 18867506910, 18565004849, 18261617575, 17957334207, 17652166057,
  17346079111, 17039061512, 16731101072, 16422219533, 16112387745, 15801540325, 15489717821, 15176893761, 14863031030, 14548155487,
  14232206972, 13915220909, 13597122903, 13277934154, 12957625872, 12636177233, 12313572327, 11989786881, 11664795418, 11338579040,
  11011114113, 10682376138, 10352341390, 10020977558, 9688280606, 9354195203, 9018689520, 8681729999, 8343280906, 8003304046,
  7661759639, 7318604130, 6973792094, 6627274192, 6279008978, 5928924588, 5576959224, 5223045857, 4867110965, 4509073859,
  4148846114, 3786329168, 3421417461, 3053979898, 2683875514, 2310942207, 1934990391, 1555797545, 1173092009, 786542005,
  395727066, 0]

private def c170_m0 : List Nat :=
[0, 294706460, 588807094, 882301832, 1175190604, 1467473339, 1759149967, 2050220418, 2340684622, 2630542510,
  2919794012, 3208439058, 3496477580, 3783909509, 4070734776, 4356953313, 4642565051, 4927569922, 5211967859, 5495758793,
  5778942657, 6061519383, 6343488905, 6624851155, 6905606067, 7185753574, 7465293609, 7744226107, 8022551001, 8300268226,
  8577377716, 8853879405, 9129773229, 9405059123, 9679737021, 9953806860, 10227268575, 10500122101, 10772367375, 11044004333,
  11315032912, 11585453049, 11855264680, 12124467743, 12393062175, 12661047913, 12928424896, 13195193061, 13461352347, 13726902692,
  13991844036, 14256176317, 14519899474, 14783013447, 15045518175, 15307413598, 15568699657, 15829376292, 16089443443, 16348901051,
  16607749058, 16865987404, 17123616032, 17380634883, 17637043899, 17892843022, 18148032195, 18402611361, 18656580463, 18909939444,
  19162688247, 19414826816, 19666355096, 19917273030, 20167580563, 20417277640, 20666364206, 20914840206, 21162705585, 21409960289,
  21656604265, 21902637458, 22148059815, 22392871283, 22637071808, 22880661338, 23123639820, 23366007202, 23607763432, 23848908459,
  24089442230, 24329364695, 24568675802, 24807375500, 25045463739, 25282940469, 25519805639, 25756059200, 25991701102, 26226731296,
  26461149732, 26694956361, 26928151135, 27160734006, 27392704925, 27624063844, 27854810715, 28084945490, 28314468123, 28543378566,
  28771676772, 28999362694, 29226436286, 29452897501, 29678746293, 29903982616, 30128606425, 30352617673, 30576016316, 30798802307,
  31020975602, 31242536156, 31463483924, 31683818861, 31903540923, 32122650065, 32341146243, 32559029413, 32776299532, 32992956555,
  33209000439, 33424431140, 33639248616, 33853452822, 34067043716, 34280021256, 34492385398, 34704136100, 34915273319, 35125797014,
  35335707142, 35545003661, 35753686530, 35961755707, 36169211150, 36376052819, 36582280672, 36787894668, 36992894767, 37197280928,
  37401053111, 37604211276, 37806755383, 38008685392, 38210001263, 38410702957, 38610790435, 38810263659, 39009122589, 39207367187,
  39404997414, 39602013233, 39798414606, 39994201495, 40189373863, 40383931672, 40577874886, 40771203468, 40963917382, 41156016592,
  41347501062, 41538370757, 41728625641, 41918265679, 42107290837, 42295701080, 42483496374, 42670676685, 42857241979, 43043192224,
  43228527386, 43413247433, 43597352332, 43780842051, 43963716559, 44145975825, 44327619817, 44508648504, 44689061857, 44868859845,
  45048042438, 45226609607, 45404561324, 45581897559, 45758618284, 45934723471, 46110213093, 46285087122, 46459345532, 46632988296,
  46806015388, 46978426782, 47150222452, 47321402374, 47491966523, 47661914875, 47831247406, 47999964092, 48168064910, 48335549838,
  48502418853, 48668671933, 48834309056, 48999330201, 49163735347, 49327524474, 49490697562, 49653254591, 49815195542, 49976520396,
  50137229134, 50297321738, 50456798190, 50615658473, 50773902569, 50931530462, 51088542136, 51244937574, 51400716761, 51555879682,
  51710426321, 51864356665, 52017670698, 52170368407, 52322449779, 52473914800, 52624763457, 52774995738, 52924611630, 53073611121,
  53221994200, 53369760855, 53516911075, 53663444849, 53809362166, 53954663017, 54099347390, 54243415277, 54386866667, 54529701551,
  54671919920, 54813521764, 54954507075, 55094875844, 55234628063, 55373763723, 55512282816, 55650185333, 55787471267, 55924140609,
  56060193352, 56195629488, 56330449008, 56464651905, 56598238172, 56731207800, 56863560781, 56995297108, 57126416772, 57256919765,
  57386806079, 57516075705, 57644728635, 57772764859, 57900184369, 58026987155, 58153173208, 58278742517, 58403695072, 58528030862,
  58651749876, 58774852102, 58897337528, 59019206141, 59140457928, 59261092874, 59381110965, 59500512185, 59619296519, 59737463950,
  59855014462, 59971948038, 60088264660, 60203964312, 60319046976, 60433512634, 60547361269, 60660592863, 60773207398, 60885204857,
  60996585222, 61107348476, 61217494602, 61327023583, 61435935403, 61544230045, 61651907493, 61758967731, 61865410745, 61971236519,
  62076445039, 62181036291, 62285010262, 62388366939, 62491106310, 62593228363, 62694733088, 62795620474, 62895890511, 62995543190,
  63094578504, 63192996444, 63290797004, 63387980178, 63484545961, 63580494348, 63675825336, 63770538922, 63864635104, 63958113880,
  64050975251, 64143219217, 64234845780, 64325854943, 64416246708, 64506021080, 64595178064, 64683717667, 64771639895, 64858944756,
  64945632259, 65031702414, 65117155232, 65201990724, 65286208903, 65369809782, 65452793376, 65535159701, 65616908773, 65698040609,
  65778555227, 65858452647, 65937732888, 66016395971, 66094441918, 66171870752, 66248682497, 66324877176, 66400454815, 66475415441,
  66549759080, 66623485760, 66696595509, 66769088357, 66840964333, 66912223469, 66982865796, 67052891347, 67122300154, 67191092252,
  67259267675, 67326826458, 67393768637, 67460094249, 67525803330, 67590895918, 67655372052, 67719231770, 67782475111, 67845102115,
  67907112822, 67968507273, 68029285508, 68089447569, 68148993497, 68207923334, 68266237122, 68323934903, 68381016720, 68437482615,
  68493332630, 68548566808, 68603185191, 68657187822, 68710574743, 68763345996, 68815501624, 68867041668, 68917966170, 68968275170,
  69017968710, 69067046830, 69115509569, 69163356967, 69210589063, 69257205894, 69303207497, 69348593909, 69393365166, 69437521302,
  69481062351, 69523988345, 69566299316, 69607995294, 69649076308, 69689542385, 69729393552, 69768629833, 69807251252, 69845257829,
  69882649585, 69919426537, 69955588701, 69991136090, 70026068716, 70060386589, 70094089715, 70127178099, 70159651743, 70191510646,
  70222754805, 70253384213, 70283398860, 70312798733, 70341583817, 70369754091, 70397309532, 70424250112, 70450575801, 70476286563,
  70501382357, 70525863140, 70549728862, 70572979468, 70595614899, 70617635090, 70639039969, 70659829459, 70680003477, 70699561931,
  70718504724, 70736831750, 70754542896, 70771638038, 70788117045, 70803979793, 70819226169, 70833856071, 70847869408, 70861266099,
  70874046071, 70886209259, 70897755606, 70908685064, 70918997592, 70928693156, 70937771732, 70946233300, 70954077850, 70961305378,
  70967915887, 70973909386, 70979285892, 70984045427, 70988188019, 70991713704, 70994622523, 70996914522, 70998589753, 70999648275,
  71000090152, 70999915454, 70999124256, 70997716637, 70995692681, 70993052478, 70989796121, 70985923708, 70981435340, 70976331124,
  70970611170, 70964275591, 70957324505, 70949758034, 70941576301, 70932779434, 70923367565, 70913340828, 70902699360, 70891443301,
  70879572792, 70867087981, 70853989015, 70840276044, 70825949219, 70811008693, 70795454622, 70779287162, 70762506473, 70745112714,
  70727106047, 70708486634, 70689254638, 70669410224, 70648953557, 70627884803, 70606204128, 70583911698, 70561007680, 70537492240,
  70513365546, 70488627763, 70463279058, 70437319596, 70410749542, 70383569060, 70355778313, 70327377464, 70298366673, 70268746101,
  70238515905, 70207676242, 70176227266, 70144169131, 70111501987, 70078225986, 70044341282, 70009848028, 69974746372, 69939036460,
  69902718433, 69865792431, 69828258588, 69790117035, 69751367901, 69712011312, 69672047389, 69631476248, 69590298000, 69548512751,
  69506120601, 69463121646, 69419515976, 69375303675, 69330484822, 69285059489, 69239027743, 69192389643, 69145145242, 69097294587,
  69048837718, 68999774671, 68950105471, 68899830137, 68848948680, 68797461102, 68745367397, 68692667550, 68639361538, 68585449327,
  68530930874, 68475806127, 68420075024, 68363737491, 68306793445, 68249242793, 68191085430, 68132321239, 68072950090, 68012971843,
  67952386344, 67891193426, 67829392908, 67766984597, 67703968284, 67640343746, 67576110745, 67511269027, 67445818322, 67379758344,
  67313088789, 67245809336, 67177919644, 67109419355, 67040308090, 66970585450, 66900251016, 66829304346, 66757744976, 66685572418,
  66612786160, 66539385664, 66465370364, 66390739668, 66315492954, 66239629569, 66163148829, 66086050016, 66008332377, 65929995122,
  65851037421, 65771458402, 65691257151, 65610432704, 65528984049, 65446910118, 65364209787, 65280881867, 65196925101, 65112338155,
  65027119612, 64941267958, 64854781572, 64767658701, 64679900807, 64591509334, 64502486070, 64412832952, 64322551351, 64231642618,
  64140108061, 64047948995, 63955166716, 63861762501, 63767737608, 63673093252, 63577830654, 63481951017, 63385455524, 63288345341,
  63190621587, 63092285336, 62993337698, 62893779818, 62793612712, 62692837350, 62591454795, 62489466062, 62386872175, 62283674280,
  62179873305, 62075470131, 61970465649, 61864860788, 61758656400, 61651853317, 61544452352, 61436454299, 61327859932, 61218670036,
  61108885376, 60998506667, 60887534604, 60775969893, 60663813220, 60551065314, 60437726821, 60323798272, 60209280240, 60094173279,
  59978478472, 59862195872, 59745326003, 59627869368, 59509826449, 59391197708, 59271983584, 59152184497, 59031800843, 58910832964,
  58789281214, 58667145925, 58544427407, 58421125948, 58297241813, 58172775209, 58047726357, 57922095454, 57795882674, 57669088168,
  57541712025, 57413754349, 57285215219, 57156094691, 57026392796, 56896109541, 56765244906, 56633798847, 56501771254, 56369162031,
  56235971057, 56102198183, 55967843235, 55832906011, 55697386798, 55561286284, 55424604085, 55287339876, 55149493216, 55011063632,
  54872050713, 54732453926, 54592272707, 54451507020, 54310156232, 54168219679, 54025696664, 53882586456, 53738888289, 53594601362,
  53449724941, 53304258152, 53158200086, 53011549795, 52864306399, 52716468873, 52568036150, 52419007234, 52269380976, 52119156523,
  51968332751, 51816908377, 51664882072, 51512252460, 51359018117, 51205177693, 51050729665, 50895672457, 50740004441, 50583723933,
  50426829328, 50269318828, 50111190577, 49952442657, 49793073290, 49633080537, 49472462085, 49311215873, 49149339697, 48986831147,
  48823687979, 48659907609, 48495487675, 48330425393, 48164718118, 47998363052, 47831357291, 47663697854, 47495381635, 47326405395,
  47156765804, 46986459412, 46815482644, 46643831807, 46471503040, 46298492479, 46124795958, 45950409148, 45775327547, 45599546470,
  45423061033, 45245866148, 45067956498, 44889326531, 44709970436, 44529882193, 44349055392, 44167483297, 43985158817, 43802074468,
  43618222334, 43433594025, 43248180617, 43061972617, 42874959813, 42687131220, 42498474960, 42308978103, 42118626479, 41927404390,
  41735294257, 41542276090, 41348325830, 41153987769, 40959260167, 40764202863, 40568843102, 40373086464, 40176931146, 39980371059,
  39783408629, 39586041996, 39388269279, 39190088578, 38991493586, 38792486754, 38593066122, 38393229707, 38192975508, 37992296980,
  37791187492, 37589654088, 37387703894, 37185316298, 36982484442, 36779224874, 36575530701, 36371404463, 36166867850, 35961885086,
  35756449027, 35550562164, 35344231926, 35137446107, 34930202277, 34722497967, 34514330700, 34305697957, 34096602291, 33887041154,
  33677006792, 33466496549, 33255513013, 33044053495, 32832125916, 32619716893, 32406807439, 32193405494, 31979508174, 31765206171,
  31550325182, 31334945490, 31119064081, 30902677898, 30685783844, 30468378777, 30250459512, 30032022819, 29813059521, 29593572201,
  29373557488, 29153011961, 28931932150, 28710314531, 28488149339, 28265439142, 28042180255, 27818368949, 27594001412, 27369067317,
  27143569220, 26917503152, 26690865054, 26463650813, 26235856249, 26007477115, 25778509090, 25548940854, 25318774876, 25088006613,
  24856631441, 24624644655, 24392041469, 24158904783, 23925302970, 23691054685, 23456169535, 23220627236, 22984422281, 22747564451,
  22510032652, 22271821084, 22033018857, 21793524772, 21553332641, 21312436181, 21070828947, 20828504376, 20585455782, 20341693456,
  20097193226, 19851947963, 19605950342, 19359210909, 19111703974, 18863421738, 18614374900, 18364536512, 18113955756, 17862585763,
  17610398267, 17357384250, 17103534423, 16848839278, 16593309912, 16336915400, 16079645448, 15821489502, 15562436666, 15302498237,
  15041640185, 14779850638, 14517117391, 14253462168, 13988855800, 13723232886, 13456633954, 13189032510, 12920391419, 12650736516,
  12380007618, 12108240124, 11835359612, 11561387256, 11286294235, 11010059696, 10732667697, 10454093930, 10174312882, 9893305617,
  9611048460, 9327516868, 9042687071, 8756526708, 8469031690, 8180146629, 7889839635, 7598077084, 7304823170, 7010039621,
  6713686572, 6415720375, 6116095502, 5814762501, 5511679800, 5206775396, 4899987331, 4591248398, 4280484871, 3967615824,
  3652552556, 3335196181, 3015440747, 2693154683, 2368196426, 2040403106, 1709584115, 1375515499, 1037923450, 696472607,
  350735342, 0]

private def c170_out : List Nat :=
[0, 290195430, 579790601, 868785484, 1157180052, 1444974277, 1732168131, 2018761586, 2304754614, 2590147188,
  2874939281, 3159130865, 3442721913, 3725712397, 4008102290, 4289891565, 4571080195, 4851668153, 5131655412, 5411041945,
  5689827726, 5968012727, 6245596922, 6522580284, 6798962787, 7074744405, 7349925111, 7624504879, 7898483683, 8171861496,
  8444638293, 8716814047, 8988388733, 9259362325, 9529734798, 9799506126, 10068676283, 10337245244, 10605212984, 10872579477,
  11139344698, 11405508623, 11671071226, 11936032483, 12200392368, 12464150857, 12727307926, 12989863550, 13251817705, 13513170366,
  13773921510, 14034071112, 14293619148, 14552565595, 14810910428, 15068653625, 15325795161, 15582335013, 15838273158, 16093609573,
  16348344234, 16602477119, 16856008205, 17108937469, 17361264888, 17612990439, 17864114101, 18114635851, 18364555666, 18613873525,
  18862589406, 19110703287, 19358215146, 19605124961, 19851432711, 20097138375, 20342241931, 20586743358, 20830642635, 21073939741,
  21316634655, 21558727357, 21800217826, 22041106041, 22281391982, 22521075629, 22760156962, 22998635960, 23236512604, 23473786874,
  23710458750, 23946528212, 24181995242, 24416859819, 24651121925, 24884781540, 25117838645, 25350293221, 25582145250, 25813394712,
  26044041589, 26274085862, 26503527513, 26732366523, 26960602874, 27188236548, 27415267527, 27641695792, 27867521326, 28092744110,
  28317364127, 28541381359, 28764795788, 28987607396, 29209816166, 29431422080, 29652425121, 29872825271, 30092622512, 30311816828,
  30530408200, 30748396612, 30965782045, 31182564483, 31398743908, 31614320303, 31829293650, 32043663932, 32257431132, 32470595233,
  32683156217, 32895114067, 33106468765, 33317220295, 33527368639, 33736913780, 33945855700, 34154194383, 34361929811, 34569061967,
  34775590834, 34981516395, 35186838632, 35391557528, 35595673067, 35799185231, 36002094003, 36204399367, 36406101305, 36607199800,
  36807694836, 37007586395, 37206874461, 37405559018, 37603640048, 37801117535, 37997991462, 38194261813, 38389928572, 38584991722,
  38779451247, 38973307130, 39166559356, 39359207909, 39551252772, 39742693930, 39933531367, 40123765068, 40313395017, 40502421199,
  40690843598, 40878662199, 41065876988, 41252487949, 41438495068, 41623898330, 41808697721, 41992893226, 42176484831, 42359472522,
  42541856285, 42723636107, 42904811974, 43085383873, 43265351790, 43444715713, 43623475629, 43801631525, 43979183388, 44156131206,
  44332474968, 44508214661, 44683350274, 44857881795, 45031809213, 45205132517, 45377851696, 45549966739, 45721477636, 45892384377,
  46062686951, 46232385349, 46401479561, 46569969578, 46737855391, 46905136991, 47071814370, 47237887519, 47403356430, 47568221094,
  47732481505, 47896137654, 48059189535, 48221637140, 48383480463, 48544719497, 48705354236, 48865384673, 49024810803, 49183632620,
  49341850119, 49499463295, 49656472143, 49812876658, 49968676836, 50123872672, 50278464162, 50432451303, 50585834091, 50738612522,
  50890786594, 51042356303, 51193321646, 51343682621, 51493439226, 51642591458, 51791139315, 51939082795, 52086421897, 52233156618,
  52379286958, 52524812915, 52669734488, 52814051676, 52957764478, 53100872893, 53243376921, 53385276560, 53526571811, 53667262673,
  53807349145, 53946831227, 54085708919, 54223982220, 54361651130, 54498715649, 54635175777, 54771031513, 54906282857, 55040929808,
  55174972366, 55308410531, 55441244301, 55573473676, 55705098655, 55836119236, 55966535418, 56096347200, 56225554580, 56354157556,
  56482156125, 56609550285, 56736340033, 56862525366, 56988106280, 57113082771, 57237454835, 57361222466, 57484385659, 57606944408,
  57728898706, 57850248546, 57970993921, 58091134821, 58210671237, 58329603159, 58447930576, 58565653477, 58682771849, 58799285680,
  58915194956, 59030499663, 59145199788, 59259295316, 59372786232, 59485672521, 59597954168, 59709631158, 59820703475, 59931171104,
  60041034029, 60150292234, 60258945705, 60366994425, 60474438379, 60581277553, 60687511931, 60793141498, 60898166240, 61002586143,
  61106401193, 61209611377, 61312216681, 61414217093, 61515612600, 61616403191, 61716588854, 61816169578, 61915145353, 62013516170,
  62111282019, 62208442891, 62304998779, 62400949675, 62496295572, 62591036465, 62685172348, 62778703216, 62871629065, 62963949892,
  63055665694, 63146776470, 63237282218, 63327182938, 63416478631, 63505169297, 63593254939, 63680735560, 63767611162, 63853881751,
  63939547331, 64024607908, 64109063490, 64192914083, 64276159696, 64358800338, 64440836019, 64522266749, 64603092541, 64683313406,
  64762929357, 64841940409, 64920346576, 64998147873, 65075344316, 65151935923, 65227922711, 65303304698, 65378081903, 65452254346,
  65525822048, 65598785030, 65671143313, 65742896920, 65814045875, 65884590200, 65954529921, 66023865062, 66092595649, 66160721708,
  66228243266, 66295160350, 66361472988, 66427181208, 66492285039, 66556784511, 66620679653, 66683970495, 66746657068, 66808739403,
  66870217531, 66931091483, 66991361291, 67051026986, 67110088601, 67168546168, 67226399720, 67283649288, 67340294905, 67396336604,
  67451774417, 67506608376, 67560838513, 67614464860, 67667487449, 67719906311, 67771721478, 67822932981, 67873540849, 67923545113,
  67972945803, 68021742947, 68069936574, 68117526711, 68164513386, 68210896624, 68256676451, 68301852891, 68346425968, 68390395704,
  68433762120, 68476525237, 68518685073, 68560241646, 68601194973, 68641545068, 68681291944, 68720435613, 68758976085, 68796913369,
  68834247470, 68870978393, 68907106141, 68942630713, 68977552107, 69011870319, 69045585342, 69078697167, 69111205782, 69143111171,
  69174413317, 69205112199, 69235207793, 69264700072, 69293589005, 69321874558, 69349556692, 69376635366, 69403110533, 69428982142,
  69454250139, 69478914464, 69502975053, 69526431835, 69549284736, 69571533675, 69593178566, 69614219315, 69634655823, 69654487984,
  69673715684, 69692338802, 69710357207, 69727770761, 69744579316, 69760782732, 69776380879, 69791373639, 69805760904, 69819542576,
  69832718564, 69845288786, 69857253168, 69868611644, 69879364155, 69889510649, 69899051083, 69907985419, 69916313629, 69924035689,
  69931151584, 69937661304, 69943564846, 69948862213, 69953553414, 69957638465, 69961117386, 69963990205, 69966256953, 69967917669,
  69968972396, 69969421184, 69969264087, 69968501164, 69967132478, 69965158098, 69962578096, 69959392548, 69955601535, 69951205142,
  69946203456, 69940596571, 69934384582, 69927567588, 69920145691, 69912118997, 69903487616, 69894251659, 69884411242, 69873966481,
  69862917495, 69851264410, 69839007350, 69826146441, 69812681812, 69798613594, 69783941918, 69768666919, 69752788732, 69736307494,
  69719223343, 69701536417, 69683246857, 69664354803, 69644860397, 69624763781, 69604065097, 69582764488, 69560862097, 69538358066,
  69515252538, 69491545655, 69467237559, 69442328392, 69416818294, 69390707405, 69363995864, 69336683809, 69308771376, 69280258701,
  69251145917, 69221433156, 69191120549, 69160208223, 69128696305, 69096584921, 69063874202, 69030564274, 68996655262, 68962147286,
  68927040464, 68891334909, 68855030731, 68818128036, 68780626929, 68742527510, 68703829875, 68664534115, 68624640315, 68584148557,
  68543058916, 68501371463, 68459086262, 68416203373, 68372722849, 68328644737, 68283969078, 68238695907, 68192825252, 68146357134,
  68099291568, 68051628564, 68003368123, 67954510239, 67905054897, 67855002073, 67804351737, 67753103848, 67701258358, 67648815207,
  67595774328, 67542135643, 67487899065, 67433064495, 67377631825, 67321600935, 67264971696, 67207743966, 67149917590, 67091492402,
  67032468223, 66972844861, 66912622110, 66851799751, 66790377551, 66728355261, 66665732618, 66602509343, 66538685141, 66474259700,
  66409232692, 66343603770, 66277372569, 66210538705, 66143101775, 66075061355, 66006417000, 65937168244, 65867314598, 65796855549,
  65725790560, 65654119067, 65581840481, 65508954184, 65435459530, 65361355841, 65286642408, 65211318489, 65135383306, 65058836044,
  64981675848, 64903901823, 64825513029, 64746508478, 64666887133, 64586647903, 64505789638, 64424311125, 64342211083, 64259488153,
  64176140894, 64092167768, 64007567130, 63922337201, 63836479403, 63749995137, 63662886149, 63575154335, 63486801023, 63397827525,
  63308235107, 63218025044, 63127198591, 63035756985, 62943701445, 62851033145, 62757753267, 62663862975, 62569363413, 62474255708,
  62378540941, 62282220148, 62185294400, 62087764804, 61989632339, 61890897938, 61791562626, 61691627381, 61591093191, 61489961165,
  61388232195, 61285907126, 61182986813, 61079472149, 60975363951, 60870663015, 60765370120, 60659486024, 60553011467, 60445947200,
  60338293953, 60230052407, 60121223223, 60011807074, 59901804613, 59791216535, 59680043453, 59568285865, 59455944312, 59343019315,
  59229511925, 59115422163, 59000750521, 58885497470, 58769663461, 58653248924, 58536254268, 58418679881, 58300526129, 58181793322,
  58062481785, 57942591819, 57822123704, 57701077698, 57579454038, 57457252900, 57334474475, 57211118931, 57087186414, 56962677045,
  56837590886, 56711928011, 56585688472, 56458872296, 56331479486, 56203510020, 56074963852, 55945840910, 55816141056, 55685864168,
  55555010097, 55423578668, 55291569680, 55158982904, 55025818601, 54892077432, 54757758988, 54622862918, 54487388754, 54351335999,
  54214704215, 54077492845, 53939701299, 53801329515, 53662376837, 53522842576, 53382726009, 53242026381, 53100742902, 52958874748,
  52816421159, 52673381239, 52529754054, 52385538633, 52240734072, 52095339322, 51949353295, 51802774970, 51655603176, 51507837037,
  51359475406, 51210516978, 51060960401, 50910804277, 50760047161, 50608687680, 50456724289, 50304155390, 50150979334, 49997194416,
  49842799009, 49687791294, 49532169393, 49375931368, 49219075420, 49061599589, 48903501542, 48744779197, 48585430330, 48425452510,
  48264843474, 48103600616, 47941721556, 47779203490, 47616043753, 47452239528, 47287787891, 47122685842, 46956930255, 46790517873,
  46623445346, 46455709205, 46287305857, 46118231591, 45948482526, 45778054780, 45606944170, 45435146347, 45262656792, 45089470801,
  44915583474, 44740989703, 44565684155, 44389661259, 44212915188, 44035439903, 43857228978, 43678275660, 43498572840, 43318113017,
  43136888259, 42954890159, 42772109777, 42588537602, 42404163406, 42218976187, 42032964052, 41846114055, 41658412009, 41469842200,
  41280387033, 41090026503, 40898736534, 40707058764, 40514991453, 40322594440, 40129894971, 39936798625, 39743303599, 39549403804,
  39355101665, 39160395323, 38965282898, 38769762489, 38573827789, 38377481249, 38180720908, 37983544785, 37785950878, 37587932641,
  37389483445, 37190610332, 36991320429, 36791593125, 36591421561, 36390822284, 36189788403, 35988322457, 35786446136, 35584123663,
  35381347895, 35178121324, 34974451377, 34770325849, 34565742311, 34360698293, 34155191318, 33949218866, 33742783492, 33535882646,
  33328508575, 33120658624, 32912335379, 32703536153, 32494268865, 32284520134, 32074270972, 31863529319, 31652292290, 31440650579,
  31228429882, 31015710482, 30802489364, 30588763473, 30374529710, 30159784934, 29944525961, 29728749560, 29512446554, 29295619526,
  29078265105, 28860379870, 28641960351, 28423003024, 28203498124, 27983448219, 27762849624, 27541698610, 27319991364, 27097717561,
  26874879756, 26651473980, 26427496174, 26202942225, 25977807953, 25752089110, 25525781376, 25298873432, 25071367746, 24843259775,
  24614544895, 24385218401, 24155275506, 23924799112, 23693857590, 23462269597, 23230044739, 22997162732, 22763618069, 22529420531,
  22294549024, 22058997748, 21822855813, 21586022019, 21348490179, 21110254010, 20871307067, 20631642787, 20391254485, 20150152450,
  19908312512, 19665727541, 19422390212, 19178311070, 18933464427, 18687842483, 18441455937, 18194277841, 17946357377, 17697647676,
  17448120471, 17197766746, 16946577211, 16694542357, 16441673282, 16187939062, 15933329402, 15677833747, 15421441203, 15164163066,
  14905965306, 14646836051, 14386763095, 14125768163, 13863822087, 13600859464, 13336920824, 13071979672, 12805998872, 12539004261,
  12270935655, 12001828453, 11731608233, 11460296169, 11187863440, 10914289193, 10639557486, 10363644011, 10086523254, 9808176281,
  9528579416, 9247708116, 8965538610, 8682038539, 8397203813, 8110979044, 7823332342, 7534230083, 7243636461, 6951513204,
  6657820447, 6362514542, 6065549960, 5766877251, 5466454842, 5164210729, 4860082956, 4554004315, 4245901080, 3935692325,
  3623289349, 3308593266, 2991498124, 2671872351, 2349574386, 2024441358, 1696282658, 1364874334, 1029942576, 691152024,
  348075050, 0]

private def c171_out : List Nat :=
[0, 287495210, 574394545, 860697991, 1146405534, 1431517162, 1716032861, 1999952617, 2283276418, 2566004250,
  2848136100, 3129671955, 3410611801, 3690955626, 3970703416, 4249855159, 4528410841, 4806370449, 5083733971, 5360501393,
  5636672703, 5912247887, 6187226933, 6461609828, 6735396560, 7008587115, 7281181481, 7553179646, 7824581596, 8095387319,
  8365596803, 8635210035, 8904227003, 9172647694, 9440472097, 9707700198, 9974331986, 10240367448, 10505806572, 10770649346,
  11034895758, 11298545796, 11561599449, 11824056704, 12085917549, 12347181973, 12607849964, 12867921510, 13127396599, 13386275220,
  13644557362, 13902243013, 14159332162, 14415824797, 14671720907, 14927020481, 15181723508, 15435829977, 15689339877, 15942253196,
  16194569924, 16446290050, 16697413564, 16947940454, 17197870710, 17447204322, 17695941279, 17944081570, 18191625186, 18438572116,
  18684922349, 18930675876, 19175832686, 19420392769, 19664356116, 19907722716, 20150492560, 20392665638, 20634241940, 20875221457,
  21115604179, 21355390096, 21594579199, 21833171479, 22071166926, 22308565531, 22545367285, 22781572179, 23017180203, 23252191349,
  23486605608, 23720422970, 23953643427, 24186266970, 24418293590, 24649723278, 24880556026, 25110791825, 25340430666, 25569472541,
  25797917442, 26025765359, 26253016285, 26479670210, 26705727127, 26931187027, 27156049901, 27380315741, 27603984539, 27827056286,
  28049530974, 28271408595, 28492689140, 28713372600, 28933458968, 29152948234, 29371840390, 29590135428, 29807833339, 30024934115,
  30241437746, 30457344225, 30672653542, 30887365689, 31101480657, 31314998437, 31527919020, 31740242398, 31951968561, 32163097500,
  32373629207, 32583563672, 32792900886, 33001640841, 33209783526, 33417328933, 33624277053, 33830627876, 34036381393, 34241537595,
  34446096472, 34650058015, 34853422215, 35056189062, 35258358547, 35459930660, 35660905393, 35861282735, 36061062678, 36260245211,
  36458830326, 36656818013, 36854208263, 37051001066, 37247196414, 37442794297, 37637794705, 37832197630, 38026003062, 38219210992,
  38411821411, 38603834310, 38795249680, 38986067512, 39176287797, 39365910526, 39554935691, 39743363283, 39931193293, 40118425713,
  40305060535, 40491097750, 40676537350, 40861379326, 41045623671, 41229270377, 41412319436, 41594770840, 41776624582, 41957880654,
  42138539049, 42318599760, 42498062779, 42676928100, 42855195716, 43032865620, 43209937805, 43386412265, 43562288994, 43737567986,
  43912249235, 44086332735, 44259818480, 44432706465, 44604996685, 44776689135, 44947783809, 45118280703, 45288179812, 45457481132,
  45626184658, 45794290386, 45961798313, 46128708434, 46295020746, 46460735246, 46625851930, 46790370796, 46954291840, 47117615060,
  47280340453, 47442468017, 47603997750, 47764929651, 47925263717, 48084999947, 48244138339, 48402678892, 48560621605, 48717966477,
  48874713508, 49030862697, 49186414043, 49341367547, 49495723208, 49649481027, 49802641003, 49955203137, 50107167430, 50258533882,
  50409302494, 50559473268, 50709046204, 50858021303, 51006398567, 51154177997, 51301359594, 51447943361, 51593929298, 51739317408,
  51884107692, 52028300153, 52171894792, 52314891611, 52457290612, 52599091798, 52740295170, 52880900730, 53020908480, 53160318423,
  53299130560, 53437344893, 53574961424, 53711980155, 53848401087, 53984224222, 54119449561, 54254077106, 54388106858, 54521538818,
  54654372986, 54786609364, 54918247951, 55049288748, 55179731754, 55309576969, 55438824392, 55567474022, 55695525858, 55822979897,
  55949836138, 56076094577, 56201755211, 56326818037, 56451283050, 56575150245, 56698419617, 56821091160, 56943164867, 57064640730,
  57185518741, 57305798890, 57425481168, 57544565564, 57663052066, 57780940663, 57898231342, 58014924089, 58131018892, 58246515737,
  58361414609, 58475715494, 58589418378, 58702523245, 58815030080, 58926938869, 59038249596, 59148962245, 59259076802, 59368593251,
  59477511577, 59585831765, 59693553800, 59800677667, 59907203351, 60013130839, 60118460116, 60223191168, 60327323982, 60430858545,
  60533794844, 60636132867, 60737872602, 60839014038, 60939557164, 61039501969, 61138848443, 61237596577, 61335746362, 61433297789,
  61530250851, 61626605541, 61722361852, 61817519779, 61912079316, 62006040458, 62099403202, 62192167544, 62284333482, 62375901014,
  62466870139, 62557240856, 62647013166, 62736187069, 62824762568, 62912739665, 63000118363, 63086898666, 63173080578, 63258664106,
  63343649255, 63428036032, 63511824445, 63595014502, 63677606212, 63759599586, 63840994634, 63921791367, 64001989797, 64081589937,
  64160591801, 64238995402, 64316800756, 64394007878, 64470616784, 64546627491, 64622040017, 64696854379, 64771070597, 64844688690,
  64917708678, 64990130581, 65061954421, 65133180219, 65203807997, 65273837779, 65343269588, 65412103447, 65480339381, 65547977415,
  65615017574, 65681459884, 65747304370, 65812551060, 65877199980, 65941251157, 66004704619, 66067560393, 66129818507, 66191478990,
  66252541869, 66313007173, 66372874931, 66432145171, 66490817921, 66548893210, 66606371066, 66663251518, 66719534594, 66775220322,
  66830308730, 66884799846, 66938693697, 66991990310, 67044689711, 67096791926, 67148296981, 67199204901, 67249515711, 67299229434,
  67348346094, 67396865712, 67444788311, 67492113911, 67538842531, 67584974191, 67630508908, 67675446699, 67719787579, 67763531562,
  67806678660, 67849228885, 67891182248, 67932538756, 67973298416, 68013461233, 68053027210, 68091996348, 68130368647, 68168144104,
  68205322714, 68241904470, 68277889363, 68313277380, 68348068507, 68382262726, 68415860018, 68448860360, 68481263726, 68513070086,
  68544279408, 68574891657, 68604906792, 68634324771, 68663145546, 68691369066, 68718995276, 68746024116, 68772455521, 68798289421,
  68823525742, 68848164404, 68872205322, 68895648404, 68918493552, 68940740663, 68962389625, 68983440320, 69003892622, 69023746397,
  69043001502, 69061657785, 69079715102, 69097173318, 69114032308, 69130291956, 69145952159, 69161012821, 69175473854, 69189335179,
  69202596724, 69215258424, 69227320222, 69238782067, 69249643917, 69259905735, 69269567492, 69278629166, 69287090740, 69294952204,
  69302213554, 69308874792, 69314935926, 69320396970, 69325257942, 69329518867, 69333179775, 69336240701, 69338701687, 69340562779,
  69341824027, 69342485487, 69342547218, 69342009284, 69340871754, 69339134699, 69336798196, 69333862324, 69330327166, 69326192810,
  69321459345, 69316126865, 69310195467, 69303665251, 69296536319, 69288808778, 69280482735, 69271558301, 69262035588, 69251914714,
  69241195796, 69229878954, 69217964308, 69205451982, 69192342099, 69178634786, 69164330170, 69149428380, 69133929546, 69117833798,
  69101141267, 69083852085, 69065966385, 69047484301, 69028405965, 69008731511, 68988461072, 68967594782, 68946132775, 68924075183,
  68901422138, 68878173772, 68854330215, 68829891598, 68804858050, 68779229698, 68753006670, 68726189090, 68698777081, 68670770765,
  68642170262, 68612975690, 68583187164, 68552804801, 68521828720, 68490259037, 68458095866, 68425339316, 68391989494, 68358046503,
  68323510442, 68288381405, 68252659487, 68216344777, 68179437359, 68141937314, 68103844716, 68065159635, 68025882136, 67986012279,
  67945550117, 67904495698, 67862849065, 67820610254, 67777779294, 67734356210, 67690341018, 67645733729, 67600534347, 67554742871,
  67508359291, 67461383590, 67413815742, 67365655713, 67316903462, 67267558938, 67217622081, 67167092822, 67115971082, 67064256773,
  67011949797, 66959050046, 66905557401, 66851471733, 66796792902, 66741520755, 66685655129, 66629195847, 66572142721, 66514495548,
  66456254114, 66397418190, 66337987533, 66277961886, 66217340977, 66156124518, 66094312205, 66031903717, 65968898718, 65905296852,
  65841097747, 65776301010, 65710906230, 65644912976, 65578320796, 65511129216, 65443337740, 65374945849, 65305952998, 65236358618,
  65166162114, 65095362861, 65023960208, 64951953471, 64879341938, 64806124861, 64732301457, 64657870909, 64582832358, 64507184905,
  64430927607, 64354059476, 64276579472, 64198486502, 64119779417, 64040457004, 63960517982, 63879960994, 63798784602, 63716987271,
  63634567361, 63551523100, 63467855881, 63383567080, 63298658053, 63213130500, 63126986268, 63040226644, 62952852894, 62864866243,
  62776267922, 62687059145, 62597241106, 62506814983, 62415781909, 62324143025, 62231899454, 62139052300, 62045602650, 61951551546,
  61856899985, 61761649000, 61665799658, 61569352901, 61472309624, 61374670815, 61276437414, 61177610373, 61078190762, 60978179438,
  60877577211, 60776384900, 60674603363, 60572233381, 60469275717, 60365731115, 60261600300, 60156883978, 60051582866, 59945697662,
  59839229014, 59732177551, 59624543913, 59516328722, 59407532641, 59298156252, 59188200022, 59077664462, 58966550062, 58854857841,
  58742587793, 58629740380, 58516316044, 58402315208, 58287738272, 58172585618, 58056857605, 57940554572, 57823676802, 57706224591,
  57588198215, 57469597927, 57350423959, 57230676521, 57110355764, 56989461854, 56867994934, 56745955124, 56623342522, 56500157164,
  56376399101, 56252068361, 56127164948, 56001688842, 55875639998, 55749018346, 55621823793, 55494056179, 55365715360, 55236801165,
  55107313399, 54977251839, 54846616235, 54715406825, 54583624245, 54451268066, 54318337917, 54184833313, 54050753737, 53916098734,
  53780867728, 53645060112, 53508675804, 53371714130, 53234174385, 53096055830, 52957357693, 52818079169, 52678219418, 52537777665,
  52396752999, 52255144471, 52112951096, 51970171956, 51826805988, 51682852090, 51538309229, 51393176220, 51247452173, 51101135929,
  50954226170, 50806721534, 50658620612, 50509921947, 50360624157, 50210725685, 50060224925, 49909120218, 49757409851, 49605092187,
  49452165399, 49298627603, 49144476852, 48989711339, 48834329098, 48678327790, 48521705328, 48364459481, 48206587815, 48048088062,
  47888957613, 47729194084, 47568794667, 47407756697, 47246077353, 47083753711, 46920782770, 46757161405, 46592886359, 46427954284,
  46262361713, 46096105055, 45929180603, 45761584480, 45593312809, 45424361412, 45254725949, 45084401908, 44913384594, 44741669117,
  44569250380, 44396123063, 44222281610, 44047720208, 43872432834, 43696413082, 43519654218, 43342149156, 43163890420, 42984870105,
  42805079833, 42624510696, 42443153219, 42260997214, 42078031724, 41894244903, 41709623860, 41524154470, 41337821089, 41150606204,
  40962489903, 40773448229, 40584020485, 40394204940, 40203999854, 40013465066, 39822627822, 39631393701, 39439760900, 39247723330,
  39055283416, 38862439299, 38669189099, 38475530915, 38281458440, 38086974125, 37892076009, 37696762111, 37501030429, 37304874417,
  37108287446, 36911276559, 36713848881, 36515983802, 36317674463, 36118937412, 35919765756, 35720162035, 35520147939, 35319687692,
  35118774149, 34917409803, 34715602081, 34513338779, 34310617466, 34107435673, 33903790923, 33699680696, 33495107547, 33290068927,
  33084557082, 32878569356, 32672108337, 32465171336, 32257766273, 32049879767, 31841492830, 31632613402, 31423238599, 31213459113,
  31003100641, 30792243466, 30580884574, 30369020908, 30156649371, 29943766821, 29730370073, 29516455897, 29302015116, 29087050313,
  28871558117, 28655535107, 28438977813, 28221882711, 28004240036, 27786052356, 27567315986, 27348027197, 27128182177, 26907770599,
  26686795019, 26465251468, 26243135887, 26020444163, 25797172116, 25573315498, 25348869989, 25123824270, 24898180809, 24671935063,
  24445082408, 24217618139, 23989537470, 23760923301, 23531844004, 23302118236, 23071755603, 22840735821, 22609053383, 22376718070,
  22143708788, 21910019737, 21675740027, 21440768458, 21205098844, 20968724900, 20731640182, 20493838127, 20255312050, 20016072240,
  19776094527, 19535371781, 19293896677, 19051679761, 18808695343, 18564935624, 18320411303, 18075095432, 17829037193, 17582189717,
  17334524737, 17086033237, 16836705927, 16586533298, 16335526448, 16083654453, 15830907018, 15577273588, 15322743269, 15067327357,
  14810991822, 14553724792, 14295514062, 14036381356, 13776297505, 13515197108, 13253120693, 12990041766, 12725923192, 12460790806,
  12194584425, 11927339448, 11658981453, 11389531614, 11118961110, 10847249088, 10574379606, 10300328356, 10025069824, 9748585076,
  9470850436, 9191841361, 8911534080, 8629896234, 8346923733, 8062561189, 7776776712, 7489536678, 7200805281, 6910544249,
  6618713717, 6325270037, 6030167681, 5733357197, 5434797013, 5134415126, 4832149578, 4527933162, 4221692152, 3913345622,
  3602804871, 3289971013, 2974738096, 2656974548, 2336538808, 2013268005, 1686971531, 1357425432, 1024355899, 687427573,
  346212825, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 961 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 831 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117855045 118768650 1000000 tailC_130_1024 831 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 757898206257 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    757898206257 * 913605 ^ 300 ≤ 2 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 961, (runPrimalTours 961 130 1024 300 (gsInitList180 961)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 961) (b := 130) (epsP := 1024) (s_sub_b := 831) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117855045) (bp := 118768650) (p := 913605) (q := 1000000)
    (D := 1000000000) (A := 757898206257) (B := 2) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 961 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 791) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 961 170 44000 6 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 791) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 961 170 44000 20 u130 = c170_out := by
  have ha0 : runPrimalTours 961 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 961 170 44000 20 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 961 170 44000 t u130) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 961 170 44000 14 6 u130).trans
        ((congrArg (runPrimalTours 961 170 44000 6) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 961 171 44000 7 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 790) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 961 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 961 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 286121970 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 961 W14_D_FIN W14_EPS_172 (runCone 961 w14OuterCone c171_out) = 286121970 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 286121970 D24 (50497762 * 50497762) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 961 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 961 961 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 961 961 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 961, (gsSchedUQ24_180 961 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 961 w14OuterStages = (runPrimalTours 961 171 W14_EPS_172 7 (runPrimalTours 961 170 W14_EPS_172 20 (runPrimalTours 961 130 W14_EPS_PRE 300 (gsInitList180 961)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 961 w14OuterStages = (runPrimalTours 961 171 44000 7 (runPrimalTours 961 170 44000 20 (runPrimalTours 961 130 1024 300 (gsInitList180 961)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 961, (runPrimalTours 961 170 44000 20 (runPrimalTours 961 130 1024 300 (gsInitList180 961))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 961 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 961) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 961) (le_refl 961)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 961) (le_refl 961)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 286121970 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 961 W14_D_FIN W14_EPS_172
            (runCone 961 w14OuterCone (gsSchedUQ24_180 961 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 961 W14_D_FIN W14_EPS_172 (runCone 961 w14OuterCone c171_out) := hmono_n
      _ = 286121970 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((286121970 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((50497762 * 50497762 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
