import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 1023` Hermite Multiplier (`gamma = 89055072 / 10000 = 8905.507200`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x3 -> 170x18 -> 171x5` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `305158270` (`gamma_exact = 8905.507119 <= 8905.507200`).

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
def W14_GAMMA_NUM : Nat := 89055072
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 18 W14_EPS_172
  , .primal 171 5 W14_EPS_172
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
[0, 2581457536, 5157863296, 7729217280, 10295519488, 12856769920, 15412968576, 17964115456, 20510210560, 23051253888,
  25587245440, 28118185216, 30644073216, 33164909440, 35680693888, 38191426560, 40697107456, 43197736576, 45693313920, 48183839488,
  50669313280, 53149735296, 55625105536, 58095424000, 60560690688, 63020905600, 65476068736, 67926180096, 70371239680, 72811247488,
  75246203520, 77676107776, 80100960256, 82520760960, 84935509888, 87345207040, 89749852416, 92149446016, 94543987840, 96933477888,
  99317916160, 101697302656, 104071637376, 106440920320, 108805151488, 111164330880, 113518458496, 115867534336, 118211558400, 120550530688,
  122884451200, 125213319936, 127537136896, 129855902080, 132169615488, 134478277120, 136781886976, 139080445056, 141373951360, 143662405888,
  145945808640, 148224159616, 150497458816, 152765706240, 155028901888, 157287045760, 159540137856, 161788178176, 164031166720, 166269103488,
  168501988480, 170729821696, 172952603136, 175170332800, 177383010688, 179590636800, 181793211136, 183990733696, 186183204480, 188370623488,
  190552990720, 192730306176, 194902569856, 197069781760, 199231941888, 201389050240, 203541106816, 205688111616, 207830064640, 209966965888,
  212098815360, 214225613056, 216347358976, 218464053120, 220575695488, 222682286080, 224783824896, 226880311936, 228971747200, 231058130688,
  233139462400, 235215742336, 237286970496, 239353146880, 241414271488, 243470344320, 245521365376, 247567334656, 249608252160, 251644117888,
  253674931840, 255700694016, 257721404416, 259737063040, 261747669888, 263753224960, 265753728256, 267749179776, 269739579520, 271724927488,
  273705223680, 275680468096, 277650660736, 279615801600, 281575890688, 283530928000, 285480913536, 287425847296, 289365729280, 291300559488,
  293230337920, 295155064576, 297074739456, 298989362560, 300898933888, 302803453440, 304702921216, 306597337216, 308486701440, 310371013888,
  312250274560, 314124483456, 315993640576, 317857745920, 319716799488, 321570801280, 323419751296, 325263649536, 327102496000, 328936290688,
  330765033600, 332588724736, 334407364096, 336220951680, 338029487488, 339832971520, 341631403776, 343424784256, 345213112960, 346996389888,
  348774615040, 350547788416, 352315910016, 354078979840, 355836997888, 357589964160, 359337878656, 361080741376, 362818552320, 364551311488,
  366279018880, 368001674496, 369719278336, 371431830400, 373139330688, 374841779200, 376539175936, 378231520896, 379918814080, 381601055488,
  383278245120, 384950382976, 386617469056, 388279503360, 389936485888, 391588416640, 393235295616, 394877122816, 396513898240, 398145621888,
  399772293760, 401393913856, 403010482176, 404621998720, 406228463488, 407829876480, 409426237696, 411017547136, 412603804800, 414185010688,
  415761164800, 417332267136, 418898317696, 420459316480, 422015263488, 423566158720, 425112002176, 426652793856, 428188533760, 429719221888,
  431244858240, 432765442816, 434280975616, 435791456640, 437296885888, 438797263360, 440292589056, 441782862976, 443268085120, 444748255488,
  446223374080, 447693440896, 449158455936, 450618419200, 452073330688, 453523190400, 454967998336, 456407754496, 457842458880, 459272111488,
  460696712320, 462116261376, 463530758656, 464940204160, 466344597888, 467743939840, 469138230016, 470527468416, 471911655040, 473290789888,
  474664872960, 476033904256, 477397883776, 478756811520, 480110687488, 481459511680, 482803284096, 484142004736, 485475673600, 486804290688,
  488127856000, 489446369536, 490759831296, 492068241280, 493371599488, 494669905920, 495963160576, 497251363456, 498534514560, 499812613888,
  501085661440, 502353657216, 503616601216, 504874493440, 506127333888, 507375122560, 508617859456, 509855544576, 511088177920, 512315759488,
  513538289280, 514755767296, 515968193536, 517175568000, 518377890688, 519575161600, 520767380736, 521954548096, 523136663680, 524313727488,
  525485739520, 526652699776, 527814608256, 528971464960, 530123269888, 531270023040, 532411724416, 533548374016, 534679971840, 535806517888,
  536928012160, 538044454656, 539155845376, 540262184320, 541363471488, 542459706880, 543550890496, 544637022336, 545718102400, 546794130688,
  547865107200, 548931031936, 549991904896, 551047726080, 552098495488, 553144213120, 554184878976, 555220493056, 556251055360, 557276565888,
  558297024640, 559312431616, 560322786816, 561328090240, 562328341888, 563323541760, 564313689856, 565298786176, 566278830720, 567253823488,
  568223764480, 569188653696, 570148491136, 571103276800, 572053010688, 572997692800, 573937323136, 574871901696, 575801428480, 576725903488,
  577645326720, 578559698176, 579469017856, 580373285760, 581272501888, 582166666240, 583055778816, 583939839616, 584818848640, 585692805888,
  586561711360, 587425565056, 588284366976, 589138117120, 589986815488, 590830462080, 591669056896, 592502599936, 593331091200, 594154530688,
  594972918400, 595786254336, 596594538496, 597397770880, 598195951488, 598989080320, 599777157376, 600560182656, 601338156160, 602111077888,
  602878947840, 603641766016, 604399532416, 605152247040, 605899909888, 606642520960, 607380080256, 608112587776, 608840043520, 609562447488,
  610279799680, 610992100096, 611699348736, 612401545600, 613098690688, 613790784000, 614477825536, 615159815296, 615836753280, 616508639488,
  617175473920, 617837256576, 618493987456, 619145666560, 619792293888, 620433869440, 621070393216, 621701865216, 622328285440, 622949653888,
  623565970560, 624177235456, 624783448576, 625384609920, 625980719488, 626571777280, 627157783296, 627738737536, 628314640000, 628885490688,
  629451289600, 630012036736, 630567732096, 631118375680, 631663967488, 632204507520, 632739995776, 633270432256, 633795816960, 634316149888,
  634831431040, 635341660416, 635846838016, 636346963840, 636842037888, 637332060160, 637817030656, 638296949376, 638771816320, 639241631488,
  639706394880, 640166106496, 640620766336, 641070374400, 641514930688, 641954435200, 642388887936, 642818288896, 643242638080, 643661935488,
  644076181120, 644485374976, 644889517056, 645288607360, 645682645888, 646071632640, 646455567616, 646834450816, 647208282240, 647577061888,
  647940789760, 648299465856, 648653090176, 649001662720, 649345183488, 649683652480, 650017069696, 650345435136, 650668748800, 650987010688,
  651300220800, 651608379136, 651911485696, 652209540480, 652502543488, 652790494720, 653073394176, 653351241856, 653624037760, 653891781888,
  654154474240, 654412114816, 654664703616, 654912240640, 655154725888, 655392159360, 655624541056, 655851870976, 656074149120, 656291375488,
  656503550080, 656710672896, 656912743936, 657109763200, 657301730688, 657488646400, 657670510336, 657847322496, 658019082880, 658185791488,
  658347448320, 658504053376, 658655606656, 658802108160, 658943557888, 659079955840, 659211302016, 659337596416, 659458839040, 659575029888,
  659686168960, 659792256256, 659893291776, 659989275520, 660080207488, 660166087680, 660246916096, 660322692736, 660393417600, 660459090688,
  660519712000, 660575281536, 660625799296, 660671265280, 660711679488, 660747041920, 660777352576, 660802611456, 660822818560, 660837973888,
  660848077440, 660853129216, 660853129216, 660848077440, 660837973888, 660822818560, 660802611456, 660777352576, 660747041920, 660711679488,
  660671265280, 660625799296, 660575281536, 660519712000, 660459090688, 660393417600, 660322692736, 660246916096, 660166087680, 660080207488,
  659989275520, 659893291776, 659792256256, 659686168960, 659575029888, 659458839040, 659337596416, 659211302016, 659079955840, 658943557888,
  658802108160, 658655606656, 658504053376, 658347448320, 658185791488, 658019082880, 657847322496, 657670510336, 657488646400, 657301730688,
  657109763200, 656912743936, 656710672896, 656503550080, 656291375488, 656074149120, 655851870976, 655624541056, 655392159360, 655154725888,
  654912240640, 654664703616, 654412114816, 654154474240, 653891781888, 653624037760, 653351241856, 653073394176, 652790494720, 652502543488,
  652209540480, 651911485696, 651608379136, 651300220800, 650987010688, 650668748800, 650345435136, 650017069696, 649683652480, 649345183488,
  649001662720, 648653090176, 648299465856, 647940789760, 647577061888, 647208282240, 646834450816, 646455567616, 646071632640, 645682645888,
  645288607360, 644889517056, 644485374976, 644076181120, 643661935488, 643242638080, 642818288896, 642388887936, 641954435200, 641514930688,
  641070374400, 640620766336, 640166106496, 639706394880, 639241631488, 638771816320, 638296949376, 637817030656, 637332060160, 636842037888,
  636346963840, 635846838016, 635341660416, 634831431040, 634316149888, 633795816960, 633270432256, 632739995776, 632204507520, 631663967488,
  631118375680, 630567732096, 630012036736, 629451289600, 628885490688, 628314640000, 627738737536, 627157783296, 626571777280, 625980719488,
  625384609920, 624783448576, 624177235456, 623565970560, 622949653888, 622328285440, 621701865216, 621070393216, 620433869440, 619792293888,
  619145666560, 618493987456, 617837256576, 617175473920, 616508639488, 615836753280, 615159815296, 614477825536, 613790784000, 613098690688,
  612401545600, 611699348736, 610992100096, 610279799680, 609562447488, 608840043520, 608112587776, 607380080256, 606642520960, 605899909888,
  605152247040, 604399532416, 603641766016, 602878947840, 602111077888, 601338156160, 600560182656, 599777157376, 598989080320, 598195951488,
  597397770880, 596594538496, 595786254336, 594972918400, 594154530688, 593331091200, 592502599936, 591669056896, 590830462080, 589986815488,
  589138117120, 588284366976, 587425565056, 586561711360, 585692805888, 584818848640, 583939839616, 583055778816, 582166666240, 581272501888,
  580373285760, 579469017856, 578559698176, 577645326720, 576725903488, 575801428480, 574871901696, 573937323136, 572997692800, 572053010688,
  571103276800, 570148491136, 569188653696, 568223764480, 567253823488, 566278830720, 565298786176, 564313689856, 563323541760, 562328341888,
  561328090240, 560322786816, 559312431616, 558297024640, 557276565888, 556251055360, 555220493056, 554184878976, 553144213120, 552098495488,
  551047726080, 549991904896, 548931031936, 547865107200, 546794130688, 545718102400, 544637022336, 543550890496, 542459706880, 541363471488,
  540262184320, 539155845376, 538044454656, 536928012160, 535806517888, 534679971840, 533548374016, 532411724416, 531270023040, 530123269888,
  528971464960, 527814608256, 526652699776, 525485739520, 524313727488, 523136663680, 521954548096, 520767380736, 519575161600, 518377890688,
  517175568000, 515968193536, 514755767296, 513538289280, 512315759488, 511088177920, 509855544576, 508617859456, 507375122560, 506127333888,
  504874493440, 503616601216, 502353657216, 501085661440, 499812613888, 498534514560, 497251363456, 495963160576, 494669905920, 493371599488,
  492068241280, 490759831296, 489446369536, 488127856000, 486804290688, 485475673600, 484142004736, 482803284096, 481459511680, 480110687488,
  478756811520, 477397883776, 476033904256, 474664872960, 473290789888, 471911655040, 470527468416, 469138230016, 467743939840, 466344597888,
  464940204160, 463530758656, 462116261376, 460696712320, 459272111488, 457842458880, 456407754496, 454967998336, 453523190400, 452073330688,
  450618419200, 449158455936, 447693440896, 446223374080, 444748255488, 443268085120, 441782862976, 440292589056, 438797263360, 437296885888,
  435791456640, 434280975616, 432765442816, 431244858240, 429719221888, 428188533760, 426652793856, 425112002176, 423566158720, 422015263488,
  420459316480, 418898317696, 417332267136, 415761164800, 414185010688, 412603804800, 411017547136, 409426237696, 407829876480, 406228463488,
  404621998720, 403010482176, 401393913856, 399772293760, 398145621888, 396513898240, 394877122816, 393235295616, 391588416640, 389936485888,
  388279503360, 386617469056, 384950382976, 383278245120, 381601055488, 379918814080, 378231520896, 376539175936, 374841779200, 373139330688,
  371431830400, 369719278336, 368001674496, 366279018880, 364551311488, 362818552320, 361080741376, 359337878656, 357589964160, 355836997888,
  354078979840, 352315910016, 350547788416, 348774615040, 346996389888, 345213112960, 343424784256, 341631403776, 339832971520, 338029487488,
  336220951680, 334407364096, 332588724736, 330765033600, 328936290688, 327102496000, 325263649536, 323419751296, 321570801280, 319716799488,
  317857745920, 315993640576, 314124483456, 312250274560, 310371013888, 308486701440, 306597337216, 304702921216, 302803453440, 300898933888,
  298989362560, 297074739456, 295155064576, 293230337920, 291300559488, 289365729280, 287425847296, 285480913536, 283530928000, 281575890688,
  279615801600, 277650660736, 275680468096, 273705223680, 271724927488, 269739579520, 267749179776, 265753728256, 263753224960, 261747669888,
  259737063040, 257721404416, 255700694016, 253674931840, 251644117888, 249608252160, 247567334656, 245521365376, 243470344320, 241414271488,
  239353146880, 237286970496, 235215742336, 233139462400, 231058130688, 228971747200, 226880311936, 224783824896, 222682286080, 220575695488,
  218464053120, 216347358976, 214225613056, 212098815360, 209966965888, 207830064640, 205688111616, 203541106816, 201389050240, 199231941888,
  197069781760, 194902569856, 192730306176, 190552990720, 188370623488, 186183204480, 183990733696, 181793211136, 179590636800, 177383010688,
  175170332800, 172952603136, 170729821696, 168501988480, 166269103488, 164031166720, 161788178176, 159540137856, 157287045760, 155028901888,
  152765706240, 150497458816, 148224159616, 145945808640, 143662405888, 141373951360, 139080445056, 136781886976, 134478277120, 132169615488,
  129855902080, 127537136896, 125213319936, 122884451200, 120550530688, 118211558400, 115867534336, 113518458496, 111164330880, 108805151488,
  106440920320, 104071637376, 101697302656, 99317916160, 96933477888, 94543987840, 92149446016, 89749852416, 87345207040, 84935509888,
  82520760960, 80100960256, 77676107776, 75246203520, 72811247488, 70371239680, 67926180096, 65476068736, 63020905600, 60560690688,
  58095424000, 55625105536, 53149735296, 50669313280, 48183839488, 45693313920, 43197736576, 40697107456, 38191426560, 35680693888,
  33164909440, 30644073216, 28118185216, 25587245440, 23051253888, 20510210560, 17964115456, 15412968576, 12856769920, 10295519488,
  7729217280, 5157863296, 2581457536, 0]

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

private def sStar130 : List Nat :=
[0, 368224827, 735730148, 1102515964, 1468582275, 1833929081, 2198556382, 2562464178, 2925652469, 3288121254,
  3649870534, 4010900309, 4371210579, 4730801344, 5089672604, 5447824359, 5805256608, 6161969352, 6517962591, 6873236325,
  7227790554, 7581625278, 7934740497, 8287136211, 8638812420, 8989769124, 9340006322, 9689524015, 10038322203, 10386400886,
  10733760064, 11080399737, 11426319905, 11771520568, 12116001726, 12459763379, 12802805527, 13145128170, 13486731308, 13827614941,
  14167779069, 14507223692, 14845948810, 15183954423, 15521240531, 15857807134, 16193654232, 16528781825, 16863189914, 17196878498,
  17529847577, 17862097151, 18193627220, 18524437784, 18854528843, 19183900397, 19512552446, 19840484990, 20167698029, 20494191564,
  20819965594, 21145020119, 21469355139, 21792970654, 22115866664, 22438043169, 22759500169, 23080237664, 23400255654, 23719554139,
  24038133119, 24355992594, 24673132564, 24989553029, 25305253989, 25620235444, 25934497394, 26248039839, 26560862779, 26872966214,
  27184350144, 27495014569, 27804959489, 28114184904, 28422690814, 28730477219, 29037544119, 29343891513, 29649519402, 29954427786,
  30258616665, 30562086039, 30864835907, 31166866270, 31468177128, 31768768480, 32068640327, 32367792669, 32666225505, 32963938836,
  33260932662, 33557206982, 33852761797, 34147597106, 34441712910, 34735109208, 35027786001, 35319743288, 35610981070, 35901499346,
  36191298117, 36480377382, 36768737142, 37056377396, 37343298145, 37629499388, 37914981126, 38199743358, 38483786085, 38767109306,
  39049713022, 39331597233, 39612761938, 39893207138, 40172932832, 40451939021, 40730225704, 41007792882, 41284640555, 41560768723,
  41836177385, 42110866542, 42384836194, 42658086341, 42930616983, 43202428120, 43473519752, 43743891879, 44013544501, 44282477618,
  44550691230, 44818185337, 45084959939, 45351015036, 45616350629, 45880966717, 46144863300, 46408040379, 46670497953, 46932236023,
  47193254588, 47453553649, 47713133206, 47971993258, 48230133806, 48487554850, 48744256389, 49000238424, 49255500955, 49510043982,
  49763867505, 50016971524, 50269356038, 50521021048, 50771966554, 51022192556, 51271699054, 51520486048, 51768553538, 52015901524,
  52262530006, 52508438984, 52753628458, 52998098427, 53241848892, 53484879853, 53727191310, 53968783263, 54209655711, 54449808655,
  54689242094, 54927956029, 55165950459, 55403225385, 55639780806, 55875616723, 56110733135, 56345130042, 56578807444, 56811765341,
  57044003733, 57275522620, 57506322001, 57736401877, 57965762247, 58194403112, 58422324471, 58649526324, 58876008671, 59101771513,
  59326814848, 59551138677, 59774743000, 59997627817, 60219793127, 60441238931, 60661965228, 60881972018, 61101259302, 61319827079,
  61537675349, 61754804112, 61971213367, 62186903115, 62401873356, 62616124090, 62829655316, 63042467035, 63254559247, 63465931951,
  63676585148, 63886518837, 64095733019, 64304227693, 64512002859, 64719058518, 64925394669, 65131011313, 65335908450, 65540086079,
  65743544201, 65946282816, 66148301924, 66349601525, 66550181619, 66750042206, 66949183286, 67147604860, 67345306928, 67542289489,
  67738552544, 67934096094, 68128920138, 68323024677, 68516409710, 68709075238, 68901021262, 69092247781, 69282754796, 69472542307,
  69661610314, 69849958818, 70037587818, 70224497315, 70410687310, 70596157802, 70780908792, 70964940280, 71148252266, 71330844751,
  71512717735, 71693871218, 71874305200, 72054019682, 72233014663, 72411290144, 72588846125, 72765682607, 72941799589, 73117197072,
  73291875055, 73465833539, 73639072524, 73811592010, 73983391997, 74154472485, 74324833473, 74494474962, 74663396952, 74831599443,
  74999082435, 75165845927, 75331889919, 75497214412, 75661819405, 75825704898, 75988870890, 76151317381, 76313044371, 76474051860,
  76634339847, 76793908332, 76952757315, 77110886795, 77268296772, 77424987245, 77580958214, 77736209679, 77890741639, 78044554093,
  78197647041, 78350020483, 78501674417, 78652608844, 78802823763, 78952319173, 79101095074, 79249151465, 79396488345, 79543105714,
  79689003572, 79834181918, 79978640751, 80122380071, 80265399878, 80407700171, 80549280949, 80690142212, 80830283959, 80969706190,
  81108408905, 81246392103, 81383655784, 81520199948, 81656024594, 81791129722, 81925515332, 82059181423, 82192127996, 82324355050,
  82455862585, 82586650601, 82716719098, 82846068077, 82974697537, 83102607478, 83229797901, 83356268806, 83482020193, 83607052063,
  83731364416, 83854957253, 83977830574, 84099984379, 84221418670, 84342133447, 84462128711, 84581404462, 84699960702, 84817797431,
  84934914650, 85051312361, 85166990564, 85281949261, 85396188452, 85509708139, 85622508324, 85734589007, 85845950190, 85956591875,
  86066514062, 86175716754, 86284199951, 86391963656, 86499007870, 86605332594, 86710937830, 86815823579, 86919989843, 87023436624,
  87126163923, 87228171741, 87329460080, 87430028942, 87529878327, 87629008237, 87727418673, 87825109637, 87922081129, 88018333150,
  88113865701, 88208678783, 88302772396, 88396146541, 88488801217, 88580736425, 88671952165, 88762448436, 88852225238, 88941282571,
  89029620433, 89117238824, 89204137743, 89290317188, 89375777158, 89460517651, 89544538665, 89627840199, 89710422251, 89792284818,
  89873427898, 89953851489, 90033555588, 90112540193, 90190805300, 90268350907, 90345177011, 90421283609, 90496670698, 90571338274,
  90645286335, 90718514877, 90791023897, 90862813392, 90933883358, 91004233792, 91073864691, 91142776052, 91210967871, 91278440145,
  91345192871, 91411226046, 91476539667, 91541133731, 91605008236, 91668163178, 91730598555, 91792314365, 91853310606, 91913587275,
  91973144370, 92031981890, 92090099833, 92147498197, 92204176982, 92260136186, 92315375808, 92369895848, 92423696306, 92476777181,
  92529138474, 92580780185, 92631702315, 92681904865, 92731387835, 92780151228, 92828195044, 92875519286, 92922123957, 92968009058,
  93013174593, 93057620565, 93101346977, 93144353833, 93186641136, 93228208891, 93269057103, 93309185776, 93348594915, 93387284526,
  93425254614, 93462505185, 93499036244, 93534847799, 93569939855, 93604312420, 93637965500, 93670899103, 93703113235, 93734607904,
  93765383118, 93795438884, 93824775211, 93853392106, 93881289577, 93908467632, 93934926280, 93960665528, 93985685384, 94009985857,
  94033566954, 94056428684, 94078571054, 94099994071, 94120697743, 94140682078, 94159947082, 94178492761, 94196319122, 94213426171,
  94229813913, 94245482353, 94260431495, 94274661343, 94288171900, 94300963169, 94313035152, 94324387849, 94335021260, 94344935384,
  94354130219, 94362605762, 94370362008, 94377398952, 94383716586, 94389314902, 94394193890, 94398353537, 94401793830, 94404514754,
  94406516292, 94407798427, 94408361140, 94408204412, 94407328223, 94405732551, 94403417375, 94400382674, 94396628425, 94392154605,
  94386961193, 94381048165, 94374415500, 94367063175, 94358991168, 94350199458, 94340688024, 94330456845, 94319505901, 94307835173,
  94295444642, 94282334290, 94268504101, 94253954058, 94238684146, 94222694351, 94205984661, 94188555063, 94170405547, 94151536103,
  94131946723, 94111637400, 94090608128, 94068858903, 94046389722, 94023200583, 93999291486, 93974662432, 93949313423, 93923244464,
  93896455560, 93868946718, 93840717947, 93811769257, 93782100659, 93751712167, 93720603796, 93688775561, 93656227481, 93622959574,
  93588971861, 93554264364, 93518837106, 93482690112, 93445823407, 93408237019, 93369930975, 93330905306, 93291160041, 93250695213,
  93209510854, 93167606997, 93124983677, 93081640930, 93037578791, 92992797297, 92947296486, 92901076396, 92854137065, 92806478533,
  92758100839, 92709004022, 92659188122, 92608653180, 92557399235, 92505426327, 92452734495, 92399323779, 92345194218, 92290345850,
  92234778713, 92178492844, 92121488280, 92063765055, 92005323204, 91946162760, 91886283754, 91825686216, 91764370174, 91702335655,
  91639582684, 91576111283, 91511921472, 91447013269, 91381386689, 91315041744, 91247978443, 91180196792, 91111696794, 91042478447,
  90972541747, 90901886685, 90830513248, 90758421418, 90685611172, 90612082482, 90537835315, 90462869633, 90387185390, 90310782536,
  90233661013, 90155820756, 90077261693, 89997983744, 89917986820, 89837270825, 89755835652, 89673681185, 89590807298, 89507213854,
  89422900704, 89337867686, 89252114626, 89165641336, 89078447611, 88990533231, 88901897957, 88812541570, 88722463867, 88631664664,
  88540143792, 88447901099, 88354936448, 88261249723, 88166840819, 88071709645, 87975856125, 87879280197, 87781981812, 87683960935,
  87585217544, 87485751629, 87385563192, 87284652246, 87183018817, 87080662940, 86977584663, 86873784042, 86769261143, 86664016042,
  86558048825, 86451359585, 86343948424, 86235815452, 86126960786, 86017384551, 85907086879, 85796067909, 85684327785, 85571866657,
  85458684681, 85344782019, 85230158835, 85114815300, 84998751589, 84881967879, 84764464352, 84646241197, 84527298617, 84407636815,
  84287255995, 84166156363, 84044338125, 83921801487, 83798546656, 83674573836, 83549883237, 83424475067, 83298349532, 83171506835,
  83043947177, 82915670756, 82786677767, 82656968401, 82526542845, 82395401282, 82263543890, 82130970843, 81997682309, 81863678450,
  81728959422, 81593525376, 81457376457, 81320512804, 81182934548, 81044641812, 80905634709, 80765913343, 80625477810, 80484328195,
  80342464571, 80199887002, 80056595539, 79912590223, 79767871080, 79622438126, 79476291360, 79329430771, 79181856334, 79033568005,
  78884565727, 78734849426, 78584419009, 78433274369, 78281415377, 78128841889, 77975553738, 77821550738, 77666832683, 77511399343,
  77355250466, 77198385777, 77040804976, 76882507737, 76723493708, 76563762510, 76403313734, 76242146942, 76080261667, 75917657408,
  75754333632, 75590289769, 75425525213, 75260039319, 75093831402, 74926900736, 74759246550, 74590868026, 74421764299, 74251934452,
  74081377514, 73910092457, 73738078192, 73565333565, 73391857353, 73217648260, 73042704912, 72867025850, 72690609522, 72513454277,
  72335558355, 72156919873, 71977536815, 71797407011, 71616528117, 71434897579, 71252517519, 71069390105, 70885517385, 70700901246,
  70515543620, 70329446403, 70142612174, 69955042151, 69766738161, 69577701993, 69387935400, 69197440095, 69006217757, 68814270025,
  68621598502, 68428204708, 68234090170, 68039256379, 67843704788, 67647436811, 67450453825, 67252757120, 67054347998, 66855227721,
  66655397514, 66454858562, 66253611962, 66051658822, 65849000211, 65645637159, 65441570656, 65236801653, 65031331060, 64825159748,
  64618288493, 64410718086, 64202449274, 63993482765, 63783819225, 63573459278, 63362404181, 63150655707, 62938214220, 62725080156,
  62511253792, 62296735360, 62081525165, 61865623348, 61649030004, 61431745913, 61213771071, 60995105426, 60775748878, 60555701279,
  60334962431, 60113532086, 59891410078, 59668596056, 59445089616, 59220890303, 58995997744, 58770411373, 58544130568, 58317154795,
  58089483316, 57861115777, 57632051466, 57402289460, 57171828774, 56940668358, 56708807098, 56476243973, 56242977733, 56009007059,
  55774330560, 55538946773, 55302854332, 55066051620, 54828536943, 54590308524, 54351364769, 54111703870, 53871323531, 53630221786,
  53388396480, 53145845189, 52902565706, 52658555380, 52413811851, 52168332206, 51922113716, 51675153454, 51427448353, 51178995249,
  50929790814, 50679831551, 50429113844, 50177633922, 49925387857, 49672371566, 49418580751, 49164011114, 48908657966, 48652516409,
  48395581325, 48137847359, 47879308904, 47619960091, 47359794760, 47098806449, 46836988367, 46574333456, 46310834159, 46046482503,
  45781270060, 45515187901, 45248226545, 44980375904, 44711625210, 44441962964, 44171376750, 43899853160, 43627377644, 43353934306,
  43079505659, 42804072262, 42527612270, 42250100774, 41971508076, 41692439730, 41412903658, 41132886481, 40852369214, 40571359800,
  40289855357, 40007946581, 39725459171, 39442473414, 39158986297, 38874994768, 38590495731, 38305486049, 38019962539, 37733921976,
  37447355184, 37160264751, 36872647308, 36584499439, 36295817676, 36006598499, 35716832147, 35426521192, 35135661952, 34844250703,
  34552283635, 34259750427, 33966653638, 33672989304, 33378753369, 33083941726, 32788550198, 32492574543, 32196010444, 31898846587,
  31601085446, 31302722482, 31003753076, 30704172528, 30403976057, 30103246569, 29802052442, 29500212338, 29197735869, 28894602756,
  28590807498, 28286359883, 27981238823, 27675438525, 27369048105, 27061966371, 26754187142, 26445704142, 26136510933, 25826600960,
  25515967545, 25204620986, 24892537121, 24579708828, 24266128791, 23951807565, 23636719469, 23320856714, 23004230008, 22686812413,
  22368653122, 22049705275, 21729940618, 21409350145, 21087924578, 20765654421, 20442550784, 20118582756, 19793740055, 19468012141,
  19141388133, 18813879343, 18485451756, 18156093517, 17825792437, 17494570258, 17162397830, 16829209770, 16495046626, 16159881926,
  15823678555, 15486462372, 15148173217, 14808846514, 14468407868, 14126878479, 13784229556, 13440440277, 13095494731, 12749368645,
  12402036542, 12053479524, 11703673957, 11352595342, 11000219954, 10646515482, 10291477890, 9935051847, 9577205524, 9217905362,
  8857115628, 8494798128, 8130913081, 7765416932, 7398264256, 7029405714, 6658799860, 6286374830, 5912068826, 5535814819,
  5157539287, 4777161541, 4394593155, 4009735569, 3622483221, 3232705018, 2840259994, 2444986047, 2046693591, 1645160105,
  1240113929, 831223284, 418067705, 0]

private def eVec130 : List Nat :=
[0, 3752321, 7501524, 11247575, 14990440, 18730086, 22466480, 26199590, 29929381, 33655821,
  37378877, 41098515, 44814704, 48527411, 52236601, 55942244, 59644306, 63342755, 67037559, 70728684,
  74416098, 78099770, 81779667, 85455757, 89128008, 92796387, 96460863, 100121404, 103777978, 107430553,
  111079098, 114723580, 118363968, 122000231, 125632338, 129260256, 132883955, 136503403, 140118569, 143729421,
  147335930, 150938063, 154535791, 158129081, 161717904, 165302228, 168882023, 172457258, 176027903, 179593928,
  183155301, 186711993, 190263973, 193811212, 197353678, 200891343, 204424175, 207952146, 211475225, 214993383,
  218506590, 222014816, 225518032, 229016208, 232509316, 235997325, 239480206, 242957931, 246430469, 249897793,
  253359873, 256816681, 260268186, 263714362, 267155179, 270590608, 274020622, 277445191, 280864287, 284277882,
  287685948, 291088457, 294485380, 297876690, 301262359, 304642359, 308016662, 311385241, 314748067, 318105114,
  321456354, 324801760, 328141304, 331474960, 334802699, 338124496, 341440323, 344750153, 348053959, 351351715,
  354643395, 357928971, 361208416, 364481706, 367748813, 371009711, 374264374, 377512776, 380754891, 383990693,
  387220156, 390443255, 393659963, 396870255, 400074107, 403271491, 406462383, 409646758, 412824591, 415995856,
  419160529, 422318584, 425469996, 428614742, 431752796, 434884134, 438008731, 441126562, 444237605, 447341833,
  450439224, 453529752, 456613395, 459690127, 462759926, 465822768, 468878629, 471927485, 474969313, 478004089,
  481031791, 484052395, 487065878, 490072216, 493071388, 496063370, 499048139, 502025673, 504995949, 507958944,
  510914637, 513863004, 516804024, 519737674, 522663933, 525582778, 528494188, 531398140, 534294613, 537183586,
  540065037, 542938944, 545805286, 548664041, 551515190, 554358710, 557194581, 560022781, 562843290, 565656088,
  568461153, 571258465, 574048003, 576829748, 579603679, 582369775, 585128017, 587878385, 590620859, 593355419,
  596082045, 598800718, 601511418, 604214126, 606908822, 609595488, 612274103, 614944650, 617607108, 620261460,
  622907686, 625545767, 628175686, 630797423, 633410960, 636016280, 638613363, 641202191, 643782747, 646355012,
  648918969, 651474600, 654021888, 656560814, 659091361, 661613512, 664127250, 666632557, 669129417, 671617812,
  674097725, 676569140, 679032040, 681486409, 683932229, 686369484, 688798159, 691218237, 693629701, 696032536,
  698426726, 700812255, 703189106, 705557266, 707916717, 710267445, 712609434, 714942669, 717267134, 719582815,
  721889697, 724187764, 726477003, 728757398, 731028934, 733291598, 735545375, 737790250, 740026209, 742253239,
  744471324, 746680452, 748880609, 751071780, 753253953, 755427113, 757591247, 759746342, 761892385, 764029363,
  766157261, 768276069, 770385772, 772486358, 774577814, 776660129, 778733288, 780797281, 782852094, 784897716,
  786934134, 788961337, 790979313, 792988050, 794987536, 796977759, 798958709, 800930374, 802892743, 804845804,
  806789546, 808723959, 810649032, 812564753, 814471112, 816368099, 818255703, 820133913, 822002720, 823862113,
  825712082, 827552617, 829383708, 831205346, 833017520, 834820222, 836613441, 838397169, 840171395, 841936111,
  843691308, 845436976, 847173107, 848899692, 850616722, 852324189, 854022084, 855710398, 857389124, 859058253,
  860717777, 862367688, 864007978, 865638639, 867259664, 868871045, 870472774, 872064844, 873647248, 875219978,
  876783028, 878336390, 879880057, 881414022, 882938280, 884452823, 885957644, 887452737, 888938096, 890413715,
  891879587, 893335707, 894782068, 896218665, 897645491, 899062542, 900469811, 901867294, 903254985, 904632878,
  906000968, 907359251, 908707722, 910046375, 911375206, 912694210, 914003382, 915302719, 916592216, 917871867,
  919141671, 920401621, 921651715, 922891948, 924122317, 925342817, 926553446, 927754200, 928945075, 930126069,
  931297177, 932458397, 933609726, 934751161, 935882699, 937004338, 938116074, 939217906, 940309830, 941391846,
  942463949, 943526139, 944578413, 945620769, 946653206, 947675721, 948688313, 949690981, 950683723, 951666538,
  952639424, 953602380, 954555406, 955498499, 956431660, 957354888, 958268182, 959171540, 960064964, 960948452,
  961822004, 962685620, 963539300, 964383043, 965216850, 966040722, 966854657, 967658657, 968452722, 969236853,
  970011050, 970775314, 971529646, 972274046, 973008516, 973733057, 974447670, 975152357, 975847118, 976531955,
  977206870, 977871865, 978526940, 979172099, 979807343, 980432674, 981048094, 981653606, 982249211, 982834913,
  983410713, 983976614, 984532620, 985078732, 985614954, 986141289, 986657739, 987164308, 987660999, 988147816,
  988624762, 989091840, 989549054, 989996408, 990433905, 990861550, 991279346, 991687298, 992085410, 992473685,
  992852129, 993220746, 993579540, 993928516, 994267679, 994597033, 994916584, 995226336, 995526295, 995816465,
  996096852, 996367462, 996628299, 996879370, 997120680, 997352234, 997574039, 997786100, 997988423, 998181015,
  998363882, 998537029, 998700464, 998854192, 998998221, 999132556, 999257205, 999372174, 999477470, 999573100,
  999659071, 999735391, 999802067, 999859105, 999906513, 999944299, 999972471, 999991035, 1000000000, 999999374,
  999989164, 999969378, 999940025, 999901113, 999852649, 999794643, 999727103, 999650037, 999563453, 999467362,
  999361770, 999246687, 999122123, 998988085, 998844583, 998691627, 998529225, 998357387, 998176122, 997985439,
  997785349, 997575861, 997356984, 997128729, 996891105, 996644122, 996387791, 996122121, 995847122, 995562806,
  995269181, 994966260, 994654051, 994332566, 994001816, 993661810, 993312560, 992954078, 992586372, 992209456,
  991823339, 991428033, 991023550, 990609900, 990187095, 989755147, 989314066, 988863866, 988404556, 987936150,
  987458659, 986972095, 986476470, 985971796, 985458086, 984935351, 984403604, 983862858, 983313125, 982754417,
  982186748, 981610130, 981024576, 980430098, 979826710, 979214425, 978593257, 977963217, 977324321, 976676580,
  976020009, 975354621, 974680430, 973997449, 973305692, 972605174, 971895908, 971177908, 970451188, 969715763,
  968971646, 968218853, 967457397, 966687293, 965908556, 965121200, 964325240, 963520691, 962707567, 961885884,
  961055657, 960216900, 959369629, 958513859, 957649606, 956776885, 955895711, 955006099, 954108066, 953201627,
  952286798, 951363595, 950432032, 949492128, 948543896, 947587354, 946622518, 945649403, 944668027, 943678404,
  942680553, 941674488, 940660227, 939637787, 938607183, 937568433, 936521554, 935466561, 934403472, 933332305,
  932253075, 931165800, 930070497, 928967183, 927855876, 926736592, 925609350, 924474165, 923331056, 922180041,
  921021136, 919854359, 918679729, 917497261, 916306975, 915108888, 913903018, 912689382, 911467999, 910238887,
  909002063, 907757545, 906505352, 905245501, 903978012, 902702901, 901420187, 900129889, 898832025, 897526613,
  896213672, 894893219, 893565274, 892229855, 890886980, 889536668, 888178938, 886813807, 885441296, 884061422,
  882674205, 881279662, 879877813, 878468677, 877052272, 875628618, 874197732, 872759635, 871314345, 869861882,
  868402265, 866935513, 865461646, 863980685, 862492649, 860997557, 859495431, 857986290, 856470154, 854947045,
  853416982, 851879987, 850336079, 848785281, 847227612, 845663094, 844091748, 842513595, 840928656, 839336953,
  837738506, 836133339, 834521471, 832902924, 831277721, 829645883, 828007431, 826362388, 824710776, 823052616,
  821387930, 819716741, 818039070, 816354940, 814664373, 812967391, 811264016, 809554271, 807838178, 806115760,
  804387038, 802652035, 800910774, 799163277, 797409567, 795649666, 793883597, 792111382, 790333044, 788548606,
  786758090, 784961518, 783158914, 781350300, 779535699, 777715133, 775888625, 774056198, 772217874, 770373677,
  768523628, 766667751, 764806068, 762938602, 761065375, 759186411, 757301731, 755411359, 753515317, 751613627,
  749706313, 747793397, 745874902, 743950850, 742021263, 740086164, 738145577, 736199522, 734248023, 732291102,
  730328782, 728361085, 726388033, 724409649, 722425954, 720436972, 718442725, 716443234, 714438523, 712428612,
  710413525, 708393284, 706367910, 704337425, 702301852, 700261213, 698215529, 696164822, 694109115, 692048428,
  689982785, 687912206, 685836713, 683756328, 681671073, 679580969, 677486038, 675386300, 673281778, 671172493,
  669058467, 666939720, 664816273, 662688149, 660555368, 658417951, 656275920, 654129295, 651978097, 649822348,
  647662068, 645497277, 643327997, 641154249, 638976052, 636793429, 634606411, 632415035, 630219332, 628019336,
  625815081, 623606599, 621393922, 619177083, 616956114, 614731047, 612501913, 610268743, 608031569, 605790421,
  603545329, 601296325, 599043439, 596786699, 594526136, 592261779, 589993658, 587721801, 585446237, 583166995,
  580884102, 578597588, 576307479, 574013804, 571716589, 569415863, 567111652, 564803982, 562492882, 560178376,
  557860491, 555539254, 553214689, 550886823, 548555681, 546221288, 543883669, 541542849, 539198852, 536851704,
  534501427, 532148047, 529791588, 527432072, 525069523, 522703965, 520335421, 517963913, 515589466, 513212100,
  510831839, 508448705, 506062720, 503673907, 501282285, 498887879, 496490707, 494090793, 491688157, 489282820,
  486874803, 484464127, 482050811, 479634876, 477216343, 474795231, 472371560, 469945351, 467516621, 465085391,
  462651681, 460215508, 457776893, 455335853, 452892408, 450446575, 447998374, 445547823, 443094939, 440639741,
  438182246, 435722472, 433260437, 430796158, 428329652, 425860936, 423390028, 420916944, 418441700, 415964315,
  413484803, 411003182, 408519468, 406033676, 403545823, 401055924, 398563996, 396070054, 393574113, 391076189,
  388576297, 386074452, 383570669, 381064964, 378557350, 376047843, 373536457, 371023207, 368508106, 365991170,
  363472412, 360951846, 358429487, 355905347, 353379441, 350851783, 348322385, 345791262, 343258425, 340723890,
  338187668, 335649773, 333110217, 330569013, 328026175, 325483337, 322940499, 320397661, 317854823, 315311985,
  312769147, 310226309, 307683471, 305140633, 302597795, 300054957, 297512119, 294969281, 292426443, 289883605,
  287340767, 284797929, 282255091, 279712253, 277169415, 274626577, 272083739, 269540901, 266998063, 264455225,
  261912387, 259369549, 256826711, 254283873, 251741035, 249198197, 246655359, 244112521, 241569683, 239026845,
  236484007, 233941169, 231398331, 228855493, 226312655, 223769817, 221226979, 218684141, 216141303, 213598465,
  211055627, 208512789, 205969951, 203427113, 200884275, 198341437, 195798599, 193255761, 190712923, 188170085,
  185627247, 183084408, 180541569, 177998730, 175455891, 172913052, 170370213, 167827374, 165284535, 162741696,
  160198857, 157656018, 155113179, 152570340, 150027501, 147484662, 144941823, 142398984, 139856145, 137313306,
  134770467, 132227628, 129684789, 127141950, 124599111, 122056272, 119513433, 116970594, 114427755, 111884916,
  109342077, 106799238, 104256399, 101713560, 99170721, 96627882, 94085043, 91542204, 88999365, 86456526,
  83913687, 81370848, 78828009, 76285170, 73742331, 71199492, 68656653, 66113814, 63570975, 61028136,
  58485297, 55942458, 53399619, 50856780, 48313941, 45771102, 43228263, 40685424, 38142585, 35599746,
  33056907, 30514068, 27971229, 25428390, 22885551, 20342712, 17799873, 15257034, 12714195, 10171356,
  7628517, 5085678, 2542839, 0]

private def u130 : List Nat :=
[0, 368224828, 735730149, 1102515965, 1468582276, 1833929082, 2198556383, 2562464179, 2925652471, 3288121256,
  3649870536, 4010900311, 4371210581, 4730801346, 5089672606, 5447824362, 5805256611, 6161969355, 6517962594, 6873236328,
  7227790557, 7581625281, 7934740500, 8287136215, 8638812424, 8989769128, 9340006326, 9689524019, 10038322207, 10386400890,
  10733760068, 11080399742, 11426319910, 11771520573, 12116001731, 12459763384, 12802805532, 13145128175, 13486731314, 13827614947,
  14167779075, 14507223698, 14845948816, 15183954429, 15521240537, 15857807140, 16193654239, 16528781832, 16863189921, 17196878505,
  17529847584, 17862097158, 18193627227, 18524437791, 18854528851, 19183900405, 19512552454, 19840484998, 20167698037, 20494191572,
  20819965602, 21145020127, 21469355148, 21792970663, 22115866673, 22438043178, 22759500178, 23080237673, 23400255663, 23719554148,
  24038133129, 24355992604, 24673132574, 24989553039, 25305253999, 25620235454, 25934497404, 26248039849, 26560862790, 26872966225,
  27184350155, 27495014580, 27804959500, 28114184915, 28422690825, 28730477230, 29037544131, 29343891525, 29649519414, 29954427798,
  30258616677, 30562086051, 30864835919, 31166866282, 31468177141, 31768768493, 32068640340, 32367792682, 32666225518, 32963938849,
  33260932675, 33557206995, 33852761811, 34147597120, 34441712924, 34735109222, 35027786015, 35319743302, 35610981084, 35901499360,
  36191298131, 36480377397, 36768737157, 37056377411, 37343298160, 37629499403, 37914981141, 38199743373, 38483786100, 38767109321,
  39049713038, 39331597249, 39612761954, 39893207154, 40172932848, 40451939037, 40730225720, 41007792898, 41284640571, 41560768740,
  41836177402, 42110866559, 42384836211, 42658086358, 42930617000, 43202428137, 43473519769, 43743891896, 44013544519, 44282477636,
  44550691248, 44818185355, 45084959957, 45351015054, 45616350647, 45880966735, 46144863318, 46408040398, 46670497972, 46932236042,
  47193254607, 47453553668, 47713133225, 47971993277, 48230133825, 48487554869, 48744256409, 49000238444, 49255500975, 49510044002,
  49763867525, 50016971544, 50269356058, 50521021068, 50771966574, 51022192576, 51271699075, 51520486069, 51768553559, 52015901545,
  52262530027, 52508439005, 52753628479, 52998098448, 53241848913, 53484879874, 53727191332, 53968783285, 54209655733, 54449808677,
  54689242116, 54927956051, 55165950481, 55403225407, 55639780828, 55875616745, 56110733158, 56345130065, 56578807467, 56811765364,
  57044003756, 57275522643, 57506322024, 57736401900, 57965762270, 58194403135, 58422324494, 58649526348, 58876008695, 59101771537,
  59326814872, 59551138701, 59774743024, 59997627841, 60219793151, 60441238955, 60661965252, 60881972042, 61101259327, 61319827104,
  61537675374, 61754804137, 61971213392, 62186903140, 62401873381, 62616124115, 62829655341, 63042467060, 63254559272, 63465931977,
  63676585174, 63886518863, 64095733045, 64304227719, 64512002885, 64719058544, 64925394695, 65131011339, 65335908476, 65540086105,
  65743544227, 65946282843, 66148301951, 66349601552, 66550181646, 66750042233, 66949183313, 67147604887, 67345306955, 67542289516,
  67738552571, 67934096121, 68128920165, 68323024705, 68516409738, 68709075266, 68901021290, 69092247809, 69282754824, 69472542335,
  69661610342, 69849958846, 70037587846, 70224497343, 70410687338, 70596157830, 70780908821, 70964940309, 71148252295, 71330844780,
  71512717764, 71693871247, 71874305229, 72054019711, 72233014692, 72411290173, 72588846154, 72765682636, 72941799618, 73117197101,
  73291875085, 73465833569, 73639072554, 73811592040, 73983392027, 74154472515, 74324833503, 74494474992, 74663396982, 74831599473,
  74999082465, 75165845957, 75331889949, 75497214442, 75661819435, 75825704929, 75988870921, 76151317412, 76313044402, 76474051891,
  76634339878, 76793908363, 76952757346, 77110886826, 77268296803, 77424987276, 77580958245, 77736209710, 77890741670, 78044554124,
  78197647072, 78350020515, 78501674449, 78652608876, 78802823795, 78952319205, 79101095106, 79249151497, 79396488377, 79543105746,
  79689003604, 79834181950, 79978640783, 80122380103, 80265399910, 80407700203, 80549280981, 80690142244, 80830283992, 80969706223,
  81108408938, 81246392136, 81383655817, 81520199981, 81656024627, 81791129755, 81925515365, 82059181456, 82192128029, 82324355083,
  82455862618, 82586650634, 82716719131, 82846068110, 82974697570, 83102607511, 83229797934, 83356268839, 83482020226, 83607052097,
  83731364450, 83854957287, 83977830608, 84099984413, 84221418704, 84342133481, 84462128745, 84581404496, 84699960736, 84817797465,
  84934914684, 85051312395, 85166990598, 85281949295, 85396188486, 85509708173, 85622508358, 85734589041, 85845950224, 85956591909,
  86066514096, 86175716788, 86284199986, 86391963691, 86499007905, 86605332629, 86710937865, 86815823614, 86919989878, 87023436659,
  87126163958, 87228171776, 87329460115, 87430028977, 87529878362, 87629008272, 87727418708, 87825109672, 87922081164, 88018333185,
  88113865736, 88208678818, 88302772431, 88396146576, 88488801252, 88580736460, 88671952200, 88762448471, 88852225273, 88941282606,
  89029620468, 89117238859, 89204137778, 89290317224, 89375777194, 89460517687, 89544538701, 89627840235, 89710422287, 89792284854,
  89873427934, 89953851525, 90033555624, 90112540229, 90190805336, 90268350943, 90345177047, 90421283645, 90496670734, 90571338310,
  90645286371, 90718514913, 90791023933, 90862813428, 90933883394, 91004233828, 91073864727, 91142776088, 91210967907, 91278440181,
  91345192907, 91411226082, 91476539703, 91541133767, 91605008272, 91668163214, 91730598591, 91792314401, 91853310642, 91913587311,
  91973144406, 92031981926, 92090099869, 92147498233, 92204177018, 92260136222, 92315375844, 92369895884, 92423696342, 92476777217,
  92529138510, 92580780221, 92631702351, 92681904901, 92731387871, 92780151264, 92828195080, 92875519322, 92922123993, 92968009094,
  93013174629, 93057620601, 93101347013, 93144353869, 93186641172, 93228208927, 93269057139, 93309185812, 93348594951, 93387284562,
  93425254650, 93462505221, 93499036280, 93534847835, 93569939891, 93604312456, 93637965536, 93670899139, 93703113271, 93734607940,
  93765383154, 93795438920, 93824775247, 93853392142, 93881289613, 93908467668, 93934926316, 93960665564, 93985685420, 94009985893,
  94033566990, 94056428720, 94078571090, 94099994107, 94120697779, 94140682114, 94159947118, 94178492797, 94196319158, 94213426207,
  94229813949, 94245482389, 94260431531, 94274661379, 94288171936, 94300963205, 94313035188, 94324387885, 94335021296, 94344935420,
  94354130255, 94362605798, 94370362044, 94377398988, 94383716622, 94389314938, 94394193926, 94398353573, 94401793866, 94404514790,
  94406516328, 94407798463, 94408361176, 94408204448, 94407328259, 94405732587, 94403417411, 94400382710, 94396628461, 94392154641,
  94386961229, 94381048201, 94374415536, 94367063211, 94358991204, 94350199494, 94340688060, 94330456881, 94319505937, 94307835209,
  94295444678, 94282334326, 94268504137, 94253954094, 94238684182, 94222694387, 94205984697, 94188555099, 94170405583, 94151536139,
  94131946759, 94111637436, 94090608164, 94068858939, 94046389758, 94023200619, 93999291521, 93974662467, 93949313458, 93923244499,
  93896455595, 93868946753, 93840717982, 93811769292, 93782100694, 93751712202, 93720603831, 93688775596, 93656227516, 93622959609,
  93588971896, 93554264399, 93518837141, 93482690147, 93445823442, 93408237054, 93369931010, 93330905341, 93291160076, 93250695248,
  93209510889, 93167607032, 93124983712, 93081640965, 93037578826, 92992797332, 92947296521, 92901076431, 92854137100, 92806478567,
  92758100873, 92709004056, 92659188156, 92608653214, 92557399269, 92505426361, 92452734529, 92399323813, 92345194252, 92290345884,
  92234778747, 92178492878, 92121488314, 92063765089, 92005323238, 91946162794, 91886283788, 91825686250, 91764370208, 91702335689,
  91639582718, 91576111317, 91511921506, 91447013303, 91381386722, 91315041777, 91247978476, 91180196825, 91111696827, 91042478480,
  90972541780, 90901886718, 90830513281, 90758421451, 90685611205, 90612082515, 90537835348, 90462869666, 90387185423, 90310782569,
  90233661046, 90155820789, 90077261726, 89997983777, 89917986853, 89837270858, 89755835684, 89673681217, 89590807330, 89507213886,
  89422900736, 89337867718, 89252114658, 89165641368, 89078447643, 88990533263, 88901897989, 88812541602, 88722463899, 88631664696,
  88540143824, 88447901131, 88354936480, 88261249755, 88166840851, 88071709676, 87975856156, 87879280228, 87781981843, 87683960966,
  87585217575, 87485751660, 87385563223, 87284652277, 87183018848, 87080662971, 86977584694, 86873784073, 86769261174, 86664016073,
  86558048856, 86451359616, 86343948455, 86235815482, 86126960816, 86017384581, 85907086909, 85796067939, 85684327815, 85571866687,
  85458684711, 85344782049, 85230158865, 85114815330, 84998751619, 84881967909, 84764464382, 84646241227, 84527298647, 84407636845,
  84287256024, 84166156392, 84044338154, 83921801516, 83798546685, 83674573865, 83549883266, 83424475096, 83298349561, 83171506864,
  83043947206, 82915670785, 82786677796, 82656968430, 82526542874, 82395401310, 82263543918, 82130970871, 81997682337, 81863678478,
  81728959450, 81593525404, 81457376485, 81320512832, 81182934576, 81044641840, 80905634737, 80765913371, 80625477838, 80484328223,
  80342464598, 80199887029, 80056595566, 79912590250, 79767871107, 79622438153, 79476291387, 79329430798, 79181856361, 79033568032,
  78884565754, 78734849453, 78584419036, 78433274396, 78281415404, 78128841915, 77975553764, 77821550764, 77666832709, 77511399369,
  77355250492, 77198385803, 77040805002, 76882507763, 76723493734, 76563762536, 76403313760, 76242146968, 76080261692, 75917657433,
  75754333657, 75590289794, 75425525238, 75260039344, 75093831427, 74926900761, 74759246575, 74590868051, 74421764324, 74251934477,
  74081377539, 73910092482, 73738078216, 73565333589, 73391857377, 73217648284, 73042704936, 72867025874, 72690609546, 72513454301,
  72335558379, 72156919897, 71977536839, 71797407035, 71616528141, 71434897602, 71252517542, 71069390128, 70885517408, 70700901269,
  70515543643, 70329446426, 70142612197, 69955042174, 69766738184, 69577702016, 69387935423, 69197440117, 69006217779, 68814270047,
  68621598524, 68428204730, 68234090192, 68039256401, 67843704810, 67647436833, 67450453847, 67252757142, 67054348020, 66855227742,
  66655397535, 66454858583, 66253611983, 66051658843, 65849000232, 65645637180, 65441570677, 65236801674, 65031331081, 64825159769,
  64618288514, 64410718106, 64202449294, 63993482785, 63783819245, 63573459298, 63362404201, 63150655727, 62938214240, 62725080176,
  62511253812, 62296735380, 62081525185, 61865623367, 61649030023, 61431745932, 61213771090, 60995105445, 60775748897, 60555701298,
  60334962450, 60113532105, 59891410097, 59668596075, 59445089635, 59220890321, 58995997762, 58770411391, 58544130586, 58317154813,
  58089483334, 57861115795, 57632051484, 57402289478, 57171828792, 56940668376, 56708807116, 56476243990, 56242977750, 56009007076,
  55774330577, 55538946790, 55302854349, 55066051637, 54828536960, 54590308541, 54351364786, 54111703887, 53871323547, 53630221802,
  53388396496, 53145845205, 52902565722, 52658555396, 52413811867, 52168332222, 51922113732, 51675153470, 51427448369, 51178995264,
  50929790829, 50679831566, 50429113859, 50177633937, 49925387872, 49672371581, 49418580766, 49164011129, 48908657981, 48652516424,
  48395581339, 48137847373, 47879308918, 47619960105, 47359794774, 47098806463, 46836988381, 46574333470, 46310834173, 46046482517,
  45781270074, 45515187914, 45248226558, 44980375917, 44711625223, 44441962977, 44171376763, 43899853173, 43627377657, 43353934319,
  43079505672, 42804072275, 42527612282, 42250100786, 41971508088, 41692439742, 41412903670, 41132886493, 40852369226, 40571359812,
  40289855369, 40007946593, 39725459183, 39442473425, 39158986308, 38874994779, 38590495742, 38305486060, 38019962550, 37733921987,
  37447355195, 37160264762, 36872647319, 36584499450, 36295817686, 36006598509, 35716832157, 35426521202, 35135661962, 34844250713,
  34552283645, 34259750437, 33966653648, 33672989314, 33378753379, 33083941735, 32788550207, 32492574552, 32196010453, 31898846596,
  31601085455, 31302722491, 31003753085, 30704172537, 30403976066, 30103246578, 29802052450, 29500212346, 29197735877, 28894602764,
  28590807506, 28286359891, 27981238831, 27675438533, 27369048113, 27061966379, 26754187150, 26445704149, 26136510940, 25826600967,
  25515967552, 25204620993, 24892537128, 24579708835, 24266128798, 23951807572, 23636719476, 23320856721, 23004230014, 22686812419,
  22368653128, 22049705281, 21729940624, 21409350151, 21087924584, 20765654427, 20442550790, 20118582762, 19793740061, 19468012146,
  19141388138, 18813879348, 18485451761, 18156093522, 17825792442, 17494570263, 17162397835, 16829209775, 16495046631, 16159881931,
  15823678559, 15486462376, 15148173221, 14808846518, 14468407872, 14126878483, 13784229560, 13440440281, 13095494735, 12749368649,
  12402036546, 12053479527, 11703673960, 11352595345, 11000219957, 10646515485, 10291477893, 9935051850, 9577205527, 9217905365,
  8857115631, 8494798131, 8130913083, 7765416934, 7398264258, 7029405716, 6658799862, 6286374832, 5912068828, 5535814821,
  5157539289, 4777161543, 4394593157, 4009735570, 3622483222, 3232705019, 2840259995, 2444986048, 2046693592, 1645160106,
  1240113930, 831223285, 418067706, 0]

private def c169_out : List Nat :=
[0, 346675600, 692715264, 1038118711, 1382885659, 1727015827, 2070508936, 2413364706, 2755582858, 3097163115,
  3438105199, 3778408833, 4118073742, 4457099651, 4795486285, 5133233370, 5470340633, 5806807802, 6142634605, 6477820771,
  6812366030, 7146270112, 7479532749, 7812153672, 8144132613, 8475469306, 8806163484, 9136214882, 9465623236, 9794388281,
  10122509754, 10449987392, 10776820933, 11103010116, 11428554680, 11753454365, 12077708912, 12401318062, 12724281557, 13046599141,
  13368270556, 13689295547, 14009673859, 14329405237, 14648489427, 14966926177, 15284715234, 15601856346, 15918349262, 16234193732,
  16549389506, 16863936335, 17177833970, 17491082164, 17803680670, 18115629242, 18426927634, 18737575601, 19047572899, 19356919284,
  19665614513, 19973658344, 20281050536, 20587790847, 20893879037, 21199314867, 21504098098, 21808228491, 22111705809, 22414529815,
  22716700272, 23018216946, 23319079601, 23619288003, 23918841918, 24217741113, 24515985357, 24813574417, 25110508063, 25406786064,
  25702408191, 25997374214, 26291683906, 26585337038, 26878333384, 27170672718, 27462354813, 27753379445, 28043746390, 28333455423,
  28622506322, 28910898864, 29198632827, 29485707991, 29772124134, 30057881037, 30342978481, 30627416248, 30911194119, 31194311877,
  31476769306, 31758566190, 32039702313, 32320177461, 32599991419, 32879143975, 33157634916, 33435464029, 33712631103, 33989135928,
  34264978293, 34540157988, 34814674805, 35088528536, 35361718973, 35634245908, 35906109136, 36177308451, 36447843647, 36717714521,
  36986920868, 37255462485, 37523339170, 37790550720, 38057096934, 38322977612, 38588192553, 38852741558, 39116624428, 39379840965,
  39642390972, 39904274251, 40165490606, 40426039841, 40685921760, 40945136170, 41203682876, 41461561685, 41718772404, 41975314841,
  42231188805, 42486394104, 42740930548, 42994797948, 43247996114, 43500524858, 43752383992, 44003573328, 44254092679, 44503941860,
  44753120684, 45001628967, 45249466524, 45496633171, 45743128725, 45988953003, 46234105823, 46478587004, 46722396364, 46965533723,
  47207998901, 47449791719, 47690911997, 47931359558, 48171134224, 48410235818, 48648664164, 48886419085, 49123500406, 49359907952,
  49595641549, 49830701024, 50065086203, 50298796913, 50531832982, 50764194239, 50995880513, 51226891633, 51457227430, 51686887734,
  51915872376, 52144181188, 52371814003, 52598770653, 52825050971, 53050654792, 53275581950, 53499832280, 53723405617, 53946301798,
  54168520659, 54390062037, 54610925770, 54831111697, 55050619656, 55269449486, 55487601027, 55705074120, 55921868605, 56137984325,
  56353421120, 56568178834, 56782257310, 56995656391, 57208375921, 57420415745, 57631775708, 57842455656, 58052455436, 58261774894,
  58470413877, 58678372233, 58885649811, 59092246459, 59298162027, 59503396365, 59707949324, 59911820755, 60115010509, 60317518438,
  60519344395, 60720488233, 60920949806, 61120728968, 61319825574, 61518239479, 61715970539, 61913018611, 62109383551, 62305065216,
  62500063464, 62694378154, 62888009145, 63080956296, 63273219467, 63464798519, 63655693312, 63845903708, 64035429569, 64224270757,
  64412427136, 64599898569, 64786684920, 64972786053, 65158201833, 65342932126, 65526976798, 65710335715, 65893008745, 66074995754,
  66256296610, 66436911182, 66616839339, 66796080949, 66974635883, 67152504010, 67329685202, 67506179329, 67681986262, 67857105874,
  68031538037, 68205282623, 68378339506, 68550708559, 68722389656, 68893382671, 69063687479, 69233303955, 69402231975, 69570471414,
  69738022148, 69904884054, 70071057009, 70236540889, 70401335573, 70565440938, 70728856863, 70891583227, 71053619908, 71214966786,
  71375623741, 71535590652, 71694867400, 71853453866, 72011349931, 72168555477, 72325070386, 72480894539, 72636027820, 72790470111,
  72944221296, 73097281259, 73249649884, 73401327055, 73552312658, 73702606577, 73852208698, 74001118908, 74149337093, 74296863140,
  74443696936, 74589838369, 74735287327, 74880043698, 75024107372, 75167478238, 75310156186, 75452141106, 75593432889, 75734031426,
  75873936609, 76013148330, 76151666481, 76289490956, 76426621648, 76563058450, 76698801258, 76833849966, 76968204469, 77101864663,
  77234830445, 77367101711, 77498678359, 77629560286, 77759747391, 77889239573, 78018036730, 78146138763, 78273545572, 78400257057,
  78526273120, 78651593663, 78776218587, 78900147796, 79023381193, 79145918682, 79267760166, 79388905551, 79509354742, 79629107645,
  79748164166, 79866524212, 79984187690, 80101154507, 80217424572, 80332997794, 80447874082, 80562053345, 80675535494, 80788320439,
  80900408091, 81011798361, 81122491161, 81232486404, 81341784003, 81450383870, 81558285919, 81665490064, 81771996220, 81877804301,
  81982914222, 82087325898, 82191039246, 82294054181, 82396370620, 82497988479, 82598907676, 82699128127, 82798649750, 82897472463,
  82995596183, 83093020829, 83189746318, 83285772569, 83381099501, 83475727032, 83569655081, 83662883566, 83755412406, 83847241519,
  83938370824, 84028800240, 84118529685, 84207559077, 84295888334, 84383517373, 84470446112, 84556674469, 84642202359, 84727029699,
  84811156405, 84894582392, 84977307575, 85059331868, 85140655185, 85221277441, 85301198549, 85380418423, 85458936977, 85536754125,
  85613869780, 85690283856, 85765996268, 85841006929, 85915315754, 85988922658, 86061827556, 86134030363, 86205530995, 86276329368,
  86346425400, 86415819007, 86484510107, 86552498619, 86619784461, 86686367553, 86752247816, 86817425170, 86881899537, 86945670840,
  87008739001, 87071103945, 87132765596, 87193723880, 87253978723, 87313530052, 87372377796, 87430521883, 87487962243, 87544698807,
  87600731507, 87656060275, 87710685045, 87764605752, 87817822331, 87870334718, 87922142851, 87973246668, 88023646109, 88073341114,
  88122331625, 88170617584, 88218198934, 88265075620, 88311247586, 88356714779, 88401477146, 88445534635, 88488887194, 88531534774,
  88573477324, 88614714797, 88655247144, 88695074318, 88734196273, 88772612964, 88810324345, 88847330373, 88883631003, 88919226193,
  88954115901, 88988300085, 89021778704, 89054551717, 89086619084, 89117980765, 89148636721, 89178586913, 89207831301, 89236369847,
  89264202513, 89291329260, 89317750051, 89343464847, 89368473609, 89392776300, 89416372881, 89439263314, 89461447560, 89482925579,
  89503697332, 89523762779, 89543121879, 89561774591, 89579720874, 89596960684, 89613493978, 89629320711, 89644440838, 89658854312,
  89672561086, 89685561110, 89697854333, 89709440703, 89720320166, 89730492667, 89739958148, 89748716549, 89756767808, 89764111862,
  89770748644, 89776678084, 89781900111, 89786414650, 89790221622, 89793320946, 89795712538, 89797396308, 89798372164, 89798640009,
  89798199741, 89797051255, 89795194439, 89792629176, 89789355343, 89785372812, 89780681448, 89775281108, 89769171641, 89762352888,
  89754824704, 89746586958, 89737639535, 89727982332, 89717615258, 89706538235, 89694751195, 89682254083, 89669046855, 89655129477,
  89640501927, 89625164192, 89609116272, 89592358176, 89574889922, 89556711540, 89537823068, 89518224554, 89497916056, 89476897640,
  89455169382, 89432731365, 89409583682, 89385726434, 89361159732, 89335883695, 89309898448, 89283204125, 89255800868, 89227688825,
  89198868151, 89169339009, 89139101568, 89108156004, 89076502499, 89044141241, 89011072425, 88977296250, 88942812924, 88907622657,
  88871725668, 88835122179, 88797812418, 88759796618, 88721075015, 88681647854, 88641515381, 88600677847, 88559135507, 88516888619,
  88473937446, 88430282254, 88385923313, 88340860896, 88295095279, 88248626742, 88201455566, 88153582035, 88105006437, 88055729062,
  88005750201, 87955070147, 87903689196, 87851607645, 87798825793, 87745343939, 87691162385, 87636281433, 87580701385, 87524422546,
  87467445219, 87409769710, 87351396323, 87292325364, 87232557136, 87172091945, 87110930094, 87049071886, 86986517624, 86923267613,
  86859322162, 86794681578, 86729346167, 86663316232, 86596592074, 86529173992, 86461062281, 86392257235, 86322759147, 86252568306,
  86181684999, 86110109508, 86037842111, 85964883082, 85891232691, 85816891204, 85741858882, 85666135981, 85589722752, 85512619440,
  85434826287, 85356343527, 85277171389, 85197310096, 85116759867, 85035520914, 84953593442, 84870977650, 84787673728, 84703681859,
  84619002219, 84533634975, 84447580285, 84360838300, 84273409160, 84185292998, 84096489936, 84007000087, 83916823553, 83825960426,
  83734410789, 83642174712, 83549252254, 83455643461, 83361348368, 83266366998, 83170699358, 83074345445, 82977305240, 82879578710,
  82781165808, 82682066470, 82582280618, 82481808157, 82380648974, 82278802939, 82176269905, 82073049704, 81969142150, 81864547037,
  81759264138, 81653293204, 81546633964, 81439286122, 81331249359, 81222523329, 81113107660, 81003001952, 80892205776, 80780718671,
  80668540147, 80555669678, 80442106703, 80327850624, 80212900802, 80097256559, 79980917170, 79863881863, 79746149816, 79627720153,
  79508591938, 79388764172, 79268235786, 79147005635, 79025072487, 78902435016, 78779091786, 78655041226, 78530285217, 78404825982,
  78278665893, 78151806749, 78024250326, 77895998356, 77767052574, 77637414693, 77507086405, 77376069382, 77244365248, 77111975631,
  76978902139, 76845146359, 76710709855, 76575594145, 76439800698, 76303331015, 76166186632, 76028368953, 75889879333, 75750719217,
  75610890001, 75470393087, 75329229999, 75187402038, 75044910456, 74901756512, 74757941502, 74613466642, 74468333126, 74322542127,
  74176094796, 74028992263, 73881235665, 73732826118, 73583764685, 73434052408, 73283690337, 73132679501, 72981020970, 72828715726,
  72675764636, 72522168607, 72367928524, 72213045803, 72057520821, 71901354428, 71744547450, 71587100690, 71429014929, 71270290925,
  71110929411, 70950931099, 70790296640, 70629026697, 70467121910, 70304582895, 70141410243, 69977604521, 69813166235, 69648095903,
  69482394019, 69316061050, 69149097440, 68981503567, 68813279824, 68644426577, 68474944166, 68304832905, 68134093081, 67962724954,
  67790728758, 67618104657, 67444852830, 67270973427, 67096466571, 66921332356, 66745570846, 66569182596, 66392168563, 66214528624,
  66036262714, 65857370649, 65677852212, 65497707247, 65316935474, 65135536579, 64953510777, 64770857684, 64587576882, 64403667917,
  64219130301, 64033963508, 63848166978, 63661740213, 63474682577, 63286993393, 63098671947, 62909717591, 62720129529, 62529906922,
  62339049001, 62147554841, 61955423815, 61762655021, 61569247395, 61375199827, 61180511158, 60985180179, 60789205755, 60592586574,
  60395321271, 60197408427, 59998846566, 59799634288, 59599770001, 59399252050, 59198078720, 58996248433, 58793759448, 58590609648,
  58386797167, 58182319995, 57977175913, 57771362869, 57564878466, 57357720531, 57149886463, 56941373802, 56732179933, 56522302132,
  56311737597, 56100483399, 55888536475, 55675893668, 55462551700, 55248507167, 55033756545, 54818296138, 54602122249, 54385230875,
  54167617847, 53949278823, 53730209274, 53510404472, 53289859480, 53068569132, 52846528025, 52623730493, 52400170659, 52175842255,
  51950738682, 51724852984, 51498177808, 51270705368, 51042427397, 50813335093, 50583419079, 50352669255, 50121074743, 49888623766,
  49655303488, 49421099824, 49185997153, 48949977961, 48713022308, 48475106161, 48236800473, 47998165083, 47759227237, 47519892513,
  47280159109, 47040020937, 46799480421, 46558535702, 46317184899, 46075426113, 45833253036, 45590668118, 45347669400, 45104254899,
  44860422614, 44616166000, 44371478427, 44126366937, 43880838657, 43634872976, 43388463035, 43141625381, 42894353123, 42646648800,
  42398534101, 42149973251, 41900959106, 41651494158, 41401585834, 41151221929, 40900400013, 40649117618, 40397372266, 40145161437,
  39892487686, 39639348463, 39385736015, 39131647686, 38877086064, 38622048460, 38366542795, 38110555686, 37854068147, 37597088116,
  37339612710, 37081732621, 36823273546, 36564315769, 36304856274, 36044892006, 35784419866, 35523436713, 35261939362, 34999924584,
  34737383200, 34474317795, 34210724997, 33946601385, 33681943488, 33416747784, 33151004506, 32884716223, 32617879251, 32350489859,
  32082544236, 31814032055, 31544955872, 31275311719, 31005095535, 30734303208, 30462930559, 30190973339, 29918427228, 29645280907,
  29371536844, 29097190496, 28822237239, 28546672368, 28270491096, 27993776324, 27716596425, 27438770054, 27160306819, 26881186434,
  26601403393, 26320967477, 26039857592, 25758067938, 25475687625, 25192615454, 24908845237, 24624370691, 24339185371, 24053282714,
  23766656034, 23479315622, 23191237307, 22902413958, 22612838251, 22322520732, 22031435712, 21739575391, 21446950468, 21153533994,
  20859375153, 20564427075, 20268661493, 19972069390, 19674641477, 19376368246, 19077260794, 18777288197, 18476440160, 18174706128,
  17872075206, 17568558691, 17264122554, 16958754922, 16652443589, 16345210280, 16037025826, 15727824826, 15417647808, 15106468279,
  14794249102, 14481016114, 14166709131, 13851363551, 13534904954, 13217354513, 12898683407, 12578870782, 12257900697, 11935748844,
  11612389710, 11287804359, 10961969116, 10634859439, 10306451556, 9976713107, 9645640003, 9313176856, 8979291777, 8643951140,
  8307119141, 7968757506, 7628826371, 7287282088, 6944079129, 6599168043, 6252507257, 5904024767, 5553658617, 5201341599,
  4846999987, 4490552855, 4131911502, 3770977041, 3407643521, 3041779371, 2673243028, 2301871622, 1927474545, 1549827843,
  1168657708, 783628779, 394313428, 0]

private def c170_m0 : List Nat :=
[0, 312470722, 624337441, 935600099, 1246258640, 1556313006, 1865763140, 2174608986, 2482850487, 2790487587,
  3097520229, 3403948358, 3709771917, 4014990850, 4319605102, 4623614617, 4927019340, 5229819215, 5532014187, 5833604201,
  6134589202, 6434969135, 6734743946, 7033913580, 7332477983, 7630437101, 7927790880, 8224539265, 8520682203, 8816219640,
  9111151523, 9405477798, 9699198412, 9992313312, 10284822445, 10576725758, 10868023198, 11158714713, 11448800250, 11738279757,
  12027153182, 12315420473, 12603081578, 12890136445, 13176585023, 13462427260, 13747663105, 14032292506, 14316315413, 14599731775,
  14882541540, 15164744659, 15446341080, 15727330753, 16007713629, 16287489657, 16566658787, 16845220969, 17123176153, 17400524290,
  17677265331, 17953399226, 18228925927, 18503845384, 18778157549, 19051862373, 19324959807, 19597449803, 19869332313, 20140607289,
  20411274682, 20681334445, 20950786531, 21219630892, 21487867480, 21755496249, 22022517151, 22288930139, 22554735167, 22819932188,
  23084521156, 23348502025, 23611874748, 23874639280, 24136795574, 24398343586, 24659283269, 24919614579, 25179337470, 25438451897,
  25696957815, 25954855180, 26212143948, 26468824074, 26724895513, 26980358222, 27235212157, 27489457275, 27743093532, 27996120885,
  28248539290, 28500348705, 28751549087, 29002140393, 29252122581, 29501495609, 29750259435, 29998414016, 30245959311, 30492895279,
  30739221878, 30984939068, 31230046807, 31474545054, 31718433769, 31961712912, 32204382442, 32446442320, 32687892505, 32928732958,
  33168963640, 33408584511, 33647595532, 33885996664, 34123787869, 34360969109, 34597540345, 34833501539, 35068852653, 35303593649,
  35537724490, 35771245139, 36004155559, 36236455712, 36468145563, 36699225074, 36929694210, 37159552934, 37388801211, 37617439005,
  37845466280, 38072883001, 38299689133, 38525884642, 38751469492, 38976443649, 39200807079, 39424559748, 39647701622, 39870232667,
  40092152850, 40313462138, 40534160497, 40754247895, 40973724299, 41192589676, 41410843994, 41628487221, 41845519325, 42061940275,
  42277750039, 42492948585, 42707535882, 42921511900, 43134876607, 43347629973, 43559771967, 43771302559, 43982221719, 44192529417,
  44402225623, 44611310307, 44819783440, 45027644992, 45234894934, 45441533237, 45647559873, 45852974812, 46057778026, 46261969486,
  46465549163, 46668517030, 46870873058, 47072617219, 47273749485, 47474269828, 47674178220, 47873474634, 48072159042, 48270231416,
  48467691729, 48664539954, 48860776063, 49056400030, 49251411827, 49445811428, 49639598805, 49832773932, 50025336782, 50217287329,
  50408625546, 50599351407, 50789464886, 50978965957, 51167854593, 51356130769, 51543794459, 51730845637, 51917284277, 52103110354,
  52288323843, 52472924719, 52656912956, 52840288530, 53023051415, 53205201588, 53386739023, 53567663696, 53747975583, 53927674660,
  54106760903, 54285234288, 54463094792, 54640342391, 54816977062, 54992998782, 55168407528, 55343203277, 55517386007, 55690955695,
  55863912320, 56036255859, 56207986291, 56379103594, 56549607746, 56719498727, 56888776516, 57057441092, 57225492435, 57392930525,
  57559755341, 57725966864, 57891565075, 58056549954, 58220921482, 58384679641, 58547824412, 58710355777, 58872273718, 59033578217,
  59194269257, 59354346821, 59513810892, 59672661453, 59830898489, 59988521983, 60145531920, 60301928284, 60457711060, 60612880233,
  60767435789, 60921377714, 61074705993, 61227420614, 61379521562, 61531008825, 61681882391, 61832142246, 61981788379, 62130820778,
  62279239432, 62427044330, 62574235461, 62720812814, 62866776380, 63012126148, 63156862110, 63300984256, 63444492577, 63587387064,
  63729667710, 63871334506, 64012387445, 64152826520, 64292651724, 64431863050, 64570460492, 64708444043, 64845813698, 64982569452,
  65118711299, 65254239235, 65389153255, 65523453354, 65657139529, 65790211776, 65922670092, 66054514473, 66185744916, 66316361419,
  66446363979, 66575752594, 66704527262, 66832687981, 66960234750, 67087167568, 67213486433, 67339191344, 67464282301, 67588759303,
  67712622349, 67835871440, 67958506575, 68080527754, 68201934977, 68322728244, 68442907556, 68562472913, 68681424316, 68799761765,
  68917485261, 69034594804, 69151090394, 69266972033, 69382239720, 69496893456, 69610933242, 69724359078, 69837170964, 69949368900,
  70060952886, 70171922922, 70282279007, 70392021141, 70501149322, 70609663550, 70717563823, 70824850139, 70931522496, 71037580891,
  71143025321, 71247855783, 71352072273, 71455674786, 71558663317, 71661037860, 71762798409, 71863944956, 71964477494, 72064396014,
  72163700507, 72262390964, 72360467374, 72457929728, 72554778015, 72651012224, 72746632343, 72841638362, 72936030269, 73029808053,
  73122971702, 73215521205, 73307456550, 73398777726, 73489484722, 73579577527, 73669056129, 73757920519, 73846170685, 73933806618,
  74020828308, 74107235746, 74193028922, 74278207829, 74362772458, 74446722801, 74530058851, 74612780602, 74694888048, 74776381184,
  74857260005, 74937524506, 75017174684, 75096210536, 75174632061, 75252439256, 75329632121, 75406210656, 75482174862, 75557524740,
  75632260292, 75706381522, 75779888433, 75852781031, 75925059320, 75996723307, 76067772999, 76138208405, 76208029533, 76277236393,
  76345828995, 76413807351, 76481171474, 76547921376, 76614057072, 76679578577, 76744485906, 76808779077, 76872458106, 76935523013,
  76997973816, 77059810536, 77121033194, 77181641812, 77241636412, 77301017018, 77359783655, 77417936347, 77475475121, 77532400003,
  77588711022, 77644408205, 77699491582, 77753961182, 77807817037, 77861059177, 77913687635, 77965702444, 78017103637, 78067891248,
  78118065312, 78167625865, 78216572942, 78264906581, 78312626819, 78359733693, 78406227243, 78452107507, 78497374525, 78542028337,
  78586068983, 78629496504, 78672310941, 78714512336, 78756100730, 78797076166, 78837438686, 78877188332, 78916325148, 78954849176,
  78992760459, 79030059040, 79066744962, 79102818268, 79138279001, 79173127204, 79207362920, 79240986191, 79273997059, 79306395566,
  79338181754, 79369355664, 79399917336, 79429866811, 79459204129, 79487929329, 79516042449, 79543543526, 79570432598, 79596709701,
  79622374870, 79647428139, 79671869541, 79695699108, 79718916871, 79741522859, 79763517101, 79784899624, 79805670453, 79825829612,
  79845377123, 79864313007, 79882637282, 79900349965, 79917451070, 79933940610, 79949818596, 79965085036, 79979739935, 79993783297,
  80007215122, 80020035408, 80032244150, 80043841340, 80054826967, 80065201016, 80074963470, 80084114307, 80092653502, 80100581026,
  80107896846, 80114600925, 80120693220, 80126173686, 80131042271, 80135298919, 80138943568, 80141976151, 80144396594, 80146204818,
  80147400737, 80147984259, 80147955283, 80147313701, 80146059397, 80144192246, 80141712113, 80138618873, 80134912410, 80130592619,
  80125659407, 80120112690, 80113952392, 80107178445, 80099790789, 80091789372, 80083174151, 80073945089, 80064102158, 80053645335,
  80042574606, 80030889964, 80018591408, 80005678945, 79992152586, 79978012350, 79963258262, 79947890354, 79931908662, 79915313228,
  79898104101, 79880281335, 79861844991, 79842795134, 79823131834, 79802855166, 79781965210, 79760462051, 79738345778, 79715616484,
  79692274267, 79668319227, 79643751470, 79618571106, 79592778246, 79566373007, 79539355509, 79511725874, 79483484229, 79454630703,
  79425165427, 79395088537, 79364400169, 79333100465, 79301189567, 79268667619, 79235534767, 79201791160, 79167436947, 79132472280,
  79096897312, 79060712197, 79023917091, 78986512151, 78948497535, 78909873401, 78870639909, 78830797219, 78790345491, 78749284886,
  78707615564, 78665337687, 78622451415, 78578956908, 78534854327, 78490143831, 78444825579, 78398899729, 78352366438, 78305225863,
  78257478158, 78209123477, 78160161971, 78110593791, 78060419086, 78009638002, 77958250683, 77906257275, 77853657927, 77800452783,
  77746641987, 77692225677, 77637203989, 77581577056, 77525345005, 77468507961, 77411066048, 77353019384, 77294368083, 77235112255,
  77175252004, 77114787430, 77053718627, 76992045684, 76929768684, 76866887705, 76803402818, 76739314090, 76674621580, 76609325341,
  76543425419, 76476921855, 76409814682, 76342103929, 76273789615, 76204871752, 76135350343, 76065225384, 75994496863, 75923164758,
  75851229038, 75778689663, 75705546583, 75631799740, 75557449064, 75482494475, 75406935883, 75330773188, 75254006278, 75176635029,
  75098659306, 75020078960, 74940893830, 74861103743, 74780708512, 74699707936, 74618101799, 74535889871, 74453071908, 74369647648,
  74285616815, 74200979116, 74115734239, 74029881857, 73943421622, 73856353169, 73768676112, 73680390045, 73591494543, 73501989156,
  73411873414, 73321146822, 73229808861, 73137858985, 73045296622, 72952121173, 72858332008, 72763928469, 72668909864, 72573275468,
  72477024522, 72380156228, 72282669750, 72184564209, 72085838683, 71986492202, 71886523747, 71785932244, 71684716561, 71582875502,
  71480407804, 71377312125, 71273587042, 71169231034, 71064242473, 70958619599, 70852363861, 70745476691, 70637959864, 70529815305,
  70421044371, 70311648402, 70201628694, 70090986549, 69979723251, 69867840064, 69755338236, 69642218968, 69528483470, 69414132932,
  69299168527, 69183591408, 69067402683, 68950603415, 68833194702, 68715177677, 68596553345, 68477322665, 68357486688, 68237046419,
  68116002870, 67994357176, 67872110255, 67749262977, 67625816221, 67501770906, 67377127873, 67251887944, 67126051921, 66999620587,
  66872594706, 66744975052, 66616762380, 66487957395, 66358560782, 66228573236, 66097995434, 65966828095, 65835071854, 65702727232,
  65569794793, 65436275081, 65302169170, 65167477102, 65032199392, 64896336533, 64759888998, 64622857239, 64485241686, 64347042749,
  64208260816, 64068896219, 63928949303, 63788420390, 63647309782, 63505617758, 63363344574, 63220490428, 63077055531, 62933040072,
  62788444216, 62643268106, 62497511822, 62351175459, 62204259089, 62056762758, 61908686489, 61760030279, 61610794102, 61460977905,
  61310581569, 61159604990, 61008048039, 60855910560, 60703192370, 60549893259, 60396013506, 60241553790, 60086513720, 59930892964,
  59774691072, 59617907565, 59460542023, 59302593906, 59144062641, 58984948185, 58825249898, 58664967109, 58504099113, 58342645171,
  58180604510, 58017976322, 57854759865, 57690954259, 57526558587, 57361571894, 57195993294, 57029821753, 56863056199, 56695695628,
  56527738884, 56359185107, 56190033167, 56020281773, 55849929589, 55678975234, 55507417276, 55335254360, 55162484954, 54989107477,
  54815120294, 54640521716, 54465310129, 54289483730, 54113040656, 53935978984, 53758296929, 53579992545, 53401063513, 53221507767,
  53041323096, 52860507083, 52679057479, 52496971694, 52314247360, 52130881686, 51946872023, 51762215566, 51576909405, 51390950553,
  51204335899, 51017062198, 50829126114, 50640524190, 50451252847, 50261308387, 50070686941, 49879384642, 49687397317, 49494720632,
  49301350079, 49107280968, 48912508410, 48717027310, 48520832348, 48323917965, 48126278346, 47927907464, 47728798905, 47528945928,
  47328341436, 47126977940, 46924847520, 46721941780, 46518251792, 46313768056, 46108480356, 45902377703, 45695448213, 45487678952,
  45279055744, 45069562887, 44859182797, 44647895479, 44435676869, 44223070458, 44010074506, 43796748852, 43583120742, 43369095755,
  43154672088, 42939843652, 42724612872, 42508977889, 42292936823, 42076487773, 41859624432, 41642349251, 41424660269, 41206555505,
  40988032957, 40769086079, 40549708242, 40329906488, 40109687944, 39889031999, 39667931794, 39446403876, 39224441354, 39002046767,
  38779241805, 38555990691, 38332286282, 38108131070, 37883532482, 37658478313, 37432966133, 37206993474, 36980557858, 36753656765,
  36526292750, 36298463263, 36070160551, 35841381958, 35612130072, 35382402205, 35152206276, 34921528904, 34690351101, 34458680807,
  34226515137, 33993944785, 33760795447, 33527147406, 33292997647, 33058343115, 32823180711, 32587507294, 32351319679, 32114614637,
  31877382990, 31639627321, 31401344259, 31162530383, 30923182223, 30683296255, 30442862714, 30201884168, 29960356932, 29718277277,
  29475641390, 29232438946, 28988672500, 28744338083, 28499431636, 28253949046, 28007886133, 27761238649, 27514002274, 27266165689,
  27017731362, 26768694750, 26519051229, 26268796094, 26017924558, 25766519523, 25514649360, 25262132726, 25008979227, 24755168578,
  24500695274, 24245569095, 23989768947, 23733289029, 23476218453, 23218456018, 22959995537, 22700830727, 22440955143, 22180362222,
  21919045279, 21657014603, 21394246024, 21130732412, 20866466442, 20601458659, 20335683375, 20069132790, 19801817603, 19533710866,
  19264861761, 18995223419, 18724767573, 18453485207, 18181367031, 17908403536, 17634605820, 17359942959, 17084404658, 16807980362,
  16530659177, 16252452399, 15973325998, 15693268102, 15412266505, 15130342932, 14847468215, 14563576951, 14278709670, 13992839877,
  13705930436, 13418007184, 13129009937, 12838974094, 12547825233, 12255584528, 11962223158, 11667720270, 11372059922, 11075217806,
  10777168408, 10477892794, 10177367288, 9875567347, 9572469200, 9268040488, 8962277120, 8655123710, 8346548367, 8036517467,
  7724995204, 7411943306, 7097321908, 6781087362, 6463194139, 6143592789, 5822241739, 5499068985, 5174012571, 4847005289,
  4517973413, 4186836017, 3853504400, 3517879676, 3179855893, 2839301479, 2496074873, 2150013204, 1800925863, 1448588898,
  1092728499, 733009306, 369003691, 0]

private def c170_out : List Nat :=
[0, 309618831, 618636761, 927053757, 1234869785, 1542084813, 1848698808, 2154711737, 2460123568, 2764934268,
  3069143804, 3372752144, 3675759256, 3978165108, 4279969667, 4581172902, 4881774780, 5181775269, 5481174338, 5779971955,
  6078168088, 6375762706, 6672755777, 6969147269, 7264937152, 7560125394, 7854711963, 8148696829, 8442079961, 8734861327,
  9027040897, 9318618640, 9609594525, 9899968522, 10189740600, 10478910728, 10767478876, 11055445014, 11342809111, 11629571137,
  11915731062, 12201288856, 12486244489, 12770597932, 13054349154, 13337498125, 13620044816, 13901989197, 14183331239, 14464070912,
  14744208187, 15023743035, 15302675426, 15581005331, 15858732722, 16135857569, 16412379843, 16688299515, 16963616557, 17238330940,
  17512442635, 17785951614, 18058857848, 18331161309, 18602861969, 18873959799, 19144454771, 19414346858, 19683636031, 19952322262,
  20220405524, 20487885789, 20754763029, 21021037216, 21286708324, 21551776324, 21816241190, 22080102894, 22343361409, 22606016708,
  22868068764, 23129517550, 23390363040, 23650605207, 23910244024, 24169279464, 24427711502, 24685540111, 24942765264, 25199386936,
  25455405101, 25710819732, 25965630804, 26219838291, 26473442167, 26726442407, 26978838986, 27230631878, 27481821058, 27732406500,
  27982388180, 28231766073, 28480540154, 28728710398, 28976276781, 29223239278, 29469597865, 29715352518, 29960503212, 30205049924,
  30448992629, 30692331304, 30935065925, 31177196468, 31418722910, 31659645228, 31899963398, 32139677397, 32378787203, 32617292792,
  32855194142, 33092491230, 33329184033, 33565272530, 33800756698, 34035636514, 34269911957, 34503583005, 34736649636, 34969111829,
  35200969562, 35432222814, 35662871563, 35892915789, 36122355470, 36351190585, 36579421114, 36807047036, 37034068331, 37260484978,
  37486296957, 37711504249, 37936106833, 38160104689, 38383497797, 38606286138, 38828469693, 39050048442, 39271022366, 39491391446,
  39711155663, 39930314998, 40148869432, 40366818947, 40584163524, 40800903145, 41017037792, 41232567447, 41447492091, 41661811707,
  41875526277, 42088635783, 42301140208, 42513039534, 42724333744, 42935022820, 43145106746, 43354585504, 43563459077, 43771727449,
  43979390603, 44186448522, 44392901189, 44598748588, 44803990702, 45008627515, 45212659010, 45416085172, 45618905983, 45821121428,
  46022731491, 46223736155, 46424135405, 46623929224, 46823117596, 47021700505, 47219677936, 47417049872, 47613816298, 47809977197,
  48005532554, 48200482353, 48394826578, 48588565213, 48781698242, 48974225650, 49166147421, 49357463539, 49548173988, 49738278753,
  49927777818, 50116671168, 50304958787, 50492640659, 50679716769, 50866187101, 51052051640, 51237310370, 51421963276, 51606010343,
  51789451555, 51972286897, 52154516354, 52336139911, 52517157553, 52697569264, 52877375030, 53056574836, 53235168667, 53413156508,
  53590538345, 53767314163, 53943483947, 54119047684, 54294005359, 54468356957, 54642102465, 54815241869, 54987775155, 55159702309,
  55331023317, 55501738166, 55671846843, 55841349334, 56010245626, 56178535706, 56346219562, 56513297181, 56679768550, 56845633657,
  57010892489, 57175545035, 57339591283, 57503031221, 57665864837, 57828092120, 57989713059, 58150727643, 58311135862, 58470937704,
  58630133159, 58788722217, 58946704868, 59104081103, 59260850911, 59417014283, 59572571210, 59727521683, 59881865694, 60035603234,
  60188734294, 60341258867, 60493176944, 60644488518, 60795193582, 60945292129, 61094784151, 61243669642, 61391948596, 61539621006,
  61686686866, 61833146171, 61978998915, 62124245093, 62268884700, 62412917732, 62556344183, 62699164050, 62841377329, 62982984015,
  63123984106, 63264377598, 63404164488, 63543344773, 63681918450, 63819885517, 63957245973, 64093999815, 64230147041, 64365687650,
  64500621641, 64634949013, 64768669765, 64901783897, 65034291408, 65166192298, 65297486567, 65428174215, 65558255243, 65687729651,
  65816597440, 65944858611, 66072513165, 66199561103, 66326002426, 66451837136, 66577065235, 66701686724, 66825701605, 66949109880,
  67071911551, 67194106620, 67315695089, 67436676960, 67557052236, 67676820919, 67795983011, 67914538515, 68032487433, 68149829767,
  68266565519, 68382694692, 68498217288, 68613133309, 68727442756, 68841145632, 68954241938, 69066731676, 69178614847, 69289891452,
  69400561492, 69510624968, 69620081880, 69728932228, 69837176012, 69944813232, 70051843886, 70158267973, 70264085492, 70369296440,
  70473900814, 70577898612, 70681289829, 70784074461, 70886252502, 70987823947, 71088788790, 71189147023, 71288898637, 71388043625,
  71486581976, 71584513681, 71681838729, 71778557109, 71874668810, 71970173821, 72065072130, 72159363724, 72253048591, 72346126719,
  72438598095, 72530462706, 72621720540, 72712371584, 72802415826, 72891853253, 72980683852, 73068907612, 73156524520, 73243534565,
  73329937735, 73415734019, 73500923405, 73585505884, 73669481445, 73752850078, 73835611775, 73917766526, 73999314323, 74080255158,
  74160589024, 74240315914, 74319435822, 74397948742, 74475854670, 74553153601, 74629845531, 74705930457, 74781408377, 74856279290,
  74930543194, 75004200089, 75077249976, 75149692856, 75221528731, 75292757603, 75363379477, 75433394356, 75502802246, 75571603152,
  75639797081, 75707384041, 75774364040, 75840737087, 75906503192, 75971662365, 76036214618, 76100159964, 76163498415, 76226229985,
  76288354689, 76349872542, 76410783561, 76471087763, 76530785165, 76589875786, 76648359646, 76706236765, 76763507163, 76820170862,
  76876227884, 76931678253, 76986521992, 77040759125, 77094389678, 77147413676, 77199831146, 77251642115, 77302846610, 77353444660,
  77403436293, 77452821539, 77501600428, 77549772991, 77597339259, 77644299264, 77690653037, 77736400612, 77781542021, 77826077298,
  77870006476, 77913329590, 77956046674, 77998157764, 78039662894, 78080562099, 78120855415, 78160542877, 78199624521, 78238100383,
  78275970498, 78313234903, 78349893633, 78385946723, 78421394209, 78456236127, 78490472512, 78524103398, 78557128821, 78589548814,
  78621363411, 78652572646, 78683176552, 78713175161, 78742568505, 78771356615, 78799539521, 78827117253, 78854089839, 78880457308,
  78906219686, 78931376999, 78955929272, 78979876529, 79003218792, 79025956082, 79048088419, 79069615821, 79090538304, 79110855884,
  79130568575, 79149676388, 79168179333, 79186077417, 79203370647, 79220059026, 79236142555, 79251621234, 79266495059, 79280764024,
  79294428121, 79307487338, 79319941661, 79331791073, 79343035553, 79353675077, 79363709618, 79373139145, 79381963624, 79390183016,
  79397797278, 79404806363, 79411210220, 79417008792, 79422202019, 79426789834, 79430772166, 79434148938, 79436920066, 79439085461,
  79440645027, 79441598662, 79441946255, 79441687688, 79440822835, 79439351560, 79437273719, 79434589176, 79431297805, 79427399490,
  79422894128, 79417781623, 79412061889, 79405734847, 79398800427, 79391258566, 79383109208, 79374352307, 79364987821, 79355015718,
  79344435972, 79333248564, 79321453481, 79309050718, 79296040275, 79282422159, 79268196384, 79253362968, 79237921936, 79221873318,
  79205217150, 79187953474, 79170082338, 79151603796, 79132517904, 79112824726, 79092524329, 79071616784, 79050102168, 79027980561,
  79005252048, 78981916717, 78957974661, 78933425975, 78908270759, 78882509116, 78856141152, 78829166977, 78801586704, 78773400449,
  78744608330, 78715210468, 78685206986, 78654598014, 78623383679, 78591564112, 78559139445, 78526109813, 78492475352, 78458236200,
  78423392495, 78387944379, 78351891993, 78315235481, 78277974986, 78240110652, 78201642625, 78162571051, 78122896077, 78082617848,
  78041736512, 78000252215, 77958165103, 77915475323, 77872183021, 77828288341, 77783791429, 77738692428, 77692991481, 77646688729,
  77599784313, 77552278373, 77504171045, 77455462466, 77406152769, 77356242087, 77305730550, 77254618288, 77202905436, 77150592124,
  77097678480, 77044164629, 76990050692, 76935336786, 76880023025, 76824109519, 76767596376, 76710483701, 76652771593, 76594460147,
  76535549453, 76476039596, 76415930655, 76355222704, 76293915812, 76232010042, 76169505451, 76106402090, 76042700004, 75978399232,
  75913499805, 75848001748, 75781905081, 75715209816, 75647915959, 75580023507, 75511532449, 75442442766, 75372754430, 75302467405,
  75231581645, 75160097096, 75088013693, 75015331363, 74942050022, 74868169575, 74793689918, 74718610935, 74642932500, 74566654474,
  74489776707, 74412299037, 74334221287, 74255543270, 74176264783, 74096385612, 74015905526, 73934824281, 73853141617, 73770857258,
  73687970914, 73604482277, 73520391021, 73435696803, 73350399262, 73264498018, 73177992671, 73090882800, 73003167965, 72914847703,
  72825921528, 72736388932, 72646249380, 72555502313, 72464147145, 72372183261, 72279610019, 72186426744, 72092632731, 71998227242,
  71903209502, 71807578699, 71711333983, 71614474461, 71516999197, 71418907207, 71320197457, 71220868859, 71120920267, 71020350472,
  70919158195, 70817342082, 70714900695, 70611832499, 70508135852, 70403808980, 70298853309, 70193270246, 70087061542, 69980229099,
  69872774251, 69764698314, 69656002560, 69546688269, 69436756701, 69326209099, 69215046686, 69103270643, 68990882156, 68877882393,
  68764272505, 68650053623, 68535226833, 68419793176, 68303753728, 68187109601, 68069861779, 67952011200, 67833558894, 67714505844,
  67594853041, 67474601600, 67353752418, 67232306345, 67110264239, 66987626999, 66864395446, 66740570382, 66616152589, 66491142830,
  66365541850, 66239350403, 66112569224, 65985198999, 65857240393, 65728694084, 65599560728, 65469841026, 65339535595, 65208644936,
  65077169595, 64945110097, 64812467498, 64679241822, 64545433566, 64411043205, 64276071194, 64140517967, 64004383937, 63867669496,
  63730375014, 63592500805, 63454047198, 63315014498, 63175402989, 63035212933, 62894444570, 62753098080, 62611173659, 62468671478,
  62325591686, 62181934410, 62037699713, 61892887674, 61747498349, 61601531768, 61454987938, 61307866841, 61160168434, 61011892649,
  60863039351, 60713608422, 60563599716, 60413013063, 60261848264, 60110105094, 59957783817, 59804885097, 59651408529, 59497353765,
  59342720341, 59187507763, 59031715597, 58875343288, 58718390250, 58560856425, 58402741159, 58244043766, 58084763528, 57924899692,
  57764451471, 57603418044, 57441798655, 57279592410, 57116798378, 56953415592, 56789443151, 56624880009, 56459725080, 56293977347,
  56127635642, 55960699092, 55793166553, 55625036722, 55456308250, 55286979743, 55117049758, 54946516925, 54775379702, 54603636494,
  54431285654, 54258325481, 54084754349, 53910570443, 53735771888, 53560356749, 53384323229, 53207669371, 53030392844, 52852491569,
  52673963324, 52494805682, 52315016382, 52134592821, 51953532622, 51771832981, 51589491238, 51406504578, 51222870079, 51038584744,
  50853645449, 50668048940, 50481791870, 50294870772, 50107282055, 49919022010, 49730086759, 49540472423, 49350174820, 49159189605,
  48967512261, 48775138086, 48582062181, 48388279442, 48193784538, 47998571900, 47802635703, 47605969911, 47408568100, 47210423519,
  47011529061, 46811877228, 46611460090, 46410269241, 46208295744, 46005530090, 45801962054, 45597580636, 45392373944, 45186329034,
  44979431722, 44771666296, 44563015163, 44353458320, 44142971693, 43932097266, 43720833298, 43509239628, 43297343501, 43085050497,
  42872358813, 42659262360, 42445763563, 42231860563, 42017551480, 41802834413, 41587703055, 41372159857, 41156202859, 40939830078,
  40723039513, 40505824619, 40288178765, 40070108995, 39851622435, 39632698473, 39413330251, 39193534317, 38973303778, 38752641174,
  38531568195, 38310049065, 38088076640, 37865653411, 37642786807, 37419464622, 37195684426, 36971443750, 36746740117, 36521571008,
  36295938976, 36069841473, 35843270745, 35616224136, 35388704234, 35160708350, 34932244405, 34703299016, 34473853196, 34243914885,
  34013481199, 33782642830, 33551225475, 33319309417, 33086891642, 32853969093, 32620538673, 32386597240, 32152141609, 31917168550,
  31681668886, 31445645200, 31209094121, 30972012228, 30734396051, 30496242066, 30257540508, 30018293945, 29778498692, 29538151020,
  29297247117, 29055776656, 28813742193, 28571139759, 28327965295, 28084214688, 27839883758, 27594968258, 27349463866, 27103359264,
  26856656920, 26609352291, 26361440753, 26112917601, 25863778049, 25614104997, 25363966818, 25113182167, 24861760651, 24609681986,
  24356940665, 24103546469, 23849478304, 23594730370, 23339391777, 23083361326, 22826632829, 22569200002, 22311056402, 22052195464,
  21792610504, 21532311811, 21271275215, 21009493586, 20746959599, 20483683800, 20219640499, 19954821897, 19689238693, 19422863939,
  19155746817, 18887840458, 18619116595, 18349566212, 18079180019, 17807948508, 17535882776, 17262951898, 16989145580, 16714453267,
  16438864065, 16162389270, 15884994852, 15606668939, 15327399326, 15047207737, 14766065003, 14483905723, 14200770425, 13916632615,
  13631455158, 13345263889, 13057998625, 12769694765, 12480277887, 12189769165, 11898139778, 11605368873, 11311440508, 11016330375,
  10720012961, 10422469330, 10123675807, 9823607849, 9522241686, 9219544957, 8915513573, 8610092146, 8303248786, 7994949869,
  7685159589, 7373839674, 7060950259, 6746447696, 6430286457, 6112417090, 5792798023, 5471357253, 5148032822, 4822757523,
  4495457630, 4166052217, 3834452583, 3500559842, 3164268042, 2825445611, 2483950988, 2139621302, 1792265945, 1441660963,
  1087532548, 729545339, 367271708, 0]

private def c171_out : List Nat :=
[0, 307054487, 613512067, 919372719, 1224636422, 1529303154, 1833372895, 2136845624, 2439721320, 2741999962,
  3043681529, 3344766001, 3645253357, 3945143576, 4244436637, 4543132520, 4841231205, 5138732671, 5435636898, 5731943865,
  6027653552, 6322765938, 6617281004, 6911198729, 7204519093, 7497242076, 7789367657, 8080895817, 8371826536, 8662159794,
  8951895571, 9241033847, 9529574602, 9817517816, 10104863470, 10391611544, 10677762018, 10963314873, 11248270089, 11532627646,
  11816387526, 12099549708, 12382114173, 12664080902, 12945449875, 13226221073, 13506394477, 13785970068, 14064947826, 14343327732,
  14621109768, 14898293914, 15174880151, 15450868460, 15726258822, 16001051218, 16275245629, 16548842037, 16821840422, 17094240766,
  17366043050, 17637247256, 17907853365, 18177861358, 18447271217, 18716082924, 18984296459, 19251911805, 19518928943, 19785347855,
  20051168523, 20316390928, 20581015052, 20845040877, 21108468385, 21371297559, 21633528380, 21895160830, 22156194891, 22416630546,
  22676467776, 22935706564, 23194346893, 23452388744, 23709832101, 23966676945, 24222923260, 24478571028, 24733620231, 24988070853,
  25241922876, 25495176283, 25747831057, 25999887181, 26251344638, 26502203411, 26752463484, 27002124839, 27251187460, 27499651330,
  27747516433, 27994782752, 28241450271, 28487518974, 28732988844, 28977859865, 29222132021, 29465805296, 29708879674, 29951355139,
  30193231676, 30434509268, 30675187900, 30915267556, 31154748221, 31393629879, 31631912515, 31869596114, 32106680660, 32343166139,
  32579052535, 32814339834, 33049028020, 33283117079, 33516606996, 33749497757, 33981789346, 34213481750, 34444574954, 34675068944,
  34904963706, 35134259225, 35362955488, 35591052480, 35818550188, 36045448598, 36271747697, 36497447470, 36722547904, 36947048986,
  37170950703, 37394253041, 37616955987, 37839059528, 38060563651, 38281468343, 38501773591, 38721479382, 38940585703, 39159092542,
  39376999887, 39594307725, 39811016043, 40027124829, 40242634071, 40457543757, 40671853875, 40885564412, 41098675357, 41311186697,
  41523098421, 41734410517, 41945122973, 42155235777, 42364748918, 42573662384, 42781976163, 42989690244, 43196804615, 43403319264,
  43609234181, 43814549353, 44019264770, 44223380419, 44426896290, 44629812371, 44832128650, 45033845116, 45234961758, 45435478564,
  45635395523, 45834712623, 46033429853, 46231547201, 46429064655, 46625982204, 46822299837, 47018017542, 47213135307, 47407653120,
  47601570970, 47794888845, 47987606734, 48179724625, 48371242506, 48562160365, 48752478190, 48942195970, 49131313693, 49319831347,
  49507748920, 49695066400, 49881783776, 50067901036, 50253418168, 50438335160, 50622652000, 50806368676, 50989485177, 51172001491,
  51353917606, 51535233510, 51715949192, 51896064640, 52075579843, 52254494788, 52432809465, 52610523861, 52787637966, 52964151768,
  53140065255, 53315378416, 53490091240, 53664203716, 53837715833, 54010627580, 54182938946, 54354649920, 54525760491, 54696270649,
  54866180383, 55035489683, 55204198538, 55372306939, 55539814875, 55706722336, 55873029312, 56038735793, 56203841770, 56368347233,
  56532252173, 56695556581, 56858260447, 57020363763, 57181866520, 57342768709, 57503070322, 57662771351, 57821871787, 57980371622,
  58138270849, 58295569460, 58452267447, 58608364803, 58763861521, 58918757595, 59073053017, 59226747781, 59379841880, 59532335308,
  59684228060, 59835520129, 59986211510, 60136302197, 60285792186, 60434681471, 60582970048, 60730657911, 60877745057, 61024231481,
  61170117179, 61315402148, 61460086384, 61604169883, 61747652643, 61890534660, 62032815932, 62174496456, 62315576230, 62456055251,
  62595933518, 62735211029, 62873887782, 63011963776, 63149439009, 63286313481, 63422587190, 63558260136, 63693332319, 63827803738,
  63961674393, 64094944284, 64227613411, 64359681774, 64491149374, 64622016212, 64752282288, 64881947603, 65011012158, 65139475954,
  65267338992, 65394601273, 65521262799, 65647323571, 65772783591, 65897642860, 66021901380, 66145559153, 66268616180, 66391072463,
  66512928004, 66634182805, 66754836867, 66874890192, 66994342781, 67113194637, 67231445760, 67349096152, 67466145815, 67582594749,
  67698442956, 67813690437, 67928337192, 68042383222, 68155828527, 68268673107, 68380916963, 68492560094, 68603602499, 68714044177,
  68823885127, 68933125347, 69041764835, 69149803588, 69257241604, 69364078878, 69470315407, 69575951187, 69680986212, 69785420476,
  69889253973, 69992486695, 70095118635, 70197149783, 70298580130, 70399409666, 70499638380, 70599266261, 70698293296, 70796719474,
  70894544781, 70991769204, 71088392729, 71184415343, 71279837031, 71374657780, 71468877575, 71562496401, 71655514244, 71747931090,
  71839746924, 71930961732, 72021575499, 72111588211, 72200999854, 72289810415, 72378019879, 72465628234, 72552635466, 72639041562,
  72724846510, 72810050299, 72894652916, 72978654350, 73062054591, 73144853628, 73227051452, 73308648053, 73389643422, 73470037552,
  73549830434, 73629022062, 73707612430, 73785601531, 73862989361, 73939775915, 74015961189, 74091545180, 74166527886, 74240909305,
  74314689436, 74387868278, 74460445832, 74532422100, 74603797083, 74674570784, 74744743206, 74814314353, 74883284231, 74951652845,
  75019420201, 75086586307, 75153151171, 75219114801, 75284477207, 75349238399, 75413398389, 75476957188, 75539914809, 75602271265,
  75664026570, 75725180739, 75785733788, 75845685732, 75905036589, 75963786377, 76021935113, 76079482817, 76136429509, 76192775209,
  76248519938, 76303663718, 76358206571, 76412148519, 76465489587, 76518229798, 76570369177, 76621907749, 76672845541, 76723182578,
  76772918887, 76822054496, 76870589432, 76918523724, 76965857400, 77012590490, 77058723022, 77104255027, 77149186535, 77193517576,
  77237248181, 77280378380, 77322908205, 77364837686, 77406166855, 77446895743, 77487024382, 77526552803, 77565481037, 77603809116,
  77641537071, 77678664932, 77715192731, 77751120498, 77786448263, 77821176057, 77855303909, 77888831848, 77921759903, 77954088102,
  77985816472, 78016945041, 78047473834, 78077402878, 78106732197, 78135461814, 78163591753, 78191122036, 78218052684, 78244383716,
  78270115151, 78295247007, 78319779300, 78343712044, 78367045253, 78389778938, 78411913110, 78433447777, 78454382945, 78474718619,
  78494454802, 78513591495, 78532128696, 78550066402, 78567404607, 78584143302, 78600282477, 78615822118, 78630762208, 78645102728,
  78658843656, 78671984966, 78684526630, 78696468615, 78707810886, 78718553403, 78728696122, 78738238996, 78747181974, 78755524999,
  78763268011, 78770410943, 78776953725, 78782896281, 78788238529, 78792980382, 78797121746, 78800662521, 78803602599, 78805941867,
  78807680202, 78808817474, 78809353544, 78809288263, 78808621492, 78807353101, 78805482968, 78803010981, 78799937042, 78796261058,
  78791982947, 78787102633, 78781620048, 78775535132, 78768847832, 78761558103, 78753665905, 78745171207, 78736073985, 78726374220,
  78716071900, 78705167020, 78693659581, 78681549589, 78668837057, 78655522003, 78641604451, 78627084430, 78611961975, 78596237127,
  78579909931, 78562980438, 78545448704, 78527314789, 78508578758, 78489240679, 78469300626, 78448758676, 78427614910, 78405869413,
  78383522273, 78360573582, 78337023436, 78312871933, 78288119175, 78262765267, 78236810317, 78210254437, 78183097739, 78155340339,
  78126982355, 78098023910, 78068465127, 78038306130, 78007547046, 77976188003, 77944229130, 77911670559, 77878512423, 77844754856,
  77810397993, 77775441970, 77739886924, 77703732992, 77666980313, 77629629025, 77591679267, 77553131178, 77513984897, 77474240563,
  77433898315, 77392958291, 77351420629, 77309285466, 77266552939, 77223223184, 77179296335, 77134772525, 77089651887, 77043934551,
  76997620646, 76950710300, 76903203638, 76855100784, 76806401858, 76757106983, 76707216284, 76656729883, 76605647899, 76553970448,
  76501697642, 76448829589, 76395366394, 76341308158, 76286654980, 76231406955, 76175564174, 76119126722, 76062094680, 76004468124,
  75946247124, 75887431745, 75828022047, 75768018084, 75707419903, 75646227547, 75584441052, 75522060446, 75459085753, 75395516988,
  75331354163, 75266597281, 75201246338, 75135301323, 75068762216, 75001628989, 74933901606, 74865580021, 74796664181, 74727154023,
  74657049473, 74586350450, 74515056861, 74443168603, 74370685563, 74297607618, 74223934634, 74149666464, 74074802950, 73999343921,
  73923289194, 73846638574, 73769391850, 73691548801, 73613109188, 73534072761, 73454439252, 73374208380, 73293379846, 73211953336,
  73129928518, 73047305043, 72964082544, 72880260634, 72795838908, 72710816940, 72625194283, 72538970470, 72452145010, 72364717390,
  72276687071, 72188053489, 72098816054, 72008974148, 71918527124, 71827474305, 71735814983, 71643548417, 71550673830, 71457190409,
  71363097302, 71268393615, 71173078411, 71077150706, 70980609467, 70883453607, 70785681981, 70687293382, 70588286534, 70488660087,
  70388412607, 70287542566, 70186048328, 70083928127, 69981183366, 69877815429, 69773825683, 69669215836, 69563987745, 69458142705,
  69351681992, 69244606840, 69136918489, 69028618162, 68919707062, 68810186375, 68700057244, 68589320818, 68477978228, 68366030588,
  68253478993, 68140324494, 68026568096, 67912210840, 67797253802, 67681697932, 67565544134, 67448793403, 67331446689, 67213504950,
  67094969266, 66975840501, 66856119473, 66735807009, 66614903974, 66493411159, 66371329333, 66248659249, 66125401639, 66001557217,
  65877126707, 65752110815, 65626510197, 65500325489, 65373557339, 65246206376, 65118273270, 64989758611, 64860662873, 64730986574,
  64600730212, 64469894813, 64338480377, 64206487374, 64073916253, 63940767443, 63807041352, 63672738368, 63537858858, 63402403167,
  63266371585, 63129764416, 62992581941, 62854824421, 62716492093, 62577585175, 62438103824, 62298048212, 62157418489, 62016214782,
  61874437194, 61732085769, 61589160564, 61445661612, 61301588924, 61156942486, 61011722259, 60865928181, 60719560163, 60572618052,
  60425101709, 60277010971, 60128345647, 59979105521, 59829290349, 59678900374, 59527936238, 59376397518, 59224283850, 59071594753,
  58918329717, 58764488292, 58610069907, 58455073961, 58299500378, 58143348489, 57986617594, 57829306961, 57671415823, 57512943380,
  57353888797, 57194251305, 57034029998, 56873223932, 56711832128, 56549853672, 56387287508, 56224132538, 56060387734, 55896051916,
  55731124200, 55565603431, 55399488297, 55232777440, 55065469456, 54897562894, 54729056375, 54559948349, 54390237214, 54219921316,
  54048998946, 53877468472, 53705328072, 53532575866, 53359209913, 53185228410, 53010629395, 52835410534, 52659569744, 52483104800,
  52306013272, 52128292895, 51949941066, 51770955405, 51591333109, 51411071516, 51230167811, 51048619073, 50866422306, 50683574388,
  50500072068, 50315912001, 50131090725, 49945604653, 49759450081, 49572623138, 49385119950, 49196936344, 49008067983, 48818510359,
  48628258782, 48437308364, 48245654014, 48053290415, 47860212015, 47666413005, 47471887367, 47276628697, 47080630266, 46883884991,
  46686385400, 46488123592, 46289091192, 46089279297, 45888678435, 45687278422, 45485068304, 45282036239, 45078169339, 44873453484,
  44667873033, 44461410476, 44254045904, 44045755364, 43837078755, 43628014345, 43418560394, 43208776741, 42998690632, 42788207645,
  42577325978, 42366039543, 42154350764, 41942257782, 41729758716, 41516851667, 41303530327, 41089797146, 40875650165, 40661087401,
  40446106853, 40230701976, 40014866140, 39798606387, 39581929844, 39364815900, 39147257696, 38929271779, 38710851258, 38491998672,
  38272735710, 38053026597, 37832864189, 37612250978, 37391194391, 37169682223, 36947712044, 36725281386, 36502387771, 36279028679,
  36055206665, 35830919179, 35606158468, 35380921876, 35155211991, 34929026124, 34702372196, 34475236824, 34247601022, 34019472728,
  33790849059, 33561820707, 33332213369, 33102107329, 32871499571, 32640387040, 32408766637, 32176635221, 31943989607, 31710826566,
  31477136919, 31242923251, 31008182190, 30772910315, 30537104155, 30300760188, 30063868647, 29826432101, 29588446866, 29349909211,
  29110815325, 28871154881, 28630930435, 28390138019, 28148773572, 27906832982, 27664312070, 27421206587, 27177512213, 26933217629,
  26688325303, 26442830692, 26196729172, 25950016038, 25702686503, 25454823468, 25206495306, 24957520672, 24707909174, 24457640526,
  24206709222, 23955125043, 23702866895, 23449928978, 23196400402, 22942179968, 22687261488, 22431638679, 22175305096, 21918254176,
  21660479233, 21401990558, 21142763980, 20882792368, 20622068398, 20360602616, 20098369333, 19835360749, 19571587563, 19307022826,
  19041715722, 18775619381, 18508705536, 18240965170, 17972388994, 17702967500, 17432711785, 17161590925, 16889594625, 16616712330,
  16342933145, 16068268367, 15792683967, 15516168072, 15238708476, 14960326904, 14680994187, 14400644924, 14119319643, 13836991851,
  13553624411, 13269243160, 12983787914, 12697294071, 12409687211, 12120988507, 11831169138, 11540208250, 11248089902, 10954789786,
  10660282389, 10364548775, 10067565269, 9769307329, 9469751183, 9168864471, 8866643104, 8563031694, 8257998352, 7951509452,
  7643529190, 7334019292, 7022939894, 6710247348, 6395896126, 6079836777, 5762027728, 5442396975, 5120882562, 4797417281,
  4471927406, 4144332011, 3814542395, 3482459671, 3147977888, 2810965475, 2471280869, 2128761200, 1783215860, 1434420895,
  1082102497, 725925305, 365461691, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 1023 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 893 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 119122728 120046160 1000000 tailC_130_1024 893 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 850777352007 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    850777352007 * 923432 ^ 300 ≤ 36 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 36 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 1023, (runPrimalTours 1023 130 1024 300 (gsInitList180 1023)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 1023) (b := 130) (epsP := 1024) (s_sub_b := 893) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 119122728) (bp := 120046160) (p := 923432) (q := 1000000)
    (D := 1000000000) (A := 850777352007) (B := 36) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 1023 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 854) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 1023 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 853) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 1023 170 44000 4 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 853) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 1023 170 44000 18 c169_out = c170_out := by
  have ha0 : runPrimalTours 1023 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 1023 170 44000 18 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 1023 170 44000 t c169_out) (show (18 : Nat) = 14 + 4 from rfl)).trans
      ((runPrimalTours_add 1023 170 44000 14 4 c169_out).trans
        ((congrArg (runPrimalTours 1023 170 44000 4) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 1023 171 44000 5 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 852) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 1023 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 1023 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 305158270 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 1023 W14_D_FIN W14_EPS_172 (runCone 1023 w14OuterCone c171_out) = 305158270 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 305158270 D24 (89055072 * 89055072) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 1023 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 1023 1023 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 1023 1023 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 1023, (gsSchedUQ24_180 1023 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 1023 w14OuterStages = (runPrimalTours 1023 171 W14_EPS_172 5 (runPrimalTours 1023 170 W14_EPS_172 18 (runPrimalTours 1023 169 W14_EPS_172 3 (runPrimalTours 1023 130 W14_EPS_PRE 300 (gsInitList180 1023))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 1023 w14OuterStages = (runPrimalTours 1023 171 44000 5 (runPrimalTours 1023 170 44000 18 (runPrimalTours 1023 169 44000 3 (runPrimalTours 1023 130 1024 300 (gsInitList180 1023))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 1023, (runPrimalTours 1023 169 44000 3 (runPrimalTours 1023 130 1024 300 (gsInitList180 1023))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 1023, (runPrimalTours 1023 170 44000 18 (runPrimalTours 1023 169 44000 3 (runPrimalTours 1023 130 1024 300 (gsInitList180 1023)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 18 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 1023 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 1023) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 1023) (le_refl 1023)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 1023) (le_refl 1023)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 305158270 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 1023 W14_D_FIN W14_EPS_172
            (runCone 1023 w14OuterCone (gsSchedUQ24_180 1023 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 1023 W14_D_FIN W14_EPS_172 (runCone 1023 w14OuterCone c171_out) := hmono_n
      _ = 305158270 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((305158270 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((89055072 * 89055072 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
