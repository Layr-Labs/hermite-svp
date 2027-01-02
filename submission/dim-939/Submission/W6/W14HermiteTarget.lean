import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 939` Hermite Multiplier (`gamma = 41370668 / 10000 = 4137.066800`)

Certifies the complete Wave-16 outer schedule (`130x250 -> 169x3 -> 170x14 -> 171x8 -> 172x1` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `279432581` (`gamma_exact = 4137.056670 <= 4137.066800`).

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
def W14_GAMMA_NUM : Nat := 41370668
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 250 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 14 W14_EPS_172
  , .primal 171 8 W14_EPS_172
  , .primal 172 1 W14_EPS_172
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
[0, 2369282944, 4733514112, 7092693504, 9446821120, 11795896960, 14139921024, 16478893312, 18812813824, 21141682560,
  23465499520, 25784264704, 28097978112, 30406639744, 32710249600, 35008807680, 37302313984, 39590768512, 41874171264, 44152522240,
  46425821440, 48694068864, 50957264512, 53215408384, 55468500480, 57716540800, 59959529344, 62197466112, 64430351104, 66658184320,
  68880965760, 71098695424, 73311373312, 75518999424, 77721573760, 79919096320, 82111567104, 84298986112, 86481353344, 88658668800,
  90830932480, 92998144384, 95160304512, 97317412864, 99469469440, 101616474240, 103758427264, 105895328512, 108027177984, 110153975680,
  112275721600, 114392415744, 116504058112, 118610648704, 120712187520, 122808674560, 124900109824, 126986493312, 129067825024, 131144104960,
  133215333120, 135281509504, 137342634112, 139398706944, 141449728000, 143495697280, 145536614784, 147572480512, 149603294464, 151629056640,
  153649767040, 155665425664, 157676032512, 159681587584, 161682090880, 163677542400, 165667942144, 167653290112, 169633586304, 171608830720,
  173579023360, 175544164224, 177504253312, 179459290624, 181409276160, 183354209920, 185294091904, 187228922112, 189158700544, 191083427200,
  193003102080, 194917725184, 196827296512, 198731816064, 200631283840, 202525699840, 204415064064, 206299376512, 208178637184, 210052846080,
  211922003200, 213786108544, 215645162112, 217499163904, 219348113920, 221192012160, 223030858624, 224864653312, 226693396224, 228517087360,
  230335726720, 232149314304, 233957850112, 235761334144, 237559766400, 239353146880, 241141475584, 242924752512, 244702977664, 246476151040,
  248244272640, 250007342464, 251765360512, 253518326784, 255266241280, 257009104000, 258746914944, 260479674112, 262207381504, 263930037120,
  265647640960, 267360193024, 269067693312, 270770141824, 272467538560, 274159883520, 275847176704, 277529418112, 279206607744, 280878745600,
  282545831680, 284207865984, 285864848512, 287516779264, 289163658240, 290805485440, 292442260864, 294073984512, 295700656384, 297322276480,
  298938844800, 300550361344, 302156826112, 303758239104, 305354600320, 306945909760, 308532167424, 310113373312, 311689527424, 313260629760,
  314826680320, 316387679104, 317943626112, 319494521344, 321040364800, 322581156480, 324116896384, 325647584512, 327173220864, 328693805440,
  330209338240, 331719819264, 333225248512, 334725625984, 336220951680, 337711225600, 339196447744, 340676618112, 342151736704, 343621803520,
  345086818560, 346546781824, 348001693312, 349451553024, 350896360960, 352336117120, 353770821504, 355200474112, 356625074944, 358044624000,
  359459121280, 360868566784, 362272960512, 363672302464, 365066592640, 366455831040, 367840017664, 369219152512, 370593235584, 371962266880,
  373326246400, 374685174144, 376039050112, 377387874304, 378731646720, 380070367360, 381404036224, 382732653312, 384056218624, 385374732160,
  386688193920, 387996603904, 389299962112, 390598268544, 391891523200, 393179726080, 394462877184, 395740976512, 397014024064, 398282019840,
  399544963840, 400802856064, 402055696512, 403303485184, 404546222080, 405783907200, 407016540544, 408244122112, 409466651904, 410684129920,
  411896556160, 413103930624, 414306253312, 415503524224, 416695743360, 417882910720, 419065026304, 420242090112, 421414102144, 422581062400,
  423742970880, 424899827584, 426051632512, 427198385664, 428340087040, 429476736640, 430608334464, 431734880512, 432856374784, 433972817280,
  435084208000, 436190546944, 437291834112, 438388069504, 439479253120, 440565384960, 441646465024, 442722493312, 443793469824, 444859394560,
  445920267520, 446976088704, 448026858112, 449072575744, 450113241600, 451148855680, 452179417984, 453204928512, 454225387264, 455240794240,
  456251149440, 457256452864, 458256704512, 459251904384, 460242052480, 461227148800, 462207193344, 463182186112, 464152127104, 465117016320,
  466076853760, 467031639424, 467981373312, 468926055424, 469865685760, 470800264320, 471729791104, 472654266112, 473573689344, 474488060800,
  475397380480, 476301648384, 477200864512, 478095028864, 478984141440, 479868202240, 480747211264, 481621168512, 482490073984, 483353927680,
  484212729600, 485066479744, 485915178112, 486758824704, 487597419520, 488430962560, 489259453824, 490082893312, 490901281024, 491714616960,
  492522901120, 493326133504, 494124314112, 494917442944, 495705520000, 496488545280, 497266518784, 498039440512, 498807310464, 499570128640,
  500327895040, 501080609664, 501828272512, 502570883584, 503308442880, 504040950400, 504768406144, 505490810112, 506208162304, 506920462720,
  507627711360, 508329908224, 509027053312, 509719146624, 510406188160, 511088177920, 511765115904, 512437002112, 513103836544, 513765619200,
  514422350080, 515074029184, 515720656512, 516362232064, 516998755840, 517630227840, 518256648064, 518878016512, 519494333184, 520105598080,
  520711811200, 521312972544, 521909082112, 522500139904, 523086145920, 523667100160, 524243002624, 524813853312, 525379652224, 525940399360,
  526496094720, 527046738304, 527592330112, 528132870144, 528668358400, 529198794880, 529724179584, 530244512512, 530759793664, 531270023040,
  531775200640, 532275326464, 532770400512, 533260422784, 533745393280, 534225312000, 534700178944, 535169994112, 535634757504, 536094469120,
  536549128960, 536998737024, 537443293312, 537882797824, 538317250560, 538746651520, 539171000704, 539590298112, 540004543744, 540413737600,
  540817879680, 541216969984, 541611008512, 541999995264, 542383930240, 542762813440, 543136644864, 543505424512, 543869152384, 544227828480,
  544581452800, 544930025344, 545273546112, 545612015104, 545945432320, 546273797760, 546597111424, 546915373312, 547228583424, 547536741760,
  547839848320, 548137903104, 548430906112, 548718857344, 549001756800, 549279604480, 549552400384, 549820144512, 550082836864, 550340477440,
  550593066240, 550840603264, 551083088512, 551320521984, 551552903680, 551780233600, 552002511744, 552219738112, 552431912704, 552639035520,
  552841106560, 553038125824, 553230093312, 553417009024, 553598872960, 553775685120, 553947445504, 554114154112, 554275810944, 554432416000,
  554583969280, 554730470784, 554871920512, 555008318464, 555139664640, 555265959040, 555387201664, 555503392512, 555614531584, 555720618880,
  555821654400, 555917638144, 556008570112, 556094450304, 556175278720, 556251055360, 556321780224, 556387453312, 556448074624, 556503644160,
  556554161920, 556599627904, 556640042112, 556675404544, 556705715200, 556730974080, 556751181184, 556766336512, 556776440064, 556781491840,
  556781491840, 556776440064, 556766336512, 556751181184, 556730974080, 556705715200, 556675404544, 556640042112, 556599627904, 556554161920,
  556503644160, 556448074624, 556387453312, 556321780224, 556251055360, 556175278720, 556094450304, 556008570112, 555917638144, 555821654400,
  555720618880, 555614531584, 555503392512, 555387201664, 555265959040, 555139664640, 555008318464, 554871920512, 554730470784, 554583969280,
  554432416000, 554275810944, 554114154112, 553947445504, 553775685120, 553598872960, 553417009024, 553230093312, 553038125824, 552841106560,
  552639035520, 552431912704, 552219738112, 552002511744, 551780233600, 551552903680, 551320521984, 551083088512, 550840603264, 550593066240,
  550340477440, 550082836864, 549820144512, 549552400384, 549279604480, 549001756800, 548718857344, 548430906112, 548137903104, 547839848320,
  547536741760, 547228583424, 546915373312, 546597111424, 546273797760, 545945432320, 545612015104, 545273546112, 544930025344, 544581452800,
  544227828480, 543869152384, 543505424512, 543136644864, 542762813440, 542383930240, 541999995264, 541611008512, 541216969984, 540817879680,
  540413737600, 540004543744, 539590298112, 539171000704, 538746651520, 538317250560, 537882797824, 537443293312, 536998737024, 536549128960,
  536094469120, 535634757504, 535169994112, 534700178944, 534225312000, 533745393280, 533260422784, 532770400512, 532275326464, 531775200640,
  531270023040, 530759793664, 530244512512, 529724179584, 529198794880, 528668358400, 528132870144, 527592330112, 527046738304, 526496094720,
  525940399360, 525379652224, 524813853312, 524243002624, 523667100160, 523086145920, 522500139904, 521909082112, 521312972544, 520711811200,
  520105598080, 519494333184, 518878016512, 518256648064, 517630227840, 516998755840, 516362232064, 515720656512, 515074029184, 514422350080,
  513765619200, 513103836544, 512437002112, 511765115904, 511088177920, 510406188160, 509719146624, 509027053312, 508329908224, 507627711360,
  506920462720, 506208162304, 505490810112, 504768406144, 504040950400, 503308442880, 502570883584, 501828272512, 501080609664, 500327895040,
  499570128640, 498807310464, 498039440512, 497266518784, 496488545280, 495705520000, 494917442944, 494124314112, 493326133504, 492522901120,
  491714616960, 490901281024, 490082893312, 489259453824, 488430962560, 487597419520, 486758824704, 485915178112, 485066479744, 484212729600,
  483353927680, 482490073984, 481621168512, 480747211264, 479868202240, 478984141440, 478095028864, 477200864512, 476301648384, 475397380480,
  474488060800, 473573689344, 472654266112, 471729791104, 470800264320, 469865685760, 468926055424, 467981373312, 467031639424, 466076853760,
  465117016320, 464152127104, 463182186112, 462207193344, 461227148800, 460242052480, 459251904384, 458256704512, 457256452864, 456251149440,
  455240794240, 454225387264, 453204928512, 452179417984, 451148855680, 450113241600, 449072575744, 448026858112, 446976088704, 445920267520,
  444859394560, 443793469824, 442722493312, 441646465024, 440565384960, 439479253120, 438388069504, 437291834112, 436190546944, 435084208000,
  433972817280, 432856374784, 431734880512, 430608334464, 429476736640, 428340087040, 427198385664, 426051632512, 424899827584, 423742970880,
  422581062400, 421414102144, 420242090112, 419065026304, 417882910720, 416695743360, 415503524224, 414306253312, 413103930624, 411896556160,
  410684129920, 409466651904, 408244122112, 407016540544, 405783907200, 404546222080, 403303485184, 402055696512, 400802856064, 399544963840,
  398282019840, 397014024064, 395740976512, 394462877184, 393179726080, 391891523200, 390598268544, 389299962112, 387996603904, 386688193920,
  385374732160, 384056218624, 382732653312, 381404036224, 380070367360, 378731646720, 377387874304, 376039050112, 374685174144, 373326246400,
  371962266880, 370593235584, 369219152512, 367840017664, 366455831040, 365066592640, 363672302464, 362272960512, 360868566784, 359459121280,
  358044624000, 356625074944, 355200474112, 353770821504, 352336117120, 350896360960, 349451553024, 348001693312, 346546781824, 345086818560,
  343621803520, 342151736704, 340676618112, 339196447744, 337711225600, 336220951680, 334725625984, 333225248512, 331719819264, 330209338240,
  328693805440, 327173220864, 325647584512, 324116896384, 322581156480, 321040364800, 319494521344, 317943626112, 316387679104, 314826680320,
  313260629760, 311689527424, 310113373312, 308532167424, 306945909760, 305354600320, 303758239104, 302156826112, 300550361344, 298938844800,
  297322276480, 295700656384, 294073984512, 292442260864, 290805485440, 289163658240, 287516779264, 285864848512, 284207865984, 282545831680,
  280878745600, 279206607744, 277529418112, 275847176704, 274159883520, 272467538560, 270770141824, 269067693312, 267360193024, 265647640960,
  263930037120, 262207381504, 260479674112, 258746914944, 257009104000, 255266241280, 253518326784, 251765360512, 250007342464, 248244272640,
  246476151040, 244702977664, 242924752512, 241141475584, 239353146880, 237559766400, 235761334144, 233957850112, 232149314304, 230335726720,
  228517087360, 226693396224, 224864653312, 223030858624, 221192012160, 219348113920, 217499163904, 215645162112, 213786108544, 211922003200,
  210052846080, 208178637184, 206299376512, 204415064064, 202525699840, 200631283840, 198731816064, 196827296512, 194917725184, 193003102080,
  191083427200, 189158700544, 187228922112, 185294091904, 183354209920, 181409276160, 179459290624, 177504253312, 175544164224, 173579023360,
  171608830720, 169633586304, 167653290112, 165667942144, 163677542400, 161682090880, 159681587584, 157676032512, 155665425664, 153649767040,
  151629056640, 149603294464, 147572480512, 145536614784, 143495697280, 141449728000, 139398706944, 137342634112, 135281509504, 133215333120,
  131144104960, 129067825024, 126986493312, 124900109824, 122808674560, 120712187520, 118610648704, 116504058112, 114392415744, 112275721600,
  110153975680, 108027177984, 105895328512, 103758427264, 101616474240, 99469469440, 97317412864, 95160304512, 92998144384, 90830932480,
  88658668800, 86481353344, 84298986112, 82111567104, 79919096320, 77721573760, 75518999424, 73311373312, 71098695424, 68880965760,
  66658184320, 64430351104, 62197466112, 59959529344, 57716540800, 55468500480, 53215408384, 50957264512, 48694068864, 46425821440,
  44152522240, 41874171264, 39590768512, 37302313984, 35008807680, 32710249600, 30406639744, 28097978112, 25784264704, 23465499520,
  21141682560, 18812813824, 16478893312, 14139921024, 11795896960, 9446821120, 7092693504, 4733514112, 2369282944, 0]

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
[0, 338055511, 675391517, 1012008018, 1347905014, 1683082504, 2017540489, 2351278969, 2684297944, 3016597413,
  3348177377, 3679037836, 4009178789, 4338600237, 4667302180, 4995284617, 5322547549, 5649090975, 5974914896, 6300019312,
  6624404222, 6948069627, 7271015526, 7593241920, 7914748808, 8235536191, 8555604068, 8874952440, 9193581306, 9511490667,
  9828680522, 10145150872, 10460901716, 10775933055, 11090244888, 11403837216, 11716710038, 12028863355, 12340297166, 12651011472,
  12961006273, 13270281568, 13578837358, 13886673642, 14193790421, 14500187695, 14805865464, 15110823727, 15415062485, 15718581738,
  16021381486, 16323461729, 16624822467, 16925463700, 17225385428, 17524587651, 17823070369, 18120833582, 18417877290, 18714201494,
  19009806193, 19304691387, 19598857077, 19892303262, 20185029943, 20477037119, 20768324791, 21058892958, 21348741621, 21637870780,
  21926280434, 22213970584, 22500941230, 22787192372, 23072724009, 23357536142, 23641628771, 23925001896, 24207655517, 24489589634,
  24770804247, 25051299356, 25331074961, 25610131061, 25888467657, 26166084749, 26442982337, 26719160421, 26994619001, 27269358077,
  27543377649, 27816677716, 28089258279, 28361119338, 28632260893, 28902682943, 29172385489, 29441368530, 29709632067, 29977176099,
  30244000627, 30510105650, 30775491168, 31040157181, 31304103689, 31567330692, 31829838190, 32091626183, 32352694671, 32613043653,
  32872673130, 33131583101, 33389773566, 33647244526, 33903995980, 34160027928, 34415340370, 34669933306, 34923806735, 35176960658,
  35429395075, 35681109985, 35932105388, 36182381285, 36431937675, 36680774558, 36928891934, 37176289803, 37422968165, 37668927020,
  37914166367, 38158686207, 38402486540, 38645567365, 38887928683, 39129570493, 39370492796, 39610695591, 39850178879, 40088942659,
  40326986932, 40564311697, 40800916955, 41036802705, 41271968948, 41506415684, 41740142912, 41973150633, 42205438847, 42437007554,
  42667856754, 42897986447, 43127396634, 43356087314, 43584058488, 43811310156, 44037842318, 44263654974, 44488748124, 44713121769,
  44936775909, 45159710544, 45381925674, 45603421299, 45824197420, 46044254037, 46263591150, 46482208760, 46700106867, 46917285471,
  47133744572, 47349484171, 47564504267, 47778804861, 47992385954, 48205247545, 48417389635, 48628812224, 48839515313, 49049498901,
  49258762989, 49467307577, 49675132665, 49882238253, 50088624341, 50294290930, 50499238020, 50703465610, 50906973701, 51109762293,
  51311831386, 51513180980, 51713811075, 51913721671, 52112912768, 52311384365, 52509136463, 52706169061, 52902482160, 53098075759,
  53292949858, 53487104457, 53680539555, 53873255153, 54065251250, 54256527845, 54447084939, 54636922531, 54826040620, 55014439207,
  55202118290, 55389077870, 55575317946, 55760838517, 55945639583, 56129721143, 56313083197, 56495725745, 56677648786, 56858852319,
  57039336344, 57219100860, 57398145867, 57576471364, 57754077351, 57930963827, 58107130791, 58282578243, 58457306183, 58631314610,
  58804603523, 58977172922, 59149022806, 59320153175, 59490564029, 59660255367, 59829227188, 59997479492, 60165012279, 60331825549,
  60497919301, 60663293535, 60827948251, 60991883448, 61155099127, 61317595287, 61479371928, 61640429051, 61800766655, 61960384740,
  62119283306, 62277462354, 62434921884, 62591661895, 62747682389, 62902983365, 63057564825, 63211426768, 63364569195, 63516992107,
  63668695504, 63819679387, 63969943757, 64119488614, 64268313960, 64416419795, 64563806121, 64710472938, 64856420247, 65001648050,
  65146156348, 65289945142, 65433014433, 65575364223, 65716994513, 65857905304, 65998096598, 66137568396, 66276320700, 66414353511,
  66551666831, 66688260661, 66824135003, 66959289859, 67093725229, 67227441116, 67360437521, 67492714446, 67624271891, 67755109859,
  67885228351, 68014627368, 68143306911, 68271266981, 68398507579, 68525028707, 68650830365, 68775912553, 68900275273, 69023918524,
  69146842307, 69269046622, 69390531468, 69511296846, 69631342755, 69750669194, 69869276163, 69987163660, 70104331685, 70220780236,
  70336509312, 70451518911, 70565809032, 70679379672, 70792230830, 70904362503, 71015774690, 71126467387, 71236440592, 71345694303,
  71454228516, 71562043229, 71669138439, 71775514143, 71881170338, 71986107021, 72090324188, 72193821836, 72296599962, 72398658563,
  72499997635, 72600617175, 72700517180, 72799697647, 72898158572, 72995899952, 73092921784, 73189224065, 73284806792, 73379669963,
  73473813574, 73567237623, 73659942107, 73751927023, 73843192370, 73933738145, 74023564347, 74112670973, 74201058022, 74288725493,
  74375673384, 74461901694, 74547410423, 74632199570, 74716269134, 74799619116, 74882249515, 74964160332, 75045351568, 75125823224,
  75205575301, 75284607800, 75362920723, 75440514072, 75517387849, 75593542057, 75668976698, 75743691776, 75817687294, 75890963256,
  75963519666, 76035356527, 76106473845, 76176871624, 76246549869, 76315508586, 76383747780, 76451267457, 76518067623, 76584148284,
  76649509447, 76714151118, 76778073304, 76841276013, 76903759252, 76965523028, 77026567348, 77086892221, 77146497654, 77205383655,
  77263550232, 77320997394, 77377725148, 77433733502, 77489022465, 77543592044, 77597442248, 77650573084, 77702984560, 77754676684,
  77805649463, 77855902904, 77905437014, 77954251800, 78002347267, 78049723422, 78096380270, 78142317816, 78187536064, 78232035019,
  78275814683, 78318875058, 78361216147, 78402837950, 78443740467, 78483923697, 78523387638, 78562132287, 78600157639, 78637463689,
  78674050430, 78709917852, 78745065946, 78779494700, 78813204099, 78846194129, 78878464774, 78910016015, 78940847835, 78970960213,
  79000353130, 79029026565, 79056980496, 79084214901, 79110729758, 79136525045, 79161600739, 79185956818, 79209593259, 79232510040,
  79254707140, 79276184536, 79296942208, 79316980135, 79336298297, 79354896675, 79372775250, 79389934004, 79406372921, 79422091984,
  79437091179, 79451370491, 79464929907, 79477769416, 79489889006, 79501288669, 79511968396, 79521928179, 79531168014, 79539687896,
  79547487821, 79554567788, 79560927797, 79566567849, 79571487946, 79575688093, 79579168295, 79581928559, 79583968894, 79585289310,
  79585889819, 79585770434, 79584931169, 79583372041, 79581093067, 79578094267, 79574375661, 79569937270, 79564779118, 79558901230,
  79552303631, 79544986349, 79536949412, 79528192849, 79518716691, 79508520969, 79497605716, 79485970966, 79473616753, 79460543112,
  79446750079, 79432237692, 79417005987, 79401055003, 79384384779, 79366995353, 79348886765, 79330059054, 79310512261, 79290246425,
  79269261586, 79247557784, 79225135059, 79201993449, 79178132994, 79153553733, 79128255703, 79102238941, 79075503483, 79048049365,
  79019876620, 78990985282, 78961375382, 78931046950, 78900000015, 78868234603, 78835750738, 78802548443, 78768627738, 78733988641,
  78698631167, 78662555328, 78625761133, 78588248588, 78550017696, 78511068456, 78471400863, 78431014907, 78389910576, 78348087852,
  78305546712, 78262287128, 78218309068, 78173612492, 78128197356, 78082063608, 78035211191, 77987640040, 77939350083, 77890341240,
  77840613422, 77790166533, 77739000466, 77687115106, 77634510326, 77581185988, 77527141944, 77472378033, 77416894080, 77360689896,
  77303765277, 77246120003, 77187753836, 77128666555, 77068857958, 77008327861, 76947076095, 76885102508, 76822406963, 76758989345,
  76694849548, 76629987481, 76564403068, 76498096246, 76431066968, 76363315198, 76294840913, 76225644104, 76155724773, 76085082934,
  76013718611, 75941631841, 75868822670, 75795291155, 75721037362, 75646061368, 75570363257, 75493943123, 75416801068, 75338937202,
  75260351643, 75181044515, 75101015950, 75020266086, 74938795068, 74856603046, 74773690177, 74690056621, 74605702544, 74520628116,
  74434833511, 74348318907, 74261084486, 74173130438, 74084456964, 73995064268, 73904952554, 73814122029, 73722572897, 73630305366,
  73537319641, 73443615927, 73349194434, 73254055370, 73158198941, 73061625351, 72964334800, 72866327486, 72767603603, 72668163343,
  72568006893, 72467134437, 72365546152, 72263242212, 72160222784, 72056488031, 71952038110, 71846873170, 71740993357, 71634398810,
  71527089660, 71419066030, 71310328033, 71200875774, 71090709347, 70979828838, 70868234321, 70755925858, 70642903502, 70529167292,
  70414717256, 70299553408, 70183675749, 70067084267, 69949778936, 69831759714, 69713026542, 69593579347, 69473418037, 69352542503,
  69230952618, 69108648236, 68985629191, 68861895298, 68737446349, 68612282115, 68486402344, 68359806761, 68232495066, 68104466933,
  67975722010, 67846259918, 67716080248, 67585182563, 67453566394, 67321231242, 67188176572, 67054401815, 66919906365, 66784689577,
  66648750767, 66512089207, 66374704127, 66236594709, 66097760088, 65958199348, 65817911517, 65676895566, 65535150407, 65392674886,
  65249467780, 65105527793, 64960853551, 64815443595, 64669296373, 64522410235, 64374783419, 64226414044, 64077300092, 63927439395,
  63776829608, 63625468176, 63473357222, 63320498914, 63166895301, 63012548268, 62857459748, 62701631637, 62545066514, 62387765598,
  62229730714, 62070963653, 61911466166, 61751239968, 61590286736, 61428608110, 61266205693, 61103081005, 60939235574, 60774670890,
  60609388405, 60443389534, 60276675654, 60109248056, 59941108040, 59772256869, 59602695768, 59432425922, 59261448428, 59089764394,
  58917374889, 58744280943, 58570483546, 58395983649, 58220782163, 58044879957, 57868277809, 57690976508, 57512976802, 57334279400,
  57154884966, 56974794125, 56794008134, 56612528766, 56430356385, 56247491428, 56063934170, 55879684844, 55694743755, 55509111044,
  55322786806, 55135771821, 54948066085, 54759669546, 54570582104, 54380803611, 54190333869, 53999172631, 53807319729, 53614774813,
  53421537480, 53227607273, 53032983820, 52837666555, 52641654857, 52444948190, 52247545817, 52049447384, 51850652179, 51651159279,
  51450967699, 51250076389, 51048484235, 50846190216, 50643193083, 50439491515, 50235084122, 50029969441, 49824146106, 49617612501,
  49410366930, 49202407617, 48993732968, 48784341175, 48574229943, 48363397304, 48151841104, 47939558919, 47726548543, 47512807323,
  47298332900, 47083122361, 46867172978, 46650481822, 46433045827, 46214861829, 45995926500, 45776236343, 45555787742, 45334576927,
  45112599968, 44889852783, 44666331074, 44442030543, 44216946502, 43991074052, 43764408074, 43536943214, 43308673865, 43079594158,
  42849697933, 42618978728, 42387429752, 42155043947, 41921813757, 41687731207, 41452787870, 41216974817, 40980282567, 40742701032,
  40504219444, 40264826305, 40024509197, 39783254713, 39541048304, 39297874072, 39053714531, 38808550240, 38562359355, 38315116965,
  38066793374, 37817994134, 37568727168, 37318979097, 37068730937, 36817990629, 36566755292, 36315115622, 36062897318, 35810180667,
  35556962656, 35303240233, 35049010303, 34794269727, 34539015323, 34283243866, 34026946180, 33770124853, 33512776517, 33254897754,
  32996485097, 32737535027, 32478037781, 32217995932, 31957405799, 31696263656, 31434565695, 31172301593, 30909473911, 30646078683,
  30382111855, 30117569318, 29852446897, 29586740348, 29320445356, 29053550606, 28786058571, 28517964713, 28249264413, 27979952971,
  27710025606, 27439565224, 27168640203, 26897069205, 26624861842, 26351997835, 26078471684, 25804293175, 25529441221, 25253910029,
  24977788715, 24700976087, 24423465964, 24145252070, 23866327967, 23586687100, 23306322792, 23025245340, 22743430581, 22460871394,
  22177560463, 21893508343, 21608689353, 21323095704, 21036738104, 20749589615, 20461699430, 20173020690, 19883525139, 19593203772,
  19302047311, 19010046260, 18717211729, 18423512807, 18128939212, 17833480404, 17537125502, 17239885818, 16941727338, 16642638205,
  16342606231, 16041653158, 15739749836, 15436830882, 15132936844, 14828041250, 14522106985, 14215159908, 13907139859, 13598082262,
  13287912722, 12976652440, 12664272624, 12350752451, 12036076011, 11720219031, 11403156034, 11084868123, 10765331663, 10444522154,
  10122415872, 9798980506, 9474212020, 9148055083, 8820477866, 8491446811, 8160926184, 7828877790, 7495261849, 7160034807,
  6823151237, 6484561801, 6144225053, 5802069129, 5458032231, 5112047330, 4764040905, 4413932265, 4061632986, 3707044506,
  3350061265, 2990552168, 2628376250, 2263371409, 1895348059, 1524083679, 1149306609, 770685071, 387798598, 0]

private def eVec130 : List Nat :=
[0, 4159239, 8314369, 12465346, 16612126, 20754667, 24892924, 29026856, 33156420, 37281571,
  41402269, 45518469, 49630130, 53737209, 57839663, 61937451, 66030529, 70118857, 74202391, 78281091,
  82354914, 86423818, 90487763, 94546706, 98600605, 102649421, 106693110, 110731633, 114764949, 118793015,
  122815793, 126833239, 130845315, 134851980, 138853193, 142848913, 146839101, 150823717, 154802720, 158776071,
  162743729, 166705656, 170661811, 174612155, 178556648, 182495252, 186427926, 190354633, 194275333, 198189987,
  202098556, 206001002, 209897286, 213787370, 217671215, 221548784, 225420037, 229284938, 233143448, 236995529,
  240841144, 244680256, 248512826, 252338817, 256158193, 259970915, 263776948, 267576254, 271368796, 275154538,
  278933444, 282705476, 286470598, 290228775, 293979969, 297724146, 301461269, 305191303, 308914211, 312629959,
  316338511, 320039831, 323733885, 327420638, 331100054, 334772098, 338436737, 342093935, 345743658, 349385872,
  353020542, 356647635, 360267116, 363878951, 367483107, 371079550, 374668247, 378249164, 381822268, 385387526,
  388944905, 392494371, 396035893, 399569437, 403094971, 406612463, 410121880, 413623190, 417116362, 420601362,
  424078160, 427546724, 431007022, 434459023, 437902695, 441338008, 444764930, 448183431, 451593479, 454995044,
  458388096, 461772604, 465148538, 468515867, 471874562, 475224593, 478565930, 481898543, 485222403, 488537481,
  491843747, 495141172, 498429728, 501709384, 504980113, 508241887, 511494675, 514738451, 517973186, 521198852,
  524415420, 527622864, 530821156, 534010267, 537190170, 540360839, 543522246, 546674364, 549817166, 552950626,
  556074716, 559189410, 562294683, 565390507, 568476856, 571553706, 574621029, 577678800, 580726994, 583765584,
  586794547, 589813856, 592823487, 595823415, 598813615, 601794062, 604764732, 607725601, 610676644, 613617838,
  616549158, 619470580, 622382081, 625283638, 628175227, 631056824, 633928408, 636789953, 639641439, 642482842,
  645314139, 648135308, 650946327, 653747174, 656537826, 659318262, 662088461, 664848399, 667598056, 670337411,
  673066443, 675785129, 678493450, 681191385, 683878913, 686556013, 689222665, 691878850, 694524546, 697159734,
  699784394, 702398506, 705002052, 707595011, 710177364, 712749092, 715310177, 717860599, 720400339, 722929380,
  725447702, 727955288, 730452119, 732938177, 735413445, 737877905, 740331539, 742774330, 745206260, 747627312,
  750037470, 752436717, 754825035, 757202408, 759568821, 761924255, 764268696, 766602127, 768924533, 771235898,
  773536205, 775825440, 778103588, 780370632, 782626559, 784871353, 787105000, 789327485, 791538793, 793738910,
  795927822, 798105516, 800271976, 802427190, 804571143, 806703823, 808825215, 810935308, 813034087, 815121540,
  817197654, 819262417, 821315815, 823357838, 825388471, 827407705, 829415526, 831411922, 833396883, 835370397,
  837332452, 839283037, 841222141, 843149754, 845065864, 846970461, 848863534, 850745074, 852615069, 854473510,
  856320387, 858155690, 859979410, 861791536, 863592061, 865380973, 867158266, 868923928, 870677953, 872420330,
  874151052, 875870110, 877577496, 879273203, 880957221, 882629543, 884290162, 885939070, 887576259, 889201723,
  890815455, 892417447, 894007692, 895586184, 897152917, 898707884, 900251078, 901782494, 903302126, 904809968,
  906306013, 907790258, 909262695, 910723321, 912172129, 913609115, 915034274, 916447601, 917849091, 919238741,
  920616546, 921982501, 923336603, 924678848, 926009232, 927327751, 928634402, 929929182, 931212088, 932483115,
  933742262, 934989526, 936224904, 937448393, 938659991, 939859697, 941047507, 942223420, 943387434, 944539547,
  945679759, 946808066, 947924469, 949028966, 950121556, 951202239, 952271013, 953327877, 954372833, 955405878,
  956427014, 957436239, 958433555, 959418961, 960392457, 961354046, 962303725, 963241498, 964167365, 965081326,
  965983383, 966873537, 967751790, 968618143, 969472599, 970315158, 971145824, 971964598, 972771482, 973566479,
  974349591, 975120822, 975880173, 976627649, 977363251, 978086984, 978798850, 979498853, 980186997, 980863286,
  981527723, 982180312, 982821058, 983449965, 984067037, 984672278, 985265695, 985847290, 986417070, 986975040,
  987521203, 988055567, 988578136, 989088916, 989587913, 990075132, 990550580, 991014262, 991466185, 991906356,
  992334780, 992751465, 993156416, 993549642, 993931148, 994300943, 994659033, 995005425, 995340128, 995663148,
  995974494, 996274174, 996562195, 996838565, 997103293, 997356388, 997597857, 997827709, 998045952, 998252597,
  998447651, 998631124, 998803025, 998963364, 999112149, 999249390, 999375097, 999489280, 999591948, 999683112,
  999762781, 999830967, 999887679, 999932927, 999966723, 999989077, 1000000000, 999999503, 999987596, 999964291,
  999929600, 999883533, 999826103, 999757320, 999677197, 999585745, 999482977, 999368905, 999243540, 999106895,
  998958983, 998799816, 998629407, 998447769, 998254915, 998050857, 997835610, 997609186, 997371599, 997122862,
  996862989, 996591995, 996309892, 996016695, 995712418, 995397076, 995070683, 994733253, 994384801, 994025341,
  993654890, 993273461, 992881070, 992477732, 992063463, 991638278, 991202192, 990755222, 990297382, 989828690,
  989349161, 988858812, 988357658, 987845716, 987323002, 986789534, 986245328, 985690400, 985124769, 984548450,
  983961461, 983363820, 982755543, 982136648, 981507154, 980867076, 980216435, 979555246, 978883529, 978201301,
  977508581, 976805387, 976091737, 975367650, 974633145, 973888241, 973132955, 972367307, 971591317, 970805003,
  970008384, 969201479, 968384309, 967556893, 966719249, 965871399, 965013361, 964145155, 963266801, 962378320,
  961479731, 960571055, 959652312, 958723522, 957784705, 956835882, 955877074, 954908302, 953929585, 952940945,
  951942404, 950933980, 949915697, 948887574, 947849634, 946801897, 945744384, 944677118, 943600119, 942513409,
  941417010, 940310943, 939195230, 938069892, 936934953, 935790433, 934636355, 933472740, 932299611, 931116990,
  929924899, 928723360, 927512396, 926292029, 925062281, 923823175, 922574734, 921316980, 920049936, 918773624,
  917488067, 916193288, 914889310, 913576155, 912253848, 910922411, 909581867, 908232242, 906873558, 905505840,
  904129112, 902743399, 901348724, 899945114, 898532591, 897111183, 895680913, 894241808, 892793892, 891337192,
  889871732, 888397539, 886914639, 885423057, 883922821, 882413955, 880896488, 879370444, 877835851, 876292736,
  874741125, 873181045, 871612523, 870035587, 868450263, 866856578, 865254561, 863644237, 862025636, 860398783,
  858763708, 857120437, 855468998, 853809419, 852141728, 850465953, 848782122, 847090262, 845390402, 843682569,
  841966793, 840243100, 838511519, 836772079, 835024808, 833269734, 831506885, 829736289, 827957976, 826171973,
  824378309, 822577012, 820768110, 818951633, 817127608, 815296065, 813457031, 811610535, 809756606, 807895271,
  806026560, 804150502, 802267123, 800376454, 798478523, 796573357, 794660986, 792741438, 790814742, 788880925,
  786940017, 784992045, 783037038, 781075025, 779106034, 777130093, 775147230, 773157474, 771160854, 769157396,
  767147130, 765130084, 763106285, 761075762, 759038544, 756994657, 754944130, 752886991, 750823269, 748752990,
  746676183, 744592875, 742503095, 740406870, 738304227, 736195195, 734079801, 731958072, 729830036, 727695721,
  725555154, 723408362, 721255372, 719096213, 716930910, 714759492, 712581985, 710398416, 708208812, 706013201,
  703811609, 701604062, 699390589, 697171214, 694945966, 692714870, 690477954, 688235243, 685986763, 683732542,
  681472606, 679206980, 676935709, 674658836, 672376403, 670088455, 667795032, 665496178, 663191934, 660882341,
  658567441, 656247275, 653921883, 651591305, 649255581, 646914750, 644568853, 642217927, 639862013, 637501147,
  635135368, 632764714, 630389223, 628008931, 625623875, 623234093, 620839620, 618440493, 616036748, 613628419,
  611215542, 608798153, 606376285, 603949974, 601519254, 599084157, 596644719, 594200972, 591752950, 589300686,
  586844212, 584383560, 581918763, 579449852, 576976860, 574499817, 572018755, 569533704, 567044696, 564551761,
  562054929, 559554230, 557049693, 554541349, 552029226, 549513354, 546993761, 544470477, 541943528, 539412945,
  536878754, 534340983, 531799661, 529254813, 526706468, 524154652, 521599392, 519040715, 516478646, 513913212,
  511344439, 508772352, 506196977, 503618339, 501036463, 498451374, 495863098, 493271657, 490677078, 488079383,
  485478598, 482874744, 480267847, 477657930, 475045016, 472429127, 469810288, 467188519, 464563845, 461936287,
  459305868, 456672609, 454036533, 451397661, 448756014, 446111615, 443464483, 440814641, 438162108, 435506907,
  432849056, 430188577, 427525490, 424859815, 422191571, 419520779, 416847459, 414171628, 411493308, 408812517,
  406129273, 403443597, 400755506, 398065020, 395372156, 392676933, 389979369, 387279482, 384577290, 381872811,
  379166062, 376457061, 373745825, 371032371, 368316716, 365598878, 362878872, 360156717, 357432427, 354706020,
  351977513, 349249006, 346520499, 343791992, 341063485, 338334978, 335606471, 332877964, 330149457, 327420950,
  324692443, 321963936, 319235429, 316506922, 313778415, 311049908, 308321401, 305592894, 302864387, 300135880,
  297407372, 294678864, 291950356, 289221848, 286493340, 283764832, 281036324, 278307816, 275579308, 272850800,
  270122292, 267393784, 264665276, 261936768, 259208260, 256479752, 253751244, 251022736, 248294228, 245565720,
  242837212, 240108704, 237380196, 234651688, 231923180, 229194672, 226466164, 223737656, 221009148, 218280640,
  215552132, 212823624, 210095116, 207366608, 204638100, 201909592, 199181084, 196452576, 193724068, 190995560,
  188267052, 185538544, 182810036, 180081528, 177353020, 174624512, 171896004, 169167496, 166438988, 163710480,
  160981972, 158253464, 155524956, 152796448, 150067940, 147339432, 144610924, 141882416, 139153908, 136425400,
  133696892, 130968384, 128239876, 125511368, 122782860, 120054352, 117325844, 114597336, 111868828, 109140320,
  106411812, 103683304, 100954796, 98226288, 95497780, 92769272, 90040764, 87312256, 84583748, 81855240,
  79126732, 76398224, 73669716, 70941208, 68212700, 65484192, 62755684, 60027176, 57298668, 54570160,
  51841652, 49113144, 46384636, 43656128, 40927620, 38199112, 35470604, 32742096, 30013588, 27285080,
  24556572, 21828064, 19099556, 16371048, 13642540, 10914032, 8185524, 5457016, 2728508, 0]

private def u130 : List Nat :=
[0, 338055512, 675391518, 1012008019, 1347905015, 1683082505, 2017540490, 2351278971, 2684297946, 3016597415,
  3348177379, 3679037838, 4009178791, 4338600240, 4667302183, 4995284620, 5322547552, 5649090978, 5974914899, 6300019316,
  6624404226, 6948069631, 7271015530, 7593241924, 7914748812, 8235536196, 8555604073, 8874952445, 9193581311, 9511490672,
  9828680527, 10145150877, 10460901722, 10775933061, 11090244894, 11403837222, 11716710044, 12028863361, 12340297173, 12651011479,
  12961006280, 13270281575, 13578837365, 13886673649, 14193790428, 14500187703, 14805865472, 15110823735, 15415062493, 15718581746,
  16021381494, 16323461738, 16624822476, 16925463709, 17225385437, 17524587660, 17823070378, 18120833591, 18417877300, 18714201504,
  19009806203, 19304691397, 19598857087, 19892303272, 20185029953, 20477037130, 20768324802, 21058892969, 21348741632, 21637870791,
  21926280445, 22213970596, 22500941242, 22787192384, 23072724021, 23357536154, 23641628783, 23925001908, 24207655530, 24489589647,
  24770804260, 25051299369, 25331074974, 25610131074, 25888467670, 26166084763, 26442982351, 26719160435, 26994619015, 27269358091,
  27543377663, 27816677730, 28089258294, 28361119353, 28632260908, 28902682958, 29172385504, 29441368545, 29709632082, 29977176115,
  30244000643, 30510105666, 30775491184, 31040157197, 31304103705, 31567330708, 31829838206, 32091626200, 32352694688, 32613043670,
  32872673147, 33131583118, 33389773583, 33647244543, 33903995998, 34160027946, 34415340388, 34669933324, 34923806753, 35176960676,
  35429395093, 35681110004, 35932105407, 36182381304, 36431937694, 36680774577, 36928891953, 37176289822, 37422968184, 37668927040,
  37914166387, 38158686227, 38402486560, 38645567385, 38887928703, 39129570513, 39370492816, 39610695612, 39850178900, 40088942680,
  40326986953, 40564311718, 40800916976, 41036802726, 41271968969, 41506415706, 41740142934, 41973150655, 42205438869, 42437007576,
  42667856776, 42897986469, 43127396656, 43356087337, 43584058511, 43811310179, 44037842341, 44263654997, 44488748147, 44713121792,
  44936775932, 45159710568, 45381925698, 45603421323, 45824197444, 46044254061, 46263591174, 46482208784, 46700106891, 46917285495,
  47133744597, 47349484196, 47564504292, 47778804886, 47992385979, 48205247570, 48417389660, 48628812249, 48839515338, 49049498927,
  49258763015, 49467307603, 49675132691, 49882238279, 50088624367, 50294290956, 50499238046, 50703465636, 50906973728, 51109762320,
  51311831413, 51513181007, 51713811102, 51913721698, 52112912795, 52311384392, 52509136490, 52706169088, 52902482188, 53098075787,
  53292949886, 53487104485, 53680539583, 53873255181, 54065251278, 54256527873, 54447084967, 54636922559, 54826040649, 55014439236,
  55202118319, 55389077899, 55575317975, 55760838546, 55945639612, 56129721172, 56313083226, 56495725774, 56677648816, 56858852349,
  57039336374, 57219100890, 57398145897, 57576471394, 57754077381, 57930963857, 58107130821, 58282578273, 58457306213, 58631314641,
  58804603554, 58977172953, 59149022837, 59320153206, 59490564060, 59660255398, 59829227219, 59997479523, 60165012310, 60331825580,
  60497919333, 60663293567, 60827948283, 60991883480, 61155099159, 61317595319, 61479371960, 61640429083, 61800766687, 61960384772,
  62119283338, 62277462386, 62434921917, 62591661928, 62747682422, 62902983398, 63057564858, 63211426801, 63364569228, 63516992140,
  63668695537, 63819679420, 63969943790, 64119488647, 64268313993, 64416419829, 64563806155, 64710472972, 64856420281, 65001648084,
  65146156382, 65289945176, 65433014467, 65575364257, 65716994547, 65857905338, 65998096632, 66137568430, 66276320734, 66414353546,
  66551666866, 66688260696, 66824135038, 66959289894, 67093725264, 67227441151, 67360437556, 67492714481, 67624271926, 67755109894,
  67885228386, 68014627403, 68143306946, 68271267016, 68398507614, 68525028743, 68650830401, 68775912589, 68900275309, 69023918560,
  69146842343, 69269046658, 69390531504, 69511296882, 69631342791, 69750669230, 69869276199, 69987163696, 70104331721, 70220780272,
  70336509348, 70451518947, 70565809069, 70679379709, 70792230867, 70904362540, 71015774727, 71126467424, 71236440629, 71345694340,
  71454228553, 71562043266, 71669138476, 71775514180, 71881170375, 71986107058, 72090324225, 72193821873, 72296599999, 72398658600,
  72499997672, 72600617212, 72700517217, 72799697685, 72898158610, 72995899990, 73092921822, 73189224103, 73284806830, 73379670001,
  73473813612, 73567237661, 73659942145, 73751927061, 73843192408, 73933738183, 74023564385, 74112671011, 74201058060, 74288725531,
  74375673422, 74461901732, 74547410461, 74632199608, 74716269172, 74799619154, 74882249553, 74964160370, 75045351606, 75125823262,
  75205575339, 75284607839, 75362920762, 75440514111, 75517387888, 75593542096, 75668976737, 75743691815, 75817687333, 75890963295,
  75963519705, 76035356566, 76106473884, 76176871663, 76246549908, 76315508625, 76383747819, 76451267496, 76518067662, 76584148323,
  76649509486, 76714151157, 76778073343, 76841276052, 76903759291, 76965523067, 77026567387, 77086892260, 77146497693, 77205383694,
  77263550271, 77320997433, 77377725187, 77433733541, 77489022504, 77543592083, 77597442287, 77650573123, 77702984599, 77754676723,
  77805649502, 77855902943, 77905437053, 77954251839, 78002347306, 78049723461, 78096380309, 78142317855, 78187536103, 78232035058,
  78275814722, 78318875097, 78361216186, 78402837989, 78443740506, 78483923736, 78523387677, 78562132326, 78600157678, 78637463728,
  78674050469, 78709917891, 78745065985, 78779494739, 78813204138, 78846194168, 78878464813, 78910016054, 78940847874, 78970960252,
  79000353169, 79029026604, 79056980535, 79084214940, 79110729797, 79136525084, 79161600778, 79185956857, 79209593298, 79232510079,
  79254707179, 79276184575, 79296942247, 79316980174, 79336298336, 79354896714, 79372775289, 79389934043, 79406372960, 79422092023,
  79437091218, 79451370530, 79464929946, 79477769455, 79489889045, 79501288708, 79511968435, 79521928218, 79531168053, 79539687935,
  79547487860, 79554567827, 79560927836, 79566567888, 79571487985, 79575688132, 79579168334, 79581928598, 79583968933, 79585289349,
  79585889858, 79585770473, 79584931208, 79583372080, 79581093106, 79578094306, 79574375700, 79569937309, 79564779157, 79558901269,
  79552303670, 79544986388, 79536949451, 79528192888, 79518716730, 79508521008, 79497605755, 79485971005, 79473616792, 79460543151,
  79446750118, 79432237731, 79417006026, 79401055042, 79384384818, 79366995391, 79348886803, 79330059092, 79310512299, 79290246463,
  79269261624, 79247557822, 79225135097, 79201993487, 79178133032, 79153553771, 79128255741, 79102238979, 79075503521, 79048049403,
  79019876658, 78990985320, 78961375420, 78931046988, 78900000053, 78868234641, 78835750776, 78802548481, 78768627776, 78733988679,
  78698631205, 78662555366, 78625761171, 78588248626, 78550017733, 78511068493, 78471400900, 78431014944, 78389910613, 78348087889,
  78305546749, 78262287165, 78218309105, 78173612529, 78128197393, 78082063645, 78035211228, 77987640077, 77939350120, 77890341277,
  77840613459, 77790166570, 77739000503, 77687115143, 77634510363, 77581186025, 77527141980, 77472378069, 77416894116, 77360689932,
  77303765313, 77246120039, 77187753872, 77128666591, 77068857994, 77008327897, 76947076131, 76885102544, 76822406999, 76758989381,
  76694849584, 76629987517, 76564403104, 76498096282, 76431067004, 76363315233, 76294840948, 76225644139, 76155724808, 76085082969,
  76013718646, 75941631876, 75868822705, 75795291190, 75721037397, 75646061403, 75570363292, 75493943158, 75416801103, 75338937237,
  75260351678, 75181044550, 75101015984, 75020266120, 74938795102, 74856603080, 74773690211, 74690056655, 74605702578, 74520628150,
  74434833545, 74348318941, 74261084520, 74173130472, 74084456998, 73995064302, 73904952588, 73814122063, 73722572930, 73630305399,
  73537319674, 73443615960, 73349194467, 73254055403, 73158198974, 73061625384, 72964334833, 72866327519, 72767603636, 72668163376,
  72568006926, 72467134470, 72365546185, 72263242244, 72160222816, 72056488063, 71952038142, 71846873202, 71740993389, 71634398842,
  71527089692, 71419066062, 71310328065, 71200875806, 71090709379, 70979828870, 70868234352, 70755925889, 70642903533, 70529167323,
  70414717287, 70299553439, 70183675780, 70067084298, 69949778967, 69831759745, 69713026573, 69593579378, 69473418068, 69352542533,
  69230952648, 69108648266, 68985629221, 68861895328, 68737446379, 68612282145, 68486402374, 68359806791, 68232495096, 68104466963,
  67975722040, 67846259948, 67716080277, 67585182592, 67453566423, 67321231271, 67188176601, 67054401844, 66919906394, 66784689606,
  66648750796, 66512089236, 66374704156, 66236594738, 66097760116, 65958199376, 65817911545, 65676895594, 65535150435, 65392674914,
  65249467808, 65105527821, 64960853579, 64815443623, 64669296401, 64522410263, 64374783446, 64226414071, 64077300119, 63927439422,
  63776829635, 63625468203, 63473357249, 63320498941, 63166895328, 63012548295, 62857459775, 62701631663, 62545066540, 62387765624,
  62229730740, 62070963679, 61911466192, 61751239994, 61590286762, 61428608136, 61266205719, 61103081031, 60939235599, 60774670915,
  60609388430, 60443389559, 60276675679, 60109248081, 59941108065, 59772256894, 59602695793, 59432425947, 59261448453, 59089764418,
  58917374913, 58744280967, 58570483570, 58395983673, 58220782187, 58044879981, 57868277833, 57690976532, 57512976826, 57334279423,
  57154884989, 56974794148, 56794008157, 56612528789, 56430356408, 56247491451, 56063934193, 55879684867, 55694743778, 55509111067,
  55322786828, 55135771843, 54948066107, 54759669568, 54570582126, 54380803633, 54190333891, 53999172653, 53807319751, 53614774835,
  53421537501, 53227607294, 53032983841, 52837666576, 52641654878, 52444948211, 52247545838, 52049447405, 51850652200, 51651159300,
  51450967719, 51250076409, 51048484255, 50846190236, 50643193103, 50439491535, 50235084142, 50029969461, 49824146126, 49617612521,
  49410366949, 49202407636, 48993732987, 48784341194, 48574229962, 48363397323, 48151841123, 47939558938, 47726548562, 47512807342,
  47298332918, 47083122379, 46867172996, 46650481840, 46433045845, 46214861847, 45995926518, 45776236361, 45555787760, 45334576944,
  45112599985, 44889852800, 44666331091, 44442030560, 44216946519, 43991074069, 43764408091, 43536943231, 43308673882, 43079594174,
  42849697949, 42618978744, 42387429768, 42155043963, 41921813773, 41687731223, 41452787886, 41216974833, 40980282582, 40742701047,
  40504219459, 40264826320, 40024509212, 39783254728, 39541048319, 39297874087, 39053714546, 38808550255, 38562359369, 38315116979,
  38066793388, 37817994148, 37568727182, 37318979111, 37068730951, 36817990643, 36566755306, 36315115635, 36062897331, 35810180680,
  35556962669, 35303240246, 35049010316, 34794269740, 34539015336, 34283243879, 34026946193, 33770124865, 33512776529, 33254897766,
  32996485109, 32737535039, 32478037793, 32217995944, 31957405811, 31696263668, 31434565706, 31172301604, 30909473922, 30646078694,
  30382111866, 30117569329, 29852446908, 29586740359, 29320445367, 29053550617, 28786058581, 28517964723, 28249264423, 27979952981,
  27710025616, 27439565234, 27168640213, 26897069215, 26624861852, 26351997844, 26078471693, 25804293184, 25529441230, 25253910038,
  24977788724, 24700976096, 24423465973, 24145252079, 23866327975, 23586687108, 23306322800, 23025245348, 22743430589, 22460871402,
  22177560471, 21893508351, 21608689361, 21323095712, 21036738111, 20749589622, 20461699437, 20173020697, 19883525146, 19593203779,
  19302047318, 19010046267, 18717211736, 18423512813, 18128939218, 17833480410, 17537125508, 17239885824, 16941727344, 16642638211,
  16342606237, 16041653164, 15739749842, 15436830887, 15132936849, 14828041255, 14522106990, 14215159913, 13907139864, 13598082267,
  13287912727, 12976652445, 12664272628, 12350752455, 12036076015, 11720219035, 11403156038, 11084868127, 10765331667, 10444522158,
  10122415876, 9798980509, 9474212023, 9148055086, 8820477869, 8491446814, 8160926187, 7828877793, 7495261852, 7160034810,
  6823151240, 6484561803, 6144225055, 5802069131, 5458032233, 5112047332, 4764040907, 4413932267, 4061632988, 3707044508,
  3350061266, 2990552169, 2628376251, 2263371410, 1895348060, 1524083680, 1149306610, 770685072, 387798599, 0]

private def c169_out : List Nat :=
[0, 316506292, 632376649, 947610788, 1262208428, 1576169287, 1889493086, 2202179546, 2514228387, 2825639332,
  3136412103, 3446546424, 3756042019, 4064898613, 4373115931, 4680693699, 4987631644, 5293929494, 5599586977, 5904603822,
  6208979759, 6512714518, 6815807830, 7118259427, 7420069041, 7721236405, 8021761253, 8321643320, 8620882341, 8919478052,
  9217430189, 9514738490, 9811402693, 10107422537, 10402797760, 10697528103, 10991613307, 11285053113, 11577847264, 11869995502,
  12161497571, 12452353215, 12742562179, 13032124208, 13321039049, 13609306449, 13896926156, 14183897918, 14470221484, 14755896603,
  15040923026, 15325300505, 15609028791, 15892107636, 16174536794, 16456316018, 16737445063, 17017923684, 17297751637, 17576928679,
  17855454566, 18133329057, 18410551910, 18687122884, 18963041739, 19238308236, 19512922136, 19786883200, 20060191192, 20332845874,
  20604847010, 20876194365, 21146887704, 21416926793, 21686311398, 21955041286, 22223116225, 22490535984, 22757300331, 23023409037,
  23288861871, 23553658605, 23817799010, 24081282859, 24344109925, 24606279981, 24867792802, 25128648162, 25388845837, 25648385603,
  25907267237, 26165490517, 26423055220, 26679961125, 26936208012, 27191795661, 27446723852, 27700992367, 27954600988, 28207549497,
  28459837677, 28711465312, 28962432187, 29212738087, 29462382797, 29711366104, 29959687795, 30207347658, 30454345481, 30700681053,
  30946354163, 31191364601, 31435712159, 31679396628, 31922417800, 32164775467, 32406469423, 32647499462, 32887865379, 33127566969,
  33366604028, 33604976352, 33842683739, 34079725986, 34316102891, 34551814254, 34786859875, 35021239553, 35254953090, 35488000287,
  35720380947, 35952094872, 36183141866, 36413521733, 36643234278, 36872279306, 37100656623, 37328366036, 37555407352, 37781780378,
  38007484924, 38232520798, 38456887811, 38680585772, 38903614493, 39125973785, 39347663461, 39568683333, 39789033215, 40008712921,
  40227722266, 40446061065, 40663729134, 40880726290, 41097052350, 41312707131, 41527690453, 41742002134, 41955641993, 42168609851,
  42380905529, 42592528848, 42803479630, 43013757697, 43223362873, 43432294982, 43640553847, 43848139294, 44055051148, 44261289235,
  44466853381, 44671743414, 44875959162, 45079500452, 45282367113, 45484558975, 45686075867, 45886917620, 46087084064, 46286575031,
  46485390352, 46683529860, 46880993387, 47077780767, 47273891834, 47469326421, 47664084364, 47858165497, 48051569656, 48244296677,
  48436346397, 48627718653, 48818413282, 49008430122, 49197769012, 49386429790, 49574412296, 49761716369, 49948341850, 50134288579,
  50319556398, 50504145148, 50688054671, 50871284810, 51053835408, 51235706308, 51416897354, 51597408391, 51777239264, 51956389818,
  52134859900, 52312649355, 52489758031, 52666185775, 52841932435, 53016997860, 53191381898, 53365084399, 53538105213, 53710444191,
  53882101183, 54053076042, 54223368619, 54392978767, 54561906339, 54730151189, 54897713171, 55064592140, 55230787952, 55396300462,
  55561129528, 55725275006, 55888736754, 56051514630, 56213608493, 56375018202, 56535743618, 56695784601, 56855141012, 57013812713,
  57171799567, 57329101436, 57485718184, 57641649675, 57796895774, 57951456347, 58105331259, 58258520377, 58411023568, 58562840700,
  58713971641, 58864416260, 59014174427, 59163246012, 59311630886, 59459328920, 59606339987, 59752663958, 59898300707, 60043250108,
  60187512035, 60331086363, 60473972967, 60616171724, 60757682510, 60898505202, 61038639678, 61178085816, 61316843495, 61454912594,
  61592292993, 61728984572, 61864987213, 62000300796, 62134925203, 62268860317, 62402106021, 62534662197, 62666528729, 62797705502,
  62928192399, 63057989306, 63187096108, 63315512690, 63443238938, 63570274739, 63696619978, 63822274543, 63947238321, 64071511199,
  64195093064, 64317983804, 64440183307, 64561691461, 64682508154, 64802633274, 64922066709, 65040808348, 65158858078, 65276215787,
  65392881364, 65508854696, 65624135671, 65738724176, 65852620098, 65965823323, 66078333738, 66190151229, 66301275681, 66411706979,
  66521445009, 66630489656, 66738840804, 66846498339, 66953462145, 67059732108, 67165308113, 67270190045, 67374377790, 67477871233,
  67580670261, 67682774761, 67784184620, 67884899725, 67984919964, 68084245226, 68182875400, 68280810376, 68378050043, 68474594293,
  68570443018, 68665596110, 68760053462, 68853814968, 68946880522, 69039250020, 69130923359, 69221900436, 69312181149, 69401765396,
  69490653078, 69578844096, 69666338352, 69753135748, 69839236188, 69924639577, 70009345820, 70093354825, 70176666499, 70259280751,
  70341197491, 70422416629, 70502938078, 70582761751, 70661887563, 70740315428, 70818045263, 70895076985, 70971410513, 71047045766,
  71121982664, 71196221129, 71269761083, 71342602450, 71414745154, 71486189121, 71556934277, 71626980549, 71696327865, 71764976153,
  71832925344, 71900175368, 71966726157, 72032577643, 72097729759, 72162182438, 72225935614, 72288989223, 72351343200, 72412997481,
  72473952003, 72534206703, 72593761518, 72652616386, 72710771246, 72768226037, 72824980697, 72881035165, 72936389381, 72991043284,
  73044996814, 73098249910, 73150802511, 73202654557, 73253805987, 73304256739, 73354006752, 73403055965, 73451404314, 73499051737,
  73545998171, 73592243551, 73637787813, 73682630890, 73726772715, 73770213221, 73812952339, 73854989998, 73896326126, 73936960651,
  73976893497, 74016124589, 74054653847, 74092481192, 74129606541, 74166029810, 74201750911, 74236769755, 74271086250, 74304700301,
  74337611809, 74369820673, 74401326788, 74432130045, 74462230332, 74491627532, 74520321524, 74548312182, 74575599376, 74602182968,
  74628062817, 74653238775, 74677710687, 74701478392, 74724541719, 74746900491, 74768554543, 74789503725, 74809747903, 74829286955,
  74848120772, 74866249257, 74883672323, 74900389897, 74916401915, 74931708326, 74946309089, 74960204173, 74973393559, 74985877238,
  74997655210, 75008727487, 75019094089, 75028755046, 75037710397, 75045960191, 75053504485, 75060343346, 75066476848, 75071905075,
  75076628120, 75080646084, 75083959075, 75086567210, 75088470613, 75089669415, 75090163754, 75089953775, 75089039630, 75087421478,
  75085099484, 75082073820, 75078344663, 75073912196, 75068776609, 75062938096, 75056396859, 75049153104, 75041207042, 75032558888,
  75023208864, 75013157197, 75002404117, 74990949859, 74978794661, 74965938766, 74952382420, 74938125874, 74923169381, 74907513198,
  74891157586, 74874102808, 74856349129, 74837896819, 74818746149, 74798897393, 74778350828, 74757106731, 74735165382, 74712527062,
  74689192055, 74665160646, 74640433120, 74615009765, 74588890868, 74562076718, 74534567604, 74506363816, 74477465644, 74447873377,
  74417587306, 74386607720, 74354934909, 74322569161, 74289510764, 74255760009, 74221317190, 74186182599, 74150356528, 74113839266,
  74076631100, 74038732314, 74000143190, 73960864007, 73920895044, 73880236576, 73838888876, 73796852212, 73754126848, 73710713045,
  73666611059, 73621821142, 73576343541, 73530178498, 73483326251, 73435787033, 73387561070, 73338648584, 73289049791, 73238764900,
  73187794116, 73136137639, 73083795661, 73030768367, 72977055935, 72922658534, 72867576327, 72811809468, 72755358103, 72698222370,
  72640402396, 72581898301, 72522710195, 72462838177, 72402282338, 72341042757, 72279119504, 72216512637, 72153222202, 72089248234,
  72024590755, 71959249775, 71893225291, 71826517286, 71759125729, 71691050576, 71622291766, 71552849225, 71482722862, 71411912570,
  71340418225, 71268239686, 71195376792, 71121829365, 71047597208, 70972680102, 70897077808, 70820790066, 70743816594, 70666157085,
  70587811208, 70508778606, 70429058895, 70348651664, 70267556473, 70185772851, 70103300295, 70020138268, 69936286199, 69851743479,
  69766509458, 69680583447, 69593964710, 69506652465, 69418645878, 69329944063, 69240546073, 69150450899, 69059657461, 68968164603,
  68875971083, 68783075565, 68689476601, 68595172612, 68500165464, 68404457367, 68308050678, 68210947184, 68113148648, 68014656787,
  67915473324, 67815599959, 67715038372, 67613790220, 67511857115, 67409240673, 67305942489, 67201964136, 67097307167, 66991973087,
  66885963352, 66779279452, 66671922910, 66563895118, 66455197419, 66345831246, 66235797982, 66125099019, 66013735867, 65901709817,
  65789022108, 65675673989, 65561666743, 65447001575, 65331679668, 65215702183, 65099070260, 64981785017, 64863847581, 64745259057,
  64626020497, 64506132931, 64385597399, 64264414919, 64142586550, 64020113264, 63896995916, 63773235404, 63648832601, 63523788914,
  63398104709, 63271780825, 63144818079, 63017217264, 62888979150, 62760104484, 62630593991, 62500448371, 62369668266, 62238254330,
  62106207193, 61973527460, 61840215714, 61706272511, 61571698348, 61436493734, 61300659152, 61164195062, 61027101897, 60889380026,
  60751029833, 60612051675, 60472445883, 60332212761, 60191352588, 60049865615, 59907752066, 59765012097, 59621645878, 59477653551,
  59333035229, 59187790998, 59041920914, 58895425523, 58748305773, 58600561533, 58452192730, 58303199171, 58153580632, 58003336948,
  57852467830, 57700972956, 57548852534, 57396106172, 57242733443, 57088733886, 56934107004, 56778852264, 56622969098, 56466457000,
  56309315326, 56151543393, 55993140478, 55834105925, 55674438930, 55514138649, 55353204304, 55191634963, 55029429991, 54866588479,
  54703109356, 54538991504, 54374233757, 54208834900, 54042793790, 53876109108, 53708779482, 53540803486, 53372179638, 53202906530,
  53032982563, 52862406077, 52691175348, 52519288792, 52346744662, 52173540833, 51999675434, 51825146448, 51649951649, 51474088978,
  51297556032, 51120350632, 50942470170, 50763912181, 50584674042, 50404753024, 50224146318, 50042850989, 49860863968, 49678182092,
  49494802077, 49310720512, 49125933868, 48940438443, 48754230534, 48567306131, 48379661061, 48191290974, 48002191337, 47812357415,
  47621784266, 47430466718, 47238399362, 47045576528, 46851992332, 46657640500, 46462514429, 46266607156, 46069911324, 45872419140,
  45674122333, 45475012095, 45275079044, 45074313074, 44872703302, 44670237945, 44466904163, 44262687866, 44057573427, 43851543327,
  43644577621, 43436652271, 43228337380, 43019692787, 42810745738, 42601401811, 42391659204, 42181511829, 41970962110, 41760008188,
  41548648182, 41336880193, 41124697912, 40912103791, 40699095870, 40485672166, 40271830678, 40057564861, 39842868085, 39627747392,
  39412209909, 39196235025, 38979815881, 38762969024, 38545687563, 38327974036, 38109850134, 37891280081, 37672256733, 37452782582,
  37232865055, 37012491947, 36791660828, 36570369230, 36348614675, 36126394643, 35903711688, 35680563262, 35456941611, 35232844079,
  35008273254, 34783226447, 34557711579, 34331715267, 34105218525, 33878229291, 33650744682, 33422855390, 33194387112, 32965420132,
  32735951434, 32505977963, 32275496620, 32044504264, 31812997710, 31580973729, 31348423142, 31115348534, 30881746533, 30647613718,
  30412946618, 30177741711, 29941989230, 29705691744, 29468845569, 29231446974, 28993492148, 28754970764, 28515885378, 28276232022,
  28036006635, 27795205105, 27553823253, 27311856830, 27069301516, 26826145992, 26582392726, 26338037175, 26093074715, 25847500641,
  25601310166, 25354586191, 25107397089, 24859561515, 24611089077, 24361959489, 24112167245, 23861722126, 23610603038, 23358804181,
  23106414665, 22853333291, 22599553871, 22345070122, 22089875599, 21833963739, 21577327856, 21319978241, 21061890723, 20803058171,
  20543473261, 20283146539, 20022052316, 19760182792, 19497548666, 19234122989, 18969954945, 18704997664, 18439222879, 18172621573,
  17905184457, 17636902023, 17367785368, 17097803568, 16826946328, 16555203093, 16282562968, 16009037250, 15734591910, 15459215074,
  15182894538, 14905652026, 14627458369, 14348248166, 14068061945, 13786873213, 13504644833, 13221402642, 12937086455, 12651731672,
  12365263872, 12077704227, 11789023918, 11499202090, 11208222802, 10916061746, 10622693409, 10328098855, 10032254409, 9735135529,
  9436718443, 9136970791, 8835888484, 8533416134, 8229521852, 7924172012, 7617330810, 7308959972, 6999019634, 6687466148,
  6374253986, 6059333697, 5742663708, 5424172015, 5103796662, 4781470441, 4457119626, 4130663291, 3802012735, 3471069071,
  3137726348, 2801852995, 2463307449, 2121926840, 1777520560, 1429864655, 1078685317, 723647185, 364322631, 0]

private def c170_out : List Nat :=
[0, 284848699, 569095406, 852740080, 1135782680, 1418223165, 1700061495, 1981297629, 2261931527, 2541963148,
  2821392452, 3100219399, 3378443949, 3656066062, 3933085699, 4209502820, 4485317385, 4760529355, 5035138691, 5309145354,
  5582549305, 5855350505, 6127548916, 6399144499, 6670137215, 6940527027, 7210313896, 7479497784, 7748078654, 8016056467,
  8283431187, 8550202775, 8816371195, 9081936409, 9346898381, 9611257073, 9875012449, 10138164472, 10400713106, 10662658315,
  10924000063, 11184738313, 11444873030, 11704404179, 11963331724, 12221655629, 12479375859, 12736492380, 12993005156, 13248914153,
  13504219336, 13758920671, 14013018124, 14266511660, 14519401246, 14771686848, 15023368432, 15274445964, 15524919412, 15774788742,
  16024053922, 16272714918, 16520771698, 16768224229, 17015072479, 17261316416, 17506956008, 17751991223, 17996422029, 18240248394,
  18483470287, 18726087677, 18968100533, 19209508823, 19450312517, 19690511584, 19930105993, 20169095714, 20407480717, 20645260972,
  20882436448, 21119007116, 21354972946, 21590333908, 21825089973, 22059241111, 22292787293, 22525728490, 22758064673, 22989795813,
  23220921881, 23451442849, 23681358688, 23910669369, 24139374864, 24367475144, 24594970181, 24821859947, 25048144414, 25273823553,
  25498897337, 25723365738, 25947228727, 26170486277, 26393138361, 26615184950, 26836626017, 27057461534, 27277691473, 27497315807,
  27716334509, 27934747551, 28152554906, 28369756547, 28586352446, 28802342576, 29017726910, 29232505421, 29446678082, 29660244867,
  29873205748, 30085560699, 30297309692, 30508452702, 30718989701, 30928920663, 31138245562, 31346964372, 31555077066, 31762583618,
  31969484002, 32175778193, 32381466164, 32586547890, 32791023345, 32994892504, 33198155341, 33400811831, 33602861949, 33804305670,
  34005142969, 34205373821, 34404998202, 34604016087, 34802427452, 35000232273, 35197430526, 35394022188, 35590007234, 35785385641,
  35980157386, 36174322446, 36367880797, 36560832417, 36753177284, 36944915375, 37136046668, 37326571141, 37516488772, 37705799540,
  37894503423, 38082600401, 38270090452, 38456973556, 38643249692, 38828918840, 39013980980, 39198436093, 39382284159, 39565525158,
  39748159072, 39930185882, 40111605569, 40292418116, 40472623504, 40652221716, 40831212734, 41009596541, 41187373120, 41364542454,
  41541104527, 41717059323, 41892406826, 42067147021, 42241279892, 42414805424, 42587723603, 42760034414, 42931737843, 43102833877,
  43273322501, 43443203703, 43612477469, 43781143787, 43949202644, 44116654028, 44283497927, 44449734330, 44615363225, 44780384602,
  44944798449, 45108604756, 45271803513, 45434394710, 45596378338, 45757754387, 45918522847, 46078683710, 46238236967, 46397182610,
  46555520631, 46713251022, 46870373775, 47026888883, 47182796338, 47338096134, 47492788263, 47646872720, 47800349497, 47953218589,
  48105479989, 48257133692, 48408179692, 48558617984, 48708448562, 48857671421, 49006286556, 49154293962, 49301693634, 49448485567,
  49594669757, 49740246199, 49885214888, 50029575820, 50173328990, 50316474394, 50459012028, 50600941887, 50742263967, 50882978263,
  51023084770, 51162583484, 51301474400, 51439757513, 51577432818, 51714500310, 51850959984, 51986811834, 52122055854, 52256692038,
  52390720380, 52524140873, 52656953510, 52789158284, 52920755187, 53051744211, 53182125347, 53311898586, 53441063919, 53569621335,
  53697570823, 53824912372, 53951645970, 54077771604, 54203289260, 54328198924, 54452500581, 54576194215, 54699279811, 54821757353,
  54943626824, 55064888207, 55185541484, 55305586639, 55425023654, 55543852512, 55662073195, 55779685685, 55896689964, 56013086015,
  56128873821, 56244053364, 56358624627, 56472587593, 56585942245, 56698688567, 56810826542, 56922356155, 57033277390, 57143590232,
  57253294667, 57362390680, 57470878258, 57578757387, 57686028055, 57792690250, 57898743960, 58004189175, 58109025884, 58213254077,
  58316873745, 58419884880, 58522287475, 58624081522, 58725267015, 58825843949, 58925812319, 59025172121, 59123923351, 59222066008,
  59319600089, 59416525594, 59512842523, 59608550877, 59703650657, 59798141866, 59892024507, 59985298584, 60077964102, 60170021067,
  60261469486, 60352309366, 60442540716, 60532163545, 60621177862, 60709583679, 60797381007, 60884569859, 60971150249, 61057122190,
  61142485698, 61227240788, 61311387477, 61394925783, 61477855723, 61560177317, 61641890585, 61722995546, 61803492223, 61883380637,
  61962660811, 62041332768, 62119396532, 62196852128, 62273699582, 62349938919, 62425570167, 62500593352, 62575008503, 62648815648,
  62722014817, 62794606039, 62866589344, 62937964763, 63008732328, 63078892070, 63148444020, 63217388212, 63285724678, 63353453451,
  63420574565, 63487088053, 63552993950, 63618292289, 63682983104, 63747066430, 63810542301, 63873410752, 63935671817, 63997325530,
  64058371925, 64118811037, 64178642900, 64237867547, 64296485012, 64354495328, 64411898528, 64468694644, 64524883709, 64580465753,
  64635440808, 64689808904, 64743570070, 64796724335, 64849271727, 64901212273, 64952545999, 65003272931, 65053393092, 65102906506,
  65151813194, 65200113177, 65247806475, 65294893105, 65341373083, 65387246424, 65432513141, 65477173245, 65521226746, 65564673651,
  65607513966, 65649747695, 65691374838, 65732395395, 65772809361, 65812616731, 65851817497, 65890411646, 65928399165, 65965780036,
  66002554239, 66038721749, 66074282540, 66109236581, 66143583837, 66177324271, 66210457839, 66242984495, 66274904188, 66306216861,
  66336922455, 66367020903, 66396512134, 66425396071, 66453672632, 66481341728, 66508403263, 66534857135, 66560703234, 66585941443,
  66610571636, 66634593679, 66658007427, 66680812745, 66703009508, 66724597601, 66745576921, 66765947375, 66785708876, 66804861347,
  66823404718, 66841338928, 66858663922, 66875379654, 66891486085, 66906983184, 66921870925, 66936149291, 66949818271, 66962877861,
  66975328063, 66987168885, 66998400342, 67009022455, 67019035250, 67028438759, 67037233019, 67045418075, 67052993976, 67059960777,
  67066318537, 67072067321, 67077207199, 67081738244, 67085660534, 67088974152, 67091679185, 67093775723, 67095263860, 67096143695,
  67096415329, 67096078868, 67095134420, 67093582098, 67091422016, 67088654293, 67085279050, 67081296410, 67076706499, 67071509448,
  67065705388, 67059294452, 67052276775, 67044652494, 67036421748, 67027584677, 67018141423, 67008092129, 66997436940, 66986176002,
  66974309461, 66961837465, 66948760162, 66935077700, 66920790229, 66905897898, 66890400857, 66874299255, 66857593242, 66840282967,
  66822368579, 66803850226, 66784728055, 66765002213, 66744672847, 66723740101, 66702204119, 66680065043, 66657323013, 66633978169,
  66610030648, 66585480585, 66560328113, 66534573366, 66508216482, 66481257594, 66453696834, 66425534330, 66396770206, 66367404583,
  66337437578, 66306869304, 66275699874, 66243929394, 66211557968, 66178585694, 66145012665, 66110838969, 66076064689, 66040689903,
  66004714683, 65968139096, 65930963202, 65893187055, 65854810704, 65815834191, 65776257551, 65736080813, 65695303999, 65653927127,
  65611950205, 65569373233, 65526196205, 65482419104, 65438041907, 65393064581, 65347487084, 65301309365, 65254531363, 65207153009,
  65159174222, 65110594911, 65061414975, 65011634302, 64961252770, 64910270244, 64858686577, 64806501610, 64753715172, 64700327077,
  64646337128, 64591745113, 64536550805, 64480753964, 64424354334, 64367351643, 64309745604, 64251535912, 64192722246, 64133304267,
  64073281617, 64012653920, 63951420779, 63889581778, 63827136479, 63764084424, 63700425131, 63636158095, 63571282785, 63505798646,
  63439705095, 63373001522, 63305687287, 63237761721, 63169224122, 63100073754, 63030309847, 62959931594, 62888938147, 62817328618,
  62745102073, 62672257533, 62598793968, 62524710294, 62450005368, 62374677985, 62298726870, 62222150672, 62144947956, 62067117193,
  61988656744, 61909564838, 61829842908, 61749492369, 61668514980, 61586912648, 61504686716, 61421838506, 61338369297, 61254280376,
  61169573011, 61084248451, 60998307926, 60911752623, 60824583735, 60736802438, 60648409888, 60559407224, 60469795538, 60379575877,
  60288749325, 60197316999, 60105279890, 60012638943, 59919395193, 59825549630, 59731103252, 59636057179, 59540412315, 59444169515,
  59347329645, 59249893609, 59151862234, 59053236328, 58954016680, 58854204058, 58753799213, 58652802905, 58551215876, 58449038816,
  58346272397, 58242917302, 58138974194, 58034443778, 57929326677, 57823623398, 57717334493, 57610460492, 57503002457, 57394960417,
  57286334874, 57177126310, 57067335184, 56956961936, 56846006984, 56734470725, 56622353535, 56509655734, 56396377654, 56282519607,
  56168081881, 56053064744, 55937468440, 55821293156, 55704539091, 55587206422, 55469295303, 55350805865, 55231738177, 55112092323,
  54991868362, 54871066331, 54749686241, 54627728078, 54505191805, 54382077358, 54258384607, 54134113438, 54009263711, 53883835258,
  53757827887, 53631241376, 53504075995, 53376332412, 53248010226, 53119109094, 52989628556, 52859568123, 52728927365, 52597705731,
  52465902639, 52333518036, 52200551272, 52067001666, 51932868503, 51798151034, 51662848477, 51526960015, 51390484896, 51253422230,
  51115771091, 50977530515, 50838699605, 50699277320, 50559262577, 50418654364, 50277451516, 50135653163, 49993258166, 49850265226,
  49706672998, 49562480091, 49417685066, 49272286558, 49126283027, 48979672883, 48832454482, 48684626126, 48536186194, 48387132874,
  48237464295, 48087178525, 47936273771, 47784748079, 47632599122, 47479824825, 47326422969, 47172391130, 47017727051, 46862428132,
  46706491999, 46549915853, 46392697036, 46234832737, 46076320037, 45917155942, 45757337332, 45596860956, 45435723470, 45273921410,
  45111451189, 44948309101, 44784491271, 44619993824, 44454812580, 44288943197, 44122381161, 43955121774, 43787160140, 43618491157,
  43449109497, 43279009596, 43108185630, 42936631567, 42764340985, 42591307137, 42417522918, 42242980834, 42067672957, 41891590884,
  41714725681, 41537067842, 41358607144, 41179332591, 40999232293, 40818293310, 40636501459, 40453841032, 40270294438, 40085841677,
  39900458678, 39714687878, 39528527537, 39342037494, 39155244995, 38968055618, 38780467561, 38592474736, 38404079567, 38215280195,
  38026074739, 37836461300, 37646433569, 37455993998, 37265140627, 37073871473, 36882184535, 36690073268, 36497531042, 36304564899,
  36111181966, 35917361632, 35723097038, 35528404731, 35333277820, 35137718843, 34941749491, 34745333988, 34548465190, 34351145589,
  34153382612, 33955164054, 33756487485, 33557350437, 33357750432, 33157684950, 32957156545, 32756162669, 32554695568, 32352752586,
  32150336311, 31947444054, 31744083736, 31540241974, 31335899782, 31131065098, 30925735039, 30720000297, 30513686569, 30306874139,
  30099559991, 29891741070, 29683414277, 29474576471, 29265224467, 29055355036, 28844958999, 28634038941, 28422591490, 28210613225,
  27998100675, 27785050318, 27571452387, 27357309451, 27142617825, 26927373780, 26711573504, 26495206670, 26278275834, 26060777028,
  25842706191, 25624059211, 25404831909, 25185020036, 24964619272, 24743618297, 24522019581, 24299818580, 24077010670, 23853591146,
  23629555221, 23404985796, 23179951244, 22954270220, 22727952332, 22500977294, 22273339600, 22045049031, 21816084493, 21586440186,
  21356205220, 21125278396, 20893653526, 20661324327, 20428284354, 20194527044, 19960045711, 19724850646, 19488917678, 19252239676,
  19014809316, 18776637144, 18537697471, 18297982497, 18057502920, 17816231793, 17574218299, 17331415567, 17087795332, 16843348576,
  16598066010, 16351938126, 16104976021, 15857148771, 15608446081, 15358857396, 15108371821, 14857000653, 14604709862, 14351487576,
  14097321590, 13842233628, 13586194521, 13329138868, 13071107197, 12812073015, 12551999185, 12290911544, 12028749907, 11765549674,
  11501236424, 11235831329, 10969305570, 10701638292, 10432813554, 10162807048, 9891593261, 9619153257, 9345463361, 9070499030,
  8794236494, 8516643392, 8237715635, 7957397835, 7675658103, 7392462813, 7107776161, 6821559873, 6533774085, 6244375149,
  5953317537, 5660551798, 5366036359, 5069699216, 4771478412, 4471306741, 4169110476, 3864808691, 3558312685, 3249523571,
  2938335398, 2624616595, 2308225599, 1988999540, 1666747810, 1341246455, 1012221667, 679338085, 342168081, 0]

private def c171_out : List Nat :=
[0, 281024961, 561453873, 841286721, 1120523491, 1399164168, 1677208738, 1954657187, 2231509501, 2507765665,
  2783425665, 3058489487, 3332957116, 3606828539, 3880103742, 4152782711, 4424865432, 4696351891, 4967242074, 5237535968,
  5507233558, 5776334832, 6044839775, 6312748375, 6580060618, 6846776490, 7112895978, 7378419069, 7643345750, 7907676007,
  8171409828, 8434547199, 8697088108, 8959032542, 9220380488, 9481131933, 9741286864, 10000845269, 10259807136, 10518172452,
  10775941204, 11033113381, 11289688970, 11545667959, 11801050335, 12055836087, 12310025203, 12563617671, 12816613479, 13069012615,
  13320815068, 13572020826, 13822629877, 14072642210, 14322057814, 14570876677, 14819098788, 15066724136, 15313752709, 15560184497,
  15806019489, 16051257674, 16295899040, 16539943578, 16783391276, 17026242124, 17268496111, 17510153227, 17751213461, 17991676802,
  18231543241, 18470812767, 18709485369, 18947561038, 19185039763, 19421921535, 19658206343, 19893894177, 20128985027, 20363478883,
  20597375736, 20830675575, 21063378391, 21295484173, 21526992912, 21757904598, 21988219221, 22217936772, 22447057240, 22675580616,
  22903506890, 23130836053, 23357568094, 23583703004, 23809240772, 24034181389, 24258524845, 24482271130, 24705420234, 24927972147,
  25149926859, 25371284360, 25592044639, 25812207687, 26031773493, 26250742048, 26469113341, 26686887361, 26904064099, 27120643544,
  27336625685, 27552010513, 27766798017, 27980988186, 28194581010, 28407576478, 28619974580, 28831775306, 29042978644, 29253584585,
  29463593117, 29673004230, 29881817914, 30090034157, 30297652950, 30504674281, 30711098140, 30916924517, 31122153401, 31326784781,
  31530818647, 31734254988, 31937093794, 32139335054, 32340978758, 32542024896, 32742473457, 32942324431, 33141577808, 33340233578,
  33538291730, 33735752255, 33932615143, 34128880383, 34324547966, 34519617882, 34714090121, 34907964674, 35101241531, 35293920683,
  35486002121, 35677485835, 35868371817, 36058660057, 36248350546, 36437443276, 36625938238, 36813835424, 37001134825, 37187836433,
  37373940240, 37559446238, 37744354419, 37928664775, 38112377299, 38295491984, 38478008822, 38659927806, 38841248930, 39021972186,
  39202097568, 39381625070, 39560554685, 39738886407, 39916620230, 40093756149, 40270294158, 40446234251, 40621576424, 40796320671,
  40970466988, 41144015369, 41316965811, 41489318309, 41661072859, 41832229457, 42002788099, 42172748782, 42342111503, 42510876258,
  42679043045, 42846611860, 43013582701, 43179955566, 43345730452, 43510907358, 43675486281, 43839467220, 44002850173, 44165635139,
  44327822117, 44489411106, 44650402104, 44810795112, 44970590128, 45129787153, 45288386186, 45446387227, 45603790276, 45760595333,
  45916802399, 46072411474, 46227422558, 46381835653, 46535650759, 46688867877, 46841487007, 46993508151, 47144931310, 47295756485,
  47445983678, 47595612890, 47744644122, 47893077375, 48040912650, 48188149949, 48334789274, 48480830626, 48626274005, 48771119414,
  48915366853, 49059016324, 49202067827, 49344521364, 49486376935, 49627634541, 49768294182, 49908355859, 50047819572, 50186685321,
  50324953106, 50462622926, 50599694781, 50736168669, 50872044589, 51007322539, 51142002517, 51276084521, 51409568548, 51542454594,
  51674742656, 51806432729, 51937524809, 52068018890, 52197914966, 52327213030, 52455913075, 52584015093, 52711519075, 52838425012,
  52964732892, 53090442705, 53215554438, 53340068079, 53463983616, 53587301034, 53710020320, 53832141459, 53953664437, 54074589239,
  54194915849, 54314644253, 54433774435, 54552306379, 54670240069, 54787575490, 54904312626, 55020451461, 55135991980, 55250934167,
  55365278007, 55479023485, 55592170586, 55704719295, 55816669597, 55928021479, 56038774926, 56148929926, 56258486465, 56367444530,
  56475804109, 56583565190, 56690727762, 56797291815, 56903257337, 57008624320, 57113392753, 57217562629, 57321133939, 57424106676,
  57526480833, 57628256403, 57729433382, 57830011764, 57929991545, 58029372721, 58128155290, 58226339250, 58323924599, 58420911336,
  58517299461, 58613088975, 58708279880, 58802872178, 58896865872, 58990260965, 59083057462, 59175255368, 59266854689, 59357855432,
  59448257604, 59538061213, 59627266268, 59715872779, 59803880756, 59891290210, 59978101154, 60064313599, 60149927559, 60234943048,
  60319360081, 60403178673, 60486398840, 60569020599, 60651043967, 60732468962, 60813295603, 60893523909, 60973153899, 61052185594,
  61130619015, 61208454184, 61285691123, 61362329854, 61438370401, 61513812788, 61588657038, 61662903177, 61736551229, 61809601220,
  61882053177, 61953907125, 62025163091, 62095821103, 62165881187, 62235343371, 62304207683, 62372474152, 62440142805, 62507213670,
  62573686776, 62639562152, 62704839826, 62769519826, 62833602181, 62897086919, 62959974068, 63022263656, 63083955711, 63145050261,
  63205547333, 63265446954, 63324749150, 63383453947, 63441561371, 63499071447, 63555984200, 63612299653, 63668017830, 63723138753,
  63777662443, 63831588921, 63884918207, 63937650319, 63989785275, 64041323092, 64092263785, 64142607368, 64192353854, 64241503254,
  64290055579, 64338010836, 64385369033, 64432130174, 64478294263, 64523861301, 64568831287, 64613204219, 64656980091, 64700158897,
  64742740627, 64784725270, 64826112811, 64866903232, 64907096514, 64946692634, 64985691566, 65024093281, 65061897747, 65099104928,
  65135714784, 65171727273, 65207142347, 65241959955, 65276180042, 65309802548, 65342827409, 65375254555, 65407083911, 65438315398,
  65468948931, 65498984418, 65528421762, 65557260858, 65585501596, 65613143858, 65640187518, 65666632442, 65692478487, 65717725500,
  65742373339, 65766421869, 65789870964, 65812720509, 65834970401, 65856620545, 65877670853, 65898121245, 65917971650, 65937222003,
  65955872247, 65973922332, 65991372215, 66008221860, 66024471239, 66040120328, 66055169112, 66069617581, 66083465731, 66096713564,
  66109361089, 66121408320, 66132855275, 66143701980, 66153948465, 66163594765, 66172640922, 66181086982, 66188932996, 66196179019,
  66202825112, 66208871339, 66214317768, 66219164472, 66223411527, 66227059013, 66230107014, 66232555617, 66234404912, 66235654994,
  66236305959, 66236357907, 66235810942, 66234665170, 66232920699, 66230577640, 66227636105, 66224096213, 66219958082, 66215221831,
  66209887581, 66203955455, 66197425579, 66190298079, 66182573082, 66174250718, 66165331116, 66155814407, 66145700723, 66134990197,
  66123682961, 66111779150, 66099278896, 66086182334, 66072489597, 66058200820, 66043316136, 66027835678, 66011759579, 65995087970,
  65977820984, 65959958750, 65941501398, 65922449056, 65902801851, 65882559909, 65861723353, 65840292305, 65818266886, 65795647213,
  65772433403, 65748625573, 65724223842, 65699228327, 65673639142, 65647456397, 65620680199, 65593310651, 65565347852, 65536791898,
  65507642883, 65477900897, 65447566025, 65416638348, 65385117941, 65353004874, 65320299212, 65287001015, 65253110337, 65218627227,
  65183551727, 65147883874, 65111623699, 65074771226, 65037326472, 64999289448, 64960660159, 64921438603, 64881624772, 64841218649,
  64800220208, 64758629416, 64716446232, 64673670605, 64630302477, 64586341778, 64541788430, 64496642346, 64450903428, 64404571569,
  64357646649, 64310128540, 64262017103, 64213312186, 64164013625, 64114121244, 64063634855, 64012554257, 63960879235, 63908609561,
  63855744993, 63802285273, 63748230130, 63693579277, 63638332410, 63582489209, 63526049338, 63469012442, 63411378148, 63353146065,
  63294315782, 63234886868, 63174858872, 63114231320, 63053003717, 62991175544, 62928746257, 62865715287, 62802082039, 62737845889,
  62673006186, 62607562248, 62541513361, 62474858779, 62407597720, 62339729366, 62271252859, 62202167301, 62132471750, 62062165216,
  61991246661, 61919714994, 61847569064, 61774807659, 61701429499, 61627433228, 61552817407, 61477580502, 61401720874, 61325236750,
  61248129526, 61170400577, 61092051261, 61013083278, 60933498477, 60853298144, 60772483547, 60691055912, 60609016471, 60526366437,
  60443107007, 60359239358, 60274764625, 60189683949, 60103998454, 60017709246, 59930817412, 59843323994, 59755229990, 59666536434,
  59577244394, 59487354812, 59396868585, 59305786700, 59214110099, 59121839734, 59028976677, 58935521785, 58841475868, 58746839746,
  58651614278, 58555800246, 58459398413, 58362409524, 58264834305, 58166673462, 58067927713, 57968597757, 57868684242, 57768187799,
  57667109068, 57565448671, 57463207272, 57360385454, 57256983684, 57153002474, 57048442316, 56943304228, 56837588205, 56731294709,
  56624424184, 56516977052, 56408953715, 56300354555, 56191179932, 56081430185, 55971105598, 55860206468, 55748733071, 55636685661,
  55524064470, 55410869709, 55297101530, 55182760099, 55067845559, 54952358032, 54836297615, 54719664346, 54602458276, 54484679433,
  54366327822, 54247403424, 54127906194, 54007836063, 53887192938, 53765976660, 53644187085, 53521824043, 53398887339, 53275376751,
  53151292030, 53026633414, 52901401539, 52775595977, 52649216358, 52522262197, 52394732978, 52266628246, 52137947425, 52008689909,
  51878855617, 51748443875, 51617453978, 51485885189, 51353736736, 51221007813, 51087697582, 50953805268, 50819329960, 50684270710,
  50548626533, 50412396512, 50275579585, 50138174649, 50000180672, 49861596470, 49722421153, 49582653563, 49442292382, 49301336248,
  49159783753, 49017633441, 48874883929, 48731533662, 48587581034, 48443024386, 48297862005, 48152092255, 48005713310, 47858723285,
  47711120234, 47562902351, 47414067670, 47264613852, 47114538811, 46963840317, 46812515936, 46660563399, 46507980099, 46354763651,
  46200911249, 46046420227, 45891287766, 45735510941, 45579086752, 45422012074, 45264283650, 45105898133, 44946852056, 44787141830,
  44626763746, 44465713929, 44303988502, 44141583287, 43978493944, 43814715962, 43650244646, 43485075106, 43319202247, 43152620748,
  42985325053, 42817309350, 42648567617, 42479093447, 42308880107, 42137920512, 41966207186, 41793732223, 41620487246, 41446463348,
  41271651055, 41096040178, 40919619760, 40742377956, 40564301876, 40385377394, 40205588868, 40024918784, 39843347230, 39660850250,
  39477967200, 39294696349, 39111035957, 38927045863, 38742753313, 38558063886, 38372975779, 38187482903, 38001587683, 37815288260,
  37628582754, 37441469264, 37253941483, 37066001862, 36877648440, 36688879236, 36499692248, 36310080930, 36120038653, 35929572460,
  35738689476, 35547369091, 35355604446, 35163412089, 34970785127, 34777726100, 34584256698, 34390341145, 34195972296, 34001152644,
  33805889616, 33610171008, 33413994389, 33217357290, 33020257234, 32822691701, 32624663246, 32426169320, 32227202169, 32027759137,
  31827842812, 31627450505, 31426590136, 31225248324, 31023406081, 30821071347, 30618241238, 30415006446, 30211192668, 30006880187,
  29802065989, 29596747017, 29390920174, 29184582318, 28977730264, 28770360782, 28562464695, 28354044586, 28145097084, 27935618768,
  27725606168, 27515055760, 27303957779, 27092314793, 26880123117, 26667379022, 26454078696, 26240211812, 26025780926, 25810782069,
  25595211182, 25379064152, 25162336799, 24945024875, 24727124060, 24508623035, 24289524268, 24069823216, 23849515255, 23628595680,
  23407059704, 23184990229, 22962455626, 22739274552, 22515456613, 22290981525, 22065843781, 21840053162, 21613588574, 21386444217,
  21158709201, 20930282326, 20701157406, 20471328156, 20240788132, 20009530771, 19777549388, 19544854272, 19311421253, 19077243201,
  18842312791, 18606640569, 18370200845, 18132985820, 17895006193, 17656235016, 17416721471, 17176418689, 16935298403, 16693351597,
  16450568981, 16206941046, 15962478890, 15717151589, 15470948848, 15223860112, 14975874487, 14727003269, 14477212428, 14226490092,
  13974824056, 13722236044, 13468696887, 13214141184, 12958609463, 12702075230, 12444501350, 12185913658, 11926251971, 11665551688,
  11403738387, 11140833242, 10876807432, 10611640104, 10345315316, 10077808760, 9809094922, 9539154868, 9267964922, 8995500541,
  8721737954, 8446644802, 8170216995, 7892399145, 7613159362, 7332464022, 7050277319, 6766560981, 6481275143, 6194376157,
  5905818495, 5615552705, 5323537215, 5029700022, 4733979168, 4436307446, 4136611130, 3834809294, 3530813237, 3224524073,
  2915835850, 2604616996, 2290725950, 1973999841, 1654248061, 1331246656, 1004721817, 674338185, 339668131, 0]

private def c172_out : List Nat :=
[0, 280596771, 560598978, 840006602, 1118819623, 1397038021, 1674661778, 1951690875, 2228125292, 2503965011,
  2779210013, 3053860279, 3327915791, 3601376530, 3874242477, 4146513614, 4418189923, 4689271386, 4959757984, 5229649699,
  5498946514, 5767648410, 6035755370, 6303267376, 6570184411, 6836506457, 7102233496, 7367365512, 7631902487, 7895844403,
  8159191244, 8421942993, 8684099633, 8945661147, 9206627519, 9466998732, 9726774770, 9985955616, 10244541254, 10502531668,
  10759926841, 11016726758, 11272931403, 11528540760, 11783554813, 12037973547, 12291796946, 12545024995, 12797657678, 13049694980,
  13301136886, 13551983382, 13802234452, 14051890081, 14300950255, 14549414959, 14797284178, 15044557898, 15291236104, 15537318783,
  15782805920, 16027697501, 16271993512, 16515693939, 16758798768, 17001307986, 17243221578, 17484539531, 17725261832, 17965388467,
  18204919423, 18443854687, 18682194245, 18919938084, 19157086191, 19393638553, 19629595157, 19864955991, 20099721041, 20333890295,
  20567463739, 20800441361, 21032823149, 21264609090, 21495799171, 21726393380, 21956391704, 22185794131, 22414600648, 22642811242,
  22870425902, 23097444614, 23323867367, 23549694148, 23774924944, 23999559743, 24223598532, 24447041299, 24669888031, 24892138716,
  25113793341, 25334851894, 25555314362, 25775180732, 25994450992, 26213125129, 26431203131, 26648684985, 26865570678, 27081860197,
  27297553530, 27512650664, 27727151586, 27941056284, 28154364744, 28367076954, 28579192901, 28790712573, 29001635956, 29211963038,
  29421693806, 29630828248, 29839366350, 30047308100, 30254653485, 30461402492, 30667555109, 30873111323, 31078071122, 31282434492,
  31486201422, 31689371898, 31891945909, 32093923442, 32295304484, 32496089024, 32696277049, 32895868546, 33094863504, 33293261911,
  33491063754, 33688269022, 33884877703, 34080889785, 34276305257, 34471124107, 34665346324, 34858971896, 35052000812, 35244433061,
  35436268632, 35627507514, 35818149696, 36008195167, 36197643917, 36386495936, 36574751213, 36762409738, 36949471501, 37135936493,
  37321804703, 37507076122, 37691750741, 37875828550, 38059309541, 38242193704, 38424481031, 38606171513, 38787265141, 38967761908,
  39147661805, 39326964824, 39505670958, 39683780199, 39861292540, 40038207973, 40214526492, 40390248089, 40565372758, 40739900493,
  40913831287, 41087165135, 41259902030, 41432041967, 41603584940, 41774530944, 41944879974, 42114632025, 42283787093, 42452345173,
  42620306260, 42787670350, 42954437440, 43120607526, 43286180604, 43451156671, 43615535723, 43779317758, 43942502773, 44105090765,
  44267081731, 44428475669, 44589272578, 44749472455, 44909075298, 45068081106, 45226489877, 45384301609, 45541516302, 45698133954,
  45854154564, 46009578132, 46164404656, 46318634136, 46472266572, 46625301963, 46777740308, 46929581608, 47080825862, 47231473070,
  47381523231, 47530976346, 47679832415, 47828091437, 47975753413, 48122818342, 48269286225, 48415157061, 48560430851, 48705107594,
  48849187290, 48992669938, 49135555539, 49277844091, 49419535594, 49560630047, 49701127450, 49841027801, 49980331098, 50119037340,
  50257146526, 50394658653, 50531573719, 50667891721, 50803612656, 50938736521, 51073263312, 51207193025, 51340525655, 51473261197,
  51605399646, 51736940995, 51867885238, 51998232368, 52127982377, 52257135256, 52385690995, 52513649585, 52641011015, 52767775273,
  52893942346, 53019512222, 53144484886, 53268860325, 53392638524, 53515819468, 53638403141, 53760389528, 53881778612, 54002570377,
  54122764807, 54242361885, 54361361594, 54479763918, 54597568839, 54714776341, 54831386406, 54947399018, 55062814161, 55177631818,
  55291851972, 55405474607, 55518499708, 55630927259, 55742757244, 55853989649, 55964624459, 56074661660, 56184101238, 56292943179,
  56401187471, 56508834101, 56615883057, 56722334327, 56828187901, 56933443768, 57038101918, 57142162342, 57245625032, 57348489979,
  57450757176, 57552426616, 57653498294, 57753972203, 57853848339, 57953126698, 58051807277, 58149890072, 58247375082, 58344262306,
  58440551743, 58536243393, 58631337257, 58725833337, 58819731636, 58913032156, 59005734902, 59097839878, 59189347089, 59280256542,
  59370568243, 59460282200, 59549398422, 59637916917, 59725837695, 59813160767, 59899886144, 59986013838, 60071543862, 60156476229,
  60240810953, 60324548049, 60407687532, 60490229418, 60572173723, 60653520465, 60734269662, 60814421332, 60893975494, 60972932168,
  61051291374, 61129053133, 61206217466, 61282784394, 61358753941, 61434126129, 61508900981, 61583078521, 61656658773, 61729641762,
  61802027513, 61873816051, 61945007402, 62015601591, 62085598645, 62154998590, 62223801453, 62292007260, 62359616039, 62426627816,
  62493042619, 62558860474, 62624081409, 62688705450, 62752732624, 62816162958, 62878996479, 62941233213, 63002873186, 63063916424,
  63124362953, 63184212798, 63243465983, 63302122532, 63360182469, 63417645818, 63474512600, 63530782837, 63586456551, 63641533761,
  63696014486, 63749898745, 63803186556, 63855877934, 63907972895, 63959471453, 64010373620, 64060679408, 64110388827, 64159501886,
  64208018592, 64255938950, 64303262964, 64349990635, 64396121964, 64441656949, 64486595586, 64530937868, 64574683788, 64617833334,
  64660386494, 64702343252, 64743703590, 64784467486, 64824634917, 64864205855, 64903180270, 64941558129, 64979339395, 65016524027,
  65053111982, 65089103211, 65124497662, 65159295279, 65193496000, 65227099761, 65260106491, 65292516115, 65324328552, 65355543715,
  65386161513, 65416181848, 65445604614, 65474429701, 65502656989, 65530286352, 65557317655, 65583750755, 65609585499, 65634821743,
  65659459352, 65683498200, 65706938171, 65729779161, 65752021074, 65773663821, 65794707322, 65815151503, 65834996299, 65854241652,
  65872887511, 65890933831, 65908380576, 65925227715, 65941475224, 65957123086, 65972171289, 65986619828, 66000468704, 66013717923,
  66026367498, 66038417446, 66049867790, 66060718559, 66070969787, 66080621513, 66089673782, 66098126643, 66105980149, 66113234359,
  66119889335, 66125945144, 66131401855, 66136259544, 66140518288, 66144178168, 66147239270, 66149701683, 66151565498, 66152830809,
  66153497715, 66153566317, 66153036719, 66151909027, 66150183349, 66147859796, 66144938485, 66141419530, 66137303048, 66132589159,
  66127277984, 66121369645, 66114864267, 66107761974, 66100062894, 66091767154, 66082874883, 66073386210, 66063301265, 66052620179,
  66041343083, 66029470109, 66017001388, 66003937052, 65990277232, 65976022060, 65961171666, 65945726181, 65929685735, 65913050456,
  65895820473, 65877995913, 65859576902, 65840563565, 65820956025, 65800754403, 65779958819, 65758569392, 65736586237, 65714009468,
  65690839200, 65667075551, 65642718635, 65617768564, 65592225446, 65566089385, 65539360483, 65512038837, 65484124541, 65455617687,
  65426518362, 65396826650, 65366542630, 65335666375, 65304197953, 65272137428, 65239484857, 65206240294, 65172403785, 65137975371,
  65102955087, 65067342962, 65031139018, 64994343272, 64956955732, 64918976403, 64880405282, 64841242358, 64801487613, 64761141021,
  64720202547, 64678672148, 64636549773, 64593835362, 64550528845, 64506630142, 64462139166, 64417055818, 64371379989, 64325111560,
  64278250402, 64230796374, 64182749324, 64134109088, 64084875490, 64035048341, 63984627440, 63933612572, 63882003508, 63829800006,
  63777001810, 63723608647, 63669620230, 63615036256, 63559856406, 63504080343, 63447707714, 63390738146, 63333171249, 63275006612,
  63216243806, 63156882380, 63096921862, 63036361758, 62975201550, 62913440696, 62851078629, 62788114755, 62724548453, 62660379073,
  62595605935, 62530228328, 62464245509, 62397656699, 62330461082, 62262657804, 62194245969, 62125224639, 62055592829, 61985349505,
  61914493579, 61843023906, 61770939278, 61698238421, 61624919985, 61550982537, 61476424550, 61401244391, 61325440297, 61249013651,
  61171965818, 61094298144, 61016012317, 60937110172, 60857592984, 60777462012, 60696718471, 60615363583, 60533398552, 60450824565,
  60367642790, 60283854352, 60199460384, 60114462001, 60028860299, 59942656357, 59855851209, 59768445845, 59680441290, 59591838605,
  59502638724, 59412842536, 59322451022, 59231465116, 59139885761, 59047714022, 58954950749, 58861596746, 58767652827, 58673119843,
  58577998571, 58482289768, 58385994172, 58289112504, 58191645464, 58093593765, 57994958100, 57895739112, 57795937426, 57695553678,
  57594588485, 57493042506, 57390916319, 57288210387, 57184925218, 57081061299, 56976619643, 56871600242, 56766003556, 56659830024,
  56553080065, 56445754077, 56337852439, 56229375508, 56120323620, 56010697056, 55900496111, 55789721059, 55678372150, 55566449615,
  55453953662, 55340884442, 55227242118, 55113026833, 54998238706, 54882877834, 54766944252, 54650438012, 54533359140, 54415707640,
  54297483492, 54178686651, 54059317048, 53939374589, 53818859115, 53697770482, 53576108521, 53453873037, 53331063808, 53207680586,
  53083723607, 52959193502, 52834089845, 52708412268, 52582160287, 52455333389, 52327931120, 52199952908, 52071398148, 51942266759,
  51812558070, 51682271380, 51551405954, 51419961025, 51287935791, 51155329417, 51022141131, 50888370027, 50754015162, 50619075555,
  50483550293, 50347438319, 50210738537, 50073449919, 49935571286, 49797101752, 49658040164, 49518385212, 49378135540, 49237289746,
  49095846381, 48953804070, 48811161265, 48667916367, 48524067726, 48379613637, 48234552472, 48088882414, 47942601587, 47795708055,
  47648200020, 47500075525, 47351332244, 47201968100, 47051980874, 46901368144, 46750127653, 46598256806, 46445753230, 46292614132,
  46138836859, 45984418607, 45829356465, 45673647447, 45517288443, 45360276213, 45202607426, 45044278632, 44885286259, 44725626618,
  44565295852, 44404290103, 44242605214, 44080236866, 43917180570, 43753431656, 43588985257, 43423836303, 43257979500, 43091409320,
  42924119979, 42756105486, 42587359466, 42417875220, 42247645698, 42076663462, 41904920647, 41732408918, 41559119413, 41385042706,
  41210168661, 41034486378, 40857984073, 40680648922, 40502466874, 40323422368, 40143497983, 39962673914, 39780926333, 39598794387,
  39416276372, 39233370556, 39050075199, 38866450140, 38682522625, 38498198232, 38313475159, 38128347318, 37942817133, 37756882745,
  37570542273, 37383793818, 37196631072, 37009056485, 36821068098, 36632663928, 36443841974, 36254595691, 36064918449, 35874817290,
  35684299341, 35493343991, 35301944381, 35110117058, 34917855131, 34725161138, 34532056770, 34338506251, 34144502437, 33950047820,
  33755149827, 33559796253, 33363984668, 33167712604, 32970977583, 32773777085, 32576113664, 32377984772, 32179382655, 31980304657,
  31780753366, 31580726093, 31380230759, 31179253981, 30977776773, 30775807073, 30573341998, 30370472240, 30167023496, 29963076050,
  29758626886, 29553672949, 29348211140, 29142238318, 28935751298, 28728746851, 28521215798, 28313160724, 28104578257, 27895464976,
  27685817410, 27475632037, 27264899090, 27053621138, 26841794497, 26629415436, 26416480144, 26202978294, 25988912442, 25774278620,
  25559072767, 25343290771, 25126928453, 24909981564, 24692445784, 24474309794, 24255576062, 24036240045, 23816297119, 23595742579,
  23374571638, 23152867197, 22930697629, 22707881589, 22484428685, 22260318631, 22035545921, 21810120336, 21584020782, 21357241459,
  21129871477, 20901809637, 20673049751, 20443585536, 20213410547, 19982518221, 19750901872, 19518571791, 19285503807, 19051690789,
  18817125413, 18581818225, 18345743536, 18108893546, 17871278954, 17632872811, 17393724301, 17153786554, 16913031303, 16671449531,
  16429031949, 16185769049, 15941671928, 15696709662, 15450871956, 15204148255, 14956527664, 14708021480, 14458595674, 14208238373,
  13956937371, 13704714393, 13451540270, 13197349601, 12942182914, 12686013716, 12428804870, 12170582213, 11911285561, 11650950312,
  11389502046, 11126961935, 10863301160, 10598498866, 10332539112, 10065397590, 9797048787, 9527473767, 9256648855, 8984549509,
  8711151957, 8436423839, 8160361066, 7882908250, 7604033502, 7323703196, 7041881528, 6758530224, 6473609420, 6187075468,
  5898882840, 5608982085, 5317331630, 5023859471, 4728503652, 4431196965, 4131865684, 3830428883, 3526797861, 3220873731,
  2912550542, 2601696723, 2288170711, 1971809636, 1652422890, 1329786519, 1003626715, 673608117, 339303097, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 939 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 809 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117346914 118256580 1000000 tailC_130_1024 809 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 726215333069 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    726215333069 * 909666 ^ 250 ≤ 39 * 1000000 ^ 250 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 39 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 939, (runPrimalTours 939 130 1024 250 (gsInitList180 939)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 939) (b := 130) (epsP := 1024) (s_sub_b := 809) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117346914) (bp := 118256580) (p := 909666) (q := 1000000)
    (D := 1000000000) (A := 726215333069) (B := 39) (t := 250)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 939 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 770) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 939 170 44000 14 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 769) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 939 171 44000 8 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 768) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_all : runPrimalTours 939 172 44000 1 c171_out = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 767) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 939 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 939 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) = 279432581 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 939 W14_D_FIN W14_EPS_172 (runCone 939 w14OuterCone c172_out) = 279432581 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 279432581 D24 (41370668 * 41370668) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 939 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 939 939 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 939 939 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 939, (gsSchedUQ24_180 939 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 939 w14OuterStages = (runPrimalTours 939 172 W14_EPS_172 1 (runPrimalTours 939 171 W14_EPS_172 8 (runPrimalTours 939 170 W14_EPS_172 14 (runPrimalTours 939 169 W14_EPS_172 3 (runPrimalTours 939 130 W14_EPS_PRE 250 (gsInitList180 939)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 939 w14OuterStages = (runPrimalTours 939 172 44000 1 (runPrimalTours 939 171 44000 8 (runPrimalTours 939 170 44000 14 (runPrimalTours 939 169 44000 3 (runPrimalTours 939 130 1024 250 (gsInitList180 939)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 939, (runPrimalTours 939 169 44000 3 (runPrimalTours 939 130 1024 250 (gsInitList180 939))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 939, (runPrimalTours 939 170 44000 14 (runPrimalTours 939 169 44000 3 (runPrimalTours 939 130 1024 250 (gsInitList180 939)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 14 h1 r hr
  have h3 : ∀ r ≤ 939, (runPrimalTours 939 171 44000 8 (runPrimalTours 939 170 44000 14 (runPrimalTours 939 169 44000 3 (runPrimalTours 939 130 1024 250 (gsInitList180 939))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 8 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 939 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 939) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 939) (le_refl 939)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 939) (le_refl 939)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 279432581 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 939 W14_D_FIN W14_EPS_172
            (runCone 939 w14OuterCone (gsSchedUQ24_180 939 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 939 W14_D_FIN W14_EPS_172 (runCone 939 w14OuterCone c172_out) := hmono_n
      _ = 279432581 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((279432581 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((41370668 * 41370668 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
