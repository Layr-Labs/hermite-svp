import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 937` Hermite Multiplier (`gamma = 40622605 / 10000 = 4062.260500`)

Certifies the complete Wave-16 outer schedule (`130x250 -> 169x3 -> 170x17 -> 171x6 -> 172x1` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `278820323` (`gamma_exact = 4062.253526 <= 4062.260500`).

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
def W14_GAMMA_NUM : Nat := 40622605
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 250 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 17 W14_EPS_172
  , .primal 171 6 W14_EPS_172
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
[0, 2364231168, 4723410560, 7077538176, 9426614016, 11770638080, 14109610368, 16443530880, 18772399616, 21096216576,
  23414981760, 25728695168, 28037356800, 30340966656, 32639524736, 34933031040, 37221485568, 39504888320, 41783239296, 44056538496,
  46324785920, 48587981568, 50846125440, 53099217536, 55347257856, 57590246400, 59828183168, 62061068160, 64288901376, 66511682816,
  68729412480, 70942090368, 73149716480, 75352290816, 77549813376, 79742284160, 81929703168, 84112070400, 86289385856, 88461649536,
  90628861440, 92791021568, 94948129920, 97100186496, 99247191296, 101389144320, 103526045568, 105657895040, 107784692736, 109906438656,
  112023132800, 114134775168, 116241365760, 118342904576, 120439391616, 122530826880, 124617210368, 126698542080, 128774822016, 130846050176,
  132912226560, 134973351168, 137029424000, 139080445056, 141126414336, 143167331840, 145203197568, 147234011520, 149259773696, 151280484096,
  153296142720, 155306749568, 157312304640, 159312807936, 161308259456, 163298659200, 165284007168, 167264303360, 169239547776, 171209740416,
  173174881280, 175134970368, 177090007680, 179039993216, 180984926976, 182924808960, 184859639168, 186789417600, 188714144256, 190633819136,
  192548442240, 194458013568, 196362533120, 198262000896, 200156416896, 202045781120, 203930093568, 205809354240, 207683563136, 209552720256,
  211416825600, 213275879168, 215129880960, 216978830976, 218822729216, 220661575680, 222495370368, 224324113280, 226147804416, 227966443776,
  229780031360, 231588567168, 233392051200, 235190483456, 236983863936, 238772192640, 240555469568, 242333694720, 244106868096, 245874989696,
  247638059520, 249396077568, 251149043840, 252896958336, 254639821056, 256377632000, 258110391168, 259838098560, 261560754176, 263278358016,
  264990910080, 266698410368, 268400858880, 270098255616, 271790600576, 273477893760, 275160135168, 276837324800, 278509462656, 280176548736,
  281838583040, 283495565568, 285147496320, 286794375296, 288436202496, 290072977920, 291704701568, 293331373440, 294952993536, 296569561856,
  298181078400, 299787543168, 301388956160, 302985317376, 304576626816, 306162884480, 307744090368, 309320244480, 310891346816, 312457397376,
  314018396160, 315574343168, 317125238400, 318671081856, 320211873536, 321747613440, 323278301568, 324803937920, 326324522496, 327840055296,
  329350536320, 330855965568, 332356343040, 333851668736, 335341942656, 336827164800, 338307335168, 339782453760, 341252520576, 342717535616,
  344177498880, 345632410368, 347082270080, 348527078016, 349966834176, 351401538560, 352831191168, 354255792000, 355675341056, 357089838336,
  358499283840, 359903677568, 361303019520, 362697309696, 364086548096, 365470734720, 366849869568, 368223952640, 369592983936, 370956963456,
  372315891200, 373669767168, 375018591360, 376362363776, 377701084416, 379034753280, 380363370368, 381686935680, 383005449216, 384318910976,
  385627320960, 386930679168, 388228985600, 389522240256, 390810443136, 392093594240, 393371693568, 394644741120, 395912736896, 397175680896,
  398433573120, 399686413568, 400934202240, 402176939136, 403414624256, 404647257600, 405874839168, 407097368960, 408314846976, 409527273216,
  410734647680, 411936970368, 413134241280, 414326460416, 415513627776, 416695743360, 417872807168, 419044819200, 420211779456, 421373687936,
  422530544640, 423682349568, 424829102720, 425970804096, 427107453696, 428239051520, 429365597568, 430487091840, 431603534336, 432714925056,
  433821264000, 434922551168, 436018786560, 437109970176, 438196102016, 439277182080, 440353210368, 441424186880, 442490111616, 443550984576,
  444606805760, 445657575168, 446703292800, 447743958656, 448779572736, 449810135040, 450835645568, 451856104320, 452871511296, 453881866496,
  454887169920, 455887421568, 456882621440, 457872769536, 458857865856, 459837910400, 460812903168, 461782844160, 462747733376, 463707570816,
  464662356480, 465612090368, 466556772480, 467496402816, 468430981376, 469360508160, 470284983168, 471204406400, 472118777856, 473028097536,
  473932365440, 474831581568, 475725745920, 476614858496, 477498919296, 478377928320, 479251885568, 480120791040, 480984644736, 481843446656,
  482697196800, 483545895168, 484389541760, 485228136576, 486061679616, 486890170880, 487713610368, 488531998080, 489345334016, 490153618176,
  490956850560, 491755031168, 492548160000, 493336237056, 494119262336, 494897235840, 495670157568, 496438027520, 497200845696, 497958612096,
  498711326720, 499458989568, 500201600640, 500939159936, 501671667456, 502399123200, 503121527168, 503838879360, 504551179776, 505258428416,
  505960625280, 506657770368, 507349863680, 508036905216, 508718894976, 509395832960, 510067719168, 510734553600, 511396336256, 512053067136,
  512704746240, 513351373568, 513992949120, 514629472896, 515260944896, 515887365120, 516508733568, 517125050240, 517736315136, 518342528256,
  518943689600, 519539799168, 520130856960, 520716862976, 521297817216, 521873719680, 522444570368, 523010369280, 523571116416, 524126811776,
  524677455360, 525223047168, 525763587200, 526299075456, 526829511936, 527354896640, 527875229568, 528390510720, 528900740096, 529405917696,
  529906043520, 530401117568, 530891139840, 531376110336, 531856029056, 532330896000, 532800711168, 533265474560, 533725186176, 534179846016,
  534629454080, 535074010368, 535513514880, 535947967616, 536377368576, 536801717760, 537221015168, 537635260800, 538044454656, 538448596736,
  538847687040, 539241725568, 539630712320, 540014647296, 540393530496, 540767361920, 541136141568, 541499869440, 541858545536, 542212169856,
  542560742400, 542904263168, 543242732160, 543576149376, 543904514816, 544227828480, 544546090368, 544859300480, 545167458816, 545470565376,
  545768620160, 546061623168, 546349574400, 546632473856, 546910321536, 547183117440, 547450861568, 547713553920, 547971194496, 548223783296,
  548471320320, 548713805568, 548951239040, 549183620736, 549410950656, 549633228800, 549850455168, 550062629760, 550269752576, 550471823616,
  550668842880, 550860810368, 551047726080, 551229590016, 551406402176, 551578162560, 551744871168, 551906528000, 552063133056, 552214686336,
  552361187840, 552502637568, 552639035520, 552770381696, 552896676096, 553017918720, 553134109568, 553245248640, 553351335936, 553452371456,
  553548355200, 553639287168, 553725167360, 553805995776, 553881772416, 553952497280, 554018170368, 554078791680, 554134361216, 554184878976,
  554230344960, 554270759168, 554306121600, 554336432256, 554361691136, 554381898240, 554397053568, 554407157120, 554412208896, 554412208896,
  554407157120, 554397053568, 554381898240, 554361691136, 554336432256, 554306121600, 554270759168, 554230344960, 554184878976, 554134361216,
  554078791680, 554018170368, 553952497280, 553881772416, 553805995776, 553725167360, 553639287168, 553548355200, 553452371456, 553351335936,
  553245248640, 553134109568, 553017918720, 552896676096, 552770381696, 552639035520, 552502637568, 552361187840, 552214686336, 552063133056,
  551906528000, 551744871168, 551578162560, 551406402176, 551229590016, 551047726080, 550860810368, 550668842880, 550471823616, 550269752576,
  550062629760, 549850455168, 549633228800, 549410950656, 549183620736, 548951239040, 548713805568, 548471320320, 548223783296, 547971194496,
  547713553920, 547450861568, 547183117440, 546910321536, 546632473856, 546349574400, 546061623168, 545768620160, 545470565376, 545167458816,
  544859300480, 544546090368, 544227828480, 543904514816, 543576149376, 543242732160, 542904263168, 542560742400, 542212169856, 541858545536,
  541499869440, 541136141568, 540767361920, 540393530496, 540014647296, 539630712320, 539241725568, 538847687040, 538448596736, 538044454656,
  537635260800, 537221015168, 536801717760, 536377368576, 535947967616, 535513514880, 535074010368, 534629454080, 534179846016, 533725186176,
  533265474560, 532800711168, 532330896000, 531856029056, 531376110336, 530891139840, 530401117568, 529906043520, 529405917696, 528900740096,
  528390510720, 527875229568, 527354896640, 526829511936, 526299075456, 525763587200, 525223047168, 524677455360, 524126811776, 523571116416,
  523010369280, 522444570368, 521873719680, 521297817216, 520716862976, 520130856960, 519539799168, 518943689600, 518342528256, 517736315136,
  517125050240, 516508733568, 515887365120, 515260944896, 514629472896, 513992949120, 513351373568, 512704746240, 512053067136, 511396336256,
  510734553600, 510067719168, 509395832960, 508718894976, 508036905216, 507349863680, 506657770368, 505960625280, 505258428416, 504551179776,
  503838879360, 503121527168, 502399123200, 501671667456, 500939159936, 500201600640, 499458989568, 498711326720, 497958612096, 497200845696,
  496438027520, 495670157568, 494897235840, 494119262336, 493336237056, 492548160000, 491755031168, 490956850560, 490153618176, 489345334016,
  488531998080, 487713610368, 486890170880, 486061679616, 485228136576, 484389541760, 483545895168, 482697196800, 481843446656, 480984644736,
  480120791040, 479251885568, 478377928320, 477498919296, 476614858496, 475725745920, 474831581568, 473932365440, 473028097536, 472118777856,
  471204406400, 470284983168, 469360508160, 468430981376, 467496402816, 466556772480, 465612090368, 464662356480, 463707570816, 462747733376,
  461782844160, 460812903168, 459837910400, 458857865856, 457872769536, 456882621440, 455887421568, 454887169920, 453881866496, 452871511296,
  451856104320, 450835645568, 449810135040, 448779572736, 447743958656, 446703292800, 445657575168, 444606805760, 443550984576, 442490111616,
  441424186880, 440353210368, 439277182080, 438196102016, 437109970176, 436018786560, 434922551168, 433821264000, 432714925056, 431603534336,
  430487091840, 429365597568, 428239051520, 427107453696, 425970804096, 424829102720, 423682349568, 422530544640, 421373687936, 420211779456,
  419044819200, 417872807168, 416695743360, 415513627776, 414326460416, 413134241280, 411936970368, 410734647680, 409527273216, 408314846976,
  407097368960, 405874839168, 404647257600, 403414624256, 402176939136, 400934202240, 399686413568, 398433573120, 397175680896, 395912736896,
  394644741120, 393371693568, 392093594240, 390810443136, 389522240256, 388228985600, 386930679168, 385627320960, 384318910976, 383005449216,
  381686935680, 380363370368, 379034753280, 377701084416, 376362363776, 375018591360, 373669767168, 372315891200, 370956963456, 369592983936,
  368223952640, 366849869568, 365470734720, 364086548096, 362697309696, 361303019520, 359903677568, 358499283840, 357089838336, 355675341056,
  354255792000, 352831191168, 351401538560, 349966834176, 348527078016, 347082270080, 345632410368, 344177498880, 342717535616, 341252520576,
  339782453760, 338307335168, 336827164800, 335341942656, 333851668736, 332356343040, 330855965568, 329350536320, 327840055296, 326324522496,
  324803937920, 323278301568, 321747613440, 320211873536, 318671081856, 317125238400, 315574343168, 314018396160, 312457397376, 310891346816,
  309320244480, 307744090368, 306162884480, 304576626816, 302985317376, 301388956160, 299787543168, 298181078400, 296569561856, 294952993536,
  293331373440, 291704701568, 290072977920, 288436202496, 286794375296, 285147496320, 283495565568, 281838583040, 280176548736, 278509462656,
  276837324800, 275160135168, 273477893760, 271790600576, 270098255616, 268400858880, 266698410368, 264990910080, 263278358016, 261560754176,
  259838098560, 258110391168, 256377632000, 254639821056, 252896958336, 251149043840, 249396077568, 247638059520, 245874989696, 244106868096,
  242333694720, 240555469568, 238772192640, 236983863936, 235190483456, 233392051200, 231588567168, 229780031360, 227966443776, 226147804416,
  224324113280, 222495370368, 220661575680, 218822729216, 216978830976, 215129880960, 213275879168, 211416825600, 209552720256, 207683563136,
  205809354240, 203930093568, 202045781120, 200156416896, 198262000896, 196362533120, 194458013568, 192548442240, 190633819136, 188714144256,
  186789417600, 184859639168, 182924808960, 180984926976, 179039993216, 177090007680, 175134970368, 173174881280, 171209740416, 169239547776,
  167264303360, 165284007168, 163298659200, 161308259456, 159312807936, 157312304640, 155306749568, 153296142720, 151280484096, 149259773696,
  147234011520, 145203197568, 143167331840, 141126414336, 139080445056, 137029424000, 134973351168, 132912226560, 130846050176, 128774822016,
  126698542080, 124617210368, 122530826880, 120439391616, 118342904576, 116241365760, 114134775168, 112023132800, 109906438656, 107784692736,
  105657895040, 103526045568, 101389144320, 99247191296, 97100186496, 94948129920, 92791021568, 90628861440, 88461649536, 86289385856,
  84112070400, 81929703168, 79742284160, 77549813376, 75352290816, 73149716480, 70942090368, 68729412480, 66511682816, 64288901376,
  62061068160, 59828183168, 57590246400, 55347257856, 53099217536, 50846125440, 48587981568, 46324785920, 44056538496, 41783239296,
  39504888320, 37221485568, 34933031040, 32639524736, 30340966656, 28037356800, 25728695168, 23414981760, 21096216576, 18772399616,
  16443530880, 14109610368, 11770638080, 9426614016, 7077538176, 4723410560, 2364231168, 0]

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
[0, 337337303, 673955101, 1009853393, 1345032180, 1679491462, 2013231239, 2346251510, 2678552276, 3010133537,
  3340995292, 3671137542, 4000560287, 4329263526, 4657247260, 4984511488, 5311056211, 5636881429, 5961987141, 6286373348,
  6610040049, 6932987245, 7255214935, 7576723120, 7897511799, 8217580973, 8536930641, 8855560804, 9173471461, 9490662613,
  9807134259, 10122886400, 10437919035, 10752232165, 11065825789, 11378699908, 11690854521, 12002289629, 12313005232, 12623001329,
  12932277921, 13240835007, 13548672588, 13855790664, 14162189235, 14467868300, 14772827860, 15077067915, 15380588465, 15683389510,
  15985471050, 16286833085, 16587475615, 16887398640, 17186602160, 17485086175, 17782850685, 18079895691, 18376221192, 18671827188,
  18966713680, 19260880667, 19554328150, 19847056128, 20139064602, 20430353571, 20720923036, 21010772997, 21299903453, 21588314405,
  21876005853, 22162977797, 22449230236, 22734763171, 23019576602, 23303670529, 23587044952, 23869699871, 24151635286, 24432851197,
  24713347604, 24993124506, 25272181904, 25550519798, 25828138188, 26105037074, 26381216456, 26656676334, 26931416708, 27205437577,
  27478738942, 27751320803, 28023183160, 28294326012, 28564749360, 28834453203, 29103437542, 29371702376, 29639247706, 29906073531,
  30172179851, 30437566666, 30702233976, 30966181781, 31229410081, 31491918876, 31753708166, 32014777950, 32275128229, 32534759002,
  32793670269, 33051862031, 33309334287, 33566087037, 33822120281, 34077434019, 34332028250, 34585902975, 34839058194, 35091493906,
  35343210111, 35594206810, 35844484002, 36094041687, 36342879865, 36590998536, 36838397700, 37085077357, 37331037506, 37576278148,
  37820799283, 38064600910, 38307683030, 38550045642, 38791688747, 39032612344, 39272816434, 39512301016, 39751066091, 39989111658,
  40226437718, 40463044270, 40698931315, 40934098853, 41168546883, 41402275406, 41635284422, 41867573931, 42099143933, 42329994428,
  42560125417, 42789536899, 43018228875, 43246201345, 43473454309, 43699987767, 43925801719, 44150896166, 44375271108, 44598926545,
  44821862477, 45044078905, 45265575828, 45486353247, 45706411162, 45925749574, 46144368483, 46362267889, 46579447792, 46795908193,
  47011649091, 47226670487, 47440972382, 47654554775, 47867417667, 48079561058, 48290984949, 48501689339, 48711674229, 48920939619,
  49129485509, 49337311899, 49544418789, 49750806180, 49956474072, 50161422464, 50365651357, 50569160751, 50771950646, 50974021042,
  51175371939, 51376003337, 51575915236, 51775107635, 51973580535, 52171333935, 52368367836, 52564682237, 52760277138, 52955152539,
  53149308439, 53342744839, 53535461738, 53727459135, 53918737031, 54109295425, 54299134316, 54488253705, 54676653590, 54864333972,
  55051294850, 55237536223, 55423058091, 55607860454, 55791943310, 55975306660, 56157950503, 56339874838, 56521079665, 56701564983,
  56881330792, 57060377091, 57238703880, 57416311158, 57593198924, 57769367178, 57944815920, 58119545149, 58293554864, 58466845065,
  58639415751, 58811266922, 58982398578, 59152810718, 59322503341, 59491476448, 59659730037, 59827264109, 59994078663, 60160173699,
  60325549217, 60490205216, 60654141697, 60817358659, 60979856102, 61141634027, 61302692433, 61463031320, 61622650688, 61781550538,
  61939730870, 62097191684, 62253932980, 62409954758, 62565257020, 62719839765, 62873702994, 63026846708, 63179270907, 63330975592,
  63481960764, 63632226423, 63781772571, 63930599208, 64078706336, 64226093955, 64372762066, 64518710671, 64663939771, 64808449367,
  64952239460, 65095310052, 65237661144, 65379292737, 65520204833, 65660397433, 65799870539, 65938624152, 66076658274, 66213972906,
  66350568050, 66486443708, 66621599881, 66756036570, 66889753777, 67022751504, 67155029752, 67286588522, 67417427816, 67547547635,
  67676947980, 67805628852, 67933590252, 68060832182, 68187354642, 68313157632, 68438241154, 68562605207, 68686249792, 68809174909,
  68931380557, 69052866737, 69173633448, 69293680689, 69413008460, 69531616759, 69649505586, 69766674939, 69883124817, 69998855218,
  70113866141, 70228157583, 70341729543, 70454582018, 70566715007, 70678128506, 70788822513, 70898797026, 71008052042, 71116587557,
  71224403569, 71331500075, 71437877072, 71543534557, 71648472526, 71752690976, 71856189904, 71958969307, 72061029181, 72162369524,
  72262990331, 72362891600, 72462073327, 72560535509, 72658278143, 72755301226, 72851604755, 72947188728, 73042053141, 73136197992,
  73229623278, 73322328996, 73414315145, 73505581722, 73596128726, 73685956154, 73775064005, 73863452278, 73951120971, 74038070083,
  74124299614, 74209809563, 74294599929, 74378670713, 74462021914, 74544653534, 74626565572, 74707758030, 74788230909, 74867984210,
  74947017935, 75025332086, 75102926665, 75179801675, 75255957118, 75331392998, 75406109318, 75480106082, 75553383294, 75625940958,
  75697779078, 75768897659, 75839296706, 75908976225, 75977936221, 76046176700, 76113697668, 76180499131, 76246581096, 76311943569,
  76376586557, 76440510068, 76503714109, 76566198687, 76627963809, 76689009484, 76749335719, 76808942522, 76867829901, 76925997865,
  76983446421, 77040175577, 77096185342, 77151475723, 77206046729, 77259898367, 77313030645, 77365443571, 77417137152, 77468111395,
  77518366307, 77567901895, 77616718164, 77664815121, 77712192771, 77758851119, 77804790169, 77850009926, 77894510392, 77938291570,
  77981353461, 78023696066, 78065319385, 78106223417, 78146408160, 78185873611, 78224619765, 78262646617, 78299954160, 78336542384,
  78372411280, 78407560836, 78441991037, 78475701869, 78508693316, 78540965360, 78572517982, 78603351162, 78633464881, 78662859118,
  78691533851, 78719489058, 78746724717, 78773240806, 78799037302, 78824114183, 78848471426, 78872109009, 78895026911, 78917225110,
  78938703584, 78959462313, 78979501277, 78998820457, 79017419834, 79035299390, 79052459109, 79068898974, 79084618971, 79099619085,
  79113899303, 79127459614, 79140300006, 79152420471, 79163821000, 79174501586, 79184462223, 79193702907, 79202223634, 79210024403,
  79217105214, 79223466068, 79229106967, 79234027916, 79238228920, 79241709986, 79244471123, 79246512341, 79247833652, 79248435069,
  79248316606, 79247478280, 79245920108, 79243642110, 79240644306, 79236926717, 79232489367, 79227332281, 79221455484, 79214859004,
  79207542869, 79199507108, 79190751752, 79181276832, 79171082381, 79160168433, 79148535022, 79136182183, 79123109952, 79109318367,
  79094807464, 79079577282, 79063627860, 79046959236, 79029571450, 79011464541, 78992638550, 78973093516, 78952829479, 78931846479,
  78910144556, 78887723749, 78864584096, 78840725637, 78816148409, 78790852449, 78764837793, 78738104477, 78710652534, 78682481998,
  78653592900, 78623985270, 78593659137, 78562614527, 78530851464, 78498369971, 78465170068, 78431251773, 78396615101, 78361260064,
  78325186671, 78288394928, 78250884838, 78212656400, 78173709609, 78134044455, 78093660926, 78052559004, 78010738666, 77968199884,
  77924942626, 77880966852, 77836272518, 77790859572, 77744727957, 77697877608, 77650308453, 77602020412, 77553013396, 77503287309,
  77452842044, 77401677486, 77349793508, 77297189972, 77243866730, 77189823621, 77135060470, 77079577088, 77023373271, 76966448799,
  76908803434, 76850436955, 76791349160, 76731539865, 76671008901, 76609756116, 76547781373, 76485084557, 76421665562, 76357524297,
  76292660686, 76227074666, 76160766190, 76093735222, 76025981739, 75957505732, 75888307203, 75818386166, 75747742645, 75676376677,
  75604288308, 75531477595, 75457944605, 75383689413, 75308712104, 75233012772, 75156591519, 75079448455, 75001583698, 74922997372,
  74843689609, 74763660547, 74682910331, 74601439111, 74519247044, 74436334290, 74352701015, 74268347389, 74183273586, 74097479784,
  74010966165, 73923732919, 73835780247, 73747108353, 73657717441, 73567607718, 73476779388, 73385232659, 73292967736, 73199984824,
  73106284133, 73011865871, 72916730244, 72820877456, 72724307707, 72627021195, 72529018114, 72430298656, 72330863008, 72230711354,
  72129843871, 72028260733, 71925962107, 71822948156, 71719219037, 71614774899, 71509615888, 71403742143, 71297153795, 71189850967,
  71081833772, 70973102315, 70863656690, 70753496983, 70642623268, 70531035608, 70418734054, 70305718646, 70191989412, 70077546366,
  69962389509, 69846518829, 69729934300, 69612635880, 69494623510, 69375897117, 69256456609, 69136301877, 69015432794, 68893849214,
  68771550971, 68648537880, 68524809733, 68400366301, 68275207332, 68149332551, 68022741658, 67895434327, 67767410206, 67638668916,
  67509210048, 67379033165, 67248137798, 67116523448, 66984189580, 66851135625, 66717360977, 66582864991, 66447646983, 66311706225,
  66175041947, 66037653331, 65899539512, 65760699574, 65621132545, 65480837396, 65339813039, 65198058320, 65055572016, 64912352831,
  64768399391, 64623710237, 64478283817, 64332118481, 64185212467, 64037563894, 63889170744, 63740030849, 63590141864, 63439501234,
  63288111082, 63135973577, 62983090766, 62829464535, 62675096817, 62519989508, 62364145187, 62207565073, 62050250992, 61892204733,
  61733428048, 61573922652, 61413690222, 61252732398, 61091050783, 60928646897, 60765522268, 60601678386, 60437116703, 60271838634,
  60105845556, 59939138760, 59771719546, 59603589178, 59434748879, 59265199835, 59094943143, 58923979911, 58752311208, 58579938064,
  58406861469, 58233082374, 58058601690, 57883420286, 57707538940, 57530958441, 57353679537, 57175702937, 56997029306, 56817659267,
  56637594078, 56456835512, 56275383933, 56093239778, 55910403322, 55726874798, 55542654511, 55357742602, 55172139166, 54985844983,
  54798860049, 54611184312, 54422817673, 54233759982, 54044011042, 53853570606, 53662438506, 53470614392, 53278097861, 53084888456,
  52890985805, 52696389343, 52501098447, 52305112582, 52108431011, 51911053380, 51712978977, 51514206879, 51314736101, 51114565593,
  50913694241, 50712121024, 50509844693, 50306863927, 50103177336, 49898783457, 49693680924, 49487868121, 49281343352, 49074104842,
  48866150995, 48657480004, 48448089574, 48237977737, 48027142339, 47815580956, 47603291382, 47390270964, 47176517343, 46962027606,
  46746799025, 46530828671, 46314113478, 46096650282, 45878435755, 45659466400, 45439738601, 45219248588, 44997992431, 44775966048,
  44553165141, 44329585412, 44105222173, 43880070525, 43654125349, 43427381291, 43199832744, 42971473839, 42742298416, 42512300013,
  42281471839, 42049806836, 41817297448, 41583935700, 41349713165, 41114620914, 40878649466, 40641788733, 40404027947, 40165355610,
  39925759304, 39685225622, 39443740015, 39201286585, 38957847846, 38713404357, 38467934274, 38221412686, 37973809897, 37725731459,
  37477185295, 37228158026, 36978630668, 36728611162, 36478096627, 36227177759, 35975680257, 35723684408, 35471187199, 35218185578,
  34964676450, 34710656676, 34456123075, 34201072420, 33945495536, 33689395011, 33432767477, 33175609516, 32917917661, 32659688393,
  32400911949, 32141590902, 31881721571, 31621300230, 31360323071, 31098779771, 30836672891, 30573998466, 30310752440, 30046930705,
  29782529086, 29517543339, 29251969149, 28985795201, 28719023968, 28451650912, 28183671414, 27915080775, 27645874212, 27376134632,
  27105930413, 26835080217, 26563593656, 26291450451, 26018645102, 25745187396, 25471056245, 25196245855, 24920845343, 24644753517,
  24367964196, 24090471104, 23812267804, 23533347739, 23253704233, 22973347583, 22692253626, 22410415241, 22127825112, 21844493794,
  21560395607, 21275522760, 20989885962, 20703458275, 20416288892, 20128330954, 19839556205, 19549955640, 19259519981, 18968239732,
  18676126003, 18383147883, 18089295091, 17794557085, 17498922986, 17202404104, 16904966426, 16606598096, 16307286925, 16007054654,
  15705872134, 15403673982, 15100500747, 14796325955, 14491112492, 14184886217, 13877586970, 13569250175, 13259801437, 12949261957,
  12637602943, 12324803572, 12010847935, 11695711758, 11379369563, 11061802454, 10742986796, 10422898089, 10101512609, 9778798045,
  9454750361, 9129314226, 8802457811, 8474147558, 8144347733, 7813020141, 7480125002, 7145618762, 6809455994, 6471587361,
  6131971415, 5790536294, 5447220198, 5101956099, 4754670476, 4405282639, 4053704162, 3699836484, 3343574045, 2984785750,
  2623330635, 2259046596, 1891744048, 1521200471, 1147144203, 769243467, 387077796, 0]

private def eVec130 : List Nat :=
[0, 4169985, 8335831, 12497496, 16654935, 20808106, 24956964, 29101466, 33241570, 37377232,
  41508408, 45635057, 49757135, 53874600, 57987408, 62095518, 66198886, 70297471, 74391230, 78480121,
  82564102, 86643131, 90717166, 94786165, 98850086, 102908889, 106962531, 111010971, 115054168, 119092080,
  123124667, 127151888, 131173701, 135190066, 139200942, 143206289, 147206066, 151200233, 155188749, 159171575,
  163148670, 167119994, 171085508, 175045171, 178998945, 182946789, 186888664, 190824531, 194754351, 198678084,
  202595692, 206507136, 210412376, 214311375, 218204093, 222090492, 225970535, 229844182, 233711395, 237572137,
  241426370, 245274056, 249115156, 252949635, 256777453, 260598575, 264412962, 268220578, 272021385, 275815347,
  279602427, 283382588, 287155793, 290922008, 294681194, 298433316, 302178337, 305916223, 309646937, 313370442,
  317086705, 320795689, 324497358, 328191678, 331878614, 335558130, 339230192, 342894764, 346551813, 350201303,
  353843201, 357477471, 361104080, 364722994, 368334179, 371937601, 375533226, 379121021, 382700952, 386272987,
  389837091, 393393232, 396941376, 400481492, 404013546, 407537506, 411053340, 414561014, 418060497, 421551757,
  425034762, 428509479, 431975878, 435433927, 438883594, 442324848, 445757658, 449181993, 452597821, 456005113,
  459403837, 462793963, 466175460, 469548298, 472912447, 476267877, 479614559, 482952461, 486281555, 489601812,
  492913201, 496215693, 499509260, 502793873, 506069502, 509336118, 512593694, 515842201, 519081610, 522311894,
  525533023, 528744971, 531947710, 535141211, 538325447, 541500391, 544666016, 547822295, 550969199, 554106704,
  557234781, 560353404, 563462548, 566562184, 569652288, 572732834, 575803794, 578865144, 581916858, 584958911,
  587991276, 591013929, 594026844, 597029998, 600023364, 603006918, 605980636, 608944493, 611898464, 614842526,
  617776655, 620700827, 623615018, 626519204, 629413363, 632297470, 635171502, 638035437, 640889251, 643732922,
  646566427, 649389744, 652202850, 655005723, 657798340, 660580681, 663352723, 666114445, 668865824, 671606840,
  674337472, 677057698, 679767497, 682466848, 685155732, 687834126, 690502012, 693159368, 695806174, 698442411,
  701068059, 703683097, 706287507, 708881268, 711464363, 714036771, 716598473, 719149451, 721689686, 724219159,
  726737853, 729245747, 731742826, 734229070, 736704461, 739168983, 741622616, 744065345, 746497151, 748918018,
  751327928, 753726864, 756114811, 758491750, 760857667, 763212543, 765556365, 767889114, 770210776, 772521335,
  774820774, 777109080, 779386235, 781652226, 783907037, 786150654, 788383061, 790604244, 792814189, 795012881,
  797200306, 799376450, 801541299, 803694840, 805837058, 807967942, 810087476, 812195648, 814292446, 816377855,
  818451864, 820514460, 822565630, 824605363, 826633645, 828650465, 830655811, 832649672, 834632036, 836602891,
  838562226, 840510030, 842446291, 844371000, 846284146, 848185717, 850075703, 851954095, 853820881, 855676052,
  857519599, 859351511, 861171778, 862980392, 864777343, 866562622, 868336220, 870098127, 871848337, 873586839,
  875313625, 877028687, 878732018, 880423608, 882103450, 883771537, 885427860, 887072413, 888705187, 890326177,
  891935374, 893532773, 895118365, 896692145, 898254107, 899804243, 901342548, 902869016, 904383641, 905886416,
  907377337, 908856398, 910323594, 911778920, 913222369, 914653939, 916073623, 917481417, 918877317, 920261319,
  921633417, 922993609, 924341889, 925678255, 927002703, 928315229, 929615830, 930904503, 932181244, 933446050,
  934698920, 935939849, 937168837, 938385879, 939590974, 940784121, 941965316, 943134558, 944291846, 945437177,
  946570551, 947691966, 948801421, 949898915, 950984447, 952058017, 953119623, 954169266, 955206945, 956232660,
  957246411, 958248198, 959238021, 960215881, 961181778, 962135713, 963077686, 964007700, 964925754, 965831849,
  966725989, 967608172, 968478403, 969336681, 970183010, 971017390, 971839825, 972650317, 973448867, 974235479,
  975010156, 975772899, 976523713, 977262600, 977989564, 978704607, 979407734, 980098948, 980778253, 981445653,
  982101152, 982744754, 983376463, 983996284, 984604222, 985200281, 985784466, 986356782, 986917235, 987465828,
  988002569, 988527462, 989040513, 989541728, 990031112, 990508672, 990974414, 991428344, 991870469, 992300795,
  992719328, 993126077, 993521046, 993904245, 994275679, 994635356, 994983284, 995319470, 995643921, 995956646,
  996257653, 996546949, 996824543, 997090443, 997344658, 997587195, 997818065, 998037274, 998244833, 998440751,
  998625036, 998797698, 998958746, 999108189, 999246038, 999372303, 999486992, 999590116, 999681685, 999761709,
  999830199, 999887165, 999932617, 999966566, 999989024, 1000000000, 999999506, 999987553, 999964153, 999929316,
  999883054, 999825380, 999756303, 999675837, 999583994, 999480785, 999366222, 999240319, 999103087, 998954539,
  998794688, 998623547, 998441128, 998247445, 998042511, 997826339, 997598943, 997360336, 997110532, 996849545,
  996577389, 996294077, 995999625, 995694045, 995377354, 995049565, 994710692, 994360752, 993999758, 993627726,
  993244670, 992850607, 992445551, 992029519, 991602525, 991164585, 990715716, 990255933, 989785252, 989303690,
  988811262, 988307986, 987793878, 987268955, 986733232, 986186728, 985629459, 985061443, 984482695, 983893235,
  983293079, 982682245, 982060751, 981428613, 980785851, 980132482, 979468524, 978793995, 978108915, 977413300,
  976707169, 975990542, 975263436, 974525871, 973777866, 973019439, 972250609, 971471396, 970681819, 969881897,
  969071650, 968251097, 967420258, 966579153, 965727801, 964866222, 963994437, 963112465, 962220327, 961318043,
  960405632, 959483117, 958550516, 957607851, 956655142, 955692411, 954719677, 953736962, 952744286, 951741671,
  950729139, 949706709, 948674403, 947632244, 946580251, 945518447, 944446853, 943365491, 942274382, 941173548,
  940063011, 938942793, 937812916, 936673402, 935524273, 934365550, 933197257, 932019416, 930832048, 929635176,
  928428823, 927213011, 925987762, 924753100, 923509046, 922255624, 920992856, 919720764, 918439373, 917148705,
  915848782, 914539628, 913221266, 911893719, 910557012, 909211168, 907856212, 906492166, 905119057, 903736908,
  902345743, 900945589, 899536470, 898118410, 896691437, 895255573, 893810847, 892357282, 890894905, 889423742,
  887943820, 886455163, 884957799, 883451753, 881937054, 880413726, 878881797, 877341294, 875792243, 874234672,
  872668608, 871094078, 869511109, 867919729, 866319965, 864711845, 863095396, 861470645, 859837622, 858196353,
  856546866, 854889190, 853223352, 851549380, 849867302, 848177147, 846478943, 844772717, 843058499, 841336316,
  839606197, 837868170, 836122264, 834368507, 832606927, 830837554, 829060415, 827275539, 825482955, 823682691,
  821874776, 820059239, 818236107, 816405411, 814567177, 812721436, 810868216, 809007545, 807139451, 805263965,
  803381114, 801490927, 799593433, 797688660, 795776637, 793857393, 791930956, 789997354, 788056617, 786108773,
  784153851, 782191879, 780222885, 778246898, 776263947, 774274060, 772277266, 770273592, 768263068, 766245721,
  764221580, 762190673, 760153028, 758108674, 756057639, 753999951, 751935637, 749864727, 747787248, 745703228,
  743612695, 741515676, 739412201, 737302296, 735185990, 733063309, 730934282, 728798937, 726657300, 724509400,
  722355264, 720194919, 718028393, 715855712, 713676905, 711491998, 709301019, 707103995, 704900952, 702691918,
  700476920, 698255984, 696029137, 693796406, 691557818, 689313399, 687063176, 684807175, 682545423, 680277946,
  678004788, 675725993, 673441604, 671151664, 668856216, 666555302, 664248965, 661937245, 659620185, 657297826,
  654970207, 652637371, 650299356, 647956203, 645607951, 643254640, 640896308, 638532994, 636164736, 633791573,
  631413542, 629030680, 626643025, 624250613, 621853481, 619451666, 617045204, 614634129, 612218479, 609798287,
  607373589, 604944419, 602510813, 600072803, 597630424, 595183710, 592732694, 590277408, 587817886, 585354161,
  582886264, 580414228, 577938085, 575457866, 572973602, 570485326, 567993066, 565496855, 562996723, 560492699,
  557984814, 555473097, 552957578, 550438287, 547915251, 545388500, 542858063, 540323968, 537786242, 535244915,
  532700013, 530151565, 527599596, 525044136, 522485209, 519922844, 517357066, 514787902, 512215377, 509639518,
  507060351, 504477900, 501892191, 499303249, 496711099, 494115766, 491517273, 488915646, 486310909, 483703085,
  481092198, 478478271, 475861329, 473241394, 470618490, 467992638, 465363863, 462732185, 460097629, 457460215,
  454819965, 452176903, 449531049, 446882424, 444231050, 441576949, 438920140, 436260646, 433598486, 430933681,
  428266252, 425596218, 422923600, 420248418, 417570690, 414890438, 412207680, 409522436, 406834724, 404144564,
  401451974, 398756974, 396059581, 393359815, 390657692, 387953233, 385246454, 382537373, 379826008, 377112377,
  374396497, 371678385, 368958059, 366235535, 363510831, 360783963, 358054948, 355323802, 352590542, 349857282,
  347124022, 344390762, 341657502, 338924242, 336190982, 333457722, 330724462, 327991202, 325257942, 322524682,
  319791422, 317058162, 314324902, 311591642, 308858382, 306125122, 303391862, 300658602, 297925342, 295192082,
  292458822, 289725562, 286992302, 284259042, 281525782, 278792522, 276059262, 273326002, 270592742, 267859482,
  265126222, 262392962, 259659702, 256926442, 254193182, 251459922, 248726662, 245993402, 243260142, 240526882,
  237793622, 235060362, 232327102, 229593842, 226860582, 224127322, 221394062, 218660802, 215927542, 213194282,
  210461022, 207727762, 204994502, 202261242, 199527982, 196794722, 194061462, 191328202, 188594942, 185861682,
  183128422, 180395162, 177661902, 174928642, 172195382, 169462122, 166728862, 163995602, 161262342, 158529082,
  155795822, 153062562, 150329302, 147596042, 144862782, 142129522, 139396262, 136663002, 133929742, 131196482,
  128463222, 125729962, 122996702, 120263442, 117530182, 114796922, 112063662, 109330402, 106597142, 103863882,
  101130622, 98397362, 95664102, 92930842, 90197582, 87464322, 84731062, 81997802, 79264542, 76531282,
  73798022, 71064762, 68331502, 65598242, 62864982, 60131722, 57398462, 54665202, 51931942, 49198682,
  46465422, 43732162, 40998902, 38265642, 35532382, 32799122, 30065862, 27332602, 24599342, 21866082,
  19132822, 16399562, 13666302, 10933042, 8199782, 5466522, 2733261, 0]

private def u130 : List Nat :=
[0, 337337304, 673955102, 1009853394, 1345032181, 1679491463, 2013231240, 2346251512, 2678552278, 3010133539,
  3340995294, 3671137544, 4000560289, 4329263528, 4657247263, 4984511491, 5311056214, 5636881432, 5961987144, 6286373351,
  6610040052, 6932987249, 7255214939, 7576723124, 7897511803, 8217580977, 8536930645, 8855560808, 9173471466, 9490662618,
  9807134264, 10122886405, 10437919040, 10752232170, 11065825794, 11378699914, 11690854527, 12002289635, 12313005238, 12623001335,
  12932277927, 13240835013, 13548672594, 13855790671, 14162189242, 14467868307, 14772827867, 15077067922, 15380588472, 15683389517,
  15985471058, 16286833093, 16587475623, 16887398648, 17186602168, 17485086183, 17782850693, 18079895700, 18376221201, 18671827197,
  18966713689, 19260880676, 19554328159, 19847056137, 20139064611, 20430353581, 20720923046, 21010773007, 21299903463, 21588314415,
  21876005863, 22162977807, 22449230247, 22734763182, 23019576613, 23303670540, 23587044963, 23869699882, 24151635297, 24432851208,
  24713347616, 24993124518, 25272181916, 25550519810, 25828138200, 26105037086, 26381216468, 26656676347, 26931416721, 27205437590,
  27478738955, 27751320816, 28023183173, 28294326025, 28564749373, 28834453217, 29103437556, 29371702390, 29639247720, 29906073545,
  30172179865, 30437566680, 30702233990, 30966181796, 31229410096, 31491918891, 31753708181, 32014777965, 32275128244, 32534759017,
  32793670284, 33051862046, 33309334303, 33566087053, 33822120297, 34077434035, 34332028266, 34585902991, 34839058210, 35091493922,
  35343210128, 35594206827, 35844484019, 36094041704, 36342879882, 36590998553, 36838397717, 37085077374, 37331037524, 37576278166,
  37820799301, 38064600928, 38307683048, 38550045660, 38791688765, 39032612362, 39272816452, 39512301035, 39751066110, 39989111677,
  40226437737, 40463044289, 40698931334, 40934098872, 41168546902, 41402275425, 41635284442, 41867573951, 42099143953, 42329994448,
  42560125437, 42789536919, 43018228895, 43246201365, 43473454329, 43699987788, 43925801740, 44150896187, 44375271129, 44598926566,
  44821862498, 45044078926, 45265575849, 45486353268, 45706411184, 45925749596, 46144368505, 46362267911, 46579447814, 46795908215,
  47011649113, 47226670509, 47440972404, 47654554797, 47867417690, 48079561081, 48290984972, 48501689362, 48711674252, 48920939642,
  49129485532, 49337311922, 49544418812, 49750806203, 49956474096, 50161422488, 50365651381, 50569160775, 50771950670, 50974021066,
  51175371963, 51376003361, 51575915260, 51775107659, 51973580559, 52171333960, 52368367861, 52564682262, 52760277163, 52955152564,
  53149308464, 53342744864, 53535461763, 53727459160, 53918737056, 54109295450, 54299134342, 54488253731, 54676653616, 54864333998,
  55051294876, 55237536249, 55423058117, 55607860480, 55791943336, 55975306686, 56157950529, 56339874865, 56521079692, 56701565010,
  56881330819, 57060377118, 57238703907, 57416311185, 57593198951, 57769367205, 57944815947, 58119545176, 58293554891, 58466845093,
  58639415779, 58811266950, 58982398606, 59152810746, 59322503369, 59491476476, 59659730065, 59827264137, 59994078691, 60160173727,
  60325549245, 60490205244, 60654141726, 60817358688, 60979856131, 61141634056, 61302692462, 61463031349, 61622650717, 61781550567,
  61939730899, 62097191713, 62253933009, 62409954787, 62565257049, 62719839795, 62873703024, 63026846738, 63179270937, 63330975622,
  63481960794, 63632226453, 63781772601, 63930599238, 64078706366, 64226093985, 64372762096, 64518710701, 64663939801, 64808449397,
  64952239491, 65095310083, 65237661175, 65379292768, 65520204864, 65660397464, 65799870570, 65938624183, 66076658305, 66213972937,
  66350568081, 66486443739, 66621599912, 66756036601, 66889753808, 67022751535, 67155029783, 67286588554, 67417427848, 67547547667,
  67676948012, 67805628884, 67933590284, 68060832214, 68187354674, 68313157664, 68438241186, 68562605239, 68686249824, 68809174941,
  68931380589, 69052866769, 69173633480, 69293680721, 69413008492, 69531616792, 69649505619, 69766674972, 69883124850, 69998855251,
  70113866174, 70228157616, 70341729576, 70454582051, 70566715040, 70678128539, 70788822546, 70898797059, 71008052075, 71116587590,
  71224403602, 71331500108, 71437877105, 71543534590, 71648472559, 71752691009, 71856189937, 71958969341, 72061029215, 72162369558,
  72262990365, 72362891634, 72462073361, 72560535543, 72658278177, 72755301260, 72851604789, 72947188762, 73042053175, 73136198026,
  73229623312, 73322329030, 73414315179, 73505581756, 73596128760, 73685956188, 73775064039, 73863452312, 73951121005, 74038070117,
  74124299648, 74209809597, 74294599963, 74378670747, 74462021948, 74544653568, 74626565607, 74707758065, 74788230944, 74867984245,
  74947017970, 75025332121, 75102926700, 75179801710, 75255957153, 75331393033, 75406109353, 75480106117, 75553383329, 75625940993,
  75697779113, 75768897694, 75839296741, 75908976260, 75977936256, 76046176735, 76113697703, 76180499166, 76246581131, 76311943604,
  76376586592, 76440510103, 76503714144, 76566198722, 76627963844, 76689009519, 76749335754, 76808942557, 76867829936, 76925997900,
  76983446456, 77040175612, 77096185377, 77151475758, 77206046764, 77259898402, 77313030680, 77365443606, 77417137187, 77468111430,
  77518366342, 77567901930, 77616718199, 77664815156, 77712192806, 77758851154, 77804790204, 77850009961, 77894510427, 77938291605,
  77981353496, 78023696101, 78065319420, 78106223452, 78146408195, 78185873646, 78224619800, 78262646652, 78299954195, 78336542419,
  78372411315, 78407560871, 78441991072, 78475701904, 78508693351, 78540965395, 78572518017, 78603351197, 78633464916, 78662859153,
  78691533886, 78719489093, 78746724752, 78773240841, 78799037337, 78824114218, 78848471461, 78872109044, 78895026946, 78917225145,
  78938703619, 78959462348, 78979501312, 78998820492, 79017419869, 79035299425, 79052459144, 79068899009, 79084619006, 79099619120,
  79113899338, 79127459649, 79140300041, 79152420506, 79163821035, 79174501621, 79184462258, 79193702942, 79202223669, 79210024438,
  79217105249, 79223466103, 79229107002, 79234027951, 79238228955, 79241710021, 79244471158, 79246512376, 79247833687, 79248435104,
  79248316641, 79247478315, 79245920143, 79243642145, 79240644341, 79236926752, 79232489402, 79227332316, 79221455519, 79214859039,
  79207542904, 79199507143, 79190751787, 79181276867, 79171082416, 79160168468, 79148535057, 79136182218, 79123109987, 79109318402,
  79094807499, 79079577317, 79063627895, 79046959271, 79029571485, 79011464576, 78992638585, 78973093551, 78952829513, 78931846513,
  78910144590, 78887723783, 78864584130, 78840725671, 78816148443, 78790852483, 78764837827, 78738104511, 78710652568, 78682482032,
  78653592934, 78623985304, 78593659171, 78562614561, 78530851498, 78498370005, 78465170102, 78431251807, 78396615135, 78361260098,
  78325186705, 78288394962, 78250884872, 78212656434, 78173709643, 78134044489, 78093660960, 78052559038, 78010738699, 77968199917,
  77924942659, 77880966885, 77836272551, 77790859605, 77744727990, 77697877641, 77650308486, 77602020445, 77553013429, 77503287342,
  77452842077, 77401677519, 77349793541, 77297190005, 77243866763, 77189823654, 77135060503, 77079577121, 77023373304, 76966448832,
  76908803467, 76850436988, 76791349192, 76731539897, 76671008933, 76609756148, 76547781405, 76485084589, 76421665594, 76357524329,
  76292660718, 76227074698, 76160766222, 76093735254, 76025981771, 75957505764, 75888307235, 75818386198, 75747742677, 75676376709,
  75604288340, 75531477627, 75457944636, 75383689444, 75308712135, 75233012803, 75156591550, 75079448486, 75001583729, 74922997403,
  74843689640, 74763660578, 74682910362, 74601439142, 74519247075, 74436334321, 74352701046, 74268347420, 74183273617, 74097479815,
  74010966195, 73923732949, 73835780277, 73747108383, 73657717471, 73567607748, 73476779418, 73385232689, 73292967766, 73199984854,
  73106284163, 73011865901, 72916730274, 72820877486, 72724307737, 72627021225, 72529018144, 72430298685, 72330863037, 72230711383,
  72129843900, 72028260762, 71925962136, 71822948185, 71719219066, 71614774928, 71509615917, 71403742172, 71297153824, 71189850996,
  71081833801, 70973102344, 70863656718, 70753497011, 70642623296, 70531035636, 70418734082, 70305718674, 70191989440, 70077546394,
  69962389537, 69846518857, 69729934328, 69612635908, 69494623538, 69375897145, 69256456637, 69136301904, 69015432821, 68893849241,
  68771550998, 68648537907, 68524809760, 68400366328, 68275207359, 68149332578, 68022741685, 67895434354, 67767410233, 67638668943,
  67509210075, 67379033191, 67248137824, 67116523474, 66984189606, 66851135651, 66717361003, 66582865017, 66447647009, 66311706251,
  66175041973, 66037653357, 65899539538, 65760699600, 65621132570, 65480837421, 65339813064, 65198058345, 65055572041, 64912352856,
  64768399416, 64623710262, 64478283842, 64332118506, 64185212492, 64037563919, 63889170769, 63740030873, 63590141888, 63439501258,
  63288111106, 63135973601, 62983090790, 62829464559, 62675096841, 62519989532, 62364145211, 62207565097, 62050251016, 61892204757,
  61733428071, 61573922675, 61413690245, 61252732421, 61091050806, 60928646920, 60765522291, 60601678409, 60437116726, 60271838657,
  60105845579, 59939138783, 59771719568, 59603589200, 59434748901, 59265199857, 59094943165, 58923979933, 58752311230, 58579938086,
  58406861491, 58233082396, 58058601712, 57883420308, 57707538961, 57530958462, 57353679558, 57175702958, 56997029327, 56817659288,
  56637594099, 56456835533, 56275383954, 56093239799, 55910403343, 55726874818, 55542654531, 55357742622, 55172139186, 54985845003,
  54798860069, 54611184332, 54422817693, 54233760002, 54044011062, 53853570626, 53662438526, 53470614411, 53278097880, 53084888475,
  52890985824, 52696389362, 52501098466, 52305112601, 52108431030, 51911053399, 51712978996, 51514206898, 51314736119, 51114565611,
  50913694259, 50712121042, 50509844711, 50306863945, 50103177354, 49898783475, 49693680942, 49487868139, 49281343370, 49074104859,
  48866151012, 48657480021, 48448089591, 48237977754, 48027142356, 47815580973, 47603291399, 47390270981, 47176517360, 46962027623,
  46746799041, 46530828687, 46314113494, 46096650298, 45878435771, 45659466416, 45439738617, 45219248604, 44997992447, 44775966064,
  44553165156, 44329585427, 44105222188, 43880070540, 43654125364, 43427381306, 43199832759, 42971473854, 42742298431, 42512300028,
  42281471854, 42049806850, 41817297462, 41583935714, 41349713179, 41114620928, 40878649480, 40641788747, 40404027961, 40165355624,
  39925759318, 39685225636, 39443740028, 39201286598, 38957847859, 38713404370, 38467934287, 38221412699, 37973809910, 37725731472,
  37477185308, 37228158039, 36978630680, 36728611174, 36478096639, 36227177771, 35975680269, 35723684420, 35471187211, 35218185590,
  34964676462, 34710656688, 34456123087, 34201072431, 33945495547, 33689395022, 33432767488, 33175609527, 32917917672, 32659688404,
  32400911960, 32141590913, 31881721582, 31621300240, 31360323081, 31098779781, 30836672901, 30573998476, 30310752450, 30046930715,
  29782529096, 29517543349, 29251969159, 28985795210, 28719023977, 28451650921, 28183671423, 27915080784, 27645874221, 27376134641,
  27105930422, 26835080226, 26563593665, 26291450460, 26018645110, 25745187404, 25471056253, 25196245863, 24920845351, 24644753525,
  24367964204, 24090471112, 23812267812, 23533347747, 23253704240, 22973347590, 22692253633, 22410415248, 22127825119, 21844493801,
  21560395614, 21275522767, 20989885969, 20703458282, 20416288899, 20128330960, 19839556211, 19549955646, 19259519987, 18968239738,
  18676126009, 18383147889, 18089295097, 17794557091, 17498922992, 17202404109, 16904966431, 16606598101, 16307286930, 16007054659,
  15705872139, 15403673987, 15100500752, 14796325960, 14491112497, 14184886222, 13877586974, 13569250179, 13259801441, 12949261961,
  12637602947, 12324803576, 12010847939, 11695711762, 11379369567, 11061802458, 10742986799, 10422898092, 10101512612, 9778798048,
  9454750364, 9129314229, 8802457814, 8474147561, 8144347736, 7813020144, 7480125005, 7145618764, 6809455996, 6471587363,
  6131971417, 5790536296, 5447220200, 5101956101, 4754670478, 4405282641, 4053704164, 3699836485, 3343574046, 2984785751,
  2623330636, 2259046597, 1891744049, 1521200472, 1147144204, 769243468, 387077797, 0]

private def c169_out : List Nat :=
[0, 315788083, 630940230, 945456159, 1259335589, 1572578239, 1885183828, 2197152078, 2508482709, 2819175444,
  3129230005, 3438646116, 3747423501, 4055561884, 4363060992, 4669920550, 4976140285, 5281719925, 5586659198, 5890957833,
  6194615559, 6497632107, 6800007208, 7101740594, 7402831997, 7703281151, 8003087789, 8302251646, 8600772457, 8898649958,
  9195883885, 9492473976, 9788419969, 10083721603, 10378378617, 10672390751, 10965757746, 11258479343, 11550555285, 11841985314,
  12132769174, 12422906609, 12712397364, 13001241185, 13289437818, 13576987010, 13863888509, 14150142063, 14435747422, 14720704335,
  15005012552, 15288671824, 15571681904, 15854042543, 16135753495, 16416814514, 16697225354, 16976985770, 17256095519, 17534554356,
  17812362039, 18089518326, 18366022975, 18641875746, 18917076398, 19191624692, 19465520389, 19738763251, 20011353040, 20283289519,
  20554572453, 20825201605, 21095176741, 21364497627, 21633164029, 21901175715, 22168532452, 22435234008, 22701280153, 22966670656,
  23231405287, 23495483818, 23758906020, 24021671666, 24283780528, 24545232380, 24806026997, 25066164153, 25325643623, 25584465184,
  25842628613, 26100133687, 26356980184, 26613167883, 26868696563, 27123566005, 27377775989, 27631326296, 27884216708, 28136447008,
  28388016978, 28638926403, 28889175067, 29138762756, 29387689255, 29635954350, 29883557829, 30130499479, 30376779088, 30622396445,
  30867351340, 31111643563, 31355272905, 31598239157, 31840542112, 32082181562, 32323157301, 32563469122, 32803116820, 33042100191,
  33280419030, 33518073134, 33755062301, 33991386327, 34227045012, 34462038154, 34696365554, 34930027011, 35163022327, 35395351303,
  35627013742, 35858009446, 36088338219, 36317999865, 36546994189, 36775320996, 37002980092, 37229971284, 37456294380, 37681949187,
  37906935514, 38131253170, 38354901965, 38577881709, 38800192213, 39021833289, 39242804750, 39463106408, 39682738077, 39901699571,
  40119990705, 40337611294, 40554561154, 40770840102, 40986447955, 41201384531, 41415649648, 41629243126, 41842164784, 42054414442,
  42265991921, 42476897042, 42687129628, 42896689501, 43105576484, 43313790401, 43521331076, 43728198334, 43934392001, 44139911902,
  44344757864, 44548929714, 44752427280, 44955250390, 45157398872, 45358872556, 45559671271, 45759794848, 45959243117, 46158015909,
  46356113056, 46553534391, 46750279745, 46946348952, 47141741846, 47336458260, 47530498029, 47723860988, 47916546973, 48108555819,
  48299887363, 48490541442, 48680517893, 48869816553, 49058437261, 49246379856, 49433644177, 49620230063, 49806137355, 49991365893,
  50175915518, 50359786072, 50542977396, 50725489334, 50907321728, 51088474421, 51268947258, 51448740083, 51627852741, 51806285077,
  51984036937, 52161108168, 52337498616, 52513208129, 52688236555, 52862583743, 53036249541, 53209233799, 53381536367, 53553157096,
  53724095836, 53894352440, 54063926759, 54232818647, 54401027956, 54568554541, 54735398256, 54901558956, 55067036496, 55231830733,
  55395941523, 55559368724, 55722112193, 55884171789, 56045547371, 56206238799, 56366245933, 56525568634, 56684206763, 56842160182,
  56999428754, 57156012342, 57311910810, 57467124022, 57621651844, 57775494141, 57928650779, 58081121625, 58232906546, 58384005411,
  58534418088, 58684144447, 58833184357, 58981537689, 59129204314, 59276184103, 59422476929, 59568082665, 59713001184, 59857232360,
  60000776067, 60143632181, 60285800577, 60427281132, 60568073723, 60708178226, 60847594520, 60986322483, 61124361994, 61261712933,
  61398375180, 61534348615, 61669633119, 61804228573, 61938134859, 62071351860, 62203879458, 62335717536, 62466865979, 62597324670,
  62727093493, 62856172333, 62984561075, 63112259605, 63239267808, 63365585570, 63491212777, 63616149316, 63740395073, 63863949935,
  63986813789, 64108986523, 64230468023, 64351258177, 64471356872, 64590763995, 64709479434, 64827503076, 64944834808, 65061474517,
  65177422089, 65292677412, 65407240371, 65521110852, 65634288741, 65746773923, 65858566282, 65969665703, 66080072070, 66189785268,
  66298805180, 66407131691, 66514764685, 66621704046, 66727949659, 66833501409, 66938359180, 67042522857, 67145992326, 67248767473,
  67350848184, 67452234346, 67552925846, 67652922572, 67752224412, 67850831255, 67948742991, 68045959510, 68142480703, 68238306461,
  68333436677, 68427871244, 68521610056, 68614653008, 68706999995, 68798650914, 68889605663, 68979864139, 69069426242, 69158291872,
  69246460930, 69333933318, 69420708940, 69506787699, 69592169500, 69676854250, 69760841855, 69844132224, 69926725265, 70008620890,
  70089819009, 70170319535, 70250122381, 70329227462, 70407634694, 70485343993, 70562355277, 70638668465, 70714283477, 70789200233,
  70863418655, 70936938666, 71009760189, 71081883150, 71153307473, 71224033086, 71294059915, 71363387889, 71432016938, 71499946991,
  71567177978, 71633709832, 71699542484, 71764675868, 71829109917, 71892844565, 71955879748, 72018215400, 72079851458, 72140787858,
  72201024537, 72260561433, 72319398483, 72377535625, 72434972798, 72491709940, 72547746989, 72603083885, 72657720566, 72711656971,
  72764893039, 72817428709, 72869263919, 72920398608, 72970832713, 73020566172, 73069598921, 73117930898, 73165562038, 73212492276,
  73258721547, 73304249785, 73349076921, 73393202888, 73436627616, 73479351034, 73521373069, 73562693648, 73603312695, 73643230134,
  73682445886, 73720959869, 73758772001, 73795882197, 73832290369, 73867996427, 73903000278, 73937301826, 73970900973, 74003797617,
  74035991652, 74067482969, 74098271455, 74128356992, 74157739459, 74186418730, 74214394673, 74241667151, 74268236022, 74294101137,
  74319262341, 74343719471, 74367472358, 74390520822, 74412864699, 74434503838, 74455438105, 74475667377, 74495191545, 74514010510,
  74532124186, 74549532499, 74566235385, 74582232791, 74597524677, 74612111011, 74625991773, 74639166954, 74651636554, 74663400584,
  74674459063, 74684812021, 74694459496, 74703401537, 74711638201, 74719169554, 74725995669, 74732116630, 74737532530, 74742243469,
  74746249555, 74749550903, 74752147638, 74754039890, 74755227796, 74755711502, 74755491159, 74754566925, 74752938964, 74750607448,
  74747572554, 74743834464, 74739393368, 74734249460, 74728402940, 74721854015, 74714602894, 74706649794, 74697994934, 74688638542,
  74678580847, 74667822084, 74656362490, 74644202308, 74631341783, 74617781166, 74603520709, 74588560670, 74572901308, 74556542885,
  74539485668, 74521729925, 74503275927, 74484123947, 74464274261, 74443727147, 74422482884, 74400541753, 74377904038, 74354570022,
  74330539991, 74305814231, 74280393030, 74254276676, 74227465457, 74199959663, 74171759584, 74142865509, 74113277728, 74082996530,
  74052022204, 74020355038, 73987995319, 73954943337, 73921199387, 73886763761, 73851636750, 73815818642, 73779309724, 73742110279,
  73704220589, 73665640933, 73626371589, 73586412833, 73545764936, 73504428166, 73462402787, 73419689059, 73376287238, 73332197576,
  73287420319, 73241955710, 73195803985, 73148965377, 73101440112, 73053228411, 73004330490, 72954746557, 72904476818, 72853521472,
  72801880710, 72749554717, 72696543671, 72642847740, 72588467087, 72533401866, 72477652223, 72421218294, 72364100207, 72306298082,
  72247812027, 72188642142, 72128788517, 72068251231, 72007030354, 71945125943, 71882538044, 71819266691, 71755311906, 71690673699,
  71625352066, 71559346990, 71492658440, 71425286371, 71357230723, 71288491421, 71219068373, 71148961472, 71078170594, 71006695597,
  70934536320, 70861692585, 70788164194, 70713950928, 70639052548, 70563468794, 70487199383, 70410244007, 70332602335, 70254274011,
  70175258650, 70095555841, 70015165143, 69934086084, 69852318162, 69769860840, 69686713546, 69602875670, 69518346563, 69433125534,
  69347211848, 69260604722, 69173303323, 69085306764, 68996614098, 68907224314, 68817136333, 68726348999, 68634861070, 68542671208,
  68449777967, 68356179766, 68261878471, 68166876291, 68071175584, 67974778136, 67877685709, 67779900021, 67681422794, 67582255727,
  67482400500, 67381858770, 67280632148, 67178722250, 67076130671, 66972858983, 66868908739, 66764281444, 66658978553, 66553001556,
  66446351975, 66339031202, 66231040580, 66122381541, 66013055469, 65903063754, 65792407907, 65681089217, 65569108925, 65456468278,
  65343168559, 65229210973, 65114596703, 64999326909, 64883402731, 64766825286, 64649595701, 64531715081, 64413184477, 64294004920,
  64174177449, 64053703082, 63932582876, 63810817805, 63688408723, 63565356527, 63441662091, 63317326820, 63192351081, 63066735712,
  62940481529, 62813589326, 62686059873, 62557893916, 62429092180, 62299655364, 62169584111, 62038879074, 61907540882, 61775570141,
  61642967432, 61509733313, 61375868279, 61241372839, 61106247477, 60970492651, 60834108794, 60697096277, 60559455481, 60421186764,
  60282290456, 60142766862, 60002616259, 59861838899, 59720435006, 59578404735, 59435748256, 59292465711, 59148557212, 59004022845,
  58858862666, 58713077221, 58566667457, 58419633244, 58271974508, 58123691056, 57974782663, 57825249164, 57675090270, 57524305659,
  57372895539, 57220859517, 57068197166, 56914908025, 56760991597, 56606447349, 56451274711, 56295473179, 56139042108, 55981980814,
  55824288574, 55665964733, 55507008486, 55347418988, 55187195462, 55026336975, 54864842892, 54702712304, 54539944140, 54376537282,
  54212490563, 54047802768, 53882472754, 53716499202, 53549880739, 53382615939, 53214703320, 53046141475, 52876928803, 52707063644,
  52536544275, 52365369111, 52193536404, 52021044031, 51847890119, 51674072651, 51499589402, 51324438312, 51148616978, 50972123220,
  50794954431, 50617108145, 50438581739, 50259372484, 50079477571, 49898894064, 49717618894, 49535648899, 49352980793, 49169611167,
  48985536490, 48800753061, 48615257176, 48429044826, 48242111836, 48054453858, 47866066357, 47676944598, 47487083640, 47296478311,
  47105123200, 46913012638, 46720140741, 46526501235, 46332087515, 46136892620, 45940909192, 45744129438, 45546545087, 45348147330,
  45148926786, 44948873348, 44747976133, 44546223359, 44343602184, 44140098519, 43935696737, 43730379318, 43524126318, 43316913698,
  43109311536, 42901379672, 42693145352, 42484514155, 42275484278, 42066049632, 41856212642, 41645971449, 41435324173, 41224268913,
  41012799362, 40800917971, 40588622780, 40375911806, 40162783048, 39949229961, 39735245914, 39520837951, 39306013197, 39090751042,
  38875044627, 38658910500, 38442341768, 38225340971, 38007929799, 37790072476, 37571761858, 37353000436, 37133795639, 36914135261,
  36694016872, 36473438003, 36252396177, 36030888875, 35808918650, 35586482954, 35363574033, 35140189231, 34916331136, 34691997059,
  34467194920, 34241911338, 34016127325, 33789850821, 33563078942, 33335902380, 33108146832, 32879892581, 32651136613, 32421875871,
  32192107258, 31961827632, 31731033808, 31499722556, 31267884699, 31035522820, 30802633548, 30569213462, 30335259092, 30100766914,
  29865727163, 29630142407, 29394008961, 29157323096, 28920081000, 28682272346, 28443899690, 28204959063, 27965446406, 27725357606,
  27484688483, 27243434790, 27001592205, 26759149410, 26516108873, 26272466051, 26028216320, 25783354975, 25537877230, 25291865985,
  25045389612, 24798266768, 24550507059, 24302090201, 24053010687, 23803278298, 23552871940, 23301785813, 23050109027, 22797740383,
  22544673693, 22290902673, 22036420880, 21781221749, 21525298596, 21268661710, 21011286921, 20753167099, 20494294919, 20234680927,
  19974299433, 19713142638, 19451221241, 19188508294, 18925052979, 18660808427, 18395746371, 18129857795, 17863133409, 17595563704,
  17327159778, 17057890707, 16787746196, 16516715690, 16244788295, 15971975307, 15698242696, 15423578590, 15147970784, 14871441002,
  14593960075, 14315462602, 14035989111, 13755513108, 13473997458, 13191467996, 12907864539, 12623222486, 12337467415, 12050620500,
  11762652920, 11473543822, 11183277264, 10891828938, 10599173331, 10305291507, 10010159791, 9713753640, 9416049283, 9117014361,
  8816644784, 8514885164, 8211703611, 7907066501, 7600938028, 7293279920, 6984052312, 6673211556, 6360712124, 6046504564,
  5730547304, 5412768341, 5093105717, 4771492225, 4447854139, 4122110533, 3794172706, 3463941772, 3131311779, 2796151155,
  2458318339, 2117650460, 1773956910, 1427013735, 1076547127, 722221725, 363609901, 0]

private def c170_m0 : List Nat :=
[0, 284199593, 567797241, 850792903, 1133186539, 1414978109, 1696167572, 1976754887, 2256740015, 2536122916,
  2814903550, 3093081878, 3370657860, 3647631456, 3924002627, 4199771334, 4474937538, 4749501200, 5023462281, 5296820743,
  5569576547, 5841729655, 6113280028, 6384227628, 6654572418, 6924314359, 7193453414, 7461989545, 7729922715, 7997252886,
  8263980022, 8530104085, 8795625039, 9060542846, 9324857471, 9588568877, 9851677027, 10114181886, 10376083417, 10637381585,
  10898076354, 11158167688, 11417655552, 11676539911, 11934820730, 12192497974, 12449571608, 12706041598, 12961907909, 13217170507,
  13471829358, 13725884428, 13979335683, 14232183089, 14484426613, 14736066221, 14987101880, 15237533558, 15487361221, 15736584837,
  15985204373, 16233219796, 16480631075, 16727438177, 16973641070, 17219239723, 17464234103, 17708624180, 17952409922, 18195591297,
  18438168275, 18680140825, 18921508916, 19162272517, 19402431598, 19641986128, 19880936077, 20119281416, 20357022114, 20594158141,
  20830689468, 21066616065, 21301937903, 21536654952, 21770767183, 22004274568, 22237177077, 22469474681, 22701167351, 22932255059,
  23162737777, 23392615475, 23621888126, 23850555701, 24078618172, 24306075510, 24532927688, 24759174677, 24984816450, 25209852978,
  25434284234, 25658110190, 25881330818, 26103946091, 26325955981, 26547360460, 26768159501, 26988353076, 27207941158, 27426923720,
  27645300734, 27863072173, 28080238010, 28296798218, 28512752770, 28728101639, 28942844797, 29156982218, 29370513875, 29583439742,
  29795759791, 30007473996, 30218582331, 30429084769, 30638981284, 30848271849, 31056956438, 31265035025, 31472507585, 31679374091,
  31885634517, 32091288838, 32296337028, 32500779062, 32704614914, 32907844559, 33110467972, 33312485129, 33513896004, 33714700572,
  33914898809, 34114490691, 34313476193, 34511855291, 34709627961, 34906794180, 35103353923, 35299307168, 35494653891, 35689394068,
  35883527677, 36077054696, 36269975101, 36462288870, 36653995982, 36845096414, 37035590144, 37225477151, 37414757413, 37603430910,
  37791497620, 37978957523, 38165810599, 38352056827, 38537696187, 38722728659, 38907154224, 39090972863, 39274184557, 39456789287,
  39638787034, 39820177780, 40000961508, 40181138199, 40360707836, 40539670402, 40718025880, 40895774253, 41072915504, 41249449618,
  41425376579, 41600696371, 41775408979, 41949514388, 42123012583, 42295903550, 42468187274, 42639863742, 42810932940, 42981394855,
  43151249474, 43320496784, 43489136772, 43657169426, 43824594735, 43991412686, 44157623269, 44323226472, 44488222285, 44652610697,
  44816391697, 44979565276, 45142131424, 45304090132, 45465441390, 45626185190, 45786321523, 45945850380, 46104771753, 46263085634,
  46420792016, 46577890891, 46734382251, 46890266090, 47045542401, 47200211177, 47354272411, 47507726098, 47660572231, 47812810805,
  47964441813, 48115465250, 48265881111, 48415689391, 48564890084, 48713483185, 48861468689, 49008846592, 49155616888, 49301779573,
  49447334643, 49592282093, 49736621918, 49880354114, 50023478676, 50165995599, 50307904879, 50449206512, 50589900493, 50729986817,
  50869465479, 51008336474, 51146599797, 51284255443, 51421303406, 51557743681, 51693576261, 51828801141, 51963418314, 52097427774,
  52230829513, 52363623524, 52495809799, 52627388330, 52758359108, 52888722124, 53018477368, 53147624830, 53276164499, 53404096363,
  53531420410, 53658136627, 53784245001, 53909745516, 54034638158, 54158922911, 54282599760, 54405668688, 54528129678, 54649982713,
  54771227777, 54891864851, 55011893918, 55131314961, 55250127961, 55368332901, 55485929763, 55602918530, 55719299184, 55835071707,
  55950236082, 56064792292, 56178740320, 56292080149, 56404811763, 56516935146, 56628450283, 56739357158, 56849655757, 56959346065,
  57068428069, 57176901755, 57284767111, 57392024124, 57498672782, 57604713075, 57710144992, 57814968523, 57919183660, 58022790393,
  58125788715, 58228178619, 58329960098, 58431133147, 58531697761, 58631653936, 58731001669, 58829740957, 58927871798, 59025394191,
  59122308136, 59218613634, 59314310686, 59409399295, 59503879463, 59597751195, 59691014495, 59783669370, 59875715825, 59967153868,
  60057983508, 60148204753, 60237817613, 60326822099, 60415218223, 60503005997, 60590185434, 60676756548, 60762719354, 60848073868,
  60932820106, 61016958086, 61100487825, 61183409343, 61265722659, 61347427793, 61428524767, 61509013602, 61588894321, 61668166947,
  61746831504, 61824888017, 61902336510, 61979177010, 62055409543, 62131034137, 62206050819, 62280459618, 62354260563, 62427453683,
  62500039008, 62572016569, 62643386397, 62714148523, 62784302979, 62853849798, 62922789012, 62991120654, 63058844757, 63125961355,
  63192470481, 63258372170, 63323666455, 63388353371, 63452432951, 63515905230, 63578770242, 63641028021, 63702678602, 63763722018,
  63824158303, 63883987491, 63943209615, 64001824708, 64059832802, 64117233930, 64174028124, 64230215415, 64285795833, 64340769409,
  64395136171, 64448896149, 64502049370, 64554595861, 64606535648, 64657868756, 64708595210, 64758715031, 64808228242, 64857134863,
  64905434913, 64953128409, 65000215368, 65046695804, 65092569730, 65137837157, 65182498094, 65226552549, 65270000527, 65312842031,
  65355077063, 65396705621, 65437727701, 65478143297, 65517952400, 65557154999, 65595751079, 65633740622, 65671123608, 65707900013,
  65744069809, 65779632966, 65814589448, 65848939218, 65882682232, 65915818444, 65948347802, 65980270250, 66011585727, 66042294168,
  66072395501, 66101889648, 66130776527, 66159056049, 66186728119, 66213792633, 66240249482, 66266098548, 66291339705, 66315972819,
  66339997745, 66363414347, 66386222500, 66408422090, 66430013013, 66450995175, 66471368490, 66491132880, 66510288275, 66528834613,
  66546771840, 66564099910, 66580818783, 66596928427, 66612428817, 66627319936, 66641601772, 66655274321, 66668337584, 66680791570,
  66692636293, 66703871774, 66714498039, 66724515119, 66733923053, 66742721883, 66750911659, 66758492436, 66765464273, 66771827234,
  66777581388, 66782726809, 66787263575, 66791191769, 66794511476, 66797222787, 66799325796, 66800820601, 66801707303, 66801986008,
  66801656824, 66800719862, 66799175238, 66797023070, 66794263478, 66790896586, 66786922519, 66782341408, 66777153383, 66771358578,
  66764957127, 66757949167, 66750334836, 66742114274, 66733287624, 66723855028, 66713816631, 66703172578, 66691923015, 66680068090,
  66667607950, 66654542744, 66640872621, 66626597730, 66611718220, 66596234241, 66580145942, 66563453472, 66546156979, 66528256611,
  66509752516, 66490644840, 66470933729, 66450619328, 66429701780, 66408181227, 66386057809, 66363331665, 66340002932, 66316071745,
  66291538236, 66266402540, 66240664794, 66214325131, 66187383683, 66159840577, 66131695937, 66102949884, 66073602534, 66043654001,
  66013104396, 65981953827, 65950202396, 65917850201, 65884897335, 65851343886, 65817189937, 65782435565, 65747080842, 65711125834,
  65674570602, 65637415200, 65599659676, 65561304071, 65522348421, 65482792754, 65442637092, 65401881452, 65360525843, 65318570265,
  65276014710, 65232859162, 65189103597, 65144747983, 65099792277, 65054236428, 65008080375, 64961324047, 64913967364, 64866010235,
  64817452559, 64768294223, 64718535105, 64668175070, 64617213970, 64565651647, 64513487928, 64460722629, 64407355551, 64353386482,
  64298815196, 64243641451, 64187864991, 64131485545, 64074502824, 64016916525, 63958726325, 63899931885, 63840532848, 63780528836,
  63719919453, 63658704282, 63596882886, 63534454805, 63471419558, 63407776639, 63343525518, 63278665638, 63213196417, 63147117244,
  63080427480, 63013126454, 62945213464, 62876687775, 62807548617, 62737795181, 62667426620, 62596442045, 62524840523, 62452621074,
  62379782668, 62306324220, 62232244587, 62157542564, 62082216876, 62006266172, 61929689017, 61852483880, 61774649123, 61696182975,
  61617086869, 61537362219, 61457010783, 61376034468, 61294434616, 61212212550, 61129369549, 61045906898, 60961825865, 60877127699,
  60791813629, 60705884842, 60619342532, 60532187873, 60444422021, 60356046114, 60267061245, 60177468461, 60087268844, 59996463512,
  59905053455, 59813039617, 59720423033, 59627204693, 59533385595, 59438966858, 59343949386, 59248334034, 59152121668, 59055313191,
  58957909429, 58859911191, 58761319264, 58662134418, 58562357402, 58461988976, 58361029881, 58259480808, 58157342429, 58054615425,
  57951300459, 57847398237, 57742909381, 57637834398, 57532173839, 57425928234, 57319098645, 57211685100, 57103688102, 56995108131,
  56885945647, 56776201089, 56665874875, 56554967402, 56443479046, 56331410125, 56218760973, 56105531900, 55991723195, 55877335125,
  55762367934, 55646821808, 55530696946, 55413993525, 55296711699, 55178851598, 55060413292, 54941396863, 54821802372, 54701629854,
  54580879320, 54459550756, 54337644125, 54215159362, 54092096337, 53968454936, 53844235019, 53719436418, 53594058939, 53468102362,
  53341566955, 53214453387, 53086761256, 52958490219, 52829639816, 52700209557, 52570199012, 52439607631, 52308434831, 52176680558,
  52044344163, 51911424963, 51777922244, 51643835258, 51509163221, 51373905316, 51238060791, 51101628756, 50964608285, 50826998413,
  50688798244, 50550006735, 50410622804, 50270645439, 50130073474, 49988906039, 49847141995, 49704780043, 49561818838, 49418256988,
  49274093054, 49129325670, 48983953297, 48837974345, 48691387169, 48544190072, 48396381432, 48247959436, 48098922214, 47949267833,
  47798994500, 47648100261, 47496582789, 47344440008, 47191669700, 47038269440, 46884236971, 46729569693, 46574265232, 46418320788,
  46261733704, 46104501167, 45946620260, 45788087988, 45628901230, 45469056736, 45308551161, 45147381041, 44985542789, 44823032699,
  44659846895, 44495981502, 44331432340, 44166195068, 44000265171, 43833637950, 43666308510, 43498271748, 43329522337, 43160054712,
  42989863049, 42818941315, 42647283089, 42474881623, 42301729813, 42127820164, 41953144748, 41777695162, 41601462472, 41424437172,
  41246609038, 41067967074, 40888499390, 40708193046, 40527033859, 40345006120, 40162092239, 39978272215, 39793521977, 39608383938,
  39422856358, 39236999076, 39050839338, 38864282723, 38677327428, 38489967364, 38302204956, 38114038345, 37925465651, 37736484973,
  37547090004, 37357283195, 37167062585, 36976426193, 36785372017, 36593893511, 36401984046, 36209650664, 36016900492, 35823712919,
  35630081086, 35436021541, 35241527391, 35046601176, 34851264586, 34655481845, 34459245808, 34262558968, 34065428752, 33867842956,
  33669799149, 33471294862, 33272327618, 33072894897, 32872999254, 32672638140, 32471803801, 32270493581, 32068710067, 31866450572,
  31663723015, 31460514015, 31256804584, 31052602662, 30847905364, 30642803384, 30437122418, 30230942749, 30024261363, 29817075203,
  29609381172, 29401176128, 29192456886, 28983220216, 28773456941, 28563169644, 28352354954, 28141009450, 27929129662, 27716712066,
  27503746897, 27290236723, 27076177859, 26861566576, 26646399061, 26430664989, 26214366915, 25997500870, 25780062795, 25562048577,
  25343454036, 25124274924, 24904506921, 24684138708, 24463172753, 24241604513, 24019429364, 23796642601, 23573239437, 23349302774,
  23124900983, 22899852721, 22674167594, 22447825318, 22220820386, 21993162579, 21764830803, 21535819258, 21306217054, 21075922991,
  20844930883, 20613234445, 20380827233, 20147702684, 19913854113, 19679291809, 19443991602, 19207946362, 18971148764, 18733609354,
  18495302442, 18256220229, 18016373414, 17775735049, 17534354316, 17292184346, 17049196872, 16805382878, 16560733074, 16315237951,
  16068908607, 15821714118, 15573644189, 15324688265, 15074835452, 14824097046, 14572439017, 14319849493, 14066316269, 13811861069,
  13556454724, 13300031833, 13042632924, 12784231503, 12524790435, 12264335555, 12002806680, 11740239209, 11476558720, 11211786387,
  10945893389, 10678858873, 10410666897, 10141293153, 9870712127, 9598904885, 9325847751, 9051516182, 8775886407, 8498926067,
  8220631072, 7940946034, 7659839063, 7377276535, 7093222644, 6807639118, 6520486092, 6231719918, 5941295068, 5649162090,
  5355279412, 5059575030, 4761986988, 4462448078, 4160884574, 3857215550, 3551352305, 3243195953, 2932640542, 2619554500,
  2303796266, 1985202969, 1663584001, 1338715408, 1010323381, 678072561, 341535319, 0]

private def c170_out : List Nat :=
[0, 282621271, 564642654, 846064124, 1126885656, 1407107225, 1686728806, 1965750375, 2244171907, 2521993377,
  2799214761, 3075836035, 3351857174, 3627278154, 3902098951, 4176319540, 4449939898, 4722960001, 4995379825, 5267199346,
  5538418541, 5809037386, 6079055858, 6348473933, 6617291588, 6885508800, 7153125545, 7420141801, 7686557545, 7952372754,
  8217587405, 8482201475, 8746214942, 9009627784, 9272439978, 9534651502, 9796262333, 10057272450, 10317681831, 10577490454,
  10836698297, 11095305338, 11353311556, 11610716930, 11867521438, 12123725059, 12379327772, 12634329556, 12888730390, 13142530253,
  13395729125, 13648326985, 13900323812, 14151719586, 14402514287, 14652707895, 14902300389, 15151291750, 15399681958, 15647470993,
  15894658835, 16141245465, 16387230863, 16632615010, 16877397887, 17121579475, 17365159755, 17608138708, 17850516315, 18092292557,
  18333467416, 18574040873, 18814012909, 19053383507, 19292152648, 19530320313, 19767886485, 20004851146, 20241214278, 20476975863,
  20712135883, 20946694321, 21180651159, 21414006379, 21646759964, 21878911896, 22110462158, 22341410733, 22571757604, 22801502753,
  23030646163, 23259187817, 23487127698, 23714465789, 23941202073, 24167336532, 24392869150, 24617799910, 24842128795, 25065855787,
  25288980870, 25511504027, 25733425241, 25954744495, 26175461772, 26395577055, 26615090327, 26834001571, 27052310770, 27270017907,
  27487122966, 27703625929, 27919526779, 28134825500, 28349522074, 28563616485, 28777108716, 28989998749, 29202286568, 29413972156,
  29625055496, 29835536572, 30045415366, 30254691862, 30463366043, 30671437892, 30878907392, 31085774527, 31292039280, 31497701635,
  31702761575, 31907219084, 32111074145, 32314326742, 32516976858, 32719024478, 32920469585, 33121312163, 33321552196, 33521189668,
  33720224564, 33918656867, 34116486562, 34313713633, 34510338065, 34706359843, 34901778951, 35096595374, 35290809097, 35484420106,
  35677428385, 35869833920, 36061636697, 36252836701, 36443433918, 36633428333, 36822819933, 37011608704, 37199794633, 37387377706,
  37574357910, 37760735231, 37946509657, 38131681175, 38316249772, 38500215436, 38683578155, 38866337917, 39048494710, 39230048522,
  39410999342, 39591347159, 39771091961, 39950233738, 40128772479, 40306708174, 40484040812, 40660770383, 40836896878, 41012420287,
  41187340601, 41361657810, 41535371906, 41708482880, 41880990723, 42052895428, 42224196986, 42394895390, 42564990632, 42734482704,
  42903371600, 43071657312, 43239339835, 43406419161, 43572895285, 43738768200, 43904037901, 44068704382, 44232767638, 44396227664,
  44559084455, 44721338006, 44882988313, 45044035371, 45204479177, 45364319727, 45523557017, 45682191043, 45840221803, 45997649293,
  46154473510, 46310694452, 46466312116, 46621326500, 46775737601, 46929545418, 47082749948, 47235351190, 47387349142, 47538743802,
  47689535169, 47839723242, 47989308019, 48138289499, 48286667681, 48434442564, 48581614147, 48728182429, 48874147409, 49019509086,
  49164267460, 49308422529, 49451974292, 49594922749, 49737267899, 49879009740, 50020148271, 50160683491, 50300615399, 50439943993,
  50578669272, 50716791233, 50854309875, 50991225195, 51127537191, 51263245860, 51398351199, 51532853205, 51666751874, 51800047202,
  51932739185, 52064827818, 52196313096, 52327195013, 52457473562, 52587148737, 52716220530, 52844688934, 52972553940, 53099815538,
  53226473718, 53352528469, 53477979780, 53602827638, 53727072030, 53850712942, 53973750360, 54096184270, 54218014657, 54339241505,
  54459864799, 54579884523, 54699300661, 54818113197, 54936322114, 55053927396, 55170929027, 55287326990, 55403121268, 55518311845,
  55632898706, 55746881833, 55860261212, 55973036826, 56085208660, 56196776699, 56307740928, 56418101332, 56527857898, 56637010612,
  56745559460, 56853504430, 56960845509, 57067582685, 57173715948, 57279245286, 57384170689, 57488492148, 57592209653, 57695323196,
  57797832769, 57899738366, 58001039979, 58101737603, 58201831233, 58301320865, 58400206494, 58498488118, 58596165735, 58693239343,
  58789708942, 58885574531, 58980836112, 59075493686, 59169547255, 59262996823, 59355842393, 59448083971, 59539721562, 59630755172,
  59721184808, 59811010479, 59900232193, 59988849959, 60076863788, 60164273691, 60251079680, 60337281767, 60422879966, 60507874291,
  60592264757, 60676051380, 60759234176, 60841813162, 60923788355, 61005159775, 61085927440, 61166091371, 61245651588, 61324608112,
  61402960965, 61480710169, 61557855748, 61634397725, 61710336124, 61785670971, 61860402291, 61934530109, 62008054453, 62080975349,
  62153292825, 62225006908, 62296117628, 62366625012, 62436529090, 62505829892, 62574527447, 62642621785, 62710112937, 62777000933,
  62843285804, 62908967580, 62974046292, 63038521972, 63102394650, 63165664357, 63228331125, 63290394984, 63351855965, 63412714098,
  63472969414, 63532621942, 63591671713, 63650118756, 63707963099, 63765204772, 63821843802, 63877880217, 63933314044, 63988145309,
  64042374037, 64096000253, 64149023981, 64201445244, 64253264063, 64304480460, 64355094454, 64405106065, 64454515309, 64503322203,
  64551526761, 64599128997, 64646128922, 64692526547, 64738321880, 64783514927, 64828105694, 64872094183, 64915480395, 64958264328,
  65000445979, 65042025342, 65083002409, 65123377169, 65163149608, 65202319709, 65240887453, 65278852818, 65316215778, 65352976304,
  65389134364, 65424689922, 65459642938, 65493993368, 65527741165, 65560886276, 65593428645, 65625368211, 65656704907, 65687438663,
  65717569401, 65747097039, 65776021489, 65804342657, 65832060441, 65859174734, 65885685420, 65911592376, 65936895470, 65961594562,
  65985689502, 66009180149, 66032066372, 66054348050, 66076025074, 66097097344, 66117564767, 66137427260, 66156684747, 66175337160,
  66193384438, 66210826528, 66227663385, 66243894970, 66259521252, 66274542206, 66288957815, 66302768067, 66315972957, 66328572487,
  66340566664, 66351955502, 66362739019, 66372917241, 66382490198, 66391457926, 66399820467, 66407577869, 66414730184, 66421277469,
  66427219786, 66432557201, 66437289784, 66441417610, 66444940758, 66447859310, 66450173353, 66451882977, 66452988276, 66453489348,
  66453386292, 66452679213, 66451368218, 66449453417, 66446934923, 66443812850, 66440087317, 66435758446, 66430826360, 66425291183,
  66419153042, 66412412065, 66405068382, 66397122126, 66388573430, 66379422429, 66369669259, 66359314056, 66348356959, 66336798106,
  66324637637, 66311875692, 66298512411, 66284547935, 66269982405, 66254815961, 66239048745, 66222680896, 66205712554, 66188143859,
  66169974949, 66151205962, 66131837035, 66111868304, 66091299904, 66070131967, 66048364625, 66025998009, 66003032246, 65979467462,
  65955303782, 65930541330, 65905180235, 65879220621, 65852662611, 65825506323, 65797751873, 65769399372, 65740448928, 65710900645,
  65680754625, 65650010967, 65618669765, 65586731107, 65554195078, 65521061756, 65487331215, 65453003523, 65418078744, 65382556934,
  65346438145, 65309722422, 65272409803, 65234500322, 65195994004, 65156890869, 65117190930, 65076894195, 65036000662, 64994510324,
  64952423163, 64909739154, 64866458264, 64822580452, 64778105666, 64733033845, 64687364919, 64641098809, 64594235426, 64546774669,
  64498716427, 64450060579, 64400806994, 64350955527, 64300506023, 64249458313, 64197812215, 64145567536, 64092724068, 64039281590,
  63985239867, 63930598648, 63875357668, 63819516647, 63763075287, 63706033275, 63648390280, 63590145953, 63531299928, 63471851818,
  63411801219, 63351147704, 63289890827, 63228030120, 63165565092, 63102495228, 63038819989, 62974538809, 62909651097, 62844156234,
  62778053571, 62711342428, 62644022095, 62576091827, 62507550845, 62438398332, 62368633432, 62298255246, 62227262833, 62155655204,
  62083431320, 62010590087, 61937130354, 61863050906, 61788350460, 61713027655, 61637081048, 61560509100, 61483310163, 61405482458,
  61327027402, 61247946394, 61168241176, 61087913642, 61006965117, 60925396909, 60843210282, 60760406508, 60676986839, 60592952509,
  60508304734, 60423044685, 60337173541, 60250692463, 60163602593, 60075905055, 59987600927, 59898691242, 59809177069, 59719059511,
  59628339545, 59537018102, 59445096203, 59352574824, 59259454950, 59165737688, 59071423927, 58976514509, 58881010287, 58784912151,
  58688220915, 58590937374, 58493062303, 58394596459, 58295540578, 58195895408, 58095661678, 57994840066, 57893431231, 57791435843,
  57688854552, 57585688052, 57481936953, 57377601750, 57272682982, 57167181168, 57061097357, 56954431567, 56847184287, 56739355987,
  56630947115, 56521958099, 56412389346, 56302241241, 56191514148, 56080208376, 55968324246, 55855862058, 55742822089, 55629204596,
  55515009812, 55400237912, 55284889085, 55168963497, 55052461291, 54935382588, 54817727445, 54699495936, 54580688110, 54461303992,
  54341343584, 54220806861, 54099693775, 53978004252, 53855738153, 53732895353, 53609475701, 53485479021, 53360905109, 53235753735,
  53110025157, 52983720035, 52856837957, 52729378571, 52601341407, 52472725966, 52343531809, 52213758376, 52083405076, 51952471845,
  51820958025, 51688862925, 51556185821, 51422925955, 51289082536, 51154654738, 51019641800, 50884042823, 50747856872, 50611082974,
  50473720224, 50335767571, 50197223925, 50058088264, 49918359415, 49778036500, 49637118371, 49495603720, 49353491195, 49210779395,
  49067466874, 48923552258, 48779034000, 48633910500, 48488180108, 48341841117, 48194891898, 48047330631, 47899155438, 47750364378,
  47600955650, 47450927293, 47300276972, 47149002605, 46997101965, 46844572620, 46691412306, 46537618416, 46383188567, 46228119954,
  46072409911, 45916055620, 45759054155, 45601402514, 45443097571, 45284136066, 45124514649, 44964229850, 44803278074, 44641655607,
  44479358569, 44316383076, 44152724943, 43988379820, 43823343187, 43657610339, 43491176373, 43324036181, 43156184429, 42987615545,
  42818323700, 42648302854, 42477546579, 42306048121, 42133800370, 41960795825, 41787026551, 41612484140, 41437159651, 41261043573,
  41084125675, 40906394956, 40727839520, 40548446420, 40368201468, 40187088949, 40005091267, 39822188415, 39638356317, 39454136418,
  39269526978, 39084587836, 38899346238, 38713707763, 38527670608, 38341228684, 38154384416, 37967135945, 37779481391, 37591418853,
  37402942024, 37214053355, 37024750885, 36835032633, 36644896597, 36454336231, 36263344906, 36071929664, 35880097632, 35687828199,
  35495114506, 35301973101, 35108397091, 34914389016, 34719970566, 34525105965, 34329788068, 34134019368, 33937807292, 33741139636,
  33544013969, 33346427822, 33148378718, 32949864137, 32750886634, 32551443660, 32351527461, 32151135381, 31950270007, 31748928652,
  31547119235, 31344828375, 31142037084, 30938753302, 30734974144, 30530790304, 30326027478, 30120765949, 29915002703, 29708734683,
  29501958792, 29294671888, 29086870786, 28878552256, 28669707121, 28460337964, 28250441414, 28040014050, 27829052402, 27617552946,
  27405505917, 27192913883, 26979773159, 26766080016, 26551830641, 26337014709, 26121634775, 25905686870, 25689166935, 25472070857,
  25254394456, 25036133484, 24817283621, 24597833548, 24377785733, 24157135633, 23935878624, 23714010001, 23491524977, 23268506454,
  23045022803, 22820892681, 22596125694, 22370701558, 22144614766, 21917875099, 21690461463, 21462368058, 21233683994, 21004308071,
  20774234103, 20543455805, 20311966733, 20079760324, 19846829893, 19613185729, 19378803662, 19143676562, 18907797104, 18671175834,
  18433787062, 18195622989, 17956694314, 17716974089, 17476511496, 17235259666, 16993190332, 16750294478, 16506562814, 16261985831,
  16016574627, 15770298278, 15523146489, 15275108705, 15026174032, 14776353766, 14525613877, 14273942493, 14021327409, 13767790349,
  13513302144, 13257797393, 13001316624, 12743833343, 12485310415, 12225773675, 11965162940, 11703513609, 11440751260, 11176897067,
  10911922209, 10645805833, 10378531997, 10110076393, 9840413507, 9569524405, 9297385411, 9023971982, 8749260347, 8473218147,
  8195841292, 7917074394, 7636885563, 7355241175, 7072105424, 6787440038, 6501205152, 6213357118, 5923850408, 5632635570,
  5339671032, 5044884790, 4748214888, 4449594118, 4148948754, 3846197870, 3541252765, 3234014553, 2924377282, 2612209380,
  2297369286, 1979694129, 1658993301, 1335042848, 1007568961, 676236281, 340617179, 0]

private def c171_out : List Nat :=
[0, 280371847, 560147766, 839327743, 1117911765, 1395899818, 1673291888, 1950087961, 2226288024, 2501892064,
  2776900067, 3051312019, 3325127907, 3598347718, 3870971439, 4142999056, 4414430556, 4685265926, 4955505153, 5225148223,
  5494195124, 5762645843, 6030500367, 6297758683, 6564420779, 6830486641, 7095956257, 7360829615, 7625106701, 7888787504,
  8151872011, 8414360209, 8676252086, 8937547630, 9198246829, 9458349671, 9717856144, 9976766235, 10235079933, 10492797226,
  10749918102, 11006442549, 11262370556, 11517702111, 11772437202, 12026575818, 12280117948, 12533063580, 12785412703, 13037165305,
  13288321376, 13538880904, 13788843879, 14038210289, 14286980124, 14535153373, 14782730025, 15029710069, 15276093495, 15521880292,
  15767070449, 16011663956, 16255660803, 16499060979, 16741864474, 16984071278, 17225681381, 17466694772, 17707111441, 17946931379,
  18186154575, 18424781020, 18662810703, 18900243615, 19137079745, 19373319085, 19608961624, 19844007352, 20078456260, 20312308338,
  20545563577, 20778221967, 21010283498, 21241748161, 21472615946, 21702886843, 21932560843, 22161637936, 22390118113, 22618001364,
  22845287679, 23071977049, 23298069464, 23523564914, 23748463390, 23972764881, 24196469378, 24419576871, 24642087350, 24864000805,
  25085317226, 25306036603, 25526158926, 25745684185, 25964612370, 26182943470, 26400677475, 26617814375, 26834354160, 27050296820,
  27265642344, 27480390721, 27694541942, 27908095995, 28121052871, 28333412558, 28545175047, 28756340326, 28966908386, 29176879215,
  29386252803, 29595029140, 29803208215, 30010790017, 30217774536, 30424161761, 30629951681, 30835144286, 31039739566, 31243737510,
  31447138107, 31649941347, 31852147220, 32053755715, 32254766822, 32455180530, 32654996829, 32854215709, 33052837160, 33250861172,
  33448287735, 33645116838, 33841348472, 34036982627, 34232019293, 34426458461, 34620300121, 34813544263, 35006190879, 35198239958,
  35389691492, 35580545472, 35770801888, 35960460732, 36149521995, 36337985668, 36525851743, 36713120212, 36899791066, 37085864297,
  37271339897, 37456217859, 37640498174, 37824180836, 38007265836, 38189753168, 38371642824, 38552934798, 38733629083, 38913725672,
  39093224559, 39272125737, 39450429201, 39628134944, 39805242961, 39981753246, 40157665794, 40332980600, 40507697658, 40681816964,
  40855338513, 41028262301, 41200588323, 41372316575, 41543447054, 41713979755, 41883914675, 42053251811, 42221991159, 42390132716,
  42557676480, 42724622448, 42890970617, 43056720985, 43221873550, 43386428310, 43550385264, 43713744410, 43876505746, 44038669271,
  44200234984, 44361202884, 44521572970, 44681345242, 44840519699, 44999096341, 45157075167, 45314456178, 45471239373, 45627424753,
  45783012318, 45938002068, 46092394004, 46246188127, 46399384437, 46551982935, 46703983621, 46855386497, 47006191563, 47156398821,
  47306008271, 47455019915, 47603433753, 47751249787, 47898468017, 48045088445, 48191111072, 48336535898, 48481362925, 48625592153,
  48769223583, 48912257215, 49054693050, 49196531089, 49337771331, 49478413777, 49618458427, 49757905280, 49896754335, 50035005592,
  50172659049, 50309714706, 50446172560, 50582032609, 50717294851, 50851959283, 50986025902, 51119494705, 51252365687, 51384638843,
  51516314168, 51647391657, 51777871303, 51907753099, 52037037037, 52165723109, 52293811305, 52421301616, 52548194030, 52674488536,
  52800185122, 52925283775, 53049784482, 53173687228, 53296992000, 53419698782, 53541807560, 53663318318, 53784231041, 53904545714,
  54024262320, 54143380843, 54261901267, 54379823577, 54497147756, 54613873787, 54730001655, 54845531345, 54960462840, 55074796125,
  55188531184, 55301668003, 55414206566, 55526146859, 55637488868, 55748232579, 55858377978, 55967925053, 56076873791, 56185224179,
  56292976206, 56400129861, 56506685133, 56612642012, 56718000488, 56822760552, 56926922196, 57030485412, 57133450193, 57235816532,
  57337584423, 57438753861, 57539324841, 57639297360, 57738671414, 57837447000, 57935624117, 58033202764, 58130182940, 58226564646,
  58322347883, 58417532652, 58512118956, 58606106799, 58699496184, 58792287116, 58884479601, 58976073645, 59067069255, 59157466439,
  59247265205, 59336465563, 59425067523, 59513071095, 59600476291, 59687283123, 59773491604, 59859101747, 59944113567, 60028527079,
  60112342298, 60195559241, 60278177924, 60360198366, 60441620584, 60522444597, 60602670425, 60682298088, 60761327606, 60839759001,
  60917592294, 60994827507, 61071464664, 61147503787, 61222944901, 61297788030, 61372033199, 61445680432, 61518729756, 61591181196,
  61663034779, 61734290531, 61804948480, 61875008652, 61944471075, 62013335777, 62081602786, 62149272129, 62216343834, 62282817930,
  62348694444, 62413973405, 62478654841, 62542738779, 62606225248, 62669114275, 62731405887, 62793100112, 62854196977, 62914696508,
  62974598731, 63033903672, 63092611356, 63150721808, 63208235052, 63265151111, 63321470008, 63377191765, 63432316403, 63486843943,
  63540774404, 63594107804, 63646844160, 63698983489, 63750525806, 63801471124, 63851819456, 63901570813, 63950725204, 63999282638,
  64047243121, 64094606657, 64141373249, 64187542899, 64233115605, 64278091364, 64322470171, 64366252019, 64409436897, 64452024794,
  64494015695, 64535409582, 64576206435, 64616406230, 64656008942, 64695014541, 64733422994, 64771234265, 64808448315, 64845065100,
  64881084572, 64916506680, 64951331369, 64985558578, 65019188242, 65052220292, 65084654652, 65116491243, 65147729979, 65178370768,
  65208413513, 65237858109, 65266704444, 65294952401, 65322601853, 65349652666, 65376104697, 65401957793, 65427211810, 65451866613,
  65475922077, 65499378086, 65522234537, 65544491333, 65566148387, 65587205619, 65607662957, 65627520336, 65646777699, 65665434995,
  65683492181, 65700949221, 65717806085, 65734062751, 65749719202, 65764775429, 65779231427, 65793087197, 65806342748, 65818998094,
  65831053253, 65842508250, 65853363115, 65863617883, 65873272595, 65882327297, 65890782040, 65898636879, 65905891873, 65912547087,
  65918602589, 65924058451, 65928914748, 65933171561, 65936828973, 65939887070, 65942345943, 65944205686, 65945466395, 65946128170,
  65946191114, 65945655333, 65944520934, 65942788028, 65940456728, 65937527152, 65933999417, 65929873642, 65925149948, 65919828458,
  65913909297, 65907392590, 65900278465, 65892567051, 65884258478, 65875352876, 65865850376, 65855751111, 65845055213, 65833762816,
  65821874053, 65809389057, 65796307962, 65782630902, 65768358010, 65753489419, 65738025261, 65721965668, 65705310771, 65688060700,
  65670215585, 65651775553, 65632740731, 65613111244, 65592887215, 65572068767, 65550656019, 65528649089, 65506048092, 65482853146,
  65459064370, 65434681880, 65409705790, 65384136210, 65357973246, 65331217001, 65303867574, 65275925061, 65247389555, 65218261146,
  65188539919, 65158225954, 65127319326, 65095820105, 65063728356, 65031044139, 64997767507, 64963898509, 64929437187, 64894383578,
  64858737712, 64822499612, 64785669296, 64748246774, 64710232051, 64671625126, 64632425989, 64592634623, 64552251003, 64511275095,
  64469706857, 64427546239, 64384793181, 64341447614, 64297509460, 64252978631, 64207855030, 64162138548, 64115829066, 64068926455,
  64021430576, 63973341277, 63924658393, 63875381749, 63825511156, 63775046413, 63723987305, 63672333603, 63620085065, 63567241434,
  63513802437, 63459767787, 63405137180, 63349910297, 63294086800, 63237666335, 63180648529, 63123032989, 63064819305, 63006007046,
  62946595760, 62886584973, 62825974190, 62764762892, 62702950534, 62640536548, 62577520337, 62513901279, 62449678721, 62384851981,
  62319420346, 62253383069, 62186739368, 62119488424, 62051629379, 61983161335, 61914083350, 61844394434, 61774093548, 61703179601,
  61631651442, 61559507859, 61486747571, 61413369223, 61339371375, 61264752493, 61189510937, 61113644935, 61037155882, 60960045153,
  60882314106, 60803964440, 60724998004, 60645416084, 60565219948, 60484410821, 60402989934, 60320958502, 60238317720, 60155068765,
  60071212772, 59986750882, 59901684218, 59816013885, 59729740971, 59642866518, 59555391524, 59467317021, 59378644078, 59289373637,
  59199506593, 59109043935, 59017986604, 58926335551, 58834091848, 58741256352, 58647829873, 58553813230, 58459207282, 58364012811,
  58268230581, 58171861335, 58074905799, 57977364680, 57879238695, 57780528542, 57681234870, 57581358308, 57480899497, 57379859059,
  57278237658, 57176035876, 57073254180, 56969893082, 56865953073, 56761435172, 56656339372, 56550666137, 56444415909, 56337589111,
  56230186144, 56122207390, 56013653209, 55904523939, 55794819865, 55684541283, 55573688469, 55462261677, 55350261139, 55237687065,
  55124539607, 55010818931, 54896525180, 54781658475, 54666218914, 54550206534, 54433621386, 54316463499, 54198732876, 54080429498,
  53961553320, 53842104273, 53722082264, 53601487134, 53480318738, 53358576907, 53236261445, 53113372130, 52989908713, 52865871431,
  52741260921, 52616076754, 52490318560, 52363985854, 52237078120, 52109594902, 51981535625, 51852899682, 51723686992, 51593896881,
  51463528644, 51332581542, 51201054805, 51068947627, 50936259168, 50802988654, 50669135174, 50534697779, 50399675485, 50264067374,
  50127872384, 49991089412, 49853717426, 49715755242, 49577201969, 49438056449, 49298317364, 49157983352, 49017053005, 48875524866,
  48733397553, 48590669511, 48447339133, 48303404760, 48158864679, 48013717253, 47867960657, 47721593005, 47574612352, 47427016892,
  47278804657, 47129973309, 46980520762, 46830444785, 46679742945, 46528412972, 46376452260, 46223858423, 46070628655, 45916760289,
  45762250507, 45607096384, 45451294919, 45294842987, 45137737332, 44979974606, 44821551342, 44662463950, 44502708722, 44342281782,
  44181179253, 44019396958, 43856930556, 43693775536, 43529927203, 43365380667, 43200130832, 43034172378, 42867499749, 42700107132,
  42531988505, 42363137461, 42193547267, 42023210838, 41852120697, 41680268939, 41507647187, 41334246533, 41160057503, 40985069908,
  40809272791, 40632654307, 40455201566, 40276900442, 40097735292, 39917688602, 39736740461, 39554866912, 39372607294, 39189959875,
  39006922915, 38823556253, 38639887135, 38455821139, 38271356463, 38086487019, 37901215231, 37715539240, 37529457165, 37342967107,
  37156062757, 36968746567, 36781016577, 36592870804, 36404307247, 36215319361, 36025900515, 35836057753, 35645798201, 35455101248,
  35263960035, 35072391109, 34880387579, 34687951983, 34495106012, 34301813890, 34108068473, 33913872253, 33719232657, 33524137480,
  33328584292, 33132570625, 32936094001, 32739151900, 32541746876, 32343876381, 32145532661, 31946713060, 31747420166, 31547651290,
  31347414353, 31146695972, 30945477161, 30743765858, 30541559180, 30338947819, 30135757472, 29932068423, 29727877656, 29523182116,
  29317978704, 29112264279, 28906035656, 28699289606, 28492016950, 28284220273, 28075896202, 27867041318, 27657652149, 27447725173,
  27237250623, 27026231068, 26814662823, 26602542159, 26389865264, 26176621811, 25962814356, 25748438931, 25533491475, 25317967876,
  25101863955, 24885175463, 24667898080, 24450020486, 24231545151, 24012467531, 23792783002, 23572486859, 23351574315, 23130128271,
  22908217100, 22685659457, 22462464950, 22238613293, 22014098980, 21788931792, 21563090635, 21336569709, 21109458124, 20881654681,
  20653153192, 20423947374, 20194030782, 19963396853, 19732038901, 19499967217, 19267157629, 19033603008, 18799296029, 18564247238,
  18328430946, 18091839353, 17854483157, 17616335411, 17377445298, 17137765947, 16897269093, 16655945718, 16413786533, 16170782030,
  15926943306, 15682239436, 15436660127, 15190194823, 14942832629, 14694584842, 14445417432, 14195318527, 13944275922, 13692311341,
  13439395615, 13185463343, 12930555053, 12674644252, 12417693803, 12159729543, 11900691287, 11640614435, 11379424566, 11117142852,
  10853740474, 10589196577, 10323495220, 10056612095, 9788521689, 9519205066, 9248638551, 8976797601, 8703658446, 8429188725,
  8153384349, 7876189930, 7597573579, 7317501670, 7035938399, 6752845492, 6468183085, 6181907530, 5893973299, 5604330940,
  5312938882, 5019725120, 4724627697, 4427579407, 4128506523, 3827328119, 3523955494, 3218289761, 2910224969, 2599629547,
  2286361932, 1970259254, 1651130905, 1328752931, 1002851524, 673091323, 339044700, 0]

private def c172_out : List Nat :=
[0, 279956507, 559318533, 838086059, 1116259066, 1393837535, 1670821448, 1947210786, 2223005531, 2498205665,
  2772811169, 3046822025, 3320238214, 3593059719, 3865286522, 4136918604, 4407955948, 4678398536, 4948246351, 5217499375,
  5486157591, 5754220981, 6021689528, 6288563214, 6554842023, 6820525937, 7085614940, 7350109014, 7614008143, 7877312311,
  8140021500, 8402135695, 8663654878, 8924579034, 9184908146, 9444642198, 9703781175, 9962325060, 10220273837, 10477627491,
  10734386006, 10990549366, 11246117556, 11501090561, 11755468365, 12009250954, 12262438312, 12515030424, 12767027275, 13018428851,
  13269235136, 13519446116, 13769061777, 14018082104, 14266507083, 14514336699, 14761570939, 15008209788, 15254253232, 15499701257,
  15744553850, 15988810996, 16232472683, 16475538896, 16718009622, 16959884848, 17201164560, 17441848745, 17681937389, 17921430480,
  18160328005, 18398629950, 18636336303, 18873447050, 19109962179, 19345881677, 19581205532, 19815933731, 20050066261, 20283603109,
  20516544263, 20748889711, 20980639440, 21211793438, 21442351692, 21672314190, 21901680919, 22130451867, 22358627022, 22586206371,
  22813189902, 23039577603, 23265369461, 23490565464, 23715165600, 23939169856, 24162578219, 24385390677, 24607607218, 24829227829,
  25050252498, 25270681212, 25490513958, 25709750724, 25928391498, 26146436266, 26363885016, 26580737736, 26796994413, 27012655034,
  27227719586, 27442188057, 27656060434, 27869336704, 28082016854, 28294100872, 28505588745, 28716480460, 28926776005, 29136475367,
  29345578533, 29554085490, 29761996226, 29969310728, 30176028983, 30382150978, 30587676701, 30792606140, 30996939282, 31200676114,
  31403816624, 31606360800, 31808308629, 32009660099, 32210415197, 32410573912, 32610136231, 32809102142, 33007471633, 33205244693,
  33402421309, 33599001470, 33794985164, 33990372379, 34185163104, 34379357328, 34572955039, 34765956226, 34958360878, 35150168985,
  35341380535, 35531995517, 35722013922, 35911435738, 36100260955, 36288489563, 36476121552, 36663156913, 36849595635, 37035437709,
  37220683125, 37405331874, 37589383947, 37772839334, 37955698027, 38137960018, 38319625297, 38500693857, 38681165689, 38861040786,
  39040319139, 39219000741, 39397085584, 39574573661, 39751464965, 39927759490, 40103457228, 40278558173, 40453062318, 40626969658,
  40800280186, 40972993897, 41145110785, 41316630845, 41487554071, 41657880459, 41827610004, 41996742701, 42165278545, 42333217533,
  42500559660, 42667304923, 42833453317, 42999004840, 43163959488, 43328317258, 43492078147, 43655242152, 43817809270, 43979779499,
  44141152837, 44301929282, 44462108832, 44621691484, 44780677238, 44939066091, 45096858043, 45254053092, 45410651236, 45566652475,
  45722056808, 45876864234, 46031074753, 46184688364, 46337705066, 46490124859, 46641947742, 46793173716, 46943802779, 47093834932,
  47243270175, 47392108507, 47540349928, 47687994438, 47835042036, 47981492723, 48127346498, 48272603361, 48417263311, 48561326348,
  48704792471, 48847661680, 48989933974, 49131609352, 49272687812, 49413169354, 49553053976, 49692341676, 49831032452, 49969126302,
  50106623223, 50243523212, 50379826266, 50515532382, 50650641556, 50785153783, 50919069059, 51052387378, 51185108735, 51317233123,
  51448760536, 51579690966, 51710024405, 51839760844, 51968900273, 52097442682, 52225388061, 52352736397, 52479487677, 52605641889,
  52731199018, 52856159050, 52980521970, 53104287763, 53227456413, 53350027905, 53472002221, 53593379346, 53714159263, 53834341954,
  53953927403, 54072915593, 54191306507, 54309100127, 54426296437, 54542895419, 54658897057, 54774301334, 54889108234, 55003317740,
  55116929836, 55229944506, 55342361735, 55454181507, 55565403808, 55676028623, 55786055938, 55895485740, 56004318015, 56112552751,
  56220189935, 56327229556, 56433671603, 56539516064, 56644762930, 56749412192, 56853463840, 56956917866, 57059774263, 57162033024,
  57263694142, 57364757612, 57465223428, 57565091587, 57664362084, 57763034917, 57861110084, 57958587583, 58055467414, 58151749576,
  58247434070, 58342520898, 58437010062, 58530901564, 58624195409, 58716891601, 58808990145, 58900491047, 58991394313, 59081699951,
  59171407969, 59260518376, 59349031181, 59436946395, 59524264029, 59610984094, 59697106603, 59782631569, 59867559006, 59951888928,
  60035621350, 60118756288, 60201293759, 60283233779, 60364576366, 60445321538, 60525469314, 60605019714, 60683972757, 60762328464,
  60840086856, 60917247954, 60993811781, 61069778359, 61145147712, 61219919862, 61294094834, 61367672652, 61440653341, 61513036926,
  61584823432, 61656012885, 61726605311, 61796600736, 61865999186, 61934800688, 62003005268, 62070612954, 62137623772, 62204037748,
  62269854910, 62335075284, 62399698897, 62463725776, 62527155947, 62589989436, 62652226268, 62713866470, 62774910067, 62835357083,
  62895207543, 62954461471, 63013118890, 63071179824, 63128644294, 63185512322, 63241783928, 63297459132, 63352537954, 63407020411,
  63460906521, 63514196299, 63566889761, 63618986920, 63670487789, 63721392379, 63771700700, 63821412760, 63870528566, 63919048123,
  63966971435, 64014298503, 64061029327, 64107163905, 64152702233, 64197644304, 64241990110, 64285739640, 64328892881, 64371449816,
  64413410427, 64454774693, 64495542589, 64535714089, 64575289161, 64614267772, 64652649885, 64690435460, 64727624451, 64764216811,
  64800212487, 64835611422, 64870413556, 64904618822, 64938227151, 64971238466, 65003652687, 65035469727, 65066689494, 65097311889,
  65127336807, 65156764137, 65185593760, 65213825548, 65241459367, 65268495074, 65294932515, 65320771546, 65346012032, 65370653846,
  65394696873, 65418141007, 65440986153, 65463232222, 65484879132, 65505926811, 65526375193, 65546224219, 65565473838, 65584124006,
  65602174685, 65619625845, 65636477461, 65652729516, 65668381999, 65683434903, 65697888229, 65711741984, 65724996180, 65737650834,
  65749705968, 65761161611, 65772017797, 65782274565, 65791931959, 65800990028, 65809448826, 65817308410, 65824568843, 65831230190,
  65837292522, 65842755913, 65847620441, 65851886187, 65855553236, 65858621676, 65861091598, 65862963097, 65864236271, 65864911221,
  65864988050, 65864466865, 65863347773, 65861630885, 65859316317, 65856404184, 65852894602, 65848787691, 65844083571, 65838782365,
  65832884197, 65826389191, 65819297474, 65811609174, 65803324419, 65794443338, 65784966061, 65774892718, 65764223441, 65752958361,
  65741097608, 65728641315, 65715589612, 65701942631, 65687700503, 65672863357, 65657431323, 65641404530, 65624783105, 65607567176,
  65589756868, 65571352306, 65552353613, 65532760910, 65512574317, 65491793951, 65470419929, 65448452364, 65425891370, 65402737065,
  65378989563, 65354648976, 65329715411, 65304188973, 65278069763, 65251357878, 65224053412, 65196156456, 65167667098, 65138585421,
  65108911503, 65078645418, 65047787233, 65016337012, 64984294812, 64951660686, 64918434681, 64884616837, 64850207189, 64815205766,
  64779612590, 64743427676, 64706651034, 64669282667, 64631322573, 64592770740, 64553627151, 64513891778, 64473564587, 64432645534,
  64391134569, 64349031630, 64306336648, 64263049544, 64219170228, 64174698603, 64129634559, 64083977976, 64037728725, 63990886666,
  63943451646, 63895423501, 63846802055, 63797587118, 63747778489, 63697375953, 63646379281, 63594788231, 63542602545, 63489821952,
  63436446164, 63382474878, 63327907774, 63272744516, 63216984749, 63160628101, 63103674182, 63046122580, 62987972866, 62929224589,
  62869877277, 62809930436, 62749383547, 62688236068, 62626487432, 62564137045, 62501184285, 62437628503, 62373469018, 62308705120,
  62243336064, 62177361071, 62110779325, 62043589972, 61975792117, 61907384821, 61838367098, 61768737914, 61698496181, 61627640754,
  61556170426, 61484083921, 61411379889, 61338056897, 61264113419, 61189547820, 61114358338, 61038546355, 60962113236, 60885060327,
  60807389315, 60729102035, 60650199762, 60570683754, 60490555226, 60409815400, 60328465480, 60246506653, 60163940086, 60080766904,
  59996988239, 59912605206, 59827618901, 59742030403, 59655840746, 59569050919, 59481661947, 59393674890, 59305090683, 59215910214,
  59126134463, 59035764365, 58944800863, 58853245021, 58761097689, 58668359670, 58575031778, 58481114864, 58386609705, 58291517057,
  58195837659, 58099572231, 58002721473, 57905286097, 57807266796, 57708664214, 57609478975, 57509711714, 57409363049, 57308433638,
  57206924059, 57104834775, 57002166293, 56898919100, 56795094209, 56690691612, 56585711768, 56480155116, 56374022075, 56267313044,
  56160028400, 56052168500, 55943733681, 55834724223, 55725140421, 55614982548, 55504250855, 55392945572, 55281066907, 55168615010,
  55055590045, 54941992154, 54827821456, 54713078048, 54597761965, 54481873258, 54365411954, 54248378056, 54130771543, 54012592371,
  53893840470, 53774515747, 53654618042, 53534147211, 53413103085, 53291485468, 53169294139, 53046528849, 52923189834, 52799277725,
  52674792096, 52549732578, 52424098687, 52297889910, 52171105793, 52043745763, 51915809216, 51787296070, 51658205655, 51528537269,
  51398290177, 51267463611, 51136056769, 51004068816, 50871498981, 50738346357, 50604610000, 50470288930, 50335382234, 50199888854,
  50063807694, 49927137726, 49789877771, 49652026943, 49513584088, 49374547896, 49234917011, 49094690031, 48953865508, 48812442065,
  48670418154, 48527792177, 48384562483, 48240727368, 48096285202, 47951234168, 47805572391, 47659297935, 47512409001, 47364903632,
  47216779502, 47068034534, 46918666509, 46768673005, 46618051764, 46466800191, 46314915913, 46162396138, 46009238212, 45855439330,
  45700996581, 45545906980, 45390167417, 45233774651, 45076725351, 44919016067, 44760643227, 44601603141, 44441891953, 44281505804,
  44120440537, 43958691834, 43796255205, 43633125979, 43469299290, 43304770068, 43139533018, 42973582613, 42806913068, 42639518392,
  42471392210, 42302527823, 42132918181, 41962555846, 41791432952, 41619541164, 41446871621, 41273414896, 41099160853, 40924098592,
  40748216328, 40571501238, 40393939271, 40215514865, 40036210600, 39856006670, 39674879247, 39493367460, 39311469603, 39129183945,
  38946508746, 38763503845, 38580196488, 38396492254, 38212389340, 38027881657, 37842971630, 37657657400, 37471937087, 37285808790,
  37099266202, 36912311774, 36724943545, 36537159534, 36348957739, 36160331614, 35971274530, 35781793529, 35591895738, 35401560546,
  35210781094, 35019573929, 34827932160, 34635858326, 34443374117, 34250443756, 34057060100, 33863225641, 33668947806, 33474214390,
  33279022964, 33083371058, 32887256195, 32690675855, 32493632593, 32296123859, 32098141901, 31899684062, 31700752929, 31501345815,
  31301470639, 31101114020, 30900256970, 30698907429, 30497062512, 30294812913, 30091984328, 29888657040, 29684828034, 29480494255,
  29275652604, 29070299940, 28864433079, 28658048790, 28451137896, 28243702980, 28035740671, 27827247548, 27618220141, 27408654926,
  27198542138, 26987884345, 26776677862, 26564918960, 26352603826, 26139722135, 25926276442, 25712262778, 25497677084, 25282515247,
  25066773087, 24850446356, 24633530734, 24416014902, 24197901328, 23979185469, 23759862701, 23539928319, 23319377536, 23098293254,
  22876743844, 22654547963, 22431715217, 22208225322, 21984072771, 21759267345, 21533787950, 21307628786, 21080878963, 20853437281,
  20625297553, 20396453496, 20166898665, 19936626497, 19705630307, 19473920384, 19241472558, 19008279699, 18774334482, 18539647452,
  18304192921, 18067963089, 17830968655, 17593182671, 17354654319, 17115336730, 16875201637, 16634240024, 16392442601, 16149799859,
  15906322896, 15661980788, 15416763240, 15170659697, 14923659265, 14675773240, 14426967592, 14177230449, 13926549606, 13674946786,
  13422392822, 13168822311, 12914275783, 12658726743, 12402138055, 12144535556, 11885859062, 11626143972, 11365315864, 11103395912,
  10840355295, 10576173160, 10310833565, 10044312202, 9776583557, 9507628696, 9237423943, 8965944755, 8693167361, 8419059402,
  8143616788, 7866784131, 7588529541, 7308819394, 7027617884, 6744886739, 6460586094, 6174672301, 5887099831, 5597819234,
  5306788937, 5013936936, 4719201275, 4422514746, 4123803623, 3822986980, 3519976116, 3214672145, 2906969115, 2596735454,
  2283829601, 1968088685, 1649322098, 1327305886, 1001766240, 672367800, 338682938, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 937 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 807 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117299055 118208350 1000000 tailC_130_1024 807 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 723367937420 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    723367937420 * 909295 ^ 250 ≤ 35 * 1000000 ^ 250 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 35 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 937, (runPrimalTours 937 130 1024 250 (gsInitList180 937)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 937) (b := 130) (epsP := 1024) (s_sub_b := 807) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117299055) (bp := 118208350) (p := 909295) (q := 1000000)
    (D := 1000000000) (A := 723367937420) (B := 35) (t := 250)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 937 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 768) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 937 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 767) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 937 170 44000 3 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 767) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 937 170 44000 17 c169_out = c170_out := by
  have ha0 : runPrimalTours 937 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 937 170 44000 17 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 937 170 44000 t c169_out) (show (17 : Nat) = 14 + 3 from rfl)).trans
      ((runPrimalTours_add 937 170 44000 14 3 c169_out).trans
        ((congrArg (runPrimalTours 937 170 44000 3) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 937 171 44000 6 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 766) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_all : runPrimalTours 937 172 44000 1 c171_out = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 765) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 937 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 937 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) = 278820323 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 937 W14_D_FIN W14_EPS_172 (runCone 937 w14OuterCone c172_out) = 278820323 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 278820323 D24 (40622605 * 40622605) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 937 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 937 937 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 937 937 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 937, (gsSchedUQ24_180 937 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 937 w14OuterStages = (runPrimalTours 937 172 W14_EPS_172 1 (runPrimalTours 937 171 W14_EPS_172 6 (runPrimalTours 937 170 W14_EPS_172 17 (runPrimalTours 937 169 W14_EPS_172 3 (runPrimalTours 937 130 W14_EPS_PRE 250 (gsInitList180 937)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 937 w14OuterStages = (runPrimalTours 937 172 44000 1 (runPrimalTours 937 171 44000 6 (runPrimalTours 937 170 44000 17 (runPrimalTours 937 169 44000 3 (runPrimalTours 937 130 1024 250 (gsInitList180 937)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 937, (runPrimalTours 937 169 44000 3 (runPrimalTours 937 130 1024 250 (gsInitList180 937))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 937, (runPrimalTours 937 170 44000 17 (runPrimalTours 937 169 44000 3 (runPrimalTours 937 130 1024 250 (gsInitList180 937)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 17 h1 r hr
  have h3 : ∀ r ≤ 937, (runPrimalTours 937 171 44000 6 (runPrimalTours 937 170 44000 17 (runPrimalTours 937 169 44000 3 (runPrimalTours 937 130 1024 250 (gsInitList180 937))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 937 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 937) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 937) (le_refl 937)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 937) (le_refl 937)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 278820323 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 937 W14_D_FIN W14_EPS_172
            (runCone 937 w14OuterCone (gsSchedUQ24_180 937 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 937 W14_D_FIN W14_EPS_172 (runCone 937 w14OuterCone c172_out) := hmono_n
      _ = 278820323 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((278820323 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((40622605 * 40622605 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
