import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 926` Hermite Multiplier (`gamma = 36778520 / 10000 = 3677.852000`)

Certifies the complete Wave-16 outer schedule (`130x250 -> 169x3 -> 170x16 -> 171x7 -> 172x1` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `275484706` (`gamma_exact = 3677.851470 <= 3677.852000`).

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
def W14_GAMMA_NUM : Nat := 36778520
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 250 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 16 W14_EPS_172
  , .primal 171 7 W14_EPS_172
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
[0, 2336446400, 4667841024, 6994183872, 9315474944, 11631714240, 13942901760, 16249037504, 18550121472, 20846153664,
  23137134080, 25423062720, 27703939584, 29979764672, 32250537984, 34516259520, 36776929280, 39032547264, 41283113472, 43528627904,
  45769090560, 48004501440, 50234860544, 52460167872, 54680423424, 56895627200, 59105779200, 61310879424, 63510927872, 65705924544,
  67895869440, 70080762560, 72260603904, 74435393472, 76605131264, 78769817280, 80929451520, 83084033984, 85233564672, 87378043584,
  89517470720, 91651846080, 93781169664, 95905441472, 98024661504, 100138829760, 102247946240, 104352010944, 106451023872, 108544985024,
  110633894400, 112717752000, 114796557824, 116870311872, 118939014144, 121002664640, 123061263360, 125114810304, 127163305472, 129206748864,
  131245140480, 133278480320, 135306768384, 137330004672, 139348189184, 141361321920, 143369402880, 145372432064, 147370409472, 149363335104,
  151351208960, 153334031040, 155311801344, 157284519872, 159252186624, 161214801600, 163172364800, 165124876224, 167072335872, 169014743744,
  170952099840, 172884404160, 174811656704, 176733857472, 178651006464, 180563103680, 182470149120, 184372142784, 186269084672, 188160974784,
  190047813120, 191929599680, 193806334464, 195678017472, 197544648704, 199406228160, 201262755840, 203114231744, 204960655872, 206802028224,
  208638348800, 210469617600, 212295834624, 214116999872, 215933113344, 217744175040, 219550184960, 221351143104, 223147049472, 224937904064,
  226723706880, 228504457920, 230280157184, 232050804672, 233816400384, 235576944320, 237332436480, 239082876864, 240828265472, 242568602304,
  244303887360, 246034120640, 247759302144, 249479431872, 251194509824, 252904536000, 254609510400, 256309433024, 258004303872, 259694122944,
  261378890240, 263058605760, 264733269504, 266402881472, 268067441664, 269726950080, 271381406720, 273030811584, 274675164672, 276314465984,
  277948715520, 279577913280, 281202059264, 282821153472, 284435195904, 286044186560, 287648125440, 289247012544, 290840847872, 292429631424,
  294013363200, 295592043200, 297165671424, 298734247872, 300297772544, 301856245440, 303409666560, 304958035904, 306501353472, 308039619264,
  309572833280, 311100995520, 312624105984, 314142164672, 315655171584, 317163126720, 318666030080, 320163881664, 321656681472, 323144429504,
  324627125760, 326104770240, 327577362944, 329044903872, 330507393024, 331964830400, 333417216000, 334864549824, 336306831872, 337744062144,
  339176240640, 340603367360, 342025442304, 343442465472, 344854436864, 346261356480, 347663224320, 349060040384, 350451804672, 351838517184,
  353220177920, 354596786880, 355968344064, 357334849472, 358696303104, 360052704960, 361404055040, 362750353344, 364091599872, 365427794624,
  366758937600, 368085028800, 369406068224, 370722055872, 372032991744, 373338875840, 374639708160, 375935488704, 377226217472, 378511894464,
  379792519680, 381068093120, 382338614784, 383604084672, 384864502784, 386119869120, 387370183680, 388615446464, 389855657472, 391090816704,
  392320924160, 393545979840, 394765983744, 395980935872, 397190836224, 398395684800, 399595481600, 400790226624, 401979919872, 403164561344,
  404344151040, 405518688960, 406688175104, 407852609472, 409011992064, 410166322880, 411315601920, 412459829184, 413599004672, 414733128384,
  415862200320, 416986220480, 418105188864, 419219105472, 420327970304, 421431783360, 422530544640, 423624254144, 424712911872, 425796517824,
  426875072000, 427948574400, 429017025024, 430080423872, 431138770944, 432192066240, 433240309760, 434283501504, 435321641472, 436354729664,
  437382766080, 438405750720, 439423683584, 440436564672, 441444393984, 442447171520, 443444897280, 444437571264, 445425193472, 446407763904,
  447385282560, 448357749440, 449325164544, 450287527872, 451244839424, 452197099200, 453144307200, 454086463424, 455023567872, 455955620544,
  456882621440, 457804570560, 458721467904, 459633313472, 460540107264, 461441849280, 462338539520, 463230177984, 464116764672, 464998299584,
  465874782720, 466746214080, 467612593664, 468473921472, 469330197504, 470181421760, 471027594240, 471868714944, 472704783872, 473535801024,
  474361766400, 475182680000, 475998541824, 476809351872, 477615110144, 478415816640, 479211471360, 480002074304, 480787625472, 481568124864,
  482343572480, 483113968320, 483879312384, 484639604672, 485394845184, 486145033920, 486890170880, 487630256064, 488365289472, 489095271104,
  489820200960, 490540079040, 491254905344, 491964679872, 492669402624, 493369073600, 494063692800, 494753260224, 495437775872, 496117239744,
  496791651840, 497461012160, 498125320704, 498784577472, 499438782464, 500087935680, 500732037120, 501371086784, 502005084672, 502634030784,
  503257925120, 503876767680, 504490558464, 505099297472, 505702984704, 506301620160, 506895203840, 507483735744, 508067215872, 508645644224,
  509219020800, 509787345600, 510350618624, 510908839872, 511462009344, 512010127040, 512553192960, 513091207104, 513624169472, 514152080064,
  514674938880, 515192745920, 515705501184, 516213204672, 516715856384, 517213456320, 517706004480, 518193500864, 518675945472, 519153338304,
  519625679360, 520092968640, 520555206144, 521012391872, 521464525824, 521911608000, 522353638400, 522790617024, 523222543872, 523649418944,
  524071242240, 524488013760, 524899733504, 525306401472, 525708017664, 526104582080, 526496094720, 526882555584, 527263964672, 527640321984,
  528011627520, 528377881280, 528739083264, 529095233472, 529446331904, 529792378560, 530133373440, 530469316544, 530800207872, 531126047424,
  531446835200, 531762571200, 532073255424, 532378887872, 532679468544, 532974997440, 533265474560, 533550899904, 533831273472, 534106595264,
  534376865280, 534642083520, 534902249984, 535157364672, 535407427584, 535652438720, 535892398080, 536127305664, 536357161472, 536581965504,
  536801717760, 537016418240, 537226066944, 537430663872, 537630209024, 537824702400, 538014144000, 538198533824, 538377871872, 538552158144,
  538721392640, 538885575360, 539044706304, 539198785472, 539347812864, 539491788480, 539630712320, 539764584384, 539893404672, 540017173184,
  540135889920, 540249554880, 540358168064, 540461729472, 540560239104, 540653696960, 540742103040, 540825457344, 540903759872, 540977010624,
  541045209600, 541108356800, 541166452224, 541219495872, 541267487744, 541310427840, 541348316160, 541381152704, 541408937472, 541431670464,
  541449351680, 541461981120, 541469558784, 541472084672, 541469558784, 541461981120, 541449351680, 541431670464, 541408937472, 541381152704,
  541348316160, 541310427840, 541267487744, 541219495872, 541166452224, 541108356800, 541045209600, 540977010624, 540903759872, 540825457344,
  540742103040, 540653696960, 540560239104, 540461729472, 540358168064, 540249554880, 540135889920, 540017173184, 539893404672, 539764584384,
  539630712320, 539491788480, 539347812864, 539198785472, 539044706304, 538885575360, 538721392640, 538552158144, 538377871872, 538198533824,
  538014144000, 537824702400, 537630209024, 537430663872, 537226066944, 537016418240, 536801717760, 536581965504, 536357161472, 536127305664,
  535892398080, 535652438720, 535407427584, 535157364672, 534902249984, 534642083520, 534376865280, 534106595264, 533831273472, 533550899904,
  533265474560, 532974997440, 532679468544, 532378887872, 532073255424, 531762571200, 531446835200, 531126047424, 530800207872, 530469316544,
  530133373440, 529792378560, 529446331904, 529095233472, 528739083264, 528377881280, 528011627520, 527640321984, 527263964672, 526882555584,
  526496094720, 526104582080, 525708017664, 525306401472, 524899733504, 524488013760, 524071242240, 523649418944, 523222543872, 522790617024,
  522353638400, 521911608000, 521464525824, 521012391872, 520555206144, 520092968640, 519625679360, 519153338304, 518675945472, 518193500864,
  517706004480, 517213456320, 516715856384, 516213204672, 515705501184, 515192745920, 514674938880, 514152080064, 513624169472, 513091207104,
  512553192960, 512010127040, 511462009344, 510908839872, 510350618624, 509787345600, 509219020800, 508645644224, 508067215872, 507483735744,
  506895203840, 506301620160, 505702984704, 505099297472, 504490558464, 503876767680, 503257925120, 502634030784, 502005084672, 501371086784,
  500732037120, 500087935680, 499438782464, 498784577472, 498125320704, 497461012160, 496791651840, 496117239744, 495437775872, 494753260224,
  494063692800, 493369073600, 492669402624, 491964679872, 491254905344, 490540079040, 489820200960, 489095271104, 488365289472, 487630256064,
  486890170880, 486145033920, 485394845184, 484639604672, 483879312384, 483113968320, 482343572480, 481568124864, 480787625472, 480002074304,
  479211471360, 478415816640, 477615110144, 476809351872, 475998541824, 475182680000, 474361766400, 473535801024, 472704783872, 471868714944,
  471027594240, 470181421760, 469330197504, 468473921472, 467612593664, 466746214080, 465874782720, 464998299584, 464116764672, 463230177984,
  462338539520, 461441849280, 460540107264, 459633313472, 458721467904, 457804570560, 456882621440, 455955620544, 455023567872, 454086463424,
  453144307200, 452197099200, 451244839424, 450287527872, 449325164544, 448357749440, 447385282560, 446407763904, 445425193472, 444437571264,
  443444897280, 442447171520, 441444393984, 440436564672, 439423683584, 438405750720, 437382766080, 436354729664, 435321641472, 434283501504,
  433240309760, 432192066240, 431138770944, 430080423872, 429017025024, 427948574400, 426875072000, 425796517824, 424712911872, 423624254144,
  422530544640, 421431783360, 420327970304, 419219105472, 418105188864, 416986220480, 415862200320, 414733128384, 413599004672, 412459829184,
  411315601920, 410166322880, 409011992064, 407852609472, 406688175104, 405518688960, 404344151040, 403164561344, 401979919872, 400790226624,
  399595481600, 398395684800, 397190836224, 395980935872, 394765983744, 393545979840, 392320924160, 391090816704, 389855657472, 388615446464,
  387370183680, 386119869120, 384864502784, 383604084672, 382338614784, 381068093120, 379792519680, 378511894464, 377226217472, 375935488704,
  374639708160, 373338875840, 372032991744, 370722055872, 369406068224, 368085028800, 366758937600, 365427794624, 364091599872, 362750353344,
  361404055040, 360052704960, 358696303104, 357334849472, 355968344064, 354596786880, 353220177920, 351838517184, 350451804672, 349060040384,
  347663224320, 346261356480, 344854436864, 343442465472, 342025442304, 340603367360, 339176240640, 337744062144, 336306831872, 334864549824,
  333417216000, 331964830400, 330507393024, 329044903872, 327577362944, 326104770240, 324627125760, 323144429504, 321656681472, 320163881664,
  318666030080, 317163126720, 315655171584, 314142164672, 312624105984, 311100995520, 309572833280, 308039619264, 306501353472, 304958035904,
  303409666560, 301856245440, 300297772544, 298734247872, 297165671424, 295592043200, 294013363200, 292429631424, 290840847872, 289247012544,
  287648125440, 286044186560, 284435195904, 282821153472, 281202059264, 279577913280, 277948715520, 276314465984, 274675164672, 273030811584,
  271381406720, 269726950080, 268067441664, 266402881472, 264733269504, 263058605760, 261378890240, 259694122944, 258004303872, 256309433024,
  254609510400, 252904536000, 251194509824, 249479431872, 247759302144, 246034120640, 244303887360, 242568602304, 240828265472, 239082876864,
  237332436480, 235576944320, 233816400384, 232050804672, 230280157184, 228504457920, 226723706880, 224937904064, 223147049472, 221351143104,
  219550184960, 217744175040, 215933113344, 214116999872, 212295834624, 210469617600, 208638348800, 206802028224, 204960655872, 203114231744,
  201262755840, 199406228160, 197544648704, 195678017472, 193806334464, 191929599680, 190047813120, 188160974784, 186269084672, 184372142784,
  182470149120, 180563103680, 178651006464, 176733857472, 174811656704, 172884404160, 170952099840, 169014743744, 167072335872, 165124876224,
  163172364800, 161214801600, 159252186624, 157284519872, 155311801344, 153334031040, 151351208960, 149363335104, 147370409472, 145372432064,
  143369402880, 141361321920, 139348189184, 137330004672, 135306768384, 133278480320, 131245140480, 129206748864, 127163305472, 125114810304,
  123061263360, 121002664640, 118939014144, 116870311872, 114796557824, 112717752000, 110633894400, 108544985024, 106451023872, 104352010944,
  102247946240, 100138829760, 98024661504, 95905441472, 93781169664, 91651846080, 89517470720, 87378043584, 85233564672, 83084033984,
  80929451520, 78769817280, 76605131264, 74435393472, 72260603904, 70080762560, 67895869440, 65705924544, 63510927872, 61310879424,
  59105779200, 56895627200, 54680423424, 52460167872, 50234860544, 48004501440, 45769090560, 43528627904, 41283113472, 39032547264,
  36776929280, 34516259520, 32250537984, 29979764672, 27703939584, 25423062720, 23137134080, 20846153664, 18550121472, 16249037504,
  13942901760, 11631714240, 9315474944, 6994183872, 4667841024, 2336446400, 0]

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
[0, 333387256, 666055007, 998003252, 1329231992, 1659741226, 1989530955, 2318601178, 2646951896, 2974583109,
  3301494816, 3627687018, 3953159714, 4277912905, 4601946590, 4925260770, 5247855444, 5569730613, 5890886276, 6211322434,
  6531039086, 6850036233, 7168313874, 7485872010, 7802710640, 8118829765, 8434229384, 8748909498, 9062870107, 9376111210,
  9688632808, 10000434901, 10311517488, 10621880570, 10931524147, 11240448219, 11548652785, 11856137846, 12162903402, 12468949453,
  12774275999, 13078883040, 13382770576, 13685938607, 13988387134, 14290116156, 14591125673, 14891415685, 15190986193, 15489837196,
  15787968695, 16085380689, 16382073178, 16678046163, 16973299644, 17267833620, 17561648092, 17854743060, 18147118523, 18438774482,
  18729710937, 19019927888, 19309425335, 19598203277, 19886261715, 20173600649, 20460220079, 20746120005, 21031300427, 21315761345,
  21599502759, 21882524669, 22164827075, 22446409977, 22727273374, 23007417267, 23286841656, 23565546541, 23843531922, 24120797799,
  24397344171, 24673171039, 24948278403, 25222666262, 25496334617, 25769283467, 26041512813, 26313022654, 26583812990, 26853883821,
  27123235148, 27391866970, 27659779287, 27926972098, 28193445404, 28459199205, 28724233501, 28988548291, 29252143575, 29515019354,
  29777175627, 30038612394, 30299329655, 30559327410, 30818605659, 31077164402, 31335003638, 31592123368, 31848523591, 32104204308,
  32359165518, 32613407221, 32866929417, 33119732106, 33371815288, 33623178963, 33873823131, 34123747792, 34372952945, 34621438591,
  34869204730, 35116251361, 35362578485, 35608186101, 35853074210, 36097242811, 36340691905, 36583421491, 36825431570, 37066722141,
  37307293205, 37547144761, 37786276810, 38024689352, 38262382387, 38499355914, 38735609934, 38971144448, 39205959455, 39440054955,
  39673430949, 39906087436, 40138024417, 40369241892, 40599739861, 40829518325, 41058577283, 41286916736, 41514536684, 41741437127,
  41967618066, 42193079501, 42417821432, 42641843859, 42865146782, 43087730202, 43309594119, 43530738533, 43751163445, 43970868855,
  44189854763, 44408121169, 44625668074, 44842495478, 45058603381, 45273991783, 45488660684, 45702610085, 45915839986, 46128350387,
  46340141288, 46551212690, 46761564592, 46971196995, 47180109899, 47388303304, 47595777209, 47802531615, 48008566522, 48213881930,
  48418477839, 48622354249, 48825511160, 49027948571, 49229666483, 49430664895, 49630943807, 49830503219, 50029343131, 50227463543,
  50424864454, 50621545864, 50817507773, 51012750180, 51207273085, 51401076488, 51594160388, 51786524785, 51978169678, 52169095067,
  52359300951, 52548787330, 52737554204, 52925601572, 53112929433, 53299537787, 53485426634, 53670595972, 53855045802, 54038776122,
  54221786933, 54404078233, 54585650022, 54766502300, 54946635066, 55126048319, 55304742059, 55482716285, 55659970997, 55836506195,
  56012321878, 56187418045, 56361794696, 56535451831, 56708389449, 56880607550, 57052106133, 57222885199, 57392944747, 57562284776,
  57730905287, 57898806279, 58065987753, 58232449708, 58398192144, 58563215061, 58727518459, 58891102339, 59053966700, 59216111543,
  59377536868, 59538242675, 59698228965, 59857495738, 60016042994, 60173870735, 60330978960, 60487367670, 60643036866, 60797986549,
  60952216720, 61105727379, 61258518528, 61410590167, 61561942297, 61712574920, 61862488036, 62011681647, 62160155754, 62307910358,
  62454945461, 62601261064, 62746857168, 62891733775, 63035890886, 63179328503, 63322046628, 63464045261, 63605324405, 63745884061,
  63885724230, 64024844914, 64163246114, 64300927832, 64437890070, 64574132829, 64709656110, 64844459915, 64978544245, 65111909101,
  65244554485, 65376480397, 65507686838, 65638173809, 65767941311, 65896989344, 66025317909, 66152927005, 66279816633, 66405986793,
  66531437484, 66656168706, 66780180459, 66903472741, 67026045552, 67147898890, 67269032755, 67389447144, 67509142057, 67628117491,
  67746373445, 67863909916, 67980726903, 68096824403, 68212202414, 68326860933, 68440799957, 68554019484, 68666519511, 68778300035,
  68889361053, 68999702561, 69109324557, 69218227038, 69326410000, 69433873440, 69540617354, 69646641740, 69751946594, 69856531913,
  69960397693, 70063543932, 70165970626, 70267677772, 70368665367, 70468933408, 70568481892, 70667310816, 70765420178, 70862809975,
  70959480205, 71055430865, 71150661954, 71245173469, 71338965408, 71432037770, 71524390554, 71616023758, 71706937382, 71797131424,
  71886605884, 71975360762, 72063396057, 72150711770, 72237307901, 72323184451, 72408341420, 72492778810, 72576496622, 72659494858,
  72741773520, 72823332610, 72904172131, 72984292086, 73063692477, 73142373309, 73220334584, 73297576307, 73374098482, 73449901113,
  73524984206, 73599347765, 73672991795, 73745916302, 73818121292, 73889606771, 73960372745, 74030419221, 74099746206, 74168353706,
  74236241728, 74303410280, 74369859369, 74435589003, 74500599189, 74564889935, 74628461250, 74691313141, 74753445616, 74814858683,
  74875552351, 74935526627, 74994781520, 75053317037, 75111133187, 75168229977, 75224607414, 75280265506, 75335204260, 75389423683,
  75442923782, 75495704563, 75547766032, 75599108194, 75649731054, 75699634616, 75748818884, 75797283861, 75845029550, 75892055952,
  75938363068, 75983950899, 76028819443, 76072968698, 76116398661, 76159109327, 76201100691, 76242372745, 76282925481, 76322758888,
  76361872955, 76400267668, 76437943012, 76474898970, 76511135525, 76546652658, 76581450350, 76615528580, 76648887328, 76681526572,
  76713446290, 76744646460, 76775127060, 76804888067, 76833929459, 76862251214, 76889853309, 76916735722, 76942898432, 76968341418,
  76993064659, 77017068135, 77040351826, 77062915715, 77084759783, 77105884013, 77126288390, 77145972898, 77164937523, 77183182253,
  77200707075, 77217511979, 77233596955, 77248961995, 77263607092, 77277532240, 77290737435, 77303222674, 77314987955, 77326033278,
  77336358643, 77345964054, 77354849514, 77363015029, 77370460606, 77377186254, 77383191983, 77388477805, 77393043733, 77396889782,
  77400015967, 77402422307, 77404108820, 77405075527, 77405322450, 77404849612, 77403657037, 77401744752, 77399112783, 77395761159,
  77391689909, 77386899064, 77381388656, 77375158717, 77368209280, 77360540380, 77352152052, 77343044333, 77333217259, 77322670868,
  77311405198, 77299420287, 77286716175, 77273292900, 77259150503, 77244289023, 77228708500, 77212408974, 77195390485, 77177653073,
  77159196777, 77140021636, 77120127688, 77099514971, 77078183522, 77056133378, 77033364573, 77009877142, 76985671117, 76960746531,
  76935103413, 76908741791, 76881661692, 76853863141, 76825346160, 76796110769, 76766156985, 76735484824, 76704094298, 76671985417,
  76639158186, 76605612607, 76571348680, 76536366400, 76500665758, 76464246740, 76427109329, 76389253502, 76350679232, 76311386485,
  76271375222, 76230645399, 76189196965, 76147029862, 76104144025, 76060539381, 76016215851, 75971173347, 75925411771, 75878931018,
  75831730971, 75783811504, 75735172480, 75685813750, 75635735152, 75584936512, 75533417641, 75481178336, 75428218376, 75374537522,
  75320135554, 75265012271, 75209167488, 75152601036, 75095312763, 75037302532, 74978570227, 74919115743, 74858938989, 74798039889,
  74736418381, 74674074416, 74611007959, 74547218988, 74482707493, 74417473475, 74351516949, 74284837940, 74217436483, 74149312625,
  74080466423, 74010897944, 73940607263, 73869594465, 73797859644, 73725402903, 73652224350, 73578324104, 73503702289, 73428359037,
  73352294486, 73275508781, 73198002073, 73119774517, 73040826274, 72961157510, 72880768395, 72799659103, 72717829813, 72635280706,
  72552011971, 72468023811, 72383316428, 72297890028, 72211744816, 72124880998, 72037298780, 71948998368, 71859979968, 71770243789,
  71679790039, 71588618924, 71496730647, 71404125409, 71310803408, 71216764839, 71122009892, 71026538756, 70930351613, 70833448641,
  70735830014, 70637495900, 70538446461, 70438681853, 70338202226, 70237007726, 70135098492, 70032474656, 69929136340, 69825083657,
  69720316711, 69614835598, 69508640402, 69401731198, 69294108049, 69185771006, 69076720109, 68966955386, 68856476851, 68745284505,
  68633378336, 68520758319, 68407424410, 68293376552, 68178614670, 68063138673, 67946948452, 67830043880, 67712424812, 67594091081,
  67475042501, 67355278865, 67234799944, 67113605487, 66991695218, 66869068837, 66745726018, 66621666409, 66496889630, 66371395274,
  66245182902, 66118252047, 65990602208, 65862232851, 65733143407, 65603333270, 65472801796, 65341548299, 65209572053, 65076872286,
  64943448182, 64809298875, 64674423448, 64538820930, 64402490293, 64265430447, 64127640239, 63989118446, 63849863773, 63709874845,
  63569150202, 63427688294, 63285487469, 63142545966, 62998861904, 62854433266, 62709257882, 62563333408, 62416657289, 62269231649,
  62121058655, 61972140355, 61822478635, 61672075429, 61520932632, 61369052823, 61216437220, 61063087650, 60909005902, 60754193728,
  60598652843, 60442384924, 60285391612, 60127674509, 59969235135, 59810075017, 59650195646, 59489598474, 59328284916, 59166256349,
  59003514064, 58840059362, 58675893505, 58511017717, 58345433184, 58179141003, 58012142282, 57844438091, 57676029459, 57506917376,
  57337102793, 57166586620, 56995369728, 56823452893, 56650836905, 56477522513, 56303510424, 56128801304, 55953395777, 55777295100,
  55600501045, 55423013978, 55244834334, 55065962390, 54886398377, 54706142601, 54525195203, 54343556278, 54161226607, 53978206185,
  53794494960, 53610092832, 53424999653, 53239215225, 53052739300, 52865571712, 52677712110, 52489160090, 52299915196, 52109977057,
  51919345106, 51728018721, 51535997368, 51343280308, 51149867188, 50955757297, 50760949711, 50565443444, 50369237447, 50172330606,
  49974721901, 49776410081, 49577393827, 49377671748, 49177242380, 48976104359, 48774256067, 48571695810, 48368421811, 48164432475,
  47959725996, 47754300077, 47548152752, 47341281866, 47133684995, 46925359932, 46716304025, 46506514916, 46295989690, 46084725620,
  45872719778, 45659969097, 45446470412, 45232220397, 45017215554, 44801452266, 44584926764, 44367635118, 44149573247, 43930736851,
  43711121634, 43490722906, 43269535769, 43047555104, 42824775557, 42601191522, 42376797128, 42151586216, 41925552325, 41698688663,
  41470988172, 41242443295, 41013046059, 40782788036, 40551660297, 40319653361, 40086757140, 39852960865, 39618253039, 39382621244,
  39146052074, 38908530978, 38670042059, 38430567832, 38190088854, 37948583282, 37706026206, 37462387928, 37218274002, 36973692350,
  36728629593, 36483066746, 36237011752, 35990461729, 35743507373, 35495974383, 35247943045, 34999410348, 34750373238, 34500828621,
  34250773358, 34000204268, 33749118124, 33497505752, 33245369738, 32992706715, 32739513265, 32485785922, 32231521165, 31976709233,
  31721352698, 31465447878, 31208991048, 30951978400, 30694399612, 30436257243, 30177547329, 29918265814, 29658408590, 29397971482,
  29136950247, 28875340568, 28613131131, 28350324409, 28086915865, 27822900879, 27558274751, 27293032700, 27027257632, 26761017925,
  26494132240, 26226610190, 25958431496, 25689590658, 25420097463, 25149930823, 24879084944, 24607648944, 24335521629, 24062696819,
  23789168238, 23514929449, 23239973896, 22964294901, 22687902762, 22410773317, 22132899444, 21854273827, 21574907020, 21294773344,
  21013865009, 20732192722, 20449729546, 20166524674, 19882531247, 19597721010, 19312084957, 19025613810, 18738298073, 18450148856,
  18161135247, 17871246966, 17580473471, 17288803883, 16996249513, 16702776346, 16408372527, 16113025867, 15816758108, 15519540100,
  15221306460, 14922097736, 14621887456, 14320638504, 14018376741, 13715042006, 13410669723, 13105185496, 12798610527, 12490916024,
  12182081164, 11872090038, 11560918372, 11248540689, 10934938091, 10620086944, 10303962749, 9986541780, 9667791728, 9347708555,
  9026236931, 8703345028, 8378999286, 8053163972, 7725800891, 7396870264, 7066328535, 6734130279, 6400226157, 6064574723,
  5727104113, 5387752528, 5046452941, 4703131829, 4357708503, 4010094537, 3660191371, 3307893443, 2953069659, 2595579055,
  2235259527, 1871921491, 1505342425, 1135250669, 761314444, 383113285, 0]

private def eVec130 : List Nat :=
[0, 4230064, 8455830, 12677250, 16894282, 21106878, 25314995, 29518587, 33717610, 37912019,
  42101770, 46286817, 50467117, 54642624, 58813296, 62979087, 67139955, 71295854, 75446742, 79592574,
  83733307, 87868897, 91999301, 96124477, 100244379, 104358966, 108468195, 112572023, 116670406, 120763303,
  124850671, 128932467, 133008649, 137079175, 141144003, 145203090, 149256396, 153303877, 157345493, 161381202,
  165410962, 169434733, 173452472, 177464139, 181469694, 185469094, 189462299, 193449269, 197429963, 201404340,
  205372361, 209333985, 213289172, 217237882, 221180075, 225115712, 229044752, 232967157, 236882887, 240791903,
  244694165, 248589635, 252478274, 256360043, 260234903, 264102815, 267963742, 271817645, 275664485, 279504226,
  283336828, 287162254, 290980466, 294791427, 298595100, 302391446, 306180429, 309962012, 313736157, 317502829,
  321261989, 325013602, 328757631, 332494040, 336222793, 339943853, 343657185, 347362752, 351060520, 354750452,
  358432512, 362106667, 365772880, 369431117, 373081342, 376723521, 380357619, 383983602, 387601435, 391211083,
  394812513, 398405691, 401990583, 405567155, 409135373, 412695204, 416246615, 419789571, 423324042, 426849992,
  430367390, 433876203, 437376397, 440867942, 444350804, 447824951, 451290352, 454746974, 458194785, 461633755,
  465063851, 468485042, 471897297, 475300585, 478694875, 482080137, 485456338, 488823450, 492181441, 495530281,
  498869941, 502200390, 505521598, 508833536, 512136174, 515429482, 518713432, 521987994, 525253140, 528508840,
  531755065, 534991788, 538218979, 541436610, 544644654, 547843082, 551031866, 554210978, 557380392, 560540079,
  563690012, 566830164, 569960507, 573081016, 576191664, 579292422, 582383266, 585464169, 588535105, 591596048,
  594646971, 597687849, 600718657, 603739368, 606749959, 609750403, 612740675, 615720751, 618690606, 621650215,
  624599554, 627538599, 630467324, 633385708, 636293724, 639191351, 642078563, 644955339, 647821654, 650677485,
  653522809, 656357604, 659181847, 661995515, 664798586, 667591038, 670372848, 673143994, 675904456, 678654210,
  681393236, 684121511, 686839016, 689545729, 692241628, 694926694, 697600905, 700264240, 702916681, 705558206,
  708188795, 710808429, 713417088, 716014751, 718601401, 721177017, 723741580, 726295071, 728837471, 731368763,
  733888926, 736397943, 738895796, 741382466, 743857935, 746322186, 748775201, 751216962, 753647453, 756066655,
  758474552, 760871127, 763256363, 765630243, 767992752, 770343872, 772683588, 775011883, 777328743, 779634150,
  781928090, 784210546, 786481505, 788740950, 790988867, 793225241, 795450057, 797663301, 799864959, 802055016,
  804233457, 806400271, 808555441, 810698956, 812830801, 814950964, 817059430, 819156188, 821241223, 823314525,
  825376079, 827425874, 829463897, 831490137, 833504580, 835507217, 837498034, 839477021, 841444165, 843399457,
  845342885, 847274437, 849194104, 851101874, 852997738, 854881684, 856753704, 858613786, 860461921, 862298099,
  864122311, 865934548, 867734800, 869523057, 871299312, 873063556, 874815778, 876555973, 878284130, 880000241,
  881704299, 883396296, 885076224, 886744076, 888399843, 890043519, 891675097, 893294569, 894901929, 896497169,
  898080284, 899651267, 901210112, 902756812, 904291362, 905813756, 907323988, 908822052, 910307944, 911781657,
  913243188, 914692531, 916129680, 917554633, 918967383, 920367927, 921756261, 923132380, 924496281, 925847960,
  927187413, 928514636, 929829627, 931132383, 932422899, 933701174, 934967205, 936220989, 937462523, 938691806,
  939908835, 941113608, 942306124, 943486380, 944654376, 945810109, 946953579, 948084784, 949203724, 950310397,
  951404803, 952486942, 953556812, 954614414, 955659748, 956692814, 957713612, 958722142, 959718405, 960702401,
  961674131, 962633597, 963580798, 964515737, 965438415, 966348834, 967246994, 968132897, 969006547, 969867944,
  970717091, 971553991, 972378645, 973191056, 973991228, 974779163, 975554865, 976318336, 977069579, 977808599,
  978535399, 979249983, 979952355, 980642518, 981320477, 981986236, 982639801, 983281174, 983910362, 984527368,
  985132199, 985724859, 986305354, 986873688, 987429869, 987973900, 988505789, 989025541, 989533162, 990028658,
  990512037, 990983304, 991442466, 991889530, 992324503, 992747392, 993158204, 993556946, 993943627, 994318253,
  994680832, 995031372, 995369881, 995696368, 996010840, 996313305, 996603773, 996882252, 997148751, 997403278,
  997645843, 997876454, 998095122, 998301855, 998496662, 998679554, 998850541, 999009631, 999156836, 999292165,
  999415628, 999527236, 999627000, 999714929, 999791035, 999855329, 999907821, 999948523, 999977446, 999994601,
  1000000000, 999993654, 999975576, 999945776, 999904268, 999851062, 999786172, 999709610, 999621389, 999521520,
  999410017, 999286893, 999152161, 999005833, 998847924, 998678447, 998497415, 998304842, 998100742, 997885128,
  997658016, 997419418, 997169350, 996907826, 996634860, 996350468, 996054663, 995747462, 995428879, 995098929,
  994757628, 994404992, 994041035, 993665774, 993279224, 992881402, 992472324, 992052005, 991620463, 991177713,
  990723773, 990258658, 989782387, 989294975, 988796440, 988286799, 987766069, 987234269, 986691414, 986137524,
  985572616, 984996707, 984409816, 983811960, 983203159, 982583430, 981952792, 981311263, 980658862, 979995608,
  979321520, 978636616, 977940916, 977234439, 976517204, 975789230, 975050538, 974301146, 973541075, 972770344,
  971988973, 971196982, 970394391, 969581220, 968757490, 967923221, 967078434, 966223148, 965357385, 964481165,
  963594509, 962697439, 961789974, 960872136, 959943947, 959005427, 958056598, 957097482, 956128099, 955148471,
  954158621, 953158569, 952148337, 951127948, 950097423, 949056785, 948006055, 946945255, 945874409, 944793537,
  943702663, 942601810, 941490998, 940370252, 939239594, 938099046, 936948631, 935788372, 934618293, 933438415,
  932248762, 931049357, 929840224, 928621384, 927392863, 926154682, 924906865, 923649437, 922382419, 921105836,
  919819711, 918524069, 917218933, 915904327, 914580277, 913246806, 911903941, 910551705, 909190123, 907819223,
  906439028, 905049564, 903650858, 902242935, 900825822, 899399544, 897964129, 896519602, 895065991, 893603322,
  892131622, 890650919, 889161239, 887662610, 886155058, 884638613, 883113301, 881579150, 880036188, 878484442,
  876923942, 875354714, 873776787, 872190190, 870594950, 868991096, 867378657, 865757661, 864128137, 862490113,
  860843619, 859188683, 857525334, 855853600, 854173512, 852485097, 850788386, 849083406, 847370188, 845648761,
  843919153, 842181395, 840435515, 838681542, 836919507, 835149439, 833371366, 831585319, 829791327, 827989419,
  826179626, 824361976, 822536498, 820703224, 818862182, 817013401, 815156911, 813292743, 811420925, 809541487,
  807654458, 805759869, 803857748, 801948126, 800031031, 798106494, 796174543, 794235209, 792288521, 790334508,
  788373200, 786404626, 784428816, 782445799, 780455604, 778458262, 776453800, 774442248, 772423636, 770397993,
  768365349, 766325731, 764279170, 762225694, 760165332, 758098115, 756024069, 753943225, 751855612, 749761258,
  747660191, 745552442, 743438038, 741317008, 739189381, 737055186, 734914450, 732767203, 730613473, 728453288,
  726286676, 724113667, 721934287, 719748566, 717556531, 715358210, 713153632, 710942824, 708725814, 706502630,
  704273300, 702037851, 699796312, 697548709, 695295070, 693035422, 690769794, 688498212, 686220703, 683937313,
  681648088, 679353072, 677052309, 674745845, 672433722, 670115984, 667792675, 665463838, 663129514, 660789746,
  658444577, 656094047, 653738197, 651377070, 649010704, 646639141, 644262421, 641880583, 639493667, 637101711,
  634704754, 632302836, 629895993, 627484265, 625067688, 622646300, 620220137, 617789237, 615353636, 612913371,
  610468476, 608018988, 605564942, 603106373, 600643316, 598175805, 595703875, 593227559, 590746892, 588261906,
  585772636, 583279113, 580781371, 578279443, 575773360, 573263154, 570748857, 568230500, 565708116, 563181734,
  560651385, 558117101, 555578910, 553036844, 550490933, 547941204, 545387689, 542830416, 540269415, 537704713,
  535136339, 532564321, 529988689, 527409468, 524826687, 522240374, 519650555, 517057258, 514460509, 511860334,
  509256761, 506649815, 504039522, 501425908, 498808998, 496188819, 493565394, 490938749, 488308909, 485675899,
  483039742, 480400462, 477758085, 475112634, 472464131, 469812602, 467158069, 464500555, 461840083, 459176677,
  456510357, 453841148, 451169071, 448494148, 445816401, 443135852, 440452522, 437766433, 435077606, 432386062,
  429691822, 426994906, 424295336, 421593132, 418888313, 416180901, 413470914, 410758374, 408043298, 405325708,
  402605622, 399883060, 397158040, 394430581, 391700703, 388968424, 386233762, 383496735, 380757362, 378015662,
  375271650, 372525347, 369776769, 367025933, 364272857, 361517559, 358760055, 356000363, 353240671, 350480979,
  347721287, 344961595, 342201903, 339442211, 336682519, 333922827, 331163135, 328403443, 325643751, 322884059,
  320124367, 317364675, 314604983, 311845291, 309085599, 306325907, 303566215, 300806523, 298046831, 295287139,
  292527447, 289767755, 287008063, 284248371, 281488679, 278728987, 275969295, 273209603, 270449911, 267690219,
  264930527, 262170835, 259411142, 256651449, 253891756, 251132063, 248372370, 245612677, 242852984, 240093291,
  237333598, 234573905, 231814212, 229054519, 226294826, 223535133, 220775440, 218015747, 215256054, 212496361,
  209736668, 206976975, 204217282, 201457589, 198697896, 195938203, 193178510, 190418817, 187659124, 184899431,
  182139738, 179380045, 176620352, 173860659, 171100966, 168341273, 165581580, 162821887, 160062194, 157302501,
  154542808, 151783115, 149023422, 146263729, 143504036, 140744343, 137984650, 135224957, 132465264, 129705571,
  126945878, 124186185, 121426492, 118666799, 115907106, 113147413, 110387720, 107628027, 104868334, 102108641,
  99348948, 96589255, 93829562, 91069869, 88310176, 85550483, 82790790, 80031097, 77271404, 74511711,
  71752018, 68992325, 66232632, 63472939, 60713246, 57953553, 55193860, 52434167, 49674474, 46914781,
  44155088, 41395395, 38635702, 35876009, 33116316, 30356623, 27596930, 24837237, 22077544, 19317851,
  16558158, 13798465, 11038772, 8279079, 5519386, 2759693, 0]

private def u130 : List Nat :=
[0, 333387257, 666055008, 998003253, 1329231993, 1659741227, 1989530956, 2318601179, 2646951897, 2974583110,
  3301494817, 3627687019, 3953159715, 4277912907, 4601946592, 4925260772, 5247855446, 5569730615, 5890886278, 6211322436,
  6531039088, 6850036235, 7168313876, 7485872012, 7802710642, 8118829767, 8434229387, 8748909501, 9062870110, 9376111213,
  9688632811, 10000434904, 10311517491, 10621880573, 10931524150, 11240448222, 11548652788, 11856137849, 12162903405, 12468949457,
  12774276003, 13078883044, 13382770580, 13685938611, 13988387138, 14290116160, 14591125677, 14891415689, 15190986197, 15489837200,
  15787968699, 16085380693, 16382073183, 16678046168, 16973299649, 17267833625, 17561648097, 17854743065, 18147118528, 18438774487,
  18729710942, 19019927893, 19309425340, 19598203282, 19886261720, 20173600655, 20460220085, 20746120011, 21031300433, 21315761351,
  21599502765, 21882524675, 22164827081, 22446409983, 22727273380, 23007417273, 23286841662, 23565546547, 23843531928, 24120797806,
  24397344178, 24673171046, 24948278410, 25222666269, 25496334624, 25769283474, 26041512820, 26313022661, 26583812997, 26853883828,
  27123235155, 27391866977, 27659779294, 27926972106, 28193445412, 28459199213, 28724233509, 28988548299, 29252143583, 29515019362,
  29777175635, 30038612402, 30299329663, 30559327418, 30818605667, 31077164410, 31335003646, 31592123376, 31848523600, 32104204317,
  32359165527, 32613407230, 32866929426, 33119732115, 33371815297, 33623178972, 33873823140, 34123747801, 34372952954, 34621438600,
  34869204739, 35116251370, 35362578494, 35608186111, 35853074220, 36097242821, 36340691915, 36583421501, 36825431580, 37066722151,
  37307293215, 37547144771, 37786276820, 38024689362, 38262382397, 38499355924, 38735609944, 38971144458, 39205959465, 39440054966,
  39673430960, 39906087447, 40138024428, 40369241903, 40599739872, 40829518336, 41058577294, 41286916747, 41514536695, 41741437138,
  41967618077, 42193079512, 42417821443, 42641843870, 42865146793, 43087730214, 43309594131, 43530738545, 43751163457, 43970868867,
  44189854775, 44408121181, 44625668086, 44842495490, 45058603393, 45273991795, 45488660696, 45702610097, 45915839998, 46128350399,
  46340141300, 46551212702, 46761564604, 46971197008, 47180109912, 47388303317, 47595777222, 47802531628, 48008566535, 48213881943,
  48418477852, 48622354262, 48825511173, 49027948584, 49229666496, 49430664908, 49630943820, 49830503232, 50029343144, 50227463556,
  50424864467, 50621545877, 50817507787, 51012750194, 51207273099, 51401076502, 51594160402, 51786524799, 51978169692, 52169095081,
  52359300965, 52548787344, 52737554218, 52925601586, 53112929447, 53299537801, 53485426648, 53670595986, 53855045816, 54038776136,
  54221786947, 54404078247, 54585650037, 54766502315, 54946635081, 55126048334, 55304742074, 55482716300, 55659971012, 55836506210,
  56012321893, 56187418060, 56361794711, 56535451846, 56708389464, 56880607565, 57052106148, 57222885214, 57392944762, 57562284791,
  57730905302, 57898806294, 58065987768, 58232449723, 58398192160, 58563215077, 58727518475, 58891102355, 59053966716, 59216111559,
  59377536884, 59538242691, 59698228981, 59857495754, 60016043010, 60173870751, 60330978976, 60487367686, 60643036882, 60797986565,
  60952216736, 61105727395, 61258518544, 61410590183, 61561942313, 61712574936, 61862488052, 62011681663, 62160155770, 62307910375,
  62454945478, 62601261081, 62746857185, 62891733792, 63035890903, 63179328520, 63322046645, 63464045278, 63605324422, 63745884078,
  63885724247, 64024844931, 64163246131, 64300927849, 64437890087, 64574132846, 64709656127, 64844459932, 64978544262, 65111909118,
  65244554502, 65376480414, 65507686855, 65638173826, 65767941328, 65896989361, 66025317926, 66152927022, 66279816651, 66405986811,
  66531437502, 66656168724, 66780180477, 66903472759, 67026045570, 67147898908, 67269032773, 67389447162, 67509142075, 67628117509,
  67746373463, 67863909934, 67980726921, 68096824421, 68212202432, 68326860951, 68440799975, 68554019502, 68666519529, 68778300053,
  68889361071, 68999702579, 69109324575, 69218227056, 69326410018, 69433873458, 69540617372, 69646641758, 69751946612, 69856531931,
  69960397711, 70063543950, 70165970644, 70267677790, 70368665385, 70468933426, 70568481910, 70667310835, 70765420197, 70862809994,
  70959480224, 71055430884, 71150661973, 71245173488, 71338965427, 71432037789, 71524390573, 71616023777, 71706937401, 71797131443,
  71886605903, 71975360781, 72063396076, 72150711789, 72237307920, 72323184470, 72408341439, 72492778829, 72576496641, 72659494877,
  72741773539, 72823332629, 72904172150, 72984292105, 73063692496, 73142373328, 73220334603, 73297576326, 73374098501, 73449901132,
  73524984225, 73599347784, 73672991814, 73745916321, 73818121311, 73889606790, 73960372764, 74030419240, 74099746225, 74168353725,
  74236241747, 74303410299, 74369859388, 74435589022, 74500599208, 74564889954, 74628461269, 74691313160, 74753445635, 74814858702,
  74875552370, 74935526646, 74994781539, 75053317056, 75111133206, 75168229996, 75224607433, 75280265525, 75335204279, 75389423702,
  75442923801, 75495704582, 75547766051, 75599108213, 75649731073, 75699634635, 75748818903, 75797283880, 75845029569, 75892055971,
  75938363087, 75983950918, 76028819462, 76072968717, 76116398680, 76159109346, 76201100710, 76242372764, 76282925500, 76322758907,
  76361872974, 76400267687, 76437943031, 76474898989, 76511135544, 76546652677, 76581450369, 76615528599, 76648887347, 76681526591,
  76713446309, 76744646479, 76775127079, 76804888086, 76833929478, 76862251233, 76889853328, 76916735741, 76942898451, 76968341437,
  76993064678, 77017068154, 77040351845, 77062915734, 77084759802, 77105884032, 77126288409, 77145972917, 77164937542, 77183182272,
  77200707094, 77217511998, 77233596974, 77248962014, 77263607111, 77277532259, 77290737454, 77303222693, 77314987974, 77326033297,
  77336358662, 77345964073, 77354849533, 77363015048, 77370460625, 77377186273, 77383192002, 77388477824, 77393043752, 77396889801,
  77400015986, 77402422326, 77404108839, 77405075546, 77405322469, 77404849631, 77403657056, 77401744771, 77399112802, 77395761178,
  77391689928, 77386899083, 77381388675, 77375158736, 77368209299, 77360540399, 77352152071, 77343044352, 77333217278, 77322670887,
  77311405217, 77299420306, 77286716194, 77273292919, 77259150522, 77244289042, 77228708519, 77212408993, 77195390504, 77177653092,
  77159196796, 77140021655, 77120127707, 77099514990, 77078183541, 77056133397, 77033364592, 77009877161, 76985671136, 76960746550,
  76935103432, 76908741810, 76881661711, 76853863160, 76825346179, 76796110788, 76766157004, 76735484843, 76704094317, 76671985436,
  76639158205, 76605612626, 76571348699, 76536366419, 76500665777, 76464246759, 76427109348, 76389253520, 76350679250, 76311386503,
  76271375240, 76230645417, 76189196983, 76147029880, 76104144043, 76060539399, 76016215869, 75971173365, 75925411789, 75878931036,
  75831730989, 75783811522, 75735172498, 75685813768, 75635735170, 75584936530, 75533417659, 75481178354, 75428218394, 75374537540,
  75320135572, 75265012289, 75209167506, 75152601054, 75095312781, 75037302550, 74978570245, 74919115761, 74858939007, 74798039907,
  74736418399, 74674074434, 74611007977, 74547219006, 74482707511, 74417473493, 74351516967, 74284837958, 74217436501, 74149312642,
  74080466440, 74010897961, 73940607280, 73869594482, 73797859661, 73725402920, 73652224367, 73578324121, 73503702306, 73428359054,
  73352294503, 73275508798, 73198002090, 73119774534, 73040826291, 72961157527, 72880768412, 72799659120, 72717829830, 72635280723,
  72552011988, 72468023828, 72383316445, 72297890045, 72211744833, 72124881015, 72037298797, 71948998385, 71859979985, 71770243806,
  71679790056, 71588618941, 71496730663, 71404125425, 71310803424, 71216764855, 71122009908, 71026538772, 70930351629, 70833448657,
  70735830030, 70637495916, 70538446477, 70438681869, 70338202242, 70237007742, 70135098508, 70032474672, 69929136356, 69825083673,
  69720316727, 69614835614, 69508640418, 69401731214, 69294108065, 69185771022, 69076720125, 68966955402, 68856476867, 68745284521,
  68633378351, 68520758334, 68407424425, 68293376567, 68178614685, 68063138688, 67946948467, 67830043895, 67712424827, 67594091096,
  67475042516, 67355278880, 67234799959, 67113605502, 66991695233, 66869068852, 66745726033, 66621666424, 66496889645, 66371395289,
  66245182917, 66118252062, 65990602223, 65862232866, 65733143422, 65603333285, 65472801810, 65341548313, 65209572067, 65076872300,
  64943448196, 64809298889, 64674423462, 64538820944, 64402490307, 64265430461, 64127640253, 63989118460, 63849863787, 63709874859,
  63569150216, 63427688308, 63285487483, 63142545980, 62998861918, 62854433280, 62709257896, 62563333422, 62416657303, 62269231662,
  62121058668, 61972140368, 61822478648, 61672075442, 61520932645, 61369052836, 61216437233, 61063087663, 60909005915, 60754193741,
  60598652856, 60442384937, 60285391625, 60127674522, 59969235148, 59810075030, 59650195659, 59489598487, 59328284929, 59166256362,
  59003514077, 58840059375, 58675893517, 58511017729, 58345433196, 58179141015, 58012142294, 57844438103, 57676029471, 57506917388,
  57337102805, 57166586632, 56995369740, 56823452905, 56650836917, 56477522525, 56303510436, 56128801316, 55953395789, 55777295112,
  55600501057, 55423013990, 55244834346, 55065962401, 54886398388, 54706142612, 54525195214, 54343556289, 54161226618, 53978206196,
  53794494971, 53610092843, 53424999664, 53239215236, 53052739311, 52865571723, 52677712121, 52489160101, 52299915207, 52109977068,
  51919345117, 51728018732, 51535997379, 51343280319, 51149867198, 50955757307, 50760949721, 50565443454, 50369237457, 50172330616,
  49974721911, 49776410091, 49577393837, 49377671758, 49177242390, 48976104369, 48774256077, 48571695820, 48368421821, 48164432485,
  47959726006, 47754300087, 47548152762, 47341281876, 47133685004, 46925359941, 46716304034, 46506514925, 46295989699, 46084725629,
  45872719787, 45659969106, 45446470421, 45232220406, 45017215563, 44801452275, 44584926773, 44367635127, 44149573256, 43930736860,
  43711121643, 43490722915, 43269535778, 43047555113, 42824775565, 42601191530, 42376797136, 42151586224, 41925552333, 41698688671,
  41470988180, 41242443303, 41013046067, 40782788044, 40551660305, 40319653369, 40086757148, 39852960873, 39618253047, 39382621252,
  39146052082, 38908530986, 38670042067, 38430567839, 38190088861, 37948583289, 37706026213, 37462387935, 37218274009, 36973692357,
  36728629600, 36483066753, 36237011759, 35990461736, 35743507380, 35495974390, 35247943052, 34999410355, 34750373245, 34500828628,
  34250773365, 34000204275, 33749118130, 33497505758, 33245369744, 32992706721, 32739513271, 32485785928, 32231521171, 31976709239,
  31721352704, 31465447884, 31208991054, 30951978406, 30694399618, 30436257249, 30177547335, 29918265820, 29658408596, 29397971488,
  29136950253, 28875340573, 28613131136, 28350324414, 28086915870, 27822900884, 27558274756, 27293032705, 27027257637, 26761017930,
  26494132245, 26226610195, 25958431501, 25689590663, 25420097468, 25149930828, 24879084949, 24607648949, 24335521634, 24062696824,
  23789168242, 23514929453, 23239973900, 22964294905, 22687902766, 22410773321, 22132899448, 21854273831, 21574907024, 21294773348,
  21013865013, 20732192726, 20449729550, 20166524678, 19882531251, 19597721014, 19312084961, 19025613814, 18738298077, 18450148859,
  18161135250, 17871246969, 17580473474, 17288803886, 16996249516, 16702776349, 16408372530, 16113025870, 15816758111, 15519540103,
  15221306463, 14922097739, 14621887459, 14320638507, 14018376744, 13715042009, 13410669726, 13105185499, 12798610529, 12490916026,
  12182081166, 11872090040, 11560918374, 11248540691, 10934938093, 10620086946, 10303962751, 9986541782, 9667791730, 9347708557,
  9026236933, 8703345030, 8378999288, 8053163974, 7725800893, 7396870266, 7066328537, 6734130280, 6400226158, 6064574724,
  5727104114, 5387752529, 5046452942, 4703131830, 4357708504, 4010094538, 3660191372, 3307893444, 2953069660, 2595579056,
  2235259528, 1871921492, 1505342426, 1135250670, 761314445, 383113286, 0]

private def c169_out : List Nat :=
[0, 311838029, 623040122, 933605997, 1243535372, 1552827966, 1861483500, 2169501694, 2476882269, 2783624947,
  3089729452, 3395195506, 3700022834, 4004211160, 4307760210, 4610669711, 4912939389, 5214568972, 5515558188, 5815906766,
  6115614436, 6414680928, 6713105973, 7010889304, 7308030652, 7604529751, 7900386335, 8195600138, 8490170896, 8784098345,
  9077382221, 9370022262, 9662018206, 9953369791, 10244076757, 10534138844, 10823555793, 11112327346, 11400453245, 11687933232,
  11974767052, 12260954448, 12546495166, 12831388951, 13115635549, 13399234708, 13682186175, 13964489698, 14246145027, 14527151911,
  14807510101, 15087219348, 15366279403, 15644690019, 15922450949, 16199561947, 16476022767, 16751833164, 17026992895, 17301501715,
  17575359382, 17848565653, 18121120287, 18393023043, 18664273681, 18934871961, 19204817644, 19474110492, 19742750267, 20010736733,
  20278069653, 20544748791, 20810773913, 21076144784, 21340861170, 21604922839, 21868329558, 22131081095, 22393177219, 22654617700,
  22915402308, 23175530814, 23435002990, 23693818608, 23951977440, 24209479260, 24466323842, 24722510961, 24978040393, 25232911913,
  25487125298, 25740680326, 25993576775, 26245814423, 26497393049, 26748312434, 26998572358, 27248172602, 27497112949, 27745393180,
  27993013079, 28239972430, 28486271018, 28731908627, 28976885043, 29221200053, 29464853444, 29707845003, 29950174519, 30191841781,
  30432846578, 30673188701, 30912867941, 31151884089, 31390236937, 31627926279, 31864951908, 32101313618, 32337011204, 32572044461,
  32806413186, 33040117175, 33273156226, 33505530136, 33737238705, 33968281732, 34198659016, 34428370359, 34657415561, 34885794425,
  35113506753, 35340552348, 35566931014, 35792642555, 36017686777, 36242063485, 36465772486, 36688813586, 36911186594, 37132891317,
  37353927564, 37574295145, 37793993870, 38013023550, 38231383996, 38449075020, 38666096434, 38882448052, 39098129687, 39313141154,
  39527482268, 39741152845, 39954152700, 40166481651, 40378139515, 40589126109, 40799441253, 41009084765, 41218056465, 41426356174,
  41633983712, 41840938900, 42047221560, 42252831515, 42457768588, 42662032602, 42865623381, 43068540750, 43270784533, 43472354557,
  43673250647, 43873472629, 44073020331, 44271893580, 44470092204, 44667616032, 44864464892, 45060638614, 45256137027, 45450959963,
  45645107251, 45838578724, 46031374213, 46223493550, 46414936568, 46605703100, 46795792980, 46985206042, 47173942121, 47362001052,
  47549382670, 47736086812, 47922113314, 48107462014, 48292132749, 48476125357, 48659439677, 48842075548, 49024032809, 49205311301,
  49385910865, 49565831341, 49745072572, 49923634399, 50101516666, 50278719216, 50455241892, 50631084539, 50806247002, 50980729127,
  51154530759, 51327651745, 51500091933, 51671851170, 51842929304, 52013326185, 52183041661, 52352075583, 52520427802, 52688098169,
  52855086535, 53021392753, 53187016676, 53351958158, 53516217053, 53679793216, 53842686502, 54004896767, 54166423868, 54327267662,
  54487428007, 54646904762, 54805697785, 54963806937, 55121232078, 55277973069, 55434029771, 55589402047, 55744089759, 55898092771,
  56051410947, 56204044152, 56355992251, 56507255110, 56657832595, 56807724574, 56956930914, 57105451483, 57253286151, 57400434787,
  57546897261, 57692673444, 57837763207, 57982166421, 58125882960, 58268912696, 58411255502, 58552911253, 58693879823, 58834161087,
  58973754920, 59112661199, 59250879800, 59388410600, 59525253477, 59661408308, 59796874972, 59931653348, 60065743314, 60199144751,
  60331857538, 60463881555, 60595216683, 60725862803, 60855819797, 60985087545, 61113665930, 61241554833, 61368754136, 61495263722,
  61621083474, 61746213273, 61870653003, 61994402546, 62117461785, 62239830603, 62361508882, 62482496505, 62602793354, 62722399312,
  62841314260, 62959538080, 63077070654, 63193911862, 63310061585, 63425519704, 63540286098, 63654360647, 63767743231, 63880433730,
  63992432024, 64103737992, 64214351515, 64324272472, 64433500744, 64542036211, 64649878755, 64757028256, 64863484596, 64969247657,
  65074317321, 65178693472, 65282375993, 65385364768, 65487659682, 65589260620, 65690167469, 65790380115, 65889898445, 65988722348,
  66086851713, 66184286429, 66281026388, 66377071481, 66472421600, 66567076639, 66661036491, 66754301053, 66846870220, 66938743889,
  67029921958, 67120404327, 67210190895, 67299281564, 67387676235, 67475374812, 67562377199, 67648683301, 67734293025, 67819206278,
  67903422969, 67986943007, 68069766303, 68151892769, 68233322317, 68314054862, 68394090318, 68473428602, 68552069630, 68630013321,
  68707259593, 68783808366, 68859659562, 68934813102, 69009268909, 69083026907, 69156087020, 69228449174, 69300113295, 69371079310,
  69441347146, 69510916733, 69579788000, 69647960877, 69715435294, 69782211183, 69848288476, 69913667105, 69978347003, 70042328103,
  70105610340, 70168193647, 70230077959, 70291263211, 70351749338, 70411536275, 70470623957, 70529012320, 70586701299, 70643690829,
  70699980846, 70755571285, 70810462081, 70864653168, 70918144480, 70970935951, 71023027514, 71074419102, 71125110647, 71175102079,
  71224393329, 71272984326, 71320874999, 71368065274, 71414555078, 71460344335, 71505432967, 71549820897, 71593508044, 71636494325,
  71678779657, 71720363954, 71761247128, 71801429087, 71840909739, 71879688987, 71917766733, 71955142874, 71991817306, 72027789920,
  72063060604, 72097629241, 72131495711, 72164659890, 72197121648, 72228880850, 72259937357, 72290291023, 72319941697, 72348889220,
  72377133427, 72404674145, 72431511192, 72457644400, 72483073616, 72507798702, 72531819533, 72555135996, 72577747991, 72599655428,
  72620858229, 72641356328, 72661149670, 72680238211, 72698621917, 72716300765, 72733274743, 72749543848, 72765108087, 72779967478,
  72794122047, 72807571831, 72820316875, 72832357233, 72843692967, 72854324150, 72864250862, 72873473192, 72881991239, 72889805107,
  72896914910, 72903320768, 72909022810, 72914021170, 72918315991, 72921907421, 72924795616, 72926980738, 72928462955, 72929242442,
  72929319378, 72928693950, 72927366350, 72925336776, 72922605431, 72919172523, 72915038265, 72910202874, 72904666576, 72898429597,
  72891492169, 72883854527, 72875516911, 72866479564, 72856742733, 72846306669, 72835171627, 72823337864, 72810805640, 72797575218,
  72783646864, 72769020847, 72753697437, 72737676908, 72720959535, 72703545595, 72685435367, 72666629131, 72647127170, 72626929766,
  72606037203, 72584449766, 72562167741, 72539191415, 72515521075, 72491157008, 72466099501, 72440348841, 72413905315, 72386769209,
  72358940810, 72330420403, 72301208275, 72271304718, 72240710022, 72209424476, 72177448367, 72144781978, 72111425591, 72077379485,
  72042643937, 72007219223, 71971105616, 71934303385, 71896812797, 71858634113, 71819767591, 71780213484, 71739972042, 71699043510,
  71657428127, 71615126129, 71572137745, 71528463200, 71484102713, 71439056497, 71393324759, 71346907702, 71299805523, 71252018412,
  71203546551, 71154390115, 71104549272, 71054024182, 71002814997, 70950921860, 70898344907, 70845084262, 70791140043, 70736512358,
  70681201304, 70625206968, 70568529428, 70511168752, 70453124995, 70394398201, 70334988402, 70274895618, 70214119857, 70152661113,
  70090519368, 70027694588, 69964186726, 69899995721, 69835121495, 69769563955, 69703322992, 69636398480, 69568790275, 69500498215,
  69431522119, 69361861787, 69291516999, 69220487514, 69148773070, 69076373382, 69003288141, 68929517014, 68855059642, 68779915640,
  68704084594, 68627566061, 68550359569, 68472464612, 68393880653, 68314607117, 68234643393, 68153988830, 68072642736, 67990604373,
  67907872957, 67824447653, 67740327572, 67655511766, 67569999223, 67483788861, 67396879523, 67309269965, 67220958848, 67131944723,
  67042226008, 66951804567, 66860682607, 66768862484, 66676345980, 66583134857, 66489230831, 66394635620, 66299350922, 66203378415,
  66106719754, 66009376548, 65911350411, 65812642935, 65713255691, 65613190230, 65512448054, 65411030617, 65308939406, 65206175942,
  65102741614, 64998637764, 64893865822, 64788427170, 64682323196, 64575555409, 64468125097, 64360033497, 64251281856, 64141871455,
  64031803497, 63921079162, 63809699609, 63697665976, 63584979380, 63471640944, 63357651772, 63243012913, 63127725396, 63011790259,
  62895208518, 62777981229, 62660109363, 62541593772, 62422435352, 62302634975, 62182194046, 62061112928, 61939392459, 61817033453,
  61694036702, 61570402974, 61446133014, 61321227545, 61195687265, 61069512815, 60942704846, 60815263986, 60687190840, 60558485987,
  60429149983, 60299183322, 60168586511, 60037360032, 59905504342, 59773019873, 59639906994, 59506166085, 59371797502, 59236801574,
  59101178604, 58964928868, 58828052616, 58690550071, 58552421387, 58413666732, 58274286247, 58134280043, 57993648203, 57852390783,
  57710508327, 57568001781, 57424871013, 57281115948, 57136736392, 56991732119, 56846102962, 56699848631, 56552968803, 56405463684,
  56257332880, 56108575963, 55959192470, 55809181903, 55658543727, 55507277373, 55355382334, 55202857963, 55049703577, 54895918451,
  54741501928, 54586453202, 54430771427, 54274455825, 54117505462, 53959919701, 53801697633, 53642838185, 53483340238, 53323202624,
  53162424126, 53001003601, 52838939728, 52676231134, 52512876391, 52348874016, 52184222600, 52018920543, 51852966182, 51686357793,
  51519093791, 51351172427, 51182591576, 51013349365, 50843443775, 50672872580, 50501633719, 50329724788, 50157143607, 49983887567,
  49809954201, 49635340886, 49460044890, 49284063404, 49107393492, 48930032083, 48751976013, 48573221997, 48393766624, 48213606362,
  48032737509, 47851156361, 47668858907, 47485840972, 47302098206, 47117626073, 46932419838, 46746474559, 46559785062, 46372345937,
  46184151512, 45995195903, 45805472835, 45614975704, 45423697545, 45231631001, 45038768278, 44845101103, 44650620668, 44455317589,
  44259181760, 44062202296, 43864367414, 43665664273, 43466078781, 43265595311, 43064196343, 42861861930, 42658568034, 42454884597,
  42250871458, 42046555862, 41841843389, 41636732236, 41431216314, 41225298049, 41018975581, 40812247029, 40605110494, 40397559667,
  40189597000, 39981220533, 39772428283, 39563218249, 39353583886, 39143518563, 38933029324, 38722123295, 38510779864, 38298992173,
  38086776770, 37874126762, 37661044689, 37447552241, 37233613642, 37019221748, 36804379051, 36589092978, 36373351324, 36157151659,
  35940491514, 35723368413, 35505779835, 35287728334, 35069211362, 34850221165, 34630755087, 34410815716, 34190400363, 33969516949,
  33748152091, 33526286803, 33303929023, 33081075868, 32857818030, 32633981206, 32409645679, 32184808435, 31959466417, 31733616528,
  31507255626, 31280380526, 31052987999, 30825068866, 30596625711, 30367655163, 30138153802, 29908118156, 29677544702, 29446423675,
  29214757643, 28982542921, 28749775780, 28516452408, 28282562478, 28048108546, 27813086643, 27577492710, 27341322634, 27104572235,
  26867237266, 26629313406, 26390789335, 26151667522, 25911943424, 25671612418, 25430669798, 25189110777, 24947018256, 24704460608,
  24461256488, 24217415504, 23972917370, 23727756580, 23481942915, 23235455281, 22988287878, 22740529816, 22492079896, 22242931930,
  21993079635, 21742516566, 21491236160, 21239231731, 20986513570, 20733057505, 20478856407, 20223902951, 19968207683, 19711744914,
  19454506844, 19196504171, 18937709948, 18678173358, 18417847530, 18156704199, 17894734347, 17631928685, 17368277705, 17103792504,
  16838442157, 16572216370, 16305104589, 16037095918, 15768201654, 15498387767, 15227642385, 14955953303, 14683342245, 14409780042,
  14135201293, 13859646526, 13583089247, 13305492321, 13026881584, 12747196851, 12466473522, 12184637175, 11901708984, 11617660128,
  11332469754, 11046121920, 10758592318, 10469855435, 10179892335, 9888679343, 9596191916, 9302406284, 9007290086, 8710839233,
  8412998337, 8113735508, 7813017122, 7510807373, 7207067989, 6901759105, 6594837073, 6286256365, 5975967529, 5663928993,
  5350068754, 5034324854, 4716630087, 4396910725, 4075085844, 3751066741, 3424754531, 3096043262, 2764801363, 2430887271,
  2094138116, 1754363290, 1411338839, 1064790955, 714384277, 359691177, 0]

private def c170_m0 : List Nat :=
[0, 280636826, 560671964, 840105376, 1118937023, 1397166867, 1674794870, 1951820994, 2228245201, 2504067453,
  2779287713, 3053905943, 3327922106, 3601336165, 3874148083, 4146357823, 4417965348, 4688970622, 4959373607, 5229174268,
  5498372568, 5766968471, 6034961942, 6302352944, 6569141442, 6835327400, 7100910783, 7365891555, 7630269681, 7894045127,
  8157217857, 8419787837, 8681755032, 8943119408, 9203880931, 9464039567, 9723595281, 9982548040, 10240897810, 10498644558,
  10755788250, 11012328853, 11268266334, 11523600660, 11778331799, 12032459717, 12285984383, 12538905764, 12791223828, 13042938542,
  13294049875, 13544557795, 13794462271, 14043763271, 14292460764, 14540554719, 14788045105, 15034931891, 15281215046, 15526894540,
  15771970342, 16016442422, 16260310750, 16503575296, 16746236030, 16988292922, 17229745943, 17470595063, 17710840252, 17950481482,
  18189518723, 18427951946, 18665781123, 18903006224, 19139627221, 19375644086, 19611056790, 19845865304, 20080069600, 20313669650,
  20546665426, 20779056900, 21010844044, 21242026830, 21472605230, 21702579217, 21931948763, 22160713840, 22388874420, 22616430476,
  22843381981, 23069728907, 23295471227, 23520608913, 23745141938, 23969070275, 24192393897, 24415112776, 24637226886, 24858736199,
  25079640688, 25299940327, 25519635089, 25738724946, 25957209872, 26175089841, 26392364825, 26609034798, 26825099734, 27040559606,
  27255414387, 27469664052, 27683308574, 27896347926, 28108782083, 28320611019, 28531834708, 28742453124, 28952466241, 29161874033,
  29370676475, 29578873542, 29786465208, 29993451448, 30199832237, 30405607550, 30610777362, 30815341648, 31019300384, 31222653545,
  31425401106, 31627543044, 31829079335, 32030009954, 32230334878, 32430054084, 32629167547, 32827675245, 33025577155, 33222873253,
  33419563517, 33615647925, 33811126454, 34005999082, 34200265787, 34393926547, 34586981341, 34779430147, 34971272944, 35162509712,
  35353140429, 35543165075, 35732583630, 35921396074, 36109602387, 36297202550, 36484196543, 36670584347, 36856365943, 37041541313,
  37226110438, 37410073300, 37593429882, 37776180165, 37958324133, 38139861768, 38320793054, 38501117974, 38680836512, 38859948652,
  39038454378, 39216353675, 39393646528, 39570332922, 39746412842, 39921886273, 40096753202, 40271013615, 40444667499, 40617714840,
  40790155625, 40961989842, 41133217478, 41303838521, 41473852959, 41643260781, 41812061976, 41980256532, 42147844439, 42314825686,
  42481200263, 42646968160, 42812129367, 42976683875, 43140631674, 43303972756, 43466707112, 43628834733, 43790355611, 43951269739,
  44111577108, 44271277711, 44430371540, 44588858589, 44746738850, 44904012316, 45060678981, 45216738839, 45372191883, 45527038108,
  45681277507, 45834910075, 45987935806, 46140354694, 46292166734, 46443371921, 46593970249, 46743961714, 46893346310, 47042124032,
  47190294876, 47337858836, 47484815907, 47631166085, 47776909364, 47922045740, 48066575208, 48210497762, 48353813397, 48496522108,
  48638623890, 48780118737, 48921006643, 49061287602, 49200961609, 49340028656, 49478488738, 49616341847, 49753587976, 49890227118,
  50026259265, 50161684408, 50296502539, 50430713648, 50564317726, 50697314762, 50829704746, 50961487666, 51092663510, 51223232265,
  51353193918, 51482548454, 51611295859, 51739436116, 51866969210, 51993895125, 52120213843, 52245925347, 52371029620, 52495526644,
  52619416401, 52742698872, 52865374040, 52987441886, 53108902391, 53229755538, 53350001308, 53469639683, 53588670644, 53707094174,
  53824910255, 53942118870, 54058720001, 54174713632, 54290099746, 54404878327, 54519049358, 54632612825, 54745568712, 54857917005,
  54969657690, 55080790754, 55191316184, 55301233967, 55410544092, 55519246547, 55627341322, 55734828408, 55841707795, 55947979474,
  56053643438, 56158699680, 56263148193, 56366988972, 56470222012, 56572847309, 56674864859, 56776274660, 56877076711, 56977271010,
  57076857558, 57175836355, 57274207403, 57371970704, 57469126261, 57565674079, 57661614162, 57756946516, 57851671147, 57945788063,
  58039297273, 58132198785, 58224492609, 58316178756, 58407257238, 58497728067, 58587591257, 58676846821, 58765494774, 58853535132,
  58940967911, 59027793129, 59114010804, 59199620954, 59284623599, 59369018759, 59452806455, 59535986709, 59618559543, 59700524980,
  59781883043, 59862633758, 59942777149, 60022313242, 60101242063, 60179563639, 60257277998, 60334385167, 60410885176, 60486778053,
  60562063828, 60636742532, 60710814194, 60784278846, 60857136519, 60929387245, 61001031056, 61072067984, 61142498062, 61212321322,
  61281537798, 61350147522, 61418150527, 61485546847, 61552336515, 61618519565, 61684096029, 61749065941, 61813429334, 61877186240,
  61940336692, 62002880722, 62064818363, 62126149646, 62186874602, 62246993262, 62306505656, 62365411814, 62423711765, 62481405538,
  62538493159, 62594974656, 62650850055, 62706119380, 62760782656, 62814839905, 62868291149, 62921136409, 62973375704, 63025009052,
  63076036470, 63126457973, 63176273574, 63225483285, 63274087116, 63322085076, 63369477170, 63416263403, 63462443777, 63508018292,
  63552986946, 63597349734, 63641106649, 63684257680, 63726802815, 63768742039, 63810075332, 63850802673, 63890924037, 63930439396,
  63969348718, 64007651966, 64045349101, 64082440080, 64118924854, 64154803371, 64190075573, 64224741399, 64258800781, 64292253647,
  64325099919, 64357339513, 64388972339, 64419998300, 64450417292, 64480229204, 64509433918, 64538031307, 64566021234, 64593403554,
  64620178131, 64646344838, 64671903558, 64696854188, 64721196632, 64744930804, 64768056624, 64790574021, 64812482932, 64833783301,
  64854475081, 64874558231, 64894032719, 64912898518, 64931155609, 64948803979, 64965843623, 64982274542, 64998096742, 65013310237,
  65027915046, 65041911193, 65055298709, 65068077631, 65080248001, 65091809866, 65102763281, 65113108303, 65122844995, 65131973426,
  65140493667, 65148405795, 65155709892, 65162406042, 65168494334, 65173974861, 65178847720, 65183113011, 65186770837, 65189821306,
  65192264528, 65194100617, 65195329690, 65195951866, 65195967266, 65195376015, 65194178243, 65192374079, 65189963654, 65186947101,
  65183324556, 65179096156, 65174262040, 65168822349, 65162777224, 65156126808, 65148871245, 65141010680, 65132545259, 65123475129,
  65113800436, 65103521329, 65092637955, 65081150461, 65069058996, 65056363708, 65043064744, 65029162252, 65014656378, 64999547268,
  64983835067, 64967519920, 64950601969, 64933081357, 64914958225, 64896232711, 64876904953, 64856975086, 64836443244, 64815309558,
  64793574161, 64771237189, 64748298773, 64724759044, 64700618128, 64675876147, 64650533221, 64624589465, 64598044991, 64570899909,
  64543154325, 64514808340, 64485862051, 64456315549, 64426168921, 64395422248, 64364075607, 64332129068, 64299582695, 64266436548,
  64232690679, 64198345136, 64163399958, 64127855179, 64091710826, 64054966921, 64017623478, 63979680505, 63941138000, 63901995955,
  63862254352, 63821913166, 63780972362, 63739431897, 63697291719, 63654551765, 63611211963, 63567272231, 63522732477, 63477592598,
  63431852481, 63385512002, 63338571024, 63291029399, 63242886967, 63194143553, 63144798972, 63094853024, 63044305496, 62993156159,
  62941404772, 62889051077, 62836094800, 62782535653, 62728373329, 62673607506, 62618237843, 62562263981, 62505685541, 62448502126,
  62390713317, 62332318676, 62273317743, 62213710034, 62153495042, 62092672236, 62031241058, 61969200924, 61906551223, 61843291313,
  61779420522, 61714938148, 61649843454, 61584135667, 61517813979, 61450877541, 61383325463, 61315156810, 61246370601, 61176965804,
  61106941334, 61036296046, 60965028734, 60893138121, 60820622856, 60747481502, 60673712527, 60599314291, 60524285022, 60448626151,
  60372339090, 60295425595, 60217887572, 60139726360, 60060943279, 59981539607, 59901516627, 59820875604, 59739617786, 59657744401,
  59575256632, 59492155671, 59408442691, 59324118847, 59239185274, 59153643063, 59067493258, 58980736941, 58893375227, 58805409105,
  58716839516, 58627667495, 58537894028, 58447520112, 58356546865, 58264975189, 58172805936, 58080039971, 57986678195, 57892721433,
  57798170491, 57703026155, 57607289193, 57510960352, 57414040392, 57316530051, 57218430018, 57119740963, 57020463567, 56920598490,
  56820146436, 56719108026, 56617483766, 56515274204, 56412479870, 56309101823, 56205140090, 56100595172, 55995467548, 55889757676,
  55783465994, 55676592918, 55569138844, 55461104145, 55352489139, 55243294158, 55133519510, 55023165483, 54912232342, 54800720331,
  54688629633, 54575960446, 54462712946, 54348887285, 54234483592, 54119501935, 54003942395, 53887805031, 53771089877, 53653796943,
  53535926214, 53417477650, 53298451186, 53178846690, 53058664047, 52937903115, 52816563725, 52694645683, 52572148766, 52449073241,
  52325419776, 52201187967, 52076377471, 51950987826, 51825018540, 51698469183, 51571339203, 51443628016, 51315335567, 51186461205,
  51057004247, 50926963977, 50796339645, 50665130467, 50533335624, 50400954363, 50267985793, 50134428987, 50000282978, 49865546870,
  49730219618, 49594300139, 49457787420, 49320680294, 49182977890, 49044679067, 48905782525, 48766286919, 48626190855, 48485492893,
  48344191667, 48202285636, 48059773208, 47916652738, 47772922527, 47628580953, 47483626202, 47338056402, 47191869620, 47045064061,
  46897637771, 46749588421, 46600913935, 46451612093, 46301680470, 46151116807, 45999918504, 45848083184, 45695608048, 45542490437,
  45388727538, 45234316432, 45079254123, 44923537491, 44767163283, 44610128153, 44452428637, 44294061147, 44135021976, 43975307247,
  43814913084, 43653835306, 43492069571, 43329611363, 43166455983, 43002598534, 42838033914, 42672756793, 42506761605, 42340042527,
  42172593524, 42004408174, 41835479729, 41665801084, 41495364742, 41324162775, 41152186779, 40979427819, 40805876388, 40631522262,
  40456354444, 40280361043, 40103529118, 39925844485, 39747291435, 39567852377, 39387507308, 39206232158, 39024569207, 38842516715,
  38660134521, 38477449871, 38294368344, 38110888136, 37927003160, 37742715840, 37558024317, 37372926711, 37187421121, 37001501240,
  36815169519, 36628423997, 36441262693, 36253683605, 36065680187, 35877245810, 35688387516, 35499112432, 35309399947, 35119243202,
  34928658744, 34737639682, 34546188555, 34354327052, 34162019398, 33969258449, 33776046697, 33582391569, 33388280860, 33193712140,
  32998682941, 32803190785, 32607233152, 32410812597, 32213926570, 32016567318, 31818732185, 31620423759, 31421639351, 31222386882,
  31022652969, 30822418626, 30621691791, 30420469581, 30218842689, 30016636811, 29813932230, 29610725931, 29407014859, 29202795915,
  28998065958, 28792821803, 28587060221, 28380772033, 28173959824, 27966620222, 27758749806, 27550345106, 27341402598, 27131912516,
  26921877430, 26711293654, 26500157459, 26288465032, 26076206048, 25863383062, 25649992105, 25436029117, 25221489986, 25006370533,
  24790666509, 24574373594, 24357480469, 24139989602, 23921896450, 23703196389, 23483884714, 23263956638, 23043495062, 22822568359,
  22600995185, 22378785146, 22155917957, 21932388112, 21708205393, 21483348704, 21257812246, 21031685129, 20804866154, 20577349133,
  20349127783, 20120195659, 19890546198, 19660172715, 19429085499, 19197260380, 18964690227, 18731367716, 18497303393, 18262471569,
  18026864444, 17790492717, 17553329440, 17315423795, 17076728913, 16837216527, 16596877620, 16355702903, 16113682868, 15870828612,
  15627109211, 15382514370, 15137033534, 14890655809, 14643392491, 14395209550, 14146095114, 13896036977, 13645056864, 13393125606,
  13140177802, 12886253980, 12631327647, 12375361666, 12118381874, 11860328087, 11601235704, 11341030303, 11079733058, 10817315148,
  10553755720, 10289038831, 10023140174, 9756034236, 9487702081, 9218120034, 8947263553, 8675108866, 8401623613, 8126803705,
  7850593755, 7572961872, 7293874432, 7013295629, 6731187191, 6447509252, 6162218165, 5875268402, 5586610512, 5296202922,
  5003973628, 4709860674, 4413796852, 4115708436, 3815514500, 3513126343, 3208445078, 2901364755, 2591753801, 2279470654,
  1964352445, 1646208564, 1324815059, 999898120, 671122387, 338060232, 0]

private def c170_out : List Nat :=
[0, 279561218, 558522184, 836882870, 1114643249, 1391803294, 1668362977, 1944322271, 2219681148, 2494439582,
  2768597546, 3042155013, 3315111956, 3587468349, 3859224165, 4130379378, 4400933961, 4670887888, 4940241133, 5208993670,
  5477145473, 5744696517, 6011646775, 6277996222, 6543744833, 6808892582, 7073439443, 7337385392, 7600730404, 7863474453,
  8125617515, 8387159565, 8648100578, 8908440530, 9168179397, 9427317154, 9685853777, 9943789242, 10201123525, 10457856602,
  10713988450, 10969519045, 11224448363, 11478776382, 11732503077, 11985628426, 12238152406, 12490074994, 12741396167, 12992115902,
  13242234177, 13491750970, 13740666258, 13988980018, 14236692229, 14483802869, 14730311916, 14976219348, 15221525143, 15466229280,
  15710331737, 15953832493, 16196731527, 16439028817, 16680724342, 16921818082, 17162310015, 17402200121, 17641488379, 17880174768,
  18118259268, 18355741859, 18592622520, 18828901230, 19064577970, 19299652719, 19534125457, 19767996165, 20001264822, 20233931408,
  20465995903, 20697458288, 20928318543, 21158576648, 21388232583, 21617286328, 21845737864, 22073587171, 22300834230, 22527479021,
  22753521524, 22978961719, 23203799588, 23428035110, 23651668266, 23874699036, 24097127401, 24318953341, 24540176837, 24760797869,
  24980816418, 25200232464, 25419045988, 25637256970, 25854865391, 26071871231, 26288274471, 26504075092, 26719273074, 26933868398,
  27147861045, 27361250995, 27574038229, 27786222729, 27997804474, 28208783446, 28419159626, 28628932995, 28838103533, 29046671222,
  29254636043, 29461997978, 29668757007, 29874913112, 30080466275, 30285416477, 30489763699, 30693507924, 30896649133, 31099187308,
  31301122431, 31502454484, 31703183449, 31903309309, 32102832046, 32301751643, 32500068082, 32697781347, 32894891420, 33091398284,
  33287301923, 33482602320, 33677299458, 33871393321, 34064883893, 34257771158, 34450055100, 34641735704, 34832812954, 35023286834,
  35213157330, 35402424426, 35591088108, 35779148361, 35966605171, 36153458524, 36339708405, 36525354801, 36710397698, 36894837083,
  37078672943, 37261905264, 37444534034, 37626559241, 37807980872, 37988798915, 38169013358, 38348624190, 38527631399, 38706034974,
  38883834904, 39061031179, 39237623787, 39413612719, 39588997965, 39763779515, 39937957359, 40111531488, 40284501893, 40456868565,
  40628631496, 40799790678, 40970346102, 41140297760, 41309645645, 41478389749, 41646530066, 41814066588, 41980999308, 42147328221,
  42313053319, 42478174597, 42642692049, 42806605670, 42969915454, 43132621396, 43294723491, 43456221734, 43617116120, 43777406646,
  43937093307, 44096176099, 44254655018, 44412530060, 44569801222, 44726468501, 44882531893, 45037991395, 45192847004, 45347098718,
  45500746534, 45653790449, 45806230460, 45958066565, 46109298762, 46259927049, 46409951423, 46559371882, 46708188424, 46856401046,
  47004009747, 47151014524, 47297415375, 47443212298, 47588405291, 47732994351, 47876979476, 48020360663, 48163137910, 48305311214,
  48446880571, 48587845979, 48728207434, 48867964933, 49007118472, 49145668046, 49283613652, 49420955284, 49557692938, 49693826608,
  49829356288, 49964281972, 50098603653, 50232321323, 50365434976, 50497944602, 50629850193, 50761151739, 50891849229, 51021942653,
  51151431999, 51280317254, 51408598404, 51536275436, 51663348335, 51789817086, 51915681674, 52040942083, 52165598297, 52289650299,
  52413098073, 52535941602, 52658180869, 52779815856, 52900846547, 53021272924, 53141094970, 53260312668, 53378926001, 53496934951,
  53614339502, 53731139638, 53847335342, 53962926598, 54077913390, 54192295703, 54306073521, 54419246830, 54531815616, 54643779864,
  54755139562, 54865894696, 54976045254, 55085591224, 55194532594, 55302869354, 55410601494, 55517729004, 55624251875, 55730170099,
  55835483668, 55940192576, 56044296816, 56147796382, 56250691270, 56352981476, 56454666996, 56555747828, 56656223969, 56756095419,
  56855362178, 56954024246, 57052081624, 57149534314, 57246382319, 57342625643, 57438264290, 57533298266, 57627727576, 57721552227,
  57814772227, 57907387585, 57999398310, 58090804411, 58181605900, 58271802788, 58361395088, 58450382813, 58538765977, 58626544595,
  58713718682, 58800288254, 58886253328, 58971613922, 59056370055, 59140521745, 59224069013, 59307011878, 59389350362, 59471084487,
  59552214275, 59632739749, 59712660932, 59791977849, 59870690525, 59948798985, 60026303255, 60103203362, 60179499333, 60255191195,
  60330278976, 60404762705, 60478642411, 60551918122, 60624589869, 60696657681, 60768121588, 60838981621, 60909237810, 60978890186,
  61047938780, 61116383623, 61184224746, 61251462181, 61318095958, 61384126109, 61449552664, 61514375655, 61578595112, 61642211066,
  61705223547, 61767632586, 61829438211, 61890640452, 61951239338, 62011234897, 62070627157, 62129416145, 62187601888, 62245184411,
  62302163740, 62358539898, 62414312909, 62469482795, 62524049577, 62578013276, 62631373910, 62684131498, 62736286055, 62787837597,
  62838786138, 62889131690, 62938874263, 62988013866, 63036550507, 63084484190, 63131814919, 63178542695, 63224667517, 63270189382,
  63315108285, 63359424217, 63403137168, 63446247125, 63488754072, 63530657990, 63571958858, 63612656650, 63652751338, 63692242890,
  63731131270, 63769416440, 63807098356, 63844176971, 63880652234, 63916524088, 63951792473, 63986457324, 64020518570, 64053976134,
  64086829935, 64119079886, 64150725892, 64181767853, 64212205662, 64242039204, 64271268357, 64299892989, 64327912962, 64355328125,
  64382138339, 64408343473, 64433943406, 64458938031, 64483327248, 64507110967, 64530289103, 64552861582, 64574828336, 64596189306,
  64616944439, 64637093691, 64656637024, 64675574408, 64693905819, 64711631240, 64728750661, 64745264077, 64761171491, 64776472912,
  64791168354, 64805257837, 64818741387, 64831619035, 64843890818, 64855556780, 64866616969, 64877071438, 64886920246, 64896163455,
  64904801132, 64912833349, 64920260181, 64927081709, 64933298016, 64938909190, 64943915322, 64948316507, 64952112844, 64955304434,
  64957891382, 64959873796, 64961251788, 64962025472, 64962194964, 64961760383, 64960721853, 64959079497, 64956833441, 64953983813,
  64950530743, 64946474362, 64941814804, 64936552203, 64930686695, 64924218417, 64917147508, 64909474107, 64901198354, 64892320389,
  64882840354, 64872758391, 64862074641, 64850789247, 64838902350, 64826414093, 64813324617, 64799634063, 64785342572, 64770450284,
  64754957338, 64738863873, 64722170025, 64704875931, 64686981725, 64668487540, 64649393508, 64629699757, 64609406416, 64588513609,
  64567021464, 64544930109, 64522239671, 64498950273, 64475062036, 64450575076, 64425489506, 64399805435, 64373522969, 64346642211,
  64319163262, 64291086217, 64262411165, 64233138193, 64203267380, 64172798802, 64141732528, 64110068623, 64077807145, 64044948147,
  64011491675, 63977437771, 63942786467, 63907537792, 63871691766, 63835248404, 63798207715, 63760569699, 63722334350, 63683501652,
  63644071581, 63604044106, 63563419186, 63522196771, 63480376803, 63437959212, 63394943921, 63351330842, 63307119875, 63262310912,
  63216903833, 63170898508, 63124294793, 63077092534, 63029291565, 62980891705, 62931892762, 62882294530, 62832096790, 62781299307,
  62729901832, 62677904102, 62625305837, 62572106742, 62518306505, 62463904796, 62408901269, 62353295557, 62297087277, 62240276024,
  62182861374, 62124842882, 62066220082, 62006992484, 61947159574, 61886720815, 61825675643, 61764023468, 61701763672, 61638895607,
  61575418596, 61511331930, 61446634865, 61381326624, 61315406390, 61248873310, 61181726486, 61113964978, 61045587799, 60976593911,
  60906982222, 60836751582, 60765900777, 60694428526, 60622333470, 60549614167, 60476269079, 60402296560, 60327694831, 60252465313,
  60176609407, 60100128859, 60023025563, 59945300849, 59866956026, 59787992361, 59708411128, 59628213582, 59547400959, 59465974478,
  59383935313, 59301284645, 59218023637, 59134153433, 59049675159, 58964589897, 58878898681, 58792602583, 58705702709, 58618200037,
  58530095500, 58441390123, 58352084883, 58262180768, 58171678886, 58080580129, 57988885342, 57896595379, 57803711133, 57710233420,
  57616163037, 57521500761, 57426247351, 57330403545, 57233970094, 57136947728, 57039337128, 56941138954, 56842353879, 56742982556,
  56643025679, 56542483861, 56441357599, 56339647434, 56237353887, 56134478008, 56031019818, 55926979808, 55822358450, 55717156194,
  55611373469, 55505010684, 55398068227, 55290546464, 55182445704, 55073766271, 54964508467, 54854672572, 54744258843, 54633267515,
  54521698765, 54409552784, 54296829740, 54183529778, 54069653019, 53955199524, 53840169368, 53724562601, 53608379251, 53491619320,
  53374282786, 53256369603, 53137879698, 53018812933, 52899169186, 52778948307, 52658150121, 52536774427, 52414820996, 52292290088,
  52169182363, 52045497413, 51921234886, 51796394314, 51670975200, 51544977106, 51418399473, 51291241712, 51163503761, 51035184963,
  50906284629, 50776802036, 50646736429, 50516087017, 50384852975, 50253033544, 50120627827, 49987634890, 49854053762, 49719883539,
  49585123172, 49449771571, 49313827717, 49177290437, 49040158855, 48902431825, 48764108040, 48625186149, 48485664753, 48345542406,
  48204817737, 48063489199, 47921555195, 47779014074, 47635864133, 47492103743, 47347731085, 47202744281, 47057141393, 46910920622,
  46764080007, 46616617215, 46468530164, 46319816630, 46170474181, 46020500554, 45869893144, 45718649570, 45566767027, 45414242850,
  45261074222, 45107258219, 44952791841, 44797671961, 44641895323, 44485458576, 44328358251, 44170590755, 44012152376, 43853039233,
  43693247445, 43532772826, 43371611030, 43209757536, 43047207641, 42883956443, 42719998835, 42555329483, 42389942817, 42223833009,
  42056994020, 41889419424, 41721102467, 41552036041, 41382212644, 41211624344, 41040262734, 40868118873, 40695183251, 40521445639,
  40346895036, 40171519547, 39995306227, 39818240888, 39640307817, 39461489419, 39281765687, 39101112547, 38920071606, 38738641124,
  38556880940, 38374818299, 38192358781, 38009500583, 37826237616, 37642572306, 37458502793, 37274027196, 37089143615, 36903845743,
  36718136031, 36532012519, 36345473224, 36158516145, 35971134737, 35783322369, 35595086085, 35406433011, 35217342535, 35027807799,
  34837845351, 34647448298, 34456619180, 34265379687, 34073694043, 33881555104, 33688965361, 33495932243, 33302443544, 33108496834,
  32914089644, 32719219497, 32523883874, 32328085328, 32131821311, 31935084069, 31737870946, 31540184530, 31342022132, 31143391673,
  30944279770, 30744667437, 30544562612, 30343962412, 30142957529, 29941373660, 29739291088, 29536706799, 29333617736, 29130020802,
  28925912855, 28721290710, 28516151137, 28310484959, 28104294759, 27897577166, 27690328759, 27482546068, 27274225569, 27065357497,
  26855944420, 26645982653, 26435468467, 26224398050, 26012761075, 25800560098, 25587791150, 25374450172, 25160533051, 24946035607,
  24730953593, 24515282688, 24299011572, 24082142714, 23864671571, 23646593519, 23427903853, 23208597787, 22988758221, 22768453528,
  22547502363, 22325914333, 22103669154, 21880761319, 21657200609, 21432965930, 21208051482, 20982546375, 20756349410, 20529454399,
  20301855059, 20073544945, 19844517494, 19614766020, 19384300814, 19153097704, 18921149561, 18688449060, 18455006747, 18220796932,
  17985811816, 17750062098, 17513520830, 17276237195, 17038164322, 16799273946, 16559557049, 16319004342, 16077606317, 15835374071,
  15592276679, 15348303847, 15103445021, 14857689305, 14611047996, 14363487064, 14114994637, 13865558510, 13615200407, 13363891159,
  13111565365, 12858263553, 12603959229, 12348615258, 12092257475, 11834825697, 11576355323, 11316771931, 11056096695, 10794300794,
  10531363375, 10267268496, 10001991849, 9735507921, 9467797776, 9198837739, 8928603267, 8657070590, 8384207347, 8110009449,
  7834421508, 7557411634, 7278946203, 6998989409, 6717502980, 6434447051, 6149777974, 5863450221, 5575414340, 5285628759,
  4994021475, 4700530530, 4405088717, 4107622310, 3808050384, 3506284236, 3202224981, 2895766667, 2586777723, 2275116586,
  1960620386, 1643098515, 1322327019, 998032090, 669878367, 337438222, 0]

private def c171_out : List Nat :=
[0, 276938702, 553281630, 829028772, 1104180116, 1378735650, 1652695361, 1926059238, 2198827268, 2470999439,
  2742575740, 3013556158, 3283940681, 3553729298, 3822921997, 4091518766, 4359519594, 4626924469, 4893733379, 5159946313,
  5425563260, 5690584208, 5955009146, 6218838063, 6482070948, 6744707789, 7006748575, 7268193296, 7529041940, 7789294497,
  8048950955, 8308011304, 8566475534, 8824343633, 9081615592, 9338291399, 9594371045, 9849854518, 10104741809, 10359032907,
  10612727802, 10865826485, 11118328945, 11370235172, 11621545156, 11872258887, 12122376355, 12371897551, 12620822465, 12869151087,
  13116883408, 13364019419, 13610559109, 13856502470, 14101849492, 14346600166, 14590754482, 14834312432, 15077274006, 15319639195,
  15561407990, 15802580382, 16043156362, 16283135921, 16522519050, 16761305740, 16999495982, 17237089768, 17474087088, 17710487934,
  17946292297, 18181500169, 18416111540, 18650126402, 18883544746, 19116366563, 19348591845, 19580220583, 19811252767, 20041688390,
  20271527442, 20500769914, 20729415797, 20957465083, 21184917762, 21411773826, 21638033265, 21863696071, 22088762234, 22313231745,
  22537104594, 22760380773, 22983060272, 23205143082, 23426629193, 23647518596, 23867811282, 24087507241, 24306606463, 24525108939,
  24743014660, 24960323615, 25177035795, 25393151190, 25608669791, 25823591588, 26037916571, 26251644730, 26464776055, 26677310537,
  26889248165, 27100588930, 27311332822, 27521479831, 27731029948, 27939983162, 28148339464, 28356098844, 28563261292, 28769826798,
  28975795353, 29181166946, 29385941568, 29590119210, 29793699862, 29996683514, 30199070157, 30400859781, 30602052377, 30802647936,
  31002646448, 31202047904, 31400852295, 31599059612, 31796669846, 31993682988, 32190099029, 32385917960, 32581139773, 32775764459,
  32969792010, 33163222418, 33356055674, 33548291770, 33739930699, 33930972452, 34121417022, 34311264401, 34500514581, 34689167555,
  34877223316, 35064681857, 35251543171, 35437807252, 35623474092, 35808543685, 35993016025, 36176891106, 36360168922, 36542849467,
  36724932735, 36906418720, 37087307418, 37267598823, 37447292930, 37626389734, 37804889231, 37982791416, 38160096285, 38336803834,
  38512914059, 38688426956, 38863342521, 39037660751, 39211381643, 39384505194, 39557031401, 39728960262, 39900291773, 40071025933,
  40241162739, 40410702190, 40579644283, 40747989017, 40915736391, 41082886403, 41249439052, 41415394338, 41580752259, 41745512815,
  41909676005, 42073241829, 42236210287, 42398581379, 42560355105, 42721531465, 42882110460, 43042092090, 43201476355, 43360263256,
  43518452794, 43676044971, 43833039787, 43989437243, 44145237340, 44300440079, 44455045462, 44609053490, 44762464164, 44915277486,
  45067493458, 45219112080, 45370133354, 45520557282, 45670383865, 45819613104, 45968245000, 46116279555, 46263716770, 46410556646,
  46556799184, 46702444384, 46847492248, 46991942775, 47135795967, 47279051823, 47421710343, 47563771527, 47705235375, 47846101886,
  47986371058, 48126042890, 48265117381, 48403594528, 48541474329, 48678756780, 48815441879, 48951529621, 49087020002, 49221913017,
  49356208661, 49489906927, 49623007809, 49755511299, 49887417389, 50018726070, 50149437332, 50279551164, 50409067555, 50537986493,
  50666307965, 50794031958, 50921158459, 51047687453, 51173618926, 51298952863, 51423689249, 51547828069, 51671369307, 51794312947,
  51916658973, 52038407370, 52159558122, 52280111212, 52400066625, 52519424345, 52638184356, 52756346642, 52873911189, 52990877980,
  53107247001, 53223018237, 53338191674, 53452767298, 53566745095, 53680125051, 53792907153, 53905091389, 54016677747, 54127666215,
  54238056782, 54347849438, 54457044172, 54565640975, 54673639837, 54781040751, 54887843708, 54994048701, 55099655724, 55204664771,
  55309075836, 55412888915, 55516104004, 55618721100, 55720740200, 55822161302, 55922984405, 56023209509, 56122836614, 56221865721,
  56320296832, 56418129950, 56515365077, 56612002218, 56708041377, 56803482560, 56898325773, 56992571023, 57086218317, 57179267665,
  57271719075, 57363572557, 57454828122, 57545485781, 57635545546, 57725007430, 57813871446, 57902137608, 57989805932, 58076876433,
  58163349126, 58249224029, 58334501159, 58419180535, 58503262174, 58586746097, 58669632323, 58751920872, 58833611765, 58914705024,
  58995200671, 59075098729, 59154399221, 59233102170, 59311207600, 59388715536, 59465626003, 59541939027, 59617654633, 59692772847,
  59767293696, 59841217206, 59914543404, 59987272318, 60059403974, 60130938401, 60201875626, 60272215676, 60341958580, 60411104365,
  60479653059, 60547604690, 60614959285, 60681716872, 60747877478, 60813441131, 60878407857, 60942777682, 61006550633, 61069726736,
  61132306016, 61194288498, 61255674206, 61316463164, 61376655395, 61436250922, 61495249766, 61553651947, 61611457486, 61668666402,
  61725278712, 61781294434, 61836713583, 61891536174, 61945762221, 61999391735, 62052424727, 62104861206, 62156701180, 62207944654,
  62258591633, 62308642119, 62358096113, 62406953613, 62455214616, 62502879116, 62549947105, 62596418573, 62642293508, 62687571893,
  62732253711, 62776338942, 62819827561, 62862719542, 62905014855, 62946713467, 62987815341, 63028320437, 63068228711, 63107540115,
  63146254597, 63184372100, 63221892564, 63258815924, 63295142110, 63330871046, 63366002651, 63400536839, 63434473518, 63467812590,
  63500553950, 63532697486, 63564243079, 63595190602, 63625539920, 63655290890, 63684443358, 63712997180, 63740952221, 63768308354,
  63795065464, 63821223445, 63846782202, 63871741646, 63896101697, 63919862282, 63943023335, 63965584798, 63987546621, 64008908759,
  64029671176, 64049833842, 64069396733, 64088359832, 64106723128, 64124486616, 64141650298, 64158214181, 64174178278, 64189542606,
  64204307190, 64218472059, 64232037247, 64245002794, 64257368746, 64269135153, 64280302069, 64290869553, 64300837669, 64310206484,
  64318976069, 64327146499, 64334717853, 64341690214, 64348063667, 64353838303, 64359014214, 64363591495, 64367570246, 64370950569,
  64373732569, 64375916353, 64377502030, 64378489713, 64378879518, 64378671562, 64377865963, 64376462841, 64374462319, 64371864520,
  64368669569, 64364877593, 64360488720, 64355503078, 64349920797, 64343742008, 64336966842, 64329595431, 64321627907, 64313064403,
  64303905051, 64294149984, 64283799335, 64272853236, 64261311819, 64249175216, 64236443557, 64223116973, 64209195592, 64194679543,
  64179568953, 64163863948, 64147564652, 64130671187, 64113183674, 64095102233, 64076426980, 64057158030, 64037295498, 64016839504,
  63995790162, 63974147586, 63951911884, 63929083162, 63905661522, 63881647062, 63857039876, 63831840057, 63806047694, 63779662871,
  63752685667, 63725116156, 63696954407, 63668200484, 63638854445, 63608916344, 63578386228, 63547264139, 63515550111, 63483244175,
  63450346352, 63416856660, 63382775107, 63348101698, 63312836430, 63276979293, 63240530269, 63203489331, 63165856444, 63127631566,
  63088814646, 63049405623, 63009404427, 62968810979, 62927625190, 62885846961, 62843476183, 62800512736, 62756956491, 62712807307,
  62668065030, 62622729496, 62576800528, 62530277936, 62483161518, 62435451058, 62387146327, 62338247081, 62288753062, 62238663996,
  62187979596, 62136699557, 62084823557, 62032351259, 61979282307, 61925616328, 61871352928, 61816491696, 61761032199, 61704973985,
  61648316579, 61591059485, 61533202182, 61474744125, 61415684745, 61356023445, 61295759600, 61234892557, 61173421634, 61111346115,
  61048665253, 60985378265, 60921484332, 60856982595, 60791872154, 60726152066, 60659821341, 60592878939, 60525323767, 60457154674,
  60388370446, 60318969802, 60248951386, 60178313756, 60107055379, 60035174613, 59962669685, 59889541988, 59815792896, 59741423765,
  59666436293, 59590832327, 59514613151, 59437780031, 59360334191, 59282276861, 59203609254, 59124332563, 59044447964, 58963956590,
  58882859581, 58801158058, 58718853125, 58635945868, 58552437328, 58468328500, 58383620416, 58298314143, 58212410622, 58125910747,
  58038815504, 57951125834, 57862842685, 57773967129, 57684500021, 57594442170, 57503794393, 57412557548, 57320732416, 57228319758,
  57135320317, 57041734818, 56947563965, 56852808475, 56757469044, 56661546320, 56565040931, 56467953517, 56370284698, 56272035136,
  56173205413, 56073795994, 55973807390, 55873240090, 55772095113, 55670372450, 55568072564, 55465195896, 55361742867, 55257713878,
  55153109308, 55047929517, 54942174842, 54835845566, 54728941984, 54621464371, 54513412980, 54404788041, 54295589764, 54185818299,
  54075473811, 53964556443, 53853066314, 53741003520, 53628368098, 53515160098, 53401379546, 53287026446, 53172100777, 53056602493,
  52940531525, 52823887778, 52706671091, 52588881319, 52470518292, 52351581813, 52232071658, 52111987578, 51991329809, 51870098986,
  51748294680, 51625916520, 51502964019, 51379436660, 51255333987, 51130655424, 51005400362, 50879568719, 50753159821, 50626172962,
  50498607402, 50370462369, 50241737057, 50112430626, 49982542299, 49852071165, 49721016274, 49589376641, 49457151347, 49324339329,
  49190939484, 49056950779, 48922372028, 48787202340, 48651440555, 48515085356, 48378135379, 48240589215, 48102445406, 47963702570,
  47824359149, 47684413537, 47543864074, 47402709046, 47260946816, 47118575557, 46975593383, 46831998348, 46687788644, 46542962303,
  46397516987, 46251450608, 46104760935, 45957445533, 45809502133, 45660928127, 45511721128, 45361878330, 45211397066, 45060274515,
  44908507753, 44756093778, 44603029464, 44449311554, 44294936699, 44139901432, 43984202162, 43827835180, 43670796610, 43513082574,
  43354688893, 43195611227, 43035845064, 42875385708, 42714228268, 42552367648, 42389798526, 42226515346, 42062512295, 41897783350,
  41732322103, 41566121821, 41399175417, 41231475414, 41063013907, 40893782517, 40723772337, 40552973891, 40381376990, 40208970677,
  40035743105, 39861681383, 39686771386, 39510997469, 39334342119, 39156785423, 38978303424, 38799435356, 38620179487, 38440534077,
  38260558965, 38080281397, 37899606951, 37718533825, 37537055930, 37355175692, 37172891251, 36990200726, 36807102218, 36623589418,
  36439664778, 36255326338, 36070572115, 35885400108, 35699803772, 35513776476, 35327325264, 35140457262, 34953151858, 34765402195,
  34577224819, 34388612839, 34199568793, 34010114372, 33820213800, 33629859933, 33439055263, 33247807217, 33056103590, 32863941952,
  32671319835, 32478234761, 32284684210, 32090670736, 31896191791, 31701239621, 31505811570, 31309910226, 31113532900, 30916687513,
  30719360682, 30521533421, 30323213668, 30124398540, 29925178729, 29725379932, 29525082433, 29324283216, 29122979225, 28921167363,
  28718844488, 28516007415, 28312652915, 28108771809, 27904366681, 27699434160, 27493970826, 27287973207, 27081437780, 26874354780,
  26666726775, 26458550080, 26249820966, 26040535621, 25830683718, 25620267813, 25409283938, 25197728032, 24985595983, 24772883611,
  24559586669, 24345700836, 24131214792, 23916131007, 23700444936, 23484151957, 23267247364, 23049726370, 22831671876, 22613152255,
  22393986162, 22174183205, 21953723098, 21732600335, 21510824697, 21288375090, 21065245714, 20841525679, 20617113786, 20392003847,
  20166189579, 19939664537, 19712422158, 19484455756, 19255775622, 19026357584, 18796194513, 18565279084, 18333621843, 18101197101,
  17867997058, 17634032412, 17399276216, 17163777653, 16927489852, 16690384548, 16452452723, 16213685088, 15974072135, 15733624961,
  15492312641, 15250124881, 15007051127, 14763080483, 14518224246, 14272448386, 14025741031, 13778089976, 13529516945, 13279992769,
  13029452047, 12777935307, 12525416056, 12271857157, 12017284447, 11761637741, 11504952439, 11247154120, 10988263956, 10728253128,
  10467100781, 10204790974, 9941299399, 9676600543, 9410675470, 9143500505, 8875051105, 8605303500, 8334225329, 8061812503,
  7788009634, 7512784832, 7236104473, 6957932751, 6678231394, 6396960537, 6114076532, 5829533851, 5543283042, 5255282533,
  4965460321, 4673754448, 4380097708, 4084416373, 3786629519, 3486648444, 3184374261, 2879701019, 2572497147, 2262621082,
  1949909954, 1634173155, 1315186731, 992676874, 666308223, 335653150, 0]

private def c172_out : List Nat :=
[0, 276543212, 552492093, 827846625, 1102606791, 1376772574, 1650343956, 1923320920, 2195703449, 2467491526,
  2738685134, 3009284257, 3279288878, 3548698980, 3817514546, 4085735561, 4353362007, 4620393869, 4886831130, 5152673775,
  5417921787, 5682575150, 5946633849, 6210097868, 6472967191, 6735241803, 6996921688, 7258006831, 7518497217, 7778392831,
  8037693657, 8296399681, 8554510888, 8812027263, 9068948791, 9325275458, 9581007249, 9836144150, 10090686146, 10344633223,
  10597985368, 10850742566, 11102904803, 11354472065, 11605444338, 11855821609, 12105603864, 12354791090, 12603383273, 12851380400,
  13098782458, 13345589434, 13591801314, 13837418085, 14082439735, 14326866250, 14570697618, 14813933826, 15056574861, 15298620711,
  15540071363, 15780926805, 16021187024, 16260852008, 16499921745, 16738396223, 16976275429, 17213559351, 17450247977, 17686341295,
  17921839293, 18156741959, 18391049281, 18624761247, 18857877845, 19090399063, 19322324889, 19553655311, 19784390318, 20014529897,
  20244074037, 20473022725, 20701375950, 20929133700, 21156295963, 21382862726, 21608833978, 21834209707, 22058989900, 22283174546,
  22506763632, 22729757146, 22952155077, 23173957412, 23395164138, 23615775244, 23835790717, 24055210545, 24274034716, 24492263218,
  24709896038, 24926933164, 25143374583, 25359220284, 25574470254, 25789124480, 26003182950, 26216645652, 26429512574, 26641783703,
  26853459027, 27064538534, 27275022211, 27484910046, 27694202027, 27902898141, 28110998377, 28318502722, 28525411164, 28731723691,
  28937440291, 29142560952, 29347085662, 29551014409, 29754347182, 29957083968, 30159224756, 30360769534, 30561718291, 30762071015,
  30961827695, 31160988319, 31359552877, 31557521357, 31754893748, 31951670039, 32147850219, 32343434278, 32538422205, 32732813989,
  32926609620, 33119809088, 33312412383, 33504419494, 33695830412, 33886645127, 34076863630, 34266485911, 34455511961, 34643941770,
  34831775330, 35019012631, 35205653665, 35391698424, 35577146899, 35761999082, 35946254964, 36129914538, 36312977797, 36495444732,
  36677315337, 36858589604, 37039267526, 37219349096, 37398834308, 37577723155, 37756015631, 37933711730, 38110811446, 38287314773,
  38463221706, 38638532239, 38813246367, 38987364086, 39160885390, 39333810275, 39506138737, 39677870771, 39849006373, 40019545540,
  40189488268, 40358834553, 40527584392, 40695737782, 40863294720, 41030255203, 41196619229, 41362386795, 41527557899, 41692132539,
  41856110713, 42019492419, 42182277656, 42344466422, 42506058716, 42667054536, 42827453881, 42987256751, 43146463144, 43305073060,
  43463086498, 43620503458, 43777323939, 43933547941, 44089175463, 44244206505, 44398641067, 44552479149, 44705720751, 44858365872,
  45010414513, 45161866673, 45312722353, 45462981552, 45612644270, 45761710507, 45910180263, 46058053538, 46205330331, 46352010641,
  46498094468, 46643581812, 46788472671, 46932767044, 47076464930, 47219566328, 47362071236, 47503979652, 47645291573, 47786006998,
  47926125923, 48065648345, 48204574261, 48342903667, 48480636559, 48617772932, 48754312780, 48890256098, 49025602880, 49160353119,
  49294506807, 49428063936, 49561024498, 49693388483, 49825155881, 49956326680, 50086900869, 50216878435, 50346259365, 50475043645,
  50603231260, 50730822196, 50857816437, 50984213968, 51110014772, 51235218833, 51359826135, 51483836661, 51607250394, 51730067317,
  51852287413, 51973910665, 52094937055, 52215366567, 52335199184, 52454434888, 52573073663, 52691115492, 52808560359, 52925408248,
  53041659142, 53157313026, 53272369885, 53386829704, 53500692468, 53613958163, 53726626776, 53838698293, 53950172701, 54061049988,
  54171330142, 54281013152, 54390099007, 54498587697, 54606479212, 54713773543, 54820470682, 54926570621, 55032073353, 55136978872,
  55241287171, 55344998246, 55448112092, 55550628705, 55652548082, 55753870221, 55854595120, 55954722778, 56054253195, 56153186372,
  56251522309, 56349261009, 56446402475, 56542946709, 56638893717, 56734243503, 56828996072, 56923151431, 57016709588, 57109670550,
  57202034326, 57293800925, 57384970357, 57475542633, 57565517764, 57654895763, 57743676642, 57831860415, 57919447096, 58006436700,
  58092829242, 58178624739, 58263823207, 58348424663, 58432429126, 58515836614, 58598647145, 58680860740, 58762477419, 58843497202,
  58923920111, 59003746168, 59082975395, 59161607814, 59239643449, 59317082324, 59393924462, 59470169888, 59545818626, 59620870702,
  59695326141, 59769184968, 59842447209, 59915112891, 59987182039, 60058654680, 60129530840, 60199810545, 60269493822, 60338580697,
  60407071197, 60474965348, 60542263176, 60608964707, 60675069966, 60740578979, 60805491772, 60869808369, 60933528795, 60996653073,
  61059181227, 61121113280, 61182449255, 61243189173, 61303333055, 61362880922, 61421832793, 61480188687, 61537948621, 61595112612,
  61651680675, 61707652825, 61763029076, 61817809439, 61871993925, 61925582544, 61978575303, 62030972209, 62082773266, 62133978477,
  62184587844, 62234601366, 62284019040, 62332840861, 62381066823, 62428696917, 62475731131, 62522169451, 62568011861, 62613258342,
  62657908872, 62701963426, 62745421977, 62788284493, 62830550940, 62872221281, 62913295474, 62953773475, 62993655235, 63032940700,
  63071629814, 63109722515, 63147218736, 63184118407, 63220421452, 63256127789, 63291237331, 63325749985, 63359665652, 63392984226,
  63425705596, 63457829641, 63489356235, 63520285242, 63550616517, 63580349907, 63609485268, 63638022463, 63665961366, 63693301860,
  63720043839, 63746187207, 63771731875, 63796677761, 63821024791, 63844772898, 63867922024, 63890472117, 63912423131, 63933775029,
  63954527779, 63974681357, 63994235744, 64013190928, 64031546902, 64049303667, 64066461228, 64083019597, 64098978790, 64114338829,
  64129099742, 64143261561, 64156824326, 64169788080, 64182152871, 64193918752, 64205085780, 64215654016, 64225623526, 64234994379,
  64243766649, 64251940412, 64259515750, 64266492746, 64272871488, 64278652066, 64283834574, 64288419110, 64292405773, 64295794666,
  64298585895, 64300779566, 64302375790, 64303374681, 64303776354, 64303580925, 64302788512, 64301399235, 64299413215, 64296830576,
  64293651442, 64289875938, 64285504192, 64280536330, 64274972481, 64268812775, 64262057340, 64254706308, 64246759808, 64238217971,
  64229080927, 64219348807, 64209021741, 64198099859, 64186583291, 64174472165, 64161766608, 64148466749, 64134572713, 64120084625,
  64105002608, 64089326785, 64073057276, 64056194200, 64038737674, 64020687813, 64002044730, 63982808539, 63962979356, 63942557294,
  63921542464, 63899934973, 63877734925, 63854942420, 63831557554, 63807580419, 63783011107, 63757849704, 63732096293, 63705750951,
  63678813750, 63651284758, 63623164036, 63594451642, 63565147628, 63535252039, 63504764915, 63473686290, 63442016191, 63409754640,
  63376901652, 63343457236, 63309421394, 63274794122, 63239575408, 63203765233, 63167363570, 63130370383, 63092785628, 63054609253,
  63015841196, 62976481387, 62936529745, 62895986181, 62854850596, 62813122880, 62770802912, 62727890562, 62684385688, 62640288137,
  62595597744, 62550314332, 62504437711, 62457967679, 62410904019, 62363246502, 62314994885, 62266148909, 62216708302, 62166672776,
  62116042026, 62064815732, 62012993557, 61960575145, 61907560123, 61853948100, 61799738664, 61744931385, 61689525811, 61633521468,
  61576917862, 61519714474, 61461910760, 61403506152, 61344500056, 61284891849, 61224680881, 61163866471, 61102447906, 61040424442,
  60977795299, 60914559660, 60850716670, 60786265433, 60721205009, 60655534412, 60589252607, 60522358505, 60454850959, 60386728762,
  60317990638, 60248635235, 60178661120, 60108066765, 60036850536, 59965010669, 59892548545, 59819465527, 59745762960, 59671442530,
  59596506070, 59520954854, 59444790139, 59368013138, 59290625071, 59212627142, 59134020535, 59054806417, 58974985911, 58894560149,
  58813530243, 58731897289, 58649662364, 58566826500, 58483390686, 58399355945, 58314723336, 58229493793, 58143668202, 58057247543,
  57970232748, 57882624760, 57794424641, 57705633241, 57616251361, 57526279814, 57435719450, 57344571044, 57252835352, 57160513111,
  57067605039, 56974111836, 56880034213, 56785372862, 56690128425, 56594301525, 56497892797, 56400902856, 56303332360, 56205181885,
  56106451894, 56007142893, 55907255368, 55806790329, 55705747769, 55604128145, 55501931895, 55399159438, 55295811170, 55191887468,
  55087388689, 54982315167, 54876667182, 54770445028, 54663648976, 54556279277, 54448336160, 54339819832, 54230730442, 54121068153,
  54010833106, 53900025419, 53788645188, 53676692447, 53564167246, 53451069610, 53337399543, 53223157022, 53108342002, 52992954413,
  52876994160, 52760461082, 52643355035, 52525675848, 52407423325, 52288597244, 52169197355, 52049223893, 51928677488, 51807557713,
  51685864198, 51563596459, 51440753982, 51317336312, 51193342875, 51068773066, 50943626802, 50817903412, 50691602194, 50564722411,
  50437263295, 50309224044, 50180603821, 50051401855, 49921617237, 49791249023, 49660296233, 49528757952, 49396633121, 49263920644,
  49130619491, 48996728484, 48862246735, 48727173090, 48591506238, 48455244822, 48318387440, 48180932642, 48042879051, 47904225118,
  47764969245, 47625109779, 47484645016, 47343573325, 47201892889, 47059601832, 46916698217, 46773180244, 46629045956, 46484293026,
  46338919376, 46192922787, 46046300836, 45899051264, 45751171476, 45602659098, 45453511336, 45303725537, 45153298895, 45002228499,
  44850511362, 44698144374, 44545124294, 44391447789, 44237111409, 44082111582, 43926444616, 43770106655, 43613093840, 43455402013,
  43297026855, 43137963876, 42978208404, 42817755573, 42656600311, 42494737324, 42332161083, 42168865804, 42004845494, 41840093778,
  41674603956, 41508368978, 41341381405, 41173633371, 41005116540, 40835822050, 40665740474, 40494861676, 40323174754, 40150667924,
  39977328361, 39803142014, 39628093321, 39452164861, 39275336828, 39097585393, 38919449593, 38740927724, 38562018054, 38382718843,
  38203089930, 38023158561, 37842830314, 37662103387, 37480971691, 37299437652, 37117499410, 36935155084, 36752402775, 36569236174,
  36385657733, 36201665492, 36017257468, 35832431660, 35647181523, 35461500426, 35275395413, 35088873610, 34901914405, 34714510941,
  34526679764, 34338413983, 34149716136, 33960607914, 33771053541, 33581045873, 33390587402, 33199685555, 33008328127, 32816512688,
  32624236770, 32431497895, 32238293543, 32044626268, 31850493522, 31655887551, 31460805699, 31265250554, 31069219427, 30872720239,
  30675739607, 30478258545, 30280284991, 30081816062, 29882942450, 29683489852, 29483538552, 29283085534, 29082127742, 28880662079,
  28678685403, 28476194529, 28273186228, 28069651321, 27865592393, 27661006071, 27455888936, 27250237516, 27044048288, 26837311487,
  26630029681, 26422199185, 26213816270, 26004877124, 25795371420, 25585301714, 25374664038, 25163454331, 24951668481, 24739302308,
  24526351565, 24312811931, 24098672086, 23883934500, 23668594628, 23452647848, 23236089454, 23018914659, 22801206364, 22583032942,
  22364213048, 22144756290, 21924642382, 21703865818, 21482436379, 21260332971, 21037549794, 20814175958, 20590110264, 20365346524,
  20139878455, 19913699612, 19686803432, 19459183229, 19230849294, 19001777455, 18771960583, 18541391353, 18310080311, 18078001768,
  17845147924, 17611529477, 17377119480, 17141967116, 16906025514, 16669266409, 16431680783, 16193259347, 15953992593, 15713891618,
  15472925497, 15231083936, 14988356381, 14744731936, 14500221898, 14254792237, 14008431081, 13761126225, 13512899393, 13263721416,
  13013526893, 12762356352, 12510183300, 12256970600, 12002744089, 11747443582, 11491104479, 11233652359, 10975108394, 10715443765,
  10454637617, 10192674009, 9929528633, 9665175976, 9399597102, 9132768336, 8864665135, 8595263729, 8324531757, 8052465130,
  7779008460, 7504129857, 7227795697, 6949970174, 6670615016, 6389690358, 6107152552, 5822956070, 5537051460, 5249397150,
  4959921137, 4668561463, 4375250922, 4079915786, 3782475131, 3482840255, 3180912271, 2876585228, 2569727555, 2260197689,
  1947832760, 1632442160, 1313801935, 991638277, 665615825, 335306951, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 926 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 796 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117030477 117937690 1000000 tailC_130_1024 796 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 707808120324 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    707808120324 * 907213 ^ 250 ≤ 19 * 1000000 ^ 250 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 19 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 926, (runPrimalTours 926 130 1024 250 (gsInitList180 926)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 926) (b := 130) (epsP := 1024) (s_sub_b := 796) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117030477) (bp := 117937690) (p := 907213) (q := 1000000)
    (D := 1000000000) (A := 707808120324) (B := 19) (t := 250)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 926 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 757) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 926 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 756) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 926 170 44000 2 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 756) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 926 170 44000 16 c169_out = c170_out := by
  have ha0 : runPrimalTours 926 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 926 170 44000 16 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 926 170 44000 t c169_out) (show (16 : Nat) = 14 + 2 from rfl)).trans
      ((runPrimalTours_add 926 170 44000 14 2 c169_out).trans
        ((congrArg (runPrimalTours 926 170 44000 2) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 926 171 44000 7 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 755) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_all : runPrimalTours 926 172 44000 1 c171_out = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 754) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 926 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 926 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) = 275484706 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 926 W14_D_FIN W14_EPS_172 (runCone 926 w14OuterCone c172_out) = 275484706 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 275484706 D24 (36778520 * 36778520) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 926 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 926 926 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 926 926 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 926, (gsSchedUQ24_180 926 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 926 w14OuterStages = (runPrimalTours 926 172 W14_EPS_172 1 (runPrimalTours 926 171 W14_EPS_172 7 (runPrimalTours 926 170 W14_EPS_172 16 (runPrimalTours 926 169 W14_EPS_172 3 (runPrimalTours 926 130 W14_EPS_PRE 250 (gsInitList180 926)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 926 w14OuterStages = (runPrimalTours 926 172 44000 1 (runPrimalTours 926 171 44000 7 (runPrimalTours 926 170 44000 16 (runPrimalTours 926 169 44000 3 (runPrimalTours 926 130 1024 250 (gsInitList180 926)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 926, (runPrimalTours 926 169 44000 3 (runPrimalTours 926 130 1024 250 (gsInitList180 926))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 926, (runPrimalTours 926 170 44000 16 (runPrimalTours 926 169 44000 3 (runPrimalTours 926 130 1024 250 (gsInitList180 926)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 16 h1 r hr
  have h3 : ∀ r ≤ 926, (runPrimalTours 926 171 44000 7 (runPrimalTours 926 170 44000 16 (runPrimalTours 926 169 44000 3 (runPrimalTours 926 130 1024 250 (gsInitList180 926))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 926 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 926) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 926) (le_refl 926)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 926) (le_refl 926)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 275484706 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 926 W14_D_FIN W14_EPS_172
            (runCone 926 w14OuterCone (gsSchedUQ24_180 926 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 926 W14_D_FIN W14_EPS_172 (runCone 926 w14OuterCone c172_out) := hmono_n
      _ = 275484706 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((275484706 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((36778520 * 36778520 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
