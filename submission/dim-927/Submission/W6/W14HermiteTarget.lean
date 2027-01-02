import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 927` Hermite Multiplier (`gamma = 37109442 / 10000 = 3710.944200`)

Certifies the complete Wave-16 outer schedule (`130x250 -> 169x3 -> 170x16 -> 171x7 -> 172x1` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `275785267` (`gamma_exact = 3710.943504 <= 3710.944200`).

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
def W14_GAMMA_NUM : Nat := 37109442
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
[0, 2338972288, 4672892800, 7001761536, 9325578496, 11644343680, 13958057088, 16266718720, 18570328576, 20868886656,
  23162392960, 25450847488, 27734250240, 30012601216, 32285900416, 34554147840, 36817343488, 39075487360, 41328579456, 43576619776,
  45819608320, 48057545088, 50290430080, 52518263296, 54741044736, 56958774400, 59171452288, 61379078400, 63581652736, 65779175296,
  67971646080, 70159065088, 72341432320, 74518747776, 76691011456, 78858223360, 81020383488, 83177491840, 85329548416, 87476553216,
  89618506240, 91755407488, 93887256960, 96014054656, 98135800576, 100252494720, 102364137088, 104470727680, 106572266496, 108668753536,
  110760188800, 112846572288, 114927904000, 117004183936, 119075412096, 121141588480, 123202713088, 125258785920, 127309806976, 129355776256,
  131396693760, 133432559488, 135463373440, 137489135616, 139509846016, 141525504640, 143536111488, 145541666560, 147542169856, 149537621376,
  151528021120, 153513369088, 155493665280, 157468909696, 159439102336, 161404243200, 163364332288, 165319369600, 167269355136, 169214288896,
  171154170880, 173089001088, 175018779520, 176943506176, 178863181056, 180777804160, 182687375488, 184591895040, 186491362816, 188385778816,
  190275143040, 192159455488, 194038716160, 195912925056, 197782082176, 199646187520, 201505241088, 203359242880, 205208192896, 207052091136,
  208890937600, 210724732288, 212553475200, 214377166336, 216195805696, 218009393280, 219817929088, 221621413120, 223419845376, 225213225856,
  227001554560, 228784831488, 230563056640, 232336230016, 234104351616, 235867421440, 237625439488, 239378405760, 241126320256, 242869182976,
  244606993920, 246339753088, 248067460480, 249790116096, 251507719936, 253220272000, 254927772288, 256630220800, 258327617536, 260019962496,
  261707255680, 263389497088, 265066686720, 266738824576, 268405910656, 270067944960, 271724927488, 273376858240, 275023737216, 276665564416,
  278302339840, 279934063488, 281560735360, 283182355456, 284798923776, 286410440320, 288016905088, 289618318080, 291214679296, 292805988736,
  294392246400, 295973452288, 297549606400, 299120708736, 300686759296, 302247758080, 303803705088, 305354600320, 306900443776, 308441235456,
  309976975360, 311507663488, 313033299840, 314553884416, 316069417216, 317579898240, 319085327488, 320585704960, 322081030656, 323571304576,
  325056526720, 326536697088, 328011815680, 329481882496, 330946897536, 332406860800, 333861772288, 335311632000, 336756439936, 338196196096,
  339630900480, 341060553088, 342485153920, 343904702976, 345319200256, 346728645760, 348133039488, 349532381440, 350926671616, 352315910016,
  353700096640, 355079231488, 356453314560, 357822345856, 359186325376, 360545253120, 361899129088, 363247953280, 364591725696, 365930446336,
  367264115200, 368592732288, 369916297600, 371234811136, 372548272896, 373856682880, 375160041088, 376458347520, 377751602176, 379039805056,
  380322956160, 381601055488, 382874103040, 384142098816, 385405042816, 386662935040, 387915775488, 389163564160, 390406301056, 391643986176,
  392876619520, 394104201088, 395326730880, 396544208896, 397756635136, 398964009600, 400166332288, 401363603200, 402555822336, 403742989696,
  404925105280, 406102169088, 407274181120, 408441141376, 409603049856, 410759906560, 411911711488, 413058464640, 414200166016, 415336815616,
  416468413440, 417594959488, 418716453760, 419832896256, 420944286976, 422050625920, 423151913088, 424248148480, 425339332096, 426425463936,
  427506544000, 428582572288, 429653548800, 430719473536, 431780346496, 432836167680, 433886937088, 434932654720, 435973320576, 437008934656,
  438039496960, 439065007488, 440085466240, 441100873216, 442111228416, 443116531840, 444116783488, 445111983360, 446102131456, 447087227776,
  448067272320, 449042265088, 450012206080, 450977095296, 451936932736, 452891718400, 453841452288, 454786134400, 455725764736, 456660343296,
  457589870080, 458514345088, 459433768320, 460348139776, 461257459456, 462161727360, 463060943488, 463955107840, 464844220416, 465728281216,
  466607290240, 467481247488, 468350152960, 469214006656, 470072808576, 470926558720, 471775257088, 472618903680, 473457498496, 474291041536,
  475119532800, 475942972288, 476761360000, 477574695936, 478382980096, 479186212480, 479984393088, 480777521920, 481565598976, 482348624256,
  483126597760, 483899519488, 484667389440, 485430207616, 486187974016, 486940688640, 487688351488, 488430962560, 489168521856, 489901029376,
  490628485120, 491350889088, 492068241280, 492780541696, 493487790336, 494189987200, 494887132288, 495579225600, 496266267136, 496948256896,
  497625194880, 498297081088, 498963915520, 499625698176, 500282429056, 500934108160, 501580735488, 502222311040, 502858834816, 503490306816,
  504116727040, 504738095488, 505354412160, 505965677056, 506571890176, 507173051520, 507769161088, 508360218880, 508946224896, 509527179136,
  510103081600, 510673932288, 511239731200, 511800478336, 512356173696, 512906817280, 513452409088, 513992949120, 514528437376, 515058873856,
  515584258560, 516104591488, 516619872640, 517130102016, 517635279616, 518135405440, 518630479488, 519120501760, 519605472256, 520085390976,
  520560257920, 521030073088, 521494836480, 521954548096, 522409207936, 522858816000, 523303372288, 523742876800, 524177329536, 524606730496,
  525031079680, 525450377088, 525864622720, 526273816576, 526677958656, 527077048960, 527471087488, 527860074240, 528244009216, 528622892416,
  528996723840, 529365503488, 529729231360, 530087907456, 530441531776, 530790104320, 531133625088, 531472094080, 531805511296, 532133876736,
  532457190400, 532775452288, 533088662400, 533396820736, 533699927296, 533997982080, 534290985088, 534578936320, 534861835776, 535139683456,
  535412479360, 535680223488, 535942915840, 536200556416, 536453145216, 536700682240, 536943167488, 537180600960, 537412982656, 537640312576,
  537862590720, 538079817088, 538291991680, 538499114496, 538701185536, 538898204800, 539090172288, 539277088000, 539458951936, 539635764096,
  539807524480, 539974233088, 540135889920, 540292494976, 540444048256, 540590549760, 540731999488, 540868397440, 540999743616, 541126038016,
  541247280640, 541363471488, 541474610560, 541580697856, 541681733376, 541777717120, 541868649088, 541954529280, 542035357696, 542111134336,
  542181859200, 542247532288, 542308153600, 542363723136, 542414240896, 542459706880, 542500121088, 542535483520, 542565794176, 542591053056,
  542611260160, 542626415488, 542636519040, 542641570816, 542641570816, 542636519040, 542626415488, 542611260160, 542591053056, 542565794176,
  542535483520, 542500121088, 542459706880, 542414240896, 542363723136, 542308153600, 542247532288, 542181859200, 542111134336, 542035357696,
  541954529280, 541868649088, 541777717120, 541681733376, 541580697856, 541474610560, 541363471488, 541247280640, 541126038016, 540999743616,
  540868397440, 540731999488, 540590549760, 540444048256, 540292494976, 540135889920, 539974233088, 539807524480, 539635764096, 539458951936,
  539277088000, 539090172288, 538898204800, 538701185536, 538499114496, 538291991680, 538079817088, 537862590720, 537640312576, 537412982656,
  537180600960, 536943167488, 536700682240, 536453145216, 536200556416, 535942915840, 535680223488, 535412479360, 535139683456, 534861835776,
  534578936320, 534290985088, 533997982080, 533699927296, 533396820736, 533088662400, 532775452288, 532457190400, 532133876736, 531805511296,
  531472094080, 531133625088, 530790104320, 530441531776, 530087907456, 529729231360, 529365503488, 528996723840, 528622892416, 528244009216,
  527860074240, 527471087488, 527077048960, 526677958656, 526273816576, 525864622720, 525450377088, 525031079680, 524606730496, 524177329536,
  523742876800, 523303372288, 522858816000, 522409207936, 521954548096, 521494836480, 521030073088, 520560257920, 520085390976, 519605472256,
  519120501760, 518630479488, 518135405440, 517635279616, 517130102016, 516619872640, 516104591488, 515584258560, 515058873856, 514528437376,
  513992949120, 513452409088, 512906817280, 512356173696, 511800478336, 511239731200, 510673932288, 510103081600, 509527179136, 508946224896,
  508360218880, 507769161088, 507173051520, 506571890176, 505965677056, 505354412160, 504738095488, 504116727040, 503490306816, 502858834816,
  502222311040, 501580735488, 500934108160, 500282429056, 499625698176, 498963915520, 498297081088, 497625194880, 496948256896, 496266267136,
  495579225600, 494887132288, 494189987200, 493487790336, 492780541696, 492068241280, 491350889088, 490628485120, 489901029376, 489168521856,
  488430962560, 487688351488, 486940688640, 486187974016, 485430207616, 484667389440, 483899519488, 483126597760, 482348624256, 481565598976,
  480777521920, 479984393088, 479186212480, 478382980096, 477574695936, 476761360000, 475942972288, 475119532800, 474291041536, 473457498496,
  472618903680, 471775257088, 470926558720, 470072808576, 469214006656, 468350152960, 467481247488, 466607290240, 465728281216, 464844220416,
  463955107840, 463060943488, 462161727360, 461257459456, 460348139776, 459433768320, 458514345088, 457589870080, 456660343296, 455725764736,
  454786134400, 453841452288, 452891718400, 451936932736, 450977095296, 450012206080, 449042265088, 448067272320, 447087227776, 446102131456,
  445111983360, 444116783488, 443116531840, 442111228416, 441100873216, 440085466240, 439065007488, 438039496960, 437008934656, 435973320576,
  434932654720, 433886937088, 432836167680, 431780346496, 430719473536, 429653548800, 428582572288, 427506544000, 426425463936, 425339332096,
  424248148480, 423151913088, 422050625920, 420944286976, 419832896256, 418716453760, 417594959488, 416468413440, 415336815616, 414200166016,
  413058464640, 411911711488, 410759906560, 409603049856, 408441141376, 407274181120, 406102169088, 404925105280, 403742989696, 402555822336,
  401363603200, 400166332288, 398964009600, 397756635136, 396544208896, 395326730880, 394104201088, 392876619520, 391643986176, 390406301056,
  389163564160, 387915775488, 386662935040, 385405042816, 384142098816, 382874103040, 381601055488, 380322956160, 379039805056, 377751602176,
  376458347520, 375160041088, 373856682880, 372548272896, 371234811136, 369916297600, 368592732288, 367264115200, 365930446336, 364591725696,
  363247953280, 361899129088, 360545253120, 359186325376, 357822345856, 356453314560, 355079231488, 353700096640, 352315910016, 350926671616,
  349532381440, 348133039488, 346728645760, 345319200256, 343904702976, 342485153920, 341060553088, 339630900480, 338196196096, 336756439936,
  335311632000, 333861772288, 332406860800, 330946897536, 329481882496, 328011815680, 326536697088, 325056526720, 323571304576, 322081030656,
  320585704960, 319085327488, 317579898240, 316069417216, 314553884416, 313033299840, 311507663488, 309976975360, 308441235456, 306900443776,
  305354600320, 303803705088, 302247758080, 300686759296, 299120708736, 297549606400, 295973452288, 294392246400, 292805988736, 291214679296,
  289618318080, 288016905088, 286410440320, 284798923776, 283182355456, 281560735360, 279934063488, 278302339840, 276665564416, 275023737216,
  273376858240, 271724927488, 270067944960, 268405910656, 266738824576, 265066686720, 263389497088, 261707255680, 260019962496, 258327617536,
  256630220800, 254927772288, 253220272000, 251507719936, 249790116096, 248067460480, 246339753088, 244606993920, 242869182976, 241126320256,
  239378405760, 237625439488, 235867421440, 234104351616, 232336230016, 230563056640, 228784831488, 227001554560, 225213225856, 223419845376,
  221621413120, 219817929088, 218009393280, 216195805696, 214377166336, 212553475200, 210724732288, 208890937600, 207052091136, 205208192896,
  203359242880, 201505241088, 199646187520, 197782082176, 195912925056, 194038716160, 192159455488, 190275143040, 188385778816, 186491362816,
  184591895040, 182687375488, 180777804160, 178863181056, 176943506176, 175018779520, 173089001088, 171154170880, 169214288896, 167269355136,
  165319369600, 163364332288, 161404243200, 159439102336, 157468909696, 155493665280, 153513369088, 151528021120, 149537621376, 147542169856,
  145541666560, 143536111488, 141525504640, 139509846016, 137489135616, 135463373440, 133432559488, 131396693760, 129355776256, 127309806976,
  125258785920, 123202713088, 121141588480, 119075412096, 117004183936, 114927904000, 112846572288, 110760188800, 108668753536, 106572266496,
  104470727680, 102364137088, 100252494720, 98135800576, 96014054656, 93887256960, 91755407488, 89618506240, 87476553216, 85329548416,
  83177491840, 81020383488, 78858223360, 76691011456, 74518747776, 72341432320, 70159065088, 67971646080, 65779175296, 63581652736,
  61379078400, 59171452288, 56958774400, 54741044736, 52518263296, 50290430080, 48057545088, 45819608320, 43576619776, 41328579456,
  39075487360, 36817343488, 34554147840, 32285900416, 30012601216, 27734250240, 25450847488, 23162392960, 20868886656, 18570328576,
  16266718720, 13958057088, 11644343680, 9325578496, 7001761536, 4672892800, 2338972288, 0]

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
[0, 333746344, 666773183, 999080516, 1330668344, 1661536667, 1991685484, 2321114796, 2649824602, 2977814903,
  3305085698, 3631636988, 3957468772, 4282581051, 4606973824, 4930647092, 5253600854, 5575835111, 5897349862, 6218145108,
  6538220848, 6857577083, 7176213812, 7494131036, 7811328754, 8127806967, 8443565675, 8758604877, 9072924574, 9386524765,
  9699405451, 10011566632, 10323008307, 10633730477, 10943733142, 11253016302, 11561579956, 11869424105, 12176548749, 12482953888,
  12788639522, 13093605651, 13397852275, 13701379394, 14004187008, 14306275117, 14607643722, 14908292822, 15208222417, 15507432508,
  15805923094, 16103694175, 16400745752, 16697077824, 16992690392, 17287583455, 17581757014, 17875211069, 18167945619, 18459960665,
  18751256207, 19041832245, 19331688779, 19620825808, 19909243333, 20196941354, 20483919871, 20770178884, 21055718393, 21340538398,
  21624638899, 21908019896, 22190681389, 22472623378, 22753845862, 23034348842, 23314132318, 23593196290, 23871540758, 24149165722,
  24426071181, 24702257136, 24977723587, 25252470533, 25526497975, 25799805913, 26072394346, 26344263274, 26615412698, 26885842617,
  27155553031, 27424543940, 27692815344, 27960367243, 28227199637, 28493312526, 28758705910, 29023379788, 29287334161, 29550569028,
  29813084390, 30074880246, 30335956596, 30596313440, 30855950778, 31114868610, 31373066936, 31630545755, 31887305068, 32143344874,
  32398665174, 32653265967, 32907147253, 33160309032, 33412751304, 33664474069, 33915477327, 34165761078, 34415325322, 34664170058,
  34912295287, 35159701009, 35406387223, 35652353930, 35897601129, 36142128821, 36385937005, 36629025682, 36871394851, 37113044513,
  37353974667, 37594185314, 37833676453, 38072448085, 38310500210, 38547832827, 38784445937, 39020339540, 39255513636, 39489968226,
  39723703309, 39956718886, 40189014956, 40420591520, 40651448578, 40881586130, 41111004177, 41339702718, 41567681754, 41794941285,
  42021481311, 42247301833, 42472402850, 42696784363, 42920446373, 43143388879, 43365611882, 43587115382, 43807899379, 44027963874,
  44247308867, 44465934358, 44683840347, 44901026835, 45117493821, 45333241306, 45548269291, 45762577775, 45976166759, 46189036243,
  46401186227, 46612616711, 46823327696, 47033319181, 47242591167, 47451143654, 47658976641, 47866090129, 48072484118, 48278158608,
  48483113599, 48687349091, 48890865084, 49093661578, 49295738572, 49497096067, 49697734062, 49897652557, 50096851552, 50295331047,
  50493091042, 50690131536, 50886452529, 51082054021, 51276936011, 51471098499, 51664541485, 51857264968, 52049268948, 52240553424,
  52431118396, 52620963863, 52810089825, 52998496282, 53186183233, 53373150677, 53559398614, 53744927043, 53929735964, 54113825377,
  54297195280, 54479845673, 54661776556, 54842987928, 55023479789, 55203252138, 55382304974, 55560638297, 55738252106, 55915146401,
  56091321182, 56266776447, 56441512197, 56615528431, 56788825149, 56961402350, 57133260034, 57304398200, 57474816848, 57644515978,
  57813495590, 57981755684, 58149296259, 58316117315, 58482218853, 58647600872, 58812263372, 58976206353, 59139429816, 59301933760,
  59463718186, 59624783094, 59785128484, 59944754357, 60103660713, 60261847552, 60419314875, 60576062683, 60732090976, 60887399755,
  61041989021, 61195858775, 61349009017, 61501439748, 61653150970, 61804142683, 61954414889, 62103967588, 62252800782, 62400914472,
  62548308659, 62694983345, 62840938531, 62986174218, 63130690408, 63274487102, 63417564302, 63559922009, 63701560225, 63842478951,
  63982678189, 64122157941, 64260918208, 64398958991, 64536280292, 64672882113, 64808764455, 64943927319, 65078370707, 65212094620,
  65345099059, 65477384025, 65608949520, 65739795544, 65869922098, 65999329183, 66128016799, 66255984946, 66383233625, 66509762836,
  66635572579, 66760662853, 66885033658, 67008684993, 67131616858, 67253829252, 67375322173, 67496095620, 67616149592, 67735484087,
  67854099104, 67971994641, 68089170695, 68205627265, 68321364348, 68436381941, 68550680043, 68664258650, 68777117760, 68889257370,
  69000677477, 69111378077, 69221359168, 69330620747, 69439162810, 69546985355, 69654088378, 69760471875, 69866135844, 69971080281,
  70075305183, 70178810546, 70281596367, 70383662644, 70485009373, 70585636551, 70685544175, 70784732242, 70883200749, 70980949694,
  71077979074, 71174288887, 71269879130, 71364749801, 71458900899, 71552332421, 71645044366, 71737036733, 71828309520, 71918862726,
  72008696351, 72097810394, 72186204854, 72273879732, 72360835028, 72447070742, 72532586874, 72617383426, 72701460399, 72784817794,
  72867455613, 72949373858, 73030572531, 73111051635, 73190811173, 73269851147, 73348171561, 73425772419, 73502653725, 73578815483,
  73654257697, 73728980372, 73802983514, 73876267127, 73948831217, 74020675790, 74091800852, 74162206409, 74231892468, 74300859035,
  74369106118, 74436633723, 74503441858, 74569530530, 74634899747, 74699549516, 74763479845, 74826690742, 74889182216, 74950954274,
  75012006924, 75072340174, 75131954033, 75190848508, 75249023608, 75306479340, 75363215712, 75419232732, 75474530407, 75529108744,
  75582967750, 75636107432, 75688527796, 75740228847, 75791210591, 75841473033, 75891016178, 75939840029, 75987944589, 76035329861,
  76081995846, 76127942545, 76173169958, 76217678084, 76261466921, 76304536466, 76346886715, 76388517661, 76429429298, 76469621617,
  76509094607, 76547848257, 76585882553, 76623197479, 76659793020, 76695669158, 76730825874, 76765263149, 76798980962, 76831979293,
  76864258120, 76895817421, 76926657174, 76956777357, 76986177947, 77014858922, 77042820259, 77070061937, 77096583933, 77122386226,
  77147468794, 77171831617, 77195474675, 77218397949, 77240601420, 77262085071, 77282848884, 77302892843, 77322216934, 77340821142,
  77358705454, 77375869859, 77392314346, 77408038905, 77423043528, 77437328208, 77450892939, 77463737717, 77475862539, 77487267403,
  77497952308, 77507917256, 77517162250, 77525687293, 77533492391, 77540577551, 77546942782, 77552588094, 77557513499, 77561719010,
  77565204641, 77567970409, 77570016331, 77571342427, 77571948717, 77571835223, 77571001968, 77569448976, 77567176274, 77564183888,
  77560471847, 77556040180, 77550888918, 77545018092, 77538427735, 77531117881, 77523088564, 77514339819, 77504871683, 77494684192,
  77483777384, 77472151296, 77459805968, 77446741438, 77432957746, 77418454932, 77403233035, 77387292095, 77370632152, 77353253246,
  77335155417, 77316338704, 77296803146, 77276548781, 77255575647, 77233883781, 77211473219, 77188343997, 77164496149, 77139929707,
  77114644703, 77088641168, 77061919129, 77034478613, 77006319644, 76977442245, 76947846436, 76917532235, 76886499657, 76854748714,
  76822279415, 76789091766, 76755185770, 76720561426, 76685218729, 76649157670, 76612378235, 76574880407, 76536664163, 76497729476,
  76458076312, 76417704632, 76376614392, 76334805541, 76292278020, 76249031765, 76205066704, 76160382757, 76114979836, 76068857843,
  76022016673, 75974456209, 75926176325, 75877176884, 75827457736, 75777018721, 75725859664, 75673980376, 75621380654, 75568060276,
  75514019005, 75459256620, 75403772920, 75347567719, 75290640850, 75232992159, 75174621511, 75115528789, 75055713888, 74995176717,
  74933917200, 74871935274, 74809230892, 74745804018, 74681654629, 74616782716, 74551188281, 74484871338, 74417831911, 74350070037,
  74281585762, 74212379143, 74142450247, 74071799149, 74000425934, 73928330696, 73855513537, 73781974567, 73707713904, 73632731672,
  73557028003, 73480603035, 73403456913, 73325589787, 73247001814, 73167693154, 73087663973, 73006914441, 72925444732, 72843255025,
  72760345500, 72676716348, 72592367770, 72507299970, 72421513153, 72335007524, 72247783289, 72159840654, 72071179825, 71981801008,
  71891704412, 71800890245, 71709358712, 71617110018, 71524144363, 71430461945, 71336062958, 71240947594, 71145116041, 71048568481,
  70951305092, 70853326048, 70754631517, 70655221660, 70555096635, 70454256591, 70352701674, 70250432023, 70147447770, 70043749036,
  69939335935, 69834208572, 69728367041, 69621811428, 69514541807, 69406558241, 69297860781, 69188449467, 69078324327, 68967485375,
  68855932612, 68743666026, 68630685591, 68516991265, 68402582989, 68287460690, 68171624276, 68055073638, 67937808649, 67819829163,
  67701135015, 67581726018, 67461601965, 67340762627, 67219207752, 67096937065, 66973950266, 66850247030, 66725827004, 66600689808,
  66474835034, 66348262245, 66220970972, 66092960716, 65964230942, 65834781081, 65704610527, 65573718635, 65442104721, 65309768057,
  65176707873, 65042923351, 64908413627, 64773177783, 64637214848, 64500523794, 64363103531, 64224952906, 64086070696, 63946455606,
  63806106261, 63665021201, 63523198876, 63380637634, 63237335714, 63093291235, 62948502179, 62802966378, 62656681487, 62509644951,
  62361858894, 62213325483, 62064046766, 61914024629, 61763261005, 61611757791, 61459517565, 61306541545, 61152831558, 60998389393,
  60843216802, 60687315500, 60530687164, 60373333434, 60215255913, 60056456121, 59896935586, 59736695798, 59575738209, 59414064234,
  59251675250, 59088572548, 58924757428, 58760231154, 58594994949, 58429049999, 58262397401, 58095038263, 57926973654, 57758204604,
  57588732104, 57418557103, 57247680513, 57076103204, 56903825952, 56730849547, 56557174738, 56382802232, 56207732695, 56031966750,
  55855505655, 55678351183, 55500503698, 55321963637, 55142731275, 54962806845, 54782190652, 54600882837, 54418883495, 54236193406,
  54052812566, 53868740923, 53683978378, 53498524781, 53312379935, 53125543593, 52938015588, 52749795568, 52560883131, 52371277820,
  52180979263, 51989986895, 51798300093, 51605918322, 51412840845, 51219067308, 51024596999, 50829428995, 50633562311, 50436995897,
  50239728639, 50041759516, 49843087279, 49643710608, 49443628112, 49242838327, 49041339888, 48839131179, 48636210504, 48432576088,
  48228226335, 48023159438, 47817373102, 47610865360, 47403634056, 47195676767, 46986991287, 46777574963, 46567425436, 46356539793,
  46144915306, 45932549046, 45719437948, 45505578846, 45290968414, 45075603153, 44859479448, 44642593529, 44424941466, 44206519177,
  43987322364, 43767346730, 43546587585, 43325040031, 43102698949, 42879558985, 42655614532, 42430859721, 42205288392, 41978894083,
  41751670003, 41523609094, 41294703800, 41064946147, 40834327706, 40602839549, 40370472195, 40137215557, 39903058865, 39667990622,
  39431998410, 39195068823, 38957187310, 38718337974, 38478503329, 38237663934, 37995797945, 37752880451, 37508881756, 37264407412,
  37019465343, 36774042168, 36528118904, 36281703492, 36034793051, 35787478277, 35539584870, 35291193115, 35042300001, 34792902474,
  34542997440, 34292581760, 34041652253, 33790205692, 33538232902, 33285736471, 33032713031, 32779159164, 32525071403, 32270446229,
  32015273879, 31759556926, 31503291689, 31246474442, 30989101377, 30731162172, 30472659386, 30213589055, 29953947123, 29693729482,
  29432931957, 29171550304, 28909580208, 28647010354, 28383843215, 28120074253, 27855698849, 27590712304, 27325109835, 27058974349,
  26792374225, 26525128123, 26257245656, 25988706545, 25719505290, 25449651678, 25179124621, 24907918325, 24636121907, 24363634175,
  24090448948, 23816559950, 23541960744, 23266644774, 22990605362, 22713852806, 22436362944, 22158128654, 21879142619, 21599415395,
  21318921302, 21037652549, 20755619845, 20472796252, 20189230963, 19904877119, 19619706464, 19333709993, 19046878429, 18759202275,
  18470692640, 18181318614, 17891069916, 17599936004, 17307905999, 17014991211, 16721157627, 16426393391, 16130686314, 15834058138,
  15536479712, 15237885654, 14938316513, 14637745815, 14336136446, 14033514265, 13729819112, 13425086412, 13119241768, 12812306382,
  12504251462, 12195056185, 11884704642, 11573172559, 11260434458, 10946471443, 10631259879, 10314775266, 9996993880, 9677883411,
  9357439821, 9035607780, 8712355459, 8387649300, 8061453569, 7733730071, 7404439026, 7073536880, 6740978206, 6406713667,
  6070701815, 5732870788, 5393158786, 5051498781, 4707817252, 4362033509, 4014059126, 3663795542, 3311137197, 2955952996,
  2598101975, 2237422030, 1873723577, 1506784094, 1136331921, 762035279, 383473702, 0]

private def eVec130 : List Nat :=
[0, 4224537, 8444790, 12660714, 16872264, 21079394, 25282060, 29480217, 33673821, 37862827,
  42047190, 46226867, 50401812, 54571982, 58737333, 62897820, 67053401, 71204030, 75349665, 79490262,
  83625777, 87756167, 91881389, 96001400, 100116157, 104225617, 108329736, 112428473, 116521784, 120609628,
  124691961, 128768742, 132839928, 136905477, 140965347, 145019497, 149067884, 153110468, 157147205, 161178056,
  165202979, 169221932, 173234874, 177241765, 181242564, 185237229, 189225721, 193207998, 197184021, 201153748,
  205117141, 209074158, 213024760, 216968906, 220906558, 224837676, 228762219, 232680149, 236591427, 240496013,
  244393868, 248284954, 252169232, 256046662, 259917206, 263780827, 267637485, 271487143, 275329762, 279165304,
  282993732, 286815008, 290629094, 294435953, 298235548, 302027841, 305812794, 309590373, 313360538, 317123254,
  320878484, 324626192, 328366341, 332098894, 335823817, 339541072, 343250625, 346952438, 350646478, 354332707,
  358011092, 361681596, 365344185, 368998823, 372645476, 376284109, 379914687, 383537177, 387151543, 390757752,
  394355769, 397945561, 401527093, 405100333, 408665245, 412221799, 415769958, 419309692, 422840966, 426363748,
  429878005, 433383704, 436880814, 440369301, 443849133, 447320279, 450782706, 454236382, 457681276, 461117357,
  464544593, 467962952, 471372403, 474772916, 478164460, 481547004, 484920517, 488284968, 491640328, 494986567,
  498323654, 501651559, 504970252, 508279705, 511579887, 514870769, 518152322, 521424517, 524687325, 527940717,
  531184664, 534419138, 537644110, 540859553, 544065437, 547261736, 550448421, 553625465, 556792840, 559950518,
  563098473, 566236678, 569365104, 572483726, 575592517, 578691450, 581780499, 584859638, 587928839, 590988079,
  594037330, 597076566, 600105763, 603124895, 606133937, 609132863, 612121649, 615100269, 618068700, 621026915,
  623974892, 626912606, 629840032, 632757147, 635663927, 638560348, 641446386, 644322019, 647187223, 650041974,
  652886251, 655720029, 658543287, 661356002, 664158152, 666949714, 669730665, 672500986, 675260652, 678009644,
  680747939, 683475516, 686192353, 688898430, 691593727, 694278221, 696951892, 699614721, 702266686, 704907768,
  707537946, 710157200, 712765512, 715362860, 717949227, 720524592, 723088936, 725642241, 728184487, 730715656,
  733235730, 735744689, 738242516, 740729192, 743204700, 745669022, 748122140, 750564037, 752994695, 755414097,
  757822226, 760219066, 762604598, 764978808, 767341677, 769693191, 772033332, 774362086, 776679435, 778985365,
  781279859, 783562902, 785834480, 788094576, 790343177, 792580266, 794805830, 797019854, 799222324, 801413225,
  803592543, 805760265, 807916377, 810060864, 812193714, 814314914, 816424449, 818522308, 820608477, 822682943,
  824745694, 826796718, 828836003, 830863535, 832879304, 834883297, 836875503, 838855910, 840824507, 842781283,
  844726227, 846659327, 848580573, 850489954, 852387461, 854273082, 856146807, 858008627, 859858531, 861696510,
  863522555, 865336655, 867138802, 868928986, 870707199, 872473431, 874227674, 875969920, 877700160, 879418386,
  881124589, 882818763, 884500898, 886170988, 887829025, 889475002, 891108910, 892730745, 894340497, 895938162,
  897523731, 899097199, 900658560, 902207807, 903744934, 905269935, 906782805, 908283538, 909772128, 911248571,
  912712861, 914164993, 915604963, 917032765, 918448396, 919851850, 921243123, 922622212, 923989113, 925343821,
  926686333, 928016645, 929334755, 930640658, 931934352, 933215834, 934485101, 935742150, 936986980, 938219586,
  939439969, 940648124, 941844051, 943027747, 944199212, 945358443, 946505439, 947640199, 948762723, 949873008,
  950971055, 952056862, 953130430, 954191758, 955240846, 956277693, 957302301, 958314668, 959314797, 960302686,
  961278338, 962241752, 963192930, 964131873, 965058582, 965973058, 966875304, 967765321, 968643110, 969508674,
  970362015, 971203135, 972032036, 972848722, 973653195, 974445457, 975225512, 975993362, 976749012, 977492464,
  978223723, 978942791, 979649672, 980344371, 981026892, 981697239, 982355416, 983001427, 983635279, 984256974,
  984866519, 985463918, 986049177, 986622300, 987183294, 987732164, 988268916, 988793555, 989306088, 989806521,
  990294861, 990771112, 991235283, 991687380, 992127410, 992555379, 992971295, 993375165, 993766996, 994146797,
  994514574, 994870335, 995214088, 995545841, 995865603, 996173381, 996469185, 996753021, 997024900, 997284830,
  997532820, 997768879, 997993015, 998205239, 998405560, 998593987, 998770530, 998935199, 999088003, 999228953,
  999358058, 999475330, 999580778, 999674413, 999756246, 999826286, 999884546, 999931036, 999965768, 999988752,
  1000000000, 999999523, 999987334, 999963443, 999927864, 999880607, 999821684, 999751109, 999668894, 999575051,
  999469593, 999352532, 999223882, 999083655, 998931865, 998768525, 998593649, 998407250, 998209341, 997999937,
  997779052, 997546700, 997302894, 997047649, 996780981, 996502902, 996213429, 995912575, 995600356, 995276788,
  994941884, 994595661, 994238134, 993869319, 993489231, 993097886, 992695300, 992281490, 991856471, 991420260,
  990972874, 990514328, 990044640, 989563827, 989071905, 988568891, 988054803, 987529658, 986993474, 986446267,
  985888055, 985318857, 984738691, 984147573, 983545522, 982932557, 982308695, 981673956, 981028357, 980371918,
  979704657, 979026592, 978337744, 977638130, 976927770, 976206684, 975474890, 974732409, 973979259, 973215461,
  972441034, 971655997, 970860372, 970054178, 969237435, 968410163, 967572383, 966724115, 965865380, 964996198,
  964116590, 963226577, 962326179, 961415418, 960494315, 959562890, 958621165, 957669162, 956706901, 955734404,
  954751693, 953758788, 952755713, 951742488, 950719136, 949685678, 948642136, 947588533, 946524890, 945451230,
  944367575, 943273948, 942170370, 941056864, 939933453, 938800160, 937657006, 936504015, 935341210, 934168613,
  932986247, 931794136, 930592302, 929380768, 928159557, 926928694, 925688200, 924438100, 923178416, 921909172,
  920630392, 919342099, 918044316, 916737069, 915420381, 914094277, 912758781, 911413918, 910059713, 908696192,
  907323379, 905941300, 904549981, 903149447, 901739725, 900320840, 898892818, 897455687, 896009472, 894554200,
  893089898, 891616593, 890134312, 888643081, 887142928, 885633881, 884115967, 882589213, 881053648, 879509298,
  877956191, 876394357, 874823822, 873244614, 871656763, 870060296, 868455241, 866841628, 865219483, 863588837,
  861949718, 860302153, 858646173, 856981806, 855309081, 853628026, 851938670, 850241044, 848535175, 846821093,
  845098826, 843368405, 841629858, 839883215, 838128504, 836365756, 834594999, 832816263, 831029577, 829234970,
  827432473, 825622114, 823803923, 821977929, 820144162, 818302651, 816453426, 814596516, 812731951, 810859760,
  808979973, 807092619, 805197727, 803295328, 801385451, 799468124, 797543378, 795611242, 793671745, 791724917,
  789770788, 787809386, 785840740, 783864882, 781881838, 779891640, 777894315, 775889894, 773878405, 771859879,
  769834343, 767801827, 765762360, 763715971, 761662689, 759602543, 757535562, 755461776, 753381212, 751293899,
  749199867, 747099144, 744991759, 742877740, 740757116, 738629916, 736496168, 734355900, 732209141, 730055919,
  727896263, 725730201, 723557761, 721378970, 719193858, 717002452, 714804781, 712600871, 710390751, 708174449,
  705951993, 703723409, 701488726, 699247972, 697001173, 694748357, 692489552, 690224785, 687954083, 685677472,
  683395000, 681106710, 678812648, 676512857, 674207383, 671896268, 669579556, 667257290, 664929513, 662596268,
  660257595, 657913538, 655564137, 653209434, 650849469, 648484282, 646113915, 643738407, 641357797, 638972124,
  636581428, 634185748, 631785121, 629379585, 626969179, 624553940, 622133904, 619709110, 617279593, 614845390,
  612406537, 609963069, 607515023, 605062433, 602605334, 600143761, 597677749, 595207331, 592732542, 590253414,
  587769983, 585282279, 582790338, 580294190, 577793868, 575289405, 572780833, 570268182, 567751485, 565230772,
  562706074, 560177423, 557644848, 555108379, 552568047, 550023881, 547475911, 544924166, 542368675, 539809467,
  537246570, 534680013, 532109825, 529536032, 526958662, 524377744, 521793304, 519205370, 516613969, 514019126,
  511420869, 508819224, 506214216, 503605873, 500994219, 498379279, 495761080, 493139646, 490515003, 487887174,
  485256184, 482622058, 479984820, 477344493, 474701102, 472054670, 469405220, 466752776, 464097360, 461438996,
  458777706, 456113513, 453446439, 450776507, 448103737, 445428152, 442749774, 440068624, 437384724, 434698094,
  432008756, 429316730, 426622038, 423924699, 421224734, 418522163, 415817007, 413109284, 410399016, 407686221,
  404970919, 402253129, 399532870, 396810162, 394085023, 391357471, 388627526, 385895206, 383160529, 380423513,
  377684177, 374942537, 372198612, 369452420, 366703977, 363953302, 361200410, 358445321, 355688050, 352930779,
  350173508, 347416237, 344658966, 341901695, 339144424, 336387153, 333629882, 330872611, 328115340, 325358069,
  322600798, 319843527, 317086256, 314328985, 311571714, 308814443, 306057172, 303299901, 300542630, 297785359,
  295028088, 292270817, 289513546, 286756275, 283999004, 281241733, 278484462, 275727191, 272969920, 270212649,
  267455378, 264698107, 261940836, 259183565, 256426294, 253669023, 250911752, 248154480, 245397208, 242639936,
  239882664, 237125392, 234368120, 231610848, 228853576, 226096304, 223339032, 220581760, 217824488, 215067216,
  212309944, 209552672, 206795400, 204038128, 201280856, 198523584, 195766312, 193009040, 190251768, 187494496,
  184737224, 181979952, 179222680, 176465408, 173708136, 170950864, 168193592, 165436320, 162679048, 159921776,
  157164504, 154407232, 151649960, 148892688, 146135416, 143378144, 140620872, 137863600, 135106328, 132349056,
  129591784, 126834512, 124077240, 121319968, 118562696, 115805424, 113048152, 110290880, 107533608, 104776336,
  102019064, 99261792, 96504520, 93747248, 90989976, 88232704, 85475432, 82718160, 79960888, 77203616,
  74446344, 71689072, 68931800, 66174528, 63417256, 60659984, 57902712, 55145440, 52388168, 49630896,
  46873624, 44116352, 41359080, 38601808, 35844536, 33087264, 30329992, 27572720, 24815448, 22058176,
  19300904, 16543632, 13786360, 11029088, 8271816, 5514544, 2757272, 0]

private def u130 : List Nat :=
[0, 333746345, 666773184, 999080517, 1330668345, 1661536668, 1991685485, 2321114797, 2649824603, 2977814904,
  3305085699, 3631636989, 3957468774, 4282581053, 4606973826, 4930647094, 5253600856, 5575835113, 5897349864, 6218145110,
  6538220850, 6857577085, 7176213814, 7494131039, 7811328757, 8127806970, 8443565678, 8758604880, 9072924577, 9386524768,
  9699405454, 10011566635, 10323008310, 10633730480, 10943733145, 11253016306, 11561579960, 11869424109, 12176548753, 12482953892,
  12788639526, 13093605655, 13397852279, 13701379398, 14004187012, 14306275121, 14607643726, 14908292827, 15208222422, 15507432513,
  15805923099, 16103694180, 16400745757, 16697077829, 16992690397, 17287583460, 17581757019, 17875211074, 18167945624, 18459960671,
  18751256213, 19041832251, 19331688785, 19620825814, 19909243339, 20196941360, 20483919877, 20770178890, 21055718399, 21340538404,
  21624638905, 21908019903, 22190681396, 22472623385, 22753845869, 23034348849, 23314132325, 23593196297, 23871540765, 24149165729,
  24426071188, 24702257143, 24977723594, 25252470540, 25526497983, 25799805921, 26072394354, 26344263282, 26615412706, 26885842625,
  27155553039, 27424543948, 27692815352, 27960367251, 28227199645, 28493312534, 28758705918, 29023379797, 29287334170, 29550569037,
  29813084399, 30074880255, 30335956605, 30596313449, 30855950787, 31114868619, 31373066945, 31630545764, 31887305077, 32143344883,
  32398665184, 32653265977, 32907147263, 33160309042, 33412751314, 33664474079, 33915477337, 34165761088, 34415325332, 34664170068,
  34912295297, 35159701019, 35406387233, 35652353940, 35897601140, 36142128832, 36385937016, 36629025693, 36871394862, 37113044524,
  37353974678, 37594185325, 37833676464, 38072448096, 38310500221, 38547832838, 38784445948, 39020339551, 39255513648, 39489968238,
  39723703321, 39956718898, 40189014968, 40420591532, 40651448590, 40881586142, 41111004189, 41339702730, 41567681766, 41794941297,
  42021481323, 42247301845, 42472402862, 42696784376, 42920446386, 43143388892, 43365611895, 43587115395, 43807899392, 44027963887,
  44247308880, 44465934371, 44683840360, 44901026848, 45117493834, 45333241319, 45548269304, 45762577788, 45976166772, 46189036257,
  46401186241, 46612616725, 46823327710, 47033319195, 47242591181, 47451143668, 47658976655, 47866090143, 48072484132, 48278158622,
  48483113613, 48687349105, 48890865098, 49093661592, 49295738586, 49497096082, 49697734077, 49897652572, 50096851567, 50295331062,
  50493091057, 50690131551, 50886452544, 51082054036, 51276936026, 51471098514, 51664541500, 51857264983, 52049268963, 52240553439,
  52431118411, 52620963878, 52810089840, 52998496298, 53186183249, 53373150693, 53559398630, 53744927059, 53929735980, 54113825393,
  54297195296, 54479845689, 54661776572, 54842987944, 55023479805, 55203252154, 55382304990, 55560638313, 55738252122, 55915146417,
  56091321198, 56266776463, 56441512214, 56615528448, 56788825166, 56961402367, 57133260051, 57304398217, 57474816865, 57644515995,
  57813495607, 57981755701, 58149296276, 58316117332, 58482218870, 58647600889, 58812263389, 58976206370, 59139429833, 59301933777,
  59463718203, 59624783111, 59785128501, 59944754375, 60103660731, 60261847570, 60419314893, 60576062701, 60732090994, 60887399773,
  61041989039, 61195858793, 61349009035, 61501439766, 61653150988, 61804142701, 61954414907, 62103967606, 62252800800, 62400914490,
  62548308677, 62694983363, 62840938549, 62986174236, 63130690426, 63274487120, 63417564320, 63559922028, 63701560244, 63842478970,
  63982678208, 64122157960, 64260918227, 64398959010, 64536280311, 64672882132, 64808764474, 64943927338, 65078370726, 65212094639,
  65345099078, 65477384044, 65608949539, 65739795563, 65869922117, 65999329202, 66128016818, 66255984965, 66383233644, 66509762855,
  66635572598, 66760662872, 66885033677, 67008685012, 67131616877, 67253829272, 67375322193, 67496095640, 67616149612, 67735484107,
  67854099124, 67971994661, 68089170715, 68205627285, 68321364368, 68436381961, 68550680063, 68664258670, 68777117780, 68889257390,
  69000677497, 69111378097, 69221359188, 69330620767, 69439162830, 69546985375, 69654088398, 69760471895, 69866135864, 69971080301,
  70075305203, 70178810566, 70281596387, 70383662664, 70485009393, 70585636571, 70685544195, 70784732262, 70883200769, 70980949714,
  71077979094, 71174288907, 71269879151, 71364749822, 71458900920, 71552332442, 71645044387, 71737036754, 71828309541, 71918862747,
  72008696372, 72097810415, 72186204875, 72273879753, 72360835049, 72447070763, 72532586895, 72617383447, 72701460420, 72784817815,
  72867455634, 72949373879, 73030572552, 73111051656, 73190811194, 73269851168, 73348171582, 73425772440, 73502653746, 73578815504,
  73654257718, 73728980393, 73802983535, 73876267148, 73948831238, 74020675811, 74091800873, 74162206430, 74231892489, 74300859056,
  74369106139, 74436633744, 74503441879, 74569530551, 74634899768, 74699549537, 74763479866, 74826690763, 74889182237, 74950954295,
  75012006945, 75072340195, 75131954054, 75190848529, 75249023629, 75306479361, 75363215733, 75419232753, 75474530428, 75529108765,
  75582967771, 75636107453, 75688527817, 75740228868, 75791210612, 75841473054, 75891016199, 75939840050, 75987944610, 76035329882,
  76081995867, 76127942566, 76173169979, 76217678105, 76261466942, 76304536487, 76346886736, 76388517682, 76429429319, 76469621638,
  76509094628, 76547848278, 76585882574, 76623197500, 76659793041, 76695669179, 76730825895, 76765263170, 76798980983, 76831979314,
  76864258141, 76895817442, 76926657195, 76956777378, 76986177968, 77014858943, 77042820280, 77070061958, 77096583954, 77122386247,
  77147468815, 77171831638, 77195474696, 77218397970, 77240601441, 77262085092, 77282848905, 77302892864, 77322216955, 77340821163,
  77358705475, 77375869880, 77392314367, 77408038926, 77423043549, 77437328229, 77450892960, 77463737738, 77475862560, 77487267424,
  77497952329, 77507917277, 77517162271, 77525687314, 77533492412, 77540577572, 77546942803, 77552588115, 77557513520, 77561719031,
  77565204662, 77567970430, 77570016352, 77571342448, 77571948738, 77571835244, 77571001989, 77569448997, 77567176295, 77564183909,
  77560471868, 77556040201, 77550888939, 77545018113, 77538427756, 77531117902, 77523088585, 77514339840, 77504871704, 77494684213,
  77483777405, 77472151317, 77459805989, 77446741459, 77432957767, 77418454953, 77403233056, 77387292116, 77370632173, 77353253267,
  77335155438, 77316338725, 77296803167, 77276548802, 77255575668, 77233883802, 77211473240, 77188344018, 77164496170, 77139929728,
  77114644724, 77088641189, 77061919150, 77034478634, 77006319665, 76977442266, 76947846457, 76917532256, 76886499678, 76854748735,
  76822279436, 76789091787, 76755185791, 76720561446, 76685218749, 76649157690, 76612378255, 76574880427, 76536664183, 76497729496,
  76458076332, 76417704652, 76376614412, 76334805561, 76292278040, 76249031785, 76205066724, 76160382777, 76114979856, 76068857863,
  76022016693, 75974456229, 75926176345, 75877176904, 75827457756, 75777018741, 75725859684, 75673980396, 75621380674, 75568060296,
  75514019025, 75459256640, 75403772940, 75347567739, 75290640870, 75232992179, 75174621531, 75115528809, 75055713908, 74995176737,
  74933917220, 74871935294, 74809230911, 74745804037, 74681654648, 74616782735, 74551188300, 74484871357, 74417831930, 74350070056,
  74281585781, 74212379162, 74142450266, 74071799168, 74000425953, 73928330715, 73855513556, 73781974586, 73707713923, 73632731691,
  73557028022, 73480603054, 73403456932, 73325589806, 73247001833, 73167693173, 73087663992, 73006914460, 72925444751, 72843255044,
  72760345519, 72676716367, 72592367789, 72507299988, 72421513171, 72335007542, 72247783307, 72159840672, 72071179843, 71981801026,
  71891704430, 71800890263, 71709358730, 71617110036, 71524144381, 71430461963, 71336062976, 71240947612, 71145116059, 71048568499,
  70951305110, 70853326066, 70754631535, 70655221678, 70555096653, 70454256609, 70352701692, 70250432041, 70147447788, 70043749054,
  69939335952, 69834208589, 69728367058, 69621811445, 69514541824, 69406558258, 69297860798, 69188449484, 69078324344, 68967485392,
  68855932629, 68743666043, 68630685608, 68516991282, 68402583006, 68287460707, 68171624293, 68055073655, 67937808666, 67819829180,
  67701135032, 67581726035, 67461601982, 67340762644, 67219207768, 67096937081, 66973950282, 66850247046, 66725827020, 66600689824,
  66474835050, 66348262261, 66220970988, 66092960732, 65964230958, 65834781097, 65704610543, 65573718651, 65442104737, 65309768073,
  65176707889, 65042923367, 64908413643, 64773177799, 64637214864, 64500523810, 64363103547, 64224952921, 64086070711, 63946455621,
  63806106276, 63665021216, 63523198891, 63380637649, 63237335729, 63093291250, 62948502194, 62802966393, 62656681502, 62509644966,
  62361858909, 62213325498, 62064046781, 61914024644, 61763261020, 61611757806, 61459517580, 61306541560, 61152831572, 60998389407,
  60843216816, 60687315514, 60530687178, 60373333448, 60215255927, 60056456135, 59896935600, 59736695812, 59575738223, 59414064248,
  59251675264, 59088572562, 58924757442, 58760231168, 58594994963, 58429050013, 58262397415, 58095038277, 57926973667, 57758204617,
  57588732117, 57418557116, 57247680526, 57076103217, 56903825965, 56730849560, 56557174751, 56382802245, 56207732708, 56031966763,
  55855505668, 55678351196, 55500503711, 55321963650, 55142731288, 54962806858, 54782190665, 54600882849, 54418883507, 54236193418,
  54052812578, 53868740935, 53683978390, 53498524793, 53312379947, 53125543605, 52938015600, 52749795580, 52560883143, 52371277832,
  52180979275, 51989986907, 51798300105, 51605918334, 51412840857, 51219067320, 51024597010, 50829429006, 50633562322, 50436995908,
  50239728650, 50041759527, 49843087290, 49643710619, 49443628123, 49242838338, 49041339899, 48839131190, 48636210515, 48432576099,
  48228226346, 48023159449, 47817373113, 47610865371, 47403634066, 47195676777, 46986991297, 46777574973, 46567425446, 46356539803,
  46144915316, 45932549056, 45719437958, 45505578856, 45290968424, 45075603163, 44859479458, 44642593539, 44424941476, 44206519187,
  43987322374, 43767346740, 43546587594, 43325040040, 43102698958, 42879558994, 42655614541, 42430859730, 42205288401, 41978894092,
  41751670012, 41523609103, 41294703809, 41064946156, 40834327715, 40602839558, 40370472204, 40137215566, 39903058874, 39667990630,
  39431998418, 39195068831, 38957187318, 38718337982, 38478503337, 38237663942, 37995797953, 37752880459, 37508881764, 37264407420,
  37019465351, 36774042176, 36528118912, 36281703500, 36034793059, 35787478285, 35539584878, 35291193122, 35042300008, 34792902481,
  34542997447, 34292581767, 34041652260, 33790205699, 33538232909, 33285736478, 33032713038, 32779159171, 32525071410, 32270446236,
  32015273886, 31759556933, 31503291696, 31246474449, 30989101383, 30731162178, 30472659392, 30213589061, 29953947129, 29693729488,
  29432931963, 29171550310, 28909580214, 28647010360, 28383843221, 28120074259, 27855698855, 27590712310, 27325109841, 27058974355,
  26792374231, 26525128128, 26257245661, 25988706550, 25719505295, 25449651683, 25179124626, 24907918330, 24636121912, 24363634180,
  24090448953, 23816559955, 23541960749, 23266644779, 22990605367, 22713852811, 22436362949, 22158128659, 21879142623, 21599415399,
  21318921306, 21037652553, 20755619849, 20472796256, 20189230967, 19904877123, 19619706468, 19333709997, 19046878433, 18759202279,
  18470692644, 18181318618, 17891069920, 17599936008, 17307906003, 17014991215, 16721157630, 16426393394, 16130686317, 15834058141,
  15536479715, 15237885657, 14938316516, 14637745818, 14336136449, 14033514268, 13729819115, 13425086415, 13119241771, 12812306385,
  12504251465, 12195056188, 11884704645, 11573172561, 11260434460, 10946471445, 10631259881, 10314775268, 9996993882, 9677883413,
  9357439823, 9035607782, 8712355461, 8387649302, 8061453571, 7733730073, 7404439028, 7073536882, 6740978208, 6406713669,
  6070701816, 5732870789, 5393158787, 5051498782, 4707817253, 4362033510, 4014059127, 3663795543, 3311137198, 2955952997,
  2598101976, 2237422031, 1873723578, 1506784095, 1136331922, 762035280, 383473703, 0]

private def c169_out : List Nat :=
[0, 312197118, 623758300, 934683264, 1244971728, 1554623411, 1863638034, 2172015317, 2479754981, 2786856749,
  3093320343, 3399145486, 3704331903, 4008879318, 4312787457, 4616056047, 4918684814, 5220673486, 5522021791, 5822729458,
  6122796217, 6422221798, 6721005932, 7019148351, 7316648788, 7613506976, 7909722648, 8205295540, 8500225386, 8794511923,
  9088154887, 9381154016, 9673509048, 9965219721, 10256285775, 10546706950, 10836482987, 11125613627, 11414098613, 11701937687,
  11989130594, 12275677077, 12561576881, 12846829752, 13131435437, 13415393682, 13698704235, 13981366844, 14263381259, 14544747229,
  14825464505, 15105532837, 15384951978, 15663721680, 15941841696, 16219311779, 16496131684, 16772301167, 17047819983, 17322687888,
  17596904640, 17870469996, 18143383715, 18415645556, 18687255279, 18958212644, 19228517412, 19498169345, 19767168206, 20035513757,
  20303205762, 20570243986, 20836628193, 21102358149, 21367433621, 21631854376, 21895620181, 22158730804, 22421186015, 22682985583,
  22944129278, 23204616871, 23464448134, 23723622839, 23982140759, 24240001667, 24497205337, 24753751545, 25009640065, 25264870674,
  25519443148, 25773357265, 26026612803, 26279209541, 26531147257, 26782425732, 27033044747, 27283004082, 27532303520, 27780942843,
  28028921834, 28276240277, 28522897957, 28768894658, 29014230167, 29258904270, 29502916754, 29746267406, 29988956015, 30230982370,
  30472346261, 30713047478, 30953085812, 31192461054, 31431172997, 31669221433, 31906606156, 32143326960, 32379383640, 32614775992,
  32849503811, 33083566895, 33316965040, 33549698045, 33781765708, 34013167829, 34243904207, 34473974643, 34703378939, 34932116896,
  35160188317, 35387593005, 35614330763, 35840401397, 36065804711, 36290540510, 36514608602, 36738008793, 36960740890, 37182804702,
  37404200038, 37624926707, 37844984520, 38064373287, 38283092819, 38501142928, 38718523427, 38935234129, 39151274848, 39366645398,
  39581345594, 39795375252, 40008734188, 40221422219, 40433439162, 40644784835, 40855459056, 41065461645, 41274792421, 41483451205,
  41691437818, 41898752080, 42105393814, 42311362842, 42516658987, 42721282073, 42925231924, 43128508364, 43331111218, 43533040312,
  43734295472, 43934876525, 44134783297, 44334015616, 44532573311, 44730456209, 44927664140, 45124196933, 45320054418, 45515236426,
  45709742787, 45903573333, 46096727896, 46289206308, 46481008402, 46672134011, 46862582969, 47052355110, 47241450269, 47429868281,
  47617608982, 47804672208, 47991057795, 48176765581, 48361795404, 48546147101, 48729820512, 48912815475, 49095131830, 49276769418,
  49457728079, 49638007654, 49817607985, 49996528914, 50174770284, 50352331938, 50529213720, 50705415475, 50880937047, 51055778282,
  51229939026, 51403419126, 51576218428, 51748336781, 51919774032, 52090530031, 52260604627, 52429997670, 52598709010, 52766738499,
  52934085988, 53100751330, 53266734377, 53432034983, 53596653002, 53760588289, 53923840700, 54086410090, 54248296316, 54409499235,
  54570018704, 54729854582, 54889006729, 55047475003, 55205259265, 55362359376, 55518775197, 55674506591, 55829553420, 55983915547,
  56137592836, 56290585152, 56442892360, 56594514326, 56745450916, 56895701998, 57045267438, 57194147105, 57342340868, 57489848596,
  57636670159, 57782805428, 57928254274, 58073016568, 58217092183, 58360480991, 58503182866, 58645197682, 58786525314, 58927165636,
  59067118524, 59206383853, 59344961500, 59482851343, 59620053258, 59756567124, 59892392819, 60027530221, 60161979210, 60295739666,
  60428811468, 60561194497, 60692888634, 60823893759, 60954209754, 61083836501, 61212773881, 61341021777, 61468580071, 61595448646,
  61721627384, 61847116168, 61971914881, 62096023407, 62219441628, 62342169428, 62464206690, 62585553296, 62706209130, 62826174075,
  62945448013, 63064030827, 63181922399, 63299122610, 63415631342, 63531448476, 63646573892, 63761007471, 63874749094, 63987798640,
  64100155990, 64211821024, 64322793622, 64433073665, 64542661033, 64651555606, 64759757266, 64867265894, 64974081371, 65080203580,
  65185632403, 65290367722, 65394409422, 65497757386, 65600411498, 65702371644, 65803637709, 65904209580, 66004087144, 66103270289,
  66201758904, 66299552878, 66396652101, 66493056464, 66588765859, 66683780179, 66778099318, 66871723170, 66964651631, 67056884597,
  67148421966, 67239263636, 67329409507, 67418859479, 67507613454, 67595671334, 67683033022, 67769698423, 67855667443, 67940939988,
  68025515967, 68109395288, 68192577861, 68275063597, 68356852409, 68437944209, 68518338912, 68598036433, 68677036688, 68755339595,
  68832945072, 68909853039, 68986063416, 69061576124, 69136391085, 69210508222, 69283927460, 69356648723, 69428671937, 69499997029,
  69570623926, 69640552557, 69709782850, 69778314735, 69846148142, 69913283003, 69979719248, 70045456811, 70110495624, 70174835620,
  70238476733, 70301418897, 70363662046, 70425206116, 70486051041, 70546196757, 70605643199, 70664390303, 70722438005, 70779786241,
  70836434946, 70892384056, 70947633506, 71002183231, 71056033166, 71109183246, 71161633404, 71213383574, 71264433689, 71314783681,
  71364433482, 71413383022, 71461632230, 71509181035, 71556029365, 71602177146, 71647624302, 71692370757, 71736416432, 71779761247,
  71822405121, 71864347970, 71905589708, 71946130247, 71985969497, 72025107365, 72063543755, 72101278568, 72138311703, 72174643055,
  72210272516, 72245199973, 72279425311, 72312948410, 72345769145, 72377887387, 72409303002, 72440015850, 72470025787, 72499332660,
  72527936312, 72555836578, 72583033285, 72609526251, 72635315309, 72660400305, 72684781103, 72708457577, 72731429615, 72753697117,
  72775259993, 72796118166, 72816271570, 72835720150, 72854463862, 72872502672, 72889836558, 72906465508, 72922389519, 72937608600,
  72952122767, 72965932047, 72979036477, 72991436103, 73003130979, 73014121168, 73024406742, 73033987781, 73042864376, 73051036624,
  73058504631, 73065268511, 73071328384, 73076684379, 73081336631, 73085285282, 73088530481, 73091072384, 73092911153, 73094046957,
  73094479971, 73094210375, 73093238355, 73091564104, 73089187819, 73086109705, 73082329969, 73077848824, 73072666488, 73066783187,
  73060199147, 73052914601, 73044929784, 73036244935, 73026860299, 73016776123, 73005992658, 72994510158, 72982328881, 72969449088,
  72955871041, 72941595007, 72926621255, 72910950056, 72894581684, 72877516413, 72859754522, 72841296289, 72822141995, 72802291921,
  72781746351, 72760505570, 72738569862, 72715939514, 72692614813, 72668596045, 72643883498, 72618477460, 72592378218, 72565586058,
  72538101268, 72509924134, 72481054941, 72451493977, 72421241534, 72390297903, 72358663372, 72326338228, 72293322755, 72259617235,
  72225221948, 72190137169, 72154363176, 72117900242, 72080748636, 72042908625, 72004380470, 71965164430, 71925260758, 71884669704,
  71843391513, 71801426425, 71758774675, 71715436493, 71671412104, 71626701727, 71581305576, 71535223858, 71488456775, 71441004525,
  71392867298, 71344045277, 71294538636, 71244347544, 71193472161, 71141912639, 71089669122, 71036741744, 70983130632, 70928835903,
  70873857664, 70818196013, 70761851038, 70704822817, 70647111417, 70588716894, 70529639292, 70469878644, 70409434970, 70348308277,
  70286498560, 70224005801, 70160829966, 70096971009, 70032428868, 69967203466, 69901294710, 69834702491, 69767426683, 69699467142,
  69630823707, 69561496197, 69491484412, 69420788132, 69349407117, 69277341104, 69204589809, 69131152923, 69057030113, 68982221020,
  68906725259, 68830542416, 68753672049, 68676113685, 68597866820, 68518930915, 68439305397, 68358989654, 68277983036, 68196284851,
  68113894361, 68030810782, 67947033280, 67862560965, 67777392889, 67691528041, 67604965339, 67517703625, 67429741657, 67341078095,
  67251711491, 67161640262, 67070866273, 66979391731, 66887218992, 66794349839, 66700786034, 66606529292, 66511581333, 66415943854,
  66319618533, 66222607026, 66124910942, 66026531894, 65927471476, 65827731258, 65727312791, 65626217578, 65524447073, 65422002764,
  65318886171, 65215098684, 65110641644, 65005516482, 64899724580, 64793267326, 64686146229, 64578362578, 64469917610, 64360812571,
  64251048744, 64140627331, 64029549512, 63917816447, 63805429274, 63692389109, 63578697077, 63464354281, 63349361771, 63233720576,
  63117431733, 63000496258, 62882915208, 62764689555, 62645820151, 62526307891, 62406153648, 62285358826, 62163923790, 62041849377,
  61919136401, 61795785654, 61671797905, 61547173899, 61421914359, 61296019983, 61169491412, 61042329297, 60914534267, 60786106926,
  60657047854, 60527357607, 60397036679, 60266085578, 60134504785, 60002294758, 59869455929, 59735988666, 59601893350, 59467170337,
  59331819956, 59195842510, 59059238276, 58922007504, 58784150416, 58645667167, 58506557925, 58366822831, 58226461996, 58085475504,
  57943863410, 57801626259, 57658764997, 57515279492, 57371169669, 57226435334, 57081076261, 56935092283, 56788483111, 56641248421,
  56493388420, 56344902714, 56195790875, 56046052440, 55895686911, 55744693754, 55593072399, 55440822339, 55287942929, 55134433484,
  54980293280, 54825521660, 54670117819, 54514080910, 54357410154, 54200104619, 54042163668, 53883586391, 53724371716, 53564518524,
  53404025647, 53242891868, 53081116044, 52918696855, 52755632927, 52591922833, 52427565089, 52262558287, 52096900826, 51930591045,
  51763627219, 51596007763, 51427730929, 51258794591, 51089196876, 50918935766, 50748009034, 50576414620, 50404150120, 50231213353,
  50057601712, 49883312729, 49708343781, 49532692136, 49356354986, 49179329394, 49001612290, 48823200510, 48644090769, 48464279655,
  48283763638, 48102539014, 47920602080, 47737948825, 47554575074, 47370476478, 47185648501, 47000086408, 46813785255, 46626739871,
  46438944844, 46250394504, 46061082966, 45871003955, 45680150866, 45488516736, 45296094207, 45102875485, 44908852298, 44714015837,
  44518356719, 44321864837, 44124529308, 43926338348, 43727279115, 43527337518, 43326497930, 43124742831, 42922052275, 42718402223,
  42514362630, 42309993335, 42105321584, 41900252955, 41694785646, 41488913569, 41282639148, 41075960524, 40868875816, 40661383125,
  40453476142, 40245157319, 40036424696, 39827276290, 39617710100, 39407719581, 39197298102, 38986452707, 38775190522, 38563490935,
  38351347089, 38138775530, 37925769367, 37712331138, 37498482534, 37284187779, 37069439729, 36854240876, 36638598647, 36422500837,
  36205945016, 35988928716, 35771449459, 35553504725, 35335097068, 35116223940, 34896877587, 34677055353, 34456759826, 34235988317,
  34014748747, 33793027733, 33570806289, 33348092353, 33124883042, 32901269048, 32677076068, 32452384386, 32227190986, 32001492813,
  31775286768, 31548569710, 31321338454, 31093589771, 30865314482, 30636515172, 30407188468, 30177330951, 29946939149, 29716009539,
  29484532356, 29252510168, 29019939290, 28786815993, 28553136465, 28318890379, 28084080291, 27848702233, 27612752144, 27376225912,
  27139119357, 26901428232, 26663148216, 26424267989, 26184790021, 25944709768, 25704022606, 25462723830, 25220808653, 24978359976,
  24735446172, 24491885896, 24247688756, 24002834466, 23757317520, 23511147699, 23264303909, 23016780350, 22768666132, 22519860056,
  22270355934, 22020147483, 21769228258, 21517591696, 21265231111, 21012156794, 20758344573, 20503787319, 20248477707, 19992426283,
  19735607358, 19478013132, 19219654303, 18960503924, 18700611178, 18439929194, 18178429707, 17916103699, 17652941881, 17388934745,
  17124093388, 16858386885, 16591804943, 16324337006, 16055972179, 15786721759, 15516551716, 15245450178, 14973404940, 14700437726,
  14426519367, 14151584462, 13875673539, 13598760105, 13320807023, 13041840130, 12761799241, 12480719756, 12198527254, 11915242907,
  11630837896, 11345291366, 11058587376, 10770701618, 10481608579, 10191289323, 9899720175, 9606876592, 9312734804, 9017262450,
  8720455441, 8422258389, 8122639405, 7821564863, 7518998959, 7214903419, 6909238379, 6601960191, 6293023327, 5982378335,
  5669983644, 5355767249, 5039667193, 4721616270, 4401540752, 4079359715, 3754984457, 3428316091, 3099248666, 2767650611,
  2433380363, 2096275052, 1756144070, 1412763463, 1065859423, 715096589, 360047333, 0]

private def c170_m0 : List Nat :=
[0, 280960201, 561318691, 841075431, 1120230382, 1398783506, 1676734765, 1954084121, 2230831535, 2506976970,
  2782520388, 3057461751, 3331801022, 3605538163, 3878673137, 4151205907, 4423136436, 4694464687, 4965190623, 5235314208,
  5504835405, 5773754178, 6042070491, 6309784308, 6576895593, 6843404310, 7109310423, 7374613897, 7639314697, 7903412787,
  8166908133, 8429800699, 8692090451, 8953777354, 9214861374, 9475342476, 9735220627, 9994495792, 10253167937, 10511237029,
  10768703034, 11025565918, 11281825649, 11537482193, 11792535517, 12046985589, 12300832376, 12554075845, 12806715964, 13058752701,
  13310186023, 13561015899, 13811242297, 14060865185, 14309884532, 14558300307, 14806112478, 15053321015, 15299925886, 15545927061,
  15791324509, 16036118199, 16280308101, 16523894186, 16766876422, 17009254781, 17251029232, 17492199745, 17732766291, 17972728841,
  18212087365, 18450841835, 18688992221, 18926538494, 19163480625, 19399818586, 19635552348, 19870681882, 20105207160, 20339128154,
  20572444836, 20805157177, 21037265149, 21268768725, 21499667876, 21729962574, 21959652792, 22188738502, 22417219677, 22645096288,
  22872368308, 23099035710, 23325098466, 23550556549, 23775409931, 23999658585, 24223302484, 24446341601, 24668775908, 24890605379,
  25111829986, 25332449702, 25552464501, 25771874355, 25990679237, 26208879121, 26426473980, 26643463787, 26859848516, 27075628140,
  27290802633, 27505371968, 27719336119, 27932695059, 28145448763, 28357597204, 28569140356, 28780078194, 28990410691, 29200137822,
  29409259561, 29617775882, 29825686760, 30032992169, 30239692085, 30445786482, 30651275335, 30856158620, 31060436311, 31264108384,
  31467174814, 31669635578, 31871490650, 32072740007, 32273383625, 32473421480, 32672853549, 32871679808, 33069900234, 33267514804,
  33464523495, 33660926284, 33856723149, 34051914067, 34246499016, 34440477974, 34633850920, 34826617832, 35018778688, 35210333467,
  35401282149, 35591624713, 35781361138, 35970491404, 36159015491, 36346933379, 36534245049, 36720950481, 36907049657, 37092542557,
  37277429163, 37461709456, 37645383419, 37828451034, 38010912283, 38192767148, 38374015613, 38554657661, 38734693275, 38914122440,
  39092945139, 39271161356, 39448771076, 39625774284, 39802170965, 39977961105, 40153144689, 40327721703, 40501692134, 40675055967,
  40847813190, 41019963790, 41191507754, 41362445069, 41532775724, 41702499707, 41871617006, 42040127610, 42208031508, 42375328689,
  42542019143, 42708102859, 42873579828, 43038450040, 43202713485, 43366370154, 43529420039, 43691863130, 43853699420, 44014928900,
  44175551561, 44335567397, 44494976399, 44653778561, 44811973875, 44969562334, 45126543932, 45282918662, 45438686517, 45593847492,
  45748401580, 45902348775, 46055689072, 46208422465, 46360548949, 46512068518, 46662981167, 46813286891, 46962985684, 47112077542,
  47260562460, 47408440432, 47555711454, 47702375521, 47848432628, 47993882770, 48138725942, 48282962139, 48426591356, 48569613588,
  48712028830, 48853837076, 48995038321, 49135632559, 49275619784, 49414999990, 49553773171, 49691939320, 49829498431, 49966450496,
  50102795508, 50238533459, 50373664340, 50508188143, 50642104859, 50775414478, 50908116990, 51040212384, 51171700648, 51302581771,
  51432855739, 51562522540, 51691582159, 51820034581, 51947879790, 52075117771, 52201748507, 52327771981, 52453188176, 52577997075,
  52702198660, 52825792913, 52948779816, 53071159350, 53192931497, 53314096239, 53434653558, 53554603435, 53673945853, 53792680793,
  53910808237, 54028328168, 54145240568, 54261545420, 54377242708, 54492332414, 54606814523, 54720689018, 54833955885, 54946615108,
  55058666674, 55170110568, 55280946776, 55391175286, 55500796086, 55609809164, 55718214509, 55826012111, 55933201960, 56039784046,
  56145758361, 56251124898, 56355883650, 56460034610, 56563577772, 56666513132, 56768840686, 56870560431, 56971672364, 57072176484,
  57172072790, 57271361282, 57370041960, 57468114826, 57565579883, 57662437134, 57758686583, 57854328235, 57949362096, 58043788173,
  58137606473, 58230817004, 58323419775, 58415414797, 58506802080, 58597581636, 58687753478, 58777317619, 58866274073, 58954622855,
  59042363980, 59129497465, 59216023328, 59301941586, 59387252259, 59471955365, 59556050926, 59639538962, 59722419495, 59804692547,
  59886358142, 59967416303, 60047867055, 60127710423, 60206946432, 60285575110, 60363596483, 60441010578, 60517817424, 60594017050,
  60669609484, 60744594757, 60818972899, 60892743940, 60965907911, 61038464844, 61110414771, 61181757723, 61252493733, 61322622834,
  61392145058, 61461060439, 61529369010, 61597070803, 61664165853, 61730654192, 61796535854, 61861810872, 61926479280, 61990541110,
  62053996396, 62116845170, 62179087464, 62240723311, 62301752742, 62362175789, 62421992482, 62481202852, 62539806929, 62597804741,
  62655196317, 62711981685, 62768160872, 62823733903, 62878700804, 62933061599, 62986816311, 63039964961, 63092507571, 63144444160,
  63195774745, 63246499344, 63296617972, 63346130642, 63395037366, 63443338154, 63491033015, 63538121955, 63584604978, 63630482087,
  63675753282, 63720418560, 63764477917, 63807931345, 63850778835, 63893020374, 63934655947, 63975685535, 64016109117, 64055926667,
  64095138157, 64133743555, 64171742826, 64209135930, 64245922823, 64282103458, 64317677781, 64352645736, 64387007261, 64420762289,
  64453910748, 64486452560, 64518387640, 64549715899, 64580437240, 64610551559, 64640058746, 64668958682, 64697251240, 64724936284,
  64752013668, 64778483257, 64804344923, 64829598551, 64854244037, 64878281285, 64901710208, 64924530728, 64946742773, 64968346281,
  64989341196, 65009727470, 65029505064, 65048673944, 65067234084, 65085185465, 65102528075, 65119261908, 65135386965, 65150903253,
  65165810786, 65180109582, 65193799667, 65206881071, 65219353831, 65231217989, 65242473593, 65253120697, 65263159359, 65272589642,
  65281411614, 65289625347, 65297230919, 65304228410, 65310617905, 65316399494, 65321573270, 65326139329, 65330097772, 65333448702,
  65336192227, 65338328457, 65339857506, 65340779491, 65341094532, 65340802750, 65339904270, 65338399221, 65336287733, 65333569937,
  65330245967, 65326315958, 65321780048, 65316638375, 65310891081, 65304538307, 65297580196, 65290016892, 65281848540, 65273075286,
  65263697277, 65253714660, 65243127583, 65231936194, 65220140641, 65207741072, 65194737635, 65181130477, 65166919746, 65152105589,
  65136688151, 65120667578, 65104044015, 65086817604, 65068988488, 65050556808, 65031522703, 65011886310, 64991647765, 64970807201,
  64949364751, 64927320547, 64904674724, 64881427415, 64857578750, 64833128856, 64808077855, 64782425866, 64756173005, 64729319384,
  64701865113, 64673810298, 64645155041, 64615899438, 64586043581, 64555587557, 64524531447, 64492875327, 64460619268, 64427763335,
  64394307587, 64360252077, 64325596852, 64290341952, 64254487411, 64218033256, 64180979509, 64143326185, 64105073291, 64066220826,
  64026768781, 63986717139, 63946065874, 63904814953, 63862964332, 63820513959, 63777463771, 63733813697, 63689563655, 63644713552,
  63599263286, 63553212744, 63506561802, 63459310323, 63411458160, 63363005151, 63313951124, 63264295892, 63214039256, 63163181003,
  63111720904, 63059658718, 63006994187, 62953727038, 62899856982, 62845383713, 62790306909, 62734626229, 62678341313, 62621451784,
  62563957244, 62505857275, 62447151438, 62387839274, 62327920298, 62267394005, 62206259862, 62144517312, 62082165772, 62019204629,
  61955633243, 61891450942, 61826657023, 61761250750, 61695231351, 61628598016, 61561349897, 61493486104, 61425005703, 61355907712,
  61286191100, 61215854781, 61144897612, 61073318385, 61001115825, 60928288580, 60854835213, 60780754193, 60706043879, 60630702500,
  60554731487, 60478132252, 60400906551, 60323056290, 60244582808, 60165487427, 60085771423, 60005436080, 59924482664, 59842912422,
  59760726583, 59677926330, 59594512855, 59510487332, 59425850914, 59340604738, 59254749894, 59168287428, 59081218421, 58993543988,
  58905265118, 58816382753, 58726897927, 58636811628, 58546124852, 58454838717, 58362954125, 58270471929, 58177392993, 58083718220,
  57989448434, 57894584441, 57799127028, 57703076962, 57606434991, 57509201874, 57411378350, 57312965109, 57213962820, 57114372164,
  57014193802, 56913428438, 56812076693, 56710139072, 56607616125, 56504508381, 56400816899, 56296541707, 56191683306, 56086242175,
  55980218772, 55873613535, 55766426880, 55658659203, 55550310878, 55441382223, 55331873570, 55221785227, 55111117482, 54999870601,
  54888044826, 54775640342, 54662657347, 54549096017, 54434956504, 54320238937, 54204943384, 54089069927, 53972618624, 53855589510,
  53737982594, 53619797862, 53501035274, 53381694765, 53261776204, 53141279475, 53020204436, 52898550919, 52776318729, 52653507644,
  52530117931, 52406150258, 52281604222, 52156479479, 52030775567, 51904491995, 51777628332, 51650184027, 51522158496, 51393551683,
  51264362939, 51134591580, 51004236890, 50873298119, 50741774484, 50609665166, 50476969412, 50343686331, 50209814995, 50075354439,
  49940303765, 49804661930, 49668427851, 49531600514, 49394178752, 49256161695, 49117548202, 48978336973, 48838526662, 48698115877,
  48557103177, 48415487196, 48273266394, 48130439178, 47987003904, 47842958873, 47698302462, 47553032859, 47407148190, 47260646523,
  47113526064, 46965784858, 46817420576, 46668431142, 46518814337, 46368567735, 46217689078, 46066175766, 45914025422, 45761235247,
  45607802582, 45453724614, 45298998424, 45143621017, 44987589272, 44830899936, 44673549664, 44515534992, 44356852332, 44197497976,
  44037468049, 43876758673, 43715365669, 43553284693, 43390511231, 43227040583, 43062867853, 42897987938, 42732395508, 42566084998,
  42399050585, 42231286234, 42062785523, 41893541703, 41723547670, 41552795927, 41381278547, 41208987125, 41035912726, 40862045844,
  40687376254, 40511892959, 40335584069, 40158436643, 39980436497, 39801567922, 39621813327, 39441152709, 39259561998, 39077583486,
  38895215433, 38712517678, 38529517467, 38346120378, 38162324609, 37978124072, 37793521191, 37608514107, 37423100939, 37237279788,
  37051044345, 36864397062, 36677335979, 36489859113, 36301964463, 36113645484, 35924895546, 35735721691, 35546131046, 35356103000,
  35165630694, 34974730675, 34783396052, 34591629363, 34399452299, 34206829084, 34013752574, 33820225261, 33626254572, 33431828302,
  33236944021, 33041599261, 32845791544, 32649518350, 32452782233, 32255580645, 32057905832, 31859755138, 31661131151, 31462031182,
  31262463152, 31062413678, 30861863774, 30660821378, 30459283607, 30257341153, 30054819713, 29851799571, 29648277711, 29444251078,
  29239716573, 29034671055, 28829111339, 28623034196, 28416430447, 28209302677, 28001647514, 27793461537, 27584741275, 27375483206,
  27165677563, 26955326915, 26744427578, 26532975821, 26320967833, 26108393287, 25895254739, 25681548221, 25467269672, 25252414980,
  25036979966, 24820960381, 24604351905, 24387143219, 24169336791, 23950928078, 23731912456, 23512285220, 23292041583, 23071264446,
  22850022182, 22628133446, 22405607846, 22182425096, 21958579690, 21734081409, 21508909159, 21283057140, 21056614462, 20829479926,
  20601647344, 20373110433, 20143862748, 19913897726, 19683208681, 19451805904, 19219665224, 18986779510, 18753141438, 18518761554,
  18283614169, 18047691483, 17811004195, 17573525356, 17335304150, 17096293707, 16856465760, 16615811292, 16374321014, 16131985418,
  15888815601, 15644780639, 15399870237, 15154073840, 14907380553, 14659801673, 14411303171, 14161873174, 13911499476, 13660203802,
  13407956983, 13154693618, 12900454235, 12645212341, 12388930799, 12131635446, 11873266097, 11613858152, 11353337190, 11091724383,
  10828990912, 10565115922, 10300083472, 10033869254, 9766447755, 9497800039, 9227902431, 8956730389, 8684260141, 8410459327,
  8135323858, 7858798346, 7580850902, 7301447900, 7020553536, 6738129536, 6454136036, 6168529388, 5881264064, 5592290613,
  5301567462, 5009022607, 4714594092, 4418214709, 4119810732, 3819301235, 3516597517, 3211600691, 2904204806, 2594278291,
  2281679583, 1966245812, 1647786370, 1326077303, 1000844803, 671753509, 338375793, 0]

private def c170_out : List Nat :=
[0, 279879166, 559158061, 837836657, 1115914926, 1393392841, 1670270374, 1946547498, 2222224185, 2497300409,
  2771776142, 3045651357, 3318926027, 3591600126, 3863673627, 4135146503, 4406018728, 4676290275, 4945961118, 5215031231,
  5483500588, 5751369162, 6018636928, 6285303860, 6551369933, 6816835120, 7081699397, 7345962738, 7609625118, 7872686511,
  8135146893, 8397006239, 8658264524, 8918921723, 9178977812, 9438432766, 9697286561, 9955539172, 10213190576, 10470240749,
  10726689666, 10982537304, 11237783640, 11492428649, 11746472309, 11999914596, 12252755487, 12504994958, 12756632987, 13007669551,
  13258104627, 13507938193, 13757170226, 14005800704, 14253829604, 14501256905, 14748082584, 14994306619, 15239928988, 15484949670,
  15729368643, 15973185886, 16216401377, 16459015095, 16701027018, 16942437126, 17183245397, 17423451811, 17663056346, 17902058982,
  18140459698, 18378258474, 18615455289, 18852050123, 19088042955, 19323433765, 19558222533, 19792409239, 20025993862, 20258976383,
  20491356782, 20723135038, 20954311132, 21184885044, 21414856754, 21644226243, 21872993490, 22101158476, 22328721182, 22555681587,
  22782039672, 23007795417, 23232948803, 23457499810, 23681448418, 23904794608, 24127538360, 24349679654, 24571218471, 24792154792,
  25012488596, 25232219865, 25451348579, 25669874718, 25887798263, 26105119194, 26321837492, 26537953137, 26753466110, 26968376392,
  27182683963, 27396388804, 27609490896, 27821990219, 28033886755, 28245180484, 28455871387, 28665959445, 28875444638, 29084326948,
  29292606356, 29500282843, 29707356391, 29913826980, 30119694592, 30324959209, 30529620812, 30733679382, 30937134901, 31139987351,
  31342236714, 31543882972, 31744926107, 31945366101, 32145202937, 32344436597, 32543067063, 32741094319, 32938518347, 33135339129,
  33331556649, 33527170891, 33722181837, 33916589471, 34110393777, 34303594739, 34496192340, 34688186565, 34879577398, 35070364824,
  35260548827, 35450129392, 35639106504, 35827480148, 36015250310, 36202416975, 36388980129, 36574939758, 36760295849, 36945048388,
  37129197361, 37312742755, 37495684557, 37678022755, 37859757336, 38040888287, 38221415597, 38401339253, 38580659244, 38759375559,
  38937488187, 39114997116, 39291902336, 39468203836, 39643901606, 39818995636, 39993485917, 40167372439, 40340655192, 40513334168,
  40685409357, 40856880752, 41027748343, 41198012123, 41367672084, 41536728218, 41705180518, 41873028977, 42040273588, 42206914344,
  42372951238, 42538384265, 42703213418, 42867438692, 43031060081, 43194077579, 43356491182, 43518300884, 43679506681, 43840108568,
  44000106541, 44159500595, 44318290727, 44476476933, 44634059209, 44791037551, 44947411956, 45103182421, 45258348943, 45412911519,
  45566870146, 45720224822, 45872975544, 46025122309, 46176665115, 46327603960, 46477938841, 46627669756, 46776796703, 46925319679,
  47073238683, 47220553712, 47367264765, 47513371839, 47658874932, 47803774041, 47948069164, 48091760299, 48234847444, 48377330595,
  48519209750, 48660484906, 48801156060, 48941223208, 49080686347, 49219545473, 49357800582, 49495451669, 49632498730, 49768941760,
  49904780753, 50040015704, 50174646606, 50308673452, 50442096236, 50574914949, 50707129583, 50838740129, 50969746578, 51100148919,
  51229947141, 51359141233, 51487731181, 51615716972, 51743098593, 51869876029, 51996049265, 52121618285, 52246583074, 52370943616,
  52494699894, 52617851892, 52740399593, 52862342980, 52983682035, 53104416742, 53224547083, 53344073041, 53462994599, 53581311740,
  53699024447, 53816132704, 53932636493, 54048535799, 54163830605, 54278520896, 54392606656, 54506087870, 54618964523, 54731236602,
  54842904092, 54953966980, 55064425253, 55174278898, 55283527904, 55392172260, 55500211954, 55607646977, 55714477319, 55820702971,
  55926323925, 56031340174, 56135751710, 56239558527, 56342760620, 56445357984, 56547350615, 56648738510, 56749521666, 56849700081,
  56949273755, 57048242687, 57146606877, 57244366327, 57341521039, 57438071016, 57534016261, 57629356779, 57724092576, 57818223657,
  57911750030, 58004671702, 58096988681, 58188700977, 58279808600, 58370311561, 58460209872, 58549503545, 58638192593, 58726277031,
  58813756873, 58900632135, 58986902833, 59072568984, 59157630605, 59242087716, 59325940335, 59409188482, 59491832178, 59573871444,
  59655306302, 59736136774, 59816362883, 59895984653, 59975002108, 60053415273, 60131224174, 60208428837, 60285029288, 60361025554,
  60436417663, 60511205643, 60585389523, 60658969331, 60731945097, 60804316850, 60876084620, 60947248438, 61017808334, 61087764338,
  61157116482, 61225864796, 61294009311, 61361550059, 61428487071, 61494820378, 61560550012, 61625676003, 61690198382, 61754117181,
  61817432429, 61880144158, 61942252397, 62003757176, 62064658524, 62124956470, 62184651043, 62243742270, 62302230179, 62360114796,
  62417396147, 62474074257, 62530149150, 62585620850, 62640489379, 62694754758, 62748417008, 62801476147, 62853932194, 62905785165,
  62957035075, 63007681939, 63057725768, 63107166573, 63156004363, 63204239145, 63251870924, 63298899704, 63345325486, 63391148269,
  63436368050, 63480984824, 63524998582, 63568409315, 63611217009, 63653421648, 63695023214, 63736021685, 63776417036, 63816209238,
  63855398260, 63893984067, 63931966619, 63969345873, 64006121783, 64042294297, 64077863358, 64112828907, 64147190878, 64180949200,
  64214103797, 64246654588, 64278601485, 64309944394, 64340683215, 64370817841, 64400348157, 64429274041, 64457595362, 64485311980,
  64512423746, 64538930520, 64564832172, 64590128581, 64614819640, 64638905249, 64662385316, 64685259759, 64707528503, 64729191480,
  64750248631, 64770699904, 64790545254, 64809784643, 64828418042, 64846445426, 64863866779, 64880682091, 64896891357, 64912494580,
  64927491769, 64941882938, 64955668107, 64968847302, 64981420555, 64993387902, 65004749388, 65015505061, 65025654974, 65035199185,
  65044137757, 65052470757, 65060198257, 65067320333, 65073837065, 65079748536, 65085054834, 65089756051, 65093852282, 65097343625,
  65100230182, 65102512059, 65104189363, 65105262206, 65105730702, 65105594968, 65104855122, 65103511288, 65101563590, 65099012154,
  65095857108, 65092098582, 65087736707, 65082771616, 65077203445, 65071032329, 65064258406, 65056881814, 65048902692, 65040321181,
  65031137421, 65021351554, 65010963722, 64999974066, 64988382729, 64976189853, 64963395580, 64950000052, 64936003409, 64921405793,
  64906207344, 64890408201, 64874008502, 64857008385, 64839407986, 64821207439, 64802406878, 64783006434, 64763006236, 64742406412,
  64721207088, 64699408390, 64677010447, 64654013386, 64630417331, 64606222402, 64581428715, 64556036383, 64530045516, 64503456220,
  64476268598, 64448482751, 64420098773, 64391116755, 64361536783, 64331358936, 64300583290, 64269209915, 64237238875, 64204670229,
  64171504030, 64137740325, 64103379154, 64068420551, 64032864543, 63996711151, 63959960391, 63922612271, 63884666793, 63846123949,
  63806983724, 63767246094, 63726911027, 63685978484, 63644448414, 63602320759, 63559595450, 63516272409, 63472351548, 63427832769,
  63382715962, 63337001008, 63290687777, 63243776125, 63196265899, 63148156931, 63099449042, 63050142040, 63000235718, 62949729857,
  62898624223, 62846918568, 62794612627, 62741706122, 62688198757, 62634090220, 62579380181, 62524068294, 62468154194, 62411637496,
  62354517796, 62296794670, 62238467673, 62179536338, 62120000176, 62059858674, 61999111294, 61937757473, 61875796620, 61813228118,
  61750051319, 61686265545, 61621870088, 61556864204, 61491247116, 61425018008, 61358176025, 61290720271, 61222649806, 61153963642,
  61084660742, 61014740013, 60944200306, 60873040408, 60801259036, 60728854833, 60655826356, 60582172067, 60507890320, 60432979337,
  60357440539, 60281275327, 60204485446, 60127072792, 60049038694, 59970384462, 59891111362, 59811220669, 59730713637, 59649591504,
  59567855488, 59485506763, 59402546510, 59318975893, 59234796056, 59150008125, 59064613181, 58978612260, 58892006433, 58804796806,
  58716984359, 58628570023, 58539554824, 58449939739, 58359725756, 58268913984, 58177505314, 58085500591, 57992900670, 57899706444,
  57805918729, 57711538321, 57616565999, 57521002521, 57424848626, 57328105064, 57230772566, 57132851813, 57034343465, 56935248195,
  56835566656, 56735299542, 56634447467, 56533010927, 56430990464, 56328386598, 56225200381, 56121431833, 56017081445, 55912149689,
  55806637015, 55700543854, 55593870613, 55486617681, 55378785423, 55270374150, 55161384185, 55051815830, 54941669364, 54830945046,
  54719643111, 54607763736, 54495307112, 54382273406, 54268662764, 54154475307, 54039711096, 53924370206, 53808452688, 53691958569,
  53574887852, 53457240515, 53339016511, 53220215768, 53100838148, 52980883529, 52860351761, 52739242670, 52617556054, 52495291684,
  52372449821, 52249031125, 52125035187, 52000461656, 51875310064, 51749579914, 51623270768, 51496382068, 51368913224, 51240864175,
  51112234263, 50983022800, 50853229063, 50722852296, 50591891709, 50460346477, 50328215842, 50195498906, 50062194735, 49928302358,
  49793820871, 49658749225, 49523086331, 49386831170, 49249982569, 49112539652, 48974501272, 48835866123, 48696632854, 48556800066,
  48416366314, 48275330226, 48133690255, 47991444805, 47848592225, 47705130811, 47561058934, 47416374777, 47271076461, 47125162048,
  46978629738, 46831477572, 46683703216, 46535304588, 46386279464, 46236625413, 46086340171, 45935421134, 45783865920, 45631671725,
  45478835884, 45325355580, 45171227889, 45016449810, 44861018218, 44704929855, 44548181372, 44390769299, 44232690043, 44073939893,
  43914514967, 43754411385, 43593624961, 43432151348, 43269986026, 43107124291, 42943561242, 42779291772, 42614310548, 42448611999,
  42282190297, 42115039403, 41947152891, 41778524008, 41609145645, 41439010301, 41268110043, 41096436464, 40923980624, 40750733013,
  40576683402, 40401820789, 40226133281, 40049607931, 39872230553, 39693985432, 39514854974, 39334819173, 39153853953, 38972500932,
  38790758370, 38608686106, 38426311386, 38243539789, 38060369512, 37876794466, 37692817076, 37508435483, 37323647807, 37138452147,
  36952842196, 36766820405, 36580384813, 36393533439, 36206264281, 36018570793, 35830446346, 35641897982, 35452932828, 35263530273,
  35073683458, 34883408930, 34692699798, 34501558601, 34310007029, 34118009305, 33925558286, 33732656464, 33539311266, 33345510487,
  33151251698, 32956532429, 32761350203, 32565702500, 32369591875, 32173015778, 31975966456, 31778441254, 31580442758, 31381968281,
  31183025742, 30983601760, 30783677347, 30583260443, 30382348163, 30181031201, 29979135253, 29776740602, 29573844233, 29370443091,
  29166534077, 28962114050, 28757179826, 28551728174, 28345749917, 28139247638, 27932217966, 27724657480, 27516562710, 27307930132,
  27098749981, 26889024825, 26678750979, 26467924714, 26256542217, 26044593163, 25832080107, 25618999080, 25405346023, 25191116823,
  24976307300, 24760913206, 24544930221, 24328347026, 24111166089, 23893382867, 23674992736, 23455990991, 23236372845, 23016221200,
  22795604427, 22574341183, 22352441074, 22129883816, 21906663902, 21682791113, 21458244355, 21233017828, 21007200642, 20780691597,
  20553484506, 20325573086, 20096950892, 19867611361, 19637547808, 19406770522, 19175255333, 18942995111, 18709982531, 18476228138,
  18241706244, 18006409049, 17770347252, 17533493905, 17295898190, 17057513238, 16818310782, 16578281806, 16337417020, 16095706915,
  15853162589, 15609753118, 15365468207, 15120297301, 14874229506, 14627276118, 14379403107, 14130598601, 13880850394, 13630180211,
  13378558884, 13125921010, 12872307119, 12617690716, 12362034665, 12105364803, 11847620946, 11588838493, 11328943022, 11067955707,
  10805847727, 10542598229, 10278191271, 10012602545, 9745806537, 9477784313, 9208512197, 8937965646, 8666120889, 8392945567,
  8118435590, 7842535570, 7565213617, 7286436107, 7006167234, 6724368726, 6441000718, 6156019562, 5869379729, 5581031769,
  5290934109, 4999014745, 4705211721, 4409457829, 4111679343, 3811795337, 3509717110, 3205345776, 2898575383, 2589274359,
  2277301143, 1962492864, 1644658913, 1323575338, 998968329, 670502526, 337750301, 0]

private def c171_out : List Nat :=
[0, 277244463, 553893144, 829946030, 1105403108, 1380264367, 1654529794, 1928199377, 2201273104, 2473750963,
  2745632941, 3016919027, 3287609209, 3557703474, 3827201811, 4096104208, 4364410654, 4632121137, 4899235645, 5165754166,
  5431676689, 5697003203, 5961733696, 6225868157, 6489406574, 6752348937, 7014695234, 7276445454, 7537599586, 7798157619,
  8058119542, 8317485345, 8576255016, 8834428545, 9092005921, 9348987134, 9605372173, 9861161028, 10116353688, 10370950143,
  10624950383, 10878354397, 11131162175, 11383373708, 11634988985, 11886007996, 12136430731, 12386257181, 12635487336, 12884121186,
  13132158721, 13379599932, 13626444809, 13872693343, 14118345524, 14363401343, 14607860791, 14851723858, 15094990535, 15337660813,
  15579734683, 15821212135, 16062093161, 16302377751, 16542065897, 16781157590, 17019652820, 17257551579, 17494853858, 17731559648,
  17967668940, 18203181726, 18438097997, 18672417743, 18906140957, 19139267629, 19371797750, 19603731312, 19835068306, 20065808723,
  20295952554, 20525499791, 20754450424, 20982804445, 21210561844, 21437722613, 21664286742, 21890254223, 22115625046, 22340399202,
  22564576682, 22788157477, 23011141577, 23233528973, 23455319656, 23676513616, 23897110844, 24117111330, 24336515065, 24555322039,
  24773532243, 24991145667, 25208162301, 25424582136, 25640405162, 25855631369, 26070260747, 26284293287, 26497728978, 26710567811,
  26922809776, 27134454864, 27345503064, 27555954367, 27765808762, 27975066240, 28183726791, 28391790405, 28599257072, 28806126783,
  29012399527, 29218075295, 29423154078, 29627635865, 29831520647, 30034808414, 30237499157, 30439592866, 30641089531, 30841989143,
  31042291693, 31241997172, 31441105570, 31639616878, 31837531087, 32034848188, 32231568172, 32427691031, 32623216755, 32818145336,
  33012476766, 33206211036, 33399348137, 33591888062, 33783830802, 33975176349, 34165924696, 34356075834, 34545629756, 34734586455,
  34922945923, 35110708153, 35297873138, 35484440871, 35670411346, 35855784555, 36040560492, 36224739151, 36408320526, 36591304611,
  36773691399, 36955480885, 37136673064, 37317267930, 37497265478, 37676665704, 37855468602, 38033674167, 38211282395, 38388293282,
  38564706824, 38740523017, 38915741857, 39090363340, 39264387463, 39437814223, 39610643617, 39782875641, 39954510294, 40125547572,
  40295987474, 40465829997, 40635075139, 40803722899, 40971773275, 41139226265, 41306081868, 41472340083, 41638000909, 41803064346,
  41967530392, 42131399047, 42294670311, 42457344184, 42619420666, 42780899756, 42941781455, 43102065764, 43261752683, 43420842212,
  43579334352, 43737229104, 43894526469, 44051226448, 44207329042, 44362834252, 44517742079, 44672052525, 44825765591, 44978881278,
  45131399588, 45283320522, 45434644081, 45585370267, 45735499082, 45885030526, 46033964602, 46182301310, 46330040652, 46477182628,
  46623727240, 46769674489, 46915024376, 47059776901, 47203932065, 47347489868, 47490450310, 47632813392, 47774579113, 47915747472,
  48056318469, 48196292102, 48335668370, 48474447272, 48612628805, 48750212967, 48887199755, 49023589165, 49159381193, 49294575836,
  49429173088, 49563172943, 49696575396, 49829380440, 49961588067, 50093198269, 50224211037, 50354626361, 50484444231, 50613664635,
  50742287561, 50870312996, 50997740928, 51124571342, 51250804225, 51376439562, 51501477338, 51625917538, 51749760147, 51873005150,
  51995652530, 52117702272, 52239154360, 52360008778, 52480265510, 52599924540, 52718985852, 52837449431, 52955315261, 53072583326,
  53189253612, 53305326103, 53420800784, 53535677642, 53649956662, 53763637830, 53876721133, 53989206558, 54101094092, 54212383724,
  54323075442, 54433169234, 54542665090, 54651563000, 54759862955, 54867564945, 54974668962, 55081174998, 55187083046, 55292393100,
  55397105153, 55501219200, 55604735237, 55707653260, 55809973266, 55911695252, 56012819216, 56113345157, 56213273075, 56312602970,
  56411334843, 56509468695, 56607004530, 56703942351, 56800282161, 56896023966, 56991167770, 57085713581, 57179661405, 57273011249,
  57365763123, 57457917035, 57549472996, 57640431016, 57730791106, 57820553278, 57909717545, 57998283921, 58086252420, 58173623057,
  58260395847, 58346570806, 58432147951, 58517127300, 58601508871, 58685292682, 58768478753, 58851067104, 58933057755, 59014450727,
  59095246041, 59175443720, 59255043786, 59334046263, 59412451174, 59490258543, 59567468395, 59644080755, 59720095648, 59795513100,
  59870333137, 59944555786, 60018181073, 60091209025, 60163639670, 60235473035, 60306709147, 60377348034, 60447389724, 60516834245,
  60585681624, 60653931889, 60721585068, 60788641189, 60855100279, 60920962366, 60986227477, 61050895638, 61114966876, 61178441218,
  61241318689, 61303599314, 61365283119, 61426370128, 61486860364, 61546753851, 61606050611, 61664750666, 61722854037, 61780360743,
  61837270804, 61893584237, 61949301059, 62004421287, 62058944935, 62112872016, 62166202542, 62218936524, 62271073971, 62322614891,
  62373559290, 62423907172, 62473658539, 62522813392, 62571371730, 62619333549, 62666698843, 62713467605, 62759639824, 62805215488,
  62850194581, 62894577086, 62938362982, 62981552245, 63024144848, 63066140762, 63107539953, 63148342385, 63188548018, 63228156808,
  63267168706, 63305583661, 63343401617, 63380622513, 63417246283, 63453272858, 63488702162, 63523534115, 63557768630, 63591405615,
  63624444972, 63656886596, 63688730375, 63719976190, 63750623915, 63780673415, 63810124546, 63838977154, 63867231096, 63894886236,
  63921942448, 63948399616, 63974257635, 63999516409, 64024175850, 64048235878, 64071696419, 64094557409, 64116818789, 64138480508,
  64159542523, 64180004796, 64199867298, 64219130005, 64237792900, 64255855972, 64273319217, 64290182635, 64306446235, 64322110029,
  64337174035, 64351638277, 64365502784, 64378767590, 64391432737, 64403498269, 64414964237, 64425830694, 64436097700, 64445765318,
  64454833616, 64463302665, 64471172540, 64478443320, 64485115087, 64491187928, 64496661932, 64501537192, 64505813804, 64509491867,
  64512571483, 64515052757, 64516935796, 64518220710, 64518907611, 64518996616, 64518487841, 64517381405, 64515677428, 64513376032,
  64510477340, 64506981478, 64502888573, 64498198753, 64492912146, 64487028882, 64480549091, 64473472905, 64465800456, 64457531877,
  64448667300, 64439206857, 64429150681, 64418498905, 64407251662, 64395409083, 64382971300, 64369938444, 64356310645, 64342088032,
  64327270734, 64311858877, 64295852588, 64279251990, 64262057206, 64244268358, 64225885564, 64206908941, 64187338604, 64167174668,
  64146417253, 64125066473, 64103122442, 64080585268, 64057455057, 64033731912, 64009415930, 63984507206, 63959005832, 63932911898,
  63906225487, 63878946679, 63851075547, 63822612161, 63793556585, 63763908877, 63733669091, 63702837274, 63671413467, 63639397706,
  63606790020, 63573590432, 63539798958, 63505415608, 63470440386, 63434873289, 63398714307, 63361963422, 63324620608, 63286685830,
  63248159045, 63209040202, 63169329241, 63129026092, 63088130675, 63046642902, 63004562674, 62961889882, 62918624406, 62874766116,
  62830314872, 62785270521, 62739632897, 62693401825, 62646577114, 62599158562, 62551145953, 62502539058, 62453337634, 62403541422,
  62353150149, 62302163527, 62250581251, 62198403001, 62145628438, 62092257207, 62038288934, 61983723226, 61928559672, 61872797839,
  61816437274, 61759477504, 61701918031, 61643758336, 61584997873, 61525636073, 61465672339, 61405106046, 61343936542, 61282163143,
  61219785136, 61156801772, 61093212268, 61029015806, 60964211526, 60898798529, 60832775871, 60766142563, 60698897565, 60631039783,
  60562568067, 60493481204, 60423777911, 60353456833, 60282516529, 60210955464, 60138771997, 60065964356, 59992533933, 59918482102,
  59843810219, 59768519982, 59692613239, 59616091274, 59538955353, 59461206699, 59382846543, 59303876097, 59224296556, 59144109095,
  59063314847, 58981914951, 58899910530, 58817302688, 58734092510, 58650281037, 58565869265, 58480858225, 58395248985, 58309042485,
  58222239620, 58134841376, 58046848693, 57958262521, 57869083931, 57779313778, 57688952871, 57598002028, 57506462106, 57414333886,
  57321618129, 57228315579, 57134426960, 57039952977, 56944894346, 56849251764, 56753025879, 56656217319, 56558826724, 56460854713,
  56362301950, 56263169015, 56163456375, 56063164540, 55962293999, 55860845771, 55758819848, 55656216692, 55553036744, 55449280426,
  55344948138, 55240040260, 55134557151, 55028499150, 54921866538, 54814659612, 54706878645, 54598523891, 54489595580, 54380093922,
  54270019067, 54159371181, 54048150405, 53936356860, 53823990642, 53711051786, 53597540344, 53483456342, 53368799783, 53253570647,
  53137768888, 53021394436, 52904447196, 52786927008, 52668833728, 52550167184, 52430927180, 52311113492, 52190725871, 52069764553,
  51948230173, 51826122302, 51703440569, 51580184487, 51456353540, 51331947271, 51206965104, 51081406431, 50955271170, 50828558646,
  50701268153, 50573398952, 50444950271, 50315921303, 50186311208, 50056119211, 49925344399, 49793985824, 49662042499, 49529513507,
  49396397783, 49262694225, 49128401800, 48993519322, 48858045900, 48721980375, 48585321428, 48448067697, 48310217772, 48171770196,
  48032723585, 47893076384, 47752826985, 47611973728, 47470514900, 47328448863, 47185773791, 47042487797, 46898588936, 46754075400,
  46608945221, 46463196060, 46316825830, 46169832300, 46022213035, 45873965766, 45725087884, 45575577004, 45425430319, 45274645161,
  45123218711, 44971148044, 44818430158, 44665061927, 44511040094, 44356361311, 44201022110, 44045018900, 43888347973, 43731005452,
  43572987460, 43414289818, 43254908185, 43094838049, 42934074715, 42772613291, 42610448682, 42447575566, 42283988387, 42119681331,
  41954648376, 41788883114, 41622378811, 41455128381, 41287124348, 41118358805, 40948823375, 40778509149, 40607406652, 40435505695,
  40262795321, 40089263683, 39914897891, 39739683819, 39563605822, 39386646387, 39208785602, 39029999509, 38850827346, 38671267382,
  38491317877, 38311038670, 38130457007, 37949478467, 37768101247, 37586319258, 37404134925, 37221546389, 37038551770, 36855149167,
  36671332273, 36487103539, 36302461004, 36117402687, 35931926586, 35746026155, 35559694765, 35372939458, 35185767361, 34998157863,
  34810104105, 34621622634, 34432706559, 34243358419, 34053599903, 33863395236, 33672737274, 33481628509, 33290076368, 33098068646,
  32905602913, 32712676701, 32519287532, 32325432886, 32131115318, 31936332278, 31741076013, 31545343867, 31349138428, 31152457008,
  30955307526, 30757676601, 30559545245, 30360921398, 30161802175, 29962278270, 29762175379, 29561573785, 29360470473, 29158862388,
  28956746431, 28754119461, 28550978293, 28347319698, 28143134497, 27938425275, 27733188660, 27527421231, 27321119518, 27114279997,
  26906892902, 26698960803, 26490480014, 26281446806, 26071857366, 25861701369, 25650981370, 25439693400, 25227833399, 25015397256,
  24802380790, 24588779753, 24374589825, 24159799687, 23944411807, 23728421642, 23511824568, 23294615880, 23076790791, 22858432202,
  22639608486, 22420138299, 22200031247, 21979267045, 21757840187, 21535760455, 21313006753, 21089573282, 20865549152, 20640833164,
  20415419130, 20189300767, 19962471630, 19734925156, 19506654660, 19277670431, 19047948299, 18817481134, 18586261610, 18354300274,
  18121571437, 17888067299, 17653798559, 17418738269, 17182935611, 16946343716, 16708934317, 16470698397, 16231626668, 15991709620,
  15750958351, 15509341937, 15266850083, 15023472234, 14779197496, 14534037165, 14287957211, 14040945762, 13792990612, 13544113486,
  13294285216, 13043440399, 12791619564, 12538796218, 12284933224, 12030056419, 11774105619, 11517116223, 11259013809, 10999819551,
  10739504628, 10478048187, 10215434285, 9951638615, 9686635664, 9420406496, 9152927436, 8884173942, 8614122242, 8342739976,
  8070023055, 7795916092, 7520387196, 7243402743, 6964926927, 6684921476, 6403346524, 6120158424, 5835311648, 5548756745,
  5260452142, 4970325835, 4678315868, 4384355033, 4088369604, 3790278655, 3489993485, 3187415207, 2882437871, 2574929904,
  2264749744, 1951734522, 1635693628, 1316403110, 993589158, 666916412, 335957244, 0]

private def c172_out : List Nat :=
[0, 276847860, 553101380, 828760543, 1103825332, 1378295729, 1652171717, 1925453278, 2198140396, 2470233053,
  2741731233, 3012634918, 3282944092, 3552658738, 3821778840, 4090304381, 4358235344, 4625571714, 4892313473, 5158460606,
  5424013097, 5688970930, 5953334088, 6217102556, 6480276319, 6742855360, 7004839665, 7266229217, 7527024002, 7787224004,
  8046829208, 8305839599, 8564255162, 8822075882, 9079301745, 9335932735, 9591968838, 9847410040, 10102256326, 10356507682,
  10610164094, 10863225547, 11115692028, 11367563522, 11618840016, 11869521496, 12119607948, 12369099359, 12617995715, 12866297003,
  13114003209, 13361114320, 13607630323, 13853551205, 14098876953, 14343607554, 14587742995, 14831283263, 15074228346, 15316578230,
  15558332904, 15799492354, 16040056569, 16280025535, 16519399241, 16758177674, 16996360822, 17233948673, 17470941215, 17707338435,
  17943140322, 18178346863, 18412958047, 18646973861, 18880394294, 19113219333, 19345448967, 19577083184, 19808121971, 20038565317,
  20268413210, 20497665639, 20726322591, 20954384054, 21181850016, 21408720466, 21634995391, 21860674779, 22085758618, 22310246897,
  22534139603, 22757436724, 22980138248, 23202244162, 23423754455, 23644669114, 23864988127, 24084711482, 24303839167, 24522371170,
  24740307478, 24957648079, 25174392960, 25390542109, 25606095514, 25821053163, 26035415043, 26249181142, 26462351448, 26674925948,
  26886904630, 27098287481, 27309074490, 27519265644, 27728860931, 27937860338, 28146263853, 28354071465, 28561283161, 28767898928,
  28973918755, 29179342630, 29384170541, 29588402475, 29792038421, 29995078367, 30197522302, 30399370213, 30600622089, 30801277919,
  31001337691, 31200801394, 31399669016, 31597940546, 31795615973, 31992695286, 32189178474, 32385065526, 32580356431, 32775051179,
  32969149760, 33162652163, 33355558377, 33547868393, 33739582200, 33930699789, 34121221150, 34311146274, 34500475151, 34689207771,
  34877344126, 35064884206, 35251828003, 35438175508, 35623926712, 35809081608, 35993640186, 36177602439, 36360968359, 36543737939,
  36725911170, 36907488046, 37088468559, 37268852702, 37448640469, 37627831852, 37806426846, 37984425444, 38161827640, 38338633428,
  38514842802, 38690455757, 38865472288, 39039892389, 39213716056, 39386943283, 39559574066, 39731608401, 39903046284, 40073887710,
  40244132676, 40413781178, 40582833213, 40751288777, 40919147868, 41086410482, 41253076617, 41419146270, 41584619438, 41749496120,
  41913776313, 42077460015, 42240547225, 42403037941, 42564932161, 42726229885, 42886931110, 43047035836, 43206544062, 43365455787,
  43523771011, 43681489732, 43838611950, 43995137665, 44151066876, 44306399583, 44461135786, 44615275485, 44768818679, 44921765369,
  45074115554, 45225869234, 45377026409, 45527587079, 45677551245, 45826918905, 45975690060, 46123864710, 46271442854, 46418424492,
  46564809623, 46710598247, 46855790363, 47000385970, 47144385068, 47287787655, 47430593729, 47572803289, 47714416333, 47855432858,
  47995852863, 48135676344, 48274903298, 48413533722, 48551567612, 48689004964, 48825845773, 48962090034, 49097737741, 49232788888,
  49367243468, 49501101473, 49634362896, 49767027727, 49899095958, 50030567578, 50161442576, 50291720939, 50421402656, 50550487713,
  50678976096, 50806867791, 50934162783, 51060861057, 51186962597, 51312467387, 51437375410, 51561686651, 51685401092, 51808518717,
  51931039508, 52052963449, 52174290522, 52295020710, 52415153996, 52534690364, 52653629796, 52771972275, 52889717785, 53006866310,
  53123417833, 53239372339, 53354729811, 53469490235, 53583653596, 53697219879, 53810189070, 53922561155, 54034336121, 54145513955,
  54256094645, 54366078179, 54475464546, 54584253735, 54692445736, 54800040539, 54907038136, 55013438518, 55119241677, 55224447606,
  55329056299, 55433067750, 55536481953, 55639298904, 55741518600, 55843141037, 55944166214, 56044594128, 56144424779, 56243658166,
  56342294290, 56440333152, 56537774754, 56634619099, 56730866191, 56826516033, 56921568631, 57016023990, 57109882117, 57203143019,
  57295806704, 57387873181, 57479342458, 57570214546, 57660489456, 57750167199, 57839247788, 57927731235, 58015617554, 58102906759,
  58189598864, 58275693886, 58361191840, 58446092743, 58530396613, 58614103467, 58697213324, 58779726204, 58861642125, 58942961108,
  59023683174, 59103808344, 59183336640, 59262268084, 59340602699, 59418340508, 59495481535, 59572025804, 59647973339, 59723324165,
  59798078308, 59872235792, 59945796643, 60018760887, 60091128550, 60162899658, 60234074237, 60304652314, 60374633915, 60444019067,
  60512807796, 60581000128, 60648596090, 60715595708, 60781999008, 60847806016, 60913016757, 60977631256, 61041649538, 61105071628,
  61167897550, 61230127327, 61291760983, 61352798539, 61413240018, 61473085440, 61532334826, 61590988196, 61649045568, 61706506959,
  61763372387, 61819641867, 61875315413, 61930393039, 61984874757, 62038760578, 62092050511, 62144744564, 62196842743, 62248345053,
  62299251498, 62349562078, 62399276793, 62448395640, 62496918614, 62544845709, 62592176915, 62638912222, 62685051615, 62730595078,
  62775542592, 62819894135, 62863649683, 62906809207, 62949372677, 62991340059, 63032711315, 63073486404, 63113665280, 63153247895,
  63192234197, 63230624128, 63268417626, 63305614625, 63342215055, 63378218839, 63413625896, 63448436138, 63482649473, 63516265802,
  63549285019, 63581707013, 63613531663, 63644758842, 63675388415, 63705420238, 63734854157, 63763690028, 63791927714, 63819567089,
  63846608036, 63873050450, 63898894234, 63924139299, 63948785563, 63972832952, 63996281401, 64019130850, 64041381247, 64063032547,
  64084084712, 64104537711, 64124391519, 64143646118, 64162301495, 64180357645, 64197814567, 64214672267, 64230930757, 64246590053,
  64261650177, 64276111157, 64289973025, 64303235821, 64315899588, 64327964375, 64339430233, 64350297221, 64360565399, 64370234833,
  64379305593, 64387777752, 64395651387, 64402926579, 64409603411, 64415681972, 64421162352, 64426044645, 64430328948, 64434015361,
  64437103987, 64439594931, 64441488301, 64442784206, 64443482762, 64443584082, 64443088283, 64441995483, 64440305802, 64438019362,
  64435136286, 64431656698, 64427580724, 64422908490, 64417640124, 64411775755, 64405315512, 64398259524, 64390607922, 64382360836,
  64373518396, 64364080733, 64354047978, 64343420261, 64332197712, 64320380460, 64307968634, 64294962362, 64281361771, 64267166987,
  64252378135, 64236995339, 64221018721, 64204448401, 64187284499, 64169527131, 64151176412, 64132232455, 64112695374, 64092565286,
  64071842304, 64050526538, 64028618096, 64006117081, 63983023594, 63959337731, 63935059584, 63910189244, 63884726799, 63858672330,
  63832025915, 63804787626, 63776957531, 63748535692, 63719522166, 63689917005, 63659720254, 63628931953, 63597552136, 63565580832,
  63533018061, 63499863839, 63466118173, 63431781067, 63396852516, 63361332510, 63325221029, 63288518045, 63251223523, 63213337419,
  63174859680, 63135790246, 63096129045, 63055875998, 63015031015, 62973593996, 62931564832, 62888943402, 62845729576, 62801923213,
  62757524160, 62712532251, 62666947309, 62620769145, 62573997556, 62526632325, 62478673224, 62430120009, 62380972423, 62331230192,
  62280893028, 62229960628, 62178432670, 62126308818, 62073588716, 62020271992, 61966358253, 61911847089, 61856738068, 61801030739,
  61744724629, 61687819243, 61630314062, 61572208543, 61513502117, 61454194190, 61394284140, 61333771316, 61272655037, 61210934591,
  61148609234, 61085678185, 61022140628, 60957995708, 60893242528, 60827880149, 60761907585, 60695323800, 60628127706, 60560318157,
  60491893945, 60422853794, 60353196352, 60282920186, 60212023769, 60140505466, 60068363513, 59995599291, 59922214164, 59848209476,
  59773586913, 59698348309, 59622494938, 59546028056, 59468948877, 59391258621, 59312958492, 59234049674, 59154533334, 59074410595,
  58993682589, 58912350429, 58830415210, 58747878009, 58664739859, 58581001748, 58496664700, 58411729774, 58326197902, 58240069973,
  58153346965, 58066029811, 57978119454, 57889616957, 57800523168, 57710838890, 57620564934, 57529702152, 57438251318, 57346213188,
  57253588499, 57160377970, 57066582301, 56972202202, 56877238365, 56781691433, 56685562029, 56588850787, 56491558323, 56393685295,
  56295232279, 56196199738, 56096588178, 55996398085, 55895630470, 55794285324, 55692363106, 55589864253, 55486789184, 55383138296,
  55278911966, 55174110549, 55068734381, 54962783742, 54856258925, 54749160203, 54641487825, 54533242021, 54424422998, 54315030904,
  54205065903, 54094528136, 53983417721, 53871734754, 53759479269, 53646651316, 53533250921, 53419278087, 53304732791, 53189614989,
  53073924610, 52957661559, 52840825676, 52723416816, 52605434809, 52486879459, 52367750543, 52248047812, 52127771500, 52006922238,
  51885499599, 51763503213, 51640932596, 51517787233, 51394066670, 51269770333, 51144897618, 51019448441, 50893422131, 50766817986,
  50639635270, 50511873214, 50383531016, 50254607839, 50125102912, 49995015327, 49864344140, 49733088369, 49601247101, 49468819277,
  49335803800, 49202199642, 49068005622, 48933220854, 48797844185, 48661874302, 48525309849, 48388149424, 48250391576, 48112034929,
  47973077935, 47833518994, 47693356455, 47552588612, 47411213836, 47269230309, 47126636155, 46983429437, 46839608356, 46695170954,
  46550114904, 46404438129, 46258138409, 46111213321, 45963660606, 45815477670, 45666662138, 45517211217, 45367122254, 45216392442,
  45065018871, 44912998554, 44760328380, 44607005108, 44453025407, 44298385826, 44143082792, 43987112614, 43830471436, 43673155399,
  43515160345, 43356481955, 43197115739, 43037057025, 42876300946, 42714842432, 42552676188, 42389796685, 42226198139, 42061874558,
  41896819565, 41731026462, 41564488198, 41397197334, 41229146004, 41060325873, 40890728078, 40720343193, 40549161081, 40377170841,
  40204360688, 40030717798, 39856228120, 39680876091, 39504644291, 39327512913, 39149458129, 38971018980, 38792193761, 38612980741,
  38433378180, 38253445917, 38073211198, 37892579602, 37711549326, 37530114281, 37348276892, 37166035300, 36983387625, 36800331966,
  36616862016, 36432980226, 36248684635, 36063973262, 35878844105, 35693290618, 35507306172, 35320897810, 35134072657, 34946810103,
  34759103289, 34570968763, 34382399632, 34193398436, 34003986865, 33814129143, 33623818125, 33433056304, 33241851107, 33050190330,
  32858071542, 32665492274, 32472450049, 32278942347, 32084971723, 31890535628, 31695626308, 31500241107, 31304382613, 31108048137,
  30911245599, 30713961618, 30516177206, 30317900303, 30119128025, 29919951064, 29720195117, 29519940467, 29319184100, 29117922959,
  28916153947, 28713873922, 28511079699, 28307768048, 28103929792, 27899567514, 27694677843, 27489257358, 27283302589, 27076810012,
  26869769862, 26662184707, 26454050862, 26245364598, 26036122103, 25826313050, 25615939995, 25404998969, 25193485913, 24981396714,
  24768727192, 24555473099, 24341630115, 24127186921, 23912145985, 23696502764, 23480252634, 23263390890, 23045912745, 22827901101,
  22609424329, 22390301086, 22170540978, 21950123721, 21729043808, 21507311020, 21284904263, 21061817737, 20838140552, 20613771508,
  20388704419, 20162933000, 19936450807, 19709251277, 19481327725, 19252690440, 19023315252, 18793195031, 18562322452, 18330708061,
  18098326168, 17865168974, 17631247178, 17396533832, 17161078118, 16924833167, 16687770712, 16449881737, 16211156952, 15971586848,
  15731182523, 15489913053, 15247768143, 15004737238, 14760809444, 14515996057, 14270263047, 14023598542, 13775990337, 13527460156,
  13277978830, 13027480958, 12776007068, 12523530666, 12270014617, 12015484756, 11759880900, 11503238448, 11245482978, 10986635664,
  10726667685, 10465558188, 10203291231, 9939842506, 9675186499, 9409304276, 9142172161, 8873765611, 8604060855, 8333025534,
  8060655558, 7786895539, 7511713587, 7235076078, 6956947206, 6677288699, 6396060692, 6113219537, 5828719706, 5542511747,
  5254554088, 4964774726, 4673111703, 4379497812, 4083859327, 3786115322, 3486177096, 3183945763, 2879315371, 2572154348,
  2262321133, 1949652855, 1633958906, 1315015332, 992548324, 666222523, 335610300, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 927 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 797 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117055245 117962650 1000000 tailC_130_1024 797 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 709214972626 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    709214972626 * 907405 ^ 250 ≤ 21 * 1000000 ^ 250 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 21 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 927, (runPrimalTours 927 130 1024 250 (gsInitList180 927)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 927) (b := 130) (epsP := 1024) (s_sub_b := 797) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117055245) (bp := 117962650) (p := 907405) (q := 1000000)
    (D := 1000000000) (A := 709214972626) (B := 21) (t := 250)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 927 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 758) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 927 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 757) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 927 170 44000 2 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 757) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 927 170 44000 16 c169_out = c170_out := by
  have ha0 : runPrimalTours 927 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 927 170 44000 16 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 927 170 44000 t c169_out) (show (16 : Nat) = 14 + 2 from rfl)).trans
      ((runPrimalTours_add 927 170 44000 14 2 c169_out).trans
        ((congrArg (runPrimalTours 927 170 44000 2) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 927 171 44000 7 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 756) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_all : runPrimalTours 927 172 44000 1 c171_out = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 755) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 927 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 927 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) = 275785267 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 927 W14_D_FIN W14_EPS_172 (runCone 927 w14OuterCone c172_out) = 275785267 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 275785267 D24 (37109442 * 37109442) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 927 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 927 927 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 927 927 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 927, (gsSchedUQ24_180 927 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 927 w14OuterStages = (runPrimalTours 927 172 W14_EPS_172 1 (runPrimalTours 927 171 W14_EPS_172 7 (runPrimalTours 927 170 W14_EPS_172 16 (runPrimalTours 927 169 W14_EPS_172 3 (runPrimalTours 927 130 W14_EPS_PRE 250 (gsInitList180 927)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 927 w14OuterStages = (runPrimalTours 927 172 44000 1 (runPrimalTours 927 171 44000 7 (runPrimalTours 927 170 44000 16 (runPrimalTours 927 169 44000 3 (runPrimalTours 927 130 1024 250 (gsInitList180 927)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 927, (runPrimalTours 927 169 44000 3 (runPrimalTours 927 130 1024 250 (gsInitList180 927))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 927, (runPrimalTours 927 170 44000 16 (runPrimalTours 927 169 44000 3 (runPrimalTours 927 130 1024 250 (gsInitList180 927)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 16 h1 r hr
  have h3 : ∀ r ≤ 927, (runPrimalTours 927 171 44000 7 (runPrimalTours 927 170 44000 16 (runPrimalTours 927 169 44000 3 (runPrimalTours 927 130 1024 250 (gsInitList180 927))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 927 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 927) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 927) (le_refl 927)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 927) (le_refl 927)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 275785267 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 927 W14_D_FIN W14_EPS_172
            (runCone 927 w14OuterCone (gsSchedUQ24_180 927 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 927 W14_D_FIN W14_EPS_172 (runCone 927 w14OuterCone c172_out) := hmono_n
      _ = 275785267 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((275785267 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((37109442 * 37109442 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
