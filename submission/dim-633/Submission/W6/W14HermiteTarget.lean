import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 633` Hermite Multiplier (`gamma = 2740551 / 10000 = 274.055100`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 170x10 -> 171x2 -> 172x17` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `188352062` (`gamma_exact = 274.055016 <= 274.055100`).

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
def W14_GAMMA_NUM : Nat := 2740551
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 170 10 W14_EPS_172
  , .primal 171 2 W14_EPS_172
  , .primal 172 17 W14_EPS_172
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
[0, 1596361216, 3187670656, 4773928320, 6355134208, 7931288320, 9502390656, 11068441216, 12629440000, 14185387008,
  15736282240, 17282125696, 18822917376, 20358657280, 21889345408, 23414981760, 24935566336, 26451099136, 27961580160, 29467009408,
  30967386880, 32462712576, 33952986496, 35438208640, 36918379008, 38393497600, 39863564416, 41328579456, 42788542720, 44243454208,
  45693313920, 47138121856, 48577878016, 50012582400, 51442235008, 52866835840, 54286384896, 55700882176, 57110327680, 58514721408,
  59914063360, 61308353536, 62697591936, 64081778560, 65460913408, 66834996480, 68204027776, 69568007296, 70926935040, 72280811008,
  73629635200, 74973407616, 76312128256, 77645797120, 78974414208, 80297979520, 81616493056, 82929954816, 84238364800, 85541723008,
  86840029440, 88133284096, 89421486976, 90704638080, 91982737408, 93255784960, 94523780736, 95786724736, 97044616960, 98297457408,
  99545246080, 100787982976, 102025668096, 103258301440, 104485883008, 105708412800, 106925890816, 108138317056, 109345691520, 110548014208,
  111745285120, 112937504256, 114124671616, 115306787200, 116483851008, 117655863040, 118822823296, 119984731776, 121141588480, 122293393408,
  123440146560, 124581847936, 125718497536, 126850095360, 127976641408, 129098135680, 130214578176, 131325968896, 132432307840, 133533595008,
  134629830400, 135721014016, 136807145856, 137888225920, 138964254208, 140035230720, 141101155456, 142162028416, 143217849600, 144268619008,
  145314336640, 146355002496, 147390616576, 148421178880, 149446689408, 150467148160, 151482555136, 152492910336, 153498213760, 154498465408,
  155493665280, 156483813376, 157468909696, 158448954240, 159423947008, 160393888000, 161358777216, 162318614656, 163273400320, 164223134208,
  165167816320, 166107446656, 167042025216, 167971552000, 168896027008, 169815450240, 170729821696, 171639141376, 172543409280, 173442625408,
  174336789760, 175225902336, 176109963136, 176988972160, 177862929408, 178731834880, 179595688576, 180454490496, 181308240640, 182156939008,
  183000585600, 183839180416, 184672723456, 185501214720, 186324654208, 187143041920, 187956377856, 188764662016, 189567894400, 190366075008,
  191159203840, 191947280896, 192730306176, 193508279680, 194281201408, 195049071360, 195811889536, 196569655936, 197322370560, 198070033408,
  198812644480, 199550203776, 200282711296, 201010167040, 201732571008, 202449923200, 203162223616, 203869472256, 204571669120, 205268814208,
  205960907520, 206647949056, 207329938816, 208006876800, 208678763008, 209345597440, 210007380096, 210664110976, 211315790080, 211962417408,
  212603992960, 213240516736, 213871988736, 214498408960, 215119777408, 215736094080, 216347358976, 216953572096, 217554733440, 218150843008,
  218741900800, 219327906816, 219908861056, 220484763520, 221055614208, 221621413120, 222182160256, 222737855616, 223288499200, 223834091008,
  224374631040, 224910119296, 225440555776, 225965940480, 226486273408, 227001554560, 227511783936, 228016961536, 228517087360, 229012161408,
  229502183680, 229987154176, 230467072896, 230941939840, 231411755008, 231876518400, 232336230016, 232790889856, 233240497920, 233685054208,
  234124558720, 234559011456, 234988412416, 235412761600, 235832059008, 236246304640, 236655498496, 237059640576, 237458730880, 237852769408,
  238241756160, 238625691136, 239004574336, 239378405760, 239747185408, 240110913280, 240469589376, 240823213696, 241171786240, 241515307008,
  241853776000, 242187193216, 242515558656, 242838872320, 243157134208, 243470344320, 243778502656, 244081609216, 244379664000, 244672667008,
  244960618240, 245243517696, 245521365376, 245794161280, 246061905408, 246324597760, 246582238336, 246834827136, 247082364160, 247324849408,
  247562282880, 247794664576, 248021994496, 248244272640, 248461499008, 248673673600, 248880796416, 249082867456, 249279886720, 249471854208,
  249658769920, 249840633856, 250017446016, 250189206400, 250355915008, 250517571840, 250674176896, 250825730176, 250972231680, 251113681408,
  251250079360, 251381425536, 251507719936, 251628962560, 251745153408, 251856292480, 251962379776, 252063415296, 252159399040, 252250331008,
  252336211200, 252417039616, 252492816256, 252563541120, 252629214208, 252689835520, 252745405056, 252795922816, 252841388800, 252881803008,
  252917165440, 252947476096, 252972734976, 252992942080, 253008097408, 253018200960, 253023252736, 253023252736, 253018200960, 253008097408,
  252992942080, 252972734976, 252947476096, 252917165440, 252881803008, 252841388800, 252795922816, 252745405056, 252689835520, 252629214208,
  252563541120, 252492816256, 252417039616, 252336211200, 252250331008, 252159399040, 252063415296, 251962379776, 251856292480, 251745153408,
  251628962560, 251507719936, 251381425536, 251250079360, 251113681408, 250972231680, 250825730176, 250674176896, 250517571840, 250355915008,
  250189206400, 250017446016, 249840633856, 249658769920, 249471854208, 249279886720, 249082867456, 248880796416, 248673673600, 248461499008,
  248244272640, 248021994496, 247794664576, 247562282880, 247324849408, 247082364160, 246834827136, 246582238336, 246324597760, 246061905408,
  245794161280, 245521365376, 245243517696, 244960618240, 244672667008, 244379664000, 244081609216, 243778502656, 243470344320, 243157134208,
  242838872320, 242515558656, 242187193216, 241853776000, 241515307008, 241171786240, 240823213696, 240469589376, 240110913280, 239747185408,
  239378405760, 239004574336, 238625691136, 238241756160, 237852769408, 237458730880, 237059640576, 236655498496, 236246304640, 235832059008,
  235412761600, 234988412416, 234559011456, 234124558720, 233685054208, 233240497920, 232790889856, 232336230016, 231876518400, 231411755008,
  230941939840, 230467072896, 229987154176, 229502183680, 229012161408, 228517087360, 228016961536, 227511783936, 227001554560, 226486273408,
  225965940480, 225440555776, 224910119296, 224374631040, 223834091008, 223288499200, 222737855616, 222182160256, 221621413120, 221055614208,
  220484763520, 219908861056, 219327906816, 218741900800, 218150843008, 217554733440, 216953572096, 216347358976, 215736094080, 215119777408,
  214498408960, 213871988736, 213240516736, 212603992960, 211962417408, 211315790080, 210664110976, 210007380096, 209345597440, 208678763008,
  208006876800, 207329938816, 206647949056, 205960907520, 205268814208, 204571669120, 203869472256, 203162223616, 202449923200, 201732571008,
  201010167040, 200282711296, 199550203776, 198812644480, 198070033408, 197322370560, 196569655936, 195811889536, 195049071360, 194281201408,
  193508279680, 192730306176, 191947280896, 191159203840, 190366075008, 189567894400, 188764662016, 187956377856, 187143041920, 186324654208,
  185501214720, 184672723456, 183839180416, 183000585600, 182156939008, 181308240640, 180454490496, 179595688576, 178731834880, 177862929408,
  176988972160, 176109963136, 175225902336, 174336789760, 173442625408, 172543409280, 171639141376, 170729821696, 169815450240, 168896027008,
  167971552000, 167042025216, 166107446656, 165167816320, 164223134208, 163273400320, 162318614656, 161358777216, 160393888000, 159423947008,
  158448954240, 157468909696, 156483813376, 155493665280, 154498465408, 153498213760, 152492910336, 151482555136, 150467148160, 149446689408,
  148421178880, 147390616576, 146355002496, 145314336640, 144268619008, 143217849600, 142162028416, 141101155456, 140035230720, 138964254208,
  137888225920, 136807145856, 135721014016, 134629830400, 133533595008, 132432307840, 131325968896, 130214578176, 129098135680, 127976641408,
  126850095360, 125718497536, 124581847936, 123440146560, 122293393408, 121141588480, 119984731776, 118822823296, 117655863040, 116483851008,
  115306787200, 114124671616, 112937504256, 111745285120, 110548014208, 109345691520, 108138317056, 106925890816, 105708412800, 104485883008,
  103258301440, 102025668096, 100787982976, 99545246080, 98297457408, 97044616960, 95786724736, 94523780736, 93255784960, 91982737408,
  90704638080, 89421486976, 88133284096, 86840029440, 85541723008, 84238364800, 82929954816, 81616493056, 80297979520, 78974414208,
  77645797120, 76312128256, 74973407616, 73629635200, 72280811008, 70926935040, 69568007296, 68204027776, 66834996480, 65460913408,
  64081778560, 62697591936, 61308353536, 59914063360, 58514721408, 57110327680, 55700882176, 54286384896, 52866835840, 51442235008,
  50012582400, 48577878016, 47138121856, 45693313920, 44243454208, 42788542720, 41328579456, 39863564416, 38393497600, 36918379008,
  35438208640, 33952986496, 32462712576, 30967386880, 29467009408, 27961580160, 26451099136, 24935566336, 23414981760, 21889345408,
  20358657280, 18822917376, 17282125696, 15736282240, 14185387008, 12629440000, 11068441216, 9502390656, 7931288320, 6355134208,
  4773928320, 3187670656, 1596361216, 0]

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
[0, 228265501, 455811529, 682638084, 908745163, 1134132766, 1358800890, 1582749534, 1805978695, 2028488372,
  2250278562, 2471349263, 2691700472, 2911332186, 3130244403, 3348437120, 3565910334, 3782664042, 3998698240, 4214012926,
  4428608097, 4642483749, 4855639879, 5068076483, 5279793559, 5490791103, 5701069112, 5910627582, 6119466511, 6327585895,
  6534985731, 6741666016, 6947626747, 7152867921, 7357389535, 7561191587, 7764274074, 7966636994, 8168280344, 8369204123,
  8569408328, 8768892957, 8967658009, 9165703483, 9363029377, 9559635691, 9755522423, 9950689573, 10145137141, 10338865126,
  10531873529, 10724162350, 10915731590, 11106581249, 11296711329, 11486121831, 11674812757, 11862784109, 12050035889, 12236568100,
  12422380745, 12607473826, 12791847348, 12975501313, 13158435726, 13340650591, 13522145912, 13702921695, 13882977944, 14062314664,
  14240931861, 14418829541, 14596007710, 14772466374, 14948205540, 15123225215, 15297525405, 15471106117, 15643967359, 15816109138,
  15987531462, 16158234338, 16328217774, 16497481779, 16666026360, 16833851525, 17000957282, 17167343640, 17333010606, 17497958189,
  17662186396, 17825695235, 17988484715, 18150554842, 18311905624, 18472537068, 18632449181, 18791641970, 18950115441, 19107869600,
  19264904452, 19421220002, 19576816254, 19731693212, 19885850879, 20039289258, 20192008350, 20344008156, 20495288677, 20645849911,
  20795691856, 20944814508, 21093217864, 21240901918, 21387866662, 21534112088, 21679638185, 21824444942, 21968532345, 22111900379,
  22254549027, 22396478272, 22537688095, 22678178477, 22817949397, 22957000835, 23095332769, 23232945177, 23369838037, 23506011327,
  23641465024, 23776199106, 23910213551, 24043508336, 24176083439, 24307938839, 24439074515, 24569490446, 24699186612, 24828162993,
  24956419572, 25083956330, 25210773250, 25336870317, 25462247515, 25586904830, 25710842250, 25834059762, 25956557356, 26078335022,
  26199392752, 26319730539, 26439348377, 26558246262, 26676424191, 26793882162, 26910620175, 27026638230, 27141936331, 27256514481,
  27370372686, 27483510953, 27595929291, 27707627710, 27818606222, 27928864840, 28038403579, 28147222454, 28255321484, 28362700687,
  28469360084, 28575299697, 28680519549, 28785019664, 28888800069, 28991860790, 29094201856, 29195823296, 29296725141, 29396907423,
  29496370174, 29595113427, 29693137217, 29790441579, 29887026550, 29982892166, 30078038465, 30172465485, 30266173264, 30359161842,
  30451431257, 30542981550, 30633812760, 30723924927, 30813318091, 30901992292, 30989947570, 31077183964, 31163701513, 31249500255,
  31334580228, 31418941469, 31502584015, 31585507900, 31667713159, 31749199824, 31829967928, 31910017500, 31989348568, 32067961159,
  32145855298, 32223031007, 32299488306, 32375227212, 32450247741, 32524549905, 32598133713, 32670999172, 32743146283, 32814575046,
  32885285456, 32955277504, 33024551176, 33093106455, 33160943318, 33228061738, 33294461681, 33360143108, 33425105975, 33489350231,
  33552875818, 33615682671, 33677770717, 33739139877, 33799790063, 33859721177, 33918933114, 33977425757, 34035198980, 34092252646,
  34148586606, 34204200698, 34259094748, 34313268567, 34366721952, 34419454682, 34471466518, 34522757240, 34573326647, 34623174554,
  34672300792, 34720705209, 34768387668, 34815348053, 34861586259, 34907102195, 34951895785, 34995966967, 35039315692, 35081941925,
  35123845644, 35165026839, 35205485511, 35245221675, 35284235356, 35322526589, 35360095421, 35396941909, 35433066120, 35468468129,
  35503148021, 35537105890, 35570341839, 35602855976, 35634648420, 35665719295, 35696068733, 35725696872, 35754603857, 35782789839,
  35810254973, 35836999420, 35863023346, 35888326921, 35912910319, 35936773719, 35959917302, 35982341257, 36004045787, 36025031094,
  36045297384, 36064844862, 36083673734, 36101784206, 36119176484, 36135850774, 36151807285, 36167046225, 36181567800, 36195372213,
  36208459665, 36220830354, 36232484474, 36243422217, 36253643771, 36263149318, 36271939036, 36280013099, 36287371675, 36294014926,
  36299943008, 36305156071, 36309654261, 36313437717, 36316506571, 36318860945, 36320500952, 36321426696, 36321638273, 36321135767,
  36319919253, 36317988794, 36315344441, 36311986234, 36307914201, 36303128356, 36297628700, 36291415221, 36284487894, 36276846675,
  36268491507, 36259422315, 36249639008, 36239141477, 36227929595, 36216003217, 36203362176, 36190006286, 36175935340, 36161149109,
  36145647342, 36129429763, 36112496071, 36094845942, 36076479023, 36057394934, 36037593268, 36017073586, 35995835421, 35973878272,
  35951201605, 35927804851, 35903687404, 35878848620, 35853287813, 35827004257, 35799997180, 35772265766, 35743809149, 35714626412,
  35684716584, 35654078637, 35622711481, 35590613963, 35557784860, 35524222877, 35489926639, 35454894686, 35419125468, 35382617333,
  35345368520, 35307377148, 35268641200, 35229158506, 35188926722, 35147943293, 35106210343, 35063730039, 35020504429, 34976535399,
  34931824883, 34886374776, 34840187657, 34793264744, 34745607864, 34697218806, 34648099322, 34598251127, 34547675898, 34496375276,
  34444350863, 34391604178, 34338136750, 34283950069, 34229045587, 34173424719, 34117088842, 34060039247, 34002277235, 33943804068,
  33884620970, 33824729127, 33764129636, 33702823605, 33640812104, 33578096162, 33514676769, 33450554876, 33385731393, 33320207191,
  33253983046, 33187059748, 33119438046, 33051118647, 32982102217, 32912389380, 32841981392, 32770880027, 32699085650, 32626598696,
  32553419442, 32479548119, 32404985033, 32329730325, 32253784090, 32177147109, 32099819377, 32021800842, 31943091404, 31863690915,
  31783599177, 31702815942, 31621341044, 31539174131, 31456314801, 31372762597, 31288517148, 31203577887, 31117944192, 31031615529,
  30944591159, 30856870729, 30768453528, 30679338632, 30589525055, 30499011748, 30407797597, 30315881582, 30223262452, 30129938888,
  30035909499, 29941172821, 29845727489, 29749571887, 29652704319, 29555123010, 29456826364, 29357812575, 29258079346, 29157624711,
  29056446515, 28954542333, 28851909960, 28748546743, 28644450323, 28539617787, 28434046407, 28327733254, 28220675263, 28112869268,
  28004311943, 27894999790, 27784929192, 27674096380, 27562497424, 27450128243, 27336984537, 27223062010, 27108355972, 26992861525,
  26876573550, 26759486693, 26641595348, 26522893644, 26403375422, 26283034221, 26161863249, 26039855448, 25917003261, 25793298715,
  25668733381, 25543298331, 25416984085, 25289780554, 25161676969, 25032661833, 24902722728, 24771846248, 24640017842, 24507221613,
  24373440076, 24238653788, 24102840906, 23965976520, 23828030932, 23689609695, 23550720733, 23411350666, 23271480509, 23131118204,
  22990260871, 22848999204, 22707158904, 22564820256, 22421980249, 22278635829, 22134783902, 21990421329, 21845544929, 21700151475,
  21554231793, 21407788469, 21260818136, 21113317376, 20965282723, 20816710656, 20667591414, 20517927569, 20367715439, 20216951299,
  20065631341, 19913745243, 19761295564, 19608278340, 19454689515, 19300524981, 19145780563, 18990452017, 18834535028, 18678018281,
  18520904249, 18363188394, 18204866098, 18045932660, 17886383299, 17726300921, 17565753904, 17404560909, 17242731549, 17080245545,
  16917097397, 16753296892, 16588822942, 16423669753, 16257926443, 16091491818, 15924359698, 15756523807, 15587977708, 15418714845,
  15248728540, 15078029091, 14906592336, 14734411153, 14561478226, 14387804109, 14213363123, 14038147477, 13862167880, 13685397394,
  13507885212, 13329584475, 13150466927, 12970523563, 12789745106, 12608122059, 12425665532, 12242344613, 12058149022, 11873068217,
  11687091319, 11500229639, 11312449162, 11123738033, 10934084063, 10743508994, 10551983675, 10359442725, 10165926691, 9971409100,
  9775852838, 9579283765, 9381641720, 9182962127, 8983170590, 8782288311, 8580286498, 8377144328, 8172845892, 7967366916,
  7760681922, 7552772014, 7343613557, 7133182052, 6921453773, 6708396411, 6494005928, 6278226994, 6061027780, 5842374728,
  5622232104, 5400561713, 5177323776, 4952474737, 4725969171, 4497757739, 4267798994, 4036021074, 3802362179, 3566755281,
  3329126859, 3089396223, 2847474947, 2603264471, 2356659233, 2107528139, 1855730225, 1601103387, 1343458041, 1082571665,
  818172599, 549929064, 277420595, 0]

private def eVec130 : List Nat :=
[0, 6818720, 13622444, 20411029, 27184335, 33942220, 40684544, 47411169, 54121955, 60816766,
  67495463, 74157910, 80803971, 87433512, 94046398, 100642496, 107221672, 113783794, 120328732, 126856354,
  133366531, 139859132, 146334030, 152791098, 159230206, 165651231, 172054046, 178438525, 184804546, 191151985,
  197480719, 203790626, 210081586, 216353477, 222606182, 228839580, 235053553, 241247985, 247422759, 253577759,
  259712870, 265827978, 271922969, 277997732, 284052153, 290086121, 296099527, 302092261, 308064214, 314015278,
  319945345, 325854310, 331742066, 337608508, 343453533, 349277037, 355078917, 360859072, 366617401, 372353803,
  378068179, 383760431, 389430460, 395078170, 400703464, 406306246, 411886423, 417443899, 422978583, 428490381,
  433979203, 439444957, 444887553, 450306903, 455702917, 461075509, 466424592, 471750079, 477051886, 482329928,
  487584121, 492814383, 498020631, 503202785, 508360764, 513494488, 518603878, 523688857, 528749347, 533785272,
  538796555, 543783123, 548744901, 553681815, 558593793, 563480763, 568342655, 573179397, 577990922, 582777160,
  587538042, 592273503, 596983476, 601667896, 606326697, 610959815, 615567189, 620148754, 624704451, 629234216,
  633737992, 638215718, 642667336, 647092787, 651492016, 655864966, 660211581, 664531806, 668825588, 673092874,
  677333611, 681547747, 685735232, 689896015, 694030048, 698137281, 702217667, 706271160, 710297713, 714297280,
  718269818, 722215283, 726133631, 730024821, 733888811, 737725561, 741535031, 745317183, 749071978, 752799379,
  756499350, 760171855, 763816859, 767434328, 771024230, 774586532, 778121202, 781628209, 785107524, 788559118,
  791982962, 795379029, 798747292, 802087726, 805400304, 808685004, 811941801, 815170673, 818371597, 821544554,
  824689523, 827806484, 830895418, 833956308, 836989137, 839993887, 842970545, 845919095, 848839522, 851731815,
  854595960, 857431946, 860239762, 863019397, 865770843, 868494091, 871189133, 873855962, 876494571, 879104955,
  881687110, 884241031, 886766714, 889264158, 891733359, 894174318, 896587033, 898971505, 901327735, 903655724,
  905955476, 908226992, 910470277, 912685335, 914872172, 917030793, 919161205, 921263415, 923337431, 925383262,
  927400917, 929390406, 931351739, 933284928, 935189985, 937066922, 938915752, 940736489, 942529148, 944293744,
  946030292, 947738809, 949419312, 951071818, 952696346, 954292913, 955861541, 957402248, 958915055, 960399984,
  961857056, 963286294, 964687719, 966061357, 967407230, 968725364, 970015783, 971278513, 972513581, 973721013,
  974900836, 976053079, 977177770, 978274937, 979344611, 980386820, 981401596, 982388969, 983348971, 984281633,
  985186989, 986065071, 986915912, 987739547, 988536009, 989305334, 990047557, 990762713, 991450842, 992111980,
  992746167, 993353445, 993933853, 994487435, 995014234, 995514293, 995987659, 996434377, 996854494, 997248057,
  997615116, 997955720, 998269918, 998557762, 998819303, 999054595, 999263690, 999446642, 999603507, 999734339,
  999839194, 999918131, 999971205, 999998475, 1000000000, 999975839, 999926053, 999850701, 999749845, 999623546,
  999471868, 999294872, 999092623, 998865184, 998612619, 998334993, 998032373, 997704823, 997352410, 996975201,
  996573263, 996146664, 995695471, 995219754, 994719581, 994195022, 993646146, 993073023, 992475724, 991854319,
  991208880, 990539478, 989846184, 989129072, 988388213, 987623679, 986835545, 986023882, 985188765, 984330268,
  983448464, 982543428, 981615233, 980663956, 979689671, 978692453, 977672377, 976629519, 975563955, 974475760,
  973365011, 972231785, 971076157, 969898204, 968698003, 967475631, 966231164, 964964681, 963676258, 962365972,
  961033902, 959680124, 958304716, 956907757, 955489324, 954049494, 952588347, 951105960, 949602410, 948077778,
  946532139, 944965574, 943378160, 941769975, 940141099, 938491608, 936821583, 935131101, 933420240, 931689080,
  929937698, 928166173, 926374583, 924563008, 922731524, 920880211, 919009148, 917118411, 915208080, 913278233,
  911328948, 909360303, 907372376, 905365246, 903338990, 901293686, 899229412, 897146246, 895044265, 892923548,
  890784171, 888626212, 886449749, 884254858, 882041618, 879810105, 877560459, 875292821, 873007328, 870704117,
  868383326, 866045090, 863689542, 861316816, 858927043, 856520356, 854096884, 851656756, 849200100, 846727044,
  844237714, 841732234, 839210729, 836673323, 834120138, 831551294, 828966913, 826367114, 823752016, 821121736,
  818476391, 815816097, 813140969, 810451121, 807746666, 805027717, 802294385, 799546781, 796785014, 794009194,
  791219429, 788415825, 785598490, 782767529, 779923046, 777065147, 774193933, 771309508, 768411973, 765501428,
  762577975, 759641712, 756692737, 753731149, 750757045, 747770521, 744771672, 741760593, 738737379, 735702122,
  732654916, 729595852, 726525021, 723442514, 720348421, 717242831, 714125832, 710997512, 707857958, 704707257,
  701545494, 698372754, 695189123, 691994683, 688789518, 685573710, 682347341, 679110492, 675863245, 672605678,
  669337872, 666059905, 662771856, 659473801, 656165818, 652847983, 649520372, 646183060, 642836122, 639479632,
  636113663, 632738289, 629353581, 625959611, 622556451, 619144171, 615722842, 612292533, 608853312, 605405250,
  601948413, 598482870, 595008687, 591525930, 588034666, 584534960, 581026877, 577510481, 573985837, 570453007,
  566912056, 563363044, 559806035, 556241089, 552668269, 549087633, 545499244, 541903159, 538299439, 534688142,
  531069326, 527443049, 523809369, 520168342, 516520026, 512864476, 509201747, 505531895, 501854976, 498171042,
  494480148, 490782349, 487077695, 483366242, 479648041, 475929840, 472211639, 468493438, 464775237, 461057036,
  457338835, 453620634, 449902433, 446184232, 442466031, 438747830, 435029629, 431311428, 427593227, 423875026,
  420156825, 416438624, 412720422, 409002220, 405284018, 401565816, 397847614, 394129412, 390411210, 386693008,
  382974806, 379256604, 375538402, 371820200, 368101998, 364383796, 360665594, 356947392, 353229190, 349510988,
  345792786, 342074584, 338356382, 334638180, 330919978, 327201776, 323483574, 319765372, 316047170, 312328968,
  308610766, 304892564, 301174362, 297456160, 293737958, 290019756, 286301554, 282583352, 278865150, 275146948,
  271428746, 267710544, 263992342, 260274140, 256555938, 252837736, 249119534, 245401332, 241683130, 237964928,
  234246726, 230528524, 226810322, 223092120, 219373918, 215655716, 211937514, 208219312, 204501110, 200782908,
  197064706, 193346504, 189628302, 185910100, 182191898, 178473696, 174755494, 171037292, 167319090, 163600888,
  159882686, 156164484, 152446282, 148728080, 145009878, 141291676, 137573474, 133855272, 130137070, 126418868,
  122700666, 118982464, 115264262, 111546060, 107827858, 104109656, 100391454, 96673252, 92955050, 89236848,
  85518646, 81800444, 78082242, 74364040, 70645838, 66927636, 63209434, 59491232, 55773030, 52054828,
  48336626, 44618424, 40900222, 37182020, 33463818, 29745616, 26027414, 22309212, 18591010, 14872808,
  11154606, 7436404, 3718202, 0]

private def u130 : List Nat :=
[0, 228265502, 455811530, 682638085, 908745164, 1134132767, 1358800891, 1582749535, 1805978696, 2028488373,
  2250278563, 2471349264, 2691700473, 2911332187, 3130244404, 3348437121, 3565910335, 3782664043, 3998698241, 4214012927,
  4428608098, 4642483750, 4855639880, 5068076484, 5279793560, 5490791104, 5701069113, 5910627583, 6119466512, 6327585896,
  6534985732, 6741666017, 6947626748, 7152867922, 7357389536, 7561191588, 7764274075, 7966636995, 8168280345, 8369204125,
  8569408330, 8768892959, 8967658011, 9165703485, 9363029379, 9559635693, 9755522425, 9950689575, 10145137143, 10338865128,
  10531873531, 10724162352, 10915731592, 11106581251, 11296711331, 11486121833, 11674812759, 11862784111, 12050035891, 12236568102,
  12422380747, 12607473828, 12791847350, 12975501315, 13158435728, 13340650593, 13522145914, 13702921697, 13882977946, 14062314666,
  14240931863, 14418829543, 14596007712, 14772466376, 14948205542, 15123225217, 15297525407, 15471106119, 15643967361, 15816109140,
  15987531464, 16158234340, 16328217776, 16497481782, 16666026363, 16833851528, 17000957285, 17167343643, 17333010609, 17497958192,
  17662186399, 17825695238, 17988484718, 18150554845, 18311905627, 18472537071, 18632449184, 18791641973, 18950115444, 19107869603,
  19264904455, 19421220005, 19576816257, 19731693215, 19885850882, 20039289261, 20192008353, 20344008159, 20495288680, 20645849914,
  20795691859, 20944814511, 21093217867, 21240901921, 21387866665, 21534112091, 21679638188, 21824444945, 21968532348, 22111900382,
  22254549030, 22396478275, 22537688098, 22678178480, 22817949400, 22957000838, 23095332772, 23232945180, 23369838040, 23506011330,
  23641465027, 23776199109, 23910213554, 24043508339, 24176083442, 24307938842, 24439074518, 24569490449, 24699186615, 24828162997,
  24956419576, 25083956334, 25210773254, 25336870321, 25462247519, 25586904834, 25710842254, 25834059766, 25956557360, 26078335026,
  26199392756, 26319730543, 26439348381, 26558246266, 26676424195, 26793882166, 26910620179, 27026638234, 27141936335, 27256514485,
  27370372690, 27483510957, 27595929295, 27707627714, 27818606226, 27928864844, 28038403583, 28147222458, 28255321488, 28362700691,
  28469360088, 28575299701, 28680519553, 28785019668, 28888800073, 28991860794, 29094201860, 29195823300, 29296725145, 29396907427,
  29496370178, 29595113431, 29693137221, 29790441583, 29887026554, 29982892170, 30078038469, 30172465489, 30266173268, 30359161846,
  30451431261, 30542981554, 30633812764, 30723924931, 30813318095, 30901992296, 30989947574, 31077183968, 31163701517, 31249500259,
  31334580232, 31418941473, 31502584019, 31585507904, 31667713163, 31749199828, 31829967932, 31910017504, 31989348572, 32067961163,
  32145855302, 32223031011, 32299488310, 32375227216, 32450247745, 32524549909, 32598133717, 32670999176, 32743146287, 32814575050,
  32885285460, 32955277508, 33024551180, 33093106459, 33160943322, 33228061742, 33294461685, 33360143112, 33425105979, 33489350235,
  33552875822, 33615682675, 33677770721, 33739139881, 33799790067, 33859721181, 33918933118, 33977425761, 34035198984, 34092252650,
  34148586610, 34204200702, 34259094752, 34313268571, 34366721956, 34419454686, 34471466522, 34522757244, 34573326651, 34623174558,
  34672300796, 34720705213, 34768387672, 34815348057, 34861586263, 34907102199, 34951895789, 34995966971, 35039315696, 35081941929,
  35123845648, 35165026843, 35205485515, 35245221679, 35284235360, 35322526593, 35360095425, 35396941913, 35433066124, 35468468133,
  35503148025, 35537105894, 35570341843, 35602855980, 35634648424, 35665719299, 35696068737, 35725696876, 35754603861, 35782789843,
  35810254977, 35836999424, 35863023350, 35888326925, 35912910323, 35936773723, 35959917306, 35982341261, 36004045791, 36025031098,
  36045297388, 36064844866, 36083673738, 36101784210, 36119176488, 36135850778, 36151807289, 36167046229, 36181567804, 36195372217,
  36208459669, 36220830358, 36232484478, 36243422221, 36253643775, 36263149322, 36271939040, 36280013103, 36287371679, 36294014930,
  36299943012, 36305156075, 36309654265, 36313437721, 36316506575, 36318860949, 36320500956, 36321426700, 36321638277, 36321135771,
  36319919257, 36317988798, 36315344445, 36311986238, 36307914205, 36303128360, 36297628704, 36291415225, 36284487898, 36276846679,
  36268491511, 36259422319, 36249639012, 36239141481, 36227929599, 36216003221, 36203362180, 36190006290, 36175935344, 36161149113,
  36145647346, 36129429767, 36112496075, 36094845946, 36076479027, 36057394938, 36037593272, 36017073590, 35995835425, 35973878276,
  35951201609, 35927804855, 35903687408, 35878848624, 35853287817, 35827004261, 35799997184, 35772265770, 35743809153, 35714626416,
  35684716588, 35654078641, 35622711485, 35590613967, 35557784864, 35524222881, 35489926643, 35454894690, 35419125472, 35382617337,
  35345368524, 35307377152, 35268641204, 35229158510, 35188926726, 35147943297, 35106210347, 35063730043, 35020504433, 34976535403,
  34931824887, 34886374780, 34840187661, 34793264748, 34745607868, 34697218810, 34648099326, 34598251131, 34547675902, 34496375280,
  34444350867, 34391604182, 34338136754, 34283950073, 34229045591, 34173424723, 34117088846, 34060039251, 34002277239, 33943804072,
  33884620974, 33824729131, 33764129640, 33702823609, 33640812108, 33578096166, 33514676773, 33450554880, 33385731397, 33320207195,
  33253983050, 33187059752, 33119438050, 33051118651, 32982102221, 32912389384, 32841981396, 32770880031, 32699085654, 32626598700,
  32553419446, 32479548123, 32404985037, 32329730329, 32253784094, 32177147112, 32099819380, 32021800845, 31943091407, 31863690918,
  31783599180, 31702815945, 31621341047, 31539174134, 31456314804, 31372762600, 31288517151, 31203577890, 31117944195, 31031615532,
  30944591162, 30856870732, 30768453531, 30679338635, 30589525058, 30499011751, 30407797600, 30315881585, 30223262455, 30129938891,
  30035909502, 29941172824, 29845727492, 29749571890, 29652704322, 29555123013, 29456826367, 29357812578, 29258079349, 29157624714,
  29056446518, 28954542336, 28851909963, 28748546746, 28644450326, 28539617790, 28434046410, 28327733257, 28220675266, 28112869271,
  28004311946, 27894999793, 27784929195, 27674096383, 27562497427, 27450128246, 27336984540, 27223062013, 27108355975, 26992861528,
  26876573553, 26759486696, 26641595351, 26522893647, 26403375425, 26283034224, 26161863252, 26039855451, 25917003264, 25793298718,
  25668733384, 25543298334, 25416984088, 25289780557, 25161676972, 25032661836, 24902722731, 24771846251, 24640017845, 24507221615,
  24373440078, 24238653790, 24102840908, 23965976522, 23828030934, 23689609697, 23550720735, 23411350668, 23271480511, 23131118206,
  22990260873, 22848999206, 22707158906, 22564820258, 22421980251, 22278635831, 22134783904, 21990421331, 21845544931, 21700151477,
  21554231795, 21407788471, 21260818138, 21113317378, 20965282725, 20816710658, 20667591416, 20517927571, 20367715441, 20216951301,
  20065631343, 19913745245, 19761295566, 19608278342, 19454689517, 19300524983, 19145780565, 18990452019, 18834535030, 18678018283,
  18520904251, 18363188396, 18204866100, 18045932662, 17886383301, 17726300923, 17565753906, 17404560911, 17242731551, 17080245547,
  16917097399, 16753296894, 16588822944, 16423669755, 16257926445, 16091491820, 15924359700, 15756523809, 15587977710, 15418714847,
  15248728542, 15078029093, 14906592338, 14734411155, 14561478228, 14387804111, 14213363124, 14038147478, 13862167881, 13685397395,
  13507885213, 13329584476, 13150466928, 12970523564, 12789745107, 12608122060, 12425665533, 12242344614, 12058149023, 11873068218,
  11687091320, 11500229640, 11312449163, 11123738034, 10934084064, 10743508995, 10551983676, 10359442726, 10165926692, 9971409101,
  9775852839, 9579283766, 9381641721, 9182962128, 8983170591, 8782288312, 8580286499, 8377144329, 8172845893, 7967366917,
  7760681923, 7552772015, 7343613558, 7133182053, 6921453774, 6708396412, 6494005929, 6278226995, 6061027781, 5842374729,
  5622232105, 5400561714, 5177323777, 4952474738, 4725969172, 4497757740, 4267798995, 4036021075, 3802362180, 3566755282,
  3329126860, 3089396224, 2847474948, 2603264472, 2356659234, 2107528140, 1855730226, 1601103388, 1343458042, 1082571666,
  818172600, 549929065, 277420596, 0]

private def c170_out : List Nat :=
[0, 191242420, 381883862, 571924298, 761363701, 950202045, 1138439304, 1326075454, 1513110472, 1699544334,
  1885377019, 2070608505, 2255238773, 2439267803, 2622695577, 2805522078, 2987747288, 3169371193, 3350393777, 3530815027,
  3710634929, 3889853472, 4068470644, 4246486435, 4423900835, 4600713836, 4776925430, 4952535610, 5127544370, 5301951705,
  5475757610, 5648962082, 5821565118, 5993566715, 6164966873, 6335765590, 6505962867, 6675558705, 6844553105, 7012946070,
  7180737603, 7347927708, 7514516389, 7680503651, 7845889499, 8010673940, 8174856981, 8338438629, 8501418892, 8663797779,
  8825575298, 8986751459, 9147326272, 9307299746, 9466671893, 9625442723, 9783612247, 9941180476, 10098147421, 10254513095,
  10410277509, 10565440675, 10720002605, 10873963311, 11027322804, 11180081097, 11332238201, 11483794128, 11634748889, 11785102495,
  11934854957, 12084006286, 12232556491, 12380505582, 12527853568, 12674600458, 12820746259, 12966290978, 13111234622, 13255577196,
  13399318705, 13542459153, 13684998543, 13826936876, 13968274153, 14109010374, 14249145536, 14388679636, 14527612669, 14665944629,
  14803675509, 14940805298, 15077333986, 15213261559, 15348588002, 15483313298, 15617437428, 15750960370, 15883882100, 16016202592,
  16147921816, 16279039741, 16409556333, 16539471553, 16668785362, 16797497715, 16925608566, 17053117863, 17180025553, 17306331577,
  17432035873, 17557138374, 17681639010, 17805537706, 17928834381, 18051528949, 18173621321, 18295111400, 18415999084, 18536284265,
  18655966828, 18775046652, 18893523608, 19011397560, 19128668363, 19245335864, 19361399899, 19476860315, 19591716968, 19705969724,
  19819618462, 19932663069, 20045103441, 20156939482, 20268171103, 20378798225, 20488820776, 20598238690, 20707051911, 20815260389,
  20922864081, 21029862951, 21136256971, 21242046118, 21347230376, 21451809736, 21555784195, 21659153756, 21761918428, 21864078225,
  21965633167, 22066583280, 22166928597, 22266669155, 22365804997, 22464336169, 22562262724, 22659584719, 22756302215, 22852415277,
  22947923974, 23042828381, 23137128574, 23230824635, 23323916650, 23416404706, 23508288896, 23599569315, 23690246061, 23780319237,
  23869788947, 23958655298, 24046918399, 24134578365, 24221635311, 24308089353, 24393940610, 24479189203, 24563835255, 24647878891,
  24731320236, 24814159418, 24896396566, 24978031809, 25059065278, 25139497105, 25219327423, 25298556364, 25377184063, 25455210653,
  25532636268, 25609461043, 25685685112, 25761308609, 25836331667, 25910754419, 25984576998, 26057799536, 26130422163, 26202445010,
  26273868205, 26344691875, 26414916147, 26484541144, 26553566989, 26621993803, 26689821704, 26757050812, 26823681249, 26889713135,
  26955146587, 27019981718, 27084218639, 27147857456, 27210898272, 27273341186, 27335186296, 27396433695, 27457083472, 27517135712,
  27576590493, 27635447890, 27693707973, 27751370805, 27808436444, 27864904944, 27920776351, 27976050706, 28030728045, 28084808395,
  28138291778, 28191178210, 28243467700, 28295160252, 28346255861, 28396754515, 28446656193, 28495960866, 28544668497, 28592779041,
  28640292443, 28687208639, 28733527555, 28779249109, 28824373207, 28868899746, 28912828612, 28956159681, 28998892818, 29041027875,
  29082564693, 29123503100, 29163842913, 29203583934, 29242725953, 29281268746, 29319212074, 29356555685, 29393299310, 29429442666,
  29464985453, 29499927355, 29534268039, 29568007153, 29601144328, 29633679176, 29665611289, 29696940238, 29727665575, 29757786829,
  29787303507, 29816215091, 29844521041, 29872220789, 29899313741, 29925799275, 29951676741, 29976945457, 30001604710, 30025653754,
  30049091808, 30071918052, 30094131629, 30115731639, 30136717138, 30157087135, 30176840589, 30195976405, 30214493430, 30232390447,
  30249666171, 30266319241, 30282348211, 30297751541, 30312527582, 30326674552, 30340193870, 30353086938, 30365355499, 30377001448,
  30388026113, 30398430804, 30408216786, 30417385332, 30425937696, 30433875114, 30441198804, 30447909939, 30454009699, 30459499247,
  30464379726, 30468652262, 30472317934, 30475377778, 30477832863, 30479684295, 30480933052, 30481580066, 30481626361, 30481072914,
  30479920711, 30478170860, 30475824252, 30472881732, 30469344153, 30465212407, 30460487309, 30455169656, 30449260224, 30442759771,
  30435669036, 30427988768, 30419719696, 30410862501, 30401417842, 30391386392, 30380768802, 30369565766, 30357777897, 30345405691,
  30332449688, 30318910409, 30304788904, 30290085192, 30274799764, 30258933090, 30242485621, 30225457786, 30207849992, 30189662626,
  30170896054, 30151550586, 30131626544, 30111124229, 30090043920, 30068385875, 30046150328, 30023337456, 29999947448, 29975980472,
  29951436672, 29926316170, 29900619025, 29874345311, 29847495079, 29820068355, 29792065142, 29763485417, 29734329132, 29704596215,
  29674286527, 29643399945, 29611936320, 29579895476, 29547277210, 29514081293, 29480307985, 29445957947, 29411030768, 29375526096,
  29339443464, 29302782373, 29265542385, 29227722941, 29189323451, 29150343852, 29110783487, 29070641667, 29029917668, 28988610734,
  28946720075, 28904244865, 28861184344, 28817537615, 28773303743, 28728481757, 28683070752, 28637069679, 28590477448, 28543293038,
  28495515277, 28447143289, 28398175926, 28348611881, 28298449803, 28247688293, 28196325904, 28144361264, 28091792827, 28038618994,
  27984838115, 27930448485, 27875448476, 27819836268, 27763609983, 27706767683, 27649307567, 27591227675, 27532525673, 27473199479,
  27413246867, 27352665407, 27291452835, 27229606545, 27167124155, 27104002860, 27040239996, 26975832745, 26910778182, 26845073306,
  26778714992, 26711699981, 26644024923, 26575686348, 26506680663, 26437004156, 26366652946, 26295623150, 26223910584, 26151510899,
  26078419576, 26004631910, 25930142999, 25854947736, 25779040787, 25702416581, 25625069290, 25546992875, 25468180908, 25388626637,
  25308322952, 25227262352, 25145436904, 25062838200, 24979457299, 24895284691, 24810310147, 24724522665, 24637910350, 24550460257,
  24462158198, 24372988458, 24282933443, 24191973145, 24100083490, 24007806034, 23915139037, 23822142338, 23728843183, 23635147151,
  23541052439, 23446552958, 23351651133, 23256345105, 23160632994, 23064512899, 22967978513, 22871032287, 22773672260, 22675896451,
  22577702858, 22479084935, 22380036053, 22280563254, 22180673665, 22080346675, 21979575425, 21878376462, 21776742895, 21674677263,
  21572201255, 21469279096, 21365903642, 21262077385, 21157807752, 21053082538, 20947899313, 20842255609, 20736148948, 20629576810,
  20522541750, 20415041218, 20307067461, 20198617823, 20089694892, 19980295980, 19870429006, 19760080589, 19649231741, 19537890402,
  19426053687, 19313812290, 19200991907, 19087672821, 18973852017, 18859526440, 18744692991, 18629348529, 18513489869, 18397113782,
  18280211089, 18162784375, 18044830268, 17926345347, 17807326142, 17687769129, 17567664542, 17447014951, 17325816670, 17204065970,
  17081759038, 16958885549, 16835448058, 16711442596, 16586865104, 16461711469, 16335977511, 16209658982, 16082751562, 15955243932,
  15827138560, 15698430903, 15569116337, 15439190157, 15308647576, 15177571495, 15046030287, 14913842608, 14781018064, 14647536370,
  14513392021, 14378594797, 14243123603, 14106972640, 13970231018, 13832797538, 13694666012, 13555830157, 13416283528, 13276019562,
  13135031574, 12993329853, 12850890229, 12707705572, 12563768556, 12419089728, 12273643399, 12127421769, 11980435537, 11832657755,
  11684137605, 11534828218, 11384701327, 11233747916, 11081958695, 10929324155, 10775855394, 10621521488, 10466312142, 10310216801,
  10153224571, 9995346748, 9836549302, 9676820361, 9516147719, 9354553101, 9192007339, 9028445030, 8863906703, 8698365865,
  8531785379, 8364191082, 8195522790, 8025815902, 7854995996, 7683084246, 7510051831, 7335877898, 7160546504, 6984033343,
  6806312900, 6627366240, 6447169688, 6265698702, 6082929510, 5898829752, 5713395339, 5526570884, 5338324496, 5148622551,
  4957429243, 4764706300, 4570413856, 4374508264, 4176943996, 3977671601, 3776649506, 3573805707, 3369078248, 3162399921,
  2953697000, 2742888559, 2529885897, 2314590127, 2096895299, 1876669840, 1653772188, 1428039474, 1199281088, 967273078,
  731741634, 492351396, 248674736, 0]

private def c171_out : List Nat :=
[0, 190190860, 379784348, 568780444, 757179128, 944980381, 1132184186, 1318790525, 1504799382, 1690210741,
  1875024588, 2059240908, 2242859689, 2425880918, 2608304584, 2790130676, 2971359184, 3151990099, 3332023413, 3511459118,
  3690297208, 3868537676, 4046180518, 4223225729, 4399673306, 4575523246, 4750775547, 4925430208, 5099487228, 5272946608,
  5445808348, 5618072450, 5789738916, 5960807750, 6131278954, 6301152533, 6470428492, 6639106837, 6807187574, 6974670709,
  7141556250, 7307844205, 7473534582, 7638627391, 7803122641, 7967020342, 8130320504, 8293023138, 8455128256, 8616635869,
  8777545989, 8937858629, 9097573801, 9256691518, 9415211793, 9573134639, 9730460070, 9887188099, 10043318739, 10198852004,
  10353787907, 10508126462, 10661867682, 10815011580, 10967558170, 11119507464, 11270859474, 11421614213, 11571771693, 11721331925,
  11870294920, 12018660688, 12166429240, 12313600584, 12460174730, 12606151685, 12751531455, 12896314048, 13040499468, 13184087720,
  13327078806, 13469472729, 13611269490, 13752469088, 13893071522, 14033076789, 14172484884, 14311295801, 14449509532, 14587126067,
  14724145396, 14860567505, 14996392378, 15131619999, 15266250348, 15400283403, 15533719140, 15666557533, 15798798552, 15930442165,
  16061488337, 16191937030, 16321788204, 16451041814, 16579697812, 16707756148, 16835216766, 16962079608, 17088344612, 17214011710,
  17339080831, 17463551900, 17587424835, 17710699551, 17833375956, 17955453954, 18076933443, 18197814314, 18318096452, 18437779735,
  18556864034, 18675349212, 18793235124, 18910521616, 19027208525, 19143295697, 19258782987, 19373670261, 19487957396, 19601644278,
  19714730801, 19827216868, 19939102388, 20050387279, 20161071466, 20271154882, 20380637468, 20489519170, 20597799942, 20705479746,
  20812558549, 20919036326, 21024913056, 21130188727, 21234863331, 21338936867, 21442409339, 21545280757, 21647551137, 21749220499,
  21850288871, 21950756286, 22050622781, 22149888397, 22248553181, 22346617184, 22444080461, 22540943072, 22637205081, 22732866555,
  22827927565, 22922388186, 23016248497, 23109508580, 23202168521, 23294228407, 23385688331, 23476548388, 23566808675, 23656469292,
  23745530342, 23833991932, 23921854169, 24009117163, 24095781025, 24181845868, 24267311807, 24352178960, 24436447444, 24520117380,
  24603188888, 24685662090, 24767537109, 24848814069, 24929493095, 25009574311, 25089057843, 25167943817, 25246232359, 25323923594,
  25401017649, 25477514649, 25553414720, 25628717986, 25703424571, 25777534599, 25851048192, 25923965472, 25996286559, 26068011572,
  26139140628, 26209673843, 26279611331, 26348953204, 26417699572, 26485850546, 26553406240, 26620366766, 26686732231, 26752502741,
  26817678397, 26882259297, 26946245535, 27009637202, 27072434388, 27134637177, 27196245650, 27257259883, 27317679947, 27377505907,
  27436737825, 27495375756, 27553419751, 27610869854, 27667726104, 27723988534, 27779657171, 27834732035, 27889213140, 27943100494,
  27996394098, 28049093949, 28101200033, 28152712331, 28203630815, 28253955449, 28303686188, 28352822980, 28401365762, 28449314464,
  28496669004, 28543429293, 28589595231, 28635166709, 28680143605, 28724525788, 28768313118, 28811505440, 28854102589, 28896104388,
  28937510646, 28978321161, 29018535716, 29058154082, 29097176016, 29135601258, 29173429536, 29210660562, 29247294030, 29283329621,
  29318766996, 29353605800, 29387845659, 29421486181, 29454526955, 29486967548, 29518807509, 29550046364, 29580683617, 29610718749,
  29640151215, 29668980446, 29697205847, 29724826794, 29751842635, 29778252688, 29804056240, 29829252544, 29853840819, 29877820246,
  29901189968, 29923949087, 29946096661, 29967631701, 29988553169, 30008859973, 30028550965, 30047624932, 30066080595, 30083916598,
  30101131503, 30117723778, 30133691783, 30149033747, 30163751074, 30177845148, 30191317337, 30204169349, 30216403042, 30228019711,
  30239020633, 30249407042, 30259180179, 30268341266, 30276891507, 30284832089, 30292164155, 30298888854, 30305007319, 30310520663,
  30315429982, 30319736327, 30323440704, 30326544154, 30329047753, 30330952452, 30332259155, 30332968858, 30333082510, 30332601071,
  30331525621, 30329857024, 30327596098, 30324743671, 30321300609, 30317267702, 30312645721, 30307435418, 30301637526, 30295252759,
  30288281842, 30280725481, 30272584332, 30263859032, 30254550229, 30244658552, 30234184672, 30223129179, 30211492547, 30199275295,
  30186477921, 30173101451, 30159145886, 30144611696, 30129499331, 30113809220, 30097541771, 30080697373, 30063276392, 30045279175,
  30026706011, 30007557205, 29987833038, 29967533771, 29946659642, 29925210869, 29903187609, 29880590035, 29857418297, 29833672522,
  29809352815, 29784459218, 29758991789, 29732950562, 29706335548, 29679146733, 29651384079, 29623047523, 29594136977, 29564652288,
  29534593318, 29503959904, 29472751855, 29440968955, 29408610962, 29375678118, 29342171065, 29308089381, 29273432701, 29238200545,
  29202392404, 29166007827, 29129046245, 29091507056, 29053390184, 29014694961, 28975420688, 28935566631, 28895132025, 28854116070,
  28812517931, 28770336839, 28727571888, 28684222136, 28640286602, 28595764375, 28550654396, 28504955569, 28458666866, 28411787108,
  28364315410, 28316250618, 28267591420, 28218336459, 28168484330, 28118033583, 28066982839, 28015330549, 27963075110, 27910214868,
  27856748115, 27802673220, 27747988360, 27692691656, 27636781166, 27580255089, 27523111462, 27465347951, 27406962474, 27347952806,
  27288316517, 27228051343, 27167154681, 27105624150, 27043456948, 26980650413, 26917201731, 26853107981, 26788366166, 26722973166,
  26656925728, 26590220509, 26522854046, 26454822754, 26386122928, 26316750697, 26246702188, 26175973227, 26104559478, 26032456433,
  25959659402, 25886163498, 25811963630, 25737054480, 25661430497, 25585085872, 25508014588, 25430210240, 25351666100, 25272375085,
  25192329724, 25111522114, 25029943882, 24947586124, 24864439370, 24780493434, 24695737363, 24610159316, 24523746405, 24436484509,
  24348357988, 24259349332, 24169438633, 24078601937, 23987379172, 23895768606, 23803768499, 23711438690, 23618806424, 23525777281,
  23432349458, 23338516866, 23244281931, 23149642793, 23054597571, 22959144365, 22863276868, 22766997531, 22670304394, 22573195474,
  22475668770, 22377717737, 22279335744, 22180529835, 22081307136, 21981647035, 21881542674, 21781010601, 21680043923, 21578645180,
  21476836062, 21374580793, 21271872229, 21168712861, 21065110118, 20961051794, 20856535459, 20751558644, 20646118872, 20540213624,
  20433845453, 20327011811, 20219704944, 20111922196, 20003666155, 19894934132, 19785734048, 19676052520, 19565870562, 19455196112,
  19344026287, 19232451779, 19120298285, 19007646088, 18894492174, 18780833486, 18666666927, 18551989355, 18436797585, 18321088387,
  18204852584, 18088092759, 17970805541, 17852987509, 17734635193, 17615745069, 17496307372, 17376324670, 17255793278, 17134709467,
  17013069425, 16890862825, 16768092223, 16644753650, 16520843047, 16396356301, 16271289232, 16145637593, 16019397063, 15892556322,
  15765117839, 15637077071, 15508429394, 15379170103, 15249294412, 15118885221, 14988010903, 14856490113, 14724332458, 14591517654,
  14458040194, 14323909859, 14189105555, 14053621482, 13917546750, 13780780160, 13643315524, 13505146559, 13366266820, 13226669744,
  13086348645, 12945313814, 12803541079, 12661023311, 12517753185, 12373741247, 12228961807, 12083407066, 11937087723, 11789976830,
  11642123570, 11493481072, 11344021071, 11193734549, 11042612217, 10890644567, 10737842696, 10584175679, 10429633222, 10274204771,
  10117879430, 9960668496, 9802537939, 9643475887, 9483470135, 9322542407, 9160663534, 8997768115, 8833896678, 8669022729,
  8503109133, 8336181725, 8168180322, 7999140323, 7828987306, 7657742445, 7485376919, 7311869875, 7137205371, 6961359099,
  6784305546, 6606025776, 6426496114, 6245692017, 6063589715, 5880156847, 5695389324, 5509231758, 5321652259, 5132617203,
  4942090784, 4750034730, 4556409176, 4361170474, 4164273096, 3965667590, 3765312384, 3563135475, 3359074905, 3153063467,
  2945027435, 2734885884, 2522550111, 2307921231, 2090893292, 1871334723, 1649103961, 1424038136, 1195946640, 964605519,
  729740965, 491017617, 248007847, 0]

private def c172_m0 : List Nat :=
[0, 188362547, 376132945, 563311195, 749897299, 935891260, 1121293080, 1306102764, 1490320317, 1673945744,
  1856979051, 2039420244, 2221269331, 2402526321, 2583191222, 2763264043, 2942744795, 3121633488, 3299930134, 3477634745,
  3654747334, 3831267914, 4007196499, 4182533104, 4357277744, 4531430434, 4704991192, 4877960034, 5050336978, 5222122041,
  5393315243, 5563916602, 5733926138, 5903343871, 6072169822, 6240404012, 6408046463, 6575097196, 6741556234, 6907423600,
  7072699316, 7237383407, 7401475896, 7564976807, 7727886165, 7890203995, 8051930321, 8213065168, 8373608561, 8533560526,
  8692921088, 8851690272, 9009868104, 9167454609, 9324449812, 9480853739, 9636666414, 9791887862, 9946518108, 10100557177,
  10254005092, 10406861877, 10559127555, 10710802150, 10861885684, 11012378178, 11162279654, 11311590133, 11460309634, 11608438177,
  11755975780, 11902922461, 12049278236, 12195043121, 12340217131, 12484800279, 12628792578, 12772194039, 12915004672, 13057224485,
  13198853486, 13339891680, 13480339071, 13620195662, 13759461453, 13898136443, 14036220629, 14173714006, 14310616567, 14446928303,
  14582649202, 14717779250, 14852318430, 14986266724, 15119624110, 15252390564, 15384566058, 15516150562, 15647144042, 15777546462,
  15907357781, 16036577955, 16165206937, 16293244675, 16420691113, 16547546192, 16673809847, 16799482010, 16924562606, 17049051557,
  17172948779, 17296254182, 17418967671, 17541089144, 17662618493, 17783555603, 17903900352, 18023652610, 18142812240, 18261379094,
  18379353017, 18496733862, 18613521490, 18729715771, 18845316584, 18960323818, 19074737372, 19188557155, 19301783082, 19414415075,
  19526453065, 19637896990, 19748746793, 19859002426, 19968663848, 20077731023, 20186203922, 20294082523, 20401366809, 20508056771,
  20614152403, 20719653707, 20824560691, 20928873366, 21032591750, 21135715866, 21238245741, 21340181409, 21441522909, 21542270284,
  21642423581, 21741982853, 21840948156, 21939319551, 22037097102, 22134280877, 22230870948, 22326867391, 22422270284, 22517079709,
  22611295752, 22704918501, 22797948048, 22890384487, 22982227915, 23073478432, 23164136141, 23254201145, 23343673551, 23432553470,
  23520841013, 23608536293, 23695639423, 23782150520, 23868069701, 23953397084, 24038132790, 24122276939, 24205829654, 24288791057,
  24371161272, 24452940423, 24534128635, 24614726032, 24694732740, 24774148883, 24852974587, 24931209976, 25008855175, 25085910308,
  25162375498, 25238250868, 25313536540, 25388232634, 25462339271, 25535856568, 25608784644, 25681123613, 25752873590, 25824034687,
  25894607013, 25964590677, 26033985785, 26102792444, 26171010763, 26238640848, 26305682802, 26372136726, 26438002716, 26503280864,
  26567971260, 26632073988, 26695589132, 26758516770, 26820856978, 26882609825, 26943775376, 27004353691, 27064344823, 27123748822,
  27182565732, 27240795591, 27298438430, 27355494276, 27411963148, 27467845060, 27523140018, 27577848023, 27631969070, 27685503146,
  27738450232, 27790810301, 27842583316, 27893769234, 27944368003, 27994379563, 28043803844, 28092640767, 28140890244, 28188552177,
  28235626459, 28282112971, 28328011585, 28373322163, 28418044556, 28462178601, 28505724126, 28548680946, 28591048862, 28632827664,
  28674017128, 28714617018, 28754627081, 28794047052, 28832876650, 28871115579, 28908763528, 28945820168, 28982285155, 29018158126,
  29053438700, 29088126478, 29122221042, 29155721953, 29188628753, 29220940961, 29252658075, 29283779570, 29314304895, 29344233476,
  29373564711, 29402297972, 29430432601, 29457967911, 29484903185, 29511237671, 29536970583, 29562101100, 29586628361, 29610551464,
  29633869465, 29656581372, 29678686146, 29700182693, 29721069864, 29741346447, 29761011162, 29780062655, 29798499490, 29816320137,
  29833522960, 29850106195, 29866071208, 29881419350, 29896151953, 29910270330, 29923776135, 29936671172, 29948956684, 29960633897,
  29971703994, 29982168166, 29992027586, 30001283409, 30009936772, 30017988769, 30025440501, 30032293053, 30038547492, 30044204865,
  30049266177, 30053732388, 30057604493, 30060883523, 30063570383, 30065665933, 30067171124, 30068086862, 30068414062, 30068153759,
  30067306776, 30065873888, 30063855880, 30061253576, 30058067725, 30054299057, 30049948283, 30045016096, 30039503169, 30033410188,
  30026737819, 30019486679, 30011657366, 30003250490, 29994266642, 29984706455, 29974570480, 29963859156, 29952572964, 29940712367,
  29928278351, 29915270884, 29901690401, 29887537316, 29872812023, 29857514897, 29841646291, 29825206538, 29808195951, 29790614786,
  29772463314, 29753741785, 29734450427, 29714589447, 29694159029, 29673159301, 29651590404, 29629452457, 29606745557, 29583469777,
  29559625132, 29535211649, 29510229334, 29484678168, 29458558108, 29431869088, 29404611017, 29376783780, 29348387197, 29319421102,
  29289885305, 29259779590, 29229103714, 29197857408, 29166040887, 29133654762, 29100698586, 29067171971, 29033074412, 28998405376,
  28963164390, 28927350861, 28890964166, 28854004203, 28816470282, 28778361682, 28739677649, 28700417396, 28660580103, 28620164915,
  28579171042, 28537597559, 28495443504, 28452707878, 28409389750, 28365488044, 28321001645, 28275929508, 28230270436, 28184023525,
  28137187604, 28089761345, 28041743374, 27993132273, 27943926575, 27894124887, 27843725644, 27792727231, 27741127980, 27688926170,
  27636120155, 27582708101, 27528688116, 27474058249, 27418816684, 27362961448, 27306490199, 27249400844, 27191691147, 27133358671,
  27074401143, 27014815952, 26954600709, 26893752607, 26832268976, 26770146997, 26707383743, 26643976214, 26579921285, 26515215701,
  26449856115, 26383839063, 26317160958, 26249818095, 26181806604, 26113122612, 26043761947, 25973720277, 25902993098, 25831575725,
  25759463278, 25686650673, 25613132602, 25538903523, 25463957638, 25388288943, 25311891048, 25234757242, 25156880461, 25078253253,
  24998867740, 24918715574, 24837787880, 24756075219, 24673567442, 24590253635, 24506122002, 24421159706, 24335352684, 24248685362,
  24161140306, 24072697699, 23983333701, 23893585338, 23803450906, 23712928673, 23622016899, 23530775423, 23439231490, 23347290680,
  23254951190, 23162206931, 23069060329, 22975509523, 22881552634, 22787187761, 22692408597, 22597217593, 22501612789, 22405592202,
  22309153831, 22212291131, 22114997471, 22017279895, 21919145529, 21820573761, 21721557733, 21622113993, 21522235648, 21421925238,
  21321204453, 21220037517, 21118417286, 21016346251, 20913831841, 20810861850, 20707433848, 20603545366, 20499193927, 20394377012,
  20289097174, 20183351865, 20077133331, 19970438916, 19863271208, 19755627518, 19647515767, 19538922572, 19429828946, 19320242829,
  19210161337, 19099675162, 18988610001, 18877046137, 18764980556, 18652410201, 18539331975, 18425742736, 18311639299, 18197018434,
  18081870964, 17966199472, 17850000587, 17733270888, 17616006905, 17498205114, 17379855750, 17260961381, 17141518322, 17021522844,
  16900971135, 16779852868, 16658170599, 16535920359, 16413098089, 16289699676, 16165720940, 16041157634, 15916005436, 15790253028,
  15663902878, 15536950443, 15409391099, 15281220141, 15152432783, 15023111925, 14893325940, 14762893483, 14631824161, 14500097690,
  14367708563, 14234666561, 14100950590, 13966554850, 13831568451, 13695890194, 13559513891, 13422433258, 13284641852, 13146133108,
  13006900342, 12866953843, 12726269441, 12584840006, 12442658213, 12299734608, 12156043501, 12011577093, 11866346083, 11720323523,
  11573558595, 11426004430, 11277632761, 11128434572, 10978400573, 10827521256, 10675807718, 10523229034, 10369774910, 10215434791,
  10060197783, 9904075182, 9747032958, 9589059239, 9430141820, 9270302425, 9109511885, 8947704799, 8784921695, 8621136079,
  8456310816, 8290471741, 8123558671, 7955607005, 7786542321, 7616385793, 7445108600, 7272689889, 7099113718, 6924355779,
  6748390559, 6571199122, 6392757793, 6213042029, 6032028060, 5849683525, 5666004335, 5480935102, 5294443936, 5106497213,
  4917059127, 4726091406, 4533554185, 4339403816, 4143594771, 3946077598, 3746810725, 3545722149, 3342749912, 3137826807,
  2930879108, 2721825889, 2510578449, 2297037902, 2081098296, 1862628059, 1641485630, 1417508138, 1190504975, 960252187,
  726475966, 488840951, 246919514, 0]

private def c172_out : List Nat :=
[0, 188354643, 376117160, 563287552, 749865822, 935851972, 1121246006, 1306047928, 1490257743, 1673875456,
  1856901073, 2039334601, 2221176048, 2402425422, 2583082732, 2763147988, 2942621199, 3121502377, 3299791533, 3477488680,
  3654593830, 3831106997, 4007028195, 4182357439, 4357094744, 4531240126, 4704793602, 4877755188, 5050124903, 5221902764,
  5393088790, 5563683001, 5733685416, 5903096055, 6071914939, 6240142090, 6407777529, 6574821278, 6741273359, 6907133796,
  7072402612, 7237079830, 7401165474, 7564659569, 7727562139, 7889873208, 8051592802, 8212720946, 8373257665, 8533202984,
  8692556929, 8851319525, 9009490798, 9167070773, 9324059476, 9480456931, 9636263164, 9791478200, 9946102063, 10100134778,
  10253576369, 10406426860, 10558686274, 10710354635, 10861431964, 11011918284, 11161813616, 11311117981, 11459831399, 11607953889,
  11755485469, 11902426158, 12048775972, 12194534926, 12339703036, 12484280315, 12628266776, 12771662430, 12914467286, 13056681354,
  13198304641, 13339337152, 13479778891, 13619629861, 13758890063, 13897559495, 14035638155, 14173126037, 14310023135, 14446329439,
  14582044938, 14717169617, 14851703461, 14985646450, 15118998563, 15251759776, 15383930061, 15515509388, 15646497723, 15776895030,
  15906701268, 16035916393, 16164540358, 16292573112, 16420014598, 16546864757, 16673123525, 16798790833, 16923866607, 17048350769,
  17172243234, 17295543913, 17418252710, 17540369524, 17661894246, 17782826762, 17903166950, 18022914680, 18142069814, 18260632206,
  18378601699, 18495978147, 18612761411, 18728951361, 18844547876, 18959550845, 19073960167, 19187775751, 19300997512, 19413625372,
  19525659262, 19637099120, 19747944890, 19858196523, 19967853977, 20076917217, 20185386215, 20293260948, 20400541399, 20507227559,
  20613319423, 20718816992, 20823720273, 20928029279, 21031744027, 21134864540, 21237390846, 21339322977, 21440660973, 21541404877,
  21641554737, 21741110605, 21840072537, 21938440594, 22036214840, 22133395343, 22229982175, 22325975412, 22421375132, 22516181417,
  22610394353, 22704014028, 22797040534, 22889473965, 22981314418, 23072561993, 23163216792, 23253278919, 23342748481, 23431625589,
  23519910354, 23607602888, 23694703305, 23781211721, 23867128254, 23952453022, 24037186145, 24121327744, 24204877941, 24287836859,
  24370204621, 24451981352, 24533167176, 24613762217, 24693766601, 24773180453, 24852003898, 24930237060, 25007880064, 25084933034,
  25161396093, 25237269364, 25312552969, 25387247028, 25461351662, 25534866989, 25607793125, 25680130187, 25751878288, 25823037540,
  25893608054, 25963589937, 26032983296, 26101788237, 26170004869, 26237633299, 26304673630, 26371125961, 26436990389, 26502267007,
  26566955903, 26631057163, 26694570869, 26757497101, 26819835934, 26881587437, 26942751675, 27003328707, 27063318587, 27122721365,
  27181537084, 27239765782, 27297407491, 27354462237, 27410930040, 27466810913, 27522104863, 27576811890, 27630931988, 27684465146,
  27737411344, 27789770554, 27841542741, 27892727861, 27943325861, 27993336682, 28042760253, 28091596496, 28139845322, 28187506634,
  28234580324, 28281066274, 28326964355, 28372274429, 28416996347, 28461129946, 28504675054, 28547631486, 28589999043, 28631777515,
  28672966678, 28713566295, 28753576114, 28792995869, 28831825280, 28870064051, 28907711870, 28944768408, 28981233321, 29017106246,
  29052386802, 29087074590, 29121169192, 29154670169, 29187577063, 29219889393, 29251606657, 29282728329, 29313253859, 29343182672,
  29372514167, 29401247715, 29429382658, 29456918310, 29483853952, 29510188833, 29535922168, 29561053134, 29585580871, 29609504477,
  29632823007, 29655535471, 29677640828, 29699137985, 29720025792, 29740303037, 29759968441, 29779020649, 29797458225, 29815279639,
  29832483255, 29849067309, 29865033167, 29880382180, 29895115679, 29909234977, 29922741729, 29935637738, 29947924247, 29959602482,
  29970673625, 29981138868, 29990999383, 30000256325, 30008910831, 30016963994, 30024416917, 30031270684, 30037526360, 30043184994,
  30048247591, 30052715110, 30056588546, 30059868929, 30062557165, 30064654114, 30066160726, 30067077907, 30067406572, 30067147757,
  30066302283, 30064870926, 30062854471, 30060253742, 30057069487, 30053302436, 30048953300, 30044022772, 30038511525, 30032420245,
  30025749597, 30018500199, 30010672649, 30002267556, 29993285511, 29983727147, 29973593015, 29962883554, 29951599245, 29939740550,
  29927308456, 29914302931, 29900724408, 29886573303, 29871850009, 29856554901, 29840688331, 29824250633, 29807242119, 29789663046,
  29771513685, 29752794285, 29733505074, 29713646259, 29693218024, 29672220497, 29650653819, 29628518108, 29605813462, 29582539954,
  29558697597, 29534286420, 29509306428, 29483757602, 29457639899, 29430953253, 29403697573, 29375872744, 29347478585, 29318514931,
  29288981591, 29258878349, 29228204962, 29196961162, 29165147163, 29132763575, 29099809952, 29066285906, 29032190932, 28997524496,
  28962286126, 28926475228, 28890091179, 28853133877, 28815602632, 28777496723, 28738815396, 28699557864, 28659723307, 28619310869,
  28578319762, 28536749059, 28494597798, 28451864981, 28408549676, 28364650807, 28320167259, 28275097987, 28229441793, 28183197774,
  28136364759, 28088941420, 28040926383, 27992318229, 27943115491, 27893316777, 27842920521, 27791925108, 27740328870, 27688130086,
  27635327110, 27581918108, 27527901188, 27473274398, 27418035923, 27362183790, 27305715656, 27248629429, 27190922873, 27132593550,
  27073639187, 27014057173, 26953845119, 26893000218, 26831519801, 26769401047, 26706641030, 26643236750, 26579185081, 26514482768,
  26449126465, 26383112708, 26316437909, 26249098364, 26181090201, 26112409549, 26043052236, 25973013928, 25902290123, 25830876135,
  25758767083, 25685957884, 25612443229, 25538217577, 25463275130, 25387609883, 25311215447, 25234085110, 25156211808, 25077588090,
  24998206078, 24918057423, 24837133250, 24755424120, 24672919884, 24589609628, 24505481556, 24420522831, 24334719389, 24248055657,
  24160514201, 24072075204, 23982714825, 23892970081, 23802839268, 23712320654, 23621412499, 23530174642, 23438634328, 23346697137,
  23254361266, 23161620626, 23068477643, 22974930457, 22880977187, 22786615934, 22691840389, 22596653004, 22501051819, 22405034851,
  22308600099, 22211741018, 22114450977, 22016737020, 21918606273, 21820038124, 21721025715, 21621585594, 21521710868, 21421404077,
  21320686911, 21219523594, 21117906982, 21015839567, 20913328776, 20810362404, 20706938021, 20603053158, 20498705339, 20393892043,
  20288615824, 20182874134, 20076659219, 19969968423, 19862804334, 19755164263, 19647056131, 19538466555, 19429376549, 19319794051,
  19209716178, 19099233622, 18988172080, 18876611836, 18764549874, 18651983138, 18538908531, 18425322911, 18311223093, 18196605848,
  18081461997, 17965794124, 17849598858, 17732872779, 17615612415, 17497814243, 17379468498, 17260577748, 17141138308, 17021146449,
  16900598359, 16779483711, 16657805061, 16535558441, 16412739790, 16289344996, 16165369879, 16040810192, 15915661614, 15789912825,
  15663566294, 15536617478, 15409061754, 15280894416, 15152110677, 15022793438, 14893011072, 14762582234, 14631516532, 14499793680,
  14367408172, 14234369789, 14100657437, 13966265316, 13831282536, 13695607898, 13559235214, 13422158201, 13284370414, 13145865290,
  13006636143, 12866693264, 12726012481, 12584586665, 12442408491, 12299488505, 12155801018, 12011338230, 11866110839, 11720091898,
  11573330590, 11425780044, 11277411995, 11128217425, 10978187045, 10827311347, 10675601428, 10523026363, 10369575858, 10215239359,
  10060005970, 9903886988, 9746848383, 9588878283, 9429964483, 9270128707, 9109341786, 8947538319, 8784758834, 8620976838,
  8456155194, 8290319739, 8123410288, 7955462241, 7786401176, 7616248267, 7444974694, 7272559602, 7098987050, 6924232730,
  6748271129, 6571083311, 6392645601, 6212933456, 6031923106, 5849582190, 5665906619, 5480841005, 5294353458, 5106410354,
  4916975887, 4726011785, 4533478183, 4339331433, 4143526007, 3946012453, 3746749199, 3545664242, 3342695624, 3137776139,
  2930832059, 2721782460, 2510538639, 2297001711, 2081065724, 1862599107, 1641460297, 1417486424, 1190486880, 960237711,
  726465109, 488833713, 246915895, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 633 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 503 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 104530893 105341210 1000000 tailC_130_1024 503 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 354725380978 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    354725380978 * 810317 ^ 120 ≤ 4 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 4 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 633, (runPrimalTours 633 130 1024 120 (gsInitList180 633)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 633) (b := 130) (epsP := 1024) (s_sub_b := 503) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 104530893) (bp := 105341210) (p := 810317) (q := 1000000)
    (D := 1000000000) (A := 354725380978) (B := 4) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 633 170 44000 10 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 463) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 633 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 462) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 633 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 461) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 633 172 44000 3 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 461) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 633 172 44000 17 c171_out = c172_out := by
  have ha0 : runPrimalTours 633 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 633 172 44000 17 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 633 172 44000 t c171_out) (show (17 : Nat) = 14 + 3 from rfl)).trans
      ((runPrimalTours_add 633 172 44000 14 3 c171_out).trans
        ((congrArg (runPrimalTours 633 172 44000 3) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 633 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 633 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 188352062 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 633 W14_D_FIN W14_EPS_172 (runCone 633 w14OuterCone c172_out) = 188352062 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 188352062 D24 (2740551 * 2740551) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 633 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 633 633 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 633 633 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 633, (gsSchedUQ24_180 633 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 633 w14OuterStages = (runPrimalTours 633 172 W14_EPS_172 17 (runPrimalTours 633 171 W14_EPS_172 2 (runPrimalTours 633 170 W14_EPS_172 10 (runPrimalTours 633 130 W14_EPS_PRE 120 (gsInitList180 633))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 633 w14OuterStages = (runPrimalTours 633 172 44000 17 (runPrimalTours 633 171 44000 2 (runPrimalTours 633 170 44000 10 (runPrimalTours 633 130 1024 120 (gsInitList180 633))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 633, (runPrimalTours 633 170 44000 10 (runPrimalTours 633 130 1024 120 (gsInitList180 633))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 10 h_stage0_le r hr
  have h2 : ∀ r ≤ 633, (runPrimalTours 633 171 44000 2 (runPrimalTours 633 170 44000 10 (runPrimalTours 633 130 1024 120 (gsInitList180 633)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 17 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 633 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 633) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 633) (le_refl 633)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 633) (le_refl 633)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 188352062 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 633 W14_D_FIN W14_EPS_172
            (runCone 633 w14OuterCone (gsSchedUQ24_180 633 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 633 W14_D_FIN W14_EPS_172 (runCone 633 w14OuterCone c172_out) := hmono_n
      _ = 188352062 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((188352062 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2740551 * 2740551 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
