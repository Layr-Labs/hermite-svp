import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 611` Hermite Multiplier (`gamma = 2260101 / 10000 = 226.010100`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 170x9 -> 171x1 -> 172x19` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `181884089` (`gamma_exact = 226.007517 <= 226.010100`).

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
def W14_GAMMA_NUM : Nat := 2260101
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 170 9 W14_EPS_172
  , .primal 171 1 W14_EPS_172
  , .primal 172 19 W14_EPS_172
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
[0, 1540791680, 3076531584, 4607219712, 6132856064, 7653440640, 9168973440, 10679454464, 12184883712, 13685261184,
  15180586880, 16670860800, 18156082944, 19636253312, 21111371904, 22581438720, 24046453760, 25506417024, 26961328512, 28411188224,
  29855996160, 31295752320, 32730456704, 34160109312, 35584710144, 37004259200, 38418756480, 39828201984, 41232595712, 42631937664,
  44026227840, 45415466240, 46799652864, 48178787712, 49552870784, 50921902080, 52285881600, 53644809344, 54998685312, 56347509504,
  57691281920, 59030002560, 60363671424, 61692288512, 63015853824, 64334367360, 65647829120, 66956239104, 68259597312, 69557903744,
  70851158400, 72139361280, 73422512384, 74700611712, 75973659264, 77241655040, 78504599040, 79762491264, 81015331712, 82263120384,
  83505857280, 84743542400, 85976175744, 87203757312, 88426287104, 89643765120, 90856191360, 92063565824, 93265888512, 94463159424,
  95655378560, 96842545920, 98024661504, 99201725312, 100373737344, 101540697600, 102702606080, 103859462784, 105011267712, 106158020864,
  107299722240, 108436371840, 109567969664, 110694515712, 111816009984, 112932452480, 114043843200, 115150182144, 116251469312, 117347704704,
  118438888320, 119525020160, 120606100224, 121682128512, 122753105024, 123819029760, 124879902720, 125935723904, 126986493312, 128032210944,
  129072876800, 130108490880, 131139053184, 132164563712, 133185022464, 134200429440, 135210784640, 136216088064, 137216339712, 138211539584,
  139201687680, 140186784000, 141166828544, 142141821312, 143111762304, 144076651520, 145036488960, 145991274624, 146941008512, 147885690624,
  148825320960, 149759899520, 150689426304, 151613901312, 152533324544, 153447696000, 154357015680, 155261283584, 156160499712, 157054664064,
  157943776640, 158827837440, 159706846464, 160580803712, 161449709184, 162313562880, 163172364800, 164026114944, 164874813312, 165718459904,
  166557054720, 167390597760, 168219089024, 169042528512, 169860916224, 170674252160, 171482536320, 172285768704, 173083949312, 173877078144,
  174665155200, 175448180480, 176226153984, 176999075712, 177766945664, 178529763840, 179287530240, 180040244864, 180787907712, 181530518784,
  182268078080, 183000585600, 183728041344, 184450445312, 185167797504, 185880097920, 186587346560, 187289543424, 187986688512, 188678781824,
  189365823360, 190047813120, 190724751104, 191396637312, 192063471744, 192725254400, 193381985280, 194033664384, 194680291712, 195321867264,
  195958391040, 196589863040, 197216283264, 197837651712, 198453968384, 199065233280, 199671446400, 200272607744, 200868717312, 201459775104,
  202045781120, 202626735360, 203202637824, 203773488512, 204339287424, 204900034560, 205455729920, 206006373504, 206551965312, 207092505344,
  207627993600, 208158430080, 208683814784, 209204147712, 209719428864, 210229658240, 210734835840, 211234961664, 211730035712, 212220057984,
  212705028480, 213184947200, 213659814144, 214129629312, 214594392704, 215054104320, 215508764160, 215958372224, 216402928512, 216842433024,
  217276885760, 217706286720, 218130635904, 218549933312, 218964178944, 219373372800, 219777514880, 220176605184, 220570643712, 220959630464,
  221343565440, 221722448640, 222096280064, 222465059712, 222828787584, 223187463680, 223541088000, 223889660544, 224233181312, 224571650304,
  224905067520, 225233432960, 225556746624, 225875008512, 226188218624, 226496376960, 226799483520, 227097538304, 227390541312, 227678492544,
  227961392000, 228239239680, 228512035584, 228779779712, 229042472064, 229300112640, 229552701440, 229800238464, 230042723712, 230280157184,
  230512538880, 230739868800, 230962146944, 231179373312, 231391547904, 231598670720, 231800741760, 231997761024, 232189728512, 232376644224,
  232558508160, 232735320320, 232907080704, 233073789312, 233235446144, 233392051200, 233543604480, 233690105984, 233831555712, 233967953664,
  234099299840, 234225594240, 234346836864, 234463027712, 234574166784, 234680254080, 234781289600, 234877273344, 234968205312, 235054085504,
  235134913920, 235210690560, 235281415424, 235347088512, 235407709824, 235463279360, 235513797120, 235559263104, 235599677312, 235635039744,
  235665350400, 235690609280, 235710816384, 235725971712, 235736075264, 235741127040, 235741127040, 235736075264, 235725971712, 235710816384,
  235690609280, 235665350400, 235635039744, 235599677312, 235559263104, 235513797120, 235463279360, 235407709824, 235347088512, 235281415424,
  235210690560, 235134913920, 235054085504, 234968205312, 234877273344, 234781289600, 234680254080, 234574166784, 234463027712, 234346836864,
  234225594240, 234099299840, 233967953664, 233831555712, 233690105984, 233543604480, 233392051200, 233235446144, 233073789312, 232907080704,
  232735320320, 232558508160, 232376644224, 232189728512, 231997761024, 231800741760, 231598670720, 231391547904, 231179373312, 230962146944,
  230739868800, 230512538880, 230280157184, 230042723712, 229800238464, 229552701440, 229300112640, 229042472064, 228779779712, 228512035584,
  228239239680, 227961392000, 227678492544, 227390541312, 227097538304, 226799483520, 226496376960, 226188218624, 225875008512, 225556746624,
  225233432960, 224905067520, 224571650304, 224233181312, 223889660544, 223541088000, 223187463680, 222828787584, 222465059712, 222096280064,
  221722448640, 221343565440, 220959630464, 220570643712, 220176605184, 219777514880, 219373372800, 218964178944, 218549933312, 218130635904,
  217706286720, 217276885760, 216842433024, 216402928512, 215958372224, 215508764160, 215054104320, 214594392704, 214129629312, 213659814144,
  213184947200, 212705028480, 212220057984, 211730035712, 211234961664, 210734835840, 210229658240, 209719428864, 209204147712, 208683814784,
  208158430080, 207627993600, 207092505344, 206551965312, 206006373504, 205455729920, 204900034560, 204339287424, 203773488512, 203202637824,
  202626735360, 202045781120, 201459775104, 200868717312, 200272607744, 199671446400, 199065233280, 198453968384, 197837651712, 197216283264,
  196589863040, 195958391040, 195321867264, 194680291712, 194033664384, 193381985280, 192725254400, 192063471744, 191396637312, 190724751104,
  190047813120, 189365823360, 188678781824, 187986688512, 187289543424, 186587346560, 185880097920, 185167797504, 184450445312, 183728041344,
  183000585600, 182268078080, 181530518784, 180787907712, 180040244864, 179287530240, 178529763840, 177766945664, 176999075712, 176226153984,
  175448180480, 174665155200, 173877078144, 173083949312, 172285768704, 171482536320, 170674252160, 169860916224, 169042528512, 168219089024,
  167390597760, 166557054720, 165718459904, 164874813312, 164026114944, 163172364800, 162313562880, 161449709184, 160580803712, 159706846464,
  158827837440, 157943776640, 157054664064, 156160499712, 155261283584, 154357015680, 153447696000, 152533324544, 151613901312, 150689426304,
  149759899520, 148825320960, 147885690624, 146941008512, 145991274624, 145036488960, 144076651520, 143111762304, 142141821312, 141166828544,
  140186784000, 139201687680, 138211539584, 137216339712, 136216088064, 135210784640, 134200429440, 133185022464, 132164563712, 131139053184,
  130108490880, 129072876800, 128032210944, 126986493312, 125935723904, 124879902720, 123819029760, 122753105024, 121682128512, 120606100224,
  119525020160, 118438888320, 117347704704, 116251469312, 115150182144, 114043843200, 112932452480, 111816009984, 110694515712, 109567969664,
  108436371840, 107299722240, 106158020864, 105011267712, 103859462784, 102702606080, 101540697600, 100373737344, 99201725312, 98024661504,
  96842545920, 95655378560, 94463159424, 93265888512, 92063565824, 90856191360, 89643765120, 88426287104, 87203757312, 85976175744,
  84743542400, 83505857280, 82263120384, 81015331712, 79762491264, 78504599040, 77241655040, 75973659264, 74700611712, 73422512384,
  72139361280, 70851158400, 69557903744, 68259597312, 66956239104, 65647829120, 64334367360, 63015853824, 61692288512, 60363671424,
  59030002560, 57691281920, 56347509504, 54998685312, 53644809344, 52285881600, 50921902080, 49552870784, 48178787712, 46799652864,
  45415466240, 44026227840, 42631937664, 41232595712, 39828201984, 38418756480, 37004259200, 35584710144, 34160109312, 32730456704,
  31295752320, 29855996160, 28411188224, 26961328512, 25506417024, 24046453760, 22581438720, 21111371904, 19636253312, 18156082944,
  16670860800, 15180586880, 13685261184, 12184883712, 10679454464, 9168973440, 7653440640, 6132856064, 4607219712, 3076531584,
  1540791680, 0]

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
[0, 220383642, 440047755, 658992336, 877217382, 1094722890, 1311508856, 1527575277, 1742922150, 1957549472,
  2171457240, 2384645451, 2597114103, 2808863192, 3019892717, 3230202674, 3439793062, 3648663878, 3856815120, 4064246787,
  4270958877, 4476951388, 4682224320, 4886777671, 5090611441, 5293725628, 5496120233, 5697795256, 5898750696, 6098986554,
  6298502831, 6497299528, 6695376645, 6892734185, 7089372149, 7285290539, 7480489357, 7674968606, 7868728288, 8061768407,
  8254088966, 8445689969, 8636571419, 8826733321, 9016175680, 9204898500, 9392901786, 9580185544, 9766749779, 9952594497,
  10137719704, 10322125406, 10505811610, 10688778322, 10871025549, 11052553299, 11233361578, 11413450395, 11592819756, 11771469670,
  11949400144, 12126611186, 12303102804, 12478875006, 12653927801, 12828261196, 13001875200, 13174769820, 13346945065, 13518400942,
  13689137459, 13859154624, 14028452444, 14197030926, 14364890077, 14532029903, 14698450411, 14864151607, 15029133496, 15193396083,
  15356939372, 15519763367, 15681868072, 15843253488, 16003919618, 16163866462, 16323094020, 16481602291, 16639391273, 16796460963,
  16952811356, 17108442447, 17263354228, 17417546691, 17571019826, 17723773620, 17875808060, 18027123131, 18177718817, 18327595099,
  18476751960, 18625189379, 18772907337, 18919905812, 19066184784, 19211744230, 19356584128, 19500704456, 19644105191, 19786786311,
  19928747793, 20069989615, 20210511756, 20350314193, 20489396906, 20627759874, 20765403077, 20902326496, 21038530112, 21174013907,
  21308777865, 21442821969, 21576146204, 21708750557, 21840635014, 21971799563, 22102244194, 22231968897, 22360973664, 22489258488,
  22616823364, 22743668286, 22869793252, 22995198260, 23119883310, 23243848403, 23367093541, 23489618729, 23611423972, 23732509277,
  23852874653, 23972520110, 24091445659, 24209651314, 24327137090, 24443903003, 24559949070, 24675275310, 24789881744, 24903768394,
  25016935283, 25129382436, 25241109878, 25352117637, 25462405741, 25571974219, 25680823102, 25788952421, 25896362209, 26003052500,
  26109023328, 26214274728, 26318806736, 26422619390, 26525712726, 26628086783, 26729741600, 26830677215, 26930893668, 27030390998,
  27129169246, 27227228451, 27324568653, 27421189892, 27517092207, 27612275638, 27706740224, 27800486003, 27893513013, 27985821292,
  28077410875, 28168281798, 28258434094, 28347867797, 28436582938, 28524579547, 28611857653, 28698417282, 28784258458, 28869381204,
  28953785540, 29037471484, 29120439051, 29202688253, 29284219099, 29365031595, 29445125744, 29524501545, 29603158992, 29681098077,
  29758318787, 29834821104, 29910605005, 29985670462, 30060017442, 30133645907, 30206555812, 30278747105, 30350219729, 30420973619,
  30491008703, 30560324901, 30628922124, 30696800276, 30763959250, 30830398930, 30896119190, 30961119893, 31025400890, 31088962020,
  31151803108, 31213923965, 31275324387, 31336004154, 31395963027, 31455200787, 31513717231, 31571512175, 31628585450, 31684936904,
  31740566400, 31795473822, 31849659065, 31903122038, 31955862665, 32007880884, 32059176646, 32109749916, 32159600672, 32208728904,
  32257134614, 32304817815, 32351778533, 32398016804, 32443532674, 32488326200, 32532397448, 32575746495, 32618373425, 32660278332,
  32701461318, 32741922493, 32781661974, 32820679886, 32858976361, 32896551538, 32933405561, 32969538580, 33004950751, 33039642236,
  33073613200, 33106863813, 33139394249, 33171204686, 33202295306, 33232666298, 33262317865, 33291250210, 33319463537, 33346958052,
  33373733961, 33399791470, 33425130786, 33449752113, 33473655661, 33496841638, 33519310250, 33541061700, 33562096190, 33582413917,
  33602015075, 33620899856, 33639068447, 33656521031, 33673257786, 33689278886, 33704584499, 33719174787, 33733049907, 33746210008,
  33758655236, 33770385730, 33781401621, 33791703032, 33801290076, 33810162857, 33818321471, 33825766003, 33832496527, 33838513105,
  33843815789, 33848404620, 33852279625, 33855440818, 33857888199, 33859621757, 33860641467, 33860947285, 33860539154, 33859417000,
  33857580730, 33855030237, 33851765392, 33847786051, 33843092047, 33837683194, 33831559286, 33824720093, 33817165363, 33808894821,
  33799908167, 33790205075, 33779785193, 33768648142, 33756793513, 33744220868, 33730929740, 33716919628, 33702189999, 33686740283,
  33670569874, 33653678127, 33636064357, 33617727838, 33598667799, 33578883422, 33558373842, 33537138142, 33515175352, 33492484442,
  33469064324, 33444913844, 33420031779, 33394416833, 33368067632, 33340982717, 33313160536, 33284599438, 33255297663, 33225253328,
  33194464417, 33162928760, 33130644014, 33097607623, 33063821710, 33029288443, 32994009870, 32957987878, 32921224399, 32883721329,
  32845481247, 32806505372, 32766795529, 32726353508, 32685181062, 32643279904, 32600651713, 32557298128, 32513220752, 32468421105,
  32422900715, 32376661071, 32329703627, 32282029797, 32233640958, 32184538400, 32134723425, 32084197295, 32032961235, 31981016430,
  31928363977, 31875004984, 31820940520, 31766171615, 31710699259, 31654524403, 31597647958, 31540070793, 31481793686, 31422817426,
  31363142761, 31302770399, 31241701006, 31179935206, 31117474256, 31054319929, 30990472589, 30925932672, 30860700455, 30794776170,
  30728160122, 30660852452, 30592853255, 30524163311, 30454782616, 30384711118, 30313948717, 30242495265, 30170350564, 30097514366,
  30023986505, 29949766630, 29874854337, 29799249171, 29722950759, 29645958535, 29568271878, 29489890252, 29410812920, 29331039528,
  29250569364, 29169401505, 29087534966, 29004968697, 28921701584, 28837732606, 28753060514, 28667683987, 28581601635, 28494811995,
  28407313701, 28319105137, 28230184607, 28140550335, 28050200727, 27959133975, 27867347783, 27774840185, 27681609026, 27587651882,
  27492966546, 27397550367, 27301400985, 27204515487, 27106891144, 27008525029, 26909414075, 26809555118, 26708944830, 26607579714,
  26505456154, 26402570379, 26298918461, 26194496317, 26089299649, 25983324159, 25876565158, 25769017748, 25660676811, 25551536992,
  25441592684, 25330838018, 25219266834, 25106872670, 24993648735, 24879587971, 24764682822, 24648925313, 24532307017, 24414819005,
  24296451796, 24177195302, 24057038755, 23935970657, 23813978590, 23691049147, 23567167778, 23442318587, 23316484087, 23189644837,
  23061778993, 22932861644, 22802863093, 22672388894, 22541446969, 22410023939, 22278100820, 22145685553, 22012775257, 21879460628,
  21745567365, 21611175755, 21476282785, 21340885403, 21204980513, 21068564978, 20931635615, 20794189199, 20656216554, 20517720268,
  20378696973, 20239143251, 20099055635, 19958430606, 19817258401, 19675541593, 19533276501, 19390459399, 19247086478, 19103147417,
  18958644775, 18813574588, 18667932801, 18521715305, 18374917925, 18227536417, 18079566465, 17930996756, 17781829762, 17632060945,
  17481685686, 17330699285, 17179096961, 17026961620, 16874361640, 16721115683, 16567233361, 16412694395, 16257493284, 16101639816,
  15945112903, 15787906752, 15630110479, 15471622892, 15312437810, 15152548957, 14991949895, 14830634069, 14668594802, 14505842391,
  14342352673, 14178118527, 14013132637, 13847405558, 13680911609, 13513643001, 13345610442, 13176786994, 13007221850, 12836868151,
  12665697641, 12493701315, 12320869895, 12147193885, 11972684395, 11797310514, 11621061960, 11443928193, 11265898332, 11086983689,
  10907150250, 10726386158, 10544679225, 10362051193, 10178472912, 9993878999, 9808310002, 9621739449, 9434130225, 9245508189,
  9055813181, 8865080625, 8673236126, 8480300885, 8286246110, 8091050978, 7894699579, 7697167640, 7498429684, 7298466814,
  7097255395, 6894770927, 6690989686, 6485879361, 6279435916, 6071604020, 5862351844, 5651645830, 5439450244, 5225726891,
  5010435991, 4793533989, 4574975460, 4354711065, 4132699358, 3908868475, 3683156618, 3455496758, 3225815373, 2994031774,
  2760057536, 2523794097, 2285135897, 2043951841, 1800100964, 1553421164, 1303722855, 1050783516, 794331487, 534034990,
  269473558, 0]

private def eVec130 : List Nat :=
[0, 7141606, 14266327, 21374006, 28464485, 35537611, 42593226, 49631178, 56651313, 63653479,
  70637524, 77603298, 84550650, 91479432, 98389496, 105280695, 112152882, 119005911, 125839639, 132653922,
  139448616, 146223580, 152978673, 159713755, 166428686, 173123328, 179797543, 186451195, 193084149, 199696269,
  206287421, 212857473, 219406293, 225933748, 232439710, 238924048, 245386634, 251827341, 258246042, 264642610,
  271016922, 277368854, 283698282, 290005083, 296289139, 302550326, 308788528, 315003624, 321195498, 327364033,
  333509114, 339630625, 345728452, 351802484, 357852608, 363878712, 369880687, 375858424, 381811814, 387740750,
  393645125, 399524834, 405379773, 411209838, 417014925, 422794934, 428549763, 434279312, 439983483, 445662176,
  451315296, 456942746, 462544430, 468120254, 473670124, 479193948, 484691635, 490163092, 495608232, 501026964,
  506419201, 511784855, 517123841, 522436073, 527721467, 532979939, 538211407, 543415790, 548593006, 553742976,
  558865620, 563960862, 569028623, 574068828, 579081401, 584066269, 589023356, 593952592, 598853904, 603727221,
  608572474, 613389594, 618178512, 622939163, 627671479, 632375395, 637050848, 641697774, 646316111, 650905797,
  655466771, 659998976, 664502351, 668976840, 673422385, 677838932, 682226426, 686584812, 690914038, 695214052,
  699484804, 703726244, 707938322, 712120991, 716274204, 720397915, 724492079, 728556651, 732591589, 736596851,
  740572394, 744518180, 748434169, 752320322, 756176602, 760002973, 763799398, 767565845, 771302279, 775008667,
  778684978, 782331181, 785947246, 789533145, 793088849, 796614332, 800109567, 803574529, 807009194, 810413539,
  813787541, 817131179, 820444431, 823727280, 826979705, 830201689, 833393215, 836554267, 839684829, 842784888,
  845854430, 848893441, 851901912, 854879830, 857827186, 860743971, 863630176, 866485795, 869310820, 872105245,
  874869067, 877602281, 880304884, 882976873, 885618247, 888229005, 890809147, 893358674, 895877589, 898365892,
  900823588, 903250681, 905647175, 908013076, 910348391, 912653126, 914927291, 917170892, 919383940, 921566445,
  923718418, 925839870, 927930815, 929991264, 932021233, 934020735, 935989786, 937928401, 939836598, 941714394,
  943561807, 945378856, 947165560, 948921940, 950648015, 952343808, 954009341, 955644637, 957249718, 958824610,
  960369337, 961883923, 963368396, 964822781, 966247107, 967641400, 969005689, 970340004, 971644374, 972918829,
  974163400, 975378119, 976563016, 977718126, 978843481, 979939116, 981005065, 982041366, 983048058, 984025178,
  984972768, 985890868, 986779522, 987638773, 988468666, 989269246, 990040561, 990782658, 991495586, 992179394,
  992834135, 993459858, 994056618, 994624467, 995163460, 995673652, 996155099, 996607858, 997031988, 997427546,
  997794593, 998133187, 998443392, 998725267, 998978875, 999204280, 999401546, 999570736, 999711917, 999825154,
  999910513, 999968062, 999997868, 1000000000, 999974527, 999921518, 999841043, 999733174, 999597980, 999435535,
  999245909, 999029176, 998785410, 998514683, 998217070, 997892645, 997541484, 997163662, 996759255, 996328339,
  995870990, 995387287, 994877307, 994341127, 993778825, 993190480, 992576172, 991935978, 991269980, 990578256,
  989860886, 989117952, 988349534, 987555712, 986736569, 985892185, 985022642, 984128023, 983208409, 982263883,
  981294528, 980300426, 979281661, 978238315, 977170472, 976078215, 974961629, 973820798, 972655804, 971466733,
  970253668, 969016695, 967755898, 966471361, 965163169, 963831407, 962476160, 961097514, 959695552, 958270362,
  956822027, 955350633, 953856265, 952339010, 950798952, 949236177, 947650771, 946042819, 944412407, 942759620,
  941084544, 939387266, 937667869, 935926441, 934163067, 932377831, 930570821, 928742122, 926891818, 925019997,
  923126742, 921212140, 919276277, 917319236, 915341104, 913341966, 911321908, 909281013, 907219368, 905137056,
  903034164, 900910776, 898766976, 896602850, 894418553, 892214241, 889990067, 887746185, 885482746, 883199901,
  880897798, 878576586, 876236413, 873877423, 871499761, 869103572, 866688997, 864256178, 861805256, 859336369,
  856849657, 854345255, 851823300, 849283928, 846727271, 844153464, 841562638, 838954923, 836330450, 833689348,
  831031744, 828357766, 825667540, 822961190, 820238840, 817500615, 814746634, 811977021, 809191895, 806391375,
  803575581, 800744628, 797898635, 795037716, 792161987, 789271561, 786366552, 783447071, 780513231, 777565141,
  774602910, 771626649, 768636465, 765632464, 762614753, 759583438, 756538624, 753480413, 750408910, 747324215,
  744226432, 741115660, 737992000, 734855551, 731706410, 728544676, 725370445, 722183814, 718984878, 715773732,
  712550469, 709315183, 706067966, 702808910, 699538106, 696255645, 692961616, 689656108, 686339209, 683011008,
  679671590, 676321043, 672959452, 669586901, 666203476, 662809259, 659404334, 655988783, 652562689, 649126131,
  645679191, 642221948, 638754481, 635276870, 631789193, 628291526, 624783946, 621266530, 617739354, 614202493,
  610656020, 607100011, 603534537, 599959673, 596375491, 592782061, 589179456, 585567745, 581947000, 578317288,
  574678680, 571031244, 567375047, 563710157, 560036641, 556354566, 552663996, 548964998, 545257636, 541541975,
  537818078, 534086009, 530345831, 526597606, 522841396, 519077262, 515305265, 511525466, 507737925, 503942701,
  500139854, 496329442, 492511524, 488693606, 484875688, 481057770, 477239852, 473421934, 469604016, 465786098,
  461968180, 458150262, 454332344, 450514426, 446696508, 442878590, 439060672, 435242754, 431424836, 427606918,
  423789000, 419971082, 416153164, 412335246, 408517328, 404699410, 400881492, 397063574, 393245656, 389427738,
  385609819, 381791900, 377973981, 374156062, 370338143, 366520224, 362702305, 358884386, 355066467, 351248548,
  347430629, 343612710, 339794791, 335976872, 332158953, 328341034, 324523115, 320705196, 316887277, 313069358,
  309251439, 305433520, 301615601, 297797682, 293979763, 290161844, 286343925, 282526006, 278708087, 274890168,
  271072249, 267254330, 263436411, 259618492, 255800573, 251982654, 248164735, 244346816, 240528897, 236710978,
  232893059, 229075140, 225257221, 221439302, 217621383, 213803464, 209985545, 206167626, 202349707, 198531788,
  194713869, 190895950, 187078031, 183260112, 179442193, 175624274, 171806355, 167988436, 164170517, 160352598,
  156534679, 152716760, 148898841, 145080922, 141263003, 137445084, 133627165, 129809246, 125991327, 122173408,
  118355489, 114537570, 110719651, 106901732, 103083813, 99265894, 95447975, 91630056, 87812137, 83994218,
  80176299, 76358380, 72540461, 68722542, 64904623, 61086704, 57268785, 53450866, 49632947, 45815028,
  41997109, 38179190, 34361271, 30543352, 26725433, 22907514, 19089595, 15271676, 11453757, 7635838,
  3817919, 0]

private def u130 : List Nat :=
[0, 220383643, 440047756, 658992337, 877217383, 1094722891, 1311508857, 1527575278, 1742922151, 1957549473,
  2171457241, 2384645452, 2597114104, 2808863193, 3019892718, 3230202675, 3439793063, 3648663879, 3856815121, 4064246788,
  4270958878, 4476951389, 4682224321, 4886777672, 5090611442, 5293725629, 5496120234, 5697795257, 5898750697, 6098986555,
  6298502832, 6497299529, 6695376646, 6892734186, 7089372150, 7285290540, 7480489358, 7674968607, 7868728289, 8061768408,
  8254088967, 8445689970, 8636571420, 8826733322, 9016175681, 9204898501, 9392901787, 9580185545, 9766749780, 9952594498,
  10137719705, 10322125407, 10505811611, 10688778323, 10871025550, 11052553300, 11233361579, 11413450396, 11592819757, 11771469671,
  11949400145, 12126611187, 12303102805, 12478875007, 12653927802, 12828261197, 13001875201, 13174769821, 13346945066, 13518400943,
  13689137460, 13859154625, 14028452445, 14197030927, 14364890078, 14532029904, 14698450412, 14864151608, 15029133497, 15193396084,
  15356939373, 15519763368, 15681868073, 15843253489, 16003919619, 16163866463, 16323094021, 16481602292, 16639391274, 16796460964,
  16952811357, 17108442448, 17263354229, 17417546692, 17571019827, 17723773621, 17875808061, 18027123132, 18177718818, 18327595100,
  18476751961, 18625189380, 18772907338, 18919905813, 19066184785, 19211744231, 19356584129, 19500704457, 19644105192, 19786786312,
  19928747794, 20069989616, 20210511757, 20350314194, 20489396907, 20627759875, 20765403078, 20902326497, 21038530113, 21174013908,
  21308777866, 21442821970, 21576146205, 21708750558, 21840635015, 21971799564, 22102244195, 22231968898, 22360973665, 22489258489,
  22616823365, 22743668287, 22869793253, 22995198261, 23119883311, 23243848404, 23367093542, 23489618730, 23611423973, 23732509278,
  23852874654, 23972520111, 24091445660, 24209651315, 24327137091, 24443903004, 24559949071, 24675275311, 24789881745, 24903768395,
  25016935284, 25129382437, 25241109879, 25352117638, 25462405742, 25571974220, 25680823103, 25788952422, 25896362210, 26003052501,
  26109023329, 26214274729, 26318806737, 26422619391, 26525712727, 26628086784, 26729741601, 26830677216, 26930893669, 27030390999,
  27129169247, 27227228452, 27324568654, 27421189893, 27517092208, 27612275639, 27706740225, 27800486004, 27893513014, 27985821293,
  28077410876, 28168281799, 28258434095, 28347867798, 28436582939, 28524579548, 28611857654, 28698417283, 28784258459, 28869381205,
  28953785541, 29037471485, 29120439052, 29202688254, 29284219100, 29365031596, 29445125745, 29524501546, 29603158993, 29681098078,
  29758318788, 29834821105, 29910605006, 29985670463, 30060017443, 30133645908, 30206555813, 30278747106, 30350219730, 30420973620,
  30491008704, 30560324902, 30628922125, 30696800277, 30763959251, 30830398931, 30896119191, 30961119894, 31025400891, 31088962021,
  31151803109, 31213923966, 31275324388, 31336004155, 31395963028, 31455200788, 31513717232, 31571512176, 31628585451, 31684936905,
  31740566401, 31795473823, 31849659066, 31903122039, 31955862666, 32007880885, 32059176647, 32109749917, 32159600673, 32208728905,
  32257134615, 32304817816, 32351778534, 32398016805, 32443532675, 32488326201, 32532397449, 32575746496, 32618373426, 32660278333,
  32701461319, 32741922494, 32781661975, 32820679887, 32858976362, 32896551539, 32933405562, 32969538581, 33004950752, 33039642237,
  33073613201, 33106863814, 33139394250, 33171204687, 33202295307, 33232666299, 33262317866, 33291250211, 33319463538, 33346958053,
  33373733962, 33399791471, 33425130787, 33449752114, 33473655662, 33496841639, 33519310251, 33541061701, 33562096191, 33582413918,
  33602015076, 33620899857, 33639068448, 33656521032, 33673257787, 33689278887, 33704584500, 33719174788, 33733049908, 33746210009,
  33758655237, 33770385731, 33781401622, 33791703033, 33801290077, 33810162858, 33818321472, 33825766004, 33832496528, 33838513106,
  33843815790, 33848404621, 33852279626, 33855440819, 33857888200, 33859621758, 33860641468, 33860947286, 33860539155, 33859417001,
  33857580731, 33855030238, 33851765393, 33847786052, 33843092048, 33837683195, 33831559287, 33824720094, 33817165364, 33808894822,
  33799908168, 33790205076, 33779785194, 33768648143, 33756793514, 33744220869, 33730929741, 33716919629, 33702190000, 33686740284,
  33670569875, 33653678128, 33636064358, 33617727839, 33598667800, 33578883423, 33558373843, 33537138143, 33515175353, 33492484443,
  33469064325, 33444913845, 33420031780, 33394416834, 33368067633, 33340982718, 33313160537, 33284599439, 33255297664, 33225253329,
  33194464418, 33162928761, 33130644015, 33097607624, 33063821711, 33029288444, 32994009871, 32957987879, 32921224400, 32883721330,
  32845481248, 32806505373, 32766795530, 32726353509, 32685181063, 32643279905, 32600651714, 32557298129, 32513220753, 32468421106,
  32422900716, 32376661072, 32329703628, 32282029798, 32233640959, 32184538401, 32134723426, 32084197296, 32032961236, 31981016431,
  31928363978, 31875004985, 31820940521, 31766171616, 31710699260, 31654524404, 31597647959, 31540070794, 31481793687, 31422817427,
  31363142762, 31302770400, 31241701007, 31179935207, 31117474257, 31054319930, 30990472590, 30925932673, 30860700456, 30794776171,
  30728160123, 30660852453, 30592853256, 30524163312, 30454782617, 30384711119, 30313948718, 30242495266, 30170350565, 30097514367,
  30023986506, 29949766631, 29874854338, 29799249172, 29722950760, 29645958536, 29568271879, 29489890253, 29410812921, 29331039529,
  29250569365, 29169401506, 29087534967, 29004968698, 28921701585, 28837732607, 28753060515, 28667683988, 28581601636, 28494811996,
  28407313702, 28319105138, 28230184608, 28140550336, 28050200728, 27959133976, 27867347784, 27774840186, 27681609027, 27587651883,
  27492966547, 27397550368, 27301400986, 27204515488, 27106891145, 27008525030, 26909414076, 26809555119, 26708944831, 26607579715,
  26505456155, 26402570380, 26298918462, 26194496318, 26089299650, 25983324160, 25876565159, 25769017749, 25660676812, 25551536993,
  25441592685, 25330838019, 25219266835, 25106872671, 24993648736, 24879587972, 24764682823, 24648925314, 24532307018, 24414819006,
  24296451797, 24177195303, 24057038756, 23935970658, 23813978591, 23691049148, 23567167779, 23442318588, 23316484088, 23189644838,
  23061778994, 22932861645, 22802863094, 22672388895, 22541446970, 22410023940, 22278100821, 22145685554, 22012775258, 21879460629,
  21745567366, 21611175756, 21476282786, 21340885404, 21204980514, 21068564979, 20931635616, 20794189200, 20656216555, 20517720269,
  20378696974, 20239143252, 20099055636, 19958430607, 19817258402, 19675541594, 19533276502, 19390459400, 19247086479, 19103147418,
  18958644776, 18813574589, 18667932802, 18521715306, 18374917926, 18227536418, 18079566466, 17930996757, 17781829763, 17632060946,
  17481685687, 17330699286, 17179096962, 17026961621, 16874361641, 16721115684, 16567233362, 16412694396, 16257493285, 16101639817,
  15945112904, 15787906753, 15630110480, 15471622893, 15312437811, 15152548958, 14991949896, 14830634070, 14668594803, 14505842392,
  14342352674, 14178118528, 14013132638, 13847405559, 13680911610, 13513643002, 13345610443, 13176786995, 13007221851, 12836868152,
  12665697642, 12493701316, 12320869896, 12147193886, 11972684396, 11797310515, 11621061961, 11443928194, 11265898333, 11086983690,
  10907150251, 10726386159, 10544679226, 10362051194, 10178472913, 9993879000, 9808310003, 9621739450, 9434130226, 9245508190,
  9055813182, 8865080626, 8673236127, 8480300886, 8286246111, 8091050979, 7894699580, 7697167641, 7498429685, 7298466815,
  7097255396, 6894770928, 6690989687, 6485879362, 6279435917, 6071604021, 5862351845, 5651645831, 5439450245, 5225726892,
  5010435992, 4793533990, 4574975461, 4354711066, 4132699359, 3908868476, 3683156619, 3455496759, 3225815374, 2994031775,
  2760057537, 2523794098, 2285135898, 2043951842, 1800100965, 1553421165, 1303722856, 1050783517, 794331488, 534034991,
  269473559, 0]

private def c170_out : List Nat :=
[0, 184865737, 369129821, 552792236, 735852967, 918311999, 1100169319, 1281424914, 1462078772, 1642130882,
  1821581234, 2000429819, 2178676628, 2356321653, 2533364888, 2709806327, 2885645964, 3060883794, 3235519814, 3409554021,
  3582986412, 3755816986, 3928045741, 4099672677, 4270697795, 4441121095, 4610942579, 4780162248, 4948780105, 5116796154,
  5284210397, 5451022838, 5617233482, 5782842333, 5947849396, 6112254676, 6276058179, 6439259910, 6601859875, 6763858080,
  6925254531, 7086049235, 7246242197, 7405833423, 7564822920, 7723210693, 7880996748, 8038181090, 8194763725, 8350744658,
  8506123893, 8660901434, 8815077286, 8968651451, 9121623932, 9273994731, 9425763849, 9576931286, 9727497042, 9877461116,
  10026823506, 10175584208, 10323743218, 10471300531, 10618256140, 10764610037, 10910362212, 11055512654, 11200061351, 11344008289,
  11487353452, 11630096822, 11772238380, 11913778104, 12054715970, 12195051953, 12334786024, 12473918152, 12612448304, 12750376444,
  12887702534, 13024426532, 13160548393, 13296068070, 13430985511, 13565300662, 13699013464, 13832123856, 13964631771, 14096537139,
  14227839886, 14358539932, 14488637194, 14618131582, 14747023003, 14875311357, 15002996538, 15130078435, 15256556929, 15382431896,
  15507703204, 15632370713, 15756434275, 15879893733, 16002748921, 16124999682, 16246645868, 16367687344, 16488123985, 16607955675,
  16727182308, 16845803784, 16963820013, 17081230912, 17198036406, 17314236428, 17429830919, 17544819826, 17659203104, 17772980715,
  17886152628, 17998718818, 18110679268, 18222033966, 18332782907, 18442926092, 18552463527, 18661395226, 18769721206, 18877441492,
  18984556115, 19091065110, 19196968519, 19302266386, 19406958763, 19511045705, 19614527271, 19717403526, 19819674537, 19921340377,
  20022401122, 20122856853, 20222707653, 20321953610, 20420594814, 20518631360, 20616063346, 20712890873, 20809114044, 20904732965,
  20999747745, 21094158498, 21187965337, 21281168379, 21373767742, 21465763547, 21557155915, 21647944970, 21738130838, 21827713646,
  21916693522, 22005070596, 22092844998, 22180016860, 22266586314, 22352553492, 22437918529, 22522681558, 22606842713, 22690402128,
  22773359937, 22855716274, 22937471272, 23018625065, 23099177785, 23179129564, 23258480533, 23337230822, 23415380560, 23492929875,
  23569878892, 23646227736, 23721976530, 23797125394, 23871674448, 23945623811, 24018973607, 24091723956, 24163874975, 24235426778,
  24306379475, 24376733174, 24446487978, 24515643986, 24584201297, 24652160005, 24719520200, 24786281966, 24852445384, 24918010529,
  24982977470, 25047346272, 25111116995, 25174289692, 25236864410, 25298841192, 25360220073, 25421001082, 25481184243, 25540769571,
  25599757077, 25658146765, 25715938632, 25773132666, 25829728848, 25885727150, 25941127536, 25995929962, 26050134374, 26103740709,
  26156748894, 26209158848, 26260970479, 26312183684, 26362798351, 26412814357, 26462231568, 26511049837, 26559269007, 26606888908,
  26653909356, 26700330156, 26746151099, 26791371962, 26835992508, 26880012486, 26923431628, 26966249653, 27008466262, 27050081141,
  27091093957, 27131504361, 27171311985, 27210516441, 27249117324, 27287114206, 27324506641, 27361294159, 27397476268, 27433052453,
  27468022174, 27502384866, 27536139936, 27569286763, 27601824699, 27633753064, 27665071146, 27695778201, 27725873449, 27755356072,
  27784225215, 27812479979, 27840119421, 27867142553, 27893548335, 27919335675, 27944503420, 27969050356, 27992975199, 28016276590,
  28038953084, 28061003143, 28082425120, 28103217235, 28123380911, 28142917555, 28161828915, 28180116890, 28197782813, 28214827997,
  28231253713, 28247061238, 28262251831, 28276826732, 28290787163, 28304134302, 28316869333, 28328993423, 28340507720, 28351413354,
  28361711409, 28371402923, 28380488971, 28388970663, 28396848981, 28404124861, 28410799331, 28416873372, 28422347974, 28427224249,
  28431503093, 28435185353, 28438271887, 28440763591, 28442661285, 28443965768, 28444677821, 28444798206, 28444327665, 28443266951,
  28441616797, 28439377887, 28436550885, 28433136466, 28429135286, 28424548043, 28419375353, 28413617715, 28407275674, 28400349753,
  28392841006, 28384749456, 28376075597, 28366819904, 28356982830, 28346564807, 28335566247, 28323987540, 28311829054, 28299091103,
  28285774013, 28271878088, 28257403611, 28242350842, 28226720019, 28210511321, 28193724942, 28176361053, 28158419800, 28139901309,
  28120805642, 28101132876, 28080883066, 28060056240, 28038652404, 28016671539, 27994113600, 27970978517, 27947266155, 27922976394,
  27898109087, 27872664061, 27846641117, 27820040029, 27792861059, 27765104871, 27736771057, 27707859268, 27678369039, 27648299875,
  27617651340, 27586422879, 27554613903, 27522224354, 27489253576, 27455700882, 27421565553, 27386846834, 27351543938, 27315656042,
  27279182389, 27242122083, 27204474194, 27166237751, 27127411854, 27087995455, 27047987467, 27007386872, 26966192500, 26924403477,
  26882018658, 26839036739, 26795456371, 26751276157, 26706494654, 26661110491, 26615122124, 26568527958, 26521326344, 26473515580,
  26425094040, 26376059907, 26326411305, 26276146297, 26225263086, 26173759714, 26121633848, 26068883410, 26015506176, 25961499717,
  25906861772, 25851589737, 25795681233, 25739133456, 25681943745, 25624109283, 25565627148, 25506494342, 25446707740, 25386264087,
  25325160034, 25263392114, 25200956735, 25137850187, 25074068592, 25009608069, 24944464435, 24878633344, 24812110278, 24744890535,
  24676969215, 24608341212, 24539001194, 24468943593, 24398162582, 24326652124, 24254405794, 24181416840, 24107678155, 24033182240,
  23957921164, 23881886520, 23805069370, 23727460205, 23649048797, 23569824147, 23489774362, 23408886498, 23327146369, 23244538262,
  23161044584, 23076645330, 22991316427, 22905599723, 22819493478, 22733057531, 22646319128, 22559183848, 22471649887, 22383711158,
  22295370085, 22206624809, 22117473449, 22027914106, 21937940472, 21847554998, 21756755723, 21665540666, 21573907824, 21481850653,
  21389362523, 21296450476, 21203121639, 21109355401, 21015144903, 20920506692, 20825433877, 20729928997, 20634013741, 20537652334,
  20440837632, 20343572127, 20245863246, 20147698784, 20049076311, 19949993359, 19850447450, 19750436064, 19649961756, 19549021976,
  19447608971, 19345720085, 19243357906, 19140519745, 19037213523, 18933425857, 18829137761, 18724357173, 18619081210, 18513400565,
  18407140934, 18300382600, 18193122548, 18085357723, 17977085026, 17868301316, 17759003408, 17649188073, 17538846132, 17427980170,
  17316586815, 17204662646, 17092204192, 16979207931, 16865664096, 16751575257, 16636937728, 16521747780, 16406001600, 16289688863,
  16172812124, 16055367414, 15937350673, 15818757789, 15699584583, 15579826806, 15459480138, 15338533260, 15216988640, 15094841735,
  14972087921, 14848722493, 14724740664, 14600225335, 14475244879, 14349617951, 14223354159, 14096433217, 13968849619, 13840613146,
  13711702704, 13582112493, 13451931623, 13321058895, 13189488121, 13057213018, 12924227141, 12790523927, 12656096691, 12520955722,
  12385076850, 12248452944, 12111076680, 11972958604, 11834073027, 11694412149, 11553986669, 11412769638, 11270810240, 11128061605,
  10984495466, 10840102806, 10694874336, 10548800548, 10401892539, 10254119385, 10105470791, 9955936202, 9805504724, 9654187652,
  9501950958, 9348782769, 9194670879, 9039637013, 8883652002, 8726650445, 8568672870, 8409692784, 8249673050, 8088639505,
  7926531965, 7763385829, 7599126675, 7433775677, 7267304014, 7099690832, 6930920190, 6760967780, 6589808089, 6417422181,
  6243786381, 6068876147, 5892667707, 5715128701, 5536255040, 5355991337, 5174305701, 4991164507, 4806531951, 4620369759,
  4432638067, 4243293227, 4052289711, 3859578068, 3665116725, 3468833678, 3270666971, 3070549396, 2868407227, 2664159538,
  2457717628, 2248982610, 2037848533, 1824183826, 1607846926, 1388674963, 1166477329, 941030071, 712059379, 479229893,
  242113985, 0]

private def c171_out : List Nat :=
[0, 184164210, 367729536, 550695964, 733063481, 914832076, 1096001737, 1276572455, 1456544220, 1635917023,
  1814690856, 1992865713, 2170441587, 2347418473, 2523796365, 2699575260, 2874755155, 3049336046, 3223317932, 3396700812,
  3569484685, 3741669551, 3913255411, 4084242266, 4254630118, 4424418969, 4593608822, 4762199680, 4930191547, 5097584428,
  5264378327, 5430573249, 5596169199, 5761166182, 5925564205, 6089363273, 6252563393, 6415164570, 6577166812, 6738570124,
  6899374513, 7059579986, 7219186549, 7378194208, 7536602970, 7694412840, 7851623824, 8008235928, 8164249157, 8319663515,
  8474479006, 8628695635, 8782313404, 8935332316, 9087752373, 9239573575, 9390795924, 9541419418, 9691444057, 9840869838,
  9989696757, 10137924810, 10285553991, 10432584293, 10579015707, 10724848224, 10870081832, 11014716519, 11158752270, 11302189068,
  11445026896, 11587265733, 11728905557, 11869946344, 12010388067, 12150230697, 12289474203, 12428118551, 12566163705, 12703609625,
  12840456269, 12976703592, 13112351545, 13247400076, 13381849130, 13515698648, 13648948567, 13781598820, 13913649336, 14045100040,
  14175950852, 14306201687, 14435852455, 14564903062, 14693353406, 14821203382, 14948452877, 15075101772, 15201149942, 15326597254,
  15451443567, 15575688732, 15699332592, 15822374980, 15944815738, 16066654717, 16187891780, 16308526802, 16428559665, 16547990261,
  16666818490, 16785044258, 16902667481, 17019688083, 17136105994, 17251921152, 17367133502, 17481742996, 17595749595, 17709153264,
  17821953976, 17934151710, 18045746452, 18156738194, 18267126933, 18376912673, 18486095423, 18594675198, 18702652019, 18810025913,
  18916796912, 19022965053, 19128530377, 19233492932, 19337852768, 19441609941, 19544764511, 19647316542, 19749266102, 19850613263,
  19951358100, 20051500693, 20151041125, 20249979482, 20348315853, 20446050332, 20543183014, 20639713998, 20735643386, 20830971281,
  20925697792, 21019823028, 21113347099, 21206270119, 21298592203, 21390313468, 21481434032, 21571954015, 21661873539, 21751192727,
  21839911703, 21928030592, 22015549520, 22102468613, 22188787999, 22274507806, 22359628161, 22444149193, 22528071031, 22611393802,
  22694117635, 22776242658, 22857768997, 22938696780, 23019026132, 23098757179, 23177890045, 23256424853, 23334361724, 23411700778,
  23488442134, 23564585909, 23640132218, 23715081174, 23789432890, 23863187484, 23936345070, 24008905759, 24080869659, 24152236875,
  24223007507, 24293181653, 24362759407, 24431740861, 24500126103, 24567915217, 24635108281, 24701705370, 24767706552, 24833111892,
  24897921448, 24962135274, 25025753418, 25088775921, 25151202819, 25213034142, 25274269914, 25334910151, 25394954864, 25454404058,
  25513257732, 25571515876, 25629178473, 25686245498, 25742716918, 25798592691, 25853872767, 25908557088, 25962645584, 26016138178,
  26069034783, 26121335302, 26173039627, 26224147640, 26274659214, 26324574209, 26373892474, 26422613846, 26470738150, 26518265198,
  26565194790, 26611526712, 26657260736, 26702396621, 26746934111, 26790872934, 26834212804, 26876953419, 26919094460, 26960635590,
  27001576456, 27041916686, 27081655889, 27120793655, 27159329553, 27197263133, 27234593922, 27271321425, 27307445124, 27342964475,
  27377878910, 27412187834, 27445890623, 27478986627, 27511475163, 27543355517, 27574626943, 27605288660, 27635339848, 27664779649,
  27693607164, 27721821450, 27749421518, 27776406327, 27802774784, 27828525737, 27853657972, 27878170207, 27902061083, 27925329158,
  27947972895, 27969990650, 27991380647, 28012144289, 28032282960, 28051798388, 28070692449, 28088966455, 28106621701, 28123659438,
  28140080925, 28155887402, 28171080090, 28185660193, 28199628871, 28212987291, 28225736601, 28237877933, 28249412398, 28260341064,
  28270664953, 28280385124, 28289502669, 28298018554, 28305933700, 28313249119, 28319965776, 28326084647, 28331606827, 28336533196,
  28340864588, 28344601846, 28347745852, 28350297411, 28352257309, 28353626313, 28354405171, 28354594613, 28354195378, 28353208186,
  28351633709, 28349472598, 28346725516, 28343393106, 28339476054, 28334974963, 28329890322, 28324222664, 28317972501, 28311140874,
  28303727796, 28295733752, 28287159205, 28278004598, 28268270353, 28257956871, 28247064533, 28235593698, 28223544669, 28210917763,
  28197713276, 28183931481, 28169572629, 28154636950, 28139124615, 28123035810, 28106370696, 28089129414, 28071312080, 28052918749,
  28033949492, 28014404355, 27994283361, 27973586508, 27952313769, 27930465095, 27908040409, 27885039570, 27861462451, 27837308901,
  27812578741, 27787271767, 27761387747, 27734926935, 27707889985, 27680276486, 27652086084, 27623318311, 27593972667, 27564048714,
  27533545893, 27502463614, 27470801811, 27438559827, 27405736973, 27372332527, 27338345733, 27303775802, 27268621910, 27232883299,
  27196559072, 27159648297, 27122150005, 27084063293, 27045387114, 27006120381, 26966262076, 26925811030, 26884766368, 26843126946,
  26800891462, 26758058567, 26714626868, 26670594922, 26625961362, 26580724647, 26534883184, 26488435328, 26441379381, 26393713720,
  26345436532, 26296545946, 26247040031, 26196916994, 26146174881, 26094811368, 26042824380, 25990211702, 25936970912, 25883099755,
  25828595637, 25773456186, 25717678608, 25661260250, 25604198305, 25546489862, 25488131932, 25429121403, 25369455031, 25309129480,
  25248141296, 25186486901, 25124162599, 25061164527, 24997488820, 24933131312, 24868087675, 24802353409, 24735923831, 24668794062,
  24600959019, 24532413392, 24463151637, 24393167953, 24322456330, 24251010371, 24178823355, 24105888207, 24032197462, 23957743226,
  23882517133, 23806510286, 23729713221, 23652115760, 23573706958, 23494474979, 23414406944, 23333488738, 23251704728, 23169037411,
  23085466886, 23000969206, 22916085457, 22830813907, 22745152816, 22659162023, 22572868773, 22486178646, 22399089839, 22311596263,
  22223700344, 22135400222, 22046694016, 21957579827, 21868051346, 21778111025, 21687756904, 21596987000, 21505799312, 21414187295,
  21322144318, 21229677425, 21136793742, 21043472657, 20949707312, 20855514255, 20760886593, 20665826866, 20570356764, 20474440511,
  20378070963, 20281250612, 20183986885, 20086267577, 19988090258, 19889452459, 19790351704, 19690785472, 19590756317, 19490261691,
  19389293840, 19287850108, 19185933083, 19083540076, 18980679008, 18877336496, 18773493554, 18669158120, 18564327311, 18459091819,
  18353277341, 18246964160, 18140149262, 18032829590, 17925002047, 17816663491, 17707810737, 17598440556, 17488543769, 17378122960,
  17267174758, 17155695743, 17043682443, 16931131335, 16818032654, 16704388968, 16590196592, 16475451797, 16360150771, 16244283187,
  16127851601, 16010852044, 15893280457, 15775132727, 15656404674, 15537092051, 15417190537, 15296688812, 15175589345, 15053887593,
  14931578933, 14808658659, 14685121984, 14561051809, 14436516507, 14311334733, 14185516095, 14059040307, 13931901863, 13804110544,
  13675645256, 13546500199, 13416764483, 13286336909, 13155211289, 13023381340, 12890840617, 12757582557, 12623600474, 12488904659,
  12353470940, 12217292188, 12080361078, 11942688156, 11804247732, 11665032008, 11525051681, 11384279804, 11242765560, 11100462078,
  10957341093, 10813393587, 10668610271, 10522981637, 10376518782, 10229190781, 10080987340, 9931897905, 9781911580, 9631039662,
  9479248121, 9326525085, 9172858349, 9018269637, 8862729780, 8706173377, 8548640956, 8390106023, 8230531443, 8069943052,
  7908280665, 7745579682, 7581765681, 7416859836, 7250833326, 7083665298, 6915339810, 6745832554, 6575118017, 6403177263,
  6229986617, 6055521536, 5879758250, 5702664398, 5524235891, 5344417341, 5163176858, 4980480818, 4796293415, 4610576377,
  4423289839, 4234390153, 4043831791, 3851565301, 3657549111, 3461711218, 3263989664, 3064317243, 2862620227, 2658817692,
  2452820935, 2244531071, 2033842148, 1820622595, 1604730849, 1386004040, 1164251560, 939249455, 710723917, 478339585,
  241668831, 0]

private def c172_m0 : List Nat :=
[0, 181893568, 363195179, 543904848, 724022592, 903548427, 1082482372, 1260824444, 1438574662, 1615733045,
  1792299612, 1968274384, 2143657381, 2318448624, 2492648135, 2666255936, 2839272049, 3011696497, 3183529303, 3354770491,
  3525420085, 3695478108, 3864944586, 4033819542, 4202103002, 4369794990, 4536895532, 4703404653, 4869322378, 5034648732,
  5199383741, 5363527431, 5527079826, 5690040952, 5852410834, 6014189496, 6175376963, 6335973260, 6495978410, 6655392437,
  6814215365, 6972447216, 7130088013, 7287137778, 7443596532, 7599464296, 7754741089, 7909426931, 8063521840, 8217025834,
  8369938930, 8522261143, 8673992487, 8825132977, 8975682625, 9125641442, 9275009437, 9423786620, 9571972997, 9719568574,
  9866573356, 10012987344, 10158810539, 10304042940, 10448684544, 10592735346, 10736195339, 10879064513, 11021342857, 11163030357,
  11304126996, 11444632756, 11584547615, 11723871548, 11862604528, 12000746525, 12138297505, 12275257431, 12411626263, 12547403957,
  12682590465, 12817185736, 12951189714, 13084602339, 13217423547, 13349653270, 13481291433, 13612337958, 13742792760, 13872655750,
  14001926832, 14130605905, 14258692860, 14386187583, 14513089951, 14639399835, 14765117097, 14890241590, 15014773158, 15138711655,
  15262056941, 15384808887, 15506967371, 15628532282, 15749503520, 15869880993, 15989664617, 16108854314, 16227450014, 16345451654,
  16462859179, 16579672541, 16695891698, 16811516614, 16926547260, 17040983614, 17154825660, 17268073388, 17380726793, 17492785876,
  17604250644, 17715121110, 17825397291, 17935079210, 18044166895, 18152660379, 18260559700, 18367864903, 18474576034, 18580693146,
  18686216295, 18791145542, 18895480951, 18999222591, 19102370533, 19204924852, 19306885627, 19408252941, 19509026878, 19609207527,
  19708794980, 19807789331, 19906190677, 20003999118, 20101214756, 20197837696, 20293868043, 20389305909, 20484151405, 20578404643,
  20672065738, 20765134805, 20857611961, 20949497326, 21040791019, 21131493161, 21221603875, 21311123283, 21400051508, 21488388675,
  21576134908, 21663290332, 21749855072, 21835829253, 21921213000, 22006006438, 22090209692, 22173822885, 22256846141, 22339279582,
  22421123330, 22502377506, 22583042230, 22663117620, 22742603794, 22821500867, 22899808953, 22977528164, 23054658610, 23131200399,
  23207153638, 23282518432, 23357294892, 23431483123, 23505083229, 23578095310, 23650519462, 23722355777, 23793604345, 23864265250,
  23934338576, 24003824403, 24072722804, 24141033849, 24208757604, 24275894127, 24342443473, 24408405691, 24473780825, 24538568912,
  24602769985, 24666384069, 24729411185, 24791851345, 24853704557, 24914970821, 24975650131, 25035742476, 25095247835, 25154166182,
  25212497480, 25270241686, 25327398748, 25383968606, 25439951189, 25495346419, 25550154208, 25604374458, 25658007061, 25711051899,
  25763508844, 25815377758, 25866658491, 25917350881, 25967454755, 26016969929, 26065896204, 26114233370, 26161981202, 26209139464,
  26255707904, 26301686257, 26347074241, 26391871561, 26436077905, 26479692945, 26522716336, 26565147715, 26606986702, 26648232898,
  26688885884, 26728945221, 26768410451, 26807281094, 26845556648, 26883236587, 26920320361, 26956807394, 26992697086, 27027988808,
  27062681902, 27096775682, 27130269429, 27163162393, 27195453788, 27227142791, 27258228542, 27288710140, 27318586640, 27347857050,
  27376520331, 27404575390, 27432021077, 27458856179, 27485079418, 27510689439, 27535684806, 27560063989, 27583825352, 27606967130,
  27629490691, 27651397385, 27672688543, 27693365480, 27713429849, 27732883453, 27751727536, 27769963324, 27787592000, 27804614755,
  27821032761, 27836847174, 27852059130, 27866669724, 27880680058, 27894091215, 27906904262, 27919120247, 27930740175, 27941765005,
  27952195733, 27962033389, 27971278879, 27979933062, 27987996890, 27995471268, 28002357111, 28008655455, 28014367122, 28019492887,
  28024033536, 28027989893, 28031362706, 28034152705, 28036360601, 28037987087, 28039032837, 28039498536, 28039384850, 28038692396,
  28037421773, 28035573590, 28033148438, 28030146950, 28026569677, 28022417058, 28017689574, 28012387688, 28006512386, 28000063636,
  27993041873, 27985447511, 27977280944, 27968542547, 27959232673, 27949351655, 27938899805, 27927877380, 27916284652, 27904121869,
  27891389260, 27878087031, 27864215368, 27849774397, 27834764260, 27819185076, 27803036941, 27786319929, 27769034054, 27751179344,
  27732755805, 27713763417, 27694202138, 27674071902, 27653372618, 27632104170, 27610266378, 27587859077, 27564882077, 27541335161,
  27517218086, 27492530584, 27467272870, 27441445554, 27415048189, 27388080387, 27360541644, 27332431427, 27303749262, 27274494557,
  27244666688, 27214265553, 27183290462, 27151740694, 27119615496, 27086914080, 27053635626, 27019779280, 26985344252, 26950329616,
  26914734410, 26878557635, 26841798360, 26804455509, 26766527968, 26728014690, 26688914479, 26649226432, 26608949377, 26568081986,
  26526622885, 26484570656, 26441923832, 26398681020, 26354840656, 26310401123, 26265360754, 26219717828, 26173470699, 26126617534,
  26079156440, 26031085465, 25982402794, 25933106454, 25883194103, 25832663648, 25781512853, 25729739281, 25677340659, 25624314376,
  25570658043, 25516368852, 25461444135, 25405881071, 25349676734, 25292828124, 25235332115, 25177185453, 25118384791, 25058926665,
  24998807487, 24938023553, 24876570993, 24814445934, 24751644204, 24688161470, 24623993229, 24559134796, 24493581290, 24427327628,
  24360368501, 24292698368, 24224311431, 24155201685, 24085362741, 24014787888, 23943470061, 23871401809, 23798575254, 23724982047,
  23650613314, 23575459615, 23499510801, 23422755959, 23345183293, 23266779966, 23187531914, 23107423563, 23026437480, 22944553848,
  22861748826, 22778559439, 22694983982, 22611020724, 22526667925, 22441985424, 22357000467, 22271618633, 22185838119, 22099652836,
  22013065209, 21926073379, 21838675466, 21750869569, 21662649381, 21574017353, 21484971524, 21395509913, 21305630518, 21215326793,
  21124592109, 21033433509, 20941858118, 20849845326, 20757388274, 20664503510, 20571184141, 20477432707, 20383270898, 20288662938,
  20193601682, 20098089623, 20002134188, 19905723173, 19808854147, 19711524641, 19613732178, 19515474238, 19416753376, 19317567043,
  19217907485, 19117772046, 19017163314, 18916078600, 18814525824, 18712491605, 18609956955, 18506929814, 18403407298, 18299480099,
  18194973914, 18089969026, 17984462421, 17878451042, 17771931792, 17664901529, 17557357068, 17449295179, 17340706685, 17231594169,
  17121954260, 17011783537, 16901078530, 16789835715, 16678045327, 16565709934, 16452825851, 16339389349, 16225396616, 16110837325,
  15995714032, 15880022768, 15763759474, 15646920037, 15529500277, 15411495946, 15292902724, 15173709292, 15053918118, 14933524659,
  14812524291, 14690912309, 14568683927, 14445922045, 14322695035, 14198821554, 14074311208, 13949143713, 13823313562, 13696830536,
  13569673541, 13441836777, 13313409354, 13184290072, 13054472745, 12923951088, 12792718657, 12660768889, 12528095099, 12394707576,
  12260582150, 12125711691, 11990088874, 11853724245, 11716592114, 11578684682, 11440012648, 11300549064, 11160343112, 11019347923,
  10877535230, 10734896017, 10591420994, 10447100652, 10301946089, 10155926381, 10009031233, 9861250090, 9712572058, 9563008433,
  9412525185, 9261110442, 9108751999, 8955471580, 8801240016, 8645991906, 8489767778, 8332541138, 8174274851, 8014994752,
  7854640658, 7693247968, 7530742260, 7367144708, 7202426491, 7036566756, 6869549561, 6701350598, 6531944353, 6361311892,
  6189429539, 6016272751, 5841817757, 5666032198, 5488911984, 5310401727, 5130469537, 4949081790, 4766202680, 4581793935,
  4395815690, 4208224297, 4018974228, 3828016031, 3635308134, 3440778534, 3244365273, 3046001144, 2845612421, 2643118178,
  2438429714, 2231448143, 2022067513, 1810156252, 1595572799, 1378154283, 1157710096, 934016284, 706799038, 475722999,
  240360538, 0]

private def c172_out : List Nat :=
[0, 181885019, 363178108, 543879282, 723988559, 903505955, 1082431488, 1260765176, 1438507038, 1615657093,
  1792215361, 1968181862, 2143556616, 2318339646, 2492530972, 2666130617, 2839138604, 3011554955, 3183379694, 3354612844,
  3525254429, 3695304474, 3864763003, 4033630041, 4201905613, 4369589743, 4536682458, 4703183782, 4869093741, 5034412361,
  5199139667, 5363275684, 5526820438, 5689773954, 5852136257, 6013907372, 6175087324, 6335676137, 6495673836, 6655080444,
  6813895985, 6972120481, 7129753956, 7286796431, 7443247927, 7599108466, 7754378067, 7909056750, 8063144533, 8216641434,
  8369547470, 8521862656, 8673587007, 8824720537, 8975263258, 9125215182, 9274576319, 9423346677, 9571526263, 9719115084,
  9866113143, 10012520443, 10158336984, 10303562765, 10448197784, 10592242035, 10735695512, 10878558205, 11020830102, 11162511190,
  11303601452, 11444100870, 11584009422, 11723327083, 11862053827, 12000189622, 12137734436, 12274688231, 12411050968, 12546822602,
  12682003086, 12816592369, 12950590395, 13083997104, 13216812432, 13349036310, 13480668664, 13611709416, 13742158481, 13872015770,
  14001281187, 14129954631, 14258035994, 14385525161, 14512422010, 14638726411, 14764438227, 14889557311, 15014083506, 15138016666,
  15261356653, 15384103336, 15506256594, 15627816316, 15748782402, 15869154760, 15988933305, 16108117960, 16226708655, 16344705328,
  16462107923, 16578916391, 16695130691, 16810750787, 16925776651, 17040208260, 17154045598, 17267288655, 17379937426, 17491991913,
  17603452122, 17714318066, 17824589763, 17934267235, 18043350510, 18151839621, 18259734607, 18367035511, 18473742381, 18579855269,
  18685374232, 18790299330, 18894630627, 18998368192, 19101512096, 19204062415, 19306019227, 19407382615, 19508152664, 19608329462,
  19707913101, 19806903675, 19905301281, 20003106019, 20100317992, 20196937303, 20292964059, 20388398371, 20483240350, 20577490108,
  20671147759, 20764213420, 20856687207, 20948569239, 21039859637, 21130558521, 21220666013, 21310182236, 21399107313, 21487441368,
  21575184526, 21662336912, 21748898651, 21834869867, 21920250686, 22005041232, 22089241630, 22172852004, 22255872477, 22338303172,
  22420144210, 22501395713, 22582057800, 22662130590, 22741614199, 22820508743, 22898814336, 22976531091, 23053659117, 23130198522,
  23206149412, 23281511894, 23356286077, 23430472067, 23504069967, 23577079878, 23649501895, 23721336111, 23792582616, 23863241493,
  23933312827, 24002796696, 24071693175, 24140002334, 24207724237, 24274858943, 24341406507, 24407366978, 24472740400, 24537526811,
  24601726242, 24665338719, 24728364262, 24790802884, 24852654593, 24913919388, 24974597264, 25034688208, 25094192202, 25153109217,
  25211439218, 25269182161, 25326337994, 25382906656, 25438888078, 25494282181, 25549088876, 25603308066, 25656939643, 25709983489,
  25762439475, 25814307463, 25865587303, 25916278834, 25966381883, 26015896264, 26064821779, 26113158218, 26160905357, 26208062958,
  26254630770, 26300608527, 26345995949, 26390792739, 26434998586, 26478613161, 26521636120, 26564067099, 26605905718, 26647151578,
  26687804260, 26727863326, 26767328317, 26806198752, 26844474130, 26882153924, 26919237585, 26955724537, 26991614179, 27026905883,
  27061598991, 27095692815, 27129186638, 27162079709, 27194371242, 27226060414, 27257146365, 27287628193, 27317504954, 27346775656,
  27375439259, 27403494671, 27430940741, 27457776257, 27483999939, 27509610434, 27534606305, 27558986022, 27582747949, 27605890321,
  27628414506, 27650321853, 27671613694, 27692291342, 27712356452, 27731810826, 27750655708, 27768892323, 27786521855, 27803545493,
  27819964411, 27835779763, 27850992686, 27865604275, 27879615631, 27893027837, 27905841960, 27918059048, 27929680106, 27940706093,
  27951138004, 27960976869, 27970223594, 27978879039, 27986944154, 27994419845, 28001307027, 28007606735, 28013319791, 28018446970,
  28022989058, 28026946879, 28030321180, 28033112692, 28035322125, 28036950172, 28037997507, 28038464815, 28038352762, 28037661965,
  28036393022, 28034546543, 28032123118, 28029123380, 28025547880, 28021397057, 28016671392, 28011371347, 28005497909, 27999051045,
  27992031190, 27984438758, 27976274144, 27967537721, 27958229842, 27948350841, 27937901030, 27926880666, 27915290019, 27903129338,
  27890398852, 27877098767, 27863229268, 27848790482, 27833782551, 27818205593, 27802059704, 27785344959, 27768061371, 27750208968,
  27731787755, 27712797713, 27693238799, 27673110947, 27652414067, 27631148042, 27609312692, 27586907852, 27563933332, 27540388914,
  27516274357, 27491589391, 27466334231, 27440509487, 27414114713, 27387149520, 27359613404, 27331505832, 27302826330, 27273574305,
  27243749133, 27213350713, 27182378355, 27150831337, 27118708906, 27086010274, 27052734621, 27018881093, 26984448899, 26949437114,
  26913844776, 26877670886, 26840914512, 26803574578, 26765649970, 26727139642, 26688042397, 26648357331, 26608083273, 26567218895,
  26525762823, 26483713638, 26441069874, 26397830137, 26353992863, 26309556436, 26264519188, 26218879398, 26172635420, 26125785420,
  26078327506, 26030259726, 25981580265, 25932287149, 25882378036, 25831850833, 25780703305, 25728933014, 25676537687, 25623514713,
  25569861703, 25515575849, 25460654482, 25405094782, 25348893823, 25292048604, 25234556000, 25176412756, 25117615525, 25058160843,
  24998045123, 24937264660, 24875815583, 24813694020, 24750895799, 24687416587, 24623251881, 24558396996, 24492847051, 24426596962,
  24359641420, 24291974884, 24223591557, 24154485433, 24084650123, 24014078915, 23942764746, 23870700164, 23797877290, 23724287776,
  23649922748, 23574772766, 23498827680, 23422076578, 23344507663, 23266108098, 23186863819, 23106759253, 23025776966, 22943897141,
  22861095937, 22777910368, 22694338729, 22610379290, 22526030309, 22441351626, 22356370487, 22270992471, 22185215775, 22099034310,
  22012450501, 21925462489, 21838068394, 21750266315, 21662049945, 21573421735, 21484379725, 21394921932, 21305046355, 21214746449,
  21124015583, 21032860801, 20941289228, 20849280254, 20756827020, 20663946074, 20570630523, 20476882907, 20382724916, 20288120774,
  20193063337, 20097555096, 20001603480, 19905196283, 19808331075, 19711005387, 19613216742, 19514962621, 19416245577, 19317063062,
  19217407322, 19117275701, 19016670787, 18915589891, 18814040933, 18712010532, 18609479700, 18506456377, 18402937679, 18299014298,
  18194511931, 18089510861, 17984008074, 17878000513, 17771485081, 17664458636, 17556917993, 17448859922, 17340275246, 17231166548,
  17121530457, 17011363552, 16900662363, 16789423366, 16677636796, 16565305221, 16452424956, 16338992272, 16225003357, 16110447884,
  15995328409, 15879640963, 15763381487, 15646545868, 15529129926, 15411129414, 15292540010, 15173350396, 15053563040, 14933173399,
  14812176849, 14690568685, 14568344121, 14445586057, 14322362865, 14198493202, 14073986674, 13948822997, 13822996664, 13696517456,
  13569364279, 13441531333, 13313107728, 13183992265, 13054178756, 12923660917, 12792432305, 12660486355, 12527816383, 12394432678,
  12260311070, 12125444429, 11989825430, 11853464619, 11716336306, 11578432692, 11439764476, 11300304710, 11160102576, 11019111205,
  10877302330, 10734666935, 10591195730, 10446879206, 10301728461, 10155712571, 10008821241, 9861043916, 9712369702, 9562809895,
  9412330465, 9260919540, 9108564915, 8955288314, 8801060568, 8645816276, 8489595966, 8332373144, 8174110675, 8014834394,
  7854484118, 7693095246, 7530593356, 7366999622, 7202285223, 7036429306, 6869415929, 6701220784, 6531818358, 6361189715,
  6189311180, 6016158210, 5841707034, 5665925293, 5488808897, 5310302458, 5130374086, 4948990157, 4766114865, 4581709938,
  4395735511, 4208147936, 4018901685, 3827947306, 3635243227, 3440717445, 3244308002, 3045947691, 2845562786, 2643072361,
  2438387715, 2231409962, 2022033150, 1810125707, 1595546072, 1378131374, 1157691005, 934001011, 706787584, 475715363,
  240356720, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 611 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 481 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 102903945 103701650 1000000 tailC_130_1024 481 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 332987190666 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    332987190666 * 797705 ^ 120 ≤ 1 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 611, (runPrimalTours 611 130 1024 120 (gsInitList180 611)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 611) (b := 130) (epsP := 1024) (s_sub_b := 481) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 102903945) (bp := 103701650) (p := 797705) (q := 1000000)
    (D := 1000000000) (A := 332987190666) (B := 1) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 611 170 44000 9 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 441) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 611 171 44000 1 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 440) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 611 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 439) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 611 172 44000 5 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 439) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 611 172 44000 19 c171_out = c172_out := by
  have ha0 : runPrimalTours 611 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 611 172 44000 19 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 611 172 44000 t c171_out) (show (19 : Nat) = 14 + 5 from rfl)).trans
      ((runPrimalTours_add 611 172 44000 14 5 c171_out).trans
        ((congrArg (runPrimalTours 611 172 44000 5) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 611 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 611 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 181884089 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 611 W14_D_FIN W14_EPS_172 (runCone 611 w14OuterCone c172_out) = 181884089 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 181884089 D24 (2260101 * 2260101) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 611 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 611 611 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 611 611 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 611, (gsSchedUQ24_180 611 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 611 w14OuterStages = (runPrimalTours 611 172 W14_EPS_172 19 (runPrimalTours 611 171 W14_EPS_172 1 (runPrimalTours 611 170 W14_EPS_172 9 (runPrimalTours 611 130 W14_EPS_PRE 120 (gsInitList180 611))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 611 w14OuterStages = (runPrimalTours 611 172 44000 19 (runPrimalTours 611 171 44000 1 (runPrimalTours 611 170 44000 9 (runPrimalTours 611 130 1024 120 (gsInitList180 611))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 611, (runPrimalTours 611 170 44000 9 (runPrimalTours 611 130 1024 120 (gsInitList180 611))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 9 h_stage0_le r hr
  have h2 : ∀ r ≤ 611, (runPrimalTours 611 171 44000 1 (runPrimalTours 611 170 44000 9 (runPrimalTours 611 130 1024 120 (gsInitList180 611)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 19 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 611 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 611) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 611) (le_refl 611)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 611) (le_refl 611)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 181884089 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 611 W14_D_FIN W14_EPS_172
            (runCone 611 w14OuterCone (gsSchedUQ24_180 611 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 611 W14_D_FIN W14_EPS_172 (runCone 611 w14OuterCone c172_out) := hmono_n
      _ = 181884089 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((181884089 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2260101 * 2260101 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
