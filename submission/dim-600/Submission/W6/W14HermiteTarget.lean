import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 600` Hermite Multiplier (`gamma = 2052657 / 10000 = 205.265700`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 169x1 -> 170x7 -> 171x1 -> 172x20` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `178653960` (`gamma_exact = 205.265223 <= 205.265700`).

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
def W14_GAMMA_NUM : Nat := 2052657
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 169 1 W14_EPS_172
  , .primal 170 7 W14_EPS_172
  , .primal 171 1 W14_EPS_172
  , .primal 172 20 W14_EPS_172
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
[0, 1513006912, 3020962048, 4523865408, 6021716992, 7514516800, 9002264832, 10484961088, 11962605568, 13435198272,
  14902739200, 16365228352, 17822665728, 19275051328, 20722385152, 22164667200, 23601897472, 25034075968, 26461202688, 27883277632,
  29300300800, 30712272192, 32119191808, 33521059648, 34917875712, 36309640000, 37696352512, 39078013248, 40454622208, 41826179392,
  43192684800, 44554138432, 45910540288, 47261890368, 48608188672, 49949435200, 51285629952, 52616772928, 53942864128, 55263903552,
  56579891200, 57890827072, 59196711168, 60497543488, 61793324032, 63084052800, 64369729792, 65650355008, 66925928448, 68196450112,
  69461920000, 70722338112, 71977704448, 73228019008, 74473281792, 75713492800, 76948652032, 78178759488, 79403815168, 80623819072,
  81838771200, 83048671552, 84253520128, 85453316928, 86648061952, 87837755200, 89022396672, 90201986368, 91376524288, 92546010432,
  93710444800, 94869827392, 96024158208, 97173437248, 98317664512, 99456840000, 100590963712, 101720035648, 102844055808, 103963024192,
  105076940800, 106185805632, 107289618688, 108388379968, 109482089472, 110570747200, 111654353152, 112732907328, 113806409728, 114874860352,
  115938259200, 116996606272, 118049901568, 119098145088, 120141336832, 121179476800, 122212564992, 123240601408, 124263586048, 125281518912,
  126294400000, 127302229312, 128305006848, 129302732608, 130295406592, 131283028800, 132265599232, 133243117888, 134215584768, 135182999872,
  136145363200, 137102674752, 138054934528, 139002142528, 139944298752, 140881403200, 141813455872, 142740456768, 143662405888, 144579303232,
  145491148800, 146397942592, 147299684608, 148196374848, 149088013312, 149974600000, 150856134912, 151732618048, 152604049408, 153470428992,
  154331756800, 155188032832, 156039257088, 156885429568, 157726550272, 158562619200, 159393636352, 160219601728, 161040515328, 161856377152,
  162667187200, 163472945472, 164273651968, 165069306688, 165859909632, 166645460800, 167425960192, 168201407808, 168971803648, 169737147712,
  170497440000, 171252680512, 172002869248, 172748006208, 173488091392, 174223124800, 174953106432, 175678036288, 176397914368, 177112740672,
  177822515200, 178527237952, 179226908928, 179921528128, 180611095552, 181295611200, 181975075072, 182649487168, 183318847488, 183983156032,
  184642412800, 185296617792, 185945771008, 186589872448, 187228922112, 187862920000, 188491866112, 189115760448, 189734603008, 190348393792,
  190957132800, 191560820032, 192159455488, 192753039168, 193341571072, 193925051200, 194503479552, 195076856128, 195645180928, 196208453952,
  196766675200, 197319844672, 197867962368, 198411028288, 198949042432, 199482004800, 200009915392, 200532774208, 201050581248, 201563336512,
  202071040000, 202573691712, 203071291648, 203563839808, 204051336192, 204533780800, 205011173632, 205483514688, 205950803968, 206413041472,
  206870227200, 207322361152, 207769443328, 208211473728, 208648452352, 209080379200, 209507254272, 209929077568, 210345849088, 210757568832,
  211164236800, 211565852992, 211962417408, 212353930048, 212740390912, 213121800000, 213498157312, 213869462848, 214235716608, 214596918592,
  214953068800, 215304167232, 215650213888, 215991208768, 216327151872, 216658043200, 216983882752, 217304670528, 217620406528, 217931090752,
  218236723200, 218537303872, 218832832768, 219123309888, 219408735232, 219689108800, 219964430592, 220234700608, 220499918848, 220760085312,
  221015200000, 221265262912, 221510274048, 221750233408, 221985140992, 222214996800, 222439800832, 222659553088, 222874253568, 223083902272,
  223288499200, 223488044352, 223682537728, 223871979328, 224056369152, 224235707200, 224409993472, 224579227968, 224743410688, 224902541632,
  225056620800, 225205648192, 225349623808, 225488547648, 225622419712, 225751240000, 225875008512, 225993725248, 226107390208, 226216003392,
  226319564800, 226418074432, 226511532288, 226599938368, 226683292672, 226761595200, 226834845952, 226903044928, 226966192128, 227024287552,
  227077331200, 227125323072, 227168263168, 227206151488, 227238988032, 227266772800, 227289505792, 227307187008, 227319816448, 227327394112,
  227329920000, 227327394112, 227319816448, 227307187008, 227289505792, 227266772800, 227238988032, 227206151488, 227168263168, 227125323072,
  227077331200, 227024287552, 226966192128, 226903044928, 226834845952, 226761595200, 226683292672, 226599938368, 226511532288, 226418074432,
  226319564800, 226216003392, 226107390208, 225993725248, 225875008512, 225751240000, 225622419712, 225488547648, 225349623808, 225205648192,
  225056620800, 224902541632, 224743410688, 224579227968, 224409993472, 224235707200, 224056369152, 223871979328, 223682537728, 223488044352,
  223288499200, 223083902272, 222874253568, 222659553088, 222439800832, 222214996800, 221985140992, 221750233408, 221510274048, 221265262912,
  221015200000, 220760085312, 220499918848, 220234700608, 219964430592, 219689108800, 219408735232, 219123309888, 218832832768, 218537303872,
  218236723200, 217931090752, 217620406528, 217304670528, 216983882752, 216658043200, 216327151872, 215991208768, 215650213888, 215304167232,
  214953068800, 214596918592, 214235716608, 213869462848, 213498157312, 213121800000, 212740390912, 212353930048, 211962417408, 211565852992,
  211164236800, 210757568832, 210345849088, 209929077568, 209507254272, 209080379200, 208648452352, 208211473728, 207769443328, 207322361152,
  206870227200, 206413041472, 205950803968, 205483514688, 205011173632, 204533780800, 204051336192, 203563839808, 203071291648, 202573691712,
  202071040000, 201563336512, 201050581248, 200532774208, 200009915392, 199482004800, 198949042432, 198411028288, 197867962368, 197319844672,
  196766675200, 196208453952, 195645180928, 195076856128, 194503479552, 193925051200, 193341571072, 192753039168, 192159455488, 191560820032,
  190957132800, 190348393792, 189734603008, 189115760448, 188491866112, 187862920000, 187228922112, 186589872448, 185945771008, 185296617792,
  184642412800, 183983156032, 183318847488, 182649487168, 181975075072, 181295611200, 180611095552, 179921528128, 179226908928, 178527237952,
  177822515200, 177112740672, 176397914368, 175678036288, 174953106432, 174223124800, 173488091392, 172748006208, 172002869248, 171252680512,
  170497440000, 169737147712, 168971803648, 168201407808, 167425960192, 166645460800, 165859909632, 165069306688, 164273651968, 163472945472,
  162667187200, 161856377152, 161040515328, 160219601728, 159393636352, 158562619200, 157726550272, 156885429568, 156039257088, 155188032832,
  154331756800, 153470428992, 152604049408, 151732618048, 150856134912, 149974600000, 149088013312, 148196374848, 147299684608, 146397942592,
  145491148800, 144579303232, 143662405888, 142740456768, 141813455872, 140881403200, 139944298752, 139002142528, 138054934528, 137102674752,
  136145363200, 135182999872, 134215584768, 133243117888, 132265599232, 131283028800, 130295406592, 129302732608, 128305006848, 127302229312,
  126294400000, 125281518912, 124263586048, 123240601408, 122212564992, 121179476800, 120141336832, 119098145088, 118049901568, 116996606272,
  115938259200, 114874860352, 113806409728, 112732907328, 111654353152, 110570747200, 109482089472, 108388379968, 107289618688, 106185805632,
  105076940800, 103963024192, 102844055808, 101720035648, 100590963712, 99456840000, 98317664512, 97173437248, 96024158208, 94869827392,
  93710444800, 92546010432, 91376524288, 90201986368, 89022396672, 87837755200, 86648061952, 85453316928, 84253520128, 83048671552,
  81838771200, 80623819072, 79403815168, 78178759488, 76948652032, 75713492800, 74473281792, 73228019008, 71977704448, 70722338112,
  69461920000, 68196450112, 66925928448, 65650355008, 64369729792, 63084052800, 61793324032, 60497543488, 59196711168, 57890827072,
  56579891200, 55263903552, 53942864128, 52616772928, 51285629952, 49949435200, 48608188672, 47261890368, 45910540288, 44554138432,
  43192684800, 41826179392, 40454622208, 39078013248, 37696352512, 36309640000, 34917875712, 33521059648, 32119191808, 30712272192,
  29300300800, 27883277632, 26461202688, 25034075968, 23601897472, 22164667200, 20722385152, 19275051328, 17822665728, 16365228352,
  14902739200, 13435198272, 11962605568, 10484961088, 9002264832, 7514516800, 6021716992, 4523865408, 3020962048, 1513006912,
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
[0, 216443061, 432166560, 647170494, 861454860, 1075019657, 1287864882, 1499990533, 1711396609, 1922083108,
  2132050028, 2341297369, 2549825129, 2757633308, 2964721905, 3171090919, 3376740351, 3581670200, 3785880467, 3989371153,
  4192142259, 4394193786, 4595525735, 4796138108, 4996030907, 5195204134, 5393657792, 5591391883, 5788406411, 5984701379,
  6180276791, 6375132650, 6569268961, 6762685729, 6955382958, 7147360653, 7338618820, 7529157464, 7718976591, 7908076207,
  8096456318, 8284116931, 8471058052, 8657279688, 8842781847, 9027564535, 9211627761, 9394971531, 9577595854, 9759500737,
  9940686188, 10121152215, 10300898827, 10479926031, 10658233835, 10835822248, 11012691277, 11188840931, 11364271217, 11538982143,
  11712973717, 11886245946, 12058798837, 12230632397, 12401746633, 12572141550, 12741817155, 12910773453, 13079010449, 13246528147,
  13413326552, 13579405666, 13744765491, 13909406030, 14073327283, 14236529250, 14399011930, 14560775321, 14721819420, 14882144222,
  15041749722, 15200635913, 15358802785, 15516250329, 15672978533, 15828987382, 15984276862, 16138846957, 16292697648, 16445828918,
  16598240746, 16749933113, 16900905997, 17051159378, 17200693233, 17349507540, 17497602277, 17644977421, 17791632950, 17937568841,
  18082785072, 18227281622, 18371058468, 18514115590, 18656452967, 18798070579, 18938968407, 19079146432, 19218604636, 19357343003,
  19495361516, 19632660160, 19769238922, 19905097788, 20040236747, 20174655787, 20308354899, 20441334075, 20573593308, 20705132593,
  20835951924, 20966051299, 21095430716, 21224090175, 21352029677, 21479249224, 21605748821, 21731528473, 21856588187, 21980927972,
  22104547838, 22227447797, 22349627862, 22471088047, 22591828369, 22711848845, 22831149495, 22949730338, 23067591397, 23184732695,
  23301154257, 23416856108, 23531838276, 23646100789, 23759643676, 23872466968, 23984570696, 24095954893, 24206619593, 24316564830,
  24425790639, 24534297056, 24642084119, 24749151864, 24855500330, 24961129556, 25066039580, 25170230442, 25273702181, 25376454838,
  25478488452, 25579803063, 25680398711, 25780275436, 25879433276, 25977872271, 26075592459, 26172593879, 26268876567, 26364440559,
  26459285891, 26553412596, 26646820708, 26739510258, 26831481276, 26922733791, 27013267829, 27103083414, 27192180569, 27280559314,
  27368219667, 27455161643, 27541385254, 27626890509, 27711677414, 27795745972, 27879096182, 27961728039, 28043641533, 28124836652,
  28205313378, 28285071688, 28364111554, 28442432944, 28520035818, 28596920132, 28673085834, 28748532867, 28823261166, 28897270659,
  28970561266, 29043132898, 29114985459, 29186118842, 29256532932, 29326227602, 29395202714, 29463458120, 29530993659, 29597809156,
  29663904422, 29729279253, 29793933429, 29857866712, 29921078881, 29983569734, 30045339087, 30106386771, 30166712634, 30226316539,
  30285198371, 30343358023, 30400795406, 30457510442, 30513503070, 30568773241, 30623320920, 30677146085, 30730248726, 30782628845,
  30834286455, 30885221582, 30935434262, 30984924541, 31033692476, 31081738133, 31129061589, 31175662928, 31221542244, 31266699639,
  31311135223, 31354849113, 31397841435, 31440112320, 31481661906, 31522490338, 31562597766, 31601984347, 31640650241, 31678595614,
  31715820636, 31752325481, 31788110327, 31823175356, 31857520758, 31891146734, 31924053488, 31956241224, 31987710148, 32018460466,
  32048492385, 32077806110, 32106401846, 32134279803, 32161440189, 32187883210, 32213609069, 32238617968, 32262910104, 32286485671,
  32309344861, 32331487861, 32352914854, 32373626019, 32393621528, 32412901550, 32431466247, 32449315776, 32466450286, 32482869923,
  32498574826, 32513565126, 32527840946, 32541402399, 32554249590, 32566382613, 32577801554, 32588506487, 32598497474, 32607774567,
  32616337807, 32624187221, 32631322823, 32637744614, 32643452582, 32648446701, 32652726928, 32656293206, 32659145461, 32661283601,
  32662707517, 32663417082, 32663412150, 32662692555, 32661258112, 32659108613, 32656243829, 32652663508, 32648367375, 32643355130,
  32637626447, 32631180974, 32624018332, 32616138112, 32607539877, 32598223158, 32588187455, 32577432235, 32565956928, 32553760928,
  32540843590, 32527204230, 32512842120, 32497756490, 32481946522, 32465411351, 32448150061, 32430161680, 32411445179, 32391999470,
  32371823399, 32350915743, 32329275206, 32306900414, 32283789908, 32259942136, 32235355448, 32210028082, 32183958156, 32157143654,
  32129582407, 32101272070, 32072210088, 32042398584, 32011839726, 31980535563, 31948487980, 31915698910, 31882170249, 31847904576,
  31812903110, 31777167676, 31740700065, 31703502028, 31665575280, 31626921498, 31587542322, 31547439355, 31506614117, 31465068136,
  31422802901, 31379819866, 31336120445, 31291706015, 31246577866, 31200737300, 31154185579, 31106923928, 31058953532, 31010275488,
  30960890904, 30910800849, 30860006353, 30808508406, 30756307959, 30703405923, 30649803167, 30595500469, 30540498618, 30484798362,
  30428400410, 30371305426, 30313514035, 30255027494, 30195847576, 30135974645, 30075409137, 30014151329, 29952201453, 29889559814,
  29826226553, 29762201765, 29697486230, 29632079944, 29565982855, 29499194863, 29431715820, 29363545528, 29294683739, 29225130287,
  29154884821, 29083946938, 29012316181, 28939992178, 28866974363, 28793262115, 28718854898, 28643751975, 28567952992, 28491457237,
  28414263787, 28336371657, 28257779797, 28178487093, 28098492524, 28017794841, 27936392723, 27854284780, 27771469549, 27687945664,
  27603711509, 27518765388, 27433105525, 27346730326, 27259637983, 27171826200, 27083293011, 26994036261, 26904053526, 26813342600,
  26721900830, 26629725857, 26536814768, 26443164835, 26348773129, 26253636584, 26157752036, 26061116157, 25963725450, 25865576299,
  25766664934, 25666987425, 25566539690, 25465317431, 25363316350, 25260531759, 25156958758, 25052592230, 24947426820, 24841456921,
  24734676664, 24627079889, 24518660134, 24409410608, 24299324253, 24188393513, 24076610413, 23963966526, 23850452923, 23736060123,
  23620778038, 23504595900, 23387502211, 23269484553, 23150529519, 23030622559, 22909747777, 22787887686, 22665022845, 22541131410,
  22416188470, 22290164328, 22163664538, 22036697022, 21909248401, 21781299691, 21652858833, 21523922946, 21394582726, 21264663872,
  21134246671, 21003328110, 20871905137, 20739974656, 20607533530, 20474578576, 20341106569, 20207108333, 20072586456, 19937537570,
  19801958257, 19665845050, 19529194430, 19391996634, 19254254235, 19115963552, 18977120859, 18837722348, 18697757696, 18557229464,
  18416133686, 18274466308, 18132223221, 17989400250, 17845993151, 17701997608, 17557402308, 17412209723, 17266415315, 17120014465,
  16973002473, 16825374558, 16677213626, 16528588055, 16379316507, 16229408594, 16078844037, 15927617336, 15775738277, 15623185773,
  15469954031, 15316132167, 15161618989, 15006408316, 14850493872, 14693869219, 14536527802, 14378462944, 14219684942, 14060169633,
  13899909896, 13738898415, 13577145745, 13414626205, 13251332006, 13087273856, 12922424817, 12756834082, 12590454792, 12423258691,
  12255236774, 12086379763, 11916678162, 11746143081, 11574743609, 11402469464, 11229310106, 11055254654, 10880314420, 10704455390,
  10527665707, 10349933183, 10171279560, 9991675688, 9811056184, 9629461596, 9446865452, 9263230637, 9078583010, 8892862411,
  8706104264, 8518234174, 8329273342, 8139192976, 7947972253, 7755595263, 7562037733, 7367274186, 7171285725, 6974048715,
  6775538656, 6575731824, 6374595908, 6172126872, 5968269385, 5762991618, 5556260013, 5348038836, 5138289892, 4926973401,
  4714045808, 4499461688, 4283171702, 4065134404, 3845277930, 3623540482, 3399855031, 3174148055, 2946338865, 2716339036,
  2484050006, 2249366215, 2012156568, 1772280100, 1529574709, 1283850809, 1034885879, 782408259, 526086171, 265499148,
  0]

private def eVec130 : List Nat :=
[0, 7314313, 14610678, 21888929, 29148901, 36390430, 43613353, 50817508, 58002733, 65168869,
  72315756, 79443235, 86551150, 93639344, 100707661, 107755946, 114784047, 121791810, 128779084, 135745718,
  142691563, 149616469, 156520289, 163402876, 170264084, 177103768, 183921785, 190717991, 197492244, 204244404,
  210974331, 217681885, 224366928, 231029324, 237668937, 244285631, 250879272, 257449728, 263996866, 270520555,
  277020665, 283497068, 289949634, 296378237, 302782750, 309163050, 315519010, 321850510, 328157425, 334439636,
  340697022, 346929464, 353136843, 359319044, 365475949, 371607444, 377713414, 383793746, 389848329, 395877051,
  401879802, 407856473, 413806955, 419731142, 425628928, 431500207, 437344876, 443162830, 448953969, 454718190,
  460455395, 466165483, 471848356, 477503917, 483132071, 488732721, 494305775, 499851137, 505368717, 510858423,
  516320164, 521753852, 527159398, 532536715, 537885716, 543206316, 548498431, 553761977, 558996872, 564203035,
  569380385, 574528842, 579648329, 584738769, 589800084, 594832199, 599835041, 604808536, 609752612, 614667198,
  619552223, 624407620, 629233318, 634029253, 638795357, 643531566, 648237816, 652914044, 657560189, 662176190,
  666761987, 671317522, 675842737, 680337576, 684801983, 689235904, 693639286, 698012076, 702354224, 706665678,
  710946390, 715196312, 719415397, 723603599, 727760873, 731887174, 735982461, 740046691, 744079824, 748081819,
  752052638, 755992244, 759900599, 763777668, 767623416, 771437810, 775220816, 778972404, 782692543, 786381203,
  790038355, 793663973, 797258028, 800820496, 804351353, 807850573, 811318135, 814754017, 818158197, 821530658,
  824871378, 828180341, 831457530, 834702928, 837916521, 841098295, 844248236, 847366332, 850452572, 853506945,
  856529442, 859520054, 862478775, 865405596, 868300512, 871163519, 873994611, 876793786, 879561042, 882296377,
  884999790, 887671282, 890310854, 892918507, 895494245, 898038072, 900549991, 903030008, 905478130, 907894363,
  910278715, 912631194, 914951810, 917240574, 919497495, 921722586, 923915860, 926077329, 928207008, 930304912,
  932371056, 934405456, 936408130, 938379095, 940318371, 942225976, 944101930, 945946254, 947758969, 949540098,
  951289664, 953007690, 954694200, 956349219, 957972773, 959564888, 961125591, 962654909, 964152872, 965619507,
  967054844, 968458914, 969831747, 971173375, 972483830, 973763147, 975011361, 976228508, 977414628, 978569759,
  979693941, 980787217, 981849629, 982881222, 983882040, 984852130, 985791540, 986700317, 987578512, 988426176,
  989243360, 990030116, 990786499, 991512563, 992208363, 992873958, 993509402, 994114757, 994690079, 995235430,
  995750871, 996236464, 996692271, 997118355, 997514781, 997881614, 998218920, 998526765, 998805216, 999054342,
  999274211, 999464892, 999626455, 999758971, 999862512, 999937148, 999982953, 1000000000, 999988362, 999948114,
  999879330, 999782086, 999656457, 999502521, 999320353, 999110032, 998871634, 998605240, 998310926, 997988773,
  997638860, 997261267, 996856075, 996423365, 995963218, 995475715, 994960938, 994418971, 993849896, 993253795,
  992630753, 991980852, 991304177, 990600813, 989870843, 989114353, 988331428, 987522153, 986686615, 985824898,
  984937089, 984023274, 983083540, 982117974, 981126662, 980109693, 979067152, 977999128, 976905709, 975786981,
  974643034, 973473956, 972279833, 971060756, 969816813, 968548092, 967254681, 965936671, 964594149, 963227206,
  961835929, 960420408, 958980732, 957516992, 956029275, 954517672, 952982272, 951423164, 949840438, 948234184,
  946604491, 944951448, 943275146, 941575674, 939853122, 938107578, 936339133, 934547877, 932733898, 930897287,
  929038132, 927156524, 925252551, 923326304, 921377870, 919407340, 917414803, 915400348, 913364064, 911306040,
  909226364, 907125126, 905002414, 902858394, 900693230, 898507083, 896300116, 894072489, 891824360, 889555888,
  887267228, 884958536, 882629967, 880281673, 877913805, 875526515, 873119951, 870694263, 868249597, 865786098,
  863303913, 860803185, 858284056, 855746667, 853191161, 850617674, 848026347, 845417317, 842790718, 840146688,
  837485359, 834806864, 832111337, 829398907, 826669705, 823923860, 821161500, 818382752, 815587742, 812776595,
  809949435, 807106385, 804247568, 801373105, 798483116, 795577721, 792657038, 789721185, 786770278, 783804434,
  780823766, 777828390, 774818419, 771793964, 768755137, 765702048, 762634808, 759553525, 756458307, 753349262,
  750226495, 747090112, 743940219, 740776918, 737600314, 734410508, 731207602, 727991696, 724762892, 721521287,
  718266981, 715000070, 711720653, 708428826, 705124682, 701808319, 698479829, 695139305, 691786841, 688422529,
  685046458, 681658720, 678259405, 674848601, 671426398, 667992882, 664548140, 661092260, 657625326, 654147424,
  650658638, 647159052, 643648749, 640127811, 636596320, 633054357, 629502004, 625939339, 622366442, 618783392,
  615190267, 611587145, 607974101, 604351214, 600718557, 597076208, 593424239, 589762725, 586091740, 582411356,
  578721646, 575022681, 571314533, 567597272, 563870968, 560135691, 556391510, 552638494, 548876710, 545106225,
  541327107, 537539423, 533743237, 529938616, 526125624, 522304326, 518474786, 514637066, 510791230, 506937341,
  503075460, 499205649, 495335838, 491466027, 487596216, 483726405, 479856594, 475986783, 472116972, 468247161,
  464377350, 460507539, 456637728, 452767917, 448898106, 445028295, 441158484, 437288673, 433418862, 429549051,
  425679240, 421809429, 417939618, 414069807, 410199996, 406330185, 402460374, 398590563, 394720752, 390850941,
  386981130, 383111319, 379241508, 375371697, 371501886, 367632075, 363762264, 359892453, 356022642, 352152831,
  348283020, 344413209, 340543398, 336673587, 332803776, 328933965, 325064154, 321194343, 317324532, 313454721,
  309584910, 305715099, 301845288, 297975477, 294105666, 290235855, 286366044, 282496233, 278626422, 274756611,
  270886800, 267016989, 263147178, 259277367, 255407556, 251537745, 247667934, 243798123, 239928312, 236058501,
  232188690, 228318879, 224449068, 220579257, 216709446, 212839635, 208969824, 205100013, 201230202, 197360391,
  193490580, 189620769, 185750958, 181881147, 178011336, 174141525, 170271714, 166401903, 162532092, 158662281,
  154792470, 150922659, 147052848, 143183037, 139313226, 135443415, 131573604, 127703793, 123833982, 119964171,
  116094360, 112224548, 108354736, 104484924, 100615112, 96745300, 92875488, 89005676, 85135864, 81266052,
  77396240, 73526428, 69656616, 65786804, 61916992, 58047180, 54177368, 50307556, 46437744, 42567932,
  38698120, 34828308, 30958496, 27088684, 23218872, 19349060, 15479248, 11609436, 7739624, 3869812,
  0]

private def u130 : List Nat :=
[0, 216443062, 432166561, 647170495, 861454861, 1075019658, 1287864883, 1499990535, 1711396611, 1922083110,
  2132050030, 2341297371, 2549825131, 2757633311, 2964721908, 3171090922, 3376740354, 3581670203, 3785880470, 3989371156,
  4192142263, 4394193790, 4595525739, 4796138112, 4996030911, 5195204138, 5393657797, 5591391888, 5788406416, 5984701384,
  6180276796, 6375132655, 6569268966, 6762685735, 6955382964, 7147360659, 7338618826, 7529157470, 7718976597, 7908076213,
  8096456325, 8284116938, 8471058059, 8657279695, 8842781854, 9027564542, 9211627768, 9394971539, 9577595862, 9759500745,
  9940686196, 10121152223, 10300898835, 10479926039, 10658233844, 10835822257, 11012691286, 11188840940, 11364271226, 11538982152,
  11712973726, 11886245955, 12058798847, 12230632407, 12401746643, 12572141560, 12741817165, 12910773463, 13079010459, 13246528158,
  13413326563, 13579405677, 13744765502, 13909406041, 14073327294, 14236529261, 14399011941, 14560775332, 14721819432, 14882144234,
  15041749734, 15200635925, 15358802797, 15516250341, 15672978545, 15828987394, 15984276875, 16138846970, 16292697661, 16445828931,
  16598240759, 16749933126, 16900906010, 17051159391, 17200693246, 17349507554, 17497602291, 17644977435, 17791632964, 17937568855,
  18082785086, 18227281636, 18371058482, 18514115604, 18656452982, 18798070594, 18938968422, 19079146447, 19218604651, 19357343018,
  19495361531, 19632660175, 19769238937, 19905097803, 20040236763, 20174655803, 20308354915, 20441334091, 20573593324, 20705132609,
  20835951940, 20966051315, 21095430732, 21224090191, 21352029694, 21479249241, 21605748838, 21731528490, 21856588204, 21980927989,
  22104547855, 22227447814, 22349627879, 22471088064, 22591828386, 22711848862, 22831149513, 22949730356, 23067591415, 23184732713,
  23301154275, 23416856126, 23531838294, 23646100807, 23759643694, 23872466986, 23984570714, 24095954911, 24206619611, 24316564849,
  24425790658, 24534297075, 24642084138, 24749151883, 24855500349, 24961129575, 25066039599, 25170230461, 25273702200, 25376454857,
  25478488471, 25579803082, 25680398730, 25780275456, 25879433296, 25977872291, 26075592479, 26172593899, 26268876587, 26364440579,
  26459285911, 26553412616, 26646820728, 26739510278, 26831481296, 26922733811, 27013267849, 27103083434, 27192180589, 27280559334,
  27368219688, 27455161664, 27541385275, 27626890530, 27711677435, 27795745993, 27879096203, 27961728060, 28043641554, 28124836673,
  28205313399, 28285071709, 28364111575, 28442432965, 28520035839, 28596920153, 28673085855, 28748532888, 28823261187, 28897270680,
  28970561287, 29043132919, 29114985481, 29186118864, 29256532954, 29326227624, 29395202736, 29463458142, 29530993681, 29597809178,
  29663904444, 29729279275, 29793933451, 29857866734, 29921078903, 29983569756, 30045339109, 30106386793, 30166712656, 30226316561,
  30285198393, 30343358045, 30400795428, 30457510464, 30513503092, 30568773263, 30623320942, 30677146107, 30730248748, 30782628867,
  30834286477, 30885221604, 30935434284, 30984924563, 31033692498, 31081738155, 31129061611, 31175662950, 31221542266, 31266699661,
  31311135245, 31354849135, 31397841457, 31440112342, 31481661928, 31522490360, 31562597788, 31601984369, 31640650263, 31678595636,
  31715820658, 31752325503, 31788110349, 31823175378, 31857520780, 31891146756, 31924053510, 31956241246, 31987710170, 32018460488,
  32048492407, 32077806132, 32106401868, 32134279825, 32161440211, 32187883232, 32213609091, 32238617990, 32262910126, 32286485693,
  32309344883, 32331487883, 32352914876, 32373626041, 32393621550, 32412901572, 32431466269, 32449315798, 32466450308, 32482869945,
  32498574848, 32513565148, 32527840968, 32541402421, 32554249612, 32566382635, 32577801576, 32588506509, 32598497496, 32607774589,
  32616337829, 32624187243, 32631322845, 32637744636, 32643452604, 32648446723, 32652726950, 32656293228, 32659145483, 32661283623,
  32662707539, 32663417104, 32663412172, 32662692577, 32661258134, 32659108635, 32656243851, 32652663530, 32648367397, 32643355152,
  32637626469, 32631180996, 32624018354, 32616138134, 32607539899, 32598223179, 32588187476, 32577432256, 32565956949, 32553760949,
  32540843611, 32527204251, 32512842141, 32497756511, 32481946543, 32465411372, 32448150082, 32430161701, 32411445200, 32391999491,
  32371823420, 32350915764, 32329275227, 32306900435, 32283789929, 32259942157, 32235355469, 32210028103, 32183958177, 32157143675,
  32129582428, 32101272090, 32072210108, 32042398604, 32011839746, 31980535583, 31948488000, 31915698930, 31882170269, 31847904596,
  31812903130, 31777167696, 31740700085, 31703502048, 31665575300, 31626921518, 31587542342, 31547439375, 31506614137, 31465068156,
  31422802920, 31379819885, 31336120464, 31291706034, 31246577885, 31200737319, 31154185598, 31106923947, 31058953551, 31010275507,
  30960890923, 30910800868, 30860006372, 30808508425, 30756307978, 30703405942, 30649803186, 30595500488, 30540498636, 30484798380,
  30428400428, 30371305444, 30313514053, 30255027512, 30195847594, 30135974663, 30075409155, 30014151347, 29952201471, 29889559832,
  29826226571, 29762201783, 29697486248, 29632079961, 29565982872, 29499194880, 29431715837, 29363545545, 29294683756, 29225130304,
  29154884838, 29083946955, 29012316198, 28939992195, 28866974380, 28793262132, 28718854915, 28643751992, 28567953008, 28491457253,
  28414263803, 28336371673, 28257779813, 28178487109, 28098492540, 28017794857, 27936392739, 27854284796, 27771469565, 27687945680,
  27603711525, 27518765403, 27433105540, 27346730341, 27259637998, 27171826215, 27083293026, 26994036276, 26904053541, 26813342615,
  26721900845, 26629725872, 26536814783, 26443164850, 26348773144, 26253636598, 26157752050, 26061116171, 25963725464, 25865576313,
  25766664948, 25666987439, 25566539704, 25465317445, 25363316364, 25260531773, 25156958772, 25052592243, 24947426833, 24841456934,
  24734676677, 24627079902, 24518660147, 24409410621, 24299324266, 24188393526, 24076610426, 23963966539, 23850452936, 23736060135,
  23620778050, 23504595912, 23387502223, 23269484565, 23150529531, 23030622571, 22909747789, 22787887698, 22665022857, 22541131422,
  22416188482, 22290164339, 22163664549, 22036697033, 21909248412, 21781299702, 21652858844, 21523922957, 21394582737, 21264663883,
  21134246682, 21003328121, 20871905148, 20739974666, 20607533540, 20474578586, 20341106579, 20207108343, 20072586466, 19937537580,
  19801958267, 19665845060, 19529194440, 19391996644, 19254254245, 19115963561, 18977120868, 18837722357, 18697757705, 18557229473,
  18416133695, 18274466317, 18132223230, 17989400259, 17845993160, 17701997617, 17557402317, 17412209731, 17266415323, 17120014473,
  16973002481, 16825374566, 16677213634, 16528588063, 16379316515, 16229408602, 16078844045, 15927617344, 15775738284, 15623185780,
  15469954038, 15316132174, 15161618996, 15006408323, 14850493879, 14693869226, 14536527809, 14378462951, 14219684949, 14060169640,
  13899909902, 13738898421, 13577145751, 13414626211, 13251332012, 13087273862, 12922424823, 12756834088, 12590454798, 12423258697,
  12255236780, 12086379769, 11916678167, 11746143086, 11574743614, 11402469469, 11229310111, 11055254659, 10880314425, 10704455395,
  10527665712, 10349933188, 10171279565, 9991675693, 9811056188, 9629461600, 9446865456, 9263230641, 9078583014, 8892862415,
  8706104268, 8518234178, 8329273346, 8139192980, 7947972257, 7755595266, 7562037736, 7367274189, 7171285728, 6974048718,
  6775538659, 6575731827, 6374595911, 6172126875, 5968269388, 5762991621, 5556260016, 5348038838, 5138289894, 4926973403,
  4714045810, 4499461690, 4283171704, 4065134406, 3845277932, 3623540484, 3399855033, 3174148057, 2946338867, 2716339037,
  2484050007, 2249366216, 2012156569, 1772280101, 1529574710, 1283850810, 1034885880, 782408260, 526086172, 265499149,
  0]

private def c169_out : List Nat :=
[0, 206329195, 411998723, 617008234, 821357382, 1025045822, 1228073212, 1430439212, 1632143485, 1833185694,
  2033565507, 2233282592, 2432336619, 2630727261, 2828454193, 3025517091, 3221915634, 3417649503, 3612718380, 3807121949,
  4000859896, 4193931909, 4386337678, 4578076894, 4769149250, 4959554440, 5149292161, 5338362110, 5526763987, 5714497492,
  5901562327, 6087958196, 6273684803, 6458741854, 6643129056, 6826846117, 7009892746, 7192268653, 7373973550, 7555007148,
  7735369160, 7915059299, 8094077279, 8272422814, 8450095619, 8627095409, 8803421900, 8979074807, 9154053847, 9328358737,
  9501989195, 9674944940, 9847225691, 10018831169, 10189761096, 10360015196, 10529593192, 10698494811, 10866719779, 11034267825,
  11201138679, 11367332073, 11532847741, 11697685417, 11861844839, 12025325745, 12188127876, 12350250975, 12511694786, 12672459056,
  12832543533, 12991947968, 13150672114, 13308715726, 13466078561, 13622760379, 13778760941, 13934080011, 14088717356, 14242672743,
  14395945944, 14548536732, 14700444882, 14851670172, 15002212383, 15152071297, 15301246699, 15449738377, 15597546120, 15744669721,
  15891108975, 16036863679, 16181933633, 16326318639, 16470018501, 16613033026, 16755362024, 16897005306, 17037962686, 17178233980,
  17317819007, 17456717588, 17594929545, 17732454704, 17869292891, 18005443936, 18140907670, 18275683927, 18409772541, 18543173350,
  18675886193, 18807910910, 18939247344, 19069895340, 19199854743, 19329125401, 19457707162, 19585599878, 19712803400, 19839317581,
  19965142276, 20090277340, 20214722630, 20338478003, 20461543318, 20583918435, 20705603214, 20826597516, 20946901202, 21066514134,
  21185436174, 21303667185, 21421207030, 21538055572, 21654212673, 21769678196, 21884452003, 21998533956, 22111923917, 22224621746,
  22336627303, 22447940447, 22558561036, 22668488926, 22777723973, 22886266030, 22994114949, 23101270580, 23207732771, 23313501368,
  23418576214, 23522957150, 23626644013, 23729636638, 23831934857, 23933538497, 24034447382, 24134661331, 24234180161, 24333003682,
  24431131700, 24528564015, 24625300422, 24721340711, 24816684663, 24911332055, 25005282655, 25098536223, 25191092511, 25282951263,
  25374112212, 25464575081, 25554339583, 25643405417, 25731772270, 25819439843, 25906407851, 25992676024, 26078244103, 26163111844,
  26247279015, 26330745400, 26413510792, 26495574995, 26576937827, 26657599115, 26737558699, 26816816428, 26895372164, 26973225777,
  27050377149, 27126826169, 27202572738, 27277616765, 27351958168, 27425596874, 27498532818, 27570765942, 27642296197, 27713123541,
  27783247940, 27852669366, 27921387798, 27989403221, 28056715627, 28123325013, 28189231382, 28254434743, 28318935109, 28382732499,
  28445826934, 28508218442, 28569907054, 28630892805, 28691175732, 28750755881, 28809633308, 28867808070, 28925280227, 28982049840,
  29038116971, 29093481683, 29148144040, 29202104106, 29255361950, 29307917639, 29359771241, 29410922821, 29461372445, 29511120176,
  29560166076, 29608510204, 29656152619, 29703093375, 29749332525, 29794870117, 29839706198, 29883840810, 29927273991, 29970005775,
  30012036193, 30053365273, 30093993036, 30133919498, 30173144668, 30211668549, 30249491137, 30286612422, 30323032385, 30358751000,
  30393768231, 30428084035, 30461698360, 30494611144, 30526822315, 30558331791, 30589139481, 30619245281, 30648649075, 30677350736,
  30705350122, 30732647080, 30759241442, 30785133027, 30810321638, 30834807062, 30858589071, 30881667420, 30904041847, 30925712071,
  30946677792, 30966938691, 30986494429, 31005344645, 31023488956, 31040926956, 31057658216, 31073682281, 31088998671, 31103606878,
  31117506366, 31130696567, 31143176884, 31154946686, 31166005307, 31176352045, 31185986161, 31194906876, 31203113367, 31210604767,
  31217380161, 31223438584, 31228779015, 31233400378, 31237301534, 31240481277, 31242938329, 31244671333, 31245678847, 31245959334,
  31245511150, 31244332533, 31242421583, 31239776235, 31236398021, 31232288509, 31227449180, 31221881393, 31215586546, 31208566013,
  31200821695, 31192354450, 31183165608, 31173256472, 31162628319, 31151282401, 31139219943, 31126442145, 31112950180, 31098745160,
  31083828206, 31068200412, 31051862846, 31034816548, 31017062532, 30998601748, 30979435156, 30959563688, 30938988248, 30917709713,
  30895728893, 30873046609, 30849663654, 30825580791, 30800798755, 30775318252, 30749139958, 30722264521, 30694692517, 30666424533,
  30637461126, 30607802823, 30577450120, 30546403480, 30514663856, 30482232600, 30449109981, 30415296325, 30380791835, 30345596681,
  30309711090, 30273135162, 30235868963, 30197913085, 30159267519, 30119932219, 30079907101, 30039192045, 29997786892, 29955691445,
  29912905569, 29869428986, 29825261379, 29780402388, 29734851718, 29688608925, 29641673520, 29594045081, 29545723029, 29496707079,
  29446996672, 29396591083, 29345489540, 29293691219, 29241195245, 29188000815, 29134106947, 29079512604, 29024216693, 28968218062,
  28911515635, 28854108139, 28795994240, 28737172538, 28677641772, 28617400514, 28556446959, 28494779551, 28432396589, 28369296160,
  28305476517, 28240935566, 28175671437, 28109681829, 28042964580, 27975517372, 27907337776, 27838423285, 27768771261, 27698378932,
  27627243431, 27555361767, 27482730822, 27409347357, 27335207961, 27260309218, 27184647405, 27108218634, 27031018840, 26953043772,
  26874288977, 26794749793, 26714421328, 26633298451, 26551375769, 26468647675, 26385108170, 26300750926, 26215569255, 26129556073,
  26042703861, 25955004622, 25866449822, 25777030354, 25686736388, 25595557318, 25503481643, 25410496806, 25316589010, 25221742931,
  25125941373, 25029164753, 24931389775, 24833225256, 24734731035, 24635934358, 24536740803, 24437148568, 24337151565, 24236752218,
  24135948668, 24034739034, 23933121417, 23831089508, 23728645759, 23625788210, 23522514878, 23418823762, 23314708317, 23210161913,
  23105191592, 22999804481, 22893979969, 22787711197, 22681014712, 22573883623, 22466320468, 22358346938, 22249927257, 22141054281,
  22031730502, 21921963347, 21811740611, 21701059864, 21589918638, 21478314455, 21366244795, 21253712212, 21140714158, 21027242879,
  20913295719, 20798875266, 20683978831, 20568614335, 20452768395, 20336422025, 20219583163, 20102248926, 19984510006, 19866192100,
  19747375492, 19628057166, 19508234067, 19387903096, 19267061112, 19145704930, 19023831321, 18901431106, 18778506870, 18655055241,
  18531072798, 18406556070, 18281501535, 18155899426, 18029752312, 17903056509, 17775808286, 17648003832, 17519632820, 17390697806,
  17261194822, 17131119807, 17000468649, 16869237169, 16737421118, 16605016176, 16472011024, 16338408130, 16204202951, 16069390863,
  15933967161, 15797927058, 15661353455, 15524314725, 15386629523, 15248307457, 15109328241, 14969686369, 14829391622, 14688422906,
  14546774421, 14404535277, 14261604275, 14117975227, 13973641850, 13828597699, 13682836211, 13536350700, 13389151457, 13241214311,
  13092532131, 12943097593, 12792921243, 12641977392, 12490258240, 12337774486, 12184499181, 12030481509, 11875674600, 11720050187,
  11563599253, 11406312509, 11248180447, 11089214164, 10929382736, 10768675868, 10607083005, 10444593252, 10281217906, 10116922938,
  9951696474, 9785526310, 9618434170, 9450390885, 9281331054, 9111295205, 8940256845, 8768178837, 8595087018, 8420921203,
  8245716792, 8069399364, 7891990091, 7713460154, 7533788698, 7352959782, 7170949098, 6987731133, 6803286951, 6617592877,
  6430624369, 6242357655, 6052760375, 5861828440, 5669506462, 5475762552, 5280563084, 5083872254, 4885651788, 4685861822,
  4484458708, 4281396918, 4076627001, 3870107384, 3661766063, 3451541082, 3239365233, 3025164790, 2808858827, 2590358643,
  2369565351, 2146373000, 1920650019, 1692254845, 1461024608, 1226768700, 989263167, 748234201, 503346441, 254172259,
  0]

private def c170_out : List Nat :=
[0, 182092787, 363582329, 544468606, 724751601, 904431296, 1083507674, 1261980720, 1439850419, 1617116757,
  1793779721, 1969839299, 2145295479, 2320148250, 2494397601, 2668043523, 2841086007, 3013525045, 3185360629, 3356592752,
  3527221406, 3697246586, 3866668286, 4035486500, 4203701224, 4371312452, 4538320181, 4704724406, 4870525123, 5035722328,
  5200316018, 5364306190, 5527692840, 5690475964, 5852655560, 6014231623, 6175204150, 6335573138, 6495338582, 6654500478,
  6813058821, 6971013606, 7128364828, 7285112481, 7441256558, 7596797052, 7751733956, 7906067261, 8059796957, 8212923034,
  8365445481, 8517364286, 8668679436, 8819390916, 8969498710, 9119002802, 9267903173, 9416199803, 9563892671, 9710981754,
  9857467027, 10003348464, 10148626035, 10293299711, 10437369458, 10580835242, 10723697025, 10865954767, 11007608426, 11148657957,
  11289103312, 11428944441, 11568181289, 11706813799, 11844841910, 11982265558, 12119084676, 12255299191, 12390909028, 12525914106,
  12660314341, 12794109643, 12927299919, 13059885068, 13191864986, 13323239562, 13454008679, 13584172214, 13713730038, 13842682013,
  13971027995, 14098767832, 14225901361, 14352428412, 14478348824, 14603662445, 14728369134, 14852468763, 14975961213, 15098846372,
  15221124138, 15342794417, 15463857123, 15584312177, 15704159509, 15823399056, 15942030763, 16060054582, 16177470472, 16294278399,
  16410478337, 16526070265, 16641054169, 16755430042, 16869197883, 16982357696, 17094909492, 17206853288, 17318189106, 17428916976,
  17539036931, 17648549011, 17757453261, 17865749729, 17973438470, 18080519542, 18186993009, 18292858938, 18398117400, 18502768471,
  18606812231, 18710248763, 18813078154, 18915300494, 19016915878, 19117924403, 19218326170, 19318121282, 19417309846, 19515891970,
  19613867769, 19711237357, 19808000850, 19904158367, 19999710029, 20094655958, 20188996279, 20282731118, 20375860604, 20468384865,
  20560304032, 20651618236, 20742327610, 20832432287, 20921932401, 21010828087, 21099119480, 21186806716, 21273889930, 21360369258,
  21446244835, 21531516797, 21616185278, 21700250412, 21783712334, 21866571176, 21948827070, 22030480147, 22111530536, 22191978366,
  22271823763, 22351066853, 22429707758, 22507746600, 22585183501, 22662018587, 22738251980, 22813883800, 22888914163, 22963343183,
  23037170969, 23110397628, 23183023261, 23255047970, 23326471852, 23397295000, 23467517501, 23537139439, 23606160891, 23674581930,
  23742402624, 23809623036, 23876243222, 23942263233, 24007683114, 24072502904, 24136722636, 24200342336, 24263362023, 24325781712,
  24387601410, 24448821117, 24509440825, 24569460519, 24628880174, 24687699757, 24745919229, 24803538539, 24860557628, 24916976427,
  24972794858, 25028012833, 25082630254, 25136647011, 25190062986, 25242878049, 25295092057, 25346704857, 25397716282, 25448126154,
  25497934281, 25547140457, 25595744465, 25643746071, 25691145028, 25737941073, 25784133928, 25829723300, 25874708878, 25919090334,
  25962867322, 26006039479, 26048606423, 26090567751, 26131923041, 26172671850, 26212813713, 26252348143, 26291274629, 26329592635,
  26367301600, 26404400937, 26440890029, 26476768232, 26512034871, 26546689239, 26580730596, 26614158167, 26646971139, 26679168660,
  26710749837, 26741713732, 26772059360, 26801785687, 26830891625, 26859376026, 26887237681, 26914475310, 26941087559, 26967072989,
  26992430065, 27017157145, 27041252455, 27064717429, 27087553484, 27109762380, 27131346027, 27152305768, 27172642928, 27192358789,
  27211454638, 27229931745, 27247791361, 27265034718, 27281663004, 27297677415, 27313079127, 27327869299, 27342049071, 27355619537,
  27368581747, 27380936784, 27392685769, 27403829693, 27414369503, 27424306236, 27433640883, 27442374445, 27450508043, 27458042582,
  27464978919, 27471317921, 27477060495, 27482207468, 27486759650, 27490717831, 27494082782, 27496855254, 27499036010, 27500625792,
  27501625292, 27502035184, 27501856152, 27501088860, 27499734015, 27497792242, 27495264049, 27492149989, 27488450594, 27484166926,
  27479299017, 27473847370, 27467812468, 27461194772, 27453994722, 27446212739, 27437849221, 27428904545, 27419379032, 27409273016,
  27398586809, 27387320702, 27375474964, 27363049840, 27350045518, 27336462198, 27322300059, 27307559256, 27292239921, 27276342125,
  27259865953, 27242811466, 27225178700, 27206967669, 27188178360, 27168810736, 27148864735, 27128340229, 27107237104, 27085555222,
  27063294416, 27040454495, 27017035239, 26993036917, 26968460200, 26943304688, 26917570038, 26891255792, 26864361462, 26836886619,
  26808830713, 26780193164, 26750973919, 26721172330, 26690787716, 26659819363, 26628266525, 26596128420, 26563404231, 26530093208,
  26496194462, 26461707068, 26426630063, 26390962551, 26354703491, 26317851803, 26280406475, 26242366342, 26203730537, 26164497921,
  26124667196, 26084237018, 26043205997, 26001572695, 25959335747, 25916493615, 25873044710, 25828987389, 25784319955, 25739040787,
  25693148075, 25646639948, 25599514475, 25551769864, 25503404163, 25454415045, 25404800435, 25354558117, 25303685666, 25252180826,
  25200041000, 25147263813, 25093846467, 25039786305, 24985080516, 24929726184, 24873720314, 24817059788, 24759741355, 24701761672,
  24643117276, 24583804581, 24523819881, 24463159303, 24401818971, 24339794707, 24277082170, 24213676847, 24149574040, 24084768854,
  24019256188, 23953030715, 23886086871, 23818418834, 23750020571, 23680885662, 23611007360, 23540378562, 23468991774, 23396839068,
  23323912043, 23250201765, 23175698729, 23100392713, 23024272721, 22947326864, 22869542202, 22790904554, 22711398211, 22631005585,
  22549706675, 22467477411, 22384860346, 22301853740, 22218517432, 22134878668, 22050843027, 21966408706, 21881569616, 21796328182,
  21710682545, 21624630825, 21538171121, 21451297126, 21364011291, 21276311655, 21188196237, 21099663035, 21010705503, 20921317012,
  20831504604, 20741275406, 20650608807, 20559497948, 20467959376, 20375986200, 20283580959, 20190765342, 20097503574, 20003788511,
  19909622645, 19815013403, 19719948580, 19624425746, 19528442433, 19431996163, 19335084416, 19237709747, 19139869606, 19041556240,
  18942766993, 18843504453, 18743765932, 18643559349, 18542871323, 18441682866, 18340001918, 18237825594, 18135244588, 18032084596,
  17928425901, 17824265488, 17719600302, 17614427244, 17508743173, 17402544904, 17295829208, 17188586906, 17080820583, 16972526867,
  16863702337, 16754343523, 16644446901, 16534002705, 16423013505, 16311475615, 16199385306, 16086738765, 15973525667, 15859748567,
  15745403496, 15630486395, 15514993151, 15398919584, 15282261446, 15165014417, 15047167178, 14928722197, 14809674931, 14690020756,
  14569754967, 14448872777, 14327457087, 14205576270, 14083048982, 13959884829, 13836063526, 13711579568, 13586442735, 13460631932,
  13334141360, 13207060129, 13079287040, 12950815905, 12821640441, 12691754203, 12561150628, 12429823031, 12297781701, 12165002468,
  12031478202, 11897201577, 11762183140, 11626397202, 11489835963, 11352510122, 11214392731, 11075532972, 10935883976, 10795417476,
  10654124456, 10511995626, 10369021477, 10225213107, 10080539592, 9934990637, 9788555687, 9641223848, 9493006416, 9343869361,
  9193800811, 9042788560, 8890854333, 8737968962, 8584067044, 8429189108, 8273308661, 8116388566, 7958454660, 7799446759,
  7639400262, 7478240747, 7315989388, 7152617364, 6988103822, 6822432819, 6655580049, 6487519997, 6318233728, 6147697567,
  5975886972, 5802778171, 5628338804, 5452564782, 5275400718, 5096814721, 4916773167, 4735240250, 4552177698, 4367545645,
  4181300444, 3993396567, 3803784563, 3612422859, 3419239451, 3224172383, 3027154447, 2828111917, 2626963867, 2423621596,
  2217986217, 2009951780, 1799386712, 1586149451, 1370077128, 1150979133, 928631514, 702760461, 473030614, 239014345,
  0]

private def c171_out : List Nat :=
[0, 181213044, 361826251, 541839608, 721253102, 900066723, 1078280459, 1255894301, 1432908240, 1609322267,
  1785136374, 1960350555, 2134964803, 2308979112, 2482393477, 2655207893, 2827422356, 2999036863, 3170051411, 3340465997,
  3510280618, 3679495273, 3848109961, 4016124680, 4183539429, 4350354207, 4516569014, 4682183850, 4847198714, 5011613607,
  5175428528, 5338643477, 5501258454, 5663273458, 5824688489, 5985503547, 6145718631, 6305333739, 6464348871, 6622764024,
  6780579196, 6937794385, 7094409587, 7250424798, 7405840013, 7560655227, 7714870434, 7868485627, 8021500798, 8173915938,
  8325731037, 8476946084, 8627561067, 8777575971, 8926990782, 9075805483, 9224020057, 9371634483, 9518648740, 9665062806,
  9810876655, 9956090260, 10100703592, 10244716620, 10388129310, 10530941627, 10673153532, 10814764984, 10955775939, 11096186350,
  11235996168, 11375205340, 11513813810, 11651821518, 11789228401, 11926034392, 12062239420, 12197843411, 12332846284, 12467247957,
  12601048340, 12734247340, 12866844858, 12998840791, 13130235028, 13261027453, 13391217943, 13520806370, 13649792597, 13778176480,
  13905957867, 14033136597, 14159712500, 14285685416, 14411055192, 14535821688, 14659984776, 14783544335, 14906500254, 15028852430,
  15150600768, 15271745181, 15392285589, 15512221921, 15631554112, 15750282106, 15868405853, 15985925310, 16102840441, 16219151217,
  16334857616, 16449959621, 16564457222, 16678350416, 16791639204, 16904323594, 17016403599, 17127879239, 17238750540, 17349017532,
  17458680251, 17567738738, 17676193039, 17784043203, 17891289285, 17997931345, 18103969445, 18209403652, 18314234038, 18418460678,
  18522083650, 18625103037, 18727518924, 18829331401, 18930540560, 19031146498, 19131149312, 19230549103, 19329345975, 19427540037,
  19525131397, 19622120167, 19718506459, 19814290389, 19909472073, 20004051630, 20098029181, 20191404848, 20284178753, 20376351021,
  20467921778, 20558891150, 20649259264, 20739026248, 20828192230, 20916757339, 21004721704, 21092085454, 21178848718, 21265011625,
  21350574303, 21435536881, 21519899486, 21603662245, 21686825284, 21769388729, 21851352704, 21932717331, 22013482731, 22093649024,
  22173216328, 22252184760, 22330554433, 22408325463, 22485497968, 22562072064, 22638047863, 22713425474, 22788205004, 22862386555,
  22935970226, 23008956112, 23081344308, 23153134902, 23224327981, 23294923624, 23364921908, 23434322903, 23503126675, 23571333284,
  23638942786, 23705955230, 23772370660, 23838189113, 23903410622, 23968035212, 24032062901, 24095493703, 24158327624, 24220564665,
  24282204818, 24343248068, 24403694393, 24463543761, 24522796133, 24581451461, 24639509688, 24696970748, 24753834566, 24810101056,
  24865770124, 24920841665, 24975315562, 25029191690, 25082469913, 25135150081, 25187232034, 25238715600, 25289600592, 25339886813,
  25389574052, 25438662084, 25487150669, 25535039554, 25582328470, 25629017133, 25675105243, 25720592484, 25765478522, 25809763006,
  25853445567, 25896525816, 25939003346, 25980877730, 26022148519, 26062815243, 26102877410, 26142334504, 26181185985, 26219431286,
  26257069815, 26294100953, 26330524050, 26366338427, 26401543373, 26436138144, 26470121962, 26503494010, 26536253433, 26568399335,
  26599930776, 26630846768, 26661146274, 26690828204, 26719891410, 26748334680, 26776156734, 26803356216, 26829931688, 26855881615,
  26881204356, 26905898138, 26929964371, 26953404447, 26976220100, 26998413212, 27019985104, 27040937076, 27061270387, 27080986302,
  27100086067, 27118570911, 27136442045, 27153700634, 27170347852, 27186384855, 27201812779, 27216632743, 27230845821, 27244453042,
  27257455470, 27269854204, 27281650217, 27292844436, 27303437878, 27313431515, 27322826328, 27331623420, 27339823676, 27347427936,
  27354437049, 27360851903, 27366673308, 27371902057, 27376538923, 27380584659, 27384040000, 27386905692, 27389182461, 27390870984,
  27391971918, 27392485931, 27392413672, 27391755832, 27390513020, 27388685730, 27386274501, 27383279850, 27379702823, 27375543439,
  27370802188, 27365479538, 27359575938, 27353091815, 27346027575, 27338383604, 27330160266, 27321357870, 27311976738, 27302017169,
  27291479443, 27280363816, 27268670522, 27256399737, 27243551652, 27230126433, 27216124225, 27201545150, 27186389268, 27170656654,
  27154347359, 27137461410, 27119998810, 27101959538, 27083343547, 27064150766, 27044381059, 27024034303, 27003110351, 26981609030,
  26959530139, 26936873451, 26913639225, 26889828118, 26865439723, 26840473692, 26814929560, 26788806833, 26762105076, 26734823734,
  26706962221, 26678520476, 26649497846, 26619893645, 26589707156, 26558937628, 26527584275, 26495646277, 26463122880, 26430013191,
  26396316282, 26362031188, 26327157010, 26291692705, 26255637190, 26218989451, 26181748322, 26143912932, 26105482141, 26066454650,
  26026829115, 25986604145, 25945778303, 25904350224, 25862318370, 25819681153, 25776436932, 25732584011, 25688120771, 25643045404,
  25597356042, 25551050756, 25504127757, 25456585095, 25408420449, 25359631749, 25310216781, 25260173128, 25209498538, 25158190420,
  25106246405, 25053663703, 25000439664, 24946571485, 24892056257, 24836890995, 24781072590, 24724597801, 24667463296, 24609665623,
  24551201208, 24492066358, 24432257212, 24371769909, 24310600286, 24248744017, 24186196606, 24122953374, 24059009444, 23994359735,
  23928998942, 23862921522, 23796121678, 23728593402, 23660330301, 23591325656, 23521572395, 23451063057, 23379789750, 23307744110,
  23234917243, 23161299688, 23086881271, 23011651048, 22935597187, 22858706810, 22780965806, 22702358545, 22622867526, 22542472850,
  22461150574, 22379442228, 22297346081, 22214860393, 22132045003, 22048927157, 21965412434, 21881499031, 21797180859, 21712460343,
  21627335624, 21541804822, 21455866036, 21369512959, 21282748042, 21195569324, 21107974824, 21019962540, 20931525926, 20842658353,
  20753366863, 20663658583, 20573512902, 20482922961, 20391905308, 20300453050, 20208568727, 20116274029, 20023533180, 19930339035,
  19836694087, 19742605763, 19648061859, 19553059944, 19457597549, 19361672197, 19265281368, 19168427617, 19071108395, 18973315948,
  18875047620, 18776305998, 18677088395, 18577402730, 18477235622, 18376568083, 18275408053, 18173752647, 18071692559, 17969053485,
  17865915708, 17762276214, 17658131946, 17553479807, 17448316655, 17342639305, 17236444527, 17129723144, 17022477739, 16914704941,
  16806401329, 16697563433, 16588187729, 16478264452, 16367796170, 16256779198, 16145209807, 16033084185, 15920392005, 15807135823,
  15693311670, 15578915487, 15463943161, 15348390512, 15232253292, 15115527181, 14998200860, 14880276797, 14761750449, 14642617192,
  14522872321, 14402511049, 14281616278, 14160256379, 14038250009, 13915606774, 13792306390, 13668343350, 13543727435, 13418437551,
  13292467898, 13165907586, 13038655415, 12910705199, 12782050653, 12652685333, 12522602676, 12391795997, 12260275585, 12128017270,
  11995013922, 11861258216, 11726760698, 11591495678, 11455455357, 11318650434, 11181053961, 11042715120, 10903587042, 10763641460,
  10622869358, 10481261446, 10338808215, 10195520763, 10051368166, 9906340129, 9760426097, 9613615176, 9465918662, 9317302525,
  9167754893, 9017263561, 8865850253, 8713485800, 8560104801, 8405747784, 8250388255, 8093989079, 7936576091, 7778089108,
  7618563529, 7457924932, 7296194491, 7133343385, 6969350761, 6804200677, 6637868825, 6470329691, 6301564341, 6131549099,
  5960259422, 5787671539, 5613753091, 5438499988, 5261856842, 5083791763, 4904271127, 4723259128, 4540717494, 4356606360,
  4170882078, 3983499120, 3794408034, 3603567248, 3410904758, 3216358608, 3019861590, 2821339978, 2620712846, 2417891493,
  2212777033, 2005263514, 1795219364, 1582503022, 1366951617, 1148374541, 926547840, 701197705, 471988777, 238493427,
  0]

private def c172_m0 : List Nat :=
[0, 178662567, 356733385, 534212475, 711099859, 887395559, 1063099599, 1238212001, 1412732789, 1586661987,
  1759999619, 1932745709, 2104900282, 2276463363, 2447434977, 2617815148, 2787603902, 2956801265, 3125407262, 3293421918,
  3460845258, 3627677308, 3793918093, 3959567638, 4124625968, 4289093107, 4452969080, 4616253910, 4778947622, 4941050239,
  5102561783, 5263482277, 5423811743, 5583550202, 5742697675, 5901254182, 6059219742, 6216594374, 6373378094, 6529570920,
  6685172867, 6840183950, 6994604183, 7148433578, 7301672146, 7454319897, 7606376840, 7757842981, 7908718327, 8059002881,
  8208696646, 8357799622, 8506311808, 8654233201, 8801563796, 8948303586, 9094452562, 9240010712, 9384978022, 9529354475,
  9673140053, 9816334734, 9958938494, 10100951305, 10242373136, 10383203955, 10523443724, 10663092403, 10802149948, 10940616311,
  11078491441, 11215775282, 11352467775, 11488568855, 11624078453, 11758996496, 11893322904, 12027057594, 12160200476, 12292751454,
  12424710427, 12556077286, 12686851917, 12817034197, 12946623997, 13075621179, 13204025596, 13331837093, 13459055522, 13585680745,
  13711712631, 13837151060, 13961995920, 14086247111, 14209904541, 14332968125, 14455437786, 14577313454, 14698595067, 14819282569,
  14939375911, 15058875052, 15177779956, 15296090595, 15413806946, 15530928992, 15647456724, 15763390137, 15878729232, 15993474016,
  16107624502, 16221180707, 16334142654, 16446510371, 16558283890, 16669463251, 16780048497, 16890039675, 16999436838, 17108240042,
  17216449348, 17324064820, 17431086526, 17537514538, 17643348931, 17748589784, 17853237179, 17957291202, 18060751941, 18163619487,
  18265893935, 18367575381, 18468663926, 18569159672, 18669062724, 18768373187, 18867091173, 18965216792, 19062750157, 19159691382,
  19256040583, 19351797877, 19446963383, 19541537221, 19635519513, 19728910379, 19821709943, 19913918328, 20005535659, 20096562059,
  20186997654, 20276842569, 20366096928, 20454760857, 20542834481, 20630317924, 20717211310, 20803514762, 20889228403, 20974352355,
  21058886738, 21142831673, 21226187277, 21308953669, 21391130963, 21472719274, 21553718713, 21634129391, 21713951416, 21793184893,
  21871829929, 21949886634, 22027355114, 22104235472, 22180527809, 22256232220, 22331348798, 22405877632, 22479818807, 22553172406,
  22625938509, 22698117190, 22769708519, 22840712560, 22911129373, 22980959012, 23050201526, 23118856960, 23186925351, 23254406730,
  23321301124, 23387608553, 23453329030, 23518462562, 23583009149, 23646968785, 23710341459, 23773127151, 23835325833, 23896937470,
  23957962018, 24018399426, 24078249632, 24137512567, 24196188152, 24254276299, 24311776910, 24368689877, 24425015083, 24480752399,
  24535901686, 24590462796, 24644435566, 24697819824, 24750615384, 24802822048, 24854439606, 24905467834, 24955906495, 25005755337,
  25055014094, 25103682486, 25151760217, 25199246975, 25246142432, 25292446243, 25338158045, 25383277458, 25427804082, 25471737499,
  25515077271, 25557822939, 25599974023, 25641530020, 25682490405, 25722854628, 25762622113, 25801792260, 25840364440, 25878337995,
  25915712238, 25952486452, 25988659885, 26024231752, 26059201230, 26093567459, 26127329537, 26160486520, 26193037416, 26224981186,
  26256316736, 26287042917, 26317158516, 26346662254, 26375552777, 26403828649, 26431488340, 26458530214, 26484952506, 26510756583,
  26535943796, 26560515476, 26584472937, 26607817833, 26630551967, 26652676582, 26674192905, 26695102118, 26715405413, 26735103961,
  26754198918, 26772691422, 26790582566, 26807873452, 26824565164, 26840658768, 26856155313, 26871055803, 26885361197, 26899072492,
  26912190717, 26924716778, 26936651535, 26947995939, 26958750896, 26968917320, 26978496247, 26987488499, 26995894852, 27003716091,
  27010953040, 27017606447, 27023677042, 27029165537, 27034072624, 27038398977, 27042145281, 27045312202, 27047900358, 27049910346,
  27051342777, 27052198240, 27052477369, 27052180716, 27051308719, 27049861860, 27047840600, 27045245927, 27042077808, 27038336677,
  27034022949, 27029137019, 27023679260, 27017650026, 27011049650, 27003878444, 26996136665, 26987824585, 26978942452, 26969490495,
  26959468920, 26948877912, 26937717598, 26925988120, 26913689597, 26900822125, 26887385778, 26873380570, 26858806529, 26843663660,
  26827951944, 26811671339, 26794821778, 26777403171, 26759415402, 26740858291, 26721731673, 26702035357, 26681769126, 26660932739,
  26639525926, 26617548902, 26595002278, 26571885607, 26548198501, 26523940456, 26499110938, 26473709474, 26447735471, 26421188305,
  26394067875, 26366373491, 26338104432, 26309259944, 26279839240, 26249841499, 26219265867, 26188111555, 26156377636, 26124063149,
  26091167095, 26057688542, 26023626415, 25988979599, 25953747048, 25917927565, 25881520247, 25844523923, 25806937264, 25768758897,
  25729987403, 25690621316, 25650659242, 25610099617, 25568940825, 25527181198, 25484819015, 25441852631, 25398280212, 25354099865,
  25309309639, 25263907718, 25217892130, 25171260532, 25124010831, 25076140792, 25027647977, 24978530112, 24928784588, 24878409015,
  24827400586, 24775756631, 24723474331, 24670550760, 24616982916, 24562767675, 24507901782, 24452381890, 24396204535, 24339366130,
  24281862970, 24223691184, 24164846901, 24105325948, 24045123992, 23984236531, 23922658879, 23860386155, 23797413276, 23733734933,
  23669345585, 23604239434, 23538410475, 23471852320, 23404558256, 23336521219, 23267733759, 23198187996, 23127875583, 23056787645,
  22984914742, 22912246725, 22838772681, 22764480814, 22689358287, 22613391036, 22536563487, 22458858207, 22380255379, 22300731162,
  22220822580, 22140527928, 22059845476, 21978773482, 21897371786, 21815667634, 21733566605, 21651066896, 21568162418, 21484855596,
  21401144571, 21317027463, 21232502371, 21147562988, 21062211765, 20976446742, 20890265936, 20803667346, 20716644426, 20629190547,
  20541312752, 20453018166, 20364286179, 20275109932, 20185505973, 20095467409, 20004996780, 19914115776, 19822788621, 19731008171,
  19638776917, 19546102288, 19452972078, 19359383857, 19265335156, 19170823498, 19075846364, 18980406307, 18884500779, 18788122026,
  18691267392, 18593939465, 18496135556, 18397863585, 18299110171, 18199856326, 18100109990, 17999868279, 17899221885, 17797996505,
  17696272422, 17594046622, 17491316048, 17388077603, 17284328145, 17180064489, 17075283405, 16969975716, 16864144005, 16757784901,
  16650894983, 16543470781, 16435508771, 16326999188, 16217944600, 16108341322, 15998185625, 15887473697, 15776195211, 15664352723,
  15551942264, 15438959775, 15325401143, 15211262188, 15096538663, 14981226246, 14865313619, 14748803250, 14631690596, 14513971033,
  14395639856, 14276692279, 14157211202, 14037264997, 13916672321, 13795442780, 13673556090, 13551006744, 13427804523, 13303928333,
  13179372374, 13054225756, 12928387279, 12801850757, 12674609905, 12546658280, 12417989317, 12288596332, 12158489614, 12027644993,
  11896055339, 11763713327, 11630629503, 11496778177, 11362151550, 11226760321, 11090577542, 10953652395, 10815938011, 10677406123,
  10538047715, 10397853497, 10256813960, 10114940202, 9972201299, 9828586956, 9684086618, 9538689391, 9392406571, 9245204128,
  9097070190, 8947992552, 8797992938, 8647042179, 8495074874, 8342131551, 8188185716, 8033200234, 7877200940, 7720127651,
  7562015766, 7402790863, 7242474116, 7081036704, 6918457774, 6754721384, 6589803226, 6423677787, 6256326131, 6087724583,
  5917848600, 5746674411, 5574169657, 5400330248, 5225100796, 5048449411, 4870342469, 4690744164, 4509616224, 4326918784,
  4142608196, 3956638932, 3768961540, 3579534448, 3388285653, 3195153197, 3000069873, 2802961955, 2603748517, 2402340858,
  2198640092, 1992540267, 1783909811, 1572607163, 1358469452, 1141306070, 920893063, 696956623, 469161389, 237079733,
  0]

private def c172_out : List Nat :=
[0, 178654477, 356717231, 534188284, 711067658, 887355376, 1063051460, 1238155934, 1412668822, 1586590147,
  1759919934, 1932658207, 2104804991, 2276360311, 2447324192, 2617696659, 2787477738, 2956667454, 3125265833, 3293272900,
  3460688681, 3627513201, 3793746485, 3959388558, 4124439446, 4288899173, 4452767763, 4616045241, 4778731631, 4940826956,
  5102331239, 5263244502, 5423566768, 5583298058, 5742438392, 5900987791, 6058946274, 6216313860, 6373090566, 6529276409,
  6684871405, 6839875568, 6994288912, 7148111450, 7301343193, 7453984151, 7606034333, 7757493746, 7908362395, 8058640285,
  8208327418, 8357423795, 8505929415, 8653844275, 8801168369, 8947901691, 9094044232, 9239595980, 9384556921, 9528927039,
  9672706315, 9815894727, 9958492251, 10100498860, 10241914523, 10382739207, 10522972875, 10662615487, 10801666999, 10940127363,
  11077996528, 11215274439, 11351961035, 11488056253, 11623560023, 11758472272, 11892792921, 12026521886, 12159659078, 12292204401,
  12424157753, 12555519026, 12686288106, 12816464870, 12946049189, 13075040925, 13203439932, 13331246053, 13458459141, 13585079058,
  13711105674, 13836538868, 13961378528, 14085624555, 14209276856, 14332335347, 14454799950, 14576670596, 14697947222, 14818629773,
  14938718200, 15058212461, 15177112521, 15295418352, 15413129930, 15530247240, 15646770271, 15762699019, 15878033485, 15992773676,
  16106919605, 16220471289, 16333428750, 16445792017, 16557561123, 16668736106, 16779317010, 16889303883, 16998696776, 17107495747,
  17215700855, 17323312165, 17430329745, 17536753667, 17642584006, 17747820841, 17852464254, 17956514331, 18059971160, 18162834832,
  18265105442, 18366783086, 18467867865, 18568359881, 18668259238, 18767566043, 18866280406, 18964402439, 19061932253, 19158869963,
  19255215685, 19350969536, 19446131635, 19540702102, 19634681057, 19728068623, 19820864922, 19913070078, 20004684215, 20095707457,
  20186139930, 20275981758, 20365233066, 20453893979, 20541964622, 20629445120, 20716335596, 20802636173, 20888346975, 20973468123,
  21057999737, 21141941938, 21225294844, 21308058572, 21390233238, 21471818956, 21552815837, 21633223992, 21713043528, 21792274552,
  21870917170, 21948971491, 22026437622, 22103315666, 22179605723, 22255307889, 22330422256, 22404948914, 22478887947, 22552239439,
  22625003469, 22697180111, 22768769435, 22839771506, 22910186383, 22980014120, 23049254766, 23117908365, 23185974955, 23253454568,
  23320347230, 23386652960, 23452371772, 23517503672, 23582048661, 23646006733, 23709377876, 23772162071, 23834359289, 23895969496,
  23956992647, 24017428690, 24077277565, 24136539202, 24195213522, 24253300436, 24310799847, 24367711648, 24424035720, 24479771935,
  24534920154, 24589480228, 24643451995, 24696835281, 24749629902, 24801835659, 24853452343, 24904479728, 24954917578, 25004765642,
  25054023653, 25102691331, 25150768379, 25198254486, 25245149324, 25291452547, 25337163793, 25382282681, 25426808812, 25470741767,
  25514081108, 25556826376, 25598977091, 25640532751, 25681492829, 25721856776, 25761624017, 25800793950, 25839365946, 25877339348,
  25914713469, 25951487591, 25987660963, 26023232799, 26058202277, 26092568536, 26126330674, 26159487746, 26192038762, 26223982681,
  26255318411, 26286044801, 26316160639, 26345664646, 26374555467, 26402831666, 26430491713, 26457533973, 26483956680, 26509761201,
  26534948887, 26559521068, 26583479059, 26606824513, 26629559233, 26651684463, 26673201428, 26694111312, 26714415304, 26734114578,
  26753210288, 26771703571, 26789595521, 26806887240, 26823579812, 26839674302, 26855171759, 26870073187, 26884379546, 26898091831,
  26911211073, 26923738176, 26935674000, 26947019496, 26957775570, 26967943136, 26977523231, 26986516675, 26994924244, 27002746724,
  27009984938, 27016639634, 27022711542, 27028201374, 27033109821, 27037437558, 27041185270, 27044353622, 27046943232, 27048954697,
  27050388627, 27051245613, 27051526288, 27051231203, 27050360796, 27048915549, 27046895923, 27044302906, 27041136464, 27037397033,
  27033085026, 27028200838, 27022744843, 27016717394, 27010118824, 27002949445, 26995209514, 26986899302, 26978019058, 26968569010,
  26958549365, 26947960307, 26936801964, 26925074476, 26912777963, 26899912521, 26886478224, 26872475085, 26857903132, 26842762370,
  26827052781, 26810774322, 26793926926, 26776510503, 26758524937, 26739970047, 26720845668, 26701151610, 26680887656, 26660053563,
  26638649063, 26616674370, 26594130095, 26571015791, 26547331069, 26523075425, 26498248326, 26472849299, 26446877750, 26420333055,
  26393215113, 26365523234, 26337256697, 26308414748, 26278996599, 26249001431, 26218428388, 26187276681, 26155545383, 26123233533,
  26090340132, 26056864249, 26022804807, 25988160692, 25952930858, 25917114108, 25880709538, 25843715978, 25806132098, 25767956526,
  25729187842, 25689824579, 25649865345, 25609308575, 25568152652, 25526395910, 25484036626, 25441073156, 25397503665, 25353326261,
  25308538991, 25263140042, 25217127439, 25170498840, 25123252152, 25075385140, 25026895366, 24977780556, 24928038100, 24877665609,
  24826660275, 24775019430, 24722740252, 24669819816, 24616255121, 24562043042, 24507180324, 24451663620, 24395489466, 24338654275,
  24281154342, 24222985796, 24164144765, 24104627077, 24044428399, 23983544227, 23921969876, 23859700466, 23796730913, 23733055909,
  23668669911, 23603567123, 23537741539, 23471186770, 23403896104, 23335862477, 23267078438, 23197536108, 23127227139, 23056142656,
  22984273220, 22911608682, 22838138128, 22763849761, 22688730745, 22612767017, 22535943002, 22458241267, 22379641994, 22300121343,
  22220216327, 22139925242, 22059246356, 21978177929, 21896779800, 21815079214, 21732981751, 21650485608, 21567584696, 21484281441,
  21400573983, 21316460441, 21231938916, 21147003099, 21061655442, 20975893985, 20889716745, 20803121721, 20716102368, 20628652055,
  20540777826, 20452486807, 20363758386, 20274585705, 20184985312, 20094950314, 20004483251, 19913605813, 19822282224, 19730505340,
  19638277653, 19545606590, 19452479946, 19358895291, 19264850156, 19170342065, 19075368497, 18979932006, 18884030044, 18787654857,
  18690803789, 18593479428, 18495679085, 18397410681, 18298660833, 18199410555, 18099667785, 17999429640, 17898786812, 17797564998,
  17695844481, 17593622247, 17490895239, 17387660360, 17283914468, 17179654378, 17074876861, 16969572738, 16863744593, 16757389055,
  16650502704, 16543082068, 16435123624, 16326617607, 16217566585, 16107966873, 15997814742, 15887106380, 15775831460, 15663992538,
  15551585645, 15438606722, 15325051656, 15210916267, 15096196308, 14980887458, 14864978397, 14748471594, 14631362506, 14513646510,
  14395318900, 14276374889, 14156897378, 14036954740, 13916365630, 13795139655, 13673256531, 13550710751, 13427512096, 13303639472,
  13179087079, 13053944027, 12928109117, 12801576161, 12674338876, 12546390817, 12417725421, 12288336002, 12158232851, 12027391796,
  11895805708, 11763467262, 11630387004, 11496539244, 11361916184, 11226528521, 11090349308, 10953427728, 10815716910, 10677188589,
  10537833747, 10397643095, 10256607125, 10114736934, 9972001597, 9828390820, 9683894049, 9538500388, 9392221134, 9245022257,
  9096891885, 8947817813, 8797821765, 8646874572, 8494910833, 8341971076, 8188028807, 8033046891, 7877051164, 7719981441,
  7561873122, 7402651785, 7242338604, 7080904758, 6918329394, 6754596570, 6589681978, 6423560105, 6256212015, 6087614033,
  5917741616, 5746570994, 5574069806, 5400233963, 5225008077, 5048360258, 4870256882, 4690662143, 4509537769, 4326843895,
  4142536873, 3956571175, 3768897349, 3579473823, 3388228594, 3195099704, 3000019947, 2802915595, 2603705724, 2402301631,
  2198604431, 1992508172, 1783881283, 1572582201, 1358448056, 1141288240, 920878799, 696945925, 469154257, 237076167,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 600 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 470 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 102031647 102822590 1000000 tailC_130_1024 470 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 322369087698 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    322369087698 * 790943 ^ 100 ≤ 22 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 22 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 600, (runPrimalTours 600 130 1024 100 (gsInitList180 600)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 600) (b := 130) (epsP := 1024) (s_sub_b := 470) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 102031647) (bp := 102822590) (p := 790943) (q := 1000000)
    (D := 1000000000) (A := 322369087698) (B := 22) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 600 169 44000 1 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 431) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 600 170 44000 7 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 430) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 600 171 44000 1 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 429) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 600 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 428) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 600 172 44000 6 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 428) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 600 172 44000 20 c171_out = c172_out := by
  have ha0 : runPrimalTours 600 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 600 172 44000 20 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 600 172 44000 t c171_out) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 600 172 44000 14 6 c171_out).trans
        ((congrArg (runPrimalTours 600 172 44000 6) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 600 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 600 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 178653960 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 600 W14_D_FIN W14_EPS_172 (runCone 600 w14OuterCone c172_out) = 178653960 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 178653960 D24 (2052657 * 2052657) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 600 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 600 600 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 600 600 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 600, (gsSchedUQ24_180 600 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 600 w14OuterStages = (runPrimalTours 600 172 W14_EPS_172 20 (runPrimalTours 600 171 W14_EPS_172 1 (runPrimalTours 600 170 W14_EPS_172 7 (runPrimalTours 600 169 W14_EPS_172 1 (runPrimalTours 600 130 W14_EPS_PRE 100 (gsInitList180 600)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 600 w14OuterStages = (runPrimalTours 600 172 44000 20 (runPrimalTours 600 171 44000 1 (runPrimalTours 600 170 44000 7 (runPrimalTours 600 169 44000 1 (runPrimalTours 600 130 1024 100 (gsInitList180 600)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 600, (runPrimalTours 600 169 44000 1 (runPrimalTours 600 130 1024 100 (gsInitList180 600))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h_stage0_le r hr
  have h2 : ∀ r ≤ 600, (runPrimalTours 600 170 44000 7 (runPrimalTours 600 169 44000 1 (runPrimalTours 600 130 1024 100 (gsInitList180 600)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h1 r hr
  have h3 : ∀ r ≤ 600, (runPrimalTours 600 171 44000 1 (runPrimalTours 600 170 44000 7 (runPrimalTours 600 169 44000 1 (runPrimalTours 600 130 1024 100 (gsInitList180 600))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 600 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 600) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 600) (le_refl 600)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 600) (le_refl 600)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 178653960 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 600 W14_D_FIN W14_EPS_172
            (runCone 600 w14OuterCone (gsSchedUQ24_180 600 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 600 W14_D_FIN W14_EPS_172 (runCone 600 w14OuterCone c172_out) := hmono_n
      _ = 178653960 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((178653960 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2052657 * 2052657 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
