import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 528` Hermite Multiplier (`gamma = 1095832 / 10000 = 109.583200`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 170x3 -> 171x5 -> 172x23` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `157594534` (`gamma_exact = 109.583094 <= 109.583200`).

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
def W14_GAMMA_NUM : Nat := 1095832
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 170 3 W14_EPS_172
  , .primal 171 5 W14_EPS_172
  , .primal 172 23 W14_EPS_172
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
[0, 1331142976, 2657234176, 3978273600, 5294261248, 6605197120, 7911081216, 9211913536, 10507694080, 11798422848,
  13084099840, 14364725056, 15640298496, 16910820160, 18176290048, 19436708160, 20692074496, 21942389056, 23187651840, 24427862848,
  25663022080, 26893129536, 28118185216, 29338189120, 30553141248, 31763041600, 32967890176, 34167686976, 35362432000, 36552125248,
  37736766720, 38916356416, 40090894336, 41260380480, 42424814848, 43584197440, 44738528256, 45887807296, 47032034560, 48171210048,
  49305333760, 50434405696, 51558425856, 52677394240, 53791310848, 54900175680, 56003988736, 57102750016, 58196459520, 59285117248,
  60368723200, 61447277376, 62520779776, 63589230400, 64652629248, 65710976320, 66764271616, 67812515136, 68855706880, 69893846848,
  70926935040, 71954971456, 72977956096, 73995888960, 75008770048, 76016599360, 77019376896, 78017102656, 79009776640, 79997398848,
  80979969280, 81957487936, 82929954816, 83897369920, 84859733248, 85817044800, 86769304576, 87716512576, 88658668800, 89595773248,
  90527825920, 91454826816, 92376775936, 93293673280, 94205518848, 95112312640, 96014054656, 96910744896, 97802383360, 98688970048,
  99570504960, 100446988096, 101318419456, 102184799040, 103046126848, 103902402880, 104753627136, 105599799616, 106440920320, 107276989248,
  108108006400, 108933971776, 109754885376, 110570747200, 111381557248, 112187315520, 112988022016, 113783676736, 114574279680, 115359830848,
  116140330240, 116915777856, 117686173696, 118451517760, 119211810048, 119967050560, 120717239296, 121462376256, 122202461440, 122937494848,
  123667476480, 124392406336, 125112284416, 125827110720, 126536885248, 127241608000, 127941278976, 128635898176, 129325465600, 130009981248,
  130689445120, 131363857216, 132033217536, 132697526080, 133356782848, 134010987840, 134660141056, 135304242496, 135943292160, 136577290048,
  137206236160, 137830130496, 138448973056, 139062763840, 139671502848, 140275190080, 140873825536, 141467409216, 142055941120, 142639421248,
  143217849600, 143791226176, 144359550976, 144922824000, 145481045248, 146034214720, 146582332416, 147125398336, 147663412480, 148196374848,
  148724285440, 149247144256, 149764951296, 150277706560, 150785410048, 151288061760, 151785661696, 152278209856, 152765706240, 153248150848,
  153725543680, 154197884736, 154665174016, 155127411520, 155584597248, 156036731200, 156483813376, 156925843776, 157362822400, 157794749248,
  158221624320, 158643447616, 159060219136, 159471938880, 159878606848, 160280223040, 160676787456, 161068300096, 161454760960, 161836170048,
  162212527360, 162583832896, 162950086656, 163311288640, 163667438848, 164018537280, 164364583936, 164705578816, 165041521920, 165372413248,
  165698252800, 166019040576, 166334776576, 166645460800, 166951093248, 167251673920, 167547202816, 167837679936, 168123105280, 168403478848,
  168678800640, 168949070656, 169214288896, 169474455360, 169729570048, 169979632960, 170224644096, 170464603456, 170699511040, 170929366848,
  171154170880, 171373923136, 171588623616, 171798272320, 172002869248, 172202414400, 172396907776, 172586349376, 172770739200, 172950077248,
  173124363520, 173293598016, 173457780736, 173616911680, 173770990848, 173920018240, 174063993856, 174202917696, 174336789760, 174465610048,
  174589378560, 174708095296, 174821760256, 174930373440, 175033934848, 175132444480, 175225902336, 175314308416, 175397662720, 175475965248,
  175549216000, 175617414976, 175680562176, 175738657600, 175791701248, 175839693120, 175882633216, 175920521536, 175953358080, 175981142848,
  176003875840, 176021557056, 176034186496, 176041764160, 176044290048, 176041764160, 176034186496, 176021557056, 176003875840, 175981142848,
  175953358080, 175920521536, 175882633216, 175839693120, 175791701248, 175738657600, 175680562176, 175617414976, 175549216000, 175475965248,
  175397662720, 175314308416, 175225902336, 175132444480, 175033934848, 174930373440, 174821760256, 174708095296, 174589378560, 174465610048,
  174336789760, 174202917696, 174063993856, 173920018240, 173770990848, 173616911680, 173457780736, 173293598016, 173124363520, 172950077248,
  172770739200, 172586349376, 172396907776, 172202414400, 172002869248, 171798272320, 171588623616, 171373923136, 171154170880, 170929366848,
  170699511040, 170464603456, 170224644096, 169979632960, 169729570048, 169474455360, 169214288896, 168949070656, 168678800640, 168403478848,
  168123105280, 167837679936, 167547202816, 167251673920, 166951093248, 166645460800, 166334776576, 166019040576, 165698252800, 165372413248,
  165041521920, 164705578816, 164364583936, 164018537280, 163667438848, 163311288640, 162950086656, 162583832896, 162212527360, 161836170048,
  161454760960, 161068300096, 160676787456, 160280223040, 159878606848, 159471938880, 159060219136, 158643447616, 158221624320, 157794749248,
  157362822400, 156925843776, 156483813376, 156036731200, 155584597248, 155127411520, 154665174016, 154197884736, 153725543680, 153248150848,
  152765706240, 152278209856, 151785661696, 151288061760, 150785410048, 150277706560, 149764951296, 149247144256, 148724285440, 148196374848,
  147663412480, 147125398336, 146582332416, 146034214720, 145481045248, 144922824000, 144359550976, 143791226176, 143217849600, 142639421248,
  142055941120, 141467409216, 140873825536, 140275190080, 139671502848, 139062763840, 138448973056, 137830130496, 137206236160, 136577290048,
  135943292160, 135304242496, 134660141056, 134010987840, 133356782848, 132697526080, 132033217536, 131363857216, 130689445120, 130009981248,
  129325465600, 128635898176, 127941278976, 127241608000, 126536885248, 125827110720, 125112284416, 124392406336, 123667476480, 122937494848,
  122202461440, 121462376256, 120717239296, 119967050560, 119211810048, 118451517760, 117686173696, 116915777856, 116140330240, 115359830848,
  114574279680, 113783676736, 112988022016, 112187315520, 111381557248, 110570747200, 109754885376, 108933971776, 108108006400, 107276989248,
  106440920320, 105599799616, 104753627136, 103902402880, 103046126848, 102184799040, 101318419456, 100446988096, 99570504960, 98688970048,
  97802383360, 96910744896, 96014054656, 95112312640, 94205518848, 93293673280, 92376775936, 91454826816, 90527825920, 89595773248,
  88658668800, 87716512576, 86769304576, 85817044800, 84859733248, 83897369920, 82929954816, 81957487936, 80979969280, 79997398848,
  79009776640, 78017102656, 77019376896, 76016599360, 75008770048, 73995888960, 72977956096, 71954971456, 70926935040, 69893846848,
  68855706880, 67812515136, 66764271616, 65710976320, 64652629248, 63589230400, 62520779776, 61447277376, 60368723200, 59285117248,
  58196459520, 57102750016, 56003988736, 54900175680, 53791310848, 52677394240, 51558425856, 50434405696, 49305333760, 48171210048,
  47032034560, 45887807296, 44738528256, 43584197440, 42424814848, 41260380480, 40090894336, 38916356416, 37736766720, 36552125248,
  35362432000, 34167686976, 32967890176, 31763041600, 30553141248, 29338189120, 28118185216, 26893129536, 25663022080, 24427862848,
  23187651840, 21942389056, 20692074496, 19436708160, 18176290048, 16910820160, 15640298496, 14364725056, 13084099840, 11798422848,
  10507694080, 9211913536, 7911081216, 6605197120, 5294261248, 3978273600, 2657234176, 1331142976, 0]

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
[0, 190672292, 380625298, 569859018, 758373451, 946168595, 1133244447, 1319601002, 1505238255, 1690156198,
  1874354823, 2057834120, 2240594076, 2422634678, 2603955911, 2784557758, 2964440202, 3143603224, 3322046805, 3499770925,
  3676775562, 3853060695, 4028626303, 4203472363, 4377598852, 4551005749, 4723693031, 4895660675, 5066908659, 5237436961,
  5407245560, 5576334435, 5744703565, 5912352930, 6079282511, 6245492289, 6410982246, 6575752366, 6739802632, 6903133029,
  7065743544, 7227634163, 7388804874, 7549255667, 7708986532, 7867997461, 8026288447, 8183859484, 8340710568, 8496841696,
  8652252866, 8806944078, 8960915333, 9114166633, 9266697983, 9418509388, 9569600855, 9719972393, 9869624012, 10018555723,
  10166767540, 10314259478, 10461031553, 10607083782, 10752416184, 10897028780, 11040921592, 11184094643, 11326547958, 11468281562,
  11609295483, 11749589748, 11889164388, 12028019432, 12166154913, 12303570863, 12440267315, 12576244304, 12711501866, 12846040036,
  12979858851, 13112958349, 13245338568, 13376999546, 13507941323, 13638163938, 13767667430, 13896451839, 14024517206, 14151863570,
  14278490971, 14404399448, 14529589041, 14654059789, 14777811730, 14900844902, 15023159342, 15144755087, 15265632171, 15385790629,
  15505230494, 15623951797, 15741954568, 15859238835, 15975804625, 16091651963, 16206780871, 16321191369, 16434883475, 16547857204,
  16660112568, 16771649576, 16882468234, 16992568545, 17101950507, 17210614116, 17318559363, 17425786235, 17532294714, 17638084777,
  17743156396, 17847509538, 17951144165, 18054060231, 18156257686, 18257736472, 18358496524, 18458537770, 18557860130, 18656463515,
  18754347829, 18851512965, 18947958807, 19043685229, 19138692094, 19232979253, 19326546545, 19419393794, 19511520813, 19602927397,
  19693613326, 19783578361, 19872822283, 19961344889, 20049145995, 20136225432, 20222583048, 20308218706, 20393132290, 20477323695,
  20560792830, 20643539619, 20725564000, 20806865924, 20887445356, 20967302274, 21046436668, 21124848540, 21202537903, 21279504783,
  21355749215, 21431271247, 21506070935, 21580148345, 21653503553, 21726136645, 21798047714, 21869236862, 21939704199, 22009449842,
  22078473916, 22146776553, 22214357892, 22281218077, 22347357258, 22412775591, 22477473238, 22541450363, 22604707138, 22667243736,
  22729060335, 22790157117, 22850534271, 22910192000, 22969130507, 23027349996, 23084850673, 23141632744, 23197696415, 23253041893,
  23307669382, 23361579092, 23414771231, 23467246005, 23519003617, 23570044268, 23620368156, 23669975476, 23718866419, 23767041172,
  23814499918, 23861242835, 23907270097, 23952581872, 23997178322, 24041059603, 24084225866, 24126677256, 24168413912, 24209435965,
  24249743538, 24289336744, 24328215687, 24366380463, 24403831157, 24440567842, 24476590582, 24511899428, 24546494421, 24580375587,
  24613542942, 24645996485, 24677736205, 24708762077, 24739074057, 24768672088, 24797556096, 24825725988, 24853181657, 24879922974,
  24905949795, 24931261953, 24955859262, 24979741516, 25002908485, 25025359917, 25047095537, 25068115045, 25088418115, 25108004395,
  25126873506, 25145025039, 25162458556, 25179173590, 25195169640, 25210446173, 25225002619, 25238838372, 25251952787, 25264345179,
  25276014822, 25286960945, 25297182730, 25306679312, 25315449774, 25323493146, 25330808398, 25337394442, 25343250124, 25348374221,
  25352765437, 25356422398, 25359343645, 25361527626, 25362972690, 25363677077, 25363638904, 25362856155, 25361326660, 25359048075,
  25356017846, 25352238095, 25347710990, 25342438579, 25336422749, 25329665432, 25322168524, 25313934604, 25304964891, 25295261210,
  25284825351, 25273659067, 25261764071, 25249142042, 25235794619, 25221723405, 25206929920, 25191415691, 25175182209, 25158230927,
  25140563259, 25122180582, 25103084186, 25083275373, 25062755405, 25041525507, 25019586864, 24996940573, 24973587742, 24949529440,
  24924766697, 24899300503, 24873131809, 24846261525, 24818690522, 24790419577, 24761449479, 24731780976, 24701414776, 24670351545,
  24638591907, 24606137119, 24572988954, 24539147776, 24504614021, 24469387966, 24433469843, 24396859957, 24359558449, 24321565414,
  24282881632, 24243507099, 24203441763, 24162685524, 24121238234, 24079099695, 24036269659, 23992747960, 23948534247, 23903628116,
  23858029112, 23811736862, 23764750800, 23717070305, 23668694841, 23619623671, 23569856441, 23519392439, 23468230742, 23416370365,
  23363810258, 23310549307, 23256586491, 23201920560, 23146550195, 23090474005, 23033690527, 22976198395, 22917995992, 22859081624,
  22799453514, 22739110068, 22678049478, 22616269448, 22553768012, 22490543015, 22426592033, 22361912859, 22296502842, 22230359622,
  22163480286, 22095862105, 22027502152, 21958397360, 21888544565, 21817940439, 21746581485, 21674464087, 21601584474, 21527938718,
  21453522736, 21378332230, 21302362902, 21225610063, 21148068815, 21069734040, 20990600383, 20910662237, 20829913733, 20748348711,
  20665960709, 20582742936, 20498688334, 20413789346, 20328037999, 20241425865, 20153944015, 20065582968, 19976332636, 19886182251,
  19795120315, 19703134410, 19610211129, 19516335922, 19421492893, 19325664555, 19228831467, 19130971784, 19032060597, 18932068208,
  18831600171, 18730664408, 18629247540, 18527330583, 18424921478, 18322017344, 18218708877, 18114821776, 18010436328, 17905549520,
  17800158300, 17694259572, 17587850199, 17480926998, 17373486744, 17265520261, 17157030137, 17048013003, 16938465443, 16828383989,
  16717765122, 16606599079, 16494888433, 16382629502, 16269818562, 16156451803, 16042518904, 15928022424, 15812958399, 15697322773,
  15581111439, 15464320220, 15346944874, 15228981084, 15110417536, 14991256704, 14871494049, 14751124952, 14630144713, 14508548551,
  14386419372, 14263825554, 14140585759, 14016709599, 13892176795, 13766981846, 13641134540, 13514613789, 13387413800, 13259623689,
  13131142264, 13001963344, 12872080653, 12741487753, 12610178089, 12478144983, 12345398734, 12211915178, 12077687194, 11942707466,
  11806986549, 11670498762, 11533236316, 11395209919, 11256392633, 11116833651, 10976486113, 10835321765, 10693331601, 10550506343,
  10406836495, 10262333167, 10116965448, 9970723056, 9823595451, 9675571752, 9526663271, 9376835994, 9226078064, 9074377293,
  8921755423, 8768183304, 8613595553, 8458032718, 8301468327, 8143865265, 7985249391, 7825560545, 7664834151, 7502995814,
  7340066734, 7176018121, 7010829151, 6844483914, 6676958137, 6508226343, 6338269634, 6167064376, 5994586070, 5820810991,
  5645706828, 5469269545, 5291443811, 5112197797, 4931497945, 4749308520, 4565591329, 4380306591, 4193410751, 4004858384,
  3814600151, 3622594606, 3428769885, 3233064190, 3035410492, 2835735269, 2633957832, 2429989755, 2223732478, 2015080440,
  1803902546, 1590057831, 1373384193, 1153692046, 930758869, 704313002, 474022666, 239467396, 0]

private def eVec130 : List Nat :=
[0, 8677756, 17327858, 25950066, 34544146, 43109862, 51646984, 60155278, 68634518, 77084474,
  85504923, 93895639, 102256401, 110586988, 118887182, 127156766, 135395525, 143603246, 151779718, 159924730,
  168038075, 176119547, 184168943, 192186059, 200170695, 208122654, 216041738, 223927753, 231780505, 239599804,
  247385462, 255137289, 262855103, 270538719, 278187955, 285802633, 293382575, 300927605, 308437550, 315912238,
  323351498, 330755165, 338123070, 345455051, 352750946, 360010593, 367233836, 374420519, 381570485, 388683585,
  395759666, 402798582, 409800184, 416764329, 423690875, 430579679, 437430605, 444243514, 451018273, 457754747,
  464452807, 471112323, 477733167, 484315215, 490858343, 497362429, 503827354, 510253001, 516639253, 522985997,
  529293120, 535560513, 541788067, 547975675, 554123233, 560230639, 566297791, 572324591, 578310941, 584256745,
  590161911, 596026346, 601849961, 607632667, 613374378, 619075010, 624734479, 630352705, 635929608, 641465111,
  646959138, 652411616, 657822471, 663191633, 668519034, 673804606, 679048284, 684250004, 689409704, 694527324,
  699602805, 704636089, 709627122, 714575850, 719482220, 724346183, 729167688, 733946689, 738683141, 743376998,
  748028219, 752636763, 757202589, 761725661, 766205942, 770643397, 775037993, 779389697, 783698481, 787964315,
  792187171, 796367025, 800503851, 804597627, 808648331, 812655944, 816620446, 820541821, 824420053, 828255127,
  832047030, 835795752, 839501281, 843163609, 846782728, 850358632, 853891316, 857380777, 860827013, 864230022,
  867589804, 870906362, 874179700, 877409823, 880596742, 883740468, 886841015, 889898399, 892912638, 895883754,
  898811769, 901696708, 904538600, 907337474, 910093360, 912806294, 915476310, 918103446, 920687743, 923229241,
  925727984, 928184018, 930597389, 932968147, 935296342, 937582027, 939825257, 942026086, 944184572, 946300776,
  948374756, 950406577, 952396301, 954343994, 956249722, 958113555, 959935562, 961715814, 963454384, 965151345,
  966806773, 968420744, 969993336, 971524628, 973014701, 974463636, 975871515, 977238423, 978564444, 979849665,
  981094173, 982298056, 983461403, 984584305, 985666852, 986709139, 987711257, 988673301, 989595367, 990477550,
  991319947, 992122656, 992885776, 993609407, 994293648, 994938601, 995544368, 996111052, 996638755, 997127583,
  997577639, 997989030, 998361861, 998696240, 998992273, 999250070, 999469738, 999651387, 999795127, 999901069,
  999969322, 1000000000, 999993213, 999949075, 999867698, 999749196, 999593683, 999401273, 999172081, 998906222,
  998603812, 998264967, 997889803, 997478437, 997030986, 996547568, 996028301, 995473302, 994882689, 994256583,
  993595101, 992898362, 992166488, 991399596, 990597807, 989761242, 988890021, 987984264, 987044092, 986069626,
  985060988, 984018299, 982941680, 981831253, 980687140, 979509462, 978298343, 977053903, 975776265, 974465552,
  973121886, 971745389, 970336184, 968894394, 967420141, 965913548, 964374737, 962803832, 961200956, 959566230,
  957899778, 956201844, 954472670, 952712496, 950921562, 949100102, 947248353, 945366547, 943454916, 941513688,
  939543093, 937543354, 935514697, 933457344, 931371516, 929257432, 927115309, 924945363, 922747808, 920522856,
  918270718, 915991603, 913685719, 911353272, 908994465, 906609502, 904198584, 901761911, 899299680, 896812088,
  894299331, 891761602, 889199093, 886611994, 884000495, 881364784, 878705046, 876021467, 873314230, 870583517,
  867829508, 865052383, 862252319, 859429494, 856584081, 853716255, 850826189, 847914053, 844980016, 842024249,
  839046917, 836048186, 833028222, 829987188, 826925245, 823842554, 820739275, 817615567, 814471586, 811307489,
  808123430, 804919563, 801696040, 798453012, 795190630, 791909042, 788608396, 785288838, 781950515, 778593570,
  775218146, 771824387, 768412432, 764982422, 761534496, 758068792, 754585446, 751084593, 747566370, 744030908,
  740478342, 736908802, 733322419, 729719322, 726099641, 722463502, 718811033, 715142359, 711457604, 707756892,
  704040347, 700308089, 696560240, 692796920, 689018247, 685224341, 681415316, 677591292, 673752381, 669898700,
  666030362, 662147479, 658250163, 654338526, 650412677, 646472727, 642518782, 638550952, 634569342, 630574059,
  626565208, 622542893, 618507218, 614458286, 610396199, 606321057, 602232962, 598132012, 594018308, 589891946,
  585753024, 581601640, 577437888, 573261864, 569073662, 564873376, 560661100, 556436924, 552200941, 547953242,
  543705543, 539457844, 535210145, 530962446, 526714747, 522467048, 518219349, 513971650, 509723951, 505476252,
  501228553, 496980854, 492733155, 488485456, 484237757, 479990058, 475742359, 471494660, 467246961, 462999262,
  458751563, 454503864, 450256165, 446008466, 441760767, 437513068, 433265369, 429017670, 424769971, 420522272,
  416274573, 412026874, 407779175, 403531476, 399283777, 395036078, 390788379, 386540680, 382292981, 378045282,
  373797583, 369549884, 365302185, 361054486, 356806787, 352559088, 348311389, 344063690, 339815991, 335568292,
  331320593, 327072894, 322825195, 318577496, 314329797, 310082098, 305834399, 301586700, 297339000, 293091300,
  288843600, 284595900, 280348200, 276100500, 271852800, 267605100, 263357400, 259109700, 254862000, 250614300,
  246366600, 242118900, 237871200, 233623500, 229375800, 225128100, 220880400, 216632700, 212385000, 208137300,
  203889600, 199641900, 195394200, 191146500, 186898800, 182651100, 178403400, 174155700, 169908000, 165660300,
  161412600, 157164900, 152917200, 148669500, 144421800, 140174100, 135926400, 131678700, 127431000, 123183300,
  118935600, 114687900, 110440200, 106192500, 101944800, 97697100, 93449400, 89201700, 84954000, 80706300,
  76458600, 72210900, 67963200, 63715500, 59467800, 55220100, 50972400, 46724700, 42477000, 38229300,
  33981600, 29733900, 25486200, 21238500, 16990800, 12743100, 8495400, 4247700, 0]

private def u130 : List Nat :=
[0, 190672293, 380625299, 569859019, 758373452, 946168596, 1133244448, 1319601003, 1505238256, 1690156199,
  1874354824, 2057834121, 2240594077, 2422634679, 2603955912, 2784557759, 2964440203, 3143603226, 3322046807, 3499770927,
  3676775564, 3853060697, 4028626305, 4203472365, 4377598854, 4551005751, 4723693033, 4895660677, 5066908661, 5237436963,
  5407245562, 5576334437, 5744703567, 5912352932, 6079282513, 6245492292, 6410982249, 6575752369, 6739802635, 6903133032,
  7065743547, 7227634166, 7388804877, 7549255670, 7708986535, 7867997464, 8026288450, 8183859487, 8340710571, 8496841699,
  8652252869, 8806944081, 8960915336, 9114166636, 9266697986, 9418509392, 9569600859, 9719972397, 9869624016, 10018555727,
  10166767544, 10314259482, 10461031557, 10607083786, 10752416188, 10897028784, 11040921596, 11184094647, 11326547962, 11468281566,
  11609295487, 11749589752, 11889164392, 12028019436, 12166154917, 12303570867, 12440267319, 12576244309, 12711501871, 12846040041,
  12979858856, 13112958354, 13245338573, 13376999551, 13507941328, 13638163943, 13767667435, 13896451844, 14024517211, 14151863575,
  14278490976, 14404399453, 14529589046, 14654059794, 14777811735, 14900844907, 15023159347, 15144755092, 15265632176, 15385790634,
  15505230499, 15623951802, 15741954573, 15859238841, 15975804631, 16091651969, 16206780877, 16321191375, 16434883481, 16547857210,
  16660112574, 16771649582, 16882468240, 16992568551, 17101950513, 17210614122, 17318559369, 17425786241, 17532294720, 17638084783,
  17743156402, 17847509544, 17951144171, 18054060237, 18156257692, 18257736478, 18358496530, 18458537776, 18557860136, 18656463521,
  18754347835, 18851512971, 18947958813, 19043685235, 19138692100, 19232979259, 19326546551, 19419393801, 19511520820, 19602927404,
  19693613333, 19783578368, 19872822290, 19961344896, 20049146002, 20136225439, 20222583055, 20308218713, 20393132297, 20477323702,
  20560792837, 20643539626, 20725564007, 20806865931, 20887445363, 20967302281, 21046436675, 21124848547, 21202537910, 21279504790,
  21355749222, 21431271254, 21506070942, 21580148352, 21653503560, 21726136652, 21798047721, 21869236869, 21939704206, 22009449849,
  22078473923, 22146776560, 22214357899, 22281218084, 22347357265, 22412775598, 22477473245, 22541450370, 22604707145, 22667243743,
  22729060342, 22790157124, 22850534278, 22910192007, 22969130514, 23027350003, 23084850680, 23141632751, 23197696422, 23253041900,
  23307669389, 23361579099, 23414771238, 23467246012, 23519003624, 23570044275, 23620368163, 23669975483, 23718866426, 23767041179,
  23814499925, 23861242842, 23907270104, 23952581879, 23997178329, 24041059610, 24084225873, 24126677263, 24168413919, 24209435972,
  24249743545, 24289336751, 24328215694, 24366380470, 24403831164, 24440567849, 24476590589, 24511899435, 24546494428, 24580375594,
  24613542949, 24645996492, 24677736212, 24708762084, 24739074064, 24768672095, 24797556103, 24825725995, 24853181664, 24879922981,
  24905949802, 24931261960, 24955859269, 24979741523, 25002908492, 25025359924, 25047095544, 25068115052, 25088418122, 25108004402,
  25126873513, 25145025046, 25162458563, 25179173597, 25195169647, 25210446180, 25225002626, 25238838379, 25251952794, 25264345186,
  25276014829, 25286960952, 25297182737, 25306679319, 25315449781, 25323493153, 25330808405, 25337394449, 25343250131, 25348374228,
  25352765444, 25356422405, 25359343652, 25361527633, 25362972697, 25363677084, 25363638911, 25362856162, 25361326667, 25359048082,
  25356017853, 25352238102, 25347710997, 25342438586, 25336422756, 25329665439, 25322168531, 25313934611, 25304964898, 25295261217,
  25284825358, 25273659074, 25261764078, 25249142049, 25235794626, 25221723412, 25206929927, 25191415698, 25175182216, 25158230934,
  25140563266, 25122180589, 25103084193, 25083275380, 25062755412, 25041525514, 25019586871, 24996940580, 24973587749, 24949529447,
  24924766704, 24899300510, 24873131816, 24846261532, 24818690529, 24790419584, 24761449486, 24731780983, 24701414783, 24670351552,
  24638591914, 24606137126, 24572988961, 24539147783, 24504614027, 24469387972, 24433469849, 24396859963, 24359558455, 24321565420,
  24282881638, 24243507105, 24203441769, 24162685530, 24121238240, 24079099701, 24036269665, 23992747966, 23948534253, 23903628122,
  23858029118, 23811736868, 23764750806, 23717070311, 23668694847, 23619623677, 23569856447, 23519392445, 23468230748, 23416370371,
  23363810264, 23310549313, 23256586497, 23201920566, 23146550201, 23090474011, 23033690533, 22976198401, 22917995998, 22859081630,
  22799453520, 22739110074, 22678049484, 22616269454, 22553768018, 22490543021, 22426592039, 22361912865, 22296502847, 22230359627,
  22163480291, 22095862110, 22027502157, 21958397365, 21888544570, 21817940444, 21746581490, 21674464092, 21601584479, 21527938723,
  21453522741, 21378332235, 21302362907, 21225610068, 21148068820, 21069734045, 20990600388, 20910662242, 20829913738, 20748348716,
  20665960714, 20582742941, 20498688339, 20413789351, 20328038004, 20241425870, 20153944020, 20065582973, 19976332641, 19886182256,
  19795120320, 19703134415, 19610211134, 19516335927, 19421492897, 19325664559, 19228831471, 19130971788, 19032060601, 18932068212,
  18831600175, 18730664412, 18629247544, 18527330587, 18424921482, 18322017348, 18218708881, 18114821780, 18010436332, 17905549524,
  17800158304, 17694259576, 17587850203, 17480927002, 17373486748, 17265520265, 17157030141, 17048013007, 16938465447, 16828383993,
  16717765126, 16606599083, 16494888437, 16382629506, 16269818566, 16156451807, 16042518908, 15928022428, 15812958402, 15697322776,
  15581111442, 15464320223, 15346944877, 15228981087, 15110417539, 14991256707, 14871494052, 14751124955, 14630144716, 14508548554,
  14386419375, 14263825557, 14140585762, 14016709602, 13892176798, 13766981849, 13641134543, 13514613792, 13387413803, 13259623692,
  13131142267, 13001963347, 12872080656, 12741487756, 12610178092, 12478144986, 12345398737, 12211915181, 12077687197, 11942707469,
  11806986552, 11670498764, 11533236318, 11395209921, 11256392635, 11116833653, 10976486115, 10835321767, 10693331603, 10550506345,
  10406836497, 10262333169, 10116965450, 9970723058, 9823595453, 9675571754, 9526663273, 9376835996, 9226078066, 9074377295,
  8921755425, 8768183306, 8613595555, 8458032720, 8301468329, 8143865267, 7985249393, 7825560547, 7664834153, 7502995816,
  7340066736, 7176018123, 7010829153, 6844483916, 6676958139, 6508226344, 6338269635, 6167064377, 5994586071, 5820810992,
  5645706829, 5469269546, 5291443812, 5112197798, 4931497946, 4749308521, 4565591330, 4380306592, 4193410752, 4004858385,
  3814600152, 3622594607, 3428769886, 3233064191, 3035410493, 2835735270, 2633957833, 2429989756, 2223732479, 2015080441,
  1803902547, 1590057832, 1373384194, 1153692047, 930758870, 704313003, 474022667, 239467397, 0]

private def c170_out : List Nat :=
[0, 168555672, 336477636, 503765587, 670419219, 836438223, 1001822288, 1166571100, 1330684342, 1494161694,
  1657002831, 1819207427, 1980775150, 2141705664, 2301998630, 2461653702, 2620670531, 2779048761, 2936788030, 3093887970,
  3250348205, 3406168352, 3561348042, 3715886916, 3869784633, 4023040867, 4175655303, 4327627640, 4478957587, 4629644866,
  4779689210, 4929090363, 5077848080, 5225962128, 5373432284, 5520258335, 5666440080, 5811977326, 5956869892, 6101117605,
  6244720303, 6387677832, 6529990049, 6671656818, 6812678014, 6953053519, 7092783224, 7231867030, 7370304846, 7508096588,
  7645242181, 7781741557, 7917594656, 8052801424, 8187361816, 8321275792, 8454543320, 8587164374, 8719138935, 8850466990,
  8981148532, 9111183560, 9240572079, 9369314100, 9497409641, 9624858723, 9751661372, 9877817620, 10003327507, 10128191074,
  10252408368, 10375979439, 10498904341, 10621183134, 10742815881, 10863802648, 10984143507, 11103838530, 11222887795, 11341291383,
  11459049376, 11576161861, 11692628927, 11808450665, 11923627169, 12038158534, 12152044859, 12265286244, 12377882790, 12489834600,
  12601141778, 12711804431, 12821822665, 12931196589, 13039926311, 13148011940, 13255453586, 13362251359, 13468405369, 13573915725,
  13678782538, 13783005917, 13886585975, 13989522828, 14091816591, 14193467379, 14294475304, 14394840476, 14494563005, 14593642996,
  14692080554, 14789875783, 14887028784, 14983539656, 15079408494, 15174635390, 15269220431, 15363163702, 15456465283, 15549125250,
  15641143675, 15732520625, 15823256163, 15913350347, 16002803229, 16091614857, 16179785273, 16267314514, 16354202613, 16440449595,
  16526055480, 16611020279, 16695343998, 16779026634, 16862068178, 16944468613, 17026227913, 17107346043, 17187822961, 17267658615,
  17346852944, 17425405877, 17503317335, 17580587228, 17657215455, 17733201904, 17808546453, 17883248966, 17957309296, 18030727284,
  18103502758, 18175635533, 18247125409, 18317972173, 18388175597, 18457735437, 18526651434, 18594923313, 18662550782, 18729533531,
  18795871231, 18861563536, 18926610079, 18991010475, 19054764316, 19117871173, 19180330593, 19242142101, 19303305195, 19363819349,
  19423684008, 19482898590, 19541462482, 19599375041, 19656635591, 19713243421, 19769197784, 19824497893, 19879142921, 19933131998,
  19986464206, 20039138579, 20091154097, 20142509682, 20193204193, 20243236422, 20292605084, 20341308812, 20389346142, 20436715504,
  20483415196, 20529446876, 20574812182, 20619513095, 20663551743, 20706929688, 20749648471, 20791709588, 20833114541, 20873864812,
  20913961864, 20953407139, 20992202035, 21030347954, 21067846280, 21104698376, 21140905586, 21176469208, 21211390492, 21245670724,
  21279311222, 21312313176, 21344677730, 21376406117, 21407499522, 21437959139, 21467786283, 21496982049, 21525547485, 21553483647,
  21580791628, 21607472444, 21633527090, 21658956540, 21683761749, 21707943651, 21731503189, 21754441286, 21776758814, 21798456624,
  21819535577, 21839996514, 21859840317, 21879067784, 21897679596, 21915676479, 21933059135, 21949828797, 21965985666, 21981530412,
  21996463685, 22010786112, 22024498299, 22037600830, 22050094266, 22061979147, 22073255955, 22083925184, 22093987305, 22103442768,
  22112291998, 22120535398, 22128173310, 22135206091, 22141634072, 22147457561, 22152676842, 22157292137, 22161303681, 22164711684,
  22167516332, 22169717785, 22171316177, 22172311617, 22172704188, 22172493906, 22171680800, 22170264874, 22168246104, 22165624438,
  22162399796, 22158572588, 22154143621, 22149112633, 22143479419, 22137243656, 22130404990, 22122963127, 22114917651, 22106268114,
  22097014595, 22087156576, 22076693508, 22065624807, 22053949854, 22041667995, 22028778542, 22015280870, 22001174217, 21986457782,
  21971130727, 21955192279, 21938641521, 21921477494, 21903699307, 21885305917, 21866296576, 21846670265, 21826425804, 21805561968,
  21784077483, 21761971028, 21739241354, 21715887038, 21691906605, 21667298526, 21642061217, 21616193170, 21589692686, 21562558006,
  21534787309, 21506378913, 21477330975, 21447641276, 21417307851, 21386328588, 21354701172, 21322423451, 21289492933, 21255907349,
  21221664005, 21186760347, 21151193668, 21114961153, 21078059910, 21040486921, 21002239035, 20963313010, 20923705483, 20883412965,
  20842431850, 20800758361, 20758388720, 20715318846, 20671544493, 20627061243, 20581864493, 20535949442, 20489311084, 20441944184,
  20393843270, 20345002613, 20295416272, 20245077917, 20193980891, 20142118182, 20089482384, 20036065659, 19981859694, 19926855642,
  19871044086, 19814414890, 19756957145, 19698659048, 19639507744, 19579489137, 19518587602, 19456785634, 19394063315, 19330396659,
  19266342202, 19201898204, 19137124504, 19072048348, 19006575315, 18940703602, 18874427120, 18807748294, 18740665265, 18673176153,
  18605279057, 18536967670, 18468244443, 18399107415, 18329554605, 18259584011, 18189189087, 18118363204, 18047113404, 17975446814,
  17903342823, 17830794572, 17757818608, 17684408040, 17610565407, 17536312398, 17461613238, 17386460783, 17310857525, 17234810891,
  17158308676, 17081348450, 17003927745, 16926044083, 16847694944, 16768882883, 16689605350, 16609854592, 16529627953, 16448928021,
  16367752108, 16286108133, 16203982715, 16121356866, 16038238526, 15954624810, 15870606412, 15786009028, 15700912941, 15615315136,
  15529212558, 15442602108, 15355480645, 15267844984, 15179691896, 15091012202, 15001808487, 14912077379, 14821815457, 14731019251,
  14639685237, 14547803649, 14455377057, 14362401775, 14268874074, 14174790141, 14080139651, 13984925159, 13889142696, 13792788203,
  13695857567, 13598346608, 13500251078, 13401566657, 13302282026, 13202399653, 13101914995, 13000823428, 12899120247, 12796800665,
  12693947583, 12590629374, 12486664694, 12382063149, 12276804454, 12170883104, 12064308879, 11957060684, 11849132720, 11740614097,
  11631403616, 11521495089, 11410882233, 11299558603, 11187517636, 11074752647, 10961273925, 10847057300, 10732095642, 10616381625,
  10499925796, 10382702466, 10264703835, 10145940602, 10026385819, 9906088668, 9785002280, 9663098388, 9540367976, 9416801754,
  9292390213, 9167144451, 9041033544, 8914047197, 8786174855, 8657405624, 8527750800, 8397176353, 8265670411, 8133220768,
  7999849149, 7865526386, 7730187076, 7593871748, 7456553909, 7318196422, 7178825124, 7038379831, 6896895942, 6754299035,
  6610610284, 6465800868, 6319849934, 6172741539, 6024451377, 5874953933, 5724230272, 5572256719, 5419008732, 5264462539,
  5108585780, 4951374366, 4792772910, 4632749521, 4471270575, 4308300266, 4143800322, 3977730877, 3810048284, 3640707015,
  3469657619, 3296858523, 3122237723, 2945733263, 2767277935, 2586798013, 2404212571, 2219432908, 2032360137, 1842888308,
  1650885848, 1456211195, 1258701480, 1058166093, 854381082, 647072637, 435905398, 220451737, 0]

private def c171_out : List Nat :=
[0, 158971871, 317346860, 475124891, 632305882, 788889749, 944876402, 1100265746, 1255057681, 1409252101,
  1562848895, 1715847946, 1868249130, 2020052317, 2171257369, 2321864141, 2471872480, 2621282224, 2770093202, 2918305251,
  3065918219, 3212931962, 3359346346, 3505161251, 3650376563, 3794992177, 3939007997, 4082423933, 4225239905, 4367455838,
  4509071666, 4650087330, 4790502778, 4930317965, 5069532852, 5208147408, 5346161608, 5483575432, 5620388868, 5756601910,
  5892214557, 6027226813, 6161638689, 6295450201, 6428661370, 6561272224, 6693282796, 6824693123, 6955503248, 7085713217,
  7215323082, 7344332898, 7472742725, 7600552627, 7727762672, 7854372930, 7980383478, 8105794393, 8230605758, 8354817658,
  8478430182, 8601443422, 8723857473, 8845672432, 8966888398, 9087505474, 9207523768, 9326943387, 9445764439, 9563987037,
  9681611293, 9798637322, 9915065241, 10030895167, 10146127221, 10260761522, 10374798193, 10488237356, 10601079134, 10713323652,
  10824971034, 10936021405, 11046474891, 11156331617, 11265591709, 11374255292, 11482322491, 11589793431, 11696668236, 11802947030,
  11908629936, 12013717075, 12118208568, 12222104535, 12325405094, 12428110362, 12530220454, 12631735483, 12732655561, 12832980797,
  12932711301, 13031847187, 13130388565, 13228335542, 13325688223, 13422446708, 13518611095, 13614181477, 13709157944, 13803540584,
  13897329482, 13990524717, 14083126364, 14175134493, 14266549170, 14357370454, 14447598400, 14537233057, 14626274469, 14714722674,
  14802577704, 14889839585, 14976508336, 15062583970, 15148066493, 15232955907, 15317252206, 15400955377, 15484065398, 15566582241,
  15648505868, 15729836234, 15810573285, 15890716957, 15970267179, 16049223869, 16127586936, 16205356279, 16282531787, 16359113337,
  16435100798, 16510494028, 16585292871, 16659497161, 16733106719, 16806121354, 16878540862, 16950365025, 17021593613, 17092226381,
  17162263069, 17231703403, 17300547093, 17368793834, 17436443303, 17503495162, 17569949053, 17635804602, 17701061415, 17765719080,
  17829777163, 17893235211, 17956092749, 18018349280, 18080004283, 18141057213, 18201507499, 18261354544, 18320597723, 18379236383,
  18437269841, 18494697381, 18551518256, 18607731683, 18663336843, 18718332876, 18772718883, 18826493921, 18879657000, 18932207080,
  18984143068, 19035463814, 19086168105, 19136254659, 19185722120, 19234569047, 19282793908, 19330395060, 19377370732, 19423722324,
  19469451218, 19514558777, 19559046707, 19602916863, 19646170536, 19688809000, 19730833486, 19772245231, 19813045455, 19853235359,
  19892816127, 19931788898, 19970154819, 20007915019, 20045070609, 20081622681, 20117572283, 20152920418, 20187668125, 20221816477,
  20255366422, 20288318861, 20320674786, 20352435145, 20383600894, 20414173110, 20444152655, 20473540345, 20502337004, 20530543495,
  20558160606, 20585189105, 20611629741, 20637483244, 20662750326, 20687431710, 20711528098, 20735040144, 20757968482, 20780313758,
  20802076598, 20823257671, 20843857564, 20863876749, 20883315742, 20902175039, 20920455663, 20938157612, 20955281354, 20971827337,
  20987795987, 21003187711, 21018002893, 21032241899, 21045905072, 21058992700, 21071505084, 21083442504, 21094805218, 21105593463,
  21115807453, 21125447344, 21134513306, 21143005487, 21150924012, 21158268982, 21165040439, 21171238438, 21176863011, 21181914167,
  21186391889, 21190296137, 21193626847, 21196383928, 21198567225, 21200176598, 21201211881, 21201672883, 21201559384, 21200871140,
  21199608392, 21197771780, 21195360879, 21192375323, 21188814630, 21184678288, 21179965845, 21174676729, 21168810337, 21162366591,
  21155344821, 21147744325, 21139564369, 21130804185, 21121462971, 21111539891, 21101034173, 21089944910, 21078271157, 21066011933,
  21053166323, 21039733268, 21025711670, 21011100499, 20995898574, 20980105008, 20963718646, 20946738174, 20929162232, 20910989415,
  20892218270, 20872847418, 20852875306, 20832300331, 20811120837, 20789335115, 20766941531, 20743938261, 20720323424, 20696095077,
  20671251417, 20645790479, 20619709929, 20593007682, 20565681512, 20537728987, 20509147841, 20479935470, 20450089492, 20419607103,
  20388485640, 20356722286, 20324314120, 20291258143, 20257551234, 20223190138, 20188171511, 20152491888, 20116147682, 20079135187,
  20041450531, 20003089839, 19964048936, 19924323484, 19883908975, 19842800716, 19800993820, 19758483193, 19715263518, 19671329241,
  19626674552, 19581293432, 19535179475, 19488325952, 19440725779, 19392371483, 19343255160, 19293368436, 19242702405, 19191247596,
  19138993822, 19085930128, 19032044672, 18977324565, 18921755685, 18865322390, 18808007170, 18749790115, 18690647270, 18631118356,
  18571201641, 18510895385, 18450259427, 18389321012, 18327985720, 18266251748, 18204113007, 18141571923, 18078626636, 18015275265,
  17951515910, 17887342264, 17822756778, 17757757492, 17692342423, 17626509570, 17560252388, 17493564246, 17426452188, 17358923340,
  17290957090, 17222546580, 17153708358, 17084435531, 17014730639, 16944615372, 16874053954, 16803039241, 16731573724, 16659664832,
  16587300359, 16514477875, 16441194911, 16367448990, 16293237593, 16218563273, 16143423482, 16067810466, 15991721569, 15915159379,
  15838121207, 15760614974, 15682627297, 15604139189, 15525158590, 15445682616, 15365801959, 15285342316, 15204383970, 15122923907,
  15040959070, 14958486362, 14875502641, 14792004722, 14707989375, 14623447423, 14538381449, 14452788082, 14366663901, 14280005436,
  14192809163, 14105065317, 14016776466, 13927938925, 13838548965, 13748602774, 13658090025, 13567013274, 13475368552, 13383151800,
  13290358905, 13196985687, 13103027899, 13008481220, 12913334330, 12817589698, 12721242781, 12624288955, 12526723515, 12428541675,
  12329826335, 12230645868, 12130818929, 12030355125, 11929234172, 11827450563, 11725014079, 11621903626, 11518113404, 11413732523,
  11308659784, 11202888999, 11096413885, 10989227997, 10881324772, 10772697524, 10663356544, 10553277660, 10442453743, 10330877468,
  10218559381, 10105473792, 9991612902, 9876987410, 9761570368, 9645410958, 9528462311, 9410696161, 9292103490, 9172675009,
  9052401210, 8931293190, 8809320024, 8686471418, 8562736818, 8438105328, 8312588245, 8186151539, 8058783338, 7930471437,
  7801237560, 7671052538, 7539850970, 7407673384, 7274493286, 7140273541, 7005039984, 6868732432, 6731386284, 6592927118,
  6453376108, 6312704433, 6170891240, 6027920587, 5883768166, 5738408464, 5591822545, 5443986734, 5294876488, 5144468037,
  4992729020, 4839655348, 4685191633, 4529305985, 4371964780, 4213132212, 4052770009, 3890838306, 3727293455, 3562089928,
  3395178273, 3226516918, 3056033860, 2883667141, 2709349554, 2533007373, 2354559672, 2173917750, 1990982721, 1805648633,
  1617783915, 1427247004, 1233875030, 1037477385, 837830115, 634659412, 427629915, 216313996, 0]

private def c172_m0 : List Nat :=
[0, 157595398, 314599348, 471011776, 626832603, 782061746, 936699114, 1090744613, 1244198140, 1397059588,
  1549328842, 1701005779, 1852090270, 2002582178, 2152481355, 2301787646, 2450500903, 2598620988, 2746147772, 2893081132,
  3039420958, 3185167150, 3330319615, 3474878269, 3618843035, 3762213843, 3904990630, 4047173341, 4188761927, 4329756346,
  4470156563, 4609962549, 4749174282, 4887791746, 5025814930, 5163243830, 5300078447, 5436318788, 5571964865, 5707016696,
  5841474304, 5975337717, 6108606967, 6241282094, 6373363140, 6504850154, 6635743188, 6766042298, 6895747544, 7024858991,
  7153376707, 7281300764, 7408631237, 7535368205, 7661511750, 7787061957, 7912018915, 8036382715, 8160153451, 8283331221,
  8405916124, 8527908263, 8649307742, 8770114667, 8890329150, 9009951301, 9128981232, 9247419058, 9365264894, 9482518858,
  9599181069, 9715251646, 9830730711, 9945618385, 10059914791, 10173620053, 10286734295, 10399257641, 10511190216, 10622532145,
  10733283553, 10843444564, 10953015304, 11061995897, 11170386467, 11278187138, 11385398031, 11492019269, 11598050973, 11703493262,
  11808346255, 11912610069, 12016284819, 12119370619, 12221867581, 12323775816, 12425095431, 12525826532, 12625969226, 12725523622,
  12824489826, 12922867942, 13020658070, 13117860305, 13214474740, 13310501465, 13405940564, 13500792120, 13595056212, 13688732915,
  13781822299, 13874324428, 13966239362, 14057567155, 14148307856, 14238461509, 14328028151, 14417007814, 14505400525, 14593206303,
  14680425161, 14767057106, 14853102138, 14938560252, 15023431436, 15107715670, 15191412927, 15274523171, 15357046357, 15438982434,
  15520331342, 15601093010, 15681267360, 15760854303, 15839853742, 15918265569, 15996089666, 16073325904, 16149974145, 16226034239,
  16301506025, 16376389329, 16450683966, 16524389738, 16597506435, 16670033833, 16741971694, 16813319767, 16884077786, 16954245470,
  17023822524, 17092808635, 17161203475, 17229006699, 17296217945, 17362836832, 17428862960, 17494295911, 17559135247, 17623380508,
  17687031215, 17750086865, 17812546933, 17874410868, 17935678095, 17996348013, 18056419993, 18115893378, 18174767480, 18233041582,
  18290714932, 18347786745, 18404256198, 18460122431, 18515384542, 18570041586, 18624092572, 18677536460, 18730372157, 18782598513,
  18834214316, 18885218286, 18935609069, 18985385229, 19034545236, 19083087454, 19131010118, 19178314595, 19225002235, 19271074369,
  19316532311, 19361377716, 19405612386, 19449237564, 19492254476, 19534664305, 19576468241, 19617667458, 19658263109, 19698256332,
  19737648221, 19776439878, 19814632386, 19852226812, 19889224204, 19925625566, 19961431857, 19996644073, 20031263244, 20065290276,
  20098726028, 20131571451, 20163827450, 20195494940, 20226574957, 20257068323, 20286975813, 20316298212, 20345036344, 20373190958,
  20400762783, 20427752530, 20454160891, 20479988541, 20505236164, 20529904427, 20553993946, 20577505320, 20600439158, 20622796051,
  20644576631, 20665781450, 20686410946, 20706465601, 20725945877, 20744852760, 20763186218, 20780946685, 20798134576, 20814750285,
  20830794186, 20846266632, 20861167956, 20875498470, 20889258431, 20902448110, 20915067756, 20927117597, 20938597840, 20949508670,
  20959850213, 20969622611, 20978825982, 20987460423, 20995526008, 21003022751, 21009950679, 21016309798, 21022100088, 21027321507,
  21031973989, 21036057443, 21039571753, 21042516738, 21044892234, 21046698049, 21047933968, 21048599747, 21048695118, 21048220295,
  21047175889, 21045561453, 21043376599, 21040620822, 21037293589, 21033394427, 21028922742, 21023877911, 21018259832, 21012067815,
  21005301139, 20997959050, 20990040761, 20981545452, 20972472267, 20962820417, 20952588976, 20941776983, 20930383438, 20918407409,
  20905847821, 20892703560, 20878973579, 20864656681, 20849751962, 20834258252, 20818174222, 20801498499, 20784229663, 20766366248,
  20747906861, 20728849937, 20709193860, 20688936963, 20668077524, 20646613897, 20624544249, 20601866687, 20578579259, 20554680151,
  20530167388, 20505038629, 20479291780, 20452924606, 20425934670, 20398319697, 20370077078, 20341204423, 20311698925, 20281557914,
  20250778570, 20219357968, 20187293106, 20154580860, 20121217974, 20087201102, 20052526779, 20017191418, 19981191314, 19944522597,
  19907181394, 19869163533, 19830464682, 19791080337, 19751005813, 19710236229, 19668766501, 19626591321, 19583705147, 19540102182,
  19495776421, 19450721474, 19404930629, 19358396823, 19311112604, 19263070094, 19214260945, 19164676281, 19114306664, 19063141944,
  19011171207, 18958382657, 18904763458, 18850299546, 18794975346, 18738773426, 18681673968, 18623653131, 18565247929, 18506456658,
  18447277586, 18387708973, 18327810658, 18267609887, 18207012238, 18146015909, 18084614812, 18022811371, 17960603727, 17897989999,
  17834968288, 17771532285, 17707684442, 17643422799, 17578745373, 17513650163, 17448130624, 17382180125, 17315805710, 17249014505,
  17181785898, 17114113032, 17046012453, 16977477270, 16908510021, 16839132397, 16769308622, 16699031552, 16628303679, 16557132430,
  16485505600, 16413420759, 16340875439, 16267867162, 16194393408, 16120456731, 16046054583, 15971179210, 15895827956, 15820003409,
  15743702880, 15666934290, 15589684256, 15511933792, 15433690836, 15354952505, 15275809491, 15196087491, 15115866789, 15035144369,
  14953917175, 14872182110, 14789936032, 14707175756, 14623898053, 14540093744, 14455765414, 14370909690, 14285523153, 14199602331,
  14113143701, 14026137498, 13938586290, 13850486392, 13761834075, 13672625527, 13582850421, 13492511313, 13401604235, 13310125126,
  13218069874, 13125434299, 13032214154, 12938405118, 12843995871, 12748988883, 12653379610, 12557163428, 12460335632, 12362891435,
  12264913738, 12166470914, 12067381618, 11967655458, 11867272148, 11766226182, 11664527341, 11562154531, 11459101952, 11355458714,
  11251123618, 11146090476, 11040353005, 10933904760, 10826739178, 10718849573, 10610246236, 10500904995, 10390818721, 10279980089,
  10168399645, 10056051700, 9942928454, 9829040605, 9714361206, 9598939440, 9482728436, 9365699929, 9247844901, 9129154063,
  9009617907, 8889247530, 8768012007, 8645901045, 8522904088, 8399010241, 8274230801, 8148531738, 8021901180, 7894326922,
  7765830688, 7636383309, 7505919384, 7374479441, 7242036987, 7108554885, 6974058972, 6838489063, 6701880558, 6564159036,
  6425345669, 6285411638, 6144336088, 6002103078, 5858688300, 5714066241, 5568217965, 5421119797, 5272747194, 5123076386,
  4972075012, 4819738983, 4666012911, 4510864906, 4354261344, 4196166419, 4036541859, 3875347799, 3712540591, 3548074707,
  3381900695, 3213976984, 3044231569, 2872602493, 2699022550, 2523418012, 2345707955, 2165803677, 1983606291, 1799009846,
  1611882771, 1422083503, 1229449172, 1033789170, 834879543, 632446483, 426154629, 215576353, 0]

private def c172_out : List Nat :=
[0, 157594540, 314597635, 471009212, 626829192, 782057492, 936694021, 1090738684, 1244191380, 1397052000,
  1549320430, 1700996547, 1852080222, 2002571317, 2152469686, 2301775172, 2450487629, 2598606918, 2746132909, 2893065481,
  3039404522, 3185149933, 3330301621, 3474859502, 3618823499, 3762193542, 3904969568, 4047151522, 4188739355, 4329733026,
  4470132499, 4609937745, 4749148742, 4887765474, 5025787930, 5163216106, 5300050003, 5436289629, 5571934996, 5706986121,
  5841443027, 5975305741, 6108574297, 6241248734, 6373329095, 6504815428, 6635707785, 6766006222, 6895710800, 7024821583,
  7153338639, 7281262040, 7408591862, 7535328183, 7661471085, 7787020654, 7911976978, 8036340148, 8160110259, 8283287408,
  8405871695, 8527863222, 8649262093, 8770068415, 8890282299, 9009903855, 9128933196, 9247370436, 9365215691, 9482469078,
  9599130716, 9715200725, 9830679226, 9945566341, 10059862192, 10173566903, 10286680598, 10399203402, 10511135439, 10622476835,
  10733227714, 10843388201, 10952958421, 11061938499, 11170328559, 11278128723, 11385339115, 11491959856, 11597991067, 11703432867,
  11808285375, 11912548709, 12016222984, 12119308313, 12221804809, 12323712581, 12425031738, 12525762386, 12625904631, 12725458583,
  12824424347, 12922802027, 13020591723, 13117793531, 13214407544, 13310433851, 13405872536, 13500723683, 13594987371, 13688663674,
  13781752662, 13874254399, 13966168946, 14057496356, 14148236678, 14238389956, 14327956228, 14416935526, 14505327876, 14593133297,
  14680351803, 14766983400, 14853028089, 14938485864, 15023356713, 15107640616, 15191337546, 15274447467, 15356970335, 15438906099,
  15520254697, 15601016060, 15681190109, 15760776756, 15839775903, 15918187442, 15996011255, 16073247213, 16149895178, 16225955001,
  16301426520, 16376309562, 16450603941, 16524309459, 16597425906, 16669953058, 16741890678, 16813238514, 16883996300, 16954163756,
  17023740585, 17092726476, 17161121100, 17228924112, 17296135150, 17362753833, 17428779762, 17494212518, 17559051662, 17623296736,
  17686947260, 17750002731, 17812462624, 17874326388, 17935593448, 17996263203, 18056335024, 18115808254, 18174682206, 18232956161,
  18290629369, 18347701043, 18404170362, 18460036464, 18515298448, 18569955370, 18624006238, 18677450012, 18730285599, 18782511849,
  18834127549, 18885131421, 18935522110, 18985298179, 19034458099, 19083000234, 19130922819, 19178227221, 19224914790, 19270986857,
  19316444736, 19361290081, 19405524695, 19449149821, 19492166684, 19534576468, 19576380363, 19617579542, 19658175160, 19698168353,
  19737560216, 19776351850, 19814544339, 19852138749, 19889136128, 19925537481, 19961343767, 19996555981, 20031175154, 20065202191,
  20098637951, 20131483385, 20163739399, 20195406908, 20226486947, 20256980338, 20286887856, 20316210287, 20344948454, 20373103106,
  20400674972, 20427664763, 20454073172, 20479900873, 20505148550, 20529816870, 20553906449, 20577417886, 20600351790, 20622708752,
  20644489405, 20665694300, 20686323875, 20706378612, 20725858972, 20744765942, 20763099490, 20780860050, 20798048037, 20814663845,
  20830707847, 20846180397, 20861081828, 20875412452, 20889172526, 20902362321, 20914982086, 20927032049, 20938512416, 20949423372,
  20959765044, 20969537574, 20978741080, 20987375659, 20995441384, 21002938269, 21009866342, 21016225608, 21022016048, 21027237620,
  21031890257, 21035973868, 21039488338, 21042433486, 21044809147, 21046615130, 21047851219, 21048517171, 21048612717, 21048138072,
  21047093846, 21045479593, 21043294924, 21040539334, 21037212291, 21033313321, 21028841830, 21023797195, 21018179315, 21011987499,
  21005221026, 20997879143, 20989961062, 20981465962, 20972392989, 20962741354, 20952510130, 20941698355, 20930305031, 20918329225,
  20905769862, 20892625828, 20878896076, 20864579409, 20849674924, 20834181449, 20818097656, 20801422172, 20784153578, 20766290407,
  20747831266, 20728774590, 20709118763, 20688862117, 20668002931, 20646539560, 20624470169, 20601792866, 20578505699, 20554606854,
  20530094356, 20504965864, 20479219284, 20452852381, 20425862717, 20398248019, 20370005676, 20341133299, 20311628081, 20281487352,
  20250708292, 20219287975, 20187223400, 20154511442, 20121148846, 20087132266, 20052458237, 20017123171, 19981123365, 19944454947,
  19907114045, 19869096487, 19830397940, 19791013901, 19750939684, 19710170409, 19668700992, 19626526124, 19583640264, 19540037615,
  19495712171, 19450657543, 19404867019, 19358333535, 19311049640, 19263007455, 19214198632, 19164614296, 19114245008, 19063080619,
  19011110215, 18958321999, 18904703135, 18850239560, 18794915699, 18738714119, 18681615002, 18623594508, 18565189649, 18506398721,
  18447219992, 18387651722, 18327753750, 18267553321, 18206956015, 18145960029, 18084559274, 18022756176, 17960548875, 17897935490,
  17834914121, 17771478461, 17707630961, 17643369661, 17578692578, 17513597711, 17448078515, 17382128359, 17315754287, 17248963425,
  17181735161, 17114062637, 17045962401, 16977427560, 16908460654, 16839083373, 16769259941, 16698983214, 16628255683, 16557084777,
  16485458290, 16413373792, 16340828814, 16267820879, 16194347468, 16120411134, 16046009329, 15971134299, 15895783388, 15819959184,
  15743658998, 15666890751, 15589641060, 15511890938, 15433648325, 15354910337, 15275767666, 15196046009, 15115825649, 15035103572,
  14953876721, 14872141999, 14789896264, 14707136331, 14623858970, 14540055004, 14455727016, 14370871635, 14285485440, 14199564961,
  14113106674, 14026100814, 13938549949, 13850450394, 13761798420, 13672590215, 13582815452, 13492476687, 13401569951, 13310091185,
  13218036276, 13125401044, 13032181242, 12938372549, 12843963645, 12748956999, 12653348068, 12557132228, 12460304774, 12362860920,
  12264883566, 12166441085, 12067352132, 11967626314, 11867243347, 11766197724, 11664499226, 11562126759, 11459074523, 11355431628,
  11251096875, 11146064076, 11040326948, 10933879046, 10826713807, 10718824545, 10610221551, 10500880653, 10390794722, 10279956433,
  10168376332, 10056028729, 9942905825, 9829018319, 9714339263, 9598917840, 9482707179, 9365679015, 9247824330, 9129133835,
  9009598022, 8889227988, 8767992808, 8645882188, 8522885574, 8398992070, 8274212973, 8148514253, 8021884038, 7894310123,
  7765814232, 7636367196, 7505903614, 7374464014, 7242021902, 7108540143, 6974044572, 6838475006, 6701866844, 6564145664,
  6425332640, 6285398951, 6144323744, 6002091077, 5858676642, 5714054926, 5568206993, 5421109168, 5272736908, 5123066443,
  4972065412, 4819729726, 4666003997, 4510856335, 4354253116, 4196158534, 4036534317, 3875340600, 3712533735, 3548068194,
  3381894525, 3213971156, 3044226084, 2872597351, 2699017750, 2523413555, 2345703840, 2165799904, 1983602861, 1799006759,
  1611880027, 1422081102, 1229447114, 1033787455, 834878171, 632445454, 426153943, 215576010, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 528 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 398 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 95148465 95886050 1000000 tailC_130_1024 398 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 257003926831 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    257003926831 * 737585 ^ 80 ≤ 7 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 7 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 528, (runPrimalTours 528 130 1024 80 (gsInitList180 528)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 528) (b := 130) (epsP := 1024) (s_sub_b := 398) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 95148465) (bp := 95886050) (p := 737585) (q := 1000000)
    (D := 1000000000) (A := 257003926831) (B := 7) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 528 170 44000 3 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 358) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 528 171 44000 5 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 357) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 528 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 356) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 528 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 356) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 528 172 44000 23 c171_out = c172_out := by
  have ha0 : runPrimalTours 528 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 528 172 44000 23 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 528 172 44000 t c171_out) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 528 172 44000 14 9 c171_out).trans
        ((congrArg (runPrimalTours 528 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 528 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 528 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 157594534 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 528 W14_D_FIN W14_EPS_172 (runCone 528 w14OuterCone c172_out) = 157594534 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 157594534 D24 (1095832 * 1095832) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 528 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 528 528 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 528 528 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 528, (gsSchedUQ24_180 528 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 528 w14OuterStages = (runPrimalTours 528 172 W14_EPS_172 23 (runPrimalTours 528 171 W14_EPS_172 5 (runPrimalTours 528 170 W14_EPS_172 3 (runPrimalTours 528 130 W14_EPS_PRE 80 (gsInitList180 528))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 528 w14OuterStages = (runPrimalTours 528 172 44000 23 (runPrimalTours 528 171 44000 5 (runPrimalTours 528 170 44000 3 (runPrimalTours 528 130 1024 80 (gsInitList180 528))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 528, (runPrimalTours 528 170 44000 3 (runPrimalTours 528 130 1024 80 (gsInitList180 528))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 528, (runPrimalTours 528 171 44000 5 (runPrimalTours 528 170 44000 3 (runPrimalTours 528 130 1024 80 (gsInitList180 528)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 528 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 528) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 528) (le_refl 528)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 528) (le_refl 528)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 157594534 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 528 W14_D_FIN W14_EPS_172
            (runCone 528 w14OuterCone (gsSchedUQ24_180 528 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 528 W14_D_FIN W14_EPS_172 (runCone 528 w14OuterCone c172_out) := hmono_n
      _ = 157594534 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((157594534 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1095832 * 1095832 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
