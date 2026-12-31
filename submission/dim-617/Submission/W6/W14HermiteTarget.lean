import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 617` Hermite Multiplier (`gamma = 2382062 / 10000 = 238.206200`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 170x8 -> 171x3 -> 172x18` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `183647218` (`gamma_exact = 238.200700 <= 238.206200`).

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
def W14_GAMMA_NUM : Nat := 2382062
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 170 8 W14_EPS_172
  , .primal 171 3 W14_EPS_172
  , .primal 172 18 W14_EPS_172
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
[0, 1555947008, 3106842240, 4652685696, 6193477376, 7729217280, 9259905408, 10785541760, 12306126336, 13821659136,
  15332140160, 16837569408, 18337946880, 19833272576, 21323546496, 22808768640, 24288939008, 25764057600, 27234124416, 28699139456,
  30159102720, 31614014208, 33063873920, 34508681856, 35948438016, 37383142400, 38812795008, 40237395840, 41656944896, 43071442176,
  44480887680, 45885281408, 47284623360, 48678913536, 50068151936, 51452338560, 52831473408, 54205556480, 55574587776, 56938567296,
  58297495040, 59651371008, 61000195200, 62343967616, 63682688256, 65016357120, 66344974208, 67668539520, 68987053056, 70300514816,
  71608924800, 72912283008, 74210589440, 75503844096, 76792046976, 78075198080, 79353297408, 80626344960, 81894340736, 83157284736,
  84415176960, 85668017408, 86915806080, 88158542976, 89396228096, 90628861440, 91856443008, 93078972800, 94296450816, 95508877056,
  96716251520, 97918574208, 99115845120, 100308064256, 101495231616, 102677347200, 103854411008, 105026423040, 106193383296, 107355291776,
  108512148480, 109663953408, 110810706560, 111952407936, 113089057536, 114220655360, 115347201408, 116468695680, 117585138176, 118696528896,
  119802867840, 120904155008, 122000390400, 123091574016, 124177705856, 125258785920, 126334814208, 127405790720, 128471715456, 129532588416,
  130588409600, 131639179008, 132684896640, 133725562496, 134761176576, 135791738880, 136817249408, 137837708160, 138853115136, 139863470336,
  140868773760, 141869025408, 142864225280, 143854373376, 144839469696, 145819514240, 146794507008, 147764448000, 148729337216, 149689174656,
  150643960320, 151593694208, 152538376320, 153478006656, 154412585216, 155342112000, 156266587008, 157186010240, 158100381696, 159009701376,
  159913969280, 160813185408, 161707349760, 162596462336, 163480523136, 164359532160, 165233489408, 166102394880, 166966248576, 167825050496,
  168678800640, 169527499008, 170371145600, 171209740416, 172043283456, 172871774720, 173695214208, 174513601920, 175326937856, 176135222016,
  176938454400, 177736635008, 178529763840, 179317840896, 180100866176, 180878839680, 181651761408, 182419631360, 183182449536, 183940215936,
  184692930560, 185440593408, 186183204480, 186920763776, 187653271296, 188380727040, 189103131008, 189820483200, 190532783616, 191240032256,
  191942229120, 192639374208, 193331467520, 194018509056, 194700498816, 195377436800, 196049323008, 196716157440, 197377940096, 198034670976,
  198686350080, 199332977408, 199974552960, 200611076736, 201242548736, 201868968960, 202490337408, 203106654080, 203717918976, 204324132096,
  204925293440, 205521403008, 206112460800, 206698466816, 207279421056, 207855323520, 208426174208, 208991973120, 209552720256, 210108415616,
  210659059200, 211204651008, 211745191040, 212280679296, 212811115776, 213336500480, 213856833408, 214372114560, 214882343936, 215387521536,
  215887647360, 216382721408, 216872743680, 217357714176, 217837632896, 218312499840, 218782315008, 219247078400, 219706790016, 220161449856,
  220611057920, 221055614208, 221495118720, 221929571456, 222358972416, 222783321600, 223202619008, 223616864640, 224026058496, 224430200576,
  224829290880, 225223329408, 225612316160, 225996251136, 226375134336, 226748965760, 227117745408, 227481473280, 227840149376, 228193773696,
  228542346240, 228885867008, 229224336000, 229557753216, 229886118656, 230209432320, 230527694208, 230840904320, 231149062656, 231452169216,
  231750224000, 232043227008, 232331178240, 232614077696, 232891925376, 233164721280, 233432465408, 233695157760, 233952798336, 234205387136,
  234452924160, 234695409408, 234932842880, 235165224576, 235392554496, 235614832640, 235832059008, 236044233600, 236251356416, 236453427456,
  236650446720, 236842414208, 237029329920, 237211193856, 237388006016, 237559766400, 237726475008, 237888131840, 238044736896, 238196290176,
  238342791680, 238484241408, 238620639360, 238751985536, 238878279936, 238999522560, 239115713408, 239226852480, 239332939776, 239433975296,
  239529959040, 239620891008, 239706771200, 239787599616, 239863376256, 239934101120, 239999774208, 240060395520, 240115965056, 240166482816,
  240211948800, 240252363008, 240287725440, 240318036096, 240343294976, 240363502080, 240378657408, 240388760960, 240393812736, 240393812736,
  240388760960, 240378657408, 240363502080, 240343294976, 240318036096, 240287725440, 240252363008, 240211948800, 240166482816, 240115965056,
  240060395520, 239999774208, 239934101120, 239863376256, 239787599616, 239706771200, 239620891008, 239529959040, 239433975296, 239332939776,
  239226852480, 239115713408, 238999522560, 238878279936, 238751985536, 238620639360, 238484241408, 238342791680, 238196290176, 238044736896,
  237888131840, 237726475008, 237559766400, 237388006016, 237211193856, 237029329920, 236842414208, 236650446720, 236453427456, 236251356416,
  236044233600, 235832059008, 235614832640, 235392554496, 235165224576, 234932842880, 234695409408, 234452924160, 234205387136, 233952798336,
  233695157760, 233432465408, 233164721280, 232891925376, 232614077696, 232331178240, 232043227008, 231750224000, 231452169216, 231149062656,
  230840904320, 230527694208, 230209432320, 229886118656, 229557753216, 229224336000, 228885867008, 228542346240, 228193773696, 227840149376,
  227481473280, 227117745408, 226748965760, 226375134336, 225996251136, 225612316160, 225223329408, 224829290880, 224430200576, 224026058496,
  223616864640, 223202619008, 222783321600, 222358972416, 221929571456, 221495118720, 221055614208, 220611057920, 220161449856, 219706790016,
  219247078400, 218782315008, 218312499840, 217837632896, 217357714176, 216872743680, 216382721408, 215887647360, 215387521536, 214882343936,
  214372114560, 213856833408, 213336500480, 212811115776, 212280679296, 211745191040, 211204651008, 210659059200, 210108415616, 209552720256,
  208991973120, 208426174208, 207855323520, 207279421056, 206698466816, 206112460800, 205521403008, 204925293440, 204324132096, 203717918976,
  203106654080, 202490337408, 201868968960, 201242548736, 200611076736, 199974552960, 199332977408, 198686350080, 198034670976, 197377940096,
  196716157440, 196049323008, 195377436800, 194700498816, 194018509056, 193331467520, 192639374208, 191942229120, 191240032256, 190532783616,
  189820483200, 189103131008, 188380727040, 187653271296, 186920763776, 186183204480, 185440593408, 184692930560, 183940215936, 183182449536,
  182419631360, 181651761408, 180878839680, 180100866176, 179317840896, 178529763840, 177736635008, 176938454400, 176135222016, 175326937856,
  174513601920, 173695214208, 172871774720, 172043283456, 171209740416, 170371145600, 169527499008, 168678800640, 167825050496, 166966248576,
  166102394880, 165233489408, 164359532160, 163480523136, 162596462336, 161707349760, 160813185408, 159913969280, 159009701376, 158100381696,
  157186010240, 156266587008, 155342112000, 154412585216, 153478006656, 152538376320, 151593694208, 150643960320, 149689174656, 148729337216,
  147764448000, 146794507008, 145819514240, 144839469696, 143854373376, 142864225280, 141869025408, 140868773760, 139863470336, 138853115136,
  137837708160, 136817249408, 135791738880, 134761176576, 133725562496, 132684896640, 131639179008, 130588409600, 129532588416, 128471715456,
  127405790720, 126334814208, 125258785920, 124177705856, 123091574016, 122000390400, 120904155008, 119802867840, 118696528896, 117585138176,
  116468695680, 115347201408, 114220655360, 113089057536, 111952407936, 110810706560, 109663953408, 108512148480, 107355291776, 106193383296,
  105026423040, 103854411008, 102677347200, 101495231616, 100308064256, 99115845120, 97918574208, 96716251520, 95508877056, 94296450816,
  93078972800, 91856443008, 90628861440, 89396228096, 88158542976, 86915806080, 85668017408, 84415176960, 83157284736, 81894340736,
  80626344960, 79353297408, 78075198080, 76792046976, 75503844096, 74210589440, 72912283008, 71608924800, 70300514816, 68987053056,
  67668539520, 66344974208, 65016357120, 63682688256, 62343967616, 61000195200, 59651371008, 58297495040, 56938567296, 55574587776,
  54205556480, 52831473408, 51452338560, 50068151936, 48678913536, 47284623360, 45885281408, 44480887680, 43071442176, 41656944896,
  40237395840, 38812795008, 37383142400, 35948438016, 34508681856, 33063873920, 31614014208, 30159102720, 28699139456, 27234124416,
  25764057600, 24288939008, 22808768640, 21323546496, 19833272576, 18337946880, 16837569408, 15332140160, 13821659136, 12306126336,
  10785541760, 9259905408, 7729217280, 6193477376, 4652685696, 3106842240, 1555947008, 0]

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
[0, 222533141, 444346773, 665440892, 885815496, 1105470581, 1324406144, 1542622182, 1760118691, 1976895668,
  2192953110, 2408291014, 2622909376, 2836808193, 3049987462, 3262447180, 3474187344, 3685207951, 3895508999, 4105090484,
  4313952404, 4522094757, 4729517541, 4936220753, 5142204391, 5347468454, 5552012940, 5755837847, 5958943175, 6161328922,
  6362995087, 6563941670, 6764168671, 6963676089, 7162463925, 7360532179, 7557880852, 7754509944, 7950419457, 8145609393,
  8340079752, 8533830537, 8726861751, 8919173395, 9110765473, 9301637988, 9491790943, 9681224342, 9869938188, 10057932486,
  10245207241, 10431762457, 10617598139, 10802714293, 10987110924, 11170788038, 11353745640, 11535983738, 11717502337, 11898301445,
  12078381068, 12257741214, 12436381889, 12614303101, 12791504858, 12967987167, 13143750037, 13318793475, 13493117489, 13666722087,
  13839607278, 14011773069, 14183219468, 14353946484, 14523954124, 14693242397, 14861811310, 15029660870, 15196791085, 15363201963,
  15528893510, 15693865732, 15858118636, 16021652228, 16184466513, 16346561496, 16507937181, 16668593572, 16828530672, 16987748484,
  17146247010, 17304026250, 17461086204, 17617426871, 17773048249, 17927950335, 18082133124, 18235596611, 18388340788, 18540365647,
  18691671178, 18842257368, 18992124204, 19141271671, 19289699752, 19437408430, 19584397686, 19730667501, 19876217855, 20021048726,
  20165160093, 20308551935, 20451224229, 20593176952, 20734410083, 20874923598, 21014717476, 21153791694, 21292146230, 21429781063,
  21566696172, 21702891536, 21838367135, 21973122950, 22107158962, 22240475153, 22373071507, 22504948007, 22636104638, 22766541386,
  22896258239, 23025255184, 23153532211, 23281089310, 23407926473, 23534043693, 23659440964, 23784118282, 23908075644, 24031313048,
  24153830494, 24275627983, 24396705517, 24517063100, 24636700739, 24755618440, 24873816212, 24991294065, 25108052010, 25224090061,
  25339408233, 25454006541, 25567885004, 25681043640, 25793482470, 25905201516, 26016200801, 26126480350, 26236040188, 26344880343,
  26453000842, 26560401716, 26667082994, 26773044709, 26878286893, 26982809579, 27086612802, 27189696598, 27292061002, 27393706051,
  27494631783, 27594838236, 27694325448, 27793093459, 27891142308, 27988472034, 28085082677, 28180974278, 28276146876, 28370600511,
  28464335222, 28557351049, 28649648031, 28741226206, 28832085612, 28922226286, 29011648265, 29100351583, 29188336275, 29275602374,
  29362149911, 29447978916, 29533089417, 29617481441, 29701155013, 29784110155, 29866346887, 29947865227, 30028665190, 30108746788,
  30188110030, 30266754922, 30344681467, 30421889663, 30498379506, 30574150987, 30649204093, 30723538805, 30797155102, 30870052955,
  30942232331, 31013693192, 31084435492, 31154459181, 31223764201, 31292350487, 31360217967, 31427366561, 31493796180, 31559506728,
  31624498098, 31688770174, 31752322830, 31815155929, 31877269322, 31938662847, 31999336330, 32059289583, 32118522401, 32177034564,
  32234825833, 32291895989, 32348244829, 32403872169, 32458777840, 32512961690, 32566423582, 32619163400, 32671181039, 32722476408,
  32773049431, 32822900046, 32872028204, 32920433870, 32968117022, 33015077650, 33061315756, 33106831353, 33151624467, 33195695133,
  33239043399, 33281669321, 33323572965, 33364754407, 33405213733, 33444951036, 33483966418, 33522259989, 33559831866, 33596682174,
  33632811045, 33668218618, 33702905036, 33736870451, 33770115018, 33802638899, 33834442258, 33865525266, 33895888098, 33925530931,
  33954453947, 33982657335, 34010141298, 34036906038, 34062951761, 34088278672, 34112886977, 34136776882, 34159948594, 34182402317,
  34204138261, 34225156634, 34245457642, 34265041488, 34283908373, 34302058495, 34319492049, 34336209226, 34352210213, 34367495193,
  34382064344, 34395917840, 34409055849, 34421478533, 34433186048, 34444178545, 34454456169, 34464019059, 34472867346, 34481001153,
  34488420593, 34495125770, 34501116780, 34506393708, 34510956627, 34514805601, 34517940681, 34520361908, 34522069308, 34523062897,
  34523342674, 34522908628, 34521760734, 34519898948, 34517323213, 34514033455, 34510029581, 34505311484, 34499879035, 34493732090,
  34486870482, 34479294025, 34471002512, 34461995714, 34452273380, 34441835234, 34430680976, 34418810280, 34406222794, 34392918139,
  34378895906, 34364155657, 34348696925, 34332519209, 34315621976, 34298004656, 34279666643, 34260607292, 34240825918, 34220321795,
  34199094152, 34177142171, 34154464987, 34131061683, 34106931288, 34082072774, 34056485052, 34030166967, 34003117298, 33975334748,
  33946817943, 33917565424, 33887575639, 33856846937, 33825377558, 33793165619, 33760209104, 33726505843, 33692053492, 33656849497,
  33620895980, 33584195109, 33546748932, 33508559336, 33469628253, 33429957579, 33389549893, 33348406413, 33306528966, 33263919341,
  33220579290, 33176510528, 33131714733, 33086193544, 33039948564, 32992981313, 32945293318, 32896886070, 32847761022, 32797919588,
  32747363145, 32696092983, 32644110404, 32591416670, 32538013006, 32483900597, 32429080539, 32373553942, 32317321874, 32260385365,
  32202745405, 32144402945, 32085358895, 32025614126, 31965169414, 31904025549, 31842183280, 31779643314, 31716406317, 31652472913,
  31587844359, 31522522428, 31456507484, 31389799963, 31322400142, 31254308252, 31185524600, 31116049326, 31045882525, 30975024977,
  30903476678, 30831237576, 30758307571, 30684686515, 30610374210, 30535370408, 30459674943, 30383287464, 30306207567, 30228434796,
  30149968780, 30070808952, 29990954690, 29910405460, 29829160524, 29747219528, 29664581760, 29581246297, 29497212153, 29412478280,
  29327043562, 29240906980, 29154067283, 29066523152, 28978273196, 28889315952, 28799650054, 28709273885, 28618185751, 28526383875,
  28433866663, 28340632307, 28246678511, 28152003309, 28056604546, 27960479798, 27863626858, 27766043075, 27667726089, 27568672987,
  27468881040, 27368347321, 27267068763, 27165042202, 27062264310, 26958731590, 26854440426, 26749387047, 26643567525, 26536977777,
  26429613505, 26321470411, 26212543806, 26102828792, 25992320251, 25881012828, 25768900916, 25655978646, 25542239858, 25427678090,
  25312286551, 25196058183, 25078985429, 24961060316, 24842274416, 24722618800, 24602083987, 24480659889, 24358335738, 24235100035,
  24110940364, 23985843317, 23859794344, 23732777549, 23604775445, 23475768591, 23345735142, 23214650189, 23082484034, 22949842231,
  22816732702, 22683142068, 22549051344, 22414468473, 22279390573, 22143908340, 22007847473, 21871288259, 21734227685, 21596662699,
  21458590205, 21320007066, 21180910099, 21041296079, 20901155830, 20760491940, 20619301040, 20477579714, 20335324494, 20192531860,
  20049192051, 19905307639, 19760874942, 19615890236, 19470349711, 19324243046, 19177572800, 19030335009, 18882525617, 18734140516,
  18585175531, 18435626419, 18285488863, 18134751549, 17983416951, 17831480530, 17678937667, 17525783662, 17372013734, 17217710789,
  17062943205, 16907529644, 16751479718, 16594773148, 16437404433, 16279383361, 16120688844, 15961315089, 15801351212, 15640696021,
  15479343335, 15317286878, 15154520212, 14991036782, 14826829910, 14661909894, 14496252572, 14329850822, 14162697328, 13994802644,
  13826141091, 13656704879, 13486504716, 13315513664, 13143780915, 12971259611, 12797921497, 12623757567, 12448758543, 12272914929,
  12096237835, 11918696350, 11740280192, 11560978821, 11380781356, 11199699109, 11017698065, 10834766369, 10650891832, 10466096196,
  10280350311, 10093588794, 9905852193, 9717114036, 9527337208, 9336547568, 9144684956, 8951784796, 8757772693, 8562669847,
  8366447467, 8169084731, 7970565728, 7770866185, 7569960625, 7367830150, 7164451126, 6959799054, 6753850209, 6546572280,
  6337961231, 6127961731, 5916541951, 5703668332, 5489305141, 5273414184, 5055955680, 4836886074, 4616159941, 4393727942,
  4169548631, 3943550144, 3715670682, 3485843218, 3253994229, 3020043026, 2783901183, 2545470140, 2304644335, 2061292675,
  1815274194, 1566426789, 1314560876, 1059453933, 800834300, 538370198, 271641162, 0]

private def eVec130 : List Nat :=
[0, 7050663, 14084986, 21102816, 28104000, 35088389, 42055830, 49006174, 55939271, 62854974,
  69753135, 76633608, 83496246, 90340905, 97167441, 103975709, 110765568, 117536877, 124289493, 131023277,
  137738090, 144433794, 151110251, 157767324, 164404878, 171022778, 177620889, 184199078, 190757213, 197295163,
  203812796, 210309982, 216786594, 223242502, 229677579, 236091699, 242484737, 248856567, 255207066, 261536112,
  267843581, 274129352, 280393306, 286635323, 292855285, 299053073, 305228571, 311381662, 317512233, 323620168,
  329705355, 335767680, 341807033, 347823302, 353816378, 359786152, 365732517, 371655364, 377554587, 383430082,
  389281744, 395109468, 400913154, 406692697, 412447999, 418178958, 423885476, 429567454, 435224794, 440857401,
  446465179, 452048033, 457605868, 463138593, 468646115, 474128343, 479585186, 485016556, 490422363, 495802519,
  501156939, 506485537, 511788226, 517064923, 522315545, 527540010, 532738235, 537910141, 543055647, 548174674,
  553267145, 558332983, 563372111, 568384453, 573369935, 578328484, 583260027, 588164492, 593041807, 597891902,
  602714709, 607510158, 612278183, 617018715, 621731690, 626417042, 631074707, 635704622, 640306725, 644880954,
  649427248, 653945548, 658435795, 662897931, 667331899, 671737643, 676115109, 680464240, 684784986, 689077292,
  693341108, 697576382, 701783066, 705961110, 710110467, 714231089, 718322931, 722385948, 726420095, 730425329,
  734401608, 738348890, 742267136, 746156305, 750016359, 753847260, 757648971, 761421456, 765164681, 768878611,
  772563213, 776218455, 779844306, 783440735, 787007712, 790545209, 794053198, 797531652, 800980546, 804399854,
  807789552, 811149616, 814480025, 817780757, 821051791, 824293108, 827504687, 830686513, 833838567, 836960832,
  840053294, 843115938, 846148751, 849151718, 852124829, 855068072, 857981437, 860864914, 863718494, 866542170,
  869335934, 872099781, 874833705, 877537701, 880211765, 882855895, 885470088, 888054343, 890608659, 893133036,
  895627476, 898091980, 900526551, 902931191, 905305905, 907650698, 909965575, 912250542, 914505607, 916730777,
  918926061, 921091467, 923227007, 925332690, 927408528, 929454534, 931470719, 933457098, 935413684, 937340493,
  939237540, 941104841, 942942414, 944750275, 946528444, 948276939, 949995780, 951684987, 953344581, 954974584,
  956575017, 958145903, 959687267, 961199131, 962681522, 964134463, 965557981, 966952102, 968316854, 969652264,
  970958361, 972235172, 973482729, 974701060, 975890196, 977050169, 978181009, 979282751, 980355425, 981399065,
  982413706, 983399382, 984356130, 985283986, 986182990, 987053181, 987894600, 988707289, 989491290, 990246647,
  990973406, 991671612, 992341312, 992982554, 993595387, 994179861, 994736027, 995263935, 995763639, 996235192,
  996678647, 997094061, 997481488, 997840986, 998172612, 998476424, 998752481, 999000842, 999221569, 999414721,
  999580362, 999718553, 999829358, 999912841, 999969065, 999998096, 1000000000, 999974843, 999922691, 999843613,
  999737676, 999604949, 999445501, 999259401, 999046720, 998807528, 998541896, 998249896, 997931600, 997587080,
  997216410, 996819662, 996396911, 995948230, 995473695, 994973380, 994447360, 993895712, 993318511, 992715834,
  992087757, 991434358, 990755714, 990051902, 989323001, 988569089, 987790245, 986986547, 986158074, 985304907,
  984427124, 983524805, 982598030, 981646880, 980671435, 979671776, 978647984, 977600139, 976528324, 975432619,
  974313106, 973169868, 972002985, 970812540, 969598615, 968361292, 967100654, 965816784, 964509764, 963179676,
  961826605, 960450632, 959051841, 957630314, 956186136, 954719389, 953230157, 951718523, 950184570, 948628382,
  947050042, 945449635, 943827243, 942182950, 940516839, 938828995, 937119501, 935388440, 933635897, 931861954,
  930066695, 928250204, 926412565, 924553860, 922674174, 920773589, 918852190, 916910059, 914947279, 912963935,
  910960109, 908935884, 906891344, 904826571, 902741648, 900636659, 898511685, 896366809, 894202115, 892017684,
  889813669, 887590219, 885347485, 883085615, 880804756, 878505054, 876186654, 873849700, 871494335, 869120700,
  866728936, 864319181, 861891576, 859446256, 856983359, 854503019, 852005370, 849490547, 846958680, 844409901,
  841844340, 839262126, 836663387, 834048251, 831416843, 828769289, 826105713, 823426238, 820730986, 818020079,
  815293637, 812551780, 809794626, 807022292, 804234897, 801432555, 798615382, 795783491, 792936996, 790076009,
  787200642, 784311005, 781407208, 778489360, 775557570, 772611943, 769652587, 766679607, 763693109, 760693195,
  757679970, 754653536, 751613994, 748561445, 745495989, 742417726, 739326753, 736223170, 733107072, 729978556,
  726837718, 723684652, 720519452, 717342212, 714153025, 710951982, 707739174, 704514692, 701278626, 698031065,
  694772097, 691501810, 688220291, 684927627, 681623902, 678309204, 674983614, 671647219, 668300100, 664942340,
  661574021, 658195224, 654806030, 651406519, 647996770, 644576862, 641146873, 637706880, 634256961, 630797192,
  627327648, 623848406, 620359538, 616861120, 613353226, 609835927, 606309296, 602773405, 599228325, 595674128,
  592110882, 588538658, 584957524, 581367550, 577768803, 574161351, 570545260, 566920598, 563287429, 559645820,
  555995836, 552337540, 548670997, 544996270, 541313423, 537622517, 533923615, 530216777, 526502066, 522779542,
  519049265, 515311294, 511565689, 507812508, 504051810, 500283652, 496508092, 492725187, 488934994, 485144801,
  481354608, 477564415, 473774222, 469984029, 466193836, 462403643, 458613450, 454823257, 451033064, 447242871,
  443452678, 439662485, 435872292, 432082099, 428291906, 424501713, 420711520, 416921327, 413131134, 409340941,
  405550748, 401760555, 397970362, 394180169, 390389976, 386599783, 382809590, 379019397, 375229204, 371439011,
  367648818, 363858624, 360068430, 356278236, 352488042, 348697848, 344907654, 341117460, 337327266, 333537072,
  329746878, 325956684, 322166490, 318376296, 314586102, 310795908, 307005714, 303215520, 299425326, 295635132,
  291844938, 288054744, 284264550, 280474356, 276684162, 272893968, 269103774, 265313580, 261523386, 257733192,
  253942998, 250152804, 246362610, 242572416, 238782222, 234992028, 231201834, 227411640, 223621446, 219831252,
  216041058, 212250864, 208460670, 204670476, 200880282, 197090088, 193299894, 189509700, 185719506, 181929312,
  178139118, 174348924, 170558730, 166768536, 162978342, 159188148, 155397954, 151607760, 147817566, 144027372,
  140237178, 136446984, 132656790, 128866596, 125076402, 121286208, 117496014, 113705820, 109915626, 106125432,
  102335238, 98545044, 94754850, 90964656, 87174462, 83384268, 79594074, 75803880, 72013686, 68223492,
  64433298, 60643104, 56852910, 53062716, 49272522, 45482328, 41692134, 37901940, 34111746, 30321552,
  26531358, 22741164, 18950970, 15160776, 11370582, 7580388, 3790194, 0]

private def u130 : List Nat :=
[0, 222533142, 444346774, 665440893, 885815497, 1105470582, 1324406145, 1542622183, 1760118692, 1976895669,
  2192953111, 2408291015, 2622909377, 2836808194, 3049987463, 3262447181, 3474187345, 3685207952, 3895509000, 4105090485,
  4313952405, 4522094758, 4729517542, 4936220754, 5142204392, 5347468455, 5552012941, 5755837848, 5958943176, 6161328923,
  6362995088, 6563941671, 6764168672, 6963676090, 7162463926, 7360532180, 7557880853, 7754509945, 7950419458, 8145609394,
  8340079753, 8533830538, 8726861752, 8919173396, 9110765474, 9301637989, 9491790944, 9681224343, 9869938189, 10057932487,
  10245207242, 10431762458, 10617598140, 10802714294, 10987110925, 11170788039, 11353745641, 11535983739, 11717502338, 11898301446,
  12078381069, 12257741215, 12436381890, 12614303102, 12791504859, 12967987168, 13143750038, 13318793476, 13493117490, 13666722088,
  13839607279, 14011773070, 14183219469, 14353946485, 14523954125, 14693242398, 14861811311, 15029660871, 15196791086, 15363201964,
  15528893511, 15693865733, 15858118637, 16021652229, 16184466514, 16346561497, 16507937182, 16668593573, 16828530673, 16987748485,
  17146247011, 17304026251, 17461086205, 17617426872, 17773048250, 17927950336, 18082133125, 18235596612, 18388340789, 18540365648,
  18691671179, 18842257369, 18992124205, 19141271672, 19289699753, 19437408431, 19584397687, 19730667502, 19876217856, 20021048727,
  20165160094, 20308551936, 20451224230, 20593176953, 20734410084, 20874923599, 21014717477, 21153791695, 21292146231, 21429781064,
  21566696173, 21702891537, 21838367136, 21973122951, 22107158963, 22240475154, 22373071508, 22504948008, 22636104639, 22766541387,
  22896258240, 23025255185, 23153532212, 23281089311, 23407926474, 23534043694, 23659440965, 23784118283, 23908075645, 24031313049,
  24153830495, 24275627984, 24396705518, 24517063101, 24636700740, 24755618441, 24873816213, 24991294066, 25108052011, 25224090062,
  25339408234, 25454006542, 25567885005, 25681043641, 25793482471, 25905201517, 26016200802, 26126480351, 26236040189, 26344880344,
  26453000843, 26560401717, 26667082995, 26773044710, 26878286894, 26982809580, 27086612803, 27189696599, 27292061003, 27393706052,
  27494631784, 27594838237, 27694325449, 27793093460, 27891142309, 27988472035, 28085082678, 28180974279, 28276146877, 28370600512,
  28464335223, 28557351050, 28649648032, 28741226207, 28832085613, 28922226287, 29011648266, 29100351584, 29188336276, 29275602375,
  29362149912, 29447978917, 29533089418, 29617481442, 29701155014, 29784110156, 29866346888, 29947865228, 30028665191, 30108746789,
  30188110031, 30266754923, 30344681468, 30421889664, 30498379507, 30574150988, 30649204094, 30723538806, 30797155103, 30870052956,
  30942232332, 31013693193, 31084435493, 31154459182, 31223764202, 31292350488, 31360217968, 31427366562, 31493796181, 31559506729,
  31624498099, 31688770175, 31752322831, 31815155930, 31877269323, 31938662848, 31999336331, 32059289584, 32118522402, 32177034565,
  32234825834, 32291895990, 32348244830, 32403872170, 32458777841, 32512961691, 32566423583, 32619163401, 32671181040, 32722476409,
  32773049432, 32822900047, 32872028205, 32920433871, 32968117023, 33015077651, 33061315757, 33106831354, 33151624468, 33195695134,
  33239043400, 33281669322, 33323572966, 33364754408, 33405213734, 33444951037, 33483966419, 33522259990, 33559831867, 33596682175,
  33632811046, 33668218619, 33702905037, 33736870452, 33770115019, 33802638900, 33834442259, 33865525267, 33895888099, 33925530932,
  33954453948, 33982657336, 34010141299, 34036906039, 34062951762, 34088278673, 34112886978, 34136776883, 34159948595, 34182402318,
  34204138262, 34225156635, 34245457643, 34265041489, 34283908374, 34302058496, 34319492050, 34336209227, 34352210214, 34367495194,
  34382064345, 34395917841, 34409055850, 34421478534, 34433186049, 34444178546, 34454456170, 34464019060, 34472867347, 34481001154,
  34488420594, 34495125771, 34501116781, 34506393709, 34510956628, 34514805602, 34517940682, 34520361909, 34522069309, 34523062898,
  34523342675, 34522908629, 34521760735, 34519898949, 34517323214, 34514033456, 34510029582, 34505311485, 34499879036, 34493732091,
  34486870483, 34479294026, 34471002513, 34461995715, 34452273381, 34441835235, 34430680977, 34418810281, 34406222795, 34392918140,
  34378895907, 34364155658, 34348696926, 34332519210, 34315621977, 34298004657, 34279666644, 34260607293, 34240825919, 34220321796,
  34199094153, 34177142172, 34154464988, 34131061684, 34106931289, 34082072775, 34056485053, 34030166968, 34003117299, 33975334749,
  33946817944, 33917565425, 33887575640, 33856846938, 33825377559, 33793165620, 33760209105, 33726505844, 33692053493, 33656849498,
  33620895981, 33584195110, 33546748933, 33508559337, 33469628254, 33429957580, 33389549894, 33348406414, 33306528967, 33263919342,
  33220579291, 33176510529, 33131714734, 33086193545, 33039948565, 32992981314, 32945293319, 32896886071, 32847761023, 32797919589,
  32747363146, 32696092984, 32644110405, 32591416671, 32538013007, 32483900598, 32429080540, 32373553943, 32317321875, 32260385366,
  32202745406, 32144402946, 32085358896, 32025614127, 31965169415, 31904025550, 31842183281, 31779643315, 31716406318, 31652472914,
  31587844360, 31522522429, 31456507485, 31389799964, 31322400143, 31254308253, 31185524601, 31116049327, 31045882526, 30975024978,
  30903476679, 30831237577, 30758307572, 30684686516, 30610374211, 30535370409, 30459674944, 30383287465, 30306207568, 30228434797,
  30149968781, 30070808953, 29990954691, 29910405461, 29829160525, 29747219529, 29664581761, 29581246298, 29497212154, 29412478281,
  29327043563, 29240906981, 29154067284, 29066523153, 28978273197, 28889315953, 28799650055, 28709273886, 28618185752, 28526383876,
  28433866664, 28340632308, 28246678512, 28152003310, 28056604547, 27960479799, 27863626859, 27766043076, 27667726090, 27568672988,
  27468881041, 27368347322, 27267068764, 27165042203, 27062264311, 26958731591, 26854440427, 26749387048, 26643567526, 26536977778,
  26429613506, 26321470412, 26212543807, 26102828793, 25992320252, 25881012829, 25768900917, 25655978647, 25542239859, 25427678091,
  25312286552, 25196058184, 25078985430, 24961060317, 24842274417, 24722618801, 24602083988, 24480659890, 24358335739, 24235100036,
  24110940365, 23985843318, 23859794345, 23732777550, 23604775446, 23475768592, 23345735143, 23214650190, 23082484035, 22949842232,
  22816732703, 22683142069, 22549051345, 22414468474, 22279390574, 22143908341, 22007847474, 21871288260, 21734227686, 21596662700,
  21458590206, 21320007067, 21180910100, 21041296080, 20901155831, 20760491941, 20619301041, 20477579715, 20335324495, 20192531861,
  20049192052, 19905307640, 19760874943, 19615890237, 19470349712, 19324243047, 19177572801, 19030335010, 18882525618, 18734140517,
  18585175532, 18435626420, 18285488864, 18134751550, 17983416952, 17831480531, 17678937668, 17525783663, 17372013735, 17217710790,
  17062943206, 16907529645, 16751479719, 16594773149, 16437404434, 16279383362, 16120688845, 15961315090, 15801351213, 15640696022,
  15479343336, 15317286879, 15154520213, 14991036783, 14826829911, 14661909895, 14496252573, 14329850823, 14162697329, 13994802645,
  13826141092, 13656704880, 13486504717, 13315513665, 13143780916, 12971259612, 12797921498, 12623757568, 12448758544, 12272914930,
  12096237836, 11918696351, 11740280193, 11560978822, 11380781357, 11199699110, 11017698066, 10834766370, 10650891833, 10466096197,
  10280350312, 10093588795, 9905852194, 9717114037, 9527337209, 9336547569, 9144684957, 8951784797, 8757772694, 8562669848,
  8366447468, 8169084732, 7970565729, 7770866186, 7569960626, 7367830151, 7164451127, 6959799055, 6753850210, 6546572281,
  6337961232, 6127961732, 5916541952, 5703668333, 5489305142, 5273414185, 5055955681, 4836886075, 4616159942, 4393727943,
  4169548632, 3943550145, 3715670683, 3485843219, 3253994230, 3020043027, 2783901184, 2545470141, 2304644336, 2061292676,
  1815274195, 1566426790, 1314560877, 1059453934, 800834301, 538370199, 271641163, 0]

private def c170_out : List Nat :=
[0, 187520449, 374436593, 560748395, 746455821, 931558836, 1116057407, 1299951502, 1483241091, 1665926143,
  1848006629, 2029482522, 2210353794, 2390620420, 2570282374, 2749339633, 2927792174, 3105639974, 3282883013, 3459521270,
  3635554726, 3810983362, 3985807161, 4160026106, 4333640182, 4506649373, 4679053666, 4850853047, 5022047504, 5192637025,
  5362621599, 5532001215, 5700775864, 5868945538, 6036510227, 6203469925, 6369824624, 6535574317, 6700718998, 6865258662,
  7029193304, 7192522918, 7355247501, 7517367048, 7678881555, 7839791019, 8000095437, 8159794805, 8318889120, 8477378379,
  8635262579, 8792541718, 8949215792, 9105284798, 9260748733, 9415607593, 9569861375, 9723510075, 9876553688, 10028992209,
  10180825633, 10332053955, 10482677168, 10632695264, 10782108236, 10930916076, 11079118774, 11226716319, 11373708700, 11520095905,
  11665877920, 11811054731, 11955626321, 12099592673, 12242953768, 12385709586, 12527860104, 12669405299, 12810345145, 12950679615,
  13090408679, 13229532305, 13368050460, 13505963107, 13643270207, 13779971720, 13916067601, 14051557804, 14186442279, 14320720974,
  14454393832, 14587460794, 14719921797, 14851776775, 14983025657, 15113668368, 15243704830, 15373134959, 15501958667, 15630175862,
  15757786445, 15884790313, 16011187356, 16136977460, 16262160502, 16386736355, 16510704883, 16634065943, 16756819383, 16878965044,
  17000502757, 17121432361, 17241753707, 17361466656, 17480571081, 17599066864, 17716953897, 17834232078, 17950901315, 18066961523,
  18182412626, 18297254556, 18411487252, 18525110660, 18638124735, 18750529437, 18862324735, 18973510605, 19084087027, 19194053990,
  19303411489, 19412159525, 19520298105, 19627827242, 19734746954, 19841057266, 19946758210, 20051849822, 20156332144, 20260205223,
  20363469110, 20466123862, 20568169539, 20669606208, 20770433938, 20870652803, 20970262881, 21069264254, 21167657009, 21265441234,
  21362617023, 21459184472, 21555143682, 21650494756, 21745237800, 21839372923, 21932900236, 22025819857, 22118131902, 22209836490,
  22300933743, 22391423784, 22481306739, 22570582735, 22659251901, 22747314368, 22834770268, 22921619734, 23007862900, 23093499902,
  23178530876, 23262955959, 23346775288, 23429989002, 23512597239, 23594600137, 23675997836, 23756790473, 23836978186, 23916561114,
  23995539393, 24073913161, 24151682553, 24228847704, 24305408748, 24381365818, 24456719045, 24531468558, 24605614486, 24679156954,
  24752096088, 24824432012, 24896164855, 24967294743, 25037821799, 25107746142, 25177067888, 25245787151, 25313904040, 25381418660,
  25448331115, 25514641506, 25580349928, 25645456472, 25709961225, 25773864267, 25837165675, 25899865519, 25961963865, 26023460774,
  26084356299, 26144650488, 26204343384, 26263435022, 26321925432, 26379814637, 26437102654, 26493789494, 26549875160, 26605359647,
  26660242943, 26714525026, 26768205868, 26821285431, 26873763668, 26925640524, 26976915932, 27027589819, 27077662099, 27127132677,
  27176001448, 27224268295, 27271933092, 27318995700, 27365455968, 27411313734, 27456568822, 27501221043, 27545270195, 27588716064,
  27631558419, 27673797017, 27715431598, 27756461887, 27796887594, 27836708411, 27875924014, 27914534061, 27952538191, 27989936025,
  28026727164, 28062911189, 28098487661, 28133456118, 28167816075, 28201567026, 28234708437, 28267239751, 28299160383, 28330469721,
  28361167123, 28391251918, 28420723402, 28449580838, 28477823454, 28505450441, 28532460949, 28558854089, 28584628927, 28609784481,
  28634319719, 28658233557, 28681524850, 28704192392, 28726234908, 28747651045, 28768439368, 28788598346, 28808126339, 28827021576,
  28845285497, 28862919525, 28879925426, 28896305116, 28912059943, 28927191238, 28941700288, 28955588387, 28968856809, 28981506811,
  28993539631, 29004956462, 29015758505, 29025946942, 29035522937, 29044487635, 29052842136, 29060587494, 29067724799, 29074255176,
  29080179622, 29085499088, 29090214617, 29094327205, 29097837857, 29100747699, 29103057642, 29104768548, 29105881289, 29106396775,
  29106315840, 29105639298, 29104367944, 29102502554, 29100043883, 29096992699, 29093349749, 29089115730, 29084291320, 29078877207,
  29072874061, 29066282593, 29059103432, 29051337091, 29042984127, 29034045077, 29024521008, 29014411955, 29003718426, 28992440908,
  28980579867, 28968135747, 28955108973, 28941499947, 28927309051, 28912536610, 28897182962, 28881248424, 28864733290, 28847637833,
  28829962302, 28811706889, 28792871799, 28773457215, 28753463295, 28732890176, 28711737932, 28690006652, 28667696401, 28644807219,
  28621339124, 28597292106, 28572666133, 28547461146, 28521677021, 28495313648, 28468370892, 28440848590, 28412746554, 28384064569,
  28354802907, 28324962243, 28294542179, 28263542378, 28231962384, 28199801712, 28167059937, 28133736513, 28099830863, 28065342938,
  28030272092, 27994617649, 27958378898, 27921555096, 27884145464, 27846149189, 27807565524, 27768393583, 27728632445, 27688281149,
  27647338803, 27605804370, 27563676772, 27520955000, 27477637893, 27433724587, 27389213945, 27344104673, 27298395430, 27252084829,
  27205171435, 27157653887, 27109530649, 27060800135, 27011460704, 26961510664, 26910948396, 26859772092, 26807979885, 26755569847,
  26702540188, 26648888959, 26594613836, 26539712748, 26484183479, 26428023610, 26371230886, 26313802712, 26255736717, 26197030105,
  26137680222, 26077684260, 26017039305, 25955742366, 25893790326, 25831179937, 25767907859, 25703970632, 25639364672, 25574086276,
  25508131572, 25441496688, 25374177448, 25306169514, 25237468375, 25168069335, 25097967502, 25027157778, 24955634838, 24883393120,
  24810426805, 24736729862, 24662295874, 24587118095, 24511189425, 24434502372, 24357049012, 24278820945, 24199809239, 24120004392,
  24039396183, 23957973619, 23875724813, 23792636828, 23708695485, 23623885077, 23538188018, 23451584309, 23364049883, 23276127656,
  23187815888, 23099174418, 23010230491, 22920889687, 22831150203, 22741005950, 22650459354, 22559508555, 22468151672, 22376386805,
  22284207647, 22191616649, 22098611851, 22005191270, 21911352905, 21817090211, 21722396557, 21627278987, 21531744627, 21435772865,
  21339356843, 21242513109, 21145234770, 21047524366, 20949403587, 20850836657, 20751816432, 20652345403, 20552430999, 20452061014,
  20351233018, 20249944542, 20148193109, 20045976200, 19943296368, 19840151065, 19736532537, 19632438128, 19527870426, 19422826742,
  19317314997, 19211321808, 19104828188, 18997842077, 18890360591, 18782474422, 18674009267, 18565045409, 18455579834, 18345609485,
  18235131265, 18124142032, 18012638601, 17900617742, 17788070278, 17674998792, 17561399913, 17447270220, 17332606243, 17217404458,
  17101655100, 16985360737, 16868517684, 16751122212, 16633170509, 16514652248, 16395569985, 16275919751, 16155697487, 16034899080,
  15913520350, 15791557050, 15669004859, 15545852457, 15422102313, 15297749884, 15172790546, 15047219594, 14921032242, 14794311390,
  14667125411, 14539292960, 14410823644, 14281697179, 14151908058, 14021466062, 13890350097, 13758554363, 13626167970, 13493089719,
  13359313422, 13224832796, 13089641396, 12953732659, 12817099899, 12679753407, 12541669011, 12402839582, 12263257795, 12122934196,
  11981843095, 11839976693, 11697345689, 11553923135, 11409758214, 11264804055, 11119032393, 10972434210, 10825000217, 10676720906,
  10527607374, 10377628696, 10226774578, 10075034466, 9922397464, 9768874869, 9614432651, 9459058938, 9302741525, 9145502136,
  8987311602, 8828104522, 8667921424, 8506735814, 8344510557, 8181271488, 8016958424, 7851606764, 7685142086, 7517585564,
  7348908377, 7179089672, 7008113507, 6835955574, 6662590360, 6487998929, 6312157606, 6135041848, 5956627885, 5776883356,
  5595804172, 5413334945, 5229443785, 5044097068, 4857258988, 4668891273, 4478954058, 4287403695, 4094194656, 3899277489,
  3702610622, 3504122052, 3303749821, 3101426722, 2897079029, 2690625816, 2481978382, 2271037841, 2057698241, 1841828011,
  1623285588, 1401908102, 1177504945, 949852163, 718675948, 483640939, 244319508, 0]

private def c171_out : List Nat :=
[0, 185434490, 370271434, 554510823, 738152648, 921196900, 1103643572, 1285492657, 1466744150, 1647398045,
  1827454338, 2006913026, 2185774105, 2364037573, 2541703429, 2718771672, 2895242302, 3071115320, 3246390727, 3421068525,
  3595148716, 3768631304, 3941516292, 4113803685, 4285493488, 4456585707, 4627080347, 4796977416, 4966276920, 5134978867,
  5303083265, 5470590123, 5637499449, 5803811253, 5969525544, 6134642332, 6299161627, 6463083439, 6626407779, 6789134657,
  6951264085, 7112796072, 7273730630, 7434067770, 7593807502, 7752949837, 7911494786, 8069442359, 8226792566, 8383545417,
  8539700922, 8695259091, 8850219932, 9004583454, 9158349664, 9311518570, 9464090179, 9616064498, 9767441531, 9918221284,
  10068403760, 10217988962, 10366976892, 10515367551, 10663160939, 10810357054, 10956955894, 11102957455, 11248361732, 11393168718,
  11537378405, 11680990783, 11824005840, 11966423564, 12108243938, 12249466946, 12390092569, 12530120785, 12669551570, 12808384898,
  12946620741, 13084259068, 13221299845, 13357743035, 13493588599, 13628836494, 13763486675, 13897539092, 14030993692, 14163850419,
  14296109213, 14427770010, 14558832742, 14689297336, 14819163714, 14948431795, 15077101491, 15205172710, 15332645355, 15459519321,
  15585794499, 15711470773, 15836548021, 15961026112, 16084904908, 16208184264, 16330864025, 16452944027, 16574424115, 16695304144,
  16815583976, 16935263486, 17054342560, 17172821091, 17290698982, 17407976143, 17524652492, 17640727954, 17756202462, 17871075956,
  17985348384, 18099019701, 18212089868, 18324558853, 18436426632, 18547693185, 18658358500, 18768422571, 18877885397, 18986746984,
  19095007343, 19202666490, 19309724448, 19416181244, 19522036912, 19627291491, 19731945024, 19835997560, 19939449151, 20042299854,
  20144549731, 20246198847, 20347247272, 20447695078, 20547542344, 20646789149, 20745435578, 20843481719, 20940927663, 21037773503,
  21134019337, 21229665265, 21324711390, 21419157817, 21513004653, 21606252012, 21698900005, 21790948747, 21882398354, 21973248944,
  22063500638, 22153153556, 22242207822, 22330663561, 22418520897, 22505779957, 22592440869, 22678503761, 22763968761, 22848836000,
  22933105606, 23016777710, 23099852442, 23182329932, 23264210310, 23345493706, 23426180249, 23506270067, 23585763289, 23664660042,
  23742960452, 23820664644, 23897772742, 23974284868, 24050201144, 24125521689, 24200246620, 24274376053, 24347910101, 24420848879,
  24493192504, 24564941091, 24636094751, 24706653592, 24776617719, 24845987233, 24914762231, 24982942807, 25050529054, 25117521059,
  25183918906, 25249722673, 25314932434, 25379548258, 25443570209, 25506998345, 25569832719, 25632073378, 25693720364, 25754773712,
  25815233452, 25875099606, 25934372191, 25993051217, 26051136688, 26108628602, 26165526949, 26221831712, 26277542864, 26332660372,
  26387184193, 26441114277, 26494450564, 26547192985, 26599341461, 26650895905, 26701856218, 26752222293, 26801994011, 26851171243,
  26899753849, 26947741678, 26995134566, 27041932337, 27088134803, 27133741763, 27178753002, 27223168293, 27266987393, 27310210046,
  27352835980, 27394864908, 27436296528, 27477130520, 27517366547, 27557004256, 27596043275, 27634483213, 27672323659, 27709564184,
  27746204336, 27782243643, 27817681611, 27852517721, 27886751430, 27920382171, 27953409348, 27985832340, 28017650496, 28048863135,
  28079469544, 28109468978, 28138860657, 28167643763, 28195817441, 28223380792, 28250332876, 28276672705, 28302399242, 28327511396,
  28352008019, 28375887900, 28399149760, 28421792245, 28443813917, 28465213244, 28485988587, 28506138177, 28525663415, 28544565685,
  28562846352, 28580507123, 28597549854, 28613975838, 28629786351, 28644982625, 28659565899, 28673537394, 28686898313, 28699649841,
  28711793118, 28723329294, 28734259498, 28744584843, 28754306423, 28763425287, 28771942440, 28779858921, 28787175806, 28793894043,
  28800014535, 28805538277, 28810466216, 28814799311, 28818538640, 28821685066, 28824239405, 28826202484, 28827575168, 28828358245,
  28828552485, 28828158638, 28827177436, 28825609592, 28823455829, 28820716851, 28817393314, 28813485853, 28808995115, 28803921727,
  28798266360, 28792029602, 28785211926, 28777813849, 28769835868, 28761279008, 28752143268, 28742429118, 28732137005, 28721267358,
  28709820584, 28697797070, 28685197181, 28672021263, 28658269604, 28643942507, 28629040252, 28613563099, 28597511286, 28580885028,
  28563684482, 28545909819, 28527561189, 28508638717, 28489142506, 28469072598, 28448429050, 28427211895, 28405421142, 28383056776,
  28360118758, 28336607024, 28312521486, 28287861989, 28262628394, 28236820536, 28210438224, 28183481241, 28155949343, 28127842772,
  28099162168, 28069907108, 28040077228, 28009672045, 27978691049, 27947133789, 27914999694, 27882288162, 27848999115, 27815131885,
  27780685771, 27745660039, 27710053922, 27673866620, 27637097297, 27599745183, 27561809370, 27523288916, 27484182839, 27444490226,
  27404210019, 27363341120, 27321882500, 27279832980, 27237191673, 27193957425, 27150128922, 27105704806, 27060683673, 27015064070,
  26968844619, 26922023768, 26874599915, 26826571405, 26777936528, 26728693652, 26678840955, 26628376555, 26577298511, 26525605020,
  26473294119, 26420363473, 26366810999, 26312634471, 26257831459, 26202399697, 26146336582, 26089639732, 26032306344, 25974333756,
  25915719152, 25856459611, 25796552136, 25735993605, 25674780765, 25612910272, 25550378662, 25487182349, 25423317628, 25358780627,
  25293567472, 25227673988, 25161095839, 25093828516, 25025867328, 24957207388, 24887843603, 24817770656, 24746982995, 24675474810,
  24603240082, 24530272407, 24456565055, 24382110944, 24306902601, 24230932123, 24154191136, 24076670736, 23998361451, 23919253095,
  23839334715, 23758594468, 23677019466, 23594595588, 23511307192, 23427136769, 23342064409, 23256066159, 23169681839, 23082909718,
  22995748056, 22908256692, 22820462872, 22732272175, 22643682798, 22554688652, 22465292162, 22375491469, 22285284693, 22194669933,
  22103640882, 22012199991, 21920345299, 21828074825, 21735386567, 21642273979, 21548730432, 21454762968, 21360378714, 21265557059,
  21170291144, 21074597516, 20978469284, 20881908987, 20784938315, 20687521492, 20589651373, 20491330451, 20392566153, 20293346274,
  20193668385, 20093530016, 19992928690, 19891861887, 19790332162, 19688336966, 19585868545, 19482924243, 19379506647, 19275613070,
  19171251431, 19066408349, 18961064836, 18855228832, 18748897452, 18642161390, 18534846342, 18427032591, 18318717123, 18209896881,
  18100568767, 17990729641, 17880376317, 17769505565, 17658108208, 17546186829, 17433738057, 17320758471, 17207244601, 17093192923,
  16978593672, 16863449416, 16747756470, 16631511105, 16514709508, 16397341354, 16279409198, 16160909071, 16041836914, 15922188614,
  15801959991, 15681146797, 15559744712, 15437742417, 15315142380, 15191940058, 15068130827, 14943709982, 14818672736, 14693101991,
  14567066118, 14440383774, 14313064565, 14185088207, 14056449193, 13927157304, 13797191446, 13666545819, 13535309533, 13403381388,
  13270755198, 13137424678, 13003383384, 12868624753, 12733142100, 12596945714, 12460011425, 12322332103, 12183900423, 12044726930,
  11904785936, 11764069641, 11622588744, 11480316297, 11337301482, 11193497430, 11048875874, 10903427798, 10757143912, 10610014707,
  10462051281, 10313222710, 10163518699, 10012928693, 9861441798, 9709069310, 9555777199, 9401553593, 9246386287, 9090297005,
  8933256578, 8775199605, 8616166614, 8456131111, 8295055961, 8132966999, 7969804042, 7805602489, 7640287918, 7473881503,
  7306354423, 7137685825, 6967859767, 6796851941, 6624636833, 6451195509, 6276504293, 6100538642, 5923274785, 5744680363,
  5564751286, 5383432166, 5200691113, 5016494503, 4830806530, 4643588922, 4454801814, 4264401558, 4072342626, 3878575566,
  3683058806, 3485720342, 3286498218, 3085325226, 2882127640, 2676824534, 2469327207, 2259536773, 2047347280, 1832627156,
  1615234840, 1395007461, 1171754411, 945251736, 715225627, 481340725, 243169401, 0]

private def c172_m0 : List Nat :=
[0, 183655140, 366718244, 549189325, 731068395, 912355468, 1093050557, 1273153678, 1452664845, 1631584075,
  1809911384, 1987646789, 2164790307, 2341341956, 2517301756, 2692669725, 2867445883, 3041630250, 3215222846, 3388223693,
  3560632813, 3732450227, 3903675958, 4074310029, 4244352462, 4413803282, 4582662512, 4750930177, 4918606300, 5085690907,
  5252184022, 5418085671, 5583395878, 5748114669, 5912242069, 6075778104, 6238722798, 6401076178, 6562838268, 6724009094,
  6884588681, 7044577053, 7203974236, 7362780253, 7520995129, 7678618888, 7835651552, 7992093145, 8147943689, 8303203206,
  8457871718, 8611949245, 8765435807, 8918331423, 9070636112, 9222349891, 9373472777, 9524004786, 9673945932, 9823296229,
  9972055689, 10120224324, 10267802143, 10414789155, 10561185368, 10706990786, 10852205414, 10996829255, 11140862309, 11284304574,
  11427156048, 11569416726, 11711086600, 11852165662, 11992653899, 12132551298, 12271857843, 12410573514, 12548698290, 12686232146,
  12823175055, 12959526987, 13095287908, 13230457781, 13365036566, 13499024219, 13632420692, 13765225934, 13897439890, 14029062499,
  14160093697, 14290533415, 14420381580, 14549638113, 14678302929, 14806375939, 14933857048, 15060746154, 15187043149, 15312747917,
  15437860337, 15562380279, 15686307606, 15809642170, 15932383816, 16054532396, 16176087772, 16297049814, 16417418401, 16537193422,
  16656374776, 16774962371, 16892956123, 17010355955, 17127161796, 17243373584, 17358991264, 17474014787, 17588444111, 17702279201,
  17815520028, 17928166569, 18040218809, 18151676737, 18262540348, 18372809644, 18482484632, 18591565324, 18700051738, 18807943896,
  18915241827, 19021945563, 19128055143, 19233570611, 19338492014, 19442819405, 19546552840, 19649692379, 19752238087, 19854190031,
  19955548284, 20056312921, 20156484021, 20256061666, 20355045941, 20453436935, 20551234739, 20648439447, 20745051157, 20841069969,
  20936495984, 21031329307, 21125570045, 21219218308, 21312274208, 21404737857, 21496609368, 21587888858, 21678576444, 21768672245,
  21858176381, 21947088973, 22035410143, 22123140014, 22210278709, 22296826352, 22382783068, 22468148981, 22552924217, 22637108900,
  22720703156, 22803707109, 22886120884, 22967944605, 23049178396, 23129822378, 23209876674, 23289341405, 23368216690, 23446502648,
  23524199396, 23601307049, 23677825722, 23753755526, 23829096572, 23903848968, 23978012819, 24051588233, 24124575318, 24196974181,
  24268784925, 24340007651, 24410642454, 24480689427, 24550148659, 24619020235, 24687304238, 24755000748, 24822109839, 24888631580,
  24954566037, 25019913268, 25084673329, 25148846268, 25212432129, 25275430950, 25337842763, 25399667594, 25460905462, 25521556381,
  25581620358, 25641097393, 25699987481, 25758290609, 25816006758, 25873135901, 25929678002, 25985633017, 26041000894, 26095781572,
  26149974982, 26203581045, 26256599673, 26309030768, 26360874222, 26412129918, 26462797727, 26512877510, 26562369118, 26611272390,
  26659587152, 26707313219, 26754450393, 26800998464, 26846957208, 26892326388, 26937105752, 26981295034, 27024893954, 27067902216,
  27110319508, 27152145501, 27193379851, 27234022195, 27274072153, 27313529325, 27352393293, 27390663619, 27428339843, 27465421486,
  27501908046, 27537798996, 27573093787, 27607791843, 27641892564, 27675395320, 27708299455, 27740604281, 27772309080, 27803413101,
  27833915559, 27863815631, 27893112457, 27921805135, 27949892720, 27977374221, 28004248599, 28030514760, 28056171554, 28081217770,
  28105652127, 28129473272, 28152679768, 28175270086, 28197242590, 28218595515, 28239330228, 28259448079, 28278950400, 28297838504,
  28316114046, 28333778829, 28350834096, 28367281073, 28383120943, 28398354897, 28412984107, 28427009729, 28440432900, 28453254713,
  28465476271, 28477098658, 28488122939, 28498550164, 28508381336, 28517617415, 28526259397, 28534308312, 28541765065, 28548630516,
  28554905617, 28560591273, 28565688398, 28570198029, 28574120988, 28577458049, 28580209999, 28582377661, 28583961784, 28584963097,
  28585382312, 28585220121, 28584477198, 28583154229, 28581251879, 28578770765, 28575711486, 28572074652, 28567860853, 28563070722,
  28557704811, 28551763558, 28545247444, 28538156932, 28530493008, 28522255641, 28513445264, 28504062292, 28494107120, 28483580121,
  28472481649, 28460812037, 28448571597, 28435760586, 28422379275, 28408427914, 28393906730, 28378815931, 28363155701, 28346926167,
  28330127470, 28312759730, 28294823043, 28276317483, 28257243064, 28237599813, 28217387736, 28196606814, 28175257005, 28153338242,
  28130850435, 28107793468, 28084167160, 28059971347, 28035205837, 28009870415, 27983964838, 27957488837, 27930442627, 27902826819,
  27874640965, 27845884678, 27816557453, 27786658757, 27756188117, 27725144939, 27693528600, 27661338998, 27628575444, 27595237216,
  27561323561, 27526833692, 27491766788, 27456121994, 27419898521, 27383095443, 27345711798, 27307746588, 27269198881, 27230067601,
  27190351633, 27150049932, 27109161301, 27067684836, 27025619366, 26982963563, 26939716053, 26895875418, 26851440191, 26806408979,
  26760780217, 26714552289, 26667723528, 26620292213, 26572256697, 26523615148, 26474365672, 26424506318, 26374035271, 26322950558,
  26271249836, 26218931013, 26165991853, 26112429918, 26058242935, 26003428294, 25947983606, 25891906062, 25835192994, 25777841582,
  25719848900, 25661211947, 25601927598, 25541992598, 25481403601, 25420157142, 25358249634, 25295677372, 25232436486, 25168523103,
  25103933052, 25038661999, 24972705442, 24906058695, 24838716878, 24770674906, 24701927472, 24632469034, 24562293794, 24491395748,
  24419768506, 24347405356, 24274299235, 24200442691, 24125827846, 24050446352, 23974289333, 23897347351, 23819610256, 23741067135,
  23661706192, 23581514590, 23500478265, 23418581643, 23335807292, 23252135393, 23167542106, 23082564454, 22997200733, 22911449211,
  22825308148, 22738837383, 22652064161, 22564894062, 22477325283, 22389351735, 22300975844, 22212195750, 22123009572, 22033415411,
  21943406958, 21852986665, 21762152572, 21670902696, 21579235036, 21487143047, 21394620098, 21301673233, 21208309578, 21114508521,
  21020263204, 20925590175, 20830482541, 20734942842, 20638992768, 20542596543, 20445747023, 20348446699, 20250703000, 20152503720,
  20053846429, 19954728658, 19855147930, 19755101726, 19654592599, 19553618001, 19452170178, 19350246474, 19247849477, 19144976498,
  19041635458, 18937812974, 18833490060, 18728674654, 18623363873, 18517648409, 18411353959, 18304560806, 18197265936, 18089466292,
  17981158777, 17872340249, 17763007523, 17653157370, 17542780611, 17431879830, 17320451656, 17208492668, 17095999396, 16982968316,
  16869389663, 16755266005, 16640593657, 16525368890, 16409587892, 16293240336, 16176328778, 16058849249, 15940797690, 15822169988,
  15702961963, 15583169368, 15462787882, 15341806185, 15220226746, 15098045022, 14975256389, 14851856142, 14727839495, 14603289348,
  14478274074, 14352612328, 14226313717, 14099357957, 13971739541, 13843468250, 13714522990, 13584897961, 13454682273, 13323774727,
  13192169135, 13059859214, 12926838519, 12793100487, 12658638432, 12523462645, 12387548954, 12250890230, 12113479148, 11975326254,
  11836405858, 11696710161, 11556249862, 11414998013, 11273003797, 11130220343, 10986619386, 10842191908, 10696928620, 10550820014,
  10403877187, 10256069214, 10107385801, 9957816394, 9807350097, 9655998207, 9503726694, 9350523686, 9196376978, 9041308294,
  8885288465, 8728252090, 8570239697, 8411224792, 8251170240, 8090101876, 7927959517, 7764778562, 7600484589, 7435098772,
  7268592290, 7100944290, 6932138830, 6762151602, 6590957093, 6418536367, 6244865749, 6069920696, 5893677438, 5716103614,
  5537195135, 5356896613, 5175176158, 4992000146, 4807332771, 4621135761, 4433369251, 4243989593, 4052951259, 3860204797,
  3665708635, 3469390770, 3271189244, 3071036851, 2868859863, 2664577356, 2458100627, 2249330791, 2038161896, 1824462371,
  1608090653, 1388883872, 1166651420, 941169343, 712163833, 479299529, 242148803, 0]

private def c172_out : List Nat :=
[0, 183648434, 366704853, 549169269, 731041696, 912322147, 1093010636, 1273107177, 1452611787, 1631524481,
  1809845275, 1987574187, 2164711235, 2341256436, 2517209810, 2692571375, 2867341152, 3041519160, 3215105420, 3388099954,
  3560502783, 3732313930, 3903533417, 4074161267, 4244197503, 4413642149, 4582495228, 4750756765, 4918426785, 5085505312,
  5251992371, 5417887988, 5583192187, 5747904994, 5912026435, 6075556535, 6238495319, 6400842813, 6562599042, 6723764031,
  6884337806, 7044320391, 7203711812, 7362512092, 7520721256, 7678339328, 7835366331, 7991802288, 8147647222, 8302901154,
  8457564106, 8611636099, 8765117153, 8918007287, 9070306520, 9222014869, 9373132351, 9523658981, 9673594775, 9822939746,
  9971693907, 10119857269, 10267429842, 10414411634, 10560802653, 10706602905, 10851812393, 10996431120, 11140459087, 11283896293,
  11426742734, 11568998406, 11710663302, 11851737412, 11992220725, 12132113227, 12271414902, 12410125730, 12548245691, 12685774759,
  12822712908, 12959060107, 13094816323, 13229981519, 13364555654, 13498538685, 13631930564, 13764731240, 13896940657, 14028558755,
  14159585471, 14290020735, 14419864474, 14549116608, 14677777054, 14805845722, 14933322517, 15060207337, 15186500074, 15312200613,
  15437308833, 15561824603, 15685747786, 15809078235, 15931815794, 16053960316, 16175511663, 16296469704, 16416834319, 16536605396,
  16655782835, 16774366544, 16892356438, 17009752440, 17126554481, 17242762498, 17358376435, 17473396244, 17587821883, 17701653316,
  17814890515, 17927533458, 18039582128, 18151036515, 18261896614, 18372162427, 18481833961, 18590911228, 18699394246, 18807283037,
  18914577629, 19021278055, 19127384355, 19232896571, 19337814751, 19442138948, 19545869218, 19649005621, 19751548221, 19853497087,
  19954852291, 20055613908, 20155782016, 20255356698, 20354338039, 20452726128, 20550521056, 20647722917, 20744331808, 20840347830,
  20935771084, 21030601675, 21124839709, 21218485298, 21311538552, 21403999583, 21495868506, 21587145436, 21677830491, 21767923789,
  21857425451, 21946335597, 22034654350, 22122381832, 22209518166, 22296063477, 22382017889, 22467381527, 22552154516, 22636336981,
  22719929047, 22802930839, 22885342481, 22967164097, 23048395810, 23129037743, 23209090018, 23288552756, 23367426076, 23445710097,
  23523404936, 23600510709, 23677027529, 23752955508, 23828294757, 23903045383, 23977207493, 24050781193, 24123766592, 24196163797,
  24267972910, 24339194032, 24409827259, 24479872684, 24549330395, 24618200477, 24686483014, 24754178085, 24821285764, 24887806121,
  24953739220, 25019085121, 25083843878, 25148015541, 25211600153, 25274597752, 25337008369, 25398832031, 25460068758, 25520718562,
  25580781451, 25640257424, 25699146477, 25757448597, 25815163764, 25872291951, 25928833122, 25984787234, 26040154234, 26094934062,
  26149126648, 26202731913, 26255749769, 26308180118, 26360022853, 26411277855, 26461944996, 26512024137, 26561515129, 26610417810,
  26658732007, 26706457535, 26753594196, 26800141779, 26846100060, 26891468802, 26936247754, 26980436649, 27024035207, 27067043132,
  27109460112, 27151285819, 27192519908, 27233162016, 27273211762, 27312668747, 27351532553, 27389802741, 27427478853, 27464560408,
  27501046904, 27536937815, 27572232591, 27606930657, 27641031412, 27674534227, 27707438444, 27739743376, 27771448306, 27802552482,
  27833055118, 27862955392, 27892252444, 27920945372, 27949033231, 27976515030, 28003389729, 28029656234, 28055313396, 28080360003,
  28104794775, 28128616358, 28151823315, 28174414117, 28196387128, 28217740583, 28238475849, 28258594276, 28278097195, 28296985920,
  28315262106, 28332927555, 28349983510, 28366431197, 28382271799, 28397506506, 28412136492, 28426162911, 28439586900, 28452409553,
  28464631971, 28476255239, 28487280422, 28497708569, 28507540684, 28516777727, 28525420693, 28533470612, 28540928390, 28547794886,
  28554071051, 28559757791, 28564856021, 28569366776, 28573290878, 28576629102, 28579382233, 28581551096, 28583136438, 28584138990,
  28584559462, 28584398547, 28583656919, 28582335263, 28580434244, 28577954480, 28574896569, 28571261121, 28567048726, 28562260017,
  28556895545, 28550955749, 28544441110, 28537352090, 28529689676, 28521453835, 28512645002, 28503263591, 28493309996, 28482784591,
  28471687730, 28460019746, 28447780950, 28434971600, 28421591966, 28407642298, 28393122824, 28378033750, 28362375261, 28346147484,
  28329350560, 28311984608, 28294049725, 28275545985, 28256473401, 28236832001, 28216621790, 28195842749, 28174494836, 28152577984,
  28130092102, 28107037075, 28083412722, 28059218878, 28034455353, 28009121930, 27983218366, 27956744392, 27929700223, 27902086470,
  27873902686, 27845148482, 27815823354, 27785926769, 27755458254, 27724417215, 27692803028, 27660615592, 27627854217, 27594518182,
  27560606733, 27526119082, 27491054410, 27455411861, 27419190646, 27382389839, 27345008478, 27307045564, 27268500165, 27229371206,
  27189657572, 27149358217, 27108471944, 27066997850, 27024934763, 26982281355, 26939036253, 26895198037, 26850765241, 26805736472,
  26760110165, 26713884704, 26667058421, 26619629595, 26571596581, 26522957544, 26473710593, 26423853775, 26373385275, 26322303120,
  26270604967, 26218288723, 26165352154, 26111792821, 26057608451, 26002796434, 25947354380, 25891279481, 25834569069, 25777220323,
  25719230318, 25660596052, 25601314400, 25541382108, 25480795828, 25419552097, 25357647327, 25295077813, 25231839685, 25167929070,
  25103341797, 25038073532, 24972119772, 24905475832, 24838136832, 24770097687, 24701353089, 24631897496, 24561725111, 24490829929,
  24419205561, 24346845294, 24273742065, 24199888423, 24125276489, 24049897914, 23973743824, 23896804780, 23819070632, 23740530467,
  23661172488, 23580983859, 23499950516, 23418056885, 23335285532, 23251616640, 23167026369, 23082051733, 22996691028, 22910942522,
  22824804475, 22738336726, 22651566520, 22564399437, 22476833674, 22388863142, 22300490267, 22211713189, 22122530027, 22032938882,
  21942933445, 21852516168, 21761685091, 21670438231, 21578773587, 21486684614, 21394164681, 21301220832, 21207860193, 21114062152,
  21019819851, 20925149838, 20830045220, 20734508537, 20638561479, 20542168270, 20445321766, 20348024458, 20250283775, 20152087511,
  20053433236, 19954318481, 19854740769, 19754697581, 19654191470, 19553219888, 19451775081, 19349854393, 19247460412, 19144590449,
  19041252425, 18937432957, 18833113059, 18728300669, 18622992904, 18517280456, 18410989022, 18304198885, 18196907031, 18089110403,
  17980805904, 17871990392, 17762660682, 17652813545, 17542439802, 17431542037, 17320116879, 17208160907, 17095670651, 16982642587,
  16869066950, 16754946308, 16640276976, 16525055225, 16409277243, 16292932703, 16176024161, 16058547648, 15940499105, 15821874419,
  15702669410, 15582879831, 15462501361, 15341522680, 15219946257, 15097767549, 14974981932, 14851584701, 14727571070, 14603023939,
  14478011681, 14352352951, 14226057356, 14099104612, 13971489212, 13843220937, 13714278693, 13584656680, 13454444008, 13323539478,
  13191936902, 13059629997, 12926612318, 12792877302, 12658418263, 12523245492, 12387334817, 12250679109, 12113271043, 11975121165,
  11836203785, 11696511105, 11556053822, 11414804989, 11272813789, 11130033351, 10986435410, 10842010948, 10696750676, 10550645086,
  10403705275, 10255900318, 10107219921, 9957653530, 9807190249, 9655841375, 9503572878, 9350372886, 9196229194, 9041163526,
  8885146713, 8728113354, 8570103977, 8411092088, 8251040552, 8089975204, 7927835861, 7764657922, 7600366965, 7434984164,
  7268480698, 7100835714, 6932033270, 6762049058, 6590857565, 6418439855, 6244772253, 6069830216, 5893589974, 5716019166,
  5537113703, 5356818197, 5175100758, 4991927762, 4807263403, 4621069409, 4433305915, 4243929273, 4052893955, 3860150509,
  3665657363, 3469342514, 3271144004, 3070994627, 2868820655, 2664541164, 2458067451, 2249300631, 2038134752, 1824438243,
  1608069541, 1388865776, 1166636340, 941157279, 712154785, 479293497, 242145787, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 617 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 487 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 103362669 104163930 1000000 tailC_130_1024 487 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 338849633027 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    338849633027 * 801261 ^ 120 ≤ 1 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 617, (runPrimalTours 617 130 1024 120 (gsInitList180 617)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 617) (b := 130) (epsP := 1024) (s_sub_b := 487) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 103362669) (bp := 104163930) (p := 801261) (q := 1000000)
    (D := 1000000000) (A := 338849633027) (B := 1) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 617 170 44000 8 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 447) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 617 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 446) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 617 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 445) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 617 172 44000 4 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 445) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 617 172 44000 18 c171_out = c172_out := by
  have ha0 : runPrimalTours 617 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 617 172 44000 18 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 617 172 44000 t c171_out) (show (18 : Nat) = 14 + 4 from rfl)).trans
      ((runPrimalTours_add 617 172 44000 14 4 c171_out).trans
        ((congrArg (runPrimalTours 617 172 44000 4) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 617 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 617 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 183647218 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 617 W14_D_FIN W14_EPS_172 (runCone 617 w14OuterCone c172_out) = 183647218 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 183647218 D24 (2382062 * 2382062) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 617 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 617 617 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 617 617 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 617, (gsSchedUQ24_180 617 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 617 w14OuterStages = (runPrimalTours 617 172 W14_EPS_172 18 (runPrimalTours 617 171 W14_EPS_172 3 (runPrimalTours 617 170 W14_EPS_172 8 (runPrimalTours 617 130 W14_EPS_PRE 120 (gsInitList180 617))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 617 w14OuterStages = (runPrimalTours 617 172 44000 18 (runPrimalTours 617 171 44000 3 (runPrimalTours 617 170 44000 8 (runPrimalTours 617 130 1024 120 (gsInitList180 617))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 617, (runPrimalTours 617 170 44000 8 (runPrimalTours 617 130 1024 120 (gsInitList180 617))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 8 h_stage0_le r hr
  have h2 : ∀ r ≤ 617, (runPrimalTours 617 171 44000 3 (runPrimalTours 617 170 44000 8 (runPrimalTours 617 130 1024 120 (gsInitList180 617)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 18 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 617 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 617) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 617) (le_refl 617)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 617) (le_refl 617)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 183647218 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 617 W14_D_FIN W14_EPS_172
            (runCone 617 w14OuterCone (gsSchedUQ24_180 617 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 617 W14_D_FIN W14_EPS_172 (runCone 617 w14OuterCone c172_out) := hmono_n
      _ = 183647218 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((183647218 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2382062 * 2382062 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
