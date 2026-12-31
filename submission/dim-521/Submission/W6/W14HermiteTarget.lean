import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 521` Hermite Multiplier (`gamma = 1030938 / 10000 = 103.093800`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 170x6 -> 171x2 -> 172x23` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `155546238` (`gamma_exact = 103.093787 <= 103.093800`).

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
def W14_GAMMA_NUM : Nat := 1030938
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 170 6 W14_EPS_172
  , .primal 171 2 W14_EPS_172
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
[0, 1313461760, 2621871744, 3925229952, 5223536384, 6516791040, 7804993920, 9088145024, 10366244352, 11639291904,
  12907287680, 14170231680, 15428123904, 16680964352, 17928753024, 19171489920, 20409175040, 21641808384, 22869389952, 24091919744,
  25309397760, 26521824000, 27729198464, 28931521152, 30128792064, 31321011200, 32508178560, 33690294144, 34867357952, 36039369984,
  37206330240, 38368238720, 39525095424, 40676900352, 41823653504, 42965354880, 44102004480, 45233602304, 46360148352, 47481642624,
  48598085120, 49709475840, 50815814784, 51917101952, 53013337344, 54104520960, 55190652800, 56271732864, 57347761152, 58418737664,
  59484662400, 60545535360, 61601356544, 62652125952, 63697843584, 64738509440, 65774123520, 66804685824, 67830196352, 68850655104,
  69866062080, 70876417280, 71881720704, 72881972352, 73877172224, 74867320320, 75852416640, 76832461184, 77807453952, 78777394944,
  79742284160, 80702121600, 81656907264, 82606641152, 83551323264, 84490953600, 85425532160, 86355058944, 87279533952, 88198957184,
  89113328640, 90022648320, 90926916224, 91826132352, 92720296704, 93609409280, 94493470080, 95372479104, 96246436352, 97115341824,
  97979195520, 98837997440, 99691747584, 100540445952, 101384092544, 102222687360, 103056230400, 103884721664, 104708161152, 105526548864,
  106339884800, 107148168960, 107951401344, 108749581952, 109542710784, 110330787840, 111113813120, 111891786624, 112664708352, 113432578304,
  114195396480, 114953162880, 115705877504, 116453540352, 117196151424, 117933710720, 118666218240, 119393673984, 120116077952, 120833430144,
  121545730560, 122252979200, 122955176064, 123652321152, 124344414464, 125031456000, 125713445760, 126390383744, 127062269952, 127729104384,
  128390887040, 129047617920, 129699297024, 130345924352, 130987499904, 131624023680, 132255495680, 132881915904, 133503284352, 134119601024,
  134730865920, 135337079040, 135938240384, 136534349952, 137125407744, 137711413760, 138292368000, 138868270464, 139439121152, 140004920064,
  140565667200, 141121362560, 141672006144, 142217597952, 142758137984, 143293626240, 143824062720, 144349447424, 144869780352, 145385061504,
  145895290880, 146400468480, 146900594304, 147395668352, 147885690624, 148370661120, 148850579840, 149325446784, 149795261952, 150260025344,
  150719736960, 151174396800, 151624004864, 152068561152, 152508065664, 152942518400, 153371919360, 153796268544, 154215565952, 154629811584,
  155039005440, 155443147520, 155842237824, 156236276352, 156625263104, 157009198080, 157388081280, 157761912704, 158130692352, 158494420224,
  158853096320, 159206720640, 159555293184, 159898813952, 160237282944, 160570700160, 160899065600, 161222379264, 161540641152, 161853851264,
  162162009600, 162465116160, 162763170944, 163056173952, 163344125184, 163627024640, 163904872320, 164177668224, 164445412352, 164708104704,
  164965745280, 165218334080, 165465871104, 165708356352, 165945789824, 166178171520, 166405501440, 166627779584, 166845005952, 167057180544,
  167264303360, 167466374400, 167663393664, 167855361152, 168042276864, 168224140800, 168400952960, 168572713344, 168739421952, 168901078784,
  169057683840, 169209237120, 169355738624, 169497188352, 169633586304, 169764932480, 169891226880, 170012469504, 170128660352, 170239799424,
  170345886720, 170446922240, 170542905984, 170633837952, 170719718144, 170800546560, 170876323200, 170947048064, 171012721152, 171073342464,
  171128912000, 171179429760, 171224895744, 171265309952, 171300672384, 171330983040, 171356241920, 171376449024, 171391604352, 171401707904,
  171406759680, 171406759680, 171401707904, 171391604352, 171376449024, 171356241920, 171330983040, 171300672384, 171265309952, 171224895744,
  171179429760, 171128912000, 171073342464, 171012721152, 170947048064, 170876323200, 170800546560, 170719718144, 170633837952, 170542905984,
  170446922240, 170345886720, 170239799424, 170128660352, 170012469504, 169891226880, 169764932480, 169633586304, 169497188352, 169355738624,
  169209237120, 169057683840, 168901078784, 168739421952, 168572713344, 168400952960, 168224140800, 168042276864, 167855361152, 167663393664,
  167466374400, 167264303360, 167057180544, 166845005952, 166627779584, 166405501440, 166178171520, 165945789824, 165708356352, 165465871104,
  165218334080, 164965745280, 164708104704, 164445412352, 164177668224, 163904872320, 163627024640, 163344125184, 163056173952, 162763170944,
  162465116160, 162162009600, 161853851264, 161540641152, 161222379264, 160899065600, 160570700160, 160237282944, 159898813952, 159555293184,
  159206720640, 158853096320, 158494420224, 158130692352, 157761912704, 157388081280, 157009198080, 156625263104, 156236276352, 155842237824,
  155443147520, 155039005440, 154629811584, 154215565952, 153796268544, 153371919360, 152942518400, 152508065664, 152068561152, 151624004864,
  151174396800, 150719736960, 150260025344, 149795261952, 149325446784, 148850579840, 148370661120, 147885690624, 147395668352, 146900594304,
  146400468480, 145895290880, 145385061504, 144869780352, 144349447424, 143824062720, 143293626240, 142758137984, 142217597952, 141672006144,
  141121362560, 140565667200, 140004920064, 139439121152, 138868270464, 138292368000, 137711413760, 137125407744, 136534349952, 135938240384,
  135337079040, 134730865920, 134119601024, 133503284352, 132881915904, 132255495680, 131624023680, 130987499904, 130345924352, 129699297024,
  129047617920, 128390887040, 127729104384, 127062269952, 126390383744, 125713445760, 125031456000, 124344414464, 123652321152, 122955176064,
  122252979200, 121545730560, 120833430144, 120116077952, 119393673984, 118666218240, 117933710720, 117196151424, 116453540352, 115705877504,
  114953162880, 114195396480, 113432578304, 112664708352, 111891786624, 111113813120, 110330787840, 109542710784, 108749581952, 107951401344,
  107148168960, 106339884800, 105526548864, 104708161152, 103884721664, 103056230400, 102222687360, 101384092544, 100540445952, 99691747584,
  98837997440, 97979195520, 97115341824, 96246436352, 95372479104, 94493470080, 93609409280, 92720296704, 91826132352, 90926916224,
  90022648320, 89113328640, 88198957184, 87279533952, 86355058944, 85425532160, 84490953600, 83551323264, 82606641152, 81656907264,
  80702121600, 79742284160, 78777394944, 77807453952, 76832461184, 75852416640, 74867320320, 73877172224, 72881972352, 71881720704,
  70876417280, 69866062080, 68850655104, 67830196352, 66804685824, 65774123520, 64738509440, 63697843584, 62652125952, 61601356544,
  60545535360, 59484662400, 58418737664, 57347761152, 56271732864, 55190652800, 54104520960, 53013337344, 51917101952, 50815814784,
  49709475840, 48598085120, 47481642624, 46360148352, 45233602304, 44102004480, 42965354880, 41823653504, 40676900352, 39525095424,
  38368238720, 37206330240, 36039369984, 34867357952, 33690294144, 32508178560, 31321011200, 30128792064, 28931521152, 27729198464,
  26521824000, 25309397760, 24091919744, 22869389952, 21641808384, 20409175040, 19171489920, 17928753024, 16680964352, 15428123904,
  14170231680, 12907287680, 11639291904, 10366244352, 9088145024, 7804993920, 6516791040, 5223536384, 3925229952, 2621871744,
  1313461760, 0]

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
[0, 188170076, 375620843, 562352292, 748364412, 933657192, 1118230618, 1302084674, 1485219345, 1667634613,
  1849330459, 2030306864, 2210563807, 2390101268, 2568919225, 2747017656, 2924396539, 3101055852, 3276995572, 3452215677,
  3626716144, 3800496952, 3973558078, 4145899501, 4317521199, 4488423152, 4658605340, 4828067744, 4996810345, 5164833126,
  5332136069, 5498719158, 5664582379, 5829725717, 5994149159, 6157852694, 6320836310, 6483099999, 6644643752, 6805467562,
  6965571423, 7124955331, 7283619282, 7441563276, 7598787311, 7755291389, 7911075513, 8066139686, 8220483914, 8374108204,
  8527012565, 8679197007, 8830661542, 8981406183, 9131430944, 9280735842, 9429320894, 9577186120, 9724331540, 9870757175,
  10016463050, 10161449188, 10305715616, 10449262360, 10592089449, 10734196912, 10875584780, 11016253084, 11156201857, 11295431133,
  11433940946, 11571731331, 11708802325, 11845153964, 11980786286, 12115699328, 12249893130, 12383367730, 12516123168, 12648159484,
  12779476717, 12910074907, 13039954094, 13169114318, 13297555619, 13425278036, 13552281607, 13678566372, 13804132368, 13928979632,
  14053108200, 14176518108, 14299209390, 14421182078, 14542436204, 14662971798, 14782788889, 14901887503, 15020267664, 15137929395,
  15254872716, 15371097645, 15486604197, 15601392384, 15715462215, 15828813696, 15941446830, 16053361616, 16164558049, 16275036120,
  16384795815, 16493837117, 16602160003, 16709764445, 16816650411, 16922817861, 17028266751, 17132997029, 17237008638, 17340301513,
  17442875582, 17544730765, 17645866974, 17746284111, 17845982070, 17944960736, 18043219982, 18140759671, 18237579653, 18333679768,
  18429059841, 18523719683, 18617659090, 18710877842, 18803375701, 18895152446, 18986207875, 19076541804, 19166154065, 19255044504,
  19343212986, 19430659394, 19517383623, 19603385582, 19688665195, 19773222399, 19857057147, 19940169403, 20022559144, 20104226361,
  20185171056, 20265393243, 20344892946, 20423670202, 20501725057, 20579057568, 20655667802, 20731555834, 20806721749, 20881165641,
  20954887612, 21027887772, 21100166239, 21171723137, 21242558598, 21312672760, 21382065768, 21450737772, 21518688929, 21585919399,
  21652429348, 21718218946, 21783288367, 21847637790, 21911267395, 21974177373, 22036367925, 22097839255, 22158591568, 22218625069,
  22277939964, 22336536459, 22394414760, 22451575073, 22508017607, 22563742569, 22618750166, 22673040602, 22726614077, 22779470789,
  22831610932, 22883034698, 22933742274, 22983733844, 23033009585, 23081569671, 23129414270, 23176543543, 23222957648, 23268656734,
  23313640947, 23357910426, 23401465302, 23444305698, 23486431727, 23527843494, 23568541093, 23608524610, 23647794119, 23686349683,
  23724191353, 23761319169, 23797733159, 23833433337, 23868419704, 23902692248, 23936250943, 23969095747, 24001226601, 24032643432,
  24063346148, 24093334640, 24122608781, 24151168425, 24179013407, 24206143540, 24232558617, 24258258409, 24283242664, 24307511107,
  24331063438, 24353899331, 24376018435, 24397420369, 24418104725, 24438071066, 24457318923, 24475847797, 24493657153, 24510746422,
  24527114998, 24542762236, 24557687452, 24571889918, 24585368864, 24598123472, 24610152878, 24621456164, 24632032359, 24641880435,
  24650999302, 24659387807, 24667044727, 24673968767, 24680158552, 24685612622, 24690329427, 24694307315, 24697544525, 24700039176,
  24701789250, 24702792579, 24703046818, 24702549412, 24701302485, 24699308204, 24696568617, 24693085610, 24688861116, 24683897032,
  24678195936, 24671759046, 24664588189, 24656685154, 24648051693, 24638689521, 24628600315, 24617785715, 24606247324, 24593986662,
  24581005257, 24567304599, 24552886140, 24537751295, 24521901441, 24505337869, 24488061879, 24470074735, 24451377660, 24431971840,
  24411858372, 24391038364, 24369512885, 24347282965, 24324349595, 24300713724, 24276376264, 24251338085, 24225599963, 24199162688,
  24172027009, 24144193633, 24115663226, 24086436411, 24056514446, 24025899104, 23994590749, 23962589818, 23929896586, 23896511286,
  23862434223, 23827665538, 23792205326, 23756054367, 23719212657, 23681680144, 23643456729, 23604542262, 23564936546, 23524639334,
  23483650459, 23441969569, 23399596262, 23356530081, 23312770654, 23268317416, 23223169744, 23177327103, 23130788756, 23083554349,
  23035623170, 22986994296, 22937666742, 22887639458, 22836911330, 22785481337, 22733348230, 22680510689, 22626967323, 22572716668,
  22517757359, 22462087780, 22405706235, 22348610949, 22290800326, 22232272559, 22173025353, 22113056741, 22052364567, 21990946408,
  21928800058, 21865922864, 21802312467, 21737965954, 21672880597, 21607053467, 21540481499, 21473161527, 21405090225, 21336264094,
  21266679519, 21196332730, 21125219797, 21053336638, 20980678955, 20907242451, 20833022436, 20758014012, 20682212060, 20605611226,
  20528205903, 20449990222, 20370958023, 20291102844, 20210417894, 20128896115, 20046529951, 19963311428, 19879232117, 19794283090,
  19708454866, 19621737358, 19534119796, 19445590683, 19356137601, 19265747144, 19174404761, 19082094555, 18988799040, 18894498775,
  18799171916, 18702793552, 18605333987, 18507398773, 18408995834, 18310111789, 18210727655, 18110851373, 18010480062, 17909704418,
  17808350141, 17706497516, 17604143532, 17501285135, 17397919231, 17294042681, 17189652304, 17084744873, 16979311213, 16873353912,
  16766869602, 16659854865, 16552306234, 16444220190, 16335586970, 16226409147, 16116683040, 16006404923, 15895570988, 15784170913,
  15672207257, 15559676056, 15446573254, 15332894743, 15218636348, 15103793825, 14988362859, 14872332135, 14755704126, 14638474294,
  14520638020, 14402190605, 14283127266, 14163530910, 14043469916, 13922762944, 13801419607, 13679419626, 13556757501, 13433443019,
  13309455092, 13184787926, 13059530638, 12933582036, 12806935939, 12679586071, 12551525995, 12422749155, 12293248873, 12163035447,
  12032084715, 11900389555, 11767942650, 11634754556, 11500799593, 11366069970, 11230576396, 11094291933, 10957265774, 10819451060,
  10680819535, 10541362194, 10401069760, 10259932736, 10117962231, 9975127335, 9831417767, 9686822985, 9541332110, 9394956452,
  9247661998, 9099436892, 8950268945, 8800179899, 8649140603, 8497085675, 8344055664, 8190024096, 8034953857, 7878870806,
  7721714783, 7563521213, 7404215699, 7243819443, 7082303653, 6919647506, 6755835093, 6590842140, 6424643169, 6257219284,
  6088546850, 5918601367, 5747359111, 5574787772, 5400883312, 5225590401, 5048877210, 4870710181, 4691053580, 4509869212,
  4327117297, 4142754281, 3956734737, 3769009328, 3579536606, 3388244709, 3195071837, 2999950962, 2802808563, 2603563950,
  2402128697, 2198404243, 1992285028, 1783639957, 1572328066, 1358187251, 1141027927, 920627574, 696714531, 468957019,
  236934572, 0]

private def eVec130 : List Nat :=
[0, 8836563, 17644179, 26422600, 35171582, 43890880, 52580254, 61239464, 69868272, 78466443,
  87033742, 95569937, 104074798, 112548098, 120989610, 129399109, 137776375, 146121185, 154433323, 162712571,
  170958715, 179171544, 187350847, 195496416, 203608044, 211685527, 219728664, 227737254, 235711099, 243650003,
  251553772, 259422215, 267255141, 275052363, 282813695, 290538954, 298227958, 305880527, 313496485, 321075655,
  328617865, 336122944, 343590721, 351021031, 358413709, 365768590, 373085516, 380364326, 387604865, 394806977,
  401970509, 409095313, 416181238, 423228139, 430235872, 437204293, 444133263, 451022643, 457872298, 464682092,
  471451895, 478181575, 484871004, 491520058, 498128610, 504696540, 511223728, 517710054, 524155403, 530559661,
  536922715, 543244455, 549524774, 555763564, 561960721, 568116142, 574229728, 580301380, 586331000, 592318494,
  598263769, 604166734, 610027300, 615845380, 621620888, 627353740, 633043855, 638691154, 644295557, 649856989,
  655375375, 660850643, 666282723, 671671544, 677017039, 682319144, 687577795, 692792929, 697964487, 703092409,
  708176639, 713217123, 718213806, 723166637, 728075567, 732940546, 737761528, 742538469, 747271324, 751960052,
  756604614, 761204970, 765761084, 770272920, 774740445, 779163627, 783542435, 787876840, 792166814, 796412333,
  800613371, 804769906, 808881916, 812949381, 816972283, 820950605, 824884331, 828773448, 832617943, 836417805,
  840173023, 843883591, 847549500, 851170745, 854747323, 858279231, 861766471, 865209047, 868606965, 871960234,
  875268865, 878532873, 881752274, 884927086, 888057331, 891143033, 894184216, 897180909, 900133141, 903040946,
  905904358, 908723413, 911498149, 914228608, 916914832, 919556866, 922154755, 924708550, 927218299, 929684056,
  932105873, 934483807, 936817915, 939108256, 941354892, 943557884, 945717297, 947833196, 949905649, 951934725,
  953920494, 955863027, 957762398, 959618683, 961431955, 963202295, 964929779, 966614489, 968256506, 969855912,
  971412792, 972927231, 974399316, 975829133, 977216771, 978562322, 979865875, 981127523, 982347358, 983525476,
  984661972, 985756941, 986810481, 987822690, 988793668, 989723514, 990612329, 991460215, 992267275, 993033613,
  993759333, 994444539, 995089339, 995693838, 996258144, 996782365, 997266611, 997710991, 998115615, 998480594,
  998806039, 999092064, 999338780, 999546302, 999714743, 999844218, 999934842, 999986731, 1000000000, 999974767,
  999911149, 999809263, 999669228, 999491161, 999275183, 999021412, 998729969, 998400973, 998034546, 997630807,
  997189879, 996711884, 996196942, 995645176, 995056710, 994431666, 993770166, 993072336, 992338297, 991568175,
  990762093, 989920176, 989042549, 988129335, 987180661, 986196652, 985177433, 984123129, 983033866, 981909770,
  980750968, 979557584, 978329745, 977067579, 975771210, 974440765, 973076372, 971678157, 970246245, 968780765,
  967281843, 965749606, 964184180, 962585693, 960954399, 959290550, 957594396, 955866187, 954106169, 952314585,
  950491680, 948637694, 946752867, 944837435, 942891633, 940915696, 938909856, 936874342, 934809382, 932715204,
  930592031, 928440087, 926259593, 924050770, 921813834, 919549002, 917256488, 914936506, 912589267, 910214980,
  907813854, 905386095, 902931908, 900451496, 897945061, 895412802, 892854920, 890271610, 887663069, 885029490,
  882371066, 879687989, 876980447, 874248630, 871492723, 868712912, 865909381, 863082313, 860231888, 857358286,
  854461685, 851542263, 848600195, 845635655, 842648816, 839639849, 836608925, 833556213, 830481880, 827386092,
  824269015, 821130812, 817971646, 814791678, 811591068, 808369975, 805128556, 801866968, 798585366, 795283904,
  791962735, 788622010, 785261879, 781882493, 778483998, 775066543, 771630272, 768175332, 764701864, 761210012,
  757699918, 754171720, 750625560, 747061575, 743479901, 739880676, 736264034, 732630109, 728979034, 725310941,
  721625961, 717924224, 714205858, 710470992, 706719753, 702952266, 699168656, 695369048, 691553565, 687722328,
  683875459, 680013078, 676135305, 672242257, 668334053, 664410808, 660472639, 656519661, 652551987, 648569730,
  644573002, 640561916, 636536581, 632497107, 628443602, 624376175, 620294933, 616199982, 612091427, 607969373,
  603833924, 599685183, 595523252, 591348233, 587160226, 582959331, 578745648, 574519275, 570280308, 566028846,
  561764985, 557488819, 553200444, 548912069, 544623694, 540335319, 536046944, 531758569, 527470194, 523181819,
  518893444, 514605069, 510316694, 506028319, 501739944, 497451569, 493163194, 488874819, 484586444, 480298069,
  476009694, 471721319, 467432944, 463144569, 458856194, 454567819, 450279444, 445991069, 441702694, 437414319,
  433125944, 428837569, 424549194, 420260819, 415972444, 411684069, 407395694, 403107319, 398818944, 394530569,
  390242194, 385953819, 381665444, 377377069, 373088694, 368800319, 364511944, 360223569, 355935194, 351646819,
  347358444, 343070069, 338781694, 334493319, 330204944, 325916569, 321628194, 317339819, 313051444, 308763069,
  304474694, 300186319, 295897944, 291609568, 287321192, 283032816, 278744440, 274456064, 270167688, 265879312,
  261590936, 257302560, 253014184, 248725808, 244437432, 240149056, 235860680, 231572304, 227283928, 222995552,
  218707176, 214418800, 210130424, 205842048, 201553672, 197265296, 192976920, 188688544, 184400168, 180111792,
  175823416, 171535040, 167246664, 162958288, 158669912, 154381536, 150093160, 145804784, 141516408, 137228032,
  132939656, 128651280, 124362904, 120074528, 115786152, 111497776, 107209400, 102921024, 98632648, 94344272,
  90055896, 85767520, 81479144, 77190768, 72902392, 68614016, 64325640, 60037264, 55748888, 51460512,
  47172136, 42883760, 38595384, 34307008, 30018632, 25730256, 21441880, 17153504, 12865128, 8576752,
  4288376, 0]

private def u130 : List Nat :=
[0, 188170077, 375620844, 562352293, 748364413, 933657193, 1118230619, 1302084675, 1485219346, 1667634614,
  1849330460, 2030306865, 2210563808, 2390101269, 2568919226, 2747017657, 2924396540, 3101055853, 3276995573, 3452215678,
  3626716145, 3800496953, 3973558079, 4145899502, 4317521200, 4488423153, 4658605341, 4828067745, 4996810346, 5164833127,
  5332136071, 5498719160, 5664582381, 5829725719, 5994149161, 6157852696, 6320836312, 6483100001, 6644643754, 6805467564,
  6965571425, 7124955333, 7283619284, 7441563278, 7598787313, 7755291391, 7911075515, 8066139688, 8220483916, 8374108206,
  8527012567, 8679197009, 8830661544, 8981406185, 9131430946, 9280735844, 9429320896, 9577186122, 9724331542, 9870757177,
  10016463052, 10161449190, 10305715618, 10449262362, 10592089451, 10734196915, 10875584783, 11016253087, 11156201860, 11295431136,
  11433940949, 11571731334, 11708802328, 11845153967, 11980786289, 12115699331, 12249893133, 12383367733, 12516123171, 12648159487,
  12779476720, 12910074910, 13039954097, 13169114321, 13297555622, 13425278039, 13552281610, 13678566375, 13804132371, 13928979635,
  14053108203, 14176518111, 14299209393, 14421182081, 14542436207, 14662971801, 14782788892, 14901887506, 15020267667, 15137929398,
  15254872719, 15371097648, 15486604200, 15601392387, 15715462218, 15828813699, 15941446833, 16053361619, 16164558052, 16275036124,
  16384795819, 16493837121, 16602160007, 16709764449, 16816650415, 16922817865, 17028266755, 17132997033, 17237008642, 17340301517,
  17442875586, 17544730769, 17645866978, 17746284115, 17845982074, 17944960740, 18043219986, 18140759675, 18237579657, 18333679772,
  18429059845, 18523719687, 18617659094, 18710877846, 18803375705, 18895152450, 18986207879, 19076541808, 19166154069, 19255044508,
  19343212990, 19430659398, 19517383627, 19603385586, 19688665199, 19773222403, 19857057151, 19940169407, 20022559148, 20104226365,
  20185171060, 20265393247, 20344892950, 20423670206, 20501725061, 20579057572, 20655667806, 20731555838, 20806721753, 20881165645,
  20954887616, 21027887776, 21100166243, 21171723141, 21242558602, 21312672764, 21382065772, 21450737776, 21518688933, 21585919403,
  21652429352, 21718218950, 21783288371, 21847637794, 21911267399, 21974177377, 22036367929, 22097839259, 22158591572, 22218625073,
  22277939968, 22336536463, 22394414764, 22451575077, 22508017611, 22563742573, 22618750170, 22673040606, 22726614081, 22779470793,
  22831610936, 22883034702, 22933742278, 22983733848, 23033009589, 23081569675, 23129414274, 23176543547, 23222957652, 23268656738,
  23313640951, 23357910430, 23401465306, 23444305702, 23486431731, 23527843498, 23568541097, 23608524614, 23647794123, 23686349687,
  23724191357, 23761319173, 23797733163, 23833433341, 23868419708, 23902692252, 23936250947, 23969095751, 24001226605, 24032643436,
  24063346152, 24093334644, 24122608785, 24151168429, 24179013411, 24206143544, 24232558621, 24258258413, 24283242668, 24307511111,
  24331063442, 24353899335, 24376018439, 24397420373, 24418104729, 24438071070, 24457318927, 24475847801, 24493657157, 24510746426,
  24527115002, 24542762240, 24557687456, 24571889922, 24585368868, 24598123476, 24610152882, 24621456168, 24632032363, 24641880439,
  24650999306, 24659387811, 24667044731, 24673968771, 24680158556, 24685612626, 24690329431, 24694307319, 24697544529, 24700039180,
  24701789254, 24702792583, 24703046822, 24702549416, 24701302489, 24699308208, 24696568621, 24693085614, 24688861120, 24683897036,
  24678195940, 24671759050, 24664588193, 24656685158, 24648051697, 24638689525, 24628600319, 24617785719, 24606247328, 24593986666,
  24581005261, 24567304603, 24552886144, 24537751299, 24521901445, 24505337873, 24488061883, 24470074739, 24451377664, 24431971844,
  24411858376, 24391038368, 24369512889, 24347282969, 24324349599, 24300713728, 24276376268, 24251338089, 24225599967, 24199162692,
  24172027013, 24144193637, 24115663230, 24086436415, 24056514450, 24025899108, 23994590753, 23962589822, 23929896590, 23896511290,
  23862434227, 23827665542, 23792205330, 23756054371, 23719212661, 23681680148, 23643456733, 23604542266, 23564936550, 23524639338,
  23483650463, 23441969573, 23399596266, 23356530085, 23312770658, 23268317420, 23223169748, 23177327107, 23130788760, 23083554353,
  23035623174, 22986994300, 22937666746, 22887639462, 22836911334, 22785481341, 22733348234, 22680510693, 22626967327, 22572716672,
  22517757363, 22462087784, 22405706239, 22348610952, 22290800329, 22232272562, 22173025356, 22113056744, 22052364570, 21990946411,
  21928800061, 21865922867, 21802312470, 21737965957, 21672880600, 21607053470, 21540481502, 21473161530, 21405090228, 21336264097,
  21266679522, 21196332733, 21125219800, 21053336641, 20980678958, 20907242454, 20833022439, 20758014015, 20682212063, 20605611229,
  20528205906, 20449990225, 20370958026, 20291102847, 20210417897, 20128896118, 20046529954, 19963311431, 19879232120, 19794283093,
  19708454869, 19621737361, 19534119799, 19445590686, 19356137604, 19265747147, 19174404764, 19082094558, 18988799043, 18894498778,
  18799171919, 18702793555, 18605333990, 18507398776, 18408995837, 18310111792, 18210727658, 18110851376, 18010480065, 17909704421,
  17808350144, 17706497519, 17604143535, 17501285138, 17397919234, 17294042683, 17189652306, 17084744875, 16979311215, 16873353914,
  16766869604, 16659854867, 16552306236, 16444220192, 16335586972, 16226409149, 16116683042, 16006404925, 15895570990, 15784170915,
  15672207259, 15559676058, 15446573256, 15332894745, 15218636350, 15103793827, 14988362861, 14872332137, 14755704128, 14638474296,
  14520638022, 14402190607, 14283127268, 14163530912, 14043469918, 13922762946, 13801419609, 13679419628, 13556757503, 13433443021,
  13309455094, 13184787928, 13059530640, 12933582038, 12806935941, 12679586073, 12551525997, 12422749157, 12293248875, 12163035449,
  12032084717, 11900389557, 11767942652, 11634754558, 11500799595, 11366069972, 11230576398, 11094291935, 10957265776, 10819451062,
  10680819537, 10541362196, 10401069762, 10259932737, 10117962232, 9975127336, 9831417768, 9686822986, 9541332111, 9394956453,
  9247661999, 9099436893, 8950268946, 8800179900, 8649140604, 8497085676, 8344055665, 8190024097, 8034953858, 7878870807,
  7721714784, 7563521214, 7404215700, 7243819444, 7082303654, 6919647507, 6755835094, 6590842141, 6424643170, 6257219285,
  6088546851, 5918601368, 5747359112, 5574787773, 5400883313, 5225590402, 5048877211, 4870710182, 4691053581, 4509869213,
  4327117298, 4142754282, 3956734738, 3769009329, 3579536607, 3388244710, 3195071838, 2999950963, 2802808564, 2603563951,
  2402128698, 2198404244, 1992285029, 1783639958, 1572328067, 1358187252, 1141027928, 920627575, 696714532, 468957020,
  236934573, 0]

private def c170_out : List Nat :=
[0, 158638688, 316672916, 474102562, 630927501, 787147602, 942762729, 1097772739, 1252177483, 1405976806,
  1559170546, 1711758533, 1863740590, 2015116530, 2165886158, 2316049289, 2465605746, 2614555366, 2762897996, 2910633494,
  3057761726, 3204282567, 3350195900, 3495501616, 3640199616, 3784289808, 3927772107, 4070646437, 4212912729, 4354570922,
  4495620962, 4636062802, 4775896402, 4915121728, 5053738753, 5191747457, 5329147826, 5465939852, 5602123533, 5737698873,
  5872665884, 6007024582, 6140774989, 6273917131, 6406451041, 6538376757, 6669694320, 6800403777, 6930505179, 7059998581,
  7188884043, 7317161630, 7444831409, 7571893451, 7698347833, 7824194633, 7949433935, 8074065825, 8198090392, 8321507728,
  8444317928, 8566521093, 8688117323, 8809106722, 8929489395, 9049265450, 9168434996, 9286998146, 9404955014, 9522305715,
  9639050367, 9755189087, 9870721996, 9985649214, 10099970864, 10213687069, 10326797952, 10439303637, 10551204249, 10662499913,
  10773190754, 10883276897, 10992758468, 11101635591, 11209908390, 11317576990, 11424641514, 11531102084, 11636958822, 11742211849,
  11846861284, 11950907244, 12054349846, 12157189205, 12259425433, 12361058645, 12462088958, 12562516486, 12662341341, 12761563632,
  12860183465, 12958200942, 13055616162, 13152429219, 13248640208, 13344249219, 13439256338, 13533661645, 13627465217, 13720667126,
  13813267437, 13905266213, 13996663510, 14087459378, 14177653862, 14267247002, 14356238831, 14444629376, 14532418657, 14619606689,
  14706193481, 14792179035, 14877563346, 14962346401, 15046528179, 15130108651, 15213087781, 15295465522, 15377241821, 15458416614,
  15538989828, 15618961381, 15698331180, 15777099124, 15855265099, 15932828983, 16009790642, 16086149929, 16161906688, 16237060749,
  16311611929, 16385560034, 16458904855, 16531646171, 16603783746, 16675317329, 16746246655, 16816571443, 16886291397, 16955406203,
  17023915531, 17091819033, 17159116343, 17225807076, 17291890828, 17357367174, 17422235669, 17486495847, 17550147218, 17613189269,
  17675621463, 17737443237, 17798654001, 17859253138, 17919240002, 17978613916, 18037374172, 18095520029, 18153050710, 18209965401,
  18266263249, 18321943359, 18377004793, 18431446565, 18485267640, 18538466929, 18591043283, 18642995492, 18694322277, 18745022282,
  18795094067, 18844536097, 18893346730, 18941524190, 18989069921, 19035985347, 19082272237, 19127932509, 19172967514, 19217378585,
  19261167011, 19304334089, 19346881095, 19388809288, 19430119909, 19470814153, 19510893223, 19550358304, 19589210562, 19627451144,
  19665081152, 19702101643, 19738513708, 19774318475, 19809516943, 19844110066, 19878098888, 19911484407, 19944267631, 19976449688,
  20008031491, 20039013904, 20069397801, 20099184094, 20128373620, 20156967194, 20184965613, 20212369655, 20239180078, 20265397650,
  20291023121, 20316057191, 20340500539, 20364353855, 20387617811, 20410293120, 20432380413, 20453880204, 20474793053, 20495119499,
  20514860610, 20534016424, 20552587450, 20570574176, 20587977071, 20604796581, 20621033132, 20636687129, 20651758954, 20666248935,
  20680157411, 20693484701, 20706231102, 20718396887, 20729982308, 20740987558, 20751412844, 20761258350, 20770524237, 20779210642,
  20787317642, 20794845327, 20801793764, 20808162995, 20813953038, 20819163887, 20823795510, 20827847850, 20831320784, 20834214204,
  20836527976, 20838261940, 20839415909, 20839989668, 20839983492, 20839398057, 20838232967, 20836487886, 20834162360, 20831255905,
  20827768099, 20823698396, 20819046220, 20813811524, 20807993664, 20801591965, 20794605717, 20787034179, 20778876573, 20770132088,
  20760799978, 20750879359, 20740369310, 20729268872, 20717577155, 20705293123, 20692415699, 20678943875, 20664876493, 20650212688,
  20634951326, 20619091114, 20602630712, 20585568734, 20567903747, 20549634390, 20530759130, 20511276381, 20491184505, 20470481809,
  20449166676, 20427237300, 20404691814, 20381528292, 20357744945, 20333339825, 20308310610, 20282655229, 20256371468, 20229456909,
  20201909298, 20173726042, 20144904770, 20115442688, 20085337143, 20054585328, 20023184329, 19991131157, 19958422697, 19925055701,
  19891026830, 19856332626, 19820969505, 19784933766, 19748221538, 19710828950, 19672751827, 19633985831, 19594526453, 19554368999,
  19513508577, 19471940090, 19429658214, 19386657388, 19342931794, 19298475402, 19253281796, 19207344232, 19160655610, 19113208439,
  19064994795, 19016006280, 18966233963, 18915668343, 18864299200, 18812115542, 18759105483, 18705256087, 18650553175, 18594981042,
  18538522102, 18481156358, 18422859743, 18364175327, 18305101370, 18245697711, 18185991596, 18125888604, 18065386931, 18004480490,
  17943171705, 17881458717, 17819339646, 17756812591, 17693871245, 17630518059, 17566751072, 17502568303, 17437967750, 17372942867,
  17307487025, 17241607266, 17175310717, 17108576767, 17041398557, 16973792634, 16905752107, 16837279515, 16768396547, 16699067428,
  16629285014, 16559051797, 16488375204, 16417243030, 16345652845, 16273602181, 16201088560, 16128109462, 16054667442, 15980759950,
  15906379233, 15831522635, 15756192744, 15680386871, 15604112937, 15527357559, 15450101751, 15372353451, 15294109776, 15215461419,
  15136234076, 15056508030, 14976280266, 14895547729, 14814307320, 14732555898, 14650290278, 14567507231, 14484197578, 14400363904,
  14316002837, 14231110956, 14145684791, 14059720818, 13973209271, 13886152720, 13798547479, 13710389819, 13621675927, 13532395478,
  13442551027, 13352138605, 13261154152, 13169593556, 13077452638, 12984727149, 12891412769, 12797498179, 12702985847, 12607871230,
  12512149704, 12415816564, 12318867023, 12221383982, 12123435814, 12024841175, 11925609671, 11825721017, 11725169707, 11623965523,
  11522087369, 11419529446, 11316380864, 11212540424, 11108001938, 11002759123, 10896805534, 10790134608, 10682739660, 10574630979,
  10465784395, 10356192777, 10245848801, 10134763013, 10022909724, 9910281134, 9796887942, 9682703200, 9567776090, 9452059743,
  9335525892, 9218165520, 9099969338, 8980927838, 8861052117, 8740311251, 8618694945, 8496192644, 8372793454, 8248508671,
  8123304265, 7997168364, 7870088762, 7742087184, 7613134461, 7483165192, 7352219905, 7220272107, 7087284661, 6953283404,
  6818208152, 6682094304, 6544867438, 6406548728, 6267109353, 6126528460, 5984790106, 5841869984, 5697742581, 5552388961,
  5405785449, 5257907503, 5108731351, 4958224633, 4806383260, 4653151845, 4498498497, 4342389592, 4184789324, 4025659421,
  3864960017, 3702647465, 3538676237, 3372996882, 3205567827, 3036317068, 2865182649, 2692097362, 2516987481, 2339772080,
  2160362458, 1978659728, 1794557940, 1607925521, 1418620909, 1226481235, 1031315889, 832900919, 630962515, 425165317,
  215081697, 0]

private def c171_out : List Nat :=
[0, 157067584, 313537440, 469409459, 624683525, 779359516, 933437305, 1086916757, 1239797729, 1392080073,
  1543763631, 1694848236, 1845333713, 1995219895, 2144506625, 2293193756, 2441281154, 2588768694, 2735656258, 2881943736,
  3027631027, 3172718037, 3317204680, 3461090878, 3604376560, 3747061663, 3889146129, 4030629910, 4171512962, 4311795249,
  4451476741, 4590557415, 4729037254, 4866916246, 5004194385, 5140871672, 5276948113, 5412423719, 5547298508, 5681572504,
  5815245734, 5948318231, 6080790032, 6212661180, 6343931721, 6474601706, 6604671190, 6734140232, 6863008895, 6991277245,
  7118945353, 7246013293, 7372481142, 7498348981, 7623616894, 7748284968, 7872353292, 7995821959, 8118691064, 8240960707,
  8362630988, 8483702009, 8604173874, 8724046690, 8843320564, 8961995607, 9080071930, 9197549646, 9314428870, 9430709716,
  9546392301, 9661476743, 9775963159, 9889851669, 10003142392, 10115835447, 10227930954, 10339429034, 10450329806, 10560633390,
  10670339906, 10779449472, 10887962208, 10995878231, 11103197658, 11209920605, 11316047187, 11421577518, 11526511709, 11630849872,
  11734592115, 11837738546, 11940289269, 12042244391, 12143604021, 12244368266, 12344537229, 12444111010, 12543089706, 12641473411,
  12739262215, 12836456204, 12933055463, 13029060073, 13124470110, 13219285646, 13313506748, 13407133478, 13500165892, 13592604043,
  13684447977, 13775697734, 13866353350, 13956414854, 14045882269, 14134755612, 14223034894, 14310720118, 14397811283, 14484308381,
  14570211397, 14655520307, 14740235080, 14824355676, 14907882048, 14990814140, 15073151888, 15154895217, 15236044043, 15316598274,
  15396557807, 15475922529, 15554692317, 15632867037, 15710446546, 15787430686, 15863819290, 15939612178, 16014809157, 16089410022,
  16163414554, 16236822522, 16309633679, 16381847765, 16453464504, 16524483605, 16594904762, 16664727653, 16733951937, 16802577256,
  16870603235, 16938029480, 17004855577, 17071081093, 17136705574, 17201728544, 17266149505, 17329967936, 17393183292, 17455795001,
  17517802466, 17579205062, 17640002135, 17700193002, 17759776948, 17818753224, 17877121048, 17934879600, 17992028021, 18048565412,
  18104490829, 18159803282, 18214501732, 18268585086, 18322052194, 18374901843, 18427132751, 18478743563, 18529732839, 18580099045,
  18629840540, 18678955553, 18727445490, 18775311738, 18822555667, 18869178988, 18915183561, 18960570684, 19005341636, 19049497654,
  19093039981, 19135969841, 19178288442, 19219996973, 19261096578, 19301588410, 19341473603, 19380753274, 19419428520, 19457500395,
  19494969906, 19531838098, 19568106049, 19603774712, 19638844993, 19673317890, 19707194356, 19740475351, 19773161958, 19805255044,
  19836755429, 19867663942, 19897981453, 19927708752, 19956846614, 19985395792, 20013357021, 20040731018, 20067518510, 20093720204,
  20119336759, 20144368814, 20168817019, 20192682004, 20215964444, 20238664929, 20260783936, 20282321986, 20303279579, 20323657743,
  20343456481, 20362676265, 20381317546, 20399380756, 20416866305, 20433774583, 20450105958, 20465860779, 20481039337, 20495641938,
  20509668867, 20523120385, 20535996733, 20548298129, 20560024734, 20571176722, 20581754244, 20591757429, 20601186383, 20610041151,
  20618321793, 20626028344, 20633160817, 20639719200, 20645703456, 20651113524, 20655949318, 20660210686, 20663897492, 20667009574,
  20669546744, 20671508787, 20672895462, 20673707013, 20673944084, 20673606254, 20672693160, 20671204324, 20669139237, 20666497451,
  20663278397, 20659481476, 20655106613, 20650153142, 20644620365, 20638507550, 20631813933, 20624538715, 20616681064, 20608240212,
  20599215254, 20589605248, 20579409217, 20568626249, 20557255289, 20545295241, 20532745079, 20519603624, 20505869994, 20491543035,
  20476621437, 20461103844, 20444988854, 20428275016, 20410960954, 20393045119, 20374525911, 20355401676, 20335670708, 20315331377,
  20294381861, 20272820282, 20250644701, 20227853316, 20204444167, 20180414921, 20155763497, 20130487671, 20104585015, 20078053265,
  20050889820, 20023092300, 19994657904, 19965583972, 19935867690, 19905506139, 19874496324, 19842835124, 19810519289, 19777545476,
  19743910224, 19709609948, 19674640946, 19638999346, 19602681278, 19565682568, 19527998881, 19489625711, 19450558368, 19410791967,
  19370321418, 19329141404, 19287246375, 19244630523, 19201287831, 19157211897, 19112395993, 19066833037, 19020515559, 18973435658,
  18925584961, 18876954566, 18827535002, 18777316086, 18726286865, 18674435499, 18621749101, 18568213552, 18513813212, 18458530572,
  18402345725, 18345234719, 18287737643, 18229852766, 18171578348, 18112974228, 18054067652, 17994764199, 17935062066, 17874955164,
  17814445918, 17753532469, 17692212937, 17630485421, 17568343614, 17505789967, 17442822519, 17379439289, 17315638275, 17251412931,
  17186756628, 17121676408, 17056179398, 16990244987, 16923866316, 16857059932, 16789818944, 16722145891, 16654062462, 16585532882,
  16516550007, 16447116329, 16377239275, 16306906640, 16236115994, 16164864869, 16093150787, 16020971228, 15948328747, 15875220794,
  15801639616, 15727582557, 15653052205, 15578045872, 15502571477, 15426615639, 15350159370, 15273210610, 15195766474, 15117917656,
  15039489852, 14960563345, 14881135120, 14801202122, 14720761252, 14639809369, 14558343288, 14476359780, 14393849666, 14310815531,
  14227254003, 14143161661, 14058535035, 13973370601, 13887658593, 13801401581, 13714595879, 13627237758, 13539323405, 13450842495,
  13361797583, 13272184700, 13181999786, 13091238730, 12999897351, 12907971401, 12815456560, 12722341509, 12628628716, 12534313638,
  12439391651, 12343858050, 12247708048, 12151024546, 12053875917, 11956080817, 11857648852, 11758559737, 11658807966, 11558403321,
  11457324706, 11355566322, 11253217279, 11150176378, 11046437431, 10941994155, 10836840105, 10730968718, 10624373309, 10517064167,
  10409017122, 10300225044, 10190680607, 10080394358, 9969340608, 9857511557, 9744917904, 9631532701, 9517405130, 9402488322,
  9286754010, 9170193177, 9052796535, 8934554574, 8815478392, 8695537065, 8574720298, 8453017536, 8330417885, 8206932641,
  8082527774, 7957191412, 7830911349, 7703709310, 7575556127, 7446386397, 7316240649, 7185092390, 7052904483, 6919702765,
  6785427052, 6650112743, 6513685416, 6376166245, 6237526409, 6097745055, 5956806240, 5814685657, 5671357793, 5526803712,
  5380999739, 5233921332, 5085544719, 4935837540, 4784795706, 4632363830, 4478510021, 4323200655, 4166399926, 4008069562,
  3848169697, 3686656684, 3523484995, 3358605179, 3191975663, 3023524443, 2853189563, 2680903815, 2506593473, 2330177611,
  2151567528, 1970664337, 1787362088, 1601529208, 1413024135, 1221684000, 1027318193, 829702762, 628563897, 423566238,
  214282157, 0]

private def c172_m0 : List Nat :=
[0, 155547011, 310501943, 464864681, 618635103, 771813079, 924398472, 1076391135, 1227790912, 1378597656,
  1528811229, 1678431500, 1827458348, 1975891662, 2123731342, 2270977296, 2417629440, 2563687696, 2709151994, 2854022272,
  2998298474, 3141980551, 3285068462, 3427562172, 3569461651, 3710766877, 3851477835, 3991594513, 4131116907, 4270045019,
  4408378855, 4546118428, 4683263756, 4819814861, 4955771771, 5091134519, 5225903144, 5360077689, 5493658202, 5626644735,
  5759037344, 5890836090, 6022041038, 6152652255, 6282669813, 6412093788, 6540924258, 6669161305, 6796805015, 6923855476,
  7050312780, 7176177020, 7301448295, 7426126704, 7550212349, 7673705334, 7796605766, 7918913756, 8040629414, 8161752853,
  8282284187, 8402223532, 8521571005, 8640326725, 8758490812, 8876063387, 8993044572, 9109434489, 9225233262, 9340441015,
  9455057873, 9569083960, 9682519402, 9795364323, 9907618848, 10019283102, 10130357210, 10240841295, 10350735481, 10460039890,
  10568754645, 10676879865, 10784415671, 10891362181, 10997719513, 11103487781, 11208667100, 11313257582, 11417259336, 11520672471,
  11623497093, 11725733308, 11827381225, 11928440951, 12028912589, 12128796239, 12228091997, 12326799956, 12424920204, 12522452826,
  12619397906, 12715755523, 12811525752, 12906708662, 13001304317, 13095312777, 13188734097, 13281568325, 13373815505, 13465475675,
  13556548867, 13647035106, 13736934413, 13826246801, 13914972276, 14003110839, 14090662484, 14177627199, 14264004964, 14349795752,
  14434999528, 14519616247, 14603645857, 14687088298, 14769943500, 14852211384, 14933891861, 15014984834, 15095490196, 15175407828,
  15254737602, 15333479379, 15411633010, 15489198332, 15566175173, 15642563348, 15718362658, 15793572893, 15868193829, 15942225229,
  16015666842, 16088518401, 16160779626, 16232450220, 16303529872, 16374018254, 16443915020, 16513219808, 16581932237, 16650051908,
  16717578402, 16784511281, 16850850086, 16916594337, 16981743532, 17046297144, 17110254624, 17173615397, 17236378861, 17298544387,
  17360111318, 17421078967, 17481446616, 17541213514, 17600378875, 17658941876, 17716901657, 17774257317, 17831007910, 17887152446,
  17942689884, 17997619131, 18051939038, 18105648392, 18158745913, 18211230248, 18263099960, 18314353519, 18364989289, 18415005506,
  18464403536, 18513184729, 18561350417, 18608901914, 18655840873, 18702169097, 18747887830, 18792998297, 18837501682, 18881399174,
  18924691947, 18967381155, 19009467935, 19050953381, 19091838595, 19132124661, 19171812645, 19210903595, 19249398515, 19287298365,
  19324604140, 19361316871, 19397437462, 19432966774, 19467905757, 19502255317, 19536016368, 19569189947, 19601776874, 19633777926,
  19665193887, 19696025582, 19726273758, 19755939146, 19785022456, 19813524381, 19841445595, 19868786782, 19895548609, 19921731693,
  19947336632, 19972364035, 19996814493, 20020688639, 20043987024, 20066710086, 20088858307, 20110432149, 20131432599, 20151859624,
  20171713659, 20190995117, 20209704393, 20227841861, 20245407875, 20262402767, 20278826850, 20294680380, 20309963628, 20324676844,
  20338820255, 20352394068, 20365398468, 20377833581, 20389699549, 20400996491, 20411724503, 20421883660, 20431473974, 20440495474,
  20448948164, 20456832026, 20464147018, 20470893072, 20477070098, 20482677981, 20487716539, 20492185608, 20496084997, 20499414489,
  20502173842, 20504362787, 20505981538, 20507030707, 20507509846, 20507418567, 20506756365, 20505522708, 20503717121, 20501339012,
  20498387757, 20494863254, 20490764814, 20486091715, 20480843203, 20475018491, 20468616759, 20461637152, 20454078880, 20445941017,
  20437222601, 20427922634, 20418040183, 20407574174, 20396523491, 20384887088, 20372663769, 20359852629, 20346452498, 20332462047,
  20317879903, 20302704647, 20286934812, 20270569005, 20253605661, 20236043164, 20217879847, 20199113988, 20179743942, 20159767875,
  20139183894, 20117990047, 20096184520, 20073765339, 20050730162, 20027076895, 20002803303, 19977906949, 19952385559, 19926236523,
  19899457451, 19872045536, 19843998108, 19815312348, 19785985329, 19756014051, 19725395388, 19694126085, 19662202796, 19629622057,
  19596380280, 19562473761, 19527898628, 19492651010, 19456726734, 19420121468, 19382830708, 19344849769, 19306173770, 19266797627,
  19226716033, 19185923445, 19144414066, 19102181890, 19059220529, 19015523271, 18971083051, 18925892419, 18879943496, 18833227933,
  18785736856, 18737460825, 18688389692, 18638512543, 18587817581, 18536291969, 18483921644, 18430691032, 18376582700, 18321576830,
  18265649581, 18209337967, 18152640284, 18095554800, 18038079775, 17980275048, 17922167865, 17863663804, 17804761063, 17745453554,
  17685743701, 17625629645, 17565109505, 17504181382, 17442838967, 17381084712, 17318916657, 17256332819, 17193331197, 17129905246,
  17066048335, 17001767508, 16937069891, 16871934872, 16806355594, 16740348603, 16673907008, 16607033347, 16539749311, 16472019124,
  16403835642, 16335201357, 16266123696, 16196590454, 16126599201, 16056147469, 15985232780, 15913852614, 15842009525, 15769700965,
  15696919180, 15623661514, 15549930555, 15475723614, 15401048612, 15325892166, 15250235290, 15174085922, 15097441179, 15020391753,
  14942763341, 14864636227, 14786007395, 14706873790, 14627232313, 14547079823, 14466413135, 14385229020, 14303518299, 14221283557,
  14138521421, 14055228472, 13971401238, 13887036196, 13802123581, 13716665961, 13630659651, 13544100922, 13456985962, 13369304444,
  13281058924, 13192245434, 13102859913, 13012898249, 12922356262, 12831229705, 12739514257, 12647198598, 12554285198, 12460769513,
  12366646919, 12271912711, 12176562102, 12080677993, 11984328757, 11887333049, 11789700477, 11691410755, 11592458377, 11492853124,
  11392573902, 11291614911, 11190065261, 11087823753, 10984884199, 10881240316, 10776885659, 10671813665, 10566017648, 10459507899,
  10352260246, 10244267560, 10135522516, 10026035660, 9915781303, 9804751645, 9692957384, 9580371573, 9467043395, 9352925979,
  9237991060, 9122229620, 9005632370, 8888189802, 8769913013, 8650771078, 8530753704, 8409850335, 8288050076, 8165364224,
  8041758749, 7917221779, 7791741109, 7665338463, 7537984672, 7409614335, 7280267980, 7149919114, 7018530600, 6886128275,
  6752651954, 6618137037, 6482509103, 6345789324, 6207948881, 6068966919, 5928827497, 5787506307, 5644977836, 5501223148,
  5356218568, 5209939553, 5062362333, 4913454547, 4763212106, 4611579622, 4458525205, 4304015231, 4148013895, 3990482923,
  3831382451, 3670668831, 3508296535, 3344216111, 3178385988, 3010734161, 2841198673, 2669712318, 2496201368, 2320584899,
  2142774209, 1962670411, 1780167554, 1595134067, 1407428387, 1216887644, 1023321230, 826505191, 626165719, 421967453,
  213482765, 0]

private def c172_out : List Nat :=
[0, 155546243, 310500410, 464862387, 618632051, 771809273, 924393915, 1076385831, 1227784864, 1378590868,
  1528803704, 1678423242, 1827449361, 1975881949, 2123720907, 2270966142, 2417617570, 2563675114, 2709138704, 2854008277,
  2998283778, 3141965158, 3285052376, 3427545396, 3569444189, 3710748733, 3851459012, 3991575016, 4131096739, 4270024184,
  4408357357, 4546096271, 4683240943, 4819791396, 4955747658, 5091109761, 5225877745, 5360051653, 5493631533, 5626617437,
  5759009421, 5890807546, 6022011876, 6152622479, 6282639428, 6412062797, 6540892665, 6669129114, 6796772230, 6923822101,
  7050278819, 7176142477, 7301413173, 7426091007, 7550176081, 7673668500, 7796568369, 7918875800, 8040590904, 8161713793,
  8282244581, 8402183384, 8521530319, 8640285505, 8758449062, 8876021111, 8993001773, 9109391172, 9225189431, 9340396674,
  9455013025, 9569038610, 9682473553, 9795317980, 9907572015, 10019235783, 10130309409, 10240793016, 10350686728, 10459990667,
  10568704955, 10676829713, 10784365061, 10891311117, 10997667998, 11103435820, 11208614697, 11313204740, 11417206060, 11520618765,
  11623442960, 11725678753, 11827326252, 11928385564, 12028856792, 12128740036, 12228035392, 12326742953, 12424862807, 12522395039,
  12619339733, 12715696968, 12811466819, 12906649355, 13001244640, 13095252734, 13188673691, 13281507561, 13373754387, 13465414207,
  13556487053, 13646972950, 13736871919, 13826183972, 13914909117, 14003047353, 14090598676, 14177563073, 14263940524, 14349731002,
  14434934471, 14519550887, 14603580198, 14687022344, 14769877255, 14852144852, 14933825047, 15014917741, 15095422828, 15175340189,
  15254669695, 15333411208, 15411564579, 15489129646, 15566106236, 15642494163, 15718293229, 15793503224, 15868123924, 15942155092,
  16015596476, 16088447810, 16160708814, 16232379191, 16303458630, 16373946802, 16443843362, 16513147948, 16581860179, 16649979656,
  16717505960, 16784438652, 16850777274, 16916521346, 16981670365, 17046223806, 17110181118, 17173541726, 17236305029, 17298470398,
  17360037176, 17421004676, 17481372179, 17541138935, 17600304157, 17658867024, 17716826675, 17774182208, 17830932678, 17887077094,
  17942614416, 17997543551, 18051863349, 18105572598, 18158670018, 18211154255, 18263023872, 18314277340, 18364913023, 18414929156,
  18464327106, 18513108223, 18561273838, 18608825265, 18655764158, 18702092320, 18747810994, 18792921406, 18837424739, 18881322183,
  18924614910, 18967304076, 19009390818, 19050876229, 19091761411, 19132047448, 19171735406, 19210826334, 19249321235, 19287221069,
  19324526831, 19361239552, 19397360137, 19432889445, 19467828428, 19502177991, 19535939048, 19569112635, 19601699574, 19633700641,
  19665116620, 19695948336, 19726196536, 19755861950, 19784945290, 19813447248, 19841368497, 19868709723, 19895471591, 19921654719,
  19947259705, 19972287158, 19996737668, 20020611869, 20043910312, 20066633435, 20088781720, 20110355629, 20131356148, 20151783245,
  20171637354, 20190918889, 20209628245, 20227765796, 20245331895, 20262326875, 20278751048, 20294604671, 20309888014, 20324601327,
  20338744838, 20352318753, 20365323258, 20377758479, 20389624557, 20400921611, 20411649738, 20421809012, 20431399446, 20440421068,
  20448873883, 20456757872, 20464072993, 20470819179, 20476996339, 20482604358, 20487643055, 20492112265, 20496011797, 20499341434,
  20502100934, 20504290029, 20505908932, 20506958255, 20507437550, 20507346429, 20506684388, 20505450893, 20503645471, 20501267529,
  20498316443, 20494792111, 20490693844, 20486020920, 20480772585, 20474948052, 20468546501, 20461567077, 20454008990, 20445871314,
  20437153088, 20427853312, 20417971055, 20407505241, 20396454755, 20384818551, 20372595433, 20359784496, 20346384570, 20332394326,
  20317812391, 20302637345, 20286867722, 20270502129, 20253539001, 20235976722, 20217813625, 20199047988, 20179678165, 20159702323,
  20139118569, 20117924951, 20096119655, 20073700706, 20050665763, 20027012732, 20002739378, 19977843263, 19952322114, 19926173320,
  19899394492, 19871982822, 19843935642, 19815250131, 19785923363, 19755952337, 19725333928, 19694064881, 19662141850, 19629561369,
  19596319852, 19562413595, 19527838726, 19492591373, 19456667364, 19420062366, 19382771875, 19344791207, 19306115481, 19266739613,
  19226658294, 19185865983, 19144356882, 19102124986, 19059163907, 19015466932, 18971026997, 18925836651, 18879888015, 18833172741,
  18785681954, 18737406215, 18688335374, 18638458519, 18587763852, 18536238537, 18483868511, 18430638199, 18376530168, 18321524600,
  18265597655, 18209286345, 18152588965, 18095503784, 18038029062, 17980224638, 17922117758, 17863614001, 17804711564, 17745404358,
  17685694808, 17625581055, 17565061219, 17504133399, 17442791288, 17381037337, 17318869585, 17256286051, 17193284733, 17129859085,
  17066002478, 17001721955, 16937024641, 16871889926, 16806310951, 16740304264, 16673862972, 16606989615, 16539705883, 16471976000,
  16403792822, 16335158840, 16266081482, 16196548544, 16126557595, 16056106166, 15985191780, 15913811917, 15841969132, 15769660876,
  15696879395, 15623622033, 15549891378, 15475684741, 15401010042, 15325853900, 15250197327, 15174048263, 15097403824, 15020354702,
  14942726594, 14864599783, 14785971255, 14706837953, 14627196780, 14547044594, 14466378210, 14385194398, 14303483981, 14221249542,
  14138487710, 14055195064, 13971368134, 13887003396, 13802091085, 13716633769, 13630627763, 13544069338, 13456954682, 13369273468,
  13281028252, 13192215065, 13102829848, 13012868488, 12922326805, 12831200552, 12739485407, 12647170052, 12554256955, 12460741573,
  12366619282, 12271885377, 12176535072, 12080651267, 11984302334, 11887306930, 11789674661, 11691385243, 11592433169, 11492828220,
  11392549302, 11291590615, 11190041269, 11087800064, 10984860814, 10881217234, 10776862881, 10671791190, 10565995477, 10459486031,
  10352238682, 10244246300, 10135501560, 10026015008, 9915760954, 9804731599, 9692937642, 9580352135, 9467024260, 9352907148,
  9237972532, 9122211396, 9005614450, 8888172185, 8769895699, 8650754068, 8530736997, 8409833931, 8288033976, 8165348428,
  8041743257, 7917206591, 7791726225, 7665323883, 7537970396, 7409600363, 7280254312, 7149905749, 7018517539, 6886115517,
  6752639500, 6618124887, 6482497256, 6345777781, 6207937641, 6068955983, 5928816865, 5787495979, 5644967812, 5501213428,
  5356209152, 5209930441, 5062353524, 4913446042, 4763203905, 4611571725, 4458517612, 4304007942, 4148006909, 3990476241,
  3831376073, 3670662757, 3508290765, 3344210645, 3178380825, 3010729302, 2841194118, 2669708066, 2496197420, 2320581254,
  2142770867, 1962667373, 1780164820, 1595131636, 1407426260, 1216885821, 1023319711, 826503976, 626164807, 421966845,
  213482461, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 521 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 391 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 94351116 95082520 1000000 tailC_130_1024 391 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 251033768495 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    251033768495 * 731404 ^ 80 ≤ 4 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 4 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 521, (runPrimalTours 521 130 1024 80 (gsInitList180 521)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 521) (b := 130) (epsP := 1024) (s_sub_b := 391) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 94351116) (bp := 95082520) (p := 731404) (q := 1000000)
    (D := 1000000000) (A := 251033768495) (B := 4) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 521 170 44000 6 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 351) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 521 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 350) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 521 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 349) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 521 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 349) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 521 172 44000 23 c171_out = c172_out := by
  have ha0 : runPrimalTours 521 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 521 172 44000 23 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 521 172 44000 t c171_out) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 521 172 44000 14 9 c171_out).trans
        ((congrArg (runPrimalTours 521 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 521 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 521 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 155546238 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 521 W14_D_FIN W14_EPS_172 (runCone 521 w14OuterCone c172_out) = 155546238 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 155546238 D24 (1030938 * 1030938) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 521 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 521 521 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 521 521 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 521, (gsSchedUQ24_180 521 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 521 w14OuterStages = (runPrimalTours 521 172 W14_EPS_172 23 (runPrimalTours 521 171 W14_EPS_172 2 (runPrimalTours 521 170 W14_EPS_172 6 (runPrimalTours 521 130 W14_EPS_PRE 80 (gsInitList180 521))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 521 w14OuterStages = (runPrimalTours 521 172 44000 23 (runPrimalTours 521 171 44000 2 (runPrimalTours 521 170 44000 6 (runPrimalTours 521 130 1024 80 (gsInitList180 521))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 521, (runPrimalTours 521 170 44000 6 (runPrimalTours 521 130 1024 80 (gsInitList180 521))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h_stage0_le r hr
  have h2 : ∀ r ≤ 521, (runPrimalTours 521 171 44000 2 (runPrimalTours 521 170 44000 6 (runPrimalTours 521 130 1024 80 (gsInitList180 521)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 521 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 521) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 521) (le_refl 521)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 521) (le_refl 521)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 155546238 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 521 W14_D_FIN W14_EPS_172
            (runCone 521 w14OuterCone (gsSchedUQ24_180 521 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 521 W14_D_FIN W14_EPS_172 (runCone 521 w14OuterCone c172_out) := hmono_n
      _ = 155546238 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((155546238 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1030938 * 1030938 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
