import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 480` Hermite Multiplier (`gamma = 719481 / 10000 = 71.948100`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 171x6 -> 172x24` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `143476841` (`gamma_exact = 71.947959 <= 71.948100`).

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
def W14_GAMMA_NUM : Nat := 719481
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 171 6 W14_EPS_172
  , .primal 172 24 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨172, 172, W14_EPS_172⟩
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
[0, 1209900352, 2414748928, 3614545728, 4809290752, 5998984000, 7183625472, 8363215168, 9537753088, 10707239232,
  11871673600, 13031056192, 14185387008, 15334666048, 16478893312, 17618068800, 18752192512, 19881264448, 21005284608, 22124252992,
  23238169600, 24347034432, 25450847488, 26549608768, 27643318272, 28731976000, 29815581952, 30894136128, 31967638528, 33036089152,
  34099488000, 35157835072, 36211130368, 37259373888, 38302565632, 39340705600, 40373793792, 41401830208, 42424814848, 43442747712,
  44455628800, 45463458112, 46466235648, 47463961408, 48456635392, 49444257600, 50426828032, 51404346688, 52376813568, 53344228672,
  54306592000, 55263903552, 56216163328, 57163371328, 58105527552, 59042632000, 59974684672, 60901685568, 61823634688, 62740532032,
  63652377600, 64559171392, 65460913408, 66357603648, 67249242112, 68135828800, 69017363712, 69893846848, 70765278208, 71631657792,
  72492985600, 73349261632, 74200485888, 75046658368, 75887779072, 76723848000, 77554865152, 78380830528, 79201744128, 80017605952,
  80828416000, 81634174272, 82434880768, 83230535488, 84021138432, 84806689600, 85587188992, 86362636608, 87133032448, 87898376512,
  88658668800, 89413909312, 90164098048, 90909235008, 91649320192, 92384353600, 93114335232, 93839265088, 94559143168, 95273969472,
  95983744000, 96688466752, 97388137728, 98082756928, 98772324352, 99456840000, 100136303872, 100810715968, 101480076288, 102144384832,
  102803641600, 103457846592, 104106999808, 104751101248, 105390150912, 106024148800, 106653094912, 107276989248, 107895831808, 108509622592,
  109118361600, 109722048832, 110320684288, 110914267968, 111502799872, 112086280000, 112664708352, 113238084928, 113806409728, 114369682752,
  114927904000, 115481073472, 116029191168, 116572257088, 117110271232, 117643233600, 118171144192, 118694003008, 119211810048, 119724565312,
  120232268800, 120734920512, 121232520448, 121725068608, 122212564992, 122695009600, 123172402432, 123644743488, 124112032768, 124574270272,
  125031456000, 125483589952, 125930672128, 126372702528, 126809681152, 127241608000, 127668483072, 128090306368, 128507077888, 128918797632,
  129325465600, 129727081792, 130123646208, 130515158848, 130901619712, 131283028800, 131659386112, 132030691648, 132396945408, 132758147392,
  133114297600, 133465396032, 133811442688, 134152437568, 134488380672, 134819272000, 135145111552, 135465899328, 135781635328, 136092319552,
  136397952000, 136698532672, 136994061568, 137284538688, 137569964032, 137850337600, 138125659392, 138395929408, 138661147648, 138921314112,
  139176428800, 139426491712, 139671502848, 139911462208, 140146369792, 140376225600, 140601029632, 140820781888, 141035482368, 141245131072,
  141449728000, 141649273152, 141843766528, 142033208128, 142217597952, 142396936000, 142571222272, 142740456768, 142904639488, 143063770432,
  143217849600, 143366876992, 143510852608, 143649776448, 143783648512, 143912468800, 144036237312, 144154954048, 144268619008, 144377232192,
  144480793600, 144579303232, 144672761088, 144761167168, 144844521472, 144922824000, 144996074752, 145064273728, 145127420928, 145185516352,
  145238560000, 145286551872, 145329491968, 145367380288, 145400216832, 145428001600, 145450734592, 145468415808, 145481045248, 145488622912,
  145491148800, 145488622912, 145481045248, 145468415808, 145450734592, 145428001600, 145400216832, 145367380288, 145329491968, 145286551872,
  145238560000, 145185516352, 145127420928, 145064273728, 144996074752, 144922824000, 144844521472, 144761167168, 144672761088, 144579303232,
  144480793600, 144377232192, 144268619008, 144154954048, 144036237312, 143912468800, 143783648512, 143649776448, 143510852608, 143366876992,
  143217849600, 143063770432, 142904639488, 142740456768, 142571222272, 142396936000, 142217597952, 142033208128, 141843766528, 141649273152,
  141449728000, 141245131072, 141035482368, 140820781888, 140601029632, 140376225600, 140146369792, 139911462208, 139671502848, 139426491712,
  139176428800, 138921314112, 138661147648, 138395929408, 138125659392, 137850337600, 137569964032, 137284538688, 136994061568, 136698532672,
  136397952000, 136092319552, 135781635328, 135465899328, 135145111552, 134819272000, 134488380672, 134152437568, 133811442688, 133465396032,
  133114297600, 132758147392, 132396945408, 132030691648, 131659386112, 131283028800, 130901619712, 130515158848, 130123646208, 129727081792,
  129325465600, 128918797632, 128507077888, 128090306368, 127668483072, 127241608000, 126809681152, 126372702528, 125930672128, 125483589952,
  125031456000, 124574270272, 124112032768, 123644743488, 123172402432, 122695009600, 122212564992, 121725068608, 121232520448, 120734920512,
  120232268800, 119724565312, 119211810048, 118694003008, 118171144192, 117643233600, 117110271232, 116572257088, 116029191168, 115481073472,
  114927904000, 114369682752, 113806409728, 113238084928, 112664708352, 112086280000, 111502799872, 110914267968, 110320684288, 109722048832,
  109118361600, 108509622592, 107895831808, 107276989248, 106653094912, 106024148800, 105390150912, 104751101248, 104106999808, 103457846592,
  102803641600, 102144384832, 101480076288, 100810715968, 100136303872, 99456840000, 98772324352, 98082756928, 97388137728, 96688466752,
  95983744000, 95273969472, 94559143168, 93839265088, 93114335232, 92384353600, 91649320192, 90909235008, 90164098048, 89413909312,
  88658668800, 87898376512, 87133032448, 86362636608, 85587188992, 84806689600, 84021138432, 83230535488, 82434880768, 81634174272,
  80828416000, 80017605952, 79201744128, 78380830528, 77554865152, 76723848000, 75887779072, 75046658368, 74200485888, 73349261632,
  72492985600, 71631657792, 70765278208, 69893846848, 69017363712, 68135828800, 67249242112, 66357603648, 65460913408, 64559171392,
  63652377600, 62740532032, 61823634688, 60901685568, 59974684672, 59042632000, 58105527552, 57163371328, 56216163328, 55263903552,
  54306592000, 53344228672, 52376813568, 51404346688, 50426828032, 49444257600, 48456635392, 47463961408, 46466235648, 45463458112,
  44455628800, 43442747712, 42424814848, 41401830208, 40373793792, 39340705600, 38302565632, 37259373888, 36211130368, 35157835072,
  34099488000, 33036089152, 31967638528, 30894136128, 29815581952, 28731976000, 27643318272, 26549608768, 25450847488, 24347034432,
  23238169600, 22124252992, 21005284608, 19881264448, 18752192512, 17618068800, 16478893312, 15334666048, 14185387008, 13031056192,
  11871673600, 10707239232, 9537753088, 8363215168, 7183625472, 5998984000, 4809290752, 3614545728, 2414748928, 1209900352,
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
[0, 173507608, 346295258, 518362950, 689710685, 860338465, 1030246295, 1199434180, 1367902127, 1535650145,
  1702678244, 1868986436, 2034574734, 2199443152, 2363591707, 2527020416, 2689729299, 2851718376, 3012987668, 3173537199,
  3333366994, 3492477079, 3650867480, 3808538226, 3965489346, 4121720871, 4277232832, 4432025262, 4586098195, 4739451665,
  4892085707, 5044000358, 5195195654, 5345671633, 5495428332, 5644465791, 5792784048, 5940383143, 6087263116, 6233424006,
  6378865853, 6523588697, 6667592578, 6810877536, 6953443610, 7095290838, 7236419260, 7376828913, 7516519834, 7655492059,
  7793745624, 7931280563, 8068096908, 8204194691, 8339573942, 8474234690, 8608176961, 8741400779, 8873906167, 9005693145,
  9136761731, 9267111940, 9396743784, 9525657272, 9653852410, 9781329201, 9908087644, 10034127734, 10159449462, 10284052814,
  10407937773, 10531104316, 10653552415, 10775282038, 10896293145, 11016585692, 11136159627, 11255014893, 11373151425, 11490569151,
  11607267991, 11723247857, 11838508651, 11953050267, 12066872590, 12179975493, 12292358839, 12404022478, 12514966250, 12625189980,
  12734693479, 12843476543, 12951538952, 13058880468, 13165500870, 13271399956, 13376577542, 13481033460, 13584767556, 13687779694,
  13790069759, 13891637645, 13992483261, 14092606531, 14192007392, 14290685797, 14388641710, 14485875108, 14582385982, 14678174334,
  14773240178, 14867583538, 14961204451, 15054102963, 15146279131, 15237733022, 15328464711, 15418474283, 15507761832, 15596327460,
  15684171277, 15771293401, 15857693956, 15943373074, 16028330893, 16112567558, 16196083219, 16278878033, 16360952160, 16442305766,
  16522939021, 16602852099, 16682045178, 16760518440, 16838272075, 16915306284, 16991621271, 17067217241, 17142094399, 17216252950,
  17289693102, 17362415060, 17434419030, 17505705221, 17576273840, 17646125094, 17715259187, 17783676319, 17851376688, 17918360488,
  17984627911, 18050179144, 18115014371, 18179133769, 18242537512, 18305225768, 18367198698, 18428456460, 18488999203, 18548827073,
  18607940209, 18666338742, 18724022795, 18780992481, 18837247905, 18892789161, 18947616335, 19001729501, 19055128722, 19107814049,
  19159785522, 19211043169, 19261587004, 19311417028, 19360533229, 19408935581, 19456624042, 19503598553, 19549859041, 19595405414,
  19640237563, 19684355361, 19727758662, 19770447300, 19812421090, 19853679824, 19894223273, 19934051185, 19973163285, 20011559273,
  20049238823, 20086201584, 20122447175, 20157975188, 20192785186, 20226876700, 20260249231, 20292902244, 20324835170, 20356047403,
  20386538298, 20416307171, 20445353294, 20473675897, 20501274162, 20528147224, 20554294167, 20579714019, 20604405752, 20628368276,
  20651600438, 20674101015, 20695868711, 20716902152, 20737199879, 20756760341, 20775581886, 20793662753, 20811001061, 20827594792,
  20843441778, 20858539674, 20872885925, 20886482655, 20899332031, 20911436101, 20922796751, 20933415914, 20943295486, 20952438046,
  20960844813, 20968517613, 20975458235, 20981668431, 20987149916, 20991904367, 20995933424, 20999238690, 21001821685, 21003683937,
  21004826936, 21005252134, 21004960946, 21003954749, 21002234834, 20999802501, 20996659014, 20992805596, 20988243433, 20982973622,
  20976997271, 20970315449, 20962929186, 20954839473, 20946047259, 20936553456, 20926358933, 20915464468, 20903870850, 20891578828,
  20878589109, 20864902359, 20850519201, 20835440893, 20819669208, 20803204510, 20786047236, 20768197661, 20749656018, 20730422612,
  20710497584, 20689881029, 20668573727, 20646575674, 20623886818, 20600507060, 20576436250, 20551674191, 20526220636, 20500075417,
  20473238184, 20445708534, 20417486010, 20388570240, 20358960659, 20328656644, 20297657660, 20265962970, 20233572220, 20200484698,
  20166699481, 20132215584, 20097031957, 20061147486, 20024561150, 19987271700, 19949277815, 19910578106, 19871171108, 19831055456,
  19790229534, 19748691646, 19706440017, 19663473051, 19619788941, 19575385392, 19530260436, 19484411919, 19437837417, 19390534724,
  19342501187, 19293734447, 19244231591, 19193989891, 19143006418, 19091278107, 19038801792, 18985574147, 18931591673, 18876850755,
  18821347623, 18765078347, 18708038845, 18650224819, 18591631972, 18532255614, 18472090847, 18411132552, 18349375375, 18286813709,
  18223441685, 18159253143, 18094241621, 18028400328, 17961722206, 17894199699, 17825824833, 17756589179, 17686483809, 17615499242,
  17543625390, 17470851485, 17397166029, 17322556604, 17247009804, 17170511078, 17093044529, 17014592671, 16935136063, 16854652861,
  16773118154, 16690502246, 16607410689, 16523851406, 16439811018, 16355270541, 16270237916, 16184710262, 16098778275, 16012267655,
  15925258687, 15837748359, 15749733619, 15661211372, 15572178479, 15482631759, 15392567985, 15301977982, 15210864338, 15119223685,
  15027052605, 14934347631, 14841105244, 14747315681, 14652981515, 14558099065, 14462664605, 14366674327, 14270117908, 14172997909,
  14075310365, 13977051220, 13878216366, 13778801628, 13678802762, 13578215453, 13477028386, 13375244034, 13272857859, 13169865242,
  13066261484, 12962041802, 12857289103, 12752071765, 12646208450, 12539708770, 12432552446, 12324733978, 12216263153, 12107118883,
  11997295374, 11886881743, 11775776798, 11663974358, 11551468147, 11438251728, 11324318544, 11209661919, 11094292150, 10978185075,
  10861333571, 10743730323, 10625385886, 10506274580, 10386388614, 10265738697, 10144297891, 10022115389, 9899144332, 9775356464,
  9650742780, 9525294002, 9399000634, 9271873786, 9143882547, 9015016636, 8885265511, 8754618293, 8623086292, 8490635495,
  8357254046, 8222929756, 8087684366, 7951488727, 7814277456, 7676091102, 7536903191, 7396676609, 7255437215, 7113124849,
  6969774935, 6825313078, 6679760479, 6533088346, 6385275856, 6236307100, 6086157804, 5934802490, 5782222262, 5628393485,
  5473291659, 5316893060, 5159165377, 5000104574, 4839655320, 4677785786, 4514462414, 4349649470, 4183308759, 4015400501,
  3845881142, 3674705255, 3501823503, 3327194438, 3150746198, 2972416983, 2792139765, 2609841023, 2425440067, 2238848471,
  2049967674, 1858692116, 1664890702, 1468422468, 1269125310, 1066809643, 861252947, 652183560, 439269705, 222090915,
  0]

private def eVec130 : List Nat :=
[0, 9888842, 19739285, 29551024, 39323758, 49057187, 58751017, 68404955, 78018712, 87592002,
  97124541, 106616050, 116066252, 125474872, 134841640, 144166288, 153448551, 162688168, 171884879, 181038430,
  190148567, 199215041, 208237606, 217216018, 226150036, 235039424, 243883945, 252683370, 261437469, 270146017,
  278808792, 287425574, 295996145, 304520293, 312997807, 321428478, 329812103, 338148479, 346437406, 354678689,
  362872135, 371017552, 379114754, 387163555, 395163774, 403115231, 411017751, 418871160, 426675288, 434429965,
  442135028, 449790314, 457395664, 464950920, 472455929, 479910538, 487314601, 494667969, 501970501, 509222055,
  516422494, 523571682, 530669486, 537715776, 544710424, 551653306, 558544300, 565383284, 572170143, 578904761,
  585587026, 592216829, 598794061, 605318619, 611790399, 618209302, 624575231, 630888091, 637147788, 643354233,
  649507337, 655607016, 661653185, 667645765, 673584676, 679469843, 685301191, 691078648, 696802146, 702471617,
  708086996, 713648221, 719155230, 724607966, 730006373, 735350403, 740640009, 745875147, 751055781, 756181875,
  761253399, 766270325, 771232629, 776140293, 780993299, 785791634, 790535290, 795224260, 799858541, 804438133,
  808963041, 813433272, 817848835, 822209744, 826516015, 830767667, 834964721, 839107204, 843195143, 847228568,
  851207513, 855132014, 859002110, 862817842, 866579254, 870286393, 873939308, 877538049, 881082672, 884573232,
  888009788, 891392401, 894721134, 897996052, 901217223, 904384717, 907498605, 910558961, 913565862, 916519385,
  919419609, 922266618, 925060494, 927801324, 930489194, 933124193, 935706413, 938235947, 940712888, 943137334,
  945509380, 947829128, 950096677, 952312129, 954475590, 956587165, 958646959, 960655082, 962611642, 964516753,
  966370524, 968173071, 969924508, 971624952, 973274519, 974873329, 976421502, 977919158, 979366421, 980763412,
  982110257, 983407080, 984654009, 985851171, 986998694, 988096708, 989145343, 990144730, 991095002, 991996292,
  992848734, 993652462, 994407612, 995114321, 995772725, 996382963, 996945174, 997459496, 997926070, 998345036,
  998716536, 999040713, 999317708, 999547665, 999730728, 999867042, 999956750, 1000000000, 999996937, 999947707,
  999852457, 999711336, 999524491, 999292070, 999014223, 998691098, 998322845, 997909614, 997451556, 996948821,
  996401560, 995809925, 995174067, 994494138, 993770291, 993002678, 992191452, 991336766, 990438772, 989497626,
  988513479, 987486486, 986416801, 985304753, 984150666, 982954866, 981717672, 980439402, 979120374, 977760900,
  976361292, 974921857, 973442904, 971924735, 970367652, 968771955, 967137940, 965465903, 963756135, 962008928,
  960224569, 958403344, 956545536, 954651427, 952721296, 950755420, 948754074, 946717532, 944646063, 942539936,
  940399419, 938224775, 936016267, 933774155, 931498699, 929190154, 926848775, 924474815, 922068524, 919630152,
  917159943, 914658145, 912124999, 909560747, 906965628, 904339879, 901683736, 898997434, 896281203, 893535274,
  890759876, 887955235, 885121577, 882259123, 879368097, 876448717, 873501202, 870525769, 867522631, 864492002,
  861434094, 858349116, 855237277, 852098783, 848933840, 845742650, 842525416, 839282338, 836013614, 832719443,
  829400019, 826055538, 822686191, 819292170, 815873666, 812430865, 808963956, 805473123, 801958550, 798420421,
  794858917, 791274216, 787666498, 784035940, 780382717, 776707004, 773008974, 769288798, 765546647, 761782690,
  757997094, 754190026, 750361651, 746512134, 742641636, 738750319, 734838344, 730905868, 726953051, 722980047,
  718987014, 714974104, 710941470, 706889265, 702817639, 698726740, 694616719, 690487721, 686339892, 682173378,
  677988322, 673784867, 669563154, 665323324, 661065516, 656789868, 652496518, 648185601, 643857254, 639511610,
  635148801, 630768961, 626372220, 621958708, 617528554, 613081886, 608618832, 604139516, 599644065, 595132602,
  590605251, 586062134, 581519017, 576975900, 572432783, 567889666, 563346549, 558803432, 554260315, 549717198,
  545174081, 540630964, 536087847, 531544730, 527001613, 522458496, 517915379, 513372262, 508829145, 504286028,
  499742911, 495199794, 490656677, 486113560, 481570443, 477027326, 472484209, 467941092, 463397975, 458854858,
  454311741, 449768624, 445225507, 440682390, 436139273, 431596156, 427053039, 422509922, 417966805, 413423688,
  408880571, 404337454, 399794337, 395251220, 390708103, 386164986, 381621869, 377078752, 372535635, 367992518,
  363449401, 358906284, 354363167, 349820050, 345276933, 340733816, 336190699, 331647582, 327104465, 322561348,
  318018231, 313475114, 308931997, 304388880, 299845763, 295302646, 290759529, 286216412, 281673295, 277130178,
  272587061, 268043944, 263500827, 258957710, 254414593, 249871476, 245328359, 240785242, 236242125, 231699008,
  227155891, 222612774, 218069657, 213526540, 208983423, 204440306, 199897189, 195354072, 190810955, 186267838,
  181724720, 177181602, 172638484, 168095366, 163552248, 159009130, 154466012, 149922894, 145379776, 140836658,
  136293540, 131750422, 127207304, 122664186, 118121068, 113577950, 109034832, 104491714, 99948596, 95405478,
  90862360, 86319242, 81776124, 77233006, 72689888, 68146770, 63603652, 59060534, 54517416, 49974298,
  45431180, 40888062, 36344944, 31801826, 27258708, 22715590, 18172472, 13629354, 9086236, 4543118,
  0]

private def u130 : List Nat :=
[0, 173507609, 346295259, 518362952, 689710687, 860338468, 1030246298, 1199434184, 1367902131, 1535650150,
  1702678249, 1868986442, 2034574740, 2199443159, 2363591714, 2527020424, 2689729307, 2851718385, 3012987677, 3173537209,
  3333367004, 3492477089, 3650867491, 3808538237, 3965489358, 4121720883, 4277232845, 4432025275, 4586098209, 4739451679,
  4892085721, 5044000373, 5195195669, 5345671649, 5495428348, 5644465808, 5792784065, 5940383160, 6087263134, 6233424024,
  6378865872, 6523588716, 6667592597, 6810877556, 6953443630, 7095290859, 7236419281, 7376828934, 7516519856, 7655492081,
  7793745647, 7931280586, 8068096931, 8204194715, 8339573966, 8474234714, 8608176986, 8741400804, 8873906193, 9005693171,
  9136761757, 9267111967, 9396743811, 9525657299, 9653852438, 9781329229, 9908087672, 10034127763, 10159449491, 10284052843,
  10407937803, 10531104346, 10653552445, 10775282069, 10896293176, 11016585723, 11136159659, 11255014925, 11373151457, 11490569184,
  11607268024, 11723247890, 11838508685, 11953050301, 12066872624, 12179975527, 12292358874, 12404022513, 12514966285, 12625190016,
  12734693515, 12843476579, 12951538988, 13058880505, 13165500907, 13271399993, 13376577580, 13481033498, 13584767594, 13687779732,
  13790069798, 13891637684, 13992483300, 14092606570, 14192007432, 14290685837, 14388641750, 14485875148, 14582386022, 14678174375,
  14773240219, 14867583579, 14961204492, 15054103005, 15146279173, 15237733064, 15328464753, 15418474325, 15507761875, 15596327503,
  15684171320, 15771293444, 15857693999, 15943373118, 16028330937, 16112567602, 16196083263, 16278878077, 16360952205, 16442305811,
  16522939066, 16602852144, 16682045223, 16760518485, 16838272121, 16915306330, 16991621317, 17067217287, 17142094445, 17216252996,
  17289693148, 17362415107, 17434419077, 17505705268, 17576273887, 17646125141, 17715259234, 17783676366, 17851376736, 17918360536,
  17984627959, 18050179192, 18115014419, 18179133817, 18242537560, 18305225816, 18367198746, 18428456509, 18488999252, 18548827122,
  18607940258, 18666338791, 18724022844, 18780992530, 18837247954, 18892789210, 18947616384, 19001729550, 19055128771, 19107814099,
  19159785572, 19211043219, 19261587054, 19311417078, 19360533279, 19408935631, 19456624092, 19503598603, 19549859091, 19595405464,
  19640237613, 19684355411, 19727758712, 19770447350, 19812421140, 19853679874, 19894223323, 19934051235, 19973163335, 20011559323,
  20049238873, 20086201634, 20122447225, 20157975238, 20192785236, 20226876750, 20260249281, 20292902294, 20324835220, 20356047453,
  20386538348, 20416307221, 20445353344, 20473675947, 20501274212, 20528147274, 20554294217, 20579714069, 20604405802, 20628368326,
  20651600488, 20674101065, 20695868761, 20716902202, 20737199929, 20756760391, 20775581936, 20793662803, 20811001111, 20827594842,
  20843441828, 20858539724, 20872885975, 20886482705, 20899332081, 20911436151, 20922796801, 20933415964, 20943295535, 20952438095,
  20960844862, 20968517662, 20975458284, 20981668480, 20987149965, 20991904416, 20995933473, 20999238739, 21001821734, 21003683986,
  21004826985, 21005252182, 21004960994, 21003954797, 21002234882, 20999802549, 20996659062, 20992805644, 20988243481, 20982973670,
  20976997319, 20970315496, 20962929233, 20954839520, 20946047306, 20936553503, 20926358980, 20915464515, 20903870897, 20891578874,
  20878589155, 20864902405, 20850519247, 20835440939, 20819669254, 20803204556, 20786047282, 20768197706, 20749656063, 20730422657,
  20710497629, 20689881074, 20668573772, 20646575719, 20623886862, 20600507104, 20576436294, 20551674235, 20526220680, 20500075461,
  20473238228, 20445708577, 20417486053, 20388570283, 20358960702, 20328656687, 20297657703, 20265963012, 20233572262, 20200484740,
  20166699523, 20132215626, 20097031999, 20061147527, 20024561191, 19987271741, 19949277856, 19910578147, 19871171149, 19831055496,
  19790229574, 19748691686, 19706440057, 19663473091, 19619788981, 19575385431, 19530260475, 19484411958, 19437837456, 19390534763,
  19342501225, 19293734485, 19244231629, 19193989929, 19143006456, 19091278144, 19038801829, 18985574184, 18931591710, 18876850792,
  18821347659, 18765078383, 18708038881, 18650224855, 18591632008, 18532255649, 18472090882, 18411132587, 18349375410, 18286813744,
  18223441719, 18159253177, 18094241655, 18028400362, 17961722240, 17894199732, 17825824866, 17756589212, 17686483842, 17615499274,
  17543625422, 17470851517, 17397166061, 17322556636, 17247009835, 17170511109, 17093044560, 17014592702, 16935136093, 16854652891,
  16773118184, 16690502276, 16607410719, 16523851435, 16439811047, 16355270570, 16270237945, 16184710290, 16098778303, 16012267683,
  15925258715, 15837748387, 15749733646, 15661211399, 15572178506, 15482631786, 15392568011, 15301978008, 15210864364, 15119223711,
  15027052630, 14934347656, 14841105269, 14747315706, 14652981540, 14558099089, 14462664629, 14366674351, 14270117932, 14172997932,
  14075310388, 13977051243, 13878216389, 13778801651, 13678802784, 13578215475, 13477028408, 13375244056, 13272857880, 13169865263,
  13066261505, 12962041823, 12857289123, 12752071785, 12646208470, 12539708790, 12432552466, 12324733997, 12216263172, 12107118902,
  11997295393, 11886881761, 11775776816, 11663974376, 11551468165, 11438251746, 11324318561, 11209661936, 11094292167, 10978185092,
  10861333587, 10743730339, 10625385902, 10506274596, 10386388629, 10265738712, 10144297906, 10022115404, 9899144347, 9775356478,
  9650742794, 9525294016, 9399000648, 9271873799, 9143882560, 9015016649, 8885265524, 8754618306, 8623086304, 8490635507,
  8357254058, 8222929768, 8087684377, 7951488738, 7814277467, 7676091113, 7536903201, 7396676619, 7255437225, 7113124859,
  6969774945, 6825313087, 6679760488, 6533088355, 6385275865, 6236307108, 6086157812, 5934802498, 5782222270, 5628393493,
  5473291666, 5316893067, 5159165384, 5000104581, 4839655326, 4677785792, 4514462420, 4349649476, 4183308764, 4015400506,
  3845881147, 3674705260, 3501823508, 3327194442, 3150746202, 2972416987, 2792139769, 2609841026, 2425440070, 2238848474,
  2049967677, 1858692119, 1664890704, 1468422470, 1269125312, 1066809645, 861252948, 652183561, 439269706, 222090916,
  0]

private def c171_out : List Nat :=
[0, 145014816, 289428236, 433240303, 576451065, 719060572, 861068880, 1002476048, 1143282139, 1283487220,
  1423091362, 1562094638, 1700497126, 1838298907, 1975500065, 2112100687, 2248100862, 2383500682, 2518300244, 2652499645,
  2786098984, 2919098364, 3051497887, 3183297660, 3314497789, 3445098384, 3575099555, 3704501415, 3833304076, 3961507652,
  4089112259, 4216118012, 4342525029, 4468333426, 4593543322, 4718154834, 4842168081, 4965583180, 5088400250, 5210619408,
  5332240772, 5453264459, 5573690585, 5693519265, 5812750614, 5931384746, 6049421773, 6166861805, 6283704952, 6399951321,
  6515601019, 6630654149, 6745110817, 6858971131, 6972235195, 7084903113, 7196974984, 7308450904, 7419330966, 7529615259,
  7639303868, 7748396877, 7856894367, 7964796413, 8072103086, 8178814453, 8284930575, 8390451508, 8495377303, 8599708007,
  8703443660, 8806584296, 8909129945, 9011080629, 9112436365, 9213197163, 9313363027, 9412933955, 9511909939, 9610290964,
  9708077006, 9805268033, 9901864007, 9997864879, 10093270594, 10188081087, 10282296284, 10375916102, 10468940448, 10561369219,
  10653202303, 10744439576, 10835080906, 10925126148, 11014575147, 11103427734, 11191683730, 11279342943, 11366405168, 11452870187,
  11538737769, 11624007667, 11708679622, 11792753359, 11876228587, 11959105001, 12041382279, 12123060081, 12204138050, 12284615811,
  12364492971, 12443769117, 12522443816, 12600516614, 12677987038, 12754854590, 12831118749, 12906778971, 12981834685, 13056285295,
  13130130177, 13203368679, 13276000117, 13348023778, 13419438914, 13490244744, 13560440448, 13630025170, 13698998010, 13767358026,
  13835104229, 13902235581, 13968750990, 14034649307, 14099929320, 14164589750, 14228629241, 14292046354, 14354839558, 14417007212,
  14478547547, 14539461973, 14599751883, 14659418651, 14718463993, 14776889774, 14834697296, 14891887844, 14948462658, 15004422987,
  15059770060, 15114505089, 15168629267, 15222143743, 15275049675, 15327348201, 15379040442, 15430127500, 15480610433, 15530490254,
  15579768011, 15628444787, 15676521538, 15723999176, 15770878703, 15817161075, 15862847257, 15907938336, 15952435184, 15996338624,
  16039649490, 16082368655, 16124496915, 16166035047, 16206983809, 16247343941, 16287116162, 16326301204, 16364899778, 16402912547,
  16440340153, 16477183251, 16513442475, 16549118503, 16584211929, 16618723234, 16652652943, 16686001559, 16718770114, 16750958615,
  16782567537, 16813597335, 16844048445, 16873921280, 16903216234, 16931933679, 16960073966, 16987637392, 17014624265, 17041034872,
  17066869480, 17092128332, 17116811650, 17140919598, 17164452354, 17187410072, 17209792885, 17231600901, 17252834169, 17273492752,
  17293576689, 17313085996, 17332020663, 17350380658, 17368165922, 17385376373, 17402011862, 17418072256, 17433557396, 17448467097,
  17462801147, 17476559308, 17489741828, 17502349353, 17514381465, 17525837805, 17536717897, 17547021235, 17556747374, 17565895749,
  17574465763, 17582457344, 17589869829, 17596702522, 17602954695, 17608625586, 17613714399, 17618220305, 17622142538, 17625480196,
  17628232342, 17630397999, 17631976259, 17632966069, 17633366336, 17633176036, 17632393994, 17631019329, 17629050892, 17626487374,
  17623327421, 17619569634, 17615212565, 17610254841, 17604694915, 17598531188, 17591762011, 17584385679, 17576400564, 17567804849,
  17558596656, 17548774049, 17538335229, 17527278238, 17515600745, 17503300672, 17490375797, 17476823694, 17462642102, 17447828422,
  17432380276, 17416294866, 17399569534, 17382201468, 17364187751, 17345525390, 17326211268, 17306242136, 17285614653, 17264325361,
  17242370676, 17219746898, 17196450159, 17172476589, 17147822018, 17122482112, 17096452367, 17069728096, 17042304415, 17014176236,
  16985338246, 16955784895, 16925510378, 16894508679, 16862773399, 16830297811, 16797074836, 16763097005, 16728356420, 16692844709,
  16656552972, 16619471741, 16581590834, 16542899301, 16503385302, 16463035954, 16421837137, 16379773215, 16336826681, 16292977629,
  16248202109, 16203040519, 16157491128, 16111552196, 16065283562, 16018712472, 15971744505, 15924377857, 15876606441, 15828432681,
  15779854718, 15730870672, 15681478642, 15631672321, 15581454160, 15530822198, 15479774454, 15428308926, 15376419068, 15324098251,
  15271353517, 15218191993, 15164593068, 15110549883, 15056078985, 15001173483, 14945835916, 14890087973, 14833893879, 14777246490,
  14720148298, 14662606730, 14604609581, 14546154421, 14487238782, 14427860186, 14368016113, 14307709118, 14246936651, 14185690959,
  14123969386, 14061774520, 13999103672, 13935964763, 13872344410, 13808223627, 13743610352, 13678501702, 13612988370, 13546896052,
  13480305031, 13413212292, 13345614780, 13277509396, 13208892999, 13139762404, 13070114382, 12999939754, 12929241105, 12858015063,
  12786258207, 12713967067, 12641138119, 12567761597, 12493840071, 12419369855, 12344347220, 12268768353, 12192622929, 12115913503,
  12038636106, 11960786678, 11882361107, 11803355214, 11723764750, 11643585395, 11562805830, 11481428523, 11399448931, 11316862430,
  11233664315, 11149849799, 11065501783, 10980688640, 10895229026, 10809132547, 10722378918, 10634962633, 10546893474, 10458150345,
  10368727447, 10278713890, 10188008475, 10096605014, 10004497224, 9911678660, 9818142759, 9723882836, 9628909180, 9533197621,
  9436741028, 9339532077, 9241581314, 9142863050, 9043369485, 8943111318, 8842061601, 8740269516, 8637688194, 8534289368,
  8430064021, 8325002864, 8219096389, 8112355693, 8004749852, 7896268571, 7786901295, 7676637130, 7565487371, 7453417990,
  7340417114, 7226472537, 7111605984, 6995788286, 6878954042, 6761143780, 6642331007, 6522478586, 6401612354, 6279672127,
  6156693304, 6032601463, 5907417778, 5781113428, 5653667560, 5525064231, 5395279134, 5264286756, 5132068161, 4998599674,
  4863856753, 4727815626, 4590443933, 4451737585, 4311641195, 4170122872, 4027148992, 3882683749, 3736688871, 3589124492,
  3439946965, 3289110762, 3136566432, 2982272402, 2826156668, 2668157274, 2508207012, 2346232156, 2182151780, 2015877183,
  1847309478, 1676342715, 1502845321, 1326675734, 1147671085, 965640764, 780360819, 591557440, 398895267, 201946672,
  0]

private def c172_m0 : List Nat :=
[0, 143477024, 286360321, 428649962, 570346022, 711448580, 851957719, 991873524, 1131196083, 1269925487,
  1408061831, 1545605212, 1682555730, 1818913487, 1954678587, 2089851137, 2224431248, 2358419030, 2491814596, 2624618060,
  2756829538, 2888449148, 3019477008, 3149913237, 3279757957, 3409011290, 3537673359, 3665744287, 3793224198, 3920113216,
  4046411467, 4172119075, 4297236165, 4421762863, 4545699293, 4669045579, 4791801846, 4913968216, 5035544813, 5156531758,
  5276929172, 5396737174, 5515955884, 5634585418, 5752625892, 5870077419, 5986940112, 6103214080, 6218899432, 6333996274,
  6448504712, 6562424855, 6675756810, 6788500680, 6900656565, 7012224561, 7123204761, 7233597253, 7343402122, 7452619452,
  7561249322, 7669291806, 7776746974, 7883614891, 7989895616, 8095589203, 8200695702, 8305215156, 8409147603, 8512493074,
  8615251596, 8717423188, 8819007864, 8920005630, 9020416487, 9120240429, 9219477444, 9318127512, 9416190606, 9513666690,
  9610555720, 9706857645, 9802572403, 9897699925, 9992240132, 10086192935, 10179558237, 10272335930, 10364525897, 10456128008,
  10547142125, 10637568099, 10727405768, 10816654958, 10905315485, 10993387150, 11080869743, 11167763040, 11254066803, 11339780781,
  11424904709, 11509438305, 11593381273, 11676733302, 11759494063, 11841663212, 11923240385, 12004225202, 12084617264, 12164416152,
  12243621427, 12322232631, 12400249284, 12477670883, 12554496903, 12630726793, 12706359979, 12781395858, 12855833803, 12929673155,
  13002913228, 13075553304, 13147592631, 13219030424, 13289865860, 13360098079, 13429726179, 13498749215, 13567166196, 13634976082,
  13702177780, 13768770140, 13834751950, 13900121930, 13964878726, 14029020902, 14092546928, 14155455167, 14217743855, 14279414359,
  14340468029, 14400906197, 14460730176, 14519941620, 14578542331, 14636533554, 14693916513, 14750692392, 14806862381, 14862427653,
  14917389363, 14971748648, 15025506601, 15078664324, 15131222902, 15183183400, 15234546866, 15285314305, 15335486676, 15385064974,
  15434050230, 15482443349, 15530245191, 15577456706, 15624078800, 15670112388, 15715558506, 15760417975, 15804691570, 15848380077,
  15891484319, 15934005045, 15975942985, 16017298849, 16058073330, 16098267102, 16137880850, 16176915240, 16215370888, 16253248393,
  16290548365, 16327271393, 16363418111, 16398989071, 16433984710, 16468405510, 16502251933, 16535524966, 16568224576, 16600351197,
  16631905244, 16662887111, 16693297172, 16723135780, 16752403268, 16781099949, 16809226079, 16836781929, 16863767748, 16890183764,
  16916030184, 16941307193, 16966014917, 16990153498, 17013723054, 17036723682, 17059155456, 17081018390, 17102312511, 17123037824,
  17143194311, 17162781929, 17181800611, 17200250267, 17218130781, 17235441972, 17252183676, 17268355701, 17283957831, 17298989824,
  17313451410, 17327342804, 17340664617, 17353416402, 17365597771, 17377208219, 17388247212, 17398714278, 17408608823, 17417930223,
  17426678377, 17434852595, 17442452156, 17449476305, 17455924256, 17461795188, 17467088247, 17471802642, 17475937448, 17479491703,
  17482464408, 17484854631, 17486661296, 17487883289, 17488519564, 17488568923, 17488030464, 17486903015, 17485185247, 17482875787,
  17479973216, 17476476068, 17472382949, 17467692295, 17462402489, 17456511864, 17450018699, 17442921348, 17435217977, 17426906694,
  17417985546, 17408452719, 17398306239, 17387543764, 17376163201, 17364162315, 17351538667, 17338289985, 17324413657, 17309907295,
  17294768091, 17278993376, 17262580329, 17245526025, 17227827463, 17209481518, 17190484934, 17170834365, 17150526346, 17129557291,
  17107923495, 17085621086, 17062646193, 17038994643, 17014662104, 16989644072, 16963935862, 16937532594, 16910429183, 16882620322,
  16854100468, 16824863824, 16794904385, 16764215761, 16732791241, 16700623761, 16667705869, 16634029687, 16599586867, 16564368534,
  16528365248, 16491566860, 16453962457, 16415540242, 16376287379, 16336189804, 16295231943, 16253396362, 16210663244, 16167008748,
  16122969888, 16078544958, 16033732227, 15988529955, 15942997981, 15897163551, 15850932244, 15804302257, 15757267501, 15709830401,
  15661989098, 15613741712, 15565086342, 15516016681, 15466535180, 15416639878, 15366328794, 15315599926, 15264446728, 15212862571,
  15160854497, 15108429633, 15055567368, 15002260843, 14948526605, 14894357763, 14839756856, 14784745573, 14729288139, 14673377410,
  14617015878, 14560210970, 14502950481, 14445231981, 14387053002, 14328411066, 14269303653, 14209733318, 14149697511, 14089188479,
  14028203566, 13966745360, 13904811173, 13842408924, 13779525232, 13716141109, 13652264495, 13587892505, 13523115833, 13457760175,
  13391905814, 13325549735, 13258688883, 13191320159, 13123440422, 13055046487, 12986135125, 12916697157, 12846735168, 12776245786,
  12705225590, 12633671110, 12561578822, 12488938960, 12415754094, 12342020538, 12267734563, 12192892356, 12117483592, 12041510826,
  11964970089, 11887857322, 11810168412, 11731899179, 11653045375, 11573602680, 11493559775, 11412919128, 11331676196, 11249826355,
  11167364900, 11084287044, 11000675688, 10916599205, 10831876251, 10746516432, 10660499463, 10573819839, 10486487340, 10398480872,
  10309794634, 10220517738, 10130548983, 10039882182, 9948511052, 9856429148, 9763629907, 9670106644, 9575869648, 9480894749,
  9385174817, 9288702527, 9191488424, 9093506820, 8994749915, 8895228408, 8794915351, 8693859926, 8592015264, 8489353098,
  8385864412, 8281539916, 8176370101, 8070366065, 7963496884, 7855752263, 7747121647, 7637594142, 7527181044, 7415848323,
  7303584107, 7190376190, 7076246297, 6961165260, 6845067676, 6727994074, 6609917961, 6490802200, 6370672628, 6249469061,
  6127226898, 6003871717, 5879424692, 5753857002, 5627147794, 5499281126, 5370232690, 5239976972, 5108495038, 4975763212,
  4841756951, 4706452484, 4569817452, 4431847764, 4292488034, 4151706371, 4009469151, 3865740568, 3720482350, 3573654631,
  3425213764, 3275114221, 3123306551, 2969749181, 2814370107, 2657107373, 2497893771, 2336655575, 2173311859, 2007773922,
  1839942877, 1669712774, 1496952040, 1321519113, 1143251124, 961957463, 777414178, 589347459, 397421946, 201210011,
  0]

private def c172_out : List Nat :=
[0, 143476842, 286359957, 428649417, 570345297, 711447677, 851956638, 991872266, 1131194649, 1269923878,
  1408060048, 1545603256, 1682553602, 1818911188, 1954676119, 2089848500, 2224428443, 2358416058, 2491811458, 2624614758,
  2756826073, 2888445520, 3019473218, 3149909287, 3279753848, 3409007022, 3537668933, 3665739704, 3793219459, 3920108323,
  4046406420, 4172113875, 4297230814, 4421757361, 4545693641, 4669039779, 4791795898, 4913962122, 5035538573, 5156525374,
  5276922645, 5396730505, 5515949074, 5634578468, 5752618803, 5870070192, 5986932748, 6103206581, 6218891799, 6333988507,
  6448496812, 6562416824, 6675748649, 6788492390, 6900648147, 7012216016, 7123196090, 7233588457, 7343393202, 7452610409,
  7561240157, 7669282521, 7776737570, 7883605368, 7989885975, 8095579446, 8200685829, 8305205168, 8409137501, 8512482860,
  8615241271, 8717412753, 8818997320, 8919994978, 9020405728, 9120229564, 9219466474, 9318116438, 9416179429, 9513655411,
  9610544341, 9706846166, 9802560826, 9897688251, 9992228362, 10086181070, 10179546278, 10272323878, 10364513753, 10456115773,
  10547129800, 10637555685, 10727393266, 10816642369, 10905302810, 10993374390, 11080856899, 11167750113, 11254053795, 11339767693,
  11424891541, 11509425059, 11593367950, 11676719903, 11759480589, 11841649663, 11923226763, 12004211508, 12084603499, 12164402317,
  12243607523, 12322218659, 12400235245, 12477656779, 12554482734, 12630712560, 12706345683, 12781381501, 12855819385, 12929658678,
  13002898692, 13075538710, 13147577980, 13219015717, 13289851098, 13360083263, 13429711310, 13498734294, 13567151225, 13634961062,
  13702162712, 13768755025, 13834736788, 13900106722, 13964863474, 14029005606, 14092531589, 14155439787, 14217728435, 14279398900,
  14340452532, 14400890662, 14460714604, 14519926012, 14578526689, 14636517878, 14693900805, 14750676653, 14806846612, 14862411854,
  14917373535, 14971732792, 15025490718, 15078648415, 15131206967, 15183167441, 15234530884, 15285298300, 15335470649, 15385048927,
  15434034163, 15482427263, 15530229087, 15577440585, 15624062663, 15670096236, 15715542339, 15760401794, 15804675376, 15848363871,
  15891468102, 15933988818, 15975926748, 16017282603, 16058057076, 16098250841, 16137864582, 16176898966, 16215354610, 16253232111,
  16290532079, 16327255105, 16363401822, 16398972781, 16433968420, 16468389221, 16502235645, 16535508680, 16568208292, 16600334917,
  16631888968, 16662870840, 16693280907, 16723119522, 16752387017, 16781083706, 16809209845, 16836765704, 16863751533, 16890167560,
  16916013991, 16941291012, 16965998749, 16990137343, 17013706913, 17036707556, 17059139346, 17081002296, 17102296434, 17123021765,
  17143178270, 17162765907, 17181784609, 17200234285, 17218114820, 17235426033, 17252167759, 17268339807, 17283941961, 17298973978,
  17313435589, 17327327009, 17340648848, 17353400660, 17365582056, 17377192531, 17388231553, 17398698648, 17408593222, 17417914652,
  17426662837, 17434837086, 17442436678, 17449460860, 17455908844, 17461779810, 17467072903, 17471787333, 17475922174, 17479476464,
  17482449205, 17484839465, 17486646168, 17487868199, 17488504512, 17488553910, 17488015490, 17486888081, 17485170354, 17482860935,
  17479958406, 17476461300, 17472368224, 17467677613, 17462387851, 17456497271, 17450004151, 17442906845, 17435203520, 17426892283,
  17417971182, 17408438402, 17398291970, 17387529543, 17376149028, 17364148191, 17351524593, 17338275960, 17324399683, 17309893372,
  17294754219, 17278979556, 17262566562, 17245512311, 17227813802, 17209467910, 17190471380, 17170820865, 17150512901, 17129543901,
  17107910160, 17085607808, 17062632972, 17038981480, 17014648999, 16989631025, 16963922874, 16937519665, 16910416314, 16882607512,
  16854087718, 16824851134, 16794891756, 16764203194, 16732778736, 16700611318, 16667693489, 16634017370, 16599574613, 16564356343,
  16528353121, 16491554798, 16453950460, 16415528310, 16376275512, 16336178003, 16295220208, 16253384694, 16210651643, 16166997215,
  16122958422, 16078533560, 16033720897, 15988518693, 15942986787, 15897152424, 15850921184, 15804291264, 15757256575, 15709819543,
  15661978308, 15613730989, 15565075687, 15516006093, 15466524659, 15416629425, 15366318408, 15315589607, 15264436477, 15212852387,
  15160844381, 15108419585, 15055557387, 15002250929, 14948516759, 14894347984, 14839747144, 14784735929, 14729278563, 14673367902,
  14617006437, 14560201597, 14502941176, 14445222744, 14387043832, 14328401963, 14269294618, 14209724350, 14149688611, 14089179647,
  14028194802, 13966736664, 13904802544, 13842400363, 13779516738, 13716132683, 13652256136, 13587884214, 13523107609, 13457752018,
  13391897724, 13325541713, 13258680928, 13191312272, 13123432603, 13055038736, 12986127442, 12916689542, 12846727620, 12776238305,
  12705218177, 12633663764, 12561571543, 12488931749, 12415746950, 12342013461, 12267727553, 12192885414, 12117476717, 12041504018,
  11964963348, 11887850648, 11810161805, 11731892639, 11653038903, 11573596276, 11493553438, 11412912858, 11331669993, 11249820219,
  11167358831, 11084281043, 11000669755, 10916593340, 10831870453, 10746510701, 10660493800, 10573814243, 10486481811, 10398475410,
  10309789240, 10220512411, 10130543724, 10039876991, 9948505929, 9856424093, 9763624920, 9670101724, 9575864796, 9480889964,
  9385170099, 9288697876, 9191483841, 9093502304, 8994745467, 8895224027, 8794911037, 8693855680, 8592011085, 8489348987,
  8385860368, 8281535939, 8176366192, 8070362224, 7963493110, 7855748556, 7747118008, 7637590570, 7527177539, 7415844885,
  7303580736, 7190372887, 7076243062, 6961162092, 6845064576, 6727991042, 6609914996, 6490799303, 6370669798, 6249466298,
  6127224202, 6003869088, 5879422130, 5753854507, 5627145366, 5499278765, 5370230396, 5239974746, 5108492879, 4975761120,
  4841754926, 4706450527, 4569815562, 4431845942, 4292486279, 4151704683, 4009467530, 3865739014, 3720480863, 3573653212,
  3425212413, 3275112938, 3123305335, 2969748032, 2814369026, 2657106359, 2497892825, 2336654696, 2173311048, 2007773178,
  1839942201, 1669712165, 1496951499, 1321518640, 1143250718, 961957125, 777413907, 589347256, 397421811, 201209944,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 480 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 350 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 89111652 89802440 1000000 tailC_130_1024 350 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 217429843777 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    217429843777 * 690788 ^ 60 ≤ 50 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 50 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 480, (runPrimalTours 480 130 1024 60 (gsInitList180 480)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 480) (b := 130) (epsP := 1024) (s_sub_b := 350) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 89111652) (bp := 89802440) (p := 690788) (q := 1000000)
    (D := 1000000000) (A := 217429843777) (B := 50) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c171_all : runPrimalTours 480 171 44000 6 u130 = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 309) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 480 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 308) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 480 172 44000 10 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 308) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 480 172 44000 24 c171_out = c172_out := by
  have ha0 : runPrimalTours 480 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 480 172 44000 24 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 480 172 44000 t c171_out) (show (24 : Nat) = 14 + 10 from rfl)).trans
      ((runPrimalTours_add 480 172 44000 14 10 c171_out).trans
        ((congrArg (runPrimalTours 480 172 44000 10) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 480 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 480 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 143476841 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 480 W14_D_FIN W14_EPS_172 (runCone 480 w14OuterCone c172_out) = 143476841 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 143476841 D24 (719481 * 719481) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 480 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 480 480 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 480 480 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 480, (gsSchedUQ24_180 480 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 480 w14OuterStages = (runPrimalTours 480 172 W14_EPS_172 24 (runPrimalTours 480 171 W14_EPS_172 6 (runPrimalTours 480 130 W14_EPS_PRE 60 (gsInitList180 480)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 480 w14OuterStages = (runPrimalTours 480 172 44000 24 (runPrimalTours 480 171 44000 6 (runPrimalTours 480 130 1024 60 (gsInitList180 480)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 480, (runPrimalTours 480 171 44000 6 (runPrimalTours 480 130 1024 60 (gsInitList180 480))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 24 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 480 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 480) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 480) (le_refl 480)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 480) (le_refl 480)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 143476841 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 480 W14_D_FIN W14_EPS_172
            (runCone 480 w14OuterCone (gsSchedUQ24_180 480 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 480 W14_D_FIN W14_EPS_172 (runCone 480 w14OuterCone c172_out) := hmono_n
      _ = 143476841 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((143476841 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((719481 * 719481 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
