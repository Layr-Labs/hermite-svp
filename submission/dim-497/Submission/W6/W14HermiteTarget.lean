import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 497` Hermite Multiplier (`gamma = 835342 / 10000 = 83.534200`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 171x5 -> 172x23` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `148486520` (`gamma_exact = 83.533115 <= 83.534200`).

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
def W14_GAMMA_NUM : Nat := 835342
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 171 5 W14_EPS_172
  , .primal 172 23 W14_EPS_172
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
[0, 1252840448, 2500629120, 3743366016, 4981051136, 6213684480, 7441266048, 8663795840, 9881273856, 11093700096,
  12301074560, 13503397248, 14700668160, 15892887296, 17080054656, 18262170240, 19439234048, 20611246080, 21778206336, 22940114816,
  24096971520, 25248776448, 26395529600, 27537230976, 28673880576, 29805478400, 30932024448, 32053518720, 33169961216, 34281351936,
  35387690880, 36488978048, 37585213440, 38676397056, 39762528896, 40843608960, 41919637248, 42990613760, 44056538496, 45117411456,
  46173232640, 47224002048, 48269719680, 49310385536, 50345999616, 51376561920, 52402072448, 53422531200, 54437938176, 55448293376,
  56453596800, 57453848448, 58449048320, 59439196416, 60424292736, 61404337280, 62379330048, 63349271040, 64314160256, 65273997696,
  66228783360, 67178517248, 68123199360, 69062829696, 69997408256, 70926935040, 71851410048, 72770833280, 73685204736, 74594524416,
  75498792320, 76398008448, 77292172800, 78181285376, 79065346176, 79944355200, 80818312448, 81687217920, 82551071616, 83409873536,
  84263623680, 85112322048, 85955968640, 86794563456, 87628106496, 88456597760, 89280037248, 90098424960, 90911760896, 91720045056,
  92523277440, 93321458048, 94114586880, 94902663936, 95685689216, 96463662720, 97236584448, 98004454400, 98767272576, 99525038976,
  100277753600, 101025416448, 101768027520, 102505586816, 103238094336, 103965550080, 104687954048, 105405306240, 106117606656, 106824855296,
  107527052160, 108224197248, 108916290560, 109603332096, 110285321856, 110962259840, 111634146048, 112300980480, 112962763136, 113619494016,
  114271173120, 114917800448, 115559376000, 116195899776, 116827371776, 117453792000, 118075160448, 118691477120, 119302742016, 119908955136,
  120510116480, 121106226048, 121697283840, 122283289856, 122864244096, 123440146560, 124010997248, 124576796160, 125137543296, 125693238656,
  126243882240, 126789474048, 127330014080, 127865502336, 128395938816, 128921323520, 129441656448, 129956937600, 130467166976, 130972344576,
  131472470400, 131967544448, 132457566720, 132942537216, 133422455936, 133897322880, 134367138048, 134831901440, 135291613056, 135746272896,
  136195880960, 136640437248, 137079941760, 137514394496, 137943795456, 138368144640, 138787442048, 139201687680, 139610881536, 140015023616,
  140414113920, 140808152448, 141197139200, 141581074176, 141959957376, 142333788800, 142702568448, 143066296320, 143424972416, 143778596736,
  144127169280, 144470690048, 144809159040, 145142576256, 145470941696, 145794255360, 146112517248, 146425727360, 146733885696, 147036992256,
  147335047040, 147628050048, 147916001280, 148198900736, 148476748416, 148749544320, 149017288448, 149279980800, 149537621376, 149790210176,
  150037747200, 150280232448, 150517665920, 150750047616, 150977377536, 151199655680, 151416882048, 151629056640, 151836179456, 152038250496,
  152235269760, 152427237248, 152614152960, 152796016896, 152972829056, 153144589440, 153311298048, 153472954880, 153629559936, 153781113216,
  153927614720, 154069064448, 154205462400, 154336808576, 154463102976, 154584345600, 154700536448, 154811675520, 154917762816, 155018798336,
  155114782080, 155205714048, 155291594240, 155372422656, 155448199296, 155518924160, 155584597248, 155645218560, 155700788096, 155751305856,
  155796771840, 155837186048, 155872548480, 155902859136, 155928118016, 155948325120, 155963480448, 155973584000, 155978635776, 155978635776,
  155973584000, 155963480448, 155948325120, 155928118016, 155902859136, 155872548480, 155837186048, 155796771840, 155751305856, 155700788096,
  155645218560, 155584597248, 155518924160, 155448199296, 155372422656, 155291594240, 155205714048, 155114782080, 155018798336, 154917762816,
  154811675520, 154700536448, 154584345600, 154463102976, 154336808576, 154205462400, 154069064448, 153927614720, 153781113216, 153629559936,
  153472954880, 153311298048, 153144589440, 152972829056, 152796016896, 152614152960, 152427237248, 152235269760, 152038250496, 151836179456,
  151629056640, 151416882048, 151199655680, 150977377536, 150750047616, 150517665920, 150280232448, 150037747200, 149790210176, 149537621376,
  149279980800, 149017288448, 148749544320, 148476748416, 148198900736, 147916001280, 147628050048, 147335047040, 147036992256, 146733885696,
  146425727360, 146112517248, 145794255360, 145470941696, 145142576256, 144809159040, 144470690048, 144127169280, 143778596736, 143424972416,
  143066296320, 142702568448, 142333788800, 141959957376, 141581074176, 141197139200, 140808152448, 140414113920, 140015023616, 139610881536,
  139201687680, 138787442048, 138368144640, 137943795456, 137514394496, 137079941760, 136640437248, 136195880960, 135746272896, 135291613056,
  134831901440, 134367138048, 133897322880, 133422455936, 132942537216, 132457566720, 131967544448, 131472470400, 130972344576, 130467166976,
  129956937600, 129441656448, 128921323520, 128395938816, 127865502336, 127330014080, 126789474048, 126243882240, 125693238656, 125137543296,
  124576796160, 124010997248, 123440146560, 122864244096, 122283289856, 121697283840, 121106226048, 120510116480, 119908955136, 119302742016,
  118691477120, 118075160448, 117453792000, 116827371776, 116195899776, 115559376000, 114917800448, 114271173120, 113619494016, 112962763136,
  112300980480, 111634146048, 110962259840, 110285321856, 109603332096, 108916290560, 108224197248, 107527052160, 106824855296, 106117606656,
  105405306240, 104687954048, 103965550080, 103238094336, 102505586816, 101768027520, 101025416448, 100277753600, 99525038976, 98767272576,
  98004454400, 97236584448, 96463662720, 95685689216, 94902663936, 94114586880, 93321458048, 92523277440, 91720045056, 90911760896,
  90098424960, 89280037248, 88456597760, 87628106496, 86794563456, 85955968640, 85112322048, 84263623680, 83409873536, 82551071616,
  81687217920, 80818312448, 79944355200, 79065346176, 78181285376, 77292172800, 76398008448, 75498792320, 74594524416, 73685204736,
  72770833280, 71851410048, 70926935040, 69997408256, 69062829696, 68123199360, 67178517248, 66228783360, 65273997696, 64314160256,
  63349271040, 62379330048, 61404337280, 60424292736, 59439196416, 58449048320, 57453848448, 56453596800, 55448293376, 54437938176,
  53422531200, 52402072448, 51376561920, 50345999616, 49310385536, 48269719680, 47224002048, 46173232640, 45117411456, 44056538496,
  42990613760, 41919637248, 40843608960, 39762528896, 38676397056, 37585213440, 36488978048, 35387690880, 34281351936, 33169961216,
  32053518720, 30932024448, 29805478400, 28673880576, 27537230976, 26395529600, 25248776448, 24096971520, 22940114816, 21778206336,
  20611246080, 19439234048, 18262170240, 17080054656, 15892887296, 14700668160, 13503397248, 12301074560, 11093700096, 9881273856,
  8663795840, 7441266048, 6213684480, 4981051136, 3743366016, 2500629120, 1252840448, 0]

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
[0, 179589119, 358458473, 536608043, 714037810, 890747756, 1066737864, 1242008119, 1416558505, 1590389008,
  1763499616, 1935890316, 2107561098, 2278511952, 2448742870, 2618253845, 2787044871, 2955115944, 3122467061, 3289098220,
  3455009421, 3620200665, 3784671954, 3948423292, 4111454685, 4273766141, 4435357668, 4596229276, 4756380976, 4915812782,
  5074524709, 5232516772, 5389788990, 5546341381, 5702173966, 5857286767, 6011679807, 6165353111, 6318306704, 6470540614,
  6622054868, 6772849497, 6922924530, 7072280000, 7220915939, 7368832380, 7516029358, 7662506909, 7808265068, 7953303872,
  8097623359, 8241223567, 8384104534, 8526266300, 8667708904, 8808432385, 8948436783, 9087722139, 9226288492, 9364135882,
  9501264348, 9637673930, 9773364667, 9908336597, 10042589758, 10176124187, 10308939921, 10441036994, 10572415441, 10703075295,
  10833016587, 10962239347, 11090743603, 11218529382, 11345596709, 11471945606, 11597576093, 11722488188, 11846681905, 11970157257,
  12092914254, 12214952901, 12336273201, 12456875152, 12576758750, 12695923986, 12814370847, 12932099314, 13049109365, 13165400973,
  13280974104, 13395828720, 13509964775, 13623382219, 13736080994, 13848061035, 13959322270, 14069864618, 14179687992, 14288792295,
  14397177420, 14504843251, 14611789662, 14718016516, 14823523664, 14928310944, 15032378182, 15135725190, 15238351763, 15340257681,
  15441442705, 15541906615, 15641649210, 15740670305, 15838969731, 15936547336, 16033402983, 16129536556, 16224947950, 16319637074,
  16413603852, 16506848222, 16599370135, 16691169556, 16782246463, 16872600846, 16962232707, 17051142059, 17139328928, 17226793349,
  17313535369, 17399555046, 17484852445, 17569427642, 17653280723, 17736411781, 17818820918, 17900508244, 17981473876, 18061717939,
  18141240565, 18220041892, 18298122065, 18375481235, 18452119557, 18528037192, 18603234306, 18677711069, 18751467656, 18824504244,
  18896821015, 18968418158, 19039295876, 19109454371, 19178893849, 19247614515, 19315616575, 19382900235, 19449465702, 19515313180,
  19580442879, 19644855007, 19708549770, 19771527371, 19833788011, 19895331888, 19956159197, 20016270129, 20075664871, 20134343606,
  20192306512, 20249553763, 20306085527, 20361901966, 20417003236, 20471389487, 20525060865, 20578017510, 20630259552, 20681787114,
  20732600309, 20782699241, 20832084006, 20880754688, 20928711362, 20975954091, 21022482926, 21068297907, 21113399062, 21157786405,
  21201459937, 21244419646, 21286665507, 21328197476, 21369015496, 21409119492, 21448509373, 21487185031, 21525146337, 21562393147,
  21598925294, 21634742592, 21669844834, 21704231791, 21737903212, 21770858821, 21803098318, 21834621377, 21865427646, 21895516745,
  21924888267, 21953541773, 21981476796, 22008692835, 22035189356, 22060965790, 22086021531, 22110355935, 22133968316, 22156857948,
  22179024060, 22200465834, 22221182405, 22241172856, 22260436216, 22278971457, 22296777490, 22313853160, 22330197246, 22345808451,
  22360685401, 22374826637, 22388230607, 22400895660, 22412820035, 22424001851, 22434439091, 22444129585, 22453070989, 22461260749,
  22468700987, 22475393871, 22481341449, 22486545608, 22491008280, 22494731361, 22497717430, 22499967705, 22501484013, 22502268143,
  22502321847, 22501646840, 22500244800, 22498117366, 22495266141, 22491692645, 22487398405, 22482384912, 22476653618, 22470205939,
  22463043250, 22455166843, 22446578019, 22437278040, 22427268130, 22416549475, 22405123172, 22392990329, 22380152016, 22366609262,
  22352363057, 22337414352, 22321764057, 22305413043, 22288362086, 22270611976, 22252163462, 22233017251, 22213174009, 22192634360,
  22171399561, 22149471384, 22126850195, 22103536429, 22079530363, 22054832228, 22029442330, 22003360810, 21976587764, 21949123971,
  21920969427, 21892124080, 21862587830, 21832360529, 21801441979, 21769831932, 21737530222, 21704536498, 21670850356, 21636471340,
  21601399079, 21565633006, 21529172499, 21492017024, 21454165842, 21415618600, 21376374587, 21336432879, 21295792490, 21254452371,
  21212411408, 21169668581, 21126222639, 21082072263, 21037216062, 20991652572, 20945380429, 20898398015, 20850703636, 20802295515,
  20753172057, 20703331456, 20652771415, 20601489968, 20549484960, 20496753967, 20443294782, 20389104754, 20334181523, 20278522175,
  20222123983, 20164984019, 20107099216, 20048466410, 19989082273, 19928943308, 19868045898, 19806386274, 19743960506, 19680764513,
  19616793995, 19552044656, 19486511806, 19420190547, 19353075760, 19285162091, 19216443934, 19146915418, 19076570384, 19005402371,
  18933404587, 18860569974, 18786890975, 18712359617, 18636967472, 18560705611, 18483564553, 18405534210, 18326603813, 18246761865,
  18165995948, 18084292656, 18001637438, 17918014398, 17833406049, 17747792949, 17661153255, 17573462057, 17484689657, 17395441609,
  17305725835, 17215528956, 17124831987, 17033642871, 16941958726, 16849870248, 16757203136, 16664037676, 16570370857, 16476199626,
  16381520887, 16286331502, 16190628290, 16094408024, 15997661530, 15900391395, 15802594250, 15704266679, 15605405214, 15506006335,
  15406060281, 15305569624, 15204530682, 15102939730, 15000792960, 14898080050, 14794803559, 14690959523, 14586543886, 14481552540,
  14375981310, 14269825953, 14163082152, 14055738593, 13947797750, 13839255084, 13730105976, 13620345726, 13509969553, 13399060363,
  13287686534, 13175666727, 13063010555, 12949697739, 12835722779, 12721095462, 12605794700, 12489814699, 12373244577, 12255983140,
  12138024209, 12019361506, 11899988595, 11779898920, 11659085803, 11537559542, 11415295975, 11292287980, 11168528241, 11044027312,
  10918759514, 10792717057, 10665910648, 10538313350, 10409974356, 10280846807, 10150902448, 10020132273, 9888527004, 9756077145,
  9622793806, 9488646076, 9353623673, 9217716057, 9080912347, 8943223855, 8804616566, 8665078625, 8524597843, 8383195962,
  8240843832, 8097476070, 7953133224, 7807788822, 7661405749, 7514009864, 7365541007, 7216034602, 7065416253, 6913707162,
  6760878537, 6606909556, 6451784308, 6295478520, 6137966715, 5979229995, 5819244726, 5657986409, 5495431318, 5331547144,
  5166329849, 4999724103, 4831698078, 4662218214, 4491248778, 4318751575, 4144686826, 3969010975, 3791678597, 3612640353,
  3431854797, 3249250065, 3064764358, 2878330649, 2689875415, 2499317967, 2306569879, 2111532591, 1914100541, 1714142635,
  1511517909, 1306064259, 1097592101, 885878913, 670653035, 451582688, 228247407, 0]

private def eVec130 : List Nat :=
[0, 9425242, 18816428, 28173276, 37495509, 46782852, 56035033, 65251781, 74432830, 83577914,
  92686771, 101759141, 110794768, 119793397, 128754776, 137678656, 146564790, 155412934, 164222846, 172994288,
  181727024, 190420819, 199075443, 207690667, 216266265, 224802014, 233297694, 241753085, 250167973, 258542144,
  266875389, 275167499, 283418270, 291627498, 299794983, 307920529, 316003940, 324045023, 332043589, 339999451,
  347912424, 355782325, 363608975, 371392196, 379131815, 386827658, 394479557, 402087343, 409650853, 417169923,
  424644395, 432074111, 439458915, 446798657, 454093185, 461342352, 468546014, 475704026, 482816250, 489882546,
  496902781, 503876819, 510804531, 517685788, 524520464, 531308435, 538049580, 544743779, 551390916, 557990875,
  564543546, 571048817, 577506581, 583916733, 590279168, 596593787, 602860490, 609079180, 615249763, 621372148,
  627446242, 633471960, 639449214, 645377922, 651258001, 657089372, 662871957, 668605683, 674290474, 679926261,
  685512973, 691050544, 696538909, 701978005, 707367770, 712708146, 717999075, 723240503, 728432376, 733574642,
  738667254, 743710162, 748703322, 753646690, 758540223, 763383884, 768177632, 772921432, 777615249, 782259051,
  786852807, 791396490, 795890075, 800333543, 804726874, 809070056, 813363077, 817605930, 821798609, 825941114,
  830033444, 834075605, 838067604, 842009450, 845901157, 849742740, 853534217, 857275609, 860966941, 864608237,
  868199527, 871740843, 875232218, 878673688, 882065291, 885407070, 888699067, 891941327, 895133899, 898276833,
  901370180, 904413996, 907408336, 910353259, 913248825, 916095098, 918892141, 921640022, 924338807, 926988568,
  929589376, 932141306, 934644432, 937098832, 939504585, 941861772, 944170474, 946430776, 948642763, 950806522,
  952922142, 954989713, 957009326, 958981074, 960905051, 962781353, 964610078, 966391323, 968125188, 969811775,
  971451185, 973043521, 974588889, 976087395, 977539145, 978944247, 980302811, 981614946, 982880765, 984100379,
  985273902, 986401449, 987483134, 988519074, 989509386, 990454188, 991353600, 992207741, 993016731, 993780693,
  994499748, 995174021, 995803633, 996388711, 996929380, 997425765, 997877993, 998286193, 998650491, 998971016,
  999247898, 999481267, 999671254, 999817988, 999921602, 999982229, 1000000000, 999975049, 999907509, 999797516,
  999645202, 999450704, 999214156, 998935695, 998615457, 998253578, 997850195, 997405447, 996919470, 996392403,
  995824384, 995215551, 994566044, 993876002, 993145564, 992374870, 991564061, 990713275, 989822655, 988892339,
  987922470, 986913188, 985864634, 984776950, 983650277, 982484757, 981280532, 980037743, 978756533, 977437043,
  976079568, 974684400, 973251829, 971782143, 970275628, 968732566, 967153239, 965537926, 963886903, 962200446,
  960478826, 958722314, 956931180, 955105688, 953246104, 951352689, 949425704, 947465407, 945472054, 943445900,
  941387197, 939296195, 937173142, 935018286, 932831871, 930614139, 928365332, 926085689, 923775446, 921434840,
  919064103, 916663468, 914233164, 911773420, 909284462, 906766515, 904219802, 901644544, 899040961, 896409270,
  893749688, 891062430, 888347708, 885605733, 882836716, 880040864, 877218383, 874369479, 871494355, 868593212,
  865666250, 862713669, 859735665, 856732434, 853704170, 850651065, 847573310, 844471096, 841344610, 838194038,
  835019567, 831821381, 828599660, 825354587, 822086342, 818795101, 815481043, 812144343, 808785175, 805403712,
  802000125, 798574584, 795127259, 791658317, 788167924, 784656245, 781123445, 777569684, 773995126, 770399929,
  766784252, 763148254, 759492090, 755815915, 752119883, 748404148, 744668860, 740914171, 737140228, 733347181,
  729535176, 725704360, 721854876, 717986869, 714100481, 710195853, 706273126, 702332439, 698373930, 694397736,
  690403993, 686392836, 682364399, 678318816, 674256217, 670176734, 666080497, 661967635, 657838275, 653692544,
  649530569, 645352473, 641158383, 636948419, 632722705, 628481361, 624224509, 619952266, 615664752, 611362083,
  607044377, 602711750, 598364315, 594002187, 589625480, 585234304, 580828771, 576408993, 571975078, 567541163,
  563107248, 558673333, 554239418, 549805503, 545371588, 540937673, 536503758, 532069843, 527635928, 523202013,
  518768098, 514334183, 509900268, 505466353, 501032438, 496598523, 492164608, 487730693, 483296778, 478862863,
  474428948, 469995033, 465561118, 461127203, 456693288, 452259373, 447825458, 443391543, 438957628, 434523713,
  430089798, 425655883, 421221968, 416788053, 412354138, 407920223, 403486308, 399052393, 394618478, 390184563,
  385750648, 381316733, 376882818, 372448903, 368014988, 363581073, 359147158, 354713243, 350279328, 345845413,
  341411498, 336977583, 332543668, 328109753, 323675838, 319241923, 314808008, 310374093, 305940178, 301506263,
  297072348, 292638433, 288204518, 283770603, 279336688, 274902773, 270468858, 266034943, 261601028, 257167113,
  252733198, 248299283, 243865368, 239431453, 234997538, 230563623, 226129708, 221695793, 217261878, 212827963,
  208394048, 203960133, 199526218, 195092303, 190658388, 186224472, 181790556, 177356640, 172922724, 168488808,
  164054892, 159620976, 155187060, 150753144, 146319228, 141885312, 137451396, 133017480, 128583564, 124149648,
  119715732, 115281816, 110847900, 106413984, 101980068, 97546152, 93112236, 88678320, 84244404, 79810488,
  75376572, 70942656, 66508740, 62074824, 57640908, 53206992, 48773076, 44339160, 39905244, 35471328,
  31037412, 26603496, 22169580, 17735664, 13301748, 8867832, 4433916, 0]

private def u130 : List Nat :=
[0, 179589120, 358458474, 536608044, 714037811, 890747757, 1066737865, 1242008120, 1416558506, 1590389009,
  1763499617, 1935890317, 2107561099, 2278511953, 2448742871, 2618253846, 2787044872, 2955115945, 3122467062, 3289098221,
  3455009422, 3620200666, 3784671955, 3948423293, 4111454686, 4273766142, 4435357669, 4596229277, 4756380977, 4915812783,
  5074524710, 5232516773, 5389788991, 5546341382, 5702173967, 5857286768, 6011679808, 6165353112, 6318306705, 6470540615,
  6622054869, 6772849498, 6922924531, 7072280001, 7220915940, 7368832381, 7516029359, 7662506910, 7808265069, 7953303873,
  8097623360, 8241223568, 8384104535, 8526266301, 8667708905, 8808432386, 8948436784, 9087722140, 9226288493, 9364135883,
  9501264349, 9637673931, 9773364668, 9908336598, 10042589759, 10176124188, 10308939922, 10441036995, 10572415442, 10703075296,
  10833016588, 10962239348, 11090743604, 11218529383, 11345596710, 11471945607, 11597576094, 11722488189, 11846681906, 11970157258,
  12092914255, 12214952902, 12336273202, 12456875153, 12576758751, 12695923987, 12814370848, 12932099315, 13049109366, 13165400974,
  13280974105, 13395828721, 13509964776, 13623382220, 13736080995, 13848061036, 13959322271, 14069864619, 14179687993, 14288792296,
  14397177421, 14504843252, 14611789663, 14718016517, 14823523665, 14928310945, 15032378183, 15135725191, 15238351764, 15340257682,
  15441442706, 15541906616, 15641649211, 15740670306, 15838969732, 15936547337, 16033402984, 16129536557, 16224947951, 16319637075,
  16413603853, 16506848223, 16599370136, 16691169557, 16782246464, 16872600847, 16962232708, 17051142060, 17139328929, 17226793350,
  17313535370, 17399555047, 17484852446, 17569427643, 17653280724, 17736411782, 17818820919, 17900508245, 17981473877, 18061717940,
  18141240566, 18220041893, 18298122066, 18375481236, 18452119558, 18528037193, 18603234307, 18677711070, 18751467657, 18824504245,
  18896821016, 18968418159, 19039295877, 19109454372, 19178893850, 19247614516, 19315616576, 19382900236, 19449465703, 19515313181,
  19580442880, 19644855008, 19708549771, 19771527372, 19833788012, 19895331889, 19956159198, 20016270130, 20075664872, 20134343607,
  20192306513, 20249553764, 20306085528, 20361901967, 20417003237, 20471389488, 20525060866, 20578017511, 20630259553, 20681787115,
  20732600310, 20782699242, 20832084007, 20880754689, 20928711363, 20975954092, 21022482927, 21068297908, 21113399063, 21157786406,
  21201459938, 21244419647, 21286665508, 21328197477, 21369015497, 21409119493, 21448509374, 21487185032, 21525146338, 21562393148,
  21598925295, 21634742593, 21669844835, 21704231792, 21737903213, 21770858822, 21803098319, 21834621378, 21865427647, 21895516746,
  21924888268, 21953541774, 21981476797, 22008692836, 22035189357, 22060965791, 22086021532, 22110355936, 22133968317, 22156857949,
  22179024061, 22200465835, 22221182406, 22241172857, 22260436217, 22278971458, 22296777491, 22313853161, 22330197247, 22345808452,
  22360685402, 22374826638, 22388230608, 22400895661, 22412820036, 22424001852, 22434439092, 22444129586, 22453070990, 22461260750,
  22468700988, 22475393872, 22481341450, 22486545609, 22491008281, 22494731362, 22497717431, 22499967706, 22501484014, 22502268144,
  22502321848, 22501646841, 22500244801, 22498117367, 22495266142, 22491692646, 22487398406, 22482384913, 22476653619, 22470205940,
  22463043251, 22455166844, 22446578020, 22437278041, 22427268131, 22416549476, 22405123173, 22392990330, 22380152017, 22366609263,
  22352363058, 22337414353, 22321764058, 22305413044, 22288362087, 22270611977, 22252163463, 22233017252, 22213174010, 22192634361,
  22171399562, 22149471385, 22126850196, 22103536430, 22079530364, 22054832229, 22029442331, 22003360811, 21976587765, 21949123972,
  21920969428, 21892124081, 21862587831, 21832360530, 21801441980, 21769831933, 21737530223, 21704536499, 21670850357, 21636471341,
  21601399080, 21565633007, 21529172500, 21492017025, 21454165843, 21415618601, 21376374588, 21336432880, 21295792491, 21254452372,
  21212411409, 21169668582, 21126222640, 21082072264, 21037216063, 20991652573, 20945380430, 20898398016, 20850703637, 20802295516,
  20753172058, 20703331457, 20652771416, 20601489969, 20549484961, 20496753968, 20443294783, 20389104755, 20334181524, 20278522176,
  20222123984, 20164984020, 20107099217, 20048466411, 19989082274, 19928943309, 19868045899, 19806386275, 19743960507, 19680764514,
  19616793996, 19552044657, 19486511807, 19420190548, 19353075761, 19285162092, 19216443935, 19146915419, 19076570385, 19005402372,
  18933404588, 18860569975, 18786890976, 18712359618, 18636967473, 18560705612, 18483564554, 18405534211, 18326603814, 18246761866,
  18165995949, 18084292657, 18001637439, 17918014399, 17833406050, 17747792950, 17661153256, 17573462058, 17484689658, 17395441610,
  17305725836, 17215528957, 17124831988, 17033642872, 16941958727, 16849870249, 16757203137, 16664037677, 16570370858, 16476199627,
  16381520888, 16286331503, 16190628291, 16094408025, 15997661531, 15900391396, 15802594251, 15704266680, 15605405215, 15506006336,
  15406060282, 15305569625, 15204530683, 15102939731, 15000792961, 14898080051, 14794803560, 14690959524, 14586543887, 14481552541,
  14375981311, 14269825954, 14163082153, 14055738594, 13947797751, 13839255085, 13730105977, 13620345727, 13509969554, 13399060364,
  13287686535, 13175666728, 13063010556, 12949697740, 12835722780, 12721095463, 12605794701, 12489814700, 12373244578, 12255983141,
  12138024210, 12019361507, 11899988596, 11779898921, 11659085804, 11537559543, 11415295976, 11292287981, 11168528242, 11044027313,
  10918759515, 10792717058, 10665910649, 10538313351, 10409974357, 10280846808, 10150902449, 10020132274, 9888527005, 9756077146,
  9622793807, 9488646077, 9353623674, 9217716058, 9080912348, 8943223856, 8804616567, 8665078626, 8524597844, 8383195963,
  8240843833, 8097476071, 7953133225, 7807788823, 7661405750, 7514009865, 7365541008, 7216034603, 7065416254, 6913707163,
  6760878538, 6606909557, 6451784309, 6295478521, 6137966716, 5979229996, 5819244727, 5657986410, 5495431319, 5331547145,
  5166329850, 4999724104, 4831698079, 4662218215, 4491248779, 4318751576, 4144686827, 3969010976, 3791678598, 3612640354,
  3431854798, 3249250066, 3064764359, 2878330650, 2689875416, 2499317968, 2306569880, 2111532592, 1914100542, 1714142636,
  1511517910, 1306064260, 1097592102, 885878914, 670653036, 451582689, 228247408, 0]

private def c171_out : List Nat :=
[0, 151425718, 302243374, 452452889, 602054193, 751047222, 899431919, 1047208235, 1194376127, 1340935559,
  1486886501, 1632228929, 1776962825, 1921088178, 2064604984, 2207513245, 2349812967, 2491504161, 2632586846, 2773061043,
  2912926780, 3052184089, 3190833007, 3328873575, 3466305839, 3603129848, 3739345657, 3874953323, 4009952908, 4144344478,
  4278128103, 4411303855, 4543871811, 4675832050, 4807184654, 4937929710, 5068067307, 5197597535, 5326520487, 5454836259,
  5582544949, 5709646657, 5836141485, 5962029537, 6087310918, 6211985735, 6336054096, 6459516112, 6582371893, 6704621551,
  6826265200, 6947302952, 7067734922, 7187561224, 7306781973, 7425397285, 7543407274, 7660812055, 7777611743, 7893806453,
  8009396298, 8124381392, 8238761847, 8352537775, 8465709285, 8578276487, 8690239489, 8801598397, 8912353315, 9022504349,
  9132051608, 9240995199, 9349335226, 9457071790, 9564204989, 9670734918, 9776661669, 9881985329, 9986705986, 10090823723,
  10194338619, 10297250748, 10399560180, 10501266981, 10602371211, 10702872926, 10802772176, 10902069007, 11000763458, 11098855563,
  11196345350, 11293232841, 11389518053, 11485200995, 11580281671, 11674760080, 11768636212, 11861910050, 11954581570, 12046650740,
  12138117519, 12228981858, 12319243700, 12408902979, 12497959619, 12586413535, 12674264633, 12761512809, 12848157947, 12934199923,
  13019638602, 13104473836, 13188705467, 13272333325, 13355357226, 13437776975, 13519592363, 13600803169, 13681409156, 13761410075,
  13840805660, 13919595632, 13997779695, 14075357537, 14152328829, 14228693226, 14304450363, 14379599857, 14454141306, 14528074289,
  14601398364, 14674113067, 14746217913, 14817712393, 14888595974, 14958868097, 15028528178, 15097575604, 15166009735, 15233829900,
  15301035398, 15367625494, 15433599418, 15498956364, 15563695487, 15627815901, 15691316677, 15754196838, 15816455359, 15878091162,
  15939103110, 15999490005, 16059250580, 16118383493, 16176887319, 16234760540, 16292001529, 16348608530, 16404582992, 16459926347,
  16514640007, 16568725727, 16622185410, 16675020397, 16727232009, 16778821524, 16829790227, 16880139386, 16929870248, 16978984044,
  17027481959, 17075365186, 17122634901, 17169292259, 17215338399, 17260774413, 17305601349, 17349820290, 17393432354, 17436438532,
  17478839770, 17520637104, 17561831523, 17602424027, 17642415736, 17681807555, 17720600340, 17758794959, 17796392317, 17833393242,
  17869798544, 17905609013, 17940825420, 17975448517, 18009479067, 18042917813, 18075765448, 18108022647, 18139690094, 18170768454,
  18201258436, 18231160664, 18260475650, 18289203947, 18317346089, 18344903138, 18371875130, 18398262569, 18424065940, 18449285706,
  18473922311, 18497976176, 18521447702, 18544337269, 18566645200, 18588371832, 18609517481, 18630082440, 18650066980, 18669471351,
  18688295743, 18706540361, 18724205386, 18741290978, 18757797272, 18773724342, 18789072278, 18803841145, 18818030984, 18831641812,
  18844673621, 18857126379, 18869000028, 18880294445, 18891009521, 18901145123, 18910701090, 18919677235, 18928073344, 18935889689,
  18943126940, 18949784704, 18955862645, 18961360311, 18966277220, 18970612950, 18974366959, 18977538673, 18980128044, 18982134431,
  18983557161, 18984395528, 18984648793, 18984316183, 18983396890, 18981890171, 18979795146, 18977110898, 18973836474, 18969970986,
  18965513403, 18960462654, 18954817736, 18948577495, 18941741070, 18934307333, 18926274996, 18917642726, 18908409144, 18898572823,
  18888132410, 18877086377, 18865433147, 18853171089, 18840298519, 18826813828, 18812715218, 18798000831, 18782668750, 18766717196,
  18750144229, 18732947538, 18715125063, 18696674601, 18677593745, 18657880252, 18637531541, 18616545254, 18594918610, 18572648969,
  18549733537, 18526169415, 18501953629, 18477083078, 18451554531, 18425364665, 18398510038, 18370987085, 18342792122, 18313921298,
  18284370761, 18254136356, 18223213767, 18191598507, 18159285905, 18126271094, 18092549002, 18058114332, 18022961550, 17987084868,
  17950478286, 17913135419, 17875049558, 17836213639, 17796620209, 17756261385, 17715128811, 17673213602, 17630506305, 17586996753,
  17542674010, 17497526253, 17451540613, 17404702986, 17356997749, 17308407411, 17258912080, 17208487820, 17157677491, 17106479361,
  17054891690, 17002974317, 16950754487, 16898137780, 16845122393, 16791702237, 16737879738, 16683653036, 16629020250, 16573979480,
  16518524419, 16462657518, 16406376817, 16349680333, 16292566065, 16235027468, 16177057911, 16118664438, 16059854175, 16000606510,
  15940914585, 15880794948, 15820240706, 15759254399, 15697857717, 15636014884, 15573718756, 15510971824, 15447781517, 15384135629,
  15320031730, 15255467351, 15190440015, 15124947203, 15058991468, 14992570262, 14925675831, 14858305519, 14790461914, 14722142327,
  14653354679, 14584085587, 14514316064, 14444054050, 14373296661, 14302134589, 14230393531, 14158153770, 14085412292, 14012166040,
  13938411917, 13864146781, 13789367447, 13714070685, 13638247318, 13561899929, 13485025147, 13407619551, 13329679671, 13251201983,
  13172176722, 13092606456, 13012487500, 12931816125, 12850588519, 12768794355, 12686436189, 12603510052, 12520011885, 12435937575,
  12351282942, 12266043739, 12180215645, 12093787340, 12006761293, 11919132961, 11830897720, 11742050865, 11652587610, 11562590855,
  11472128973, 11381020619, 11289275400, 11196873032, 11103808008, 11010090109, 10915698241, 10820626604, 10724964308, 10628610154,
  10531557954, 10433801425, 10335334122, 10236149482, 10136240819, 10035618424, 9934258125, 9832152793, 9729295103, 9625695601,
  9521328597, 9416186292, 9310279385, 9203580928, 9096140103, 8987910041, 8878862476, 8768988390, 8658278494, 8546723280,
  8434333845, 8321079264, 8206949243, 8091933228, 7976020323, 7859221825, 7741503704, 7622854088, 7503260772, 7382745480,
  7261279043, 7138796060, 7015337059, 6890875546, 6765374386, 6638859414, 6511270447, 6382642884, 6252902303, 6122069878,
  5990116788, 5857022180, 5722770112, 5587336276, 5450695159, 5312827825, 5173710599, 5033318938, 4891629072, 4748608640,
  4604253553, 4458508423, 4311341360, 4162718740, 4012604757, 3860961139, 3707748021, 3552921755, 3396436813, 3238243743,
  3078300973, 2916536500, 2752888366, 2587289364, 2419665768, 2249936652, 2078013315, 1903796871, 1727181368, 1548035235,
  1366216909, 1181563520, 993884460, 802955775, 608503657, 410192745, 207595411, 0]

private def c172_m0 : List Nat :=
[0, 148487126, 296379983, 443678562, 590382858, 736492872, 882008612, 1026930089, 1171257321, 1314990331,
  1458129147, 1600673802, 1742624334, 1883980787, 2024743209, 2164911652, 2304486172, 2443466830, 2581853690, 2719646820,
  2856846292, 2993452181, 3129464566, 3264883529, 3399709156, 3533941535, 3667580757, 3800626917, 3933080111, 4064940440,
  4196208006, 4326882913, 4456965267, 4586455180, 4715352762, 4843658126, 4971371386, 5098492658, 5225022059, 5350959707,
  5476305723, 5601060228, 5725223343, 5848795191, 5971775896, 6094165582, 6215964373, 6337172394, 6457789770, 6577816626,
  6697253087, 6816099278, 6934355323, 7052021346, 7169097471, 7285583820, 7401480515, 7516787676, 7631505424, 7745633876,
  7859173150, 7972123362, 8084484625, 8196257051, 8307440751, 8418035832, 8528042400, 8637460562, 8746290428, 8854532103,
  8962185691, 9069251291, 9175729000, 9281618910, 9386921110, 9491635685, 9595762719, 9699302290, 9802254473, 9904619338,
  10006396949, 10107587366, 10208190643, 10308206829, 10407635968, 10506478098, 10604733250, 10702401450, 10799482718, 10895977067,
  10991884505, 11087205031, 11181938640, 11276085319, 11369645050, 11462617804, 11555003546, 11646802232, 11738013810, 11828638219,
  11918675390, 12008125243, 12096987691, 12185262635, 12272949968, 12360049572, 12446561318, 12532485068, 12617820672, 12702567969,
  12786726785, 12870296935, 12953278221, 13035670433, 13117473347, 13198686725, 13279310316, 13359343854, 13438787058, 13517639632,
  13595901265, 13673571628, 13750650376, 13827137146, 13903031558, 13978333212, 14053041690, 14127156554, 14200677344, 14273603581,
  14345934762, 14417670361, 14488809828, 14559352589, 14629298041, 14698645556, 14767394477, 14835544116, 14903093756, 14970042645,
  15036389997, 15102134991, 15167276765, 15231814418, 15295747005, 15359073535, 15421792968, 15483904211, 15545406114, 15606297464,
  15666576982, 15726243315, 15785295025, 15843730583, 15901548353, 15958746569, 16015326599, 16071289793, 16126637482, 16181370980,
  16235491941, 16289002168, 16341902904, 16394195375, 16445880764, 16496960261, 16547435039, 16597306253, 16646575040, 16695242493,
  16743309714, 16790777788, 16837647780, 16883920739, 16929597668, 16974679528, 17019167313, 17063062054, 17106364656, 17149075979,
  17191196974, 17232728546, 17273671610, 17314027202, 17353796143, 17392979209, 17431577184, 17469590893, 17507021084, 17543868487,
  17580133813, 17615817754, 17650920985, 17685444190, 17719388035, 17752753137, 17785540094, 17817749516, 17849381993, 17880438158,
  17910918563, 17940823646, 17970153888, 17998909752, 18027092224, 18054701271, 18081737328, 18108200809, 18134092109, 18159411601,
  18184159639, 18208336555, 18231942662, 18254978217, 18277443491, 18299338732, 18320664169, 18341420008, 18361606434, 18381223574,
  18400271570, 18418750540, 18436660580, 18454001765, 18470774108, 18486977637, 18502612357, 18517678249, 18532175271, 18546103356,
  18559462413, 18572252327, 18584472917, 18596124018, 18607205439, 18617716964, 18627658350, 18637029328, 18645830113, 18654061316,
  18661722489, 18668813244, 18675333077, 18681281455, 18686657904, 18691461830, 18695692611, 18699350144, 18702433740, 18704942678,
  18706876203, 18708233528, 18709013833, 18709216264, 18708840030, 18707884205, 18706347828, 18704229900, 18701529489, 18698245519,
  18694376876, 18689922513, 18684881234, 18679252135, 18673034045, 18666225635, 18658825533, 18650832319, 18642244526, 18633060761,
  18623279460, 18612899006, 18601917732, 18590333917, 18578145915, 18565351892, 18551949955, 18537938153, 18523314671, 18508077535,
  18492224403, 18475753181, 18458661635, 18440947327, 18422607983, 18403640993, 18384043968, 18363814099, 18342948718, 18321445005,
  18299300034, 18276510804, 18253074189, 18228986935, 18204245695, 18178847004, 18152787276, 18126062806, 18098669723, 18070604154,
  18041861928, 18012438712, 17982330002, 17951531113, 17920037165, 17887843073, 17854943530, 17821332993, 17787005665, 17751955541,
  17716176232, 17679661026, 17642402859, 17604394280, 17565627410, 17526093900, 17485784876, 17444690899, 17402801819, 17360106723,
  17316593815, 17272250258, 17227061988, 17181013431, 17134087154, 17086263339, 17037518145, 16988388586, 16938872958, 16888969529,
  16838676559, 16788053887, 16737128759, 16685806754, 16634086068, 16581960614, 16529432816, 16476500815, 16423162730, 16369416662,
  16315256303, 16260684104, 16205698104, 16150296322, 16094476755, 16038232859, 15981558004, 15924459232, 15866943670, 15808990707,
  15750593484, 15691768548, 15632509008, 15572817403, 15512715422, 15452167290, 15391165863, 15329713633, 15267818027, 15205466840,
  15142657642, 15079387965, 15015655331, 14951457220, 14886796187, 14821669682, 14756069952, 14689994341, 14623445437, 14556420551,
  14488927604, 14420953213, 14352478392, 14283511079, 14214048391, 14144181020, 14073734663, 14002789604, 13931342827, 13859391277,
  13786931855, 13713961420, 13640476787, 13566474727, 13491946061, 13416893374, 13341313294, 13265202400, 13188557221, 13111374235,
  13033643675, 12955368111, 12876543857, 12797167183, 12717234278, 12636734816, 12555671351, 12474039916, 12391836450, 12309056841,
  12225696910, 12141752408, 12057219015, 11972085412, 11886354067, 11800020437, 11713079898, 11625527745, 11537359191, 11448657137,
  11359489956, 11269676303, 11179225786, 11088118119, 10996347796, 10903924598, 10810827431, 10717050495, 10622682900, 10527623447,
  10431865948, 10335404120, 10238231518, 10140341579, 10041727618, 9942399924, 9842334327, 9741523696, 9639960707, 9537655906,
  9434583604, 9330736001, 9226123796, 9120720040, 9014573917, 8907638557, 8799885693, 8691306308, 8581891113, 8471630600,
  8360535866, 8248575987, 8135740668, 8022019354, 7907401151, 7791897354, 7675473935, 7558119021, 7439820406, 7320599815,
  7200428079, 7079239797, 6957075497, 6833908686, 6709702227, 6584481957, 6458187692, 6330854831, 6202408952, 6072871229,
  5942212841, 5810412934, 5677455567, 5543316432, 5407970016, 5271397383, 5133574858, 4994477899, 4854082734, 4712357003,
  4569296617, 4424846188, 4278973827, 4131645908, 3982826627, 3832477710, 3680559293, 3527027728, 3371837487, 3214939119,
  3056291051, 2895821279, 2733467847, 2569163547, 2402834653, 2234400239, 2063771604, 1890849861, 1715529059, 1537677627,
  1357154002, 1173795314, 987410955, 797776971, 604619554, 407603343, 206300710, 0]

private def c172_out : List Nat :=
[0, 148486522, 296378779, 443676760, 590380461, 736489884, 882005035, 1026925927, 1171252577, 1314985008,
  1458123248, 1600667329, 1742617291, 1883973177, 2024735035, 2164902917, 2304476879, 2443456982, 2581843290, 2719635872,
  2856834799, 2993440146, 3129451992, 3264870420, 3399695514, 3533927364, 3667566060, 3800611697, 3933064372, 4064924185,
  4196191238, 4326865635, 4456947483, 4586436892, 4715333974, 4843638841, 4971351607, 5098472388, 5225001301, 5350938465,
  5476284000, 5601038027, 5725200668, 5848772045, 5971752282, 6094141503, 6215939833, 6337147396, 6457764318, 6577790723,
  6697226736, 6816072483, 6934328087, 7051993673, 7169069363, 7285555281, 7401451548, 7516758285, 7631475612, 7745603647,
  7859142507, 7972092308, 8084453164, 8196225186, 8307408485, 8418003169, 8528009343, 8637427114, 8746256592, 8854497883,
  8962151090, 9069216313, 9175693648, 9281583188, 9386885021, 9491599232, 9595725905, 9699265119, 9802216949, 9904581464,
  10006358728, 10107548801, 10208151737, 10308167586, 10407596391, 10506438190, 10604693015, 10702360891, 10799441839, 10895935871,
  10991842995, 11087163210, 11181896512, 11276042888, 11369602318, 11462574775, 11554960223, 11646758618, 11737969909, 11828594034,
  11918630924, 12008080500, 12096942674, 12185217348, 12272904414, 12360003754, 12446515240, 12532438733, 12617774083, 12702521129,
  12786679698, 12870249604, 12953230650, 13035622625, 13117425304, 13198638451, 13279261814, 13359295128, 13438738111, 13517590468,
  13595851886, 13673522038, 13750600578, 13827087144, 13902981354, 13978282810, 14052991093, 14127105765, 14200626367, 14273552419,
  14345883418, 14417618838, 14488758130, 14559300718, 14629246001, 14698593350, 14767342108, 14835491588, 14903041071, 14969989807,
  15036337009, 15102081856, 15167223486, 15231760998, 15295693448, 15359019844, 15421739146, 15483850261, 15545352039, 15606243267,
  15666522667, 15726188884, 15785240481, 15843675929, 15901493592, 15958691705, 16015271635, 16071234732, 16126582327, 16181315734,
  16235436607, 16288946749, 16341847403, 16394139795, 16445825108, 16496904532, 16547379239, 16597250385, 16646519107, 16695186498,
  16743253660, 16790721677, 16837591615, 16883864523, 16929541404, 16974623218, 17019110960, 17063005661, 17106308226, 17149019514,
  17191140477, 17232672020, 17273615057, 17313970625, 17353739545, 17392922592, 17431520551, 17469534247, 17506964427, 17543811822,
  17580077142, 17615761080, 17650864310, 17685387516, 17719331365, 17752696473, 17785483439, 17817692872, 17849325363, 17880381544,
  17910861967, 17940767071, 17970097336, 17998853225, 18027035724, 18054644801, 18081680890, 18108144406, 18134035742, 18159355273,
  18184103352, 18208280312, 18231886465, 18254922068, 18277387392, 18299282686, 18320608178, 18341364074, 18361550559, 18381167760,
  18400215819, 18418694854, 18436604962, 18453946216, 18470718630, 18486922232, 18502557027, 18517622997, 18532120098, 18546048264,
  18559407405, 18572197404, 18584418081, 18596069271, 18607150783, 18617662401, 18627603882, 18636974957, 18645775841, 18654007145,
  18661668421, 18668759281, 18675279221, 18681227707, 18686604266, 18691408305, 18695639200, 18699296849, 18702380563, 18704889620,
  18706823266, 18708180714, 18708961144, 18709163701, 18708787595, 18707831900, 18706295655, 18704177860, 18701477584, 18698193751,
  18694325246, 18689871023, 18684829886, 18679200930, 18672982985, 18666174722, 18658774768, 18650781703, 18642194061, 18633010449,
  18623229302, 18612849004, 18601867888, 18590284232, 18578096390, 18565302529, 18551900756, 18537889119, 18523265803, 18508028835,
  18492175872, 18475704822, 18458613449, 18440899315, 18422560147, 18403593334, 18383996487, 18363766798, 18342901599, 18321398069,
  18299253282, 18276464237, 18253027809, 18228940743, 18204199693, 18178801193, 18152741657, 18126017380, 18098624492, 18070559120,
  18041817092, 18012394075, 17982285565, 17951486878, 17919993133, 17887799246, 17854899908, 17821289578, 17786962458, 17751912543,
  17716133445, 17679618451, 17642360497, 17604352132, 17565585477, 17526052184, 17485743378, 17444649620, 17402760761, 17360065887,
  17316553201, 17272209867, 17227021822, 17180973491, 17134047441, 17086223854, 17037478890, 16988349561, 16938834162, 16888930963,
  16838638223, 16788015780, 16737090881, 16685769105, 16634048649, 16581923424, 16529395855, 16476464083, 16423126228, 16369380389,
  16315220259, 16260648289, 16205662519, 16150260966, 16094441629, 16038197963, 15981523337, 15924424795, 15866909463, 15808956729,
  15750559735, 15691735029, 15632475718, 15572784342, 15512682591, 15452134689, 15391133492, 15329681491, 15267786115, 15205435158,
  15142626190, 15079356742, 15015624337, 14951426456, 14886765652, 14821639377, 14756039877, 14689964496, 14623415822, 14556391166,
  14488898449, 14420924288, 14352449696, 14283482613, 14214020155, 14144153014, 14073706887, 14002762057, 13931315510, 13859364189,
  13786904997, 13713934792, 13640450389, 13566448558, 13491920122, 13416867664, 13341287813, 13265177148, 13188532199, 13111349442,
  13033619112, 12955343777, 12876519752, 12797143308, 12717210633, 12636711400, 12555648165, 12474016959, 12391813723, 12309034344,
  12225674642, 12141730370, 12057197206, 11972063832, 11886332716, 11799999315, 11713059005, 11625507081, 11537338757, 11448636933,
  11359469982, 11269656559, 11179206271, 11088098834, 10996328741, 10903905773, 10810808836, 10717032130, 10622664765, 10527605542,
  10431848273, 10335386674, 10238214302, 10140324592, 10041710860, 9942383395, 9842318027, 9741507626, 9639944867, 9537640296,
  9434568223, 9330720849, 9226108873, 9120705347, 9014559453, 8907624322, 8799871687, 8691292532, 8581877567, 8471617284,
  8360522780, 8248563130, 8135728040, 8022006955, 7907388981, 7791885414, 7675462224, 7558107539, 7439809154, 7320588793,
  7200417287, 7079229235, 6957065165, 6833898583, 6709692354, 6584472313, 6458178277, 6330845645, 6202399995, 6072862501,
  5942204342, 5810404665, 5677447528, 5543308623, 5407962437, 5271390034, 5133567739, 4994471009, 4854076074, 4712350573,
  4569290417, 4424840218, 4278968086, 4131640397, 3982821345, 3832472658, 3680554471, 3527023136, 3371833125, 3214934986,
  3056287147, 2895817605, 2733464402, 2569160331, 2402831666, 2234397481, 2063769075, 1890847562, 1715526990, 1537675787,
  1357152392, 1173793934, 987409805, 797776051, 604618864, 407602883, 206300480, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 497 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 367 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 91409013 92117610 1000000 tailC_130_1024 367 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 231080841631 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    231080841631 * 708597 ^ 80 ≤ 1 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 497, (runPrimalTours 497 130 1024 80 (gsInitList180 497)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 497) (b := 130) (epsP := 1024) (s_sub_b := 367) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 91409013) (bp := 92117610) (p := 708597) (q := 1000000)
    (D := 1000000000) (A := 231080841631) (B := 1) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c171_all : runPrimalTours 497 171 44000 5 u130 = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 326) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 497 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 325) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 497 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 325) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 497 172 44000 23 c171_out = c172_out := by
  have ha0 : runPrimalTours 497 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 497 172 44000 23 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 497 172 44000 t c171_out) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 497 172 44000 14 9 c171_out).trans
        ((congrArg (runPrimalTours 497 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 497 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 497 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 148486520 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 497 W14_D_FIN W14_EPS_172 (runCone 497 w14OuterCone c172_out) = 148486520 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 148486520 D24 (835342 * 835342) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 497 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 497 497 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 497 497 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 497, (gsSchedUQ24_180 497 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 497 w14OuterStages = (runPrimalTours 497 172 W14_EPS_172 23 (runPrimalTours 497 171 W14_EPS_172 5 (runPrimalTours 497 130 W14_EPS_PRE 80 (gsInitList180 497)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 497 w14OuterStages = (runPrimalTours 497 172 44000 23 (runPrimalTours 497 171 44000 5 (runPrimalTours 497 130 1024 80 (gsInitList180 497)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 497, (runPrimalTours 497 171 44000 5 (runPrimalTours 497 130 1024 80 (gsInitList180 497))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 497 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 497) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 497) (le_refl 497)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 497) (le_refl 497)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 148486520 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 497 W14_D_FIN W14_EPS_172
            (runCone 497 w14OuterCone (gsSchedUQ24_180 497 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 497 W14_D_FIN W14_EPS_172 (runCone 497 w14OuterCone c172_out) := hmono_n
      _ = 148486520 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((148486520 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((835342 * 835342 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
