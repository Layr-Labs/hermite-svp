import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 370` Hermite Multiplier (`gamma = 27909874 / 1000000 = 27.909874`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x16` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `111701967` (`gamma_exact = 27.909804 <= 27.909874`).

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
def W14_GAMMA_NUM : Nat := 27909874
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 16 W14_EPS_172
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
[0, 932052672, 1859053568, 2781002688, 3697900032, 4609745600, 5516539392, 6418281408, 7314971648, 8206610112,
  9093196800, 9974731712, 10851214848, 11722646208, 12589025792, 13450353600, 14306629632, 15157853888, 16004026368, 16845147072,
  17681216000, 18512233152, 19338198528, 20159112128, 20974973952, 21785784000, 22591542272, 23392248768, 24187903488, 24978506432,
  25764057600, 26544556992, 27320004608, 28090400448, 28855744512, 29616036800, 30371277312, 31121466048, 31866603008, 32606688192,
  33341721600, 34071703232, 34796633088, 35516511168, 36231337472, 36941112000, 37645834752, 38345505728, 39040124928, 39729692352,
  40414208000, 41093671872, 41768083968, 42437444288, 43101752832, 43761009600, 44415214592, 45064367808, 45708469248, 46347518912,
  46981516800, 47610462912, 48234357248, 48853199808, 49466990592, 50075729600, 50679416832, 51278052288, 51871635968, 52460167872,
  53043648000, 53622076352, 54195452928, 54763777728, 55327050752, 55885272000, 56438441472, 56986559168, 57529625088, 58067639232,
  58600601600, 59128512192, 59651371008, 60169178048, 60681933312, 61189636800, 61692288512, 62189888448, 62682436608, 63169932992,
  63652377600, 64129770432, 64602111488, 65069400768, 65531638272, 65988824000, 66440957952, 66888040128, 67330070528, 67767049152,
  68198976000, 68625851072, 69047674368, 69464445888, 69876165632, 70282833600, 70684449792, 71081014208, 71472526848, 71858987712,
  72240396800, 72616754112, 72988059648, 73354313408, 73715515392, 74071665600, 74422764032, 74768810688, 75109805568, 75445748672,
  75776640000, 76102479552, 76423267328, 76739003328, 77049687552, 77355320000, 77655900672, 77951429568, 78241906688, 78527332032,
  78807705600, 79083027392, 79353297408, 79618515648, 79878682112, 80133796800, 80383859712, 80628870848, 80868830208, 81103737792,
  81333593600, 81558397632, 81778149888, 81992850368, 82202499072, 82407096000, 82606641152, 82801134528, 82990576128, 83174965952,
  83354304000, 83528590272, 83697824768, 83862007488, 84021138432, 84175217600, 84324244992, 84468220608, 84607144448, 84741016512,
  84869836800, 84993605312, 85112322048, 85225987008, 85334600192, 85438161600, 85536671232, 85630129088, 85718535168, 85801889472,
  85880192000, 85953442752, 86021641728, 86084788928, 86142884352, 86195928000, 86243919872, 86286859968, 86324748288, 86357584832,
  86385369600, 86408102592, 86425783808, 86438413248, 86445990912, 86448516800, 86445990912, 86438413248, 86425783808, 86408102592,
  86385369600, 86357584832, 86324748288, 86286859968, 86243919872, 86195928000, 86142884352, 86084788928, 86021641728, 85953442752,
  85880192000, 85801889472, 85718535168, 85630129088, 85536671232, 85438161600, 85334600192, 85225987008, 85112322048, 84993605312,
  84869836800, 84741016512, 84607144448, 84468220608, 84324244992, 84175217600, 84021138432, 83862007488, 83697824768, 83528590272,
  83354304000, 83174965952, 82990576128, 82801134528, 82606641152, 82407096000, 82202499072, 81992850368, 81778149888, 81558397632,
  81333593600, 81103737792, 80868830208, 80628870848, 80383859712, 80133796800, 79878682112, 79618515648, 79353297408, 79083027392,
  78807705600, 78527332032, 78241906688, 77951429568, 77655900672, 77355320000, 77049687552, 76739003328, 76423267328, 76102479552,
  75776640000, 75445748672, 75109805568, 74768810688, 74422764032, 74071665600, 73715515392, 73354313408, 72988059648, 72616754112,
  72240396800, 71858987712, 71472526848, 71081014208, 70684449792, 70282833600, 69876165632, 69464445888, 69047674368, 68625851072,
  68198976000, 67767049152, 67330070528, 66888040128, 66440957952, 65988824000, 65531638272, 65069400768, 64602111488, 64129770432,
  63652377600, 63169932992, 62682436608, 62189888448, 61692288512, 61189636800, 60681933312, 60169178048, 59651371008, 59128512192,
  58600601600, 58067639232, 57529625088, 56986559168, 56438441472, 55885272000, 55327050752, 54763777728, 54195452928, 53622076352,
  53043648000, 52460167872, 51871635968, 51278052288, 50679416832, 50075729600, 49466990592, 48853199808, 48234357248, 47610462912,
  46981516800, 46347518912, 45708469248, 45064367808, 44415214592, 43761009600, 43101752832, 42437444288, 41768083968, 41093671872,
  40414208000, 39729692352, 39040124928, 38345505728, 37645834752, 36941112000, 36231337472, 35516511168, 34796633088, 34071703232,
  33341721600, 32606688192, 31866603008, 31121466048, 30371277312, 29616036800, 28855744512, 28090400448, 27320004608, 26544556992,
  25764057600, 24978506432, 24187903488, 23392248768, 22591542272, 21785784000, 20974973952, 20159112128, 19338198528, 18512233152,
  17681216000, 16845147072, 16004026368, 15157853888, 14306629632, 13450353600, 12589025792, 11722646208, 10851214848, 9974731712,
  9093196800, 8206610112, 7314971648, 6418281408, 5516539392, 4609745600, 3697900032, 2781002688, 1859053568, 932052672,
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
[0, 134271036, 267819625, 400645813, 532749657, 664131224, 794790589, 924727837, 1053943062, 1182436366,
  1310207859, 1437257659, 1563585890, 1689192684, 1814078179, 1938242520, 2061685857, 2184408347, 2306410150, 2427691432,
  2548252363, 2668093117, 2787213873, 2905614811, 3023296122, 3140258007, 3256500670, 3372024316, 3486829150, 3600915378,
  3714283206, 3826932840, 3938864486, 4050078353, 4160574649, 4270353579, 4379415348, 4487760156, 4595388201, 4702299677,
  4808494776, 4913973686, 5018736589, 5122783663, 5226115082, 5328731014, 5430631621, 5531817059, 5632287478, 5732043024,
  5831083836, 5929410046, 6027021775, 6123919138, 6220102238, 6315571170, 6410326020, 6504366862, 6597693759, 6690306762,
  6782205911, 6873391234, 6963862745, 7053620445, 7142664322, 7230994350, 7318610487, 7405512674, 7491700838, 7577174887,
  7661934712, 7745980186, 7829311163, 7911927478, 7993828944, 8075015354, 8155486479, 8235242067, 8314281843, 8392605507,
  8470212734, 8547103171, 8623276438, 8698732128, 8773469802, 8847488992, 8920789199, 8993369888, 9065230490, 9136370399,
  9206788970, 9276485519, 9345459319, 9413709598, 9481235540, 9548036279, 9614110898, 9679458426, 9744077835, 9807968035,
  9871127873, 9933556126, 9995251499, 10056212617, 10116438020, 10175926158, 10234675379, 10292683922, 10349949906, 10406471314,
  10462245976, 10517271548, 10571545475, 10625069881, 10677846933, 10729878679, 10781167005, 10831713845, 10881521094, 10930591331,
  10978925774, 11026526250, 11073394548, 11119532420, 11164941581, 11209623708, 11253580442, 11296813385, 11339324056, 11381113984,
  11422184659, 11462537533, 11502174021, 11541095500, 11579303261, 11616798604, 11653582793, 11689657051, 11725022564, 11759680429,
  11793631754, 11826877608, 11859419021, 11891256984, 11922392447, 11952826320, 11982559474, 12011592685, 12039926743, 12067562397,
  12094500354, 12120741280, 12146285799, 12171135167, 12195291158, 12218754137, 12241524539, 12263602640, 12284988673, 12305682943,
  12325685591, 12344996712, 12363617087, 12381546710, 12398785530, 12415333448, 12431190314, 12446355931, 12460830052, 12474612510,
  12487702953, 12500100979, 12511806131, 12522818038, 12533136133, 12542759794, 12551688487, 12559921473, 12567458399, 12574298553,
  12580441013, 12585884792, 12590628841, 12594672046, 12598013387, 12600651613, 12602585405, 12603813372, 12604334050, 12604146074,
  12603247828, 12601637616, 12599313663, 12596274373, 12592517940, 12588042067, 12582844788, 12576923947, 12570277121, 12562902104,
  12554796243, 12545957179, 12536381999, 12526067975, 12515012178, 12503211543, 12490662904, 12477362935, 12463308137, 12448494895,
  12432919439, 12416577839, 12399466014, 12381579664, 12362914493, 12343465811, 12323228720, 12302198101, 12280368600, 12257734610,
  12234290262, 12210029396, 12184945551, 12159031934, 12132281488, 12104686657, 12076239467, 12046931489, 12016753795, 11985696904,
  11953750729, 11920904500, 11887146720, 11852464971, 11816845847, 11780274797, 11742735924, 11704211742, 11664682810, 11624127284,
  11582520253, 11539832021, 11496668140, 11453036534, 11408923822, 11364311021, 11319206072, 11273606095, 11227601784, 11181018840,
  11133937548, 11086354897, 11038267833, 10989673262, 10940568045, 10890949001, 10840812903, 10790150576, 10738964608, 10687251631,
  10635008227, 10582230930, 10528916219, 10475054332, 10420647842, 10365693068, 10310186284, 10254123682, 10197494940, 10140302617,
  10082542749, 10024211280, 9965304102, 9905817040, 9845745850, 9785086217, 9723826826, 9661970150, 9599511651, 9536446711,
  9472770629, 9408478623, 9343653601, 9278363940, 9212428301, 9145856297, 9078627649, 9010736857, 8942193708, 8872977114,
  8803081281, 8732595326, 8661418057, 8589543293, 8516964758, 8443676015, 8369670508, 8294941559, 8219499466, 8143320067,
  8066396240, 7988720668, 7910303907, 7831120277, 7751161987, 7670439746, 7588926616, 7506671790, 7423628409, 7339768217,
  7255082209, 7169561108, 7083195417, 6995996246, 6907932683, 6818994448, 6729170999, 6638451457, 6546847132, 6454324011,
  6360870238, 6266473624, 6171155911, 6074887948, 5977604353, 5879345675, 5780085440, 5679786534, 5578474817, 5476090127,
  5372667890, 5268133709, 5162508786, 5055764329, 4947879515, 4838838435, 4728616815, 4617189177, 4504536625, 4390635524,
  4275461374, 4158990451, 4041190445, 3922057318, 3801535740, 3679593882, 3556198186, 3431312918, 3304899883, 3176919301,
  3047327618, 2916079408, 2783125332, 2648423943, 2511903379, 2373501840, 2233152298, 2090781232, 1946307952, 1799644032,
  1650690911, 1499343029, 1345469291, 1188928733, 1029559251, 867171261, 701542241, 532400531, 359414352, 182163239,
  0]

private def eVec130 : List Nat :=
[0, 14387112, 28677688, 42871229, 56967245, 70965264, 84864825, 98665479, 112366790, 125968337,
  139469708, 152870505, 166170342, 179368845, 192465652, 205460410, 218352781, 231142436, 243829059, 256412342,
  268891991, 281267720, 293539255, 305706333, 317768700, 329726112, 341578335, 353325146, 364966331, 376501684,
  387931012, 399254126, 410470852, 421581020, 432584473, 443481059, 454270637, 464953075, 475528247, 485996037,
  496356336, 506609045, 516754071, 526791329, 536720743, 546542243, 556255767, 565861261, 575358677, 584747975,
  594029122, 603202091, 612266864, 621223426, 630071773, 638811904, 647443826, 655967552, 664383102, 672690499,
  680889777, 688980972, 696964127, 704839291, 712606518, 720265869, 727817408, 735261207, 742597342, 749825894,
  756946950, 763960600, 770866942, 777666077, 784358111, 790943154, 797421322, 803792736, 810057519, 816215800,
  822267713, 828213396, 834052988, 839786638, 845414493, 850936709, 856353442, 861664854, 866871111, 871972380,
  876968836, 881860653, 886648012, 891331095, 895910088, 900385183, 904756570, 909024447, 913189013, 917250470,
  921209023, 925064880, 928818253, 932469356, 936018405, 939465619, 942811221, 946055436, 949198491, 952240614,
  955182040, 958023002, 960763737, 963405016, 965947605, 968392262, 970739741, 972990789, 975146148, 977206554,
  979172738, 981045424, 982825331, 984513174, 986109660, 987615492, 989031368, 990357979, 991596013, 992746149,
  993809066, 994785433, 995675916, 996481176, 997201868, 997838644, 998392148, 998863021, 999251899, 999559413,
  999786187, 999932844, 1000000000, 999988266, 999898249, 999730551, 999485770, 999164499, 998767326, 998294834,
  997747605, 997126211, 996431224, 995663210, 994822731, 993910344, 992926601, 991872053, 990747244, 989552714,
  988288999, 986956632, 985556141, 984088049, 982552877, 980951142, 979283353, 977550021, 975751649, 973888738,
  971961783, 969971278, 967917712, 965801568, 963623330, 961383474, 959082474, 956720802, 954298923, 951817300,
  949276394, 946676660, 944018550, 941302515, 938528998, 935698444, 932811289, 929867971, 926868920, 923814565,
  920705333, 917541644, 914323918, 911052571, 907728015, 904350659, 900920909, 897439169, 893905838, 890321314,
  886685990, 883000256, 879264501, 875479110, 871644464, 867760941, 863828919, 859848770, 855820864, 851745569,
  847623250, 843454267, 839238980, 834977745, 830670916, 826318843, 821921874, 817480355, 812994628, 808465033,
  803891909, 799275589, 794616406, 789914690, 785170767, 780384963, 775557600, 770688997, 765779472, 760829339,
  755838911, 750808497, 745738406, 740628942, 735480409, 730293107, 725067333, 719803385, 714501556, 709162136,
  703785416, 698371683, 692957950, 687544217, 682130484, 676716750, 671303016, 665889282, 660475548, 655061814,
  649648080, 644234346, 638820612, 633406878, 627993144, 622579410, 617165676, 611751942, 606338208, 600924474,
  595510740, 590097006, 584683272, 579269538, 573855804, 568442070, 563028336, 557614602, 552200868, 546787134,
  541373400, 535959666, 530545932, 525132198, 519718464, 514304730, 508890996, 503477262, 498063528, 492649794,
  487236060, 481822326, 476408592, 470994858, 465581124, 460167390, 454753656, 449339922, 443926188, 438512454,
  433098720, 427684986, 422271252, 416857518, 411443784, 406030050, 400616316, 395202582, 389788848, 384375114,
  378961380, 373547646, 368133912, 362720178, 357306444, 351892710, 346478976, 341065242, 335651508, 330237774,
  324824040, 319410306, 313996572, 308582838, 303169104, 297755370, 292341636, 286927902, 281514168, 276100434,
  270686700, 265272966, 259859232, 254445498, 249031764, 243618030, 238204296, 232790562, 227376828, 221963094,
  216549360, 211135626, 205721892, 200308158, 194894424, 189480690, 184066956, 178653222, 173239488, 167825754,
  162412020, 156998286, 151584552, 146170818, 140757084, 135343350, 129929616, 124515882, 119102148, 113688414,
  108274680, 102860946, 97447212, 92033478, 86619744, 81206010, 75792276, 70378542, 64964808, 59551074,
  54137340, 48723606, 43309872, 37896138, 32482404, 27068670, 21654936, 16241202, 10827468, 5413734,
  0]

private def u130 : List Nat :=
[0, 134271037, 267819626, 400645814, 532749658, 664131225, 794790590, 924727838, 1053943063, 1182436367,
  1310207860, 1437257660, 1563585891, 1689192685, 1814078180, 1938242521, 2061685858, 2184408348, 2306410151, 2427691433,
  2548252364, 2668093118, 2787213874, 2905614812, 3023296123, 3140258008, 3256500671, 3372024317, 3486829151, 3600915379,
  3714283207, 3826932841, 3938864487, 4050078354, 4160574650, 4270353580, 4379415349, 4487760157, 4595388202, 4702299678,
  4808494777, 4913973688, 5018736591, 5122783665, 5226115084, 5328731016, 5430631623, 5531817061, 5632287480, 5732043026,
  5831083838, 5929410048, 6027021777, 6123919140, 6220102240, 6315571172, 6410326022, 6504366864, 6597693761, 6690306764,
  6782205913, 6873391236, 6963862747, 7053620447, 7142664324, 7230994352, 7318610489, 7405512676, 7491700840, 7577174889,
  7661934714, 7745980188, 7829311165, 7911927480, 7993828946, 8075015356, 8155486481, 8235242069, 8314281845, 8392605509,
  8470212736, 8547103173, 8623276440, 8698732130, 8773469804, 8847488994, 8920789201, 8993369890, 9065230492, 9136370401,
  9206788972, 9276485521, 9345459321, 9413709600, 9481235542, 9548036281, 9614110900, 9679458428, 9744077837, 9807968037,
  9871127875, 9933556128, 9995251501, 10056212619, 10116438022, 10175926160, 10234675381, 10292683924, 10349949908, 10406471316,
  10462245978, 10517271550, 10571545477, 10625069883, 10677846935, 10729878681, 10781167007, 10831713847, 10881521096, 10930591333,
  10978925776, 11026526252, 11073394550, 11119532422, 11164941583, 11209623710, 11253580444, 11296813387, 11339324058, 11381113986,
  11422184661, 11462537535, 11502174023, 11541095502, 11579303263, 11616798606, 11653582795, 11689657053, 11725022566, 11759680431,
  11793631756, 11826877610, 11859419023, 11891256986, 11922392449, 11952826322, 11982559476, 12011592687, 12039926745, 12067562399,
  12094500356, 12120741282, 12146285801, 12171135169, 12195291160, 12218754139, 12241524541, 12263602642, 12284988675, 12305682945,
  12325685593, 12344996714, 12363617089, 12381546712, 12398785532, 12415333450, 12431190316, 12446355933, 12460830054, 12474612512,
  12487702955, 12500100981, 12511806133, 12522818040, 12533136135, 12542759796, 12551688489, 12559921475, 12567458401, 12574298555,
  12580441015, 12585884794, 12590628843, 12594672048, 12598013389, 12600651615, 12602585407, 12603813374, 12604334052, 12604146076,
  12603247830, 12601637618, 12599313665, 12596274375, 12592517942, 12588042069, 12582844790, 12576923949, 12570277123, 12562902106,
  12554796245, 12545957181, 12536382001, 12526067977, 12515012180, 12503211545, 12490662906, 12477362937, 12463308139, 12448494897,
  12432919441, 12416577841, 12399466016, 12381579666, 12362914495, 12343465813, 12323228722, 12302198103, 12280368602, 12257734612,
  12234290264, 12210029398, 12184945553, 12159031936, 12132281490, 12104686659, 12076239469, 12046931491, 12016753797, 11985696906,
  11953750731, 11920904502, 11887146722, 11852464973, 11816845849, 11780274799, 11742735926, 11704211744, 11664682812, 11624127286,
  11582520255, 11539832023, 11496668142, 11453036536, 11408923824, 11364311023, 11319206074, 11273606097, 11227601786, 11181018842,
  11133937550, 11086354899, 11038267835, 10989673264, 10940568047, 10890949003, 10840812905, 10790150578, 10738964610, 10687251633,
  10635008229, 10582230932, 10528916221, 10475054334, 10420647844, 10365693070, 10310186286, 10254123684, 10197494942, 10140302619,
  10082542751, 10024211282, 9965304104, 9905817042, 9845745852, 9785086219, 9723826828, 9661970152, 9599511652, 9536446712,
  9472770630, 9408478624, 9343653602, 9278363941, 9212428302, 9145856298, 9078627650, 9010736858, 8942193709, 8872977115,
  8803081282, 8732595327, 8661418058, 8589543294, 8516964759, 8443676016, 8369670509, 8294941560, 8219499467, 8143320068,
  8066396241, 7988720669, 7910303908, 7831120278, 7751161988, 7670439747, 7588926617, 7506671791, 7423628410, 7339768218,
  7255082210, 7169561109, 7083195418, 6995996247, 6907932684, 6818994449, 6729171000, 6638451458, 6546847133, 6454324012,
  6360870239, 6266473625, 6171155912, 6074887949, 5977604354, 5879345676, 5780085441, 5679786535, 5578474818, 5476090128,
  5372667891, 5268133710, 5162508787, 5055764330, 4947879516, 4838838436, 4728616816, 4617189178, 4504536626, 4390635525,
  4275461375, 4158990452, 4041190446, 3922057319, 3801535741, 3679593883, 3556198187, 3431312919, 3304899884, 3176919302,
  3047327619, 2916079409, 2783125333, 2648423944, 2511903380, 2373501841, 2233152299, 2090781233, 1946307953, 1799644033,
  1650690912, 1499343030, 1345469292, 1188928734, 1029559252, 867171262, 701542242, 532400532, 359414353, 182163240,
  0]

private def c172_m0 : List Nat :=
[0, 111701973, 222809396, 333321766, 443238558, 552559221, 661283180, 769409834, 876938554, 983868683,
  1090199534, 1195930388, 1301060495, 1405589068, 1509515286, 1612838287, 1715557170, 1817670990, 1919178757, 2020079430,
  2120371916, 2220055064, 2319127663, 2417588433, 2515436020, 2612668988, 2709285807, 2805284841, 2900664324, 2995425624,
  3089570091, 3183099056, 3276013833, 3368316076, 3460007588, 3551089612, 3641563374, 3731430057, 3820690851, 3909346928,
  3997399444, 4084849536, 4171698297, 4257946829, 4343596216, 4428647524, 4513101801, 4596960052, 4680223236, 4762892348,
  4844968419, 4926452353, 5007345011, 5087647343, 5167360255, 5246484662, 5325021599, 5402971888, 5480336304, 5557115632,
  5633310697, 5708922246, 5783951010, 5858397699, 5932263006, 6005547604, 6078252179, 6150377396, 6221923873, 6292892208,
  6363283010, 6433096869, 6502334419, 6570996211, 6639082683, 6706594317, 6773531575, 6839895443, 6905685889, 6970903347,
  7035548231, 7099620936, 7163121835, 7226051282, 7288409610, 7350197131, 7411414102, 7472060794, 7532137456, 7591644316,
  7650581580, 7708949433, 7766748002, 7823977429, 7880637832, 7936729308, 7992251930, 8047205712, 8101590682, 8155406845,
  8208654182, 8261332651, 8313442185, 8364982693, 8415954060, 8466356105, 8516188663, 8565451543, 8614144529, 8662267378,
  8709819821, 8756802072, 8803214743, 8849057386, 8894329613, 8939030920, 8983160773, 9026718699, 9069704105, 9112116367,
  9153955383, 9195220464, 9235910888, 9276025901, 9315564716, 9354526513, 9392910437, 9430715698, 9467941370, 9504586492,
  9540650064, 9576131155, 9611028689, 9645341551, 9679068695, 9712208925, 9744761336, 9776724758, 9808097862, 9838879274,
  9869067576, 9898661301, 9927659056, 9956059276, 9983860345, 10011060595, 10037658305, 10063651830, 10089039335, 10113818929,
  10137988659, 10161546710, 10184491109, 10206819513, 10228529829, 10249619822, 10270087054, 10289929252, 10309143805, 10327728325,
  10345680003, 10362996170, 10379674006, 10395710585, 10411102906, 10425847844, 10439942144, 10453382460, 10466165327, 10478287157,
  10489744247, 10500532725, 10510648719, 10520088057, 10528846406, 10536919262, 10544301941, 10550989562, 10556977041, 10562259069,
  10566830105, 10570684351, 10573815802, 10576218069, 10577884441, 10578807853, 10578980854, 10578395565, 10577043638, 10574916198,
  10572003806, 10568296312, 10563782804, 10558451484, 10552289516, 10545282836, 10537415871, 10528671187, 10519028966, 10508465367,
  10497517404, 10486183371, 10474461537, 10462350162, 10449909085, 10437165552, 10424025142, 10410486052, 10396542193, 10382195990,
  10367445584, 10352289095, 10336724622, 10320745858, 10304355254, 10287550849, 10270330662, 10252692691, 10234630390, 10216137130,
  10197219953, 10177885986, 10158114618, 10137898990, 10117255649, 10096177704, 10074667694, 10052747308, 10030380771, 10007560939,
  9984290304, 9960576293, 9936406701, 9911779098, 9886691016, 9861139977, 9835123461, 9808644023, 9781699113, 9754280978,
  9726386962, 9698019653, 9669176363, 9639865011, 9610072216, 9579778990, 9548993273, 9517712180, 9486026405, 9453761644,
  9420998180, 9387732998, 9353963043, 9319685216, 9284896376, 9249593338, 9213772873, 9177425802, 9140554710, 9103156225,
  9065226926, 9026763343, 8987761952, 8948212987, 8908119018, 8867476359, 8826281281, 8784529971, 8742212104, 8699330235,
  8655880395, 8611858525, 8567260512, 8522082176, 8476319269, 8429967471, 8383015463, 8335465713, 8287313678, 8238554734,
  8189184176, 8139197217, 8088676758, 8037691172, 7986059115, 7933790193, 7880864121, 7827275394, 7773033792, 7718118220,
  7662522879, 7606336880, 7549459022, 7491883118, 7433602885, 7374611878, 7314903534, 7254471168, 7193325069, 7131441067,
  7068812032, 7005430638, 6941307432, 6876416725, 6810750717, 6744320107, 6677097947, 6609133419, 6540379654, 6470808385,
  6400410596, 6329176997, 6257098079, 6184184940, 6110406656, 6035752932, 5960213213, 5883776605, 5806454404, 5728212580,
  5649039261, 5568922241, 5487883245, 5405893105, 5322886418, 5238903713, 5153918497, 5067893633, 4980854958, 4892742288,
  4803591022, 4713326738, 4621970610, 4529493817, 4435875506, 4341099734, 4245142195, 4147977374, 4049586336, 3949945406,
  3849030042, 3746816472, 3643272336, 3538393545, 3432124712, 3324433946, 3215287623, 3104649937, 2992482616, 2878745794,
  2763395824, 2646387178, 2527670405, 2407203932, 2284915755, 2160743918, 2034621213, 1906473914, 1776221095, 1643774055,
  1509033907, 1371894701, 1232224864, 1089882834, 944705742, 796502978, 645050590, 490074768, 331240152, 168119114,
  0]

private def c172_out : List Nat :=
[0, 111701968, 222809386, 333321751, 443238538, 552559196, 661283150, 769409799, 876938514, 983868638,
  1090199484, 1195930333, 1301060435, 1405589004, 1509515217, 1612838214, 1715557093, 1817670909, 1919178671, 2020079339,
  2120371820, 2220054964, 2319127559, 2417588325, 2515435908, 2612668872, 2709285687, 2805284717, 2900664196, 2995425493,
  3089569956, 3183098918, 3276013692, 3368315932, 3460007440, 3551089460, 3641563218, 3731429897, 3820690687, 3909346761,
  3997399273, 4084849361, 4171698119, 4257946648, 4343596032, 4428647337, 4513101611, 4596959859, 4680223040, 4762892149,
  4844968217, 4926452149, 5007344804, 5087647133, 5167360042, 5246484446, 5325021380, 5402971666, 5480336079, 5557115405,
  5633310467, 5708922014, 5783950775, 5858397461, 5932262765, 6005547361, 6078251934, 6150377149, 6221923624, 6292891956,
  6363282756, 6433096613, 6502334161, 6570995951, 6639082421, 6706594053, 6773531309, 6839895175, 6905685619, 6970903075,
  7035547957, 7099620660, 7163121558, 7226051004, 7288409331, 7350196851, 7411413821, 7472060511, 7532137171, 7591644029,
  7650581292, 7708949144, 7766747712, 7823977137, 7880637539, 7936729014, 7992251635, 8047205416, 8101590385, 8155406547,
  8208653883, 8261332351, 8313441884, 8364982391, 8415953757, 8466355801, 8516188358, 8565451237, 8614144222, 8662267070,
  8709819512, 8756801763, 8803214433, 8849057076, 8894329303, 8939030609, 8983160462, 9026718388, 9069703793, 9112116055,
  9153955071, 9195220152, 9235910576, 9276025589, 9315564404, 9354526201, 9392910125, 9430715386, 9467941058, 9504586179,
  9540649751, 9576130842, 9611028376, 9645341238, 9679068382, 9712208612, 9744761023, 9776724445, 9808097549, 9838878962,
  9869067264, 9898660989, 9927658744, 9956058964, 9983860033, 10011060284, 10037657995, 10063651520, 10089039026, 10113818620,
  10137988350, 10161546401, 10184490800, 10206819204, 10228529521, 10249619515, 10270086748, 10289928947, 10309143501, 10327728021,
  10345679699, 10362995867, 10379673704, 10395710284, 10411102606, 10425847545, 10439941846, 10453382163, 10466165030, 10478286861,
  10489743952, 10500532431, 10510648426, 10520087765, 10528846115, 10536918972, 10544301652, 10550989274, 10556976754, 10562258783,
  10566829820, 10570684067, 10573815520, 10576217789, 10577884162, 10578807575, 10578980577, 10578395289, 10577043363, 10574915924,
  10572003533, 10568296041, 10563782534, 10558451215, 10552289248, 10545282570, 10537415606, 10528670923, 10519028703, 10508465106,
  10497517144, 10486183113, 10474461281, 10462349908, 10449908833, 10437165301, 10424024892, 10410485803, 10396541945, 10382195744,
  10367445340, 10352288852, 10336724381, 10320745618, 10304355015, 10287550612, 10270330426, 10252692456, 10234630157, 10216136898,
  10197219723, 10177885758, 10158114391, 10137898764, 10117255425, 10096177481, 10074667472, 10052747088, 10030380553, 10007560723,
  9984290090, 9960576081, 9936406491, 9911778890, 9886690809, 9861139772, 9835123258, 9808643821, 9781698913, 9754280780,
  9726386766, 9698019459, 9669176170, 9639864820, 9610072026, 9579778802, 9548993086, 9517711995, 9486026221, 9453761461,
  9420997998, 9387732818, 9353962864, 9319685039, 9284896201, 9249593165, 9213772702, 9177425633, 9140554542, 9103156058,
  9065226761, 9026763179, 8987761789, 8948212826, 8908118858, 8867476200, 8826281123, 8784529815, 8742211949, 8699330081,
  8655880242, 8611858373, 8567260361, 8522082026, 8476319121, 8429967325, 8383015318, 8335465569, 8287313535, 8238554593,
  8189184037, 8139197080, 8088676623, 8037691039, 7986058983, 7933790063, 7880863993, 7827275267, 7773033666, 7718118096,
  7662522757, 7606336759, 7549458903, 7491883001, 7433602770, 7374611765, 7314903423, 7254471058, 7193324961, 7131440960,
  7068811926, 7005430534, 6941307330, 6876416625, 6810750619, 6744320010, 6677097851, 6609133325, 6540379561, 6470808294,
  6400410506, 6329176908, 6257097992, 6184184855, 6110406572, 6035752849, 5960213132, 5883776525, 5806454325, 5728212502,
  5649039184, 5568922166, 5487883172, 5405893033, 5322886348, 5238903645, 5153918430, 5067893568, 4980854895, 4892742226,
  4803590961, 4713326678, 4621970551, 4529493760, 4435875450, 4341099680, 4245142142, 4147977323, 4049586287, 3949945359,
  3849029996, 3746816428, 3643272294, 3538393505, 3432124673, 3324433908, 3215287586, 3104649901, 2992482581, 2878745761,
  2763395793, 2646387149, 2527670377, 2407203905, 2284915730, 2160743894, 2034621191, 1906473893, 1776221076, 1643774037,
  1509033891, 1371894686, 1232224851, 1089882823, 944705732, 796502970, 645050583, 490074763, 331240149, 168119113,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 370 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 240 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 68548278 69079660 1000000 tailC_130_1024 240 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 138516120852 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    138516120852 * 531382 ^ 40 ≤ 2 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 370, (runPrimalTours 370 130 1024 40 (gsInitList180 370)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 370) (b := 130) (epsP := 1024) (s_sub_b := 240) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 68548278) (bp := 69079660) (p := 531382) (q := 1000000)
    (D := 1000000000) (A := 138516120852) (B := 2) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 370 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 198) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 370 172 44000 2 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 198) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 370 172 44000 16 u130 = c172_out := by
  have ha0 : runPrimalTours 370 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 370 172 44000 16 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 370 172 44000 t u130) (show (16 : Nat) = 14 + 2 from rfl)).trans
      ((runPrimalTours_add 370 172 44000 14 2 u130).trans
        ((congrArg (runPrimalTours 370 172 44000 2) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 370 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 370 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 111701967 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 370 W14_D_FIN W14_EPS_172 (runCone 370 w14OuterCone c172_out) = 111701967 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 111701967 D24 (27909874 * 27909874) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 370 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 370 370 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 370 370 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 370, (gsSchedUQ24_180 370 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 370 w14OuterStages = (runPrimalTours 370 172 W14_EPS_172 16 (runPrimalTours 370 130 W14_EPS_PRE 40 (gsInitList180 370))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 370 w14OuterStages = (runPrimalTours 370 172 44000 16 (runPrimalTours 370 130 1024 40 (gsInitList180 370))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 16 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 370 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 370) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 370) (le_refl 370)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 370) (le_refl 370)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 111701967 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 370 W14_D_FIN W14_EPS_172
            (runCone 370 w14OuterCone (gsSchedUQ24_180 370 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 370 W14_D_FIN W14_EPS_172 (runCone 370 w14OuterCone c172_out) := hmono_n
      _ = 111701967 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((111701967 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((27909874 * 27909874 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
