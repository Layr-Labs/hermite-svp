import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 351` Hermite Multiplier (`gamma = 23581619 / 1000000 = 23.581619`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x15` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `106047692` (`gamma_exact = 23.581618 <= 23.581619`).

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
def W14_GAMMA_NUM : Nat := 23581619
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 15 W14_EPS_172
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
[0, 884060800, 1763069824, 2637027072, 3505932544, 4369786240, 5228588160, 6082338304, 6931036672, 7774683264,
  8613278080, 9446821120, 10275312384, 11098751872, 11917139584, 12730475520, 13538759680, 14341992064, 15140172672, 15933301504,
  16721378560, 17504403840, 18282377344, 19055299072, 19823169024, 20585987200, 21343753600, 22096468224, 22844131072, 23586742144,
  24324301440, 25056808960, 25784264704, 26506668672, 27224020864, 27936321280, 28643569920, 29345766784, 30042911872, 30735005184,
  31422046720, 32104036480, 32780974464, 33452860672, 34119695104, 34781477760, 35438208640, 36089887744, 36736515072, 37378090624,
  38014614400, 38646086400, 39272506624, 39893875072, 40510191744, 41121456640, 41727669760, 42328831104, 42924940672, 43515998464,
  44102004480, 44682958720, 45258861184, 45829711872, 46395510784, 46956257920, 47511953280, 48062596864, 48608188672, 49148728704,
  49684216960, 50214653440, 50740038144, 51260371072, 51775652224, 52285881600, 52791059200, 53291185024, 53786259072, 54276281344,
  54761251840, 55241170560, 55716037504, 56185852672, 56650616064, 57110327680, 57564987520, 58014595584, 58459151872, 58898656384,
  59333109120, 59762510080, 60186859264, 60606156672, 61020402304, 61429596160, 61833738240, 62232828544, 62626867072, 63015853824,
  63399788800, 63778672000, 64152503424, 64521283072, 64885010944, 65243687040, 65597311360, 65945883904, 66289404672, 66627873664,
  66961290880, 67289656320, 67612969984, 67931231872, 68244441984, 68552600320, 68855706880, 69153761664, 69446764672, 69734715904,
  70017615360, 70295463040, 70568258944, 70836003072, 71098695424, 71356336000, 71608924800, 71856461824, 72098947072, 72336380544,
  72568762240, 72796092160, 73018370304, 73235596672, 73447771264, 73654894080, 73856965120, 74053984384, 74245951872, 74432867584,
  74614731520, 74791543680, 74963304064, 75130012672, 75291669504, 75448274560, 75599827840, 75746329344, 75887779072, 76024177024,
  76155523200, 76281817600, 76403060224, 76519251072, 76630390144, 76736477440, 76837512960, 76933496704, 77024428672, 77110308864,
  77191137280, 77266913920, 77337638784, 77403311872, 77463933184, 77519502720, 77570020480, 77615486464, 77655900672, 77691263104,
  77721573760, 77746832640, 77767039744, 77782195072, 77792298624, 77797350400, 77797350400, 77792298624, 77782195072, 77767039744,
  77746832640, 77721573760, 77691263104, 77655900672, 77615486464, 77570020480, 77519502720, 77463933184, 77403311872, 77337638784,
  77266913920, 77191137280, 77110308864, 77024428672, 76933496704, 76837512960, 76736477440, 76630390144, 76519251072, 76403060224,
  76281817600, 76155523200, 76024177024, 75887779072, 75746329344, 75599827840, 75448274560, 75291669504, 75130012672, 74963304064,
  74791543680, 74614731520, 74432867584, 74245951872, 74053984384, 73856965120, 73654894080, 73447771264, 73235596672, 73018370304,
  72796092160, 72568762240, 72336380544, 72098947072, 71856461824, 71608924800, 71356336000, 71098695424, 70836003072, 70568258944,
  70295463040, 70017615360, 69734715904, 69446764672, 69153761664, 68855706880, 68552600320, 68244441984, 67931231872, 67612969984,
  67289656320, 66961290880, 66627873664, 66289404672, 65945883904, 65597311360, 65243687040, 64885010944, 64521283072, 64152503424,
  63778672000, 63399788800, 63015853824, 62626867072, 62232828544, 61833738240, 61429596160, 61020402304, 60606156672, 60186859264,
  59762510080, 59333109120, 58898656384, 58459151872, 58014595584, 57564987520, 57110327680, 56650616064, 56185852672, 55716037504,
  55241170560, 54761251840, 54276281344, 53786259072, 53291185024, 52791059200, 52285881600, 51775652224, 51260371072, 50740038144,
  50214653440, 49684216960, 49148728704, 48608188672, 48062596864, 47511953280, 46956257920, 46395510784, 45829711872, 45258861184,
  44682958720, 44102004480, 43515998464, 42924940672, 42328831104, 41727669760, 41121456640, 40510191744, 39893875072, 39272506624,
  38646086400, 38014614400, 37378090624, 36736515072, 36089887744, 35438208640, 34781477760, 34119695104, 33452860672, 32780974464,
  32104036480, 31422046720, 30735005184, 30042911872, 29345766784, 28643569920, 27936321280, 27224020864, 26506668672, 25784264704,
  25056808960, 24324301440, 23586742144, 22844131072, 22096468224, 21343753600, 20585987200, 19823169024, 19055299072, 18282377344,
  17504403840, 16721378560, 15933301504, 15140172672, 14341992064, 13538759680, 12730475520, 11917139584, 11098751872, 10275312384,
  9446821120, 8613278080, 7774683264, 6931036672, 6082338304, 5228588160, 4369786240, 3505932544, 2637027072, 1763069824,
  884060800, 0]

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
[0, 127477431, 254234685, 380271940, 505589378, 630187189, 754065574, 877224737, 999664883, 1121386217,
  1242388944, 1362673272, 1482239406, 1601087552, 1719217919, 1836630714, 1953326144, 2069304413, 2184565721, 2299110266,
  2412938242, 2526049841, 2638445250, 2750124653, 2861088227, 2971336146, 3080868578, 3189685684, 3297787622, 3405174541,
  3511846587, 3617803899, 3723046608, 3827574837, 3931388699, 4034488299, 4136873731, 4238545081, 4339502423, 4439745820,
  4539275323, 4638090972, 4736192795, 4833580806, 4930255006, 5026215383, 5121461911, 5215994548, 5309813235, 5402917899,
  5495308448, 5586984773, 5677946747, 5768194224, 5857727038, 5946545004, 6034647914, 6122035539, 6208707627, 6294663903,
  6379904067, 6464427793, 6548234730, 6631324497, 6713696686, 6795350860, 6876286550, 6956503257, 7036000446, 7114777548,
  7192833957, 7270169028, 7346782077, 7422672376, 7497839155, 7572281596, 7645998834, 7718989953, 7791253981, 7862789890,
  7933596590, 8003672928, 8073017681, 8141629553, 8209507170, 8276649073, 8343053710, 8408719431, 8473644474, 8537826958,
  8601264865, 8663956027, 8725898099, 8787088526, 8847529431, 8907222983, 8966171229, 9024376055, 9081839394, 9138563142,
  9194549878, 9249800821, 9304317797, 9358102595, 9411156967, 9463482628, 9515081255, 9565954488, 9616103930, 9665531101,
  9714237529, 9762224704, 9809494078, 9856047066, 9901885045, 9947009306, 9991421149, 10035121838, 10078112596, 10120394609,
  10161968974, 10202836799, 10242999153, 10282457066, 10321211529, 10359263491, 10396613864, 10433263517, 10469213228, 10504463786,
  10539015940, 10572870397, 10606027823, 10638488841, 10670254709, 10701327200, 10731706678, 10761393580, 10790388181, 10818690714,
  10846301484, 10873220632, 10899448253, 10924985127, 10949831250, 10973986570, 10997450988, 11020224354, 11042306471, 11063697092,
  11084396049, 11104402992, 11123717518, 11142339170, 11160267576, 11177502171, 11194042332, 11209887524, 11225037010, 11239490436,
  11253247090, 11266306049, 11278666328, 11290326877, 11301286582, 11311544422, 11321099148, 11329949439, 11338093905, 11345531083,
  11352259607, 11358277861, 11363584149, 11368176696, 11372053906, 11375213972, 11377654599, 11379373819, 11380369478, 11380639152,
  11380180635, 11378991274, 11377068710, 11374410030, 11371012506, 11366873209, 11361989073, 11356356934, 11349973464, 11342835166,
  11334938424, 11326279468, 11316854368, 11306659042, 11295689192, 11283940520, 11271408338, 11258087747, 11243973628, 11229060627,
  11213343137, 11196815289, 11179470923, 11161303577, 11142306460, 11122472514, 11101794183, 11080263492, 11057872014, 11034610820,
  11010470429, 10985440753, 10959511024, 10932669744, 10904904495, 10876201870, 10846547320, 10815924947, 10784317265, 10751704833,
  10718065807, 10683375276, 10647603544, 10611356163, 10574641056, 10537444844, 10499748543, 10461560094, 10422876616, 10383788805,
  10344122360, 10303957568, 10263291416, 10222120852, 10180442781, 10138254064, 10095551520, 10052331922, 10008586095, 9964316627,
  9919520150, 9874193246, 9828332448, 9781934237, 9734988850, 9687498860, 9639460586, 9590870302, 9541724200, 9492011957,
  9441736134, 9390892766, 9339477797, 9287487119, 9234916557, 9181761867, 9128018734, 9073675843, 9018735667, 8963193668,
  8907045227, 8850285645, 8792910139, 8735001616, 8676628454, 8617609315, 8557953811, 8497641663, 8436667371, 8375040722,
  8312740628, 8249761295, 8186191840, 8121931071, 8056972807, 7991310772, 7924938529, 7857849521, 7790037072, 7721511479,
  7652248579, 7582241251, 7511482179, 7439981918, 7367714788, 7294672998, 7220867257, 7146270627, 7070932301, 6994805420,
  6917861728, 6840092220, 6761487618, 6682038426, 6601755754, 6520608691, 6438586956, 6355680007, 6271876965, 6187189140,
  6101582519, 6015045246, 5927565132, 5839163918, 5749812455, 5659445360, 5568103182, 5475759447, 5382377041, 5287981823,
  5192513633, 5096007895, 4998390214, 4899681791, 4799853834, 4698885520, 4596760940, 4493455820, 4388944682, 4283208630,
  4176224029, 4067966379, 3958411956, 3847528449, 3735311822, 3621706744, 3506681386, 3390202190, 3272233422, 3152736887,
  3031672805, 2908997622, 2784665911, 2658628335, 2530843446, 2401239382, 2269754343, 2136321301, 2000866735, 1863309955,
  1723562535, 1581525914, 1437094532, 1290137294, 1140513236, 988060254, 832588763, 673876243, 511651032, 345581353,
  175246739, 0]

private def eVec130 : List Nat :=
[0, 15564075, 31012260, 46344059, 61558990, 76656586, 91636395, 106497978, 121240909, 135864777,
  150369183, 164753741, 179018081, 193161842, 207184677, 221086253, 234866247, 248524349, 262060262, 275473700,
  288764387, 301932062, 314976471, 327897376, 340694545, 353367762, 365916816, 378341512, 390641661, 402817088,
  414867625, 426793115, 438593412, 450268377, 461817884, 473241814, 484540057, 495712514, 506759093, 517679711,
  528474297, 539142784, 549685115, 560101244, 570391129, 580554739, 590592050, 600503046, 610287719, 619946067,
  629478097, 638883824, 648163268, 657316459, 666343432, 675244229, 684018899, 692667499, 701190091, 709586743,
  717857533, 726002541, 734021855, 741915569, 749683783, 757326604, 764844142, 772236516, 779503849, 786646268,
  793663907, 800556907, 807325412, 813969571, 820489539, 826885476, 833157546, 839305918, 845330768, 851232273,
  857010618, 862665989, 868198579, 873608585, 878896208, 884061651, 889105125, 894026842, 898827020, 903505879,
  908063643, 912500542, 916816807, 921012674, 925089069, 929046910, 932887111, 936610575, 940218202, 943710881,
  947089497, 950354928, 953508044, 956549709, 959480780, 962302109, 965014539, 967618908, 970116047, 972506781,
  974791929, 976972302, 979048708, 981021944, 982892806, 984662081, 986330549, 987898987, 989368164, 990738844,
  992011784, 993187735, 994267445, 995251653, 996141094, 996936497, 997638586, 998248077, 998765684, 999192114,
  999528066, 999774239, 999931322, 1000000000, 999980954, 999874858, 999682382, 999404191, 999040943, 998593293,
  998061891, 997447380, 996750401, 995971586, 995111566, 994170965, 993150404, 992050497, 990871855, 989615083,
  988280782, 986869549, 985381976, 983818649, 982180152, 980467062, 978679954, 976819396, 974885955, 972880190,
  970802658, 968653910, 966434495, 964144957, 961785834, 959357662, 956860973, 954296292, 951664144, 948965046,
  946199515, 943368061, 940471192, 937509409, 934483214, 931393101, 928239561, 925023084, 921744152, 918403247,
  915000846, 911537420, 908013440, 904429371, 900785676, 897082813, 893321237, 889501401, 885623752, 881688734,
  877696790, 873648357, 869543870, 865383759, 861168453, 856898377, 852573951, 848195593, 843763720, 839278741,
  834741066, 830151100, 825509246, 820815901, 816071464, 811276325, 806430877, 801535505, 796590593, 791596523,
  786553673, 781462418, 776323130, 771136179, 765901931, 760620751, 755292999, 749919034, 744499210, 739033882,
  733523398, 727968107, 722368353, 716768599, 711168845, 705569091, 699969337, 694369583, 688769829, 683170075,
  677570321, 671970567, 666370813, 660771059, 655171305, 649571551, 643971797, 638372043, 632772289, 627172535,
  621572781, 615973027, 610373273, 604773519, 599173765, 593574011, 587974257, 582374503, 576774749, 571174995,
  565575241, 559975487, 554375733, 548775979, 543176225, 537576471, 531976717, 526376963, 520777209, 515177455,
  509577701, 503977947, 498378193, 492778439, 487178685, 481578930, 475979175, 470379420, 464779665, 459179910,
  453580155, 447980400, 442380645, 436780890, 431181135, 425581380, 419981625, 414381870, 408782115, 403182360,
  397582605, 391982850, 386383095, 380783340, 375183585, 369583830, 363984075, 358384320, 352784565, 347184810,
  341585055, 335985300, 330385545, 324785790, 319186035, 313586280, 307986525, 302386770, 296787015, 291187260,
  285587505, 279987750, 274387995, 268788240, 263188485, 257588730, 251988975, 246389220, 240789465, 235189710,
  229589955, 223990200, 218390445, 212790690, 207190935, 201591180, 195991425, 190391670, 184791915, 179192160,
  173592405, 167992650, 162392895, 156793140, 151193385, 145593630, 139993875, 134394120, 128794365, 123194610,
  117594855, 111995100, 106395345, 100795590, 95195835, 89596080, 83996325, 78396570, 72796815, 67197060,
  61597305, 55997550, 50397795, 44798040, 39198285, 33598530, 27998775, 22399020, 16799265, 11199510,
  5599755, 0]

private def u130 : List Nat :=
[0, 127477432, 254234686, 380271941, 505589379, 630187190, 754065575, 877224738, 999664884, 1121386218,
  1242388945, 1362673273, 1482239407, 1601087553, 1719217920, 1836630715, 1953326145, 2069304414, 2184565722, 2299110267,
  2412938243, 2526049842, 2638445251, 2750124654, 2861088228, 2971336147, 3080868579, 3189685685, 3297787623, 3405174542,
  3511846588, 3617803900, 3723046609, 3827574838, 3931388700, 4034488300, 4136873732, 4238545082, 4339502424, 4439745821,
  4539275324, 4638090973, 4736192796, 4833580807, 4930255007, 5026215384, 5121461912, 5215994549, 5309813236, 5402917900,
  5495308449, 5586984774, 5677946748, 5768194225, 5857727039, 5946545005, 6034647915, 6122035540, 6208707628, 6294663904,
  6379904068, 6464427794, 6548234731, 6631324498, 6713696687, 6795350861, 6876286551, 6956503258, 7036000447, 7114777549,
  7192833958, 7270169029, 7346782078, 7422672377, 7497839156, 7572281597, 7645998835, 7718989954, 7791253982, 7862789891,
  7933596591, 8003672929, 8073017682, 8141629554, 8209507171, 8276649074, 8343053711, 8408719432, 8473644475, 8537826959,
  8601264866, 8663956028, 8725898100, 8787088527, 8847529432, 8907222984, 8966171230, 9024376056, 9081839395, 9138563143,
  9194549879, 9249800822, 9304317798, 9358102596, 9411156968, 9463482629, 9515081256, 9565954489, 9616103931, 9665531102,
  9714237530, 9762224705, 9809494079, 9856047067, 9901885046, 9947009307, 9991421150, 10035121839, 10078112597, 10120394610,
  10161968975, 10202836800, 10242999154, 10282457067, 10321211530, 10359263492, 10396613865, 10433263518, 10469213229, 10504463787,
  10539015941, 10572870398, 10606027824, 10638488842, 10670254710, 10701327201, 10731706679, 10761393581, 10790388182, 10818690715,
  10846301485, 10873220633, 10899448254, 10924985128, 10949831251, 10973986571, 10997450989, 11020224355, 11042306472, 11063697093,
  11084396050, 11104402993, 11123717519, 11142339171, 11160267577, 11177502172, 11194042333, 11209887525, 11225037011, 11239490437,
  11253247091, 11266306050, 11278666329, 11290326878, 11301286583, 11311544423, 11321099149, 11329949440, 11338093906, 11345531084,
  11352259608, 11358277862, 11363584150, 11368176697, 11372053907, 11375213973, 11377654600, 11379373820, 11380369479, 11380639153,
  11380180636, 11378991275, 11377068711, 11374410031, 11371012507, 11366873210, 11361989074, 11356356935, 11349973465, 11342835167,
  11334938425, 11326279469, 11316854369, 11306659043, 11295689193, 11283940521, 11271408339, 11258087748, 11243973629, 11229060628,
  11213343138, 11196815290, 11179470924, 11161303578, 11142306461, 11122472515, 11101794184, 11080263493, 11057872015, 11034610821,
  11010470430, 10985440754, 10959511025, 10932669745, 10904904496, 10876201871, 10846547321, 10815924948, 10784317266, 10751704834,
  10718065808, 10683375277, 10647603545, 10611356164, 10574641057, 10537444845, 10499748544, 10461560095, 10422876617, 10383788806,
  10344122361, 10303957569, 10263291417, 10222120853, 10180442782, 10138254065, 10095551521, 10052331923, 10008586096, 9964316628,
  9919520151, 9874193247, 9828332449, 9781934238, 9734988851, 9687498861, 9639460587, 9590870303, 9541724201, 9492011958,
  9441736135, 9390892767, 9339477798, 9287487120, 9234916558, 9181761868, 9128018735, 9073675844, 9018735668, 8963193669,
  8907045228, 8850285646, 8792910140, 8735001617, 8676628455, 8617609316, 8557953812, 8497641664, 8436667372, 8375040723,
  8312740629, 8249761296, 8186191841, 8121931072, 8056972808, 7991310773, 7924938530, 7857849522, 7790037073, 7721511480,
  7652248580, 7582241252, 7511482180, 7439981919, 7367714789, 7294672999, 7220867258, 7146270628, 7070932302, 6994805421,
  6917861729, 6840092221, 6761487619, 6682038427, 6601755755, 6520608692, 6438586957, 6355680008, 6271876966, 6187189141,
  6101582520, 6015045247, 5927565133, 5839163919, 5749812456, 5659445361, 5568103183, 5475759448, 5382377042, 5287981824,
  5192513634, 5096007896, 4998390215, 4899681792, 4799853835, 4698885521, 4596760941, 4493455821, 4388944683, 4283208631,
  4176224030, 4067966380, 3958411957, 3847528450, 3735311823, 3621706745, 3506681387, 3390202191, 3272233423, 3152736888,
  3031672806, 2908997623, 2784665912, 2658628336, 2530843447, 2401239383, 2269754344, 2136321302, 2000866736, 1863309956,
  1723562536, 1581525915, 1437094533, 1290137295, 1140513237, 988060255, 832588764, 673876244, 511651033, 345581354,
  175246740, 0]

private def c172_m0 : List Nat :=
[0, 106047693, 211486049, 316313856, 420529834, 524132629, 627120805, 729492832, 831247074, 932381766,
  1032898275, 1132797950, 1232082124, 1330752110, 1428809562, 1526256282, 1623093515, 1719322485, 1814944376, 1909960378,
  2004371664, 2098179389, 2191384689, 2283988659, 2375992400, 2467396996, 2558203513, 2648412999, 2738026459, 2827044852,
  2915469173, 3003300453, 3090539597, 3177187464, 3263245006, 3348713127, 3433592743, 3517884889, 3601590387, 3684710012,
  3767244550, 3849194824, 3930561583, 4011345556, 4091547455, 4171167971, 4250207779, 4328667564, 4406547991, 4483849678,
  4560573222, 4636719234, 4712288303, 4787281063, 4861698065, 4935539747, 5008806591, 5081499059, 5153618137, 5225163793,
  5296136461, 5366536555, 5436364470, 5505620580, 5574305238, 5642418777, 5709961509, 5776933691, 5843335593, 5909167465,
  5974429535, 6039122010, 6103245074, 6166798854, 6229783491, 6292199105, 6354045791, 6415323624, 6476032617, 6536172798,
  6595744172, 6654746720, 6713180400, 6771045145, 6828340864, 6885067442, 6941224698, 6996812467, 7051830558, 7106278755,
  7160156815, 7213464469, 7266201932, 7318369814, 7369967669, 7420995108, 7471451626, 7521336691, 7570649829, 7619390446,
  7667557919, 7715152147, 7762172439, 7808618075, 7854488300, 7899782327, 7944499336, 7988638472, 8032198945, 8075179829,
  8117580162, 8159398946, 8200635249, 8241287995, 8281356069, 8320838425, 8359733866, 8398041489, 8435760123, 8472888439,
  8509425063, 8545368577, 8580717514, 8615470481, 8649625913, 8683182194, 8716137656, 8748490579, 8780239316, 8811382034,
  8841916840, 8871841782, 8901155045, 8929854656, 8957938272, 8985403800, 9012249005, 9038471450, 9064068860, 9089038626,
  9113378358, 9137085248, 9160156628, 9182589676, 9204381468, 9225529002, 9246029153, 9265878666, 9285074194, 9303612273,
  9321489316, 9338701618, 9355245308, 9371116514, 9386311064, 9400824625, 9414652694, 9427790586, 9440233419, 9451976110,
  9463013351, 9473339600, 9482949059, 9491835723, 9499993203, 9507414787, 9514093412, 9520021626, 9525191550, 9529594836,
  9533222609, 9536065430, 9538113149, 9539354854, 9539778747, 9539371992, 9538120525, 9536008773, 9533019302, 9529132294,
  9524323909, 9519131159, 9513552339, 9507585718, 9501229556, 9494543692, 9487555372, 9480170175, 9472386298, 9464197652,
  9455606662, 9446611469, 9437210193, 9427400933, 9417177382, 9406541991, 9395492799, 9384027825, 9372145067, 9359837979,
  9347099932, 9333937968, 9320359214, 9306343059, 9291882644, 9276994516, 9261671784, 9245916987, 9229751815, 9213140492,
  9196075873, 9178560451, 9160601653, 9142187274, 9123314885, 9103982016, 9084186190, 9063924887, 9043200662, 9022010966,
  9000348045, 8978209243, 8955597147, 8932509070, 8908952931, 8884915349, 8860377336, 8835346832, 8809820952, 8783890390,
  8757380842, 8730372591, 8702862623, 8674847881, 8646325267, 8617291641, 8587743817, 8557678565, 8527086708, 8495970829,
  8464327557, 8432153471, 8399445101, 8366198923, 8332405172, 8298066416, 8263178970, 8227739105, 8191743008, 8155180354,
  8118053698, 8080359071, 8042092414, 8003249614, 7963826491, 7923818797, 7883222212, 7842025417, 7800230880, 7757834058,
  7714830327, 7671214982, 7626983236, 7582217991, 7536987618, 7491110774, 7444597065, 7397426207, 7349592693, 7301106304,
  7251945946, 7202105819, 7151675033, 7100552388, 7048731698, 6996206678, 6942970884, 6889017753, 6834340600, 6778949714,
  6722820925, 6665947103, 6608320923, 6549952930, 6490817436, 6430906641, 6370231244, 6308764297, 6246554982, 6183556430,
  6119740374, 6055097798, 5989619412, 5923295707, 5856137781, 5788114710, 5719216199, 5649431693, 5578750298, 5507183310,
  5434696699, 5361278593, 5286916787, 5211633005, 5135398078, 5058146605, 4979919114, 4900689111, 4820419461, 4739135999,
  4656778542, 4573382489, 4488873418, 4403272503, 4316550923, 4228687825, 4139667267, 4049464941, 3958055333, 3865419509,
  3771533793, 3676373642, 3579915285, 3482126363, 3383002786, 3282489166, 3180553613, 3077162503, 2972280030, 2865867922,
  2757886314, 2648291558, 2537038126, 2424076566, 2309365306, 2192832342, 2074415718, 1954048226, 1831656140, 1707158534,
  1580466707, 1451481773, 1320097780, 1186183156, 1049596340, 910174461, 767726911, 622029736, 472809127, 319729725,
  162363901, 0]

private def c172_out : List Nat :=
[0, 106047693, 211486049, 316313855, 420529833, 524132628, 627120803, 729492829, 831247070, 932381761,
  1032898269, 1132797944, 1232082117, 1330752102, 1428809553, 1526256273, 1623093505, 1719322475, 1814944366, 1909960368,
  2004371653, 2098179377, 2191384677, 2283988646, 2375992386, 2467396981, 2558203498, 2648412984, 2738026443, 2827044835,
  2915469156, 3003300435, 3090539578, 3177187445, 3263244986, 3348713107, 3433592723, 3517884869, 3601590367, 3684709992,
  3767244530, 3849194804, 3930561563, 4011345536, 4091547434, 4171167950, 4250207758, 4328667542, 4406547969, 4483849655,
  4560573199, 4636719210, 4712288279, 4787281039, 4861698041, 4935539723, 5008806567, 5081499034, 5153618112, 5225163767,
  5296136435, 5366536529, 5436364444, 5505620553, 5574305210, 5642418748, 5709961479, 5776933661, 5843335563, 5909167435,
  5974429505, 6039121979, 6103245043, 6166798823, 6229783460, 6292199073, 6354045759, 6415323592, 6476032585, 6536172766,
  6595744140, 6654746688, 6713180368, 6771045113, 6828340832, 6885067410, 6941224666, 6996812435, 7051830526, 7106278723,
  7160156783, 7213464437, 7266201900, 7318369782, 7369967637, 7420995076, 7471451594, 7521336659, 7570649796, 7619390413,
  7667557886, 7715152114, 7762172406, 7808618041, 7854488266, 7899782293, 7944499301, 7988638436, 8032198909, 8075179793,
  8117580126, 8159398910, 8200635212, 8241287957, 8281356031, 8320838387, 8359733828, 8398041451, 8435760085, 8472888401,
  8509425025, 8545368539, 8580717476, 8615470443, 8649625875, 8683182156, 8716137618, 8748490541, 8780239278, 8811381996,
  8841916802, 8871841744, 8901155007, 8929854618, 8957938234, 8985403762, 9012248968, 9038471413, 9064068823, 9089038589,
  9113378321, 9137085211, 9160156591, 9182589639, 9204381431, 9225528965, 9246029116, 9265878629, 9285074157, 9303612236,
  9321489279, 9338701581, 9355245272, 9371116478, 9386311028, 9400824590, 9414652659, 9427790551, 9440233385, 9451976076,
  9463013317, 9473339566, 9482949025, 9491835689, 9499993170, 9507414755, 9514093380, 9520021594, 9525191518, 9529594804,
  9533222577, 9536065398, 9538113118, 9539354823, 9539778716, 9539371961, 9538120495, 9536008743, 9533019272, 9529132264,
  9524323879, 9519131129, 9513552310, 9507585690, 9501229529, 9494543666, 9487555346, 9480170149, 9472386272, 9464197626,
  9455606636, 9446611443, 9437210167, 9427400907, 9417177356, 9406541965, 9395492774, 9384027800, 9372145042, 9359837955,
  9347099908, 9333937945, 9320359192, 9306343037, 9291882622, 9276994495, 9261671763, 9245916966, 9229751794, 9213140471,
  9196075853, 9178560431, 9160601634, 9142187256, 9123314867, 9103981998, 9084186172, 9063924870, 9043200645, 9022010949,
  9000348028, 8978209226, 8955597131, 8932509054, 8908952916, 8884915334, 8860377321, 8835346817, 8809820938, 8783890376,
  8757380828, 8730372577, 8702862609, 8674847867, 8646325254, 8617291628, 8587743804, 8557678552, 8527086695, 8495970816,
  8464327544, 8432153458, 8399445088, 8366198910, 8332405159, 8298066403, 8263178957, 8227739092, 8191742996, 8155180342,
  8118053686, 8080359059, 8042092402, 8003249602, 7963826479, 7923818786, 7883222201, 7842025406, 7800230869, 7757834047,
  7714830316, 7671214971, 7626983226, 7582217981, 7536987609, 7491110765, 7444597056, 7397426198, 7349592684, 7301106295,
  7251945937, 7202105810, 7151675024, 7100552380, 7048731690, 6996206670, 6942970877, 6889017746, 6834340593, 6778949707,
  6722820918, 6665947096, 6608320916, 6549952924, 6490817430, 6430906635, 6370231238, 6308764291, 6246554976, 6183556424,
  6119740368, 6055097792, 5989619406, 5923295702, 5856137777, 5788114706, 5719216195, 5649431689, 5578750294, 5507183306,
  5434696695, 5361278589, 5286916783, 5211633001, 5135398074, 5058146601, 4979919110, 4900689107, 4820419457, 4739135995,
  4656778538, 4573382485, 4488873414, 4403272499, 4316550919, 4228687821, 4139667263, 4049464937, 3958055330, 3865419506,
  3771533790, 3676373639, 3579915283, 3482126361, 3383002784, 3282489164, 3180553611, 3077162501, 2972280028, 2865867920,
  2757886312, 2648291556, 2537038124, 2424076564, 2309365304, 2192832341, 2074415717, 1954048225, 1831656139, 1707158533,
  1580466706, 1451481772, 1320097779, 1186183155, 1049596339, 910174460, 767726910, 622029735, 472809127, 319729725,
  162363901, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 351 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 221 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 63729483 64223510 1000000 tailC_130_1024 221 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 126579477317 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    126579477317 * 494027 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 351, (runPrimalTours 351 130 1024 40 (gsInitList180 351)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 351) (b := 130) (epsP := 1024) (s_sub_b := 221) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 63729483) (bp := 64223510) (p := 494027) (q := 1000000)
    (D := 1000000000) (A := 126579477317) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 351 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 179) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 351 172 44000 1 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 179) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 351 172 44000 15 u130 = c172_out := by
  have ha0 : runPrimalTours 351 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 351 172 44000 15 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 351 172 44000 t u130) (show (15 : Nat) = 14 + 1 from rfl)).trans
      ((runPrimalTours_add 351 172 44000 14 1 u130).trans
        ((congrArg (runPrimalTours 351 172 44000 1) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 351 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 351 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 106047692 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 351 W14_D_FIN W14_EPS_172 (runCone 351 w14OuterCone c172_out) = 106047692 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 106047692 D24 (23581619 * 23581619) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 351 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 351 351 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 351 351 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 351, (gsSchedUQ24_180 351 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 351 w14OuterStages = (runPrimalTours 351 172 W14_EPS_172 15 (runPrimalTours 351 130 W14_EPS_PRE 40 (gsInitList180 351))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 351 w14OuterStages = (runPrimalTours 351 172 44000 15 (runPrimalTours 351 130 1024 40 (gsInitList180 351))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 15 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 351 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 351) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 351) (le_refl 351)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 351) (le_refl 351)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 106047692 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 351 W14_D_FIN W14_EPS_172
            (runCone 351 w14OuterCone (gsSchedUQ24_180 351 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 351 W14_D_FIN W14_EPS_172 (runCone 351 w14OuterCone c172_out) := hmono_n
      _ = 106047692 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((106047692 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((23581619 * 23581619 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
