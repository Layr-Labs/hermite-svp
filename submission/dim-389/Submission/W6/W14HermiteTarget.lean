import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 389` Hermite Multiplier (`gamma = 32863696 / 1000000 = 32.863696`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x16` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `117183482` (`gamma_exact = 32.862754 <= 32.863696`).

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
def W14_GAMMA_NUM : Nat := 32863696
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
[0, 980044544, 1955037312, 2924978304, 3889867520, 4849704960, 5804490624, 6754224512, 7698906624, 8638536960,
  9573115520, 10502642304, 11427117312, 12346540544, 13260912000, 14170231680, 15074499584, 15973715712, 16867880064, 17756992640,
  18641053440, 19520062464, 20394019712, 21262925184, 22126778880, 22985580800, 23839330944, 24688029312, 25531675904, 26370270720,
  27203813760, 28032305024, 28855744512, 29674132224, 30487468160, 31295752320, 32098984704, 32897165312, 33690294144, 34478371200,
  35261396480, 36039369984, 36812291712, 37580161664, 38342979840, 39100746240, 39853460864, 40601123712, 41343734784, 42081294080,
  42813801600, 43541257344, 44263661312, 44981013504, 45693313920, 46400562560, 47102759424, 47799904512, 48491997824, 49179039360,
  49861029120, 50537967104, 51209853312, 51876687744, 52538470400, 53195201280, 53846880384, 54493507712, 55135083264, 55771607040,
  56403079040, 57029499264, 57650867712, 58267184384, 58878449280, 59484662400, 60085823744, 60681933312, 61272991104, 61858997120,
  62439951360, 63015853824, 63586704512, 64152503424, 64713250560, 65268945920, 65819589504, 66365181312, 66905721344, 67441209600,
  67971646080, 68497030784, 69017363712, 69532644864, 70042874240, 70548051840, 71048177664, 71543251712, 72033273984, 72518244480,
  72998163200, 73473030144, 73942845312, 74407608704, 74867320320, 75321980160, 75771588224, 76216144512, 76655649024, 77090101760,
  77519502720, 77943851904, 78363149312, 78777394944, 79186588800, 79590730880, 79989821184, 80383859712, 80772846464, 81156781440,
  81535664640, 81909496064, 82278275712, 82642003584, 83000679680, 83354304000, 83702876544, 84046397312, 84384866304, 84718283520,
  85046648960, 85369962624, 85688224512, 86001434624, 86309592960, 86612699520, 86910754304, 87203757312, 87491708544, 87774608000,
  88052455680, 88325251584, 88592995712, 88855688064, 89113328640, 89365917440, 89613454464, 89855939712, 90093373184, 90325754880,
  90553084800, 90775362944, 90992589312, 91204763904, 91411886720, 91613957760, 91810977024, 92002944512, 92189860224, 92371724160,
  92548536320, 92720296704, 92887005312, 93048662144, 93205267200, 93356820480, 93503321984, 93644771712, 93781169664, 93912515840,
  94038810240, 94160052864, 94276243712, 94387382784, 94493470080, 94594505600, 94690489344, 94781421312, 94867301504, 94948129920,
  95023906560, 95094631424, 95160304512, 95220925824, 95276495360, 95327013120, 95372479104, 95412893312, 95448255744, 95478566400,
  95503825280, 95524032384, 95539187712, 95549291264, 95554343040, 95554343040, 95549291264, 95539187712, 95524032384, 95503825280,
  95478566400, 95448255744, 95412893312, 95372479104, 95327013120, 95276495360, 95220925824, 95160304512, 95094631424, 95023906560,
  94948129920, 94867301504, 94781421312, 94690489344, 94594505600, 94493470080, 94387382784, 94276243712, 94160052864, 94038810240,
  93912515840, 93781169664, 93644771712, 93503321984, 93356820480, 93205267200, 93048662144, 92887005312, 92720296704, 92548536320,
  92371724160, 92189860224, 92002944512, 91810977024, 91613957760, 91411886720, 91204763904, 90992589312, 90775362944, 90553084800,
  90325754880, 90093373184, 89855939712, 89613454464, 89365917440, 89113328640, 88855688064, 88592995712, 88325251584, 88052455680,
  87774608000, 87491708544, 87203757312, 86910754304, 86612699520, 86309592960, 86001434624, 85688224512, 85369962624, 85046648960,
  84718283520, 84384866304, 84046397312, 83702876544, 83354304000, 83000679680, 82642003584, 82278275712, 81909496064, 81535664640,
  81156781440, 80772846464, 80383859712, 79989821184, 79590730880, 79186588800, 78777394944, 78363149312, 77943851904, 77519502720,
  77090101760, 76655649024, 76216144512, 75771588224, 75321980160, 74867320320, 74407608704, 73942845312, 73473030144, 72998163200,
  72518244480, 72033273984, 71543251712, 71048177664, 70548051840, 70042874240, 69532644864, 69017363712, 68497030784, 67971646080,
  67441209600, 66905721344, 66365181312, 65819589504, 65268945920, 64713250560, 64152503424, 63586704512, 63015853824, 62439951360,
  61858997120, 61272991104, 60681933312, 60085823744, 59484662400, 58878449280, 58267184384, 57650867712, 57029499264, 56403079040,
  55771607040, 55135083264, 54493507712, 53846880384, 53195201280, 52538470400, 51876687744, 51209853312, 50537967104, 49861029120,
  49179039360, 48491997824, 47799904512, 47102759424, 46400562560, 45693313920, 44981013504, 44263661312, 43541257344, 42813801600,
  42081294080, 41343734784, 40601123712, 39853460864, 39100746240, 38342979840, 37580161664, 36812291712, 36039369984, 35261396480,
  34478371200, 33690294144, 32897165312, 32098984704, 31295752320, 30487468160, 29674132224, 28855744512, 28032305024, 27203813760,
  26370270720, 25531675904, 24688029312, 23839330944, 22985580800, 22126778880, 21262925184, 20394019712, 19520062464, 18641053440,
  17756992640, 16867880064, 15973715712, 15074499584, 14170231680, 13260912000, 12346540544, 11427117312, 10502642304, 9573115520,
  8638536960, 7698906624, 6754224512, 5804490624, 4849704960, 3889867520, 2924978304, 1955037312, 980044544, 0]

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
[0, 141079058, 281437223, 421074274, 559990010, 698184246, 835656813, 972407559, 1108436347, 1243743061,
  1378327596, 1512189861, 1645329780, 1777747291, 1909442345, 2040414907, 2170664955, 2300192478, 2428997479, 2557079972,
  2684439981, 2811077543, 2936992704, 3062185521, 3186656061, 3310404399, 3433430620, 3555734818, 3677317095, 3798177561,
  3918316334, 4037733538, 4156429305, 4274403773, 4391657087, 4508189398, 4624000861, 4739091637, 4853461892, 4967111796,
  5080041523, 5192251252, 5303741164, 5414511448, 5524562306, 5633893942, 5742506561, 5850400368, 5957575569, 6064032370,
  6169770977, 6274791596, 6379094436, 6482679705, 6585547608, 6687698350, 6789132131, 6889849149, 6989849598, 7089133670,
  7187701553, 7285553429, 7382689476, 7479109868, 7574814773, 7669804353, 7764078764, 7857638156, 7950482675, 8042612460,
  8134027643, 8224728345, 8314714681, 8403986754, 8492544660, 8580388483, 8667518298, 8753934168, 8839636144, 8924624266,
  9008898562, 9092459046, 9175305719, 9257438569, 9338857570, 9419562680, 9499553841, 9578830978, 9657394000, 9735242798,
  9812377245, 9888797195, 9964502483, 10039492922, 10113768305, 10187328403, 10260172964, 10332301714, 10403714351, 10474410551,
  10544389961, 10613652201, 10682196864, 10750023511, 10817131675, 10883520855, 10949190517, 11014140092, 11078368974, 11141876518,
  11204662040, 11266724813, 11328064065, 11388678980, 11448568692, 11507732284, 11566168785, 11623877167, 11680856340, 11737105151,
  11792622377, 11847406723, 11901456814, 11954771190, 12007348301, 12059186495, 12110284011, 12160638968, 12210249349, 12259112984,
  12307227529, 12354590429, 12401203808, 12447069833, 12492190552, 12536567851, 12580203664, 12623099886, 12665259096, 12706682512,
  12747371961, 12787329232, 12826556077, 12865054211, 12902825311, 12939871018, 12976192934, 13011792578, 13046671479, 13080831127,
  13114272974, 13146998435, 13179008887, 13210305621, 13240889938, 13270763100, 13299926331, 13328380817, 13356127655, 13383167953,
  13409502780, 13435133166, 13460060102, 13484284538, 13507807384, 13530629511, 13552751695, 13574174726, 13594899353, 13614926283,
  13634256182, 13652889674, 13670828015, 13688072979, 13704624931, 13720484306, 13735651380, 13750126386, 13763909629, 13777001250,
  13789401344, 13801110692, 13812129288, 13822457082, 13832093973, 13841039813, 13849294403, 13856857497, 13863728928, 13869908344,
  13875395343, 13880189468, 13884290348, 13887697416, 13890410050, 13892427716, 13893749675, 13894375574, 13894304702, 13893536135,
  13892068887, 13889901909, 13887034087, 13883464401, 13879191600, 13874214365, 13868531305, 13862140956, 13855041953, 13847232680,
  13838711441, 13829476461, 13819526144, 13808858684, 13797471784, 13785363478, 13772531610, 13758973757, 13744687713, 13729670825,
  13713920734, 13697434527, 13680209476, 13662242652, 13643530990, 13624071324, 13603860328, 13582894503, 13561170234, 13538683751,
  13515431124, 13491408272, 13466610895, 13441034697, 13414674988, 13387526870, 13359585224, 13330844696, 13301299679, 13270944304,
  13239772411, 13207777539, 13174952896, 13141291424, 13106785566, 13071427349, 13035208344, 12998119623, 12960151706, 12921294504,
  12881537248, 12840868441, 12799275665, 12756745514, 12713263437, 12668813537, 12623378328, 12576938369, 12529471816, 12480953758,
  12431354499, 12381279591, 12330736958, 12279713219, 12228189391, 12176173415, 12123662411, 12070747073, 12017253102, 11963260783,
  11908767105, 11853769014, 11798263416, 11742247172, 11685717101, 11628669976, 11571096623, 11512999628, 11454375624, 11395221193,
  11335532869, 11275307131, 11214534218, 11153216701, 11091350900, 11028933089, 10965959460, 10902419691, 10838316341, 10773645446,
  10708402950, 10642584745, 10576186656, 10509204439, 10441633779, 10373463361, 10304695658, 10235326132, 10165350165, 10094763056,
  10023560024, 9951823975, 9879623287, 9806776621, 9733293590, 9659153915, 9584352096, 9508897920, 9432770299, 9355963439,
  9278566457, 9200478161, 9121692370, 9042202808, 8962003038, 8881086504, 8799446528, 8717093408, 8634002982, 8550168128,
  8465581530, 8380253742, 8294159085, 8207289768, 8119656500, 8031232343, 7942066490, 7852112082, 7761340863, 7669743828,
  7577311700, 7484034982, 7389924784, 7294950194, 7199100932, 7102366456, 7004735887, 6906220535, 6806786387, 6706421587,
  6605113946, 6502885206, 6399706216, 6295511594, 6190341889, 6084170627, 5976960694, 5868737950, 5759442234, 5649108970,
  5537663762, 5425127812, 5311472328, 5196676487, 5080724380, 4963591733, 4845253068, 4725689489, 4604877361, 4482792184,
  4359410234, 4234699201, 4108655047, 3981222442, 3852369557, 3722062834, 3590266539, 3456942477, 3322050868, 3185548158,
  3047388921, 2907523818, 2765911402, 2622479811, 2477167245, 2329906676, 2180624583, 2029240276, 1875665329, 1719801181,
  1561542272, 1400757507, 1237305922, 1071025413, 901726396, 729186349, 553133612, 373236406, 189074266, 0]

private def eVec130 : List Nat :=
[0, 13364420, 26648306, 39851136, 52972402, 66011608, 78968271, 91841918, 104632092, 117338345,
  129960241, 142497358, 154949282, 167315614, 179595964, 191789953, 203897213, 215917389, 227850133, 239695110,
  251451995, 263120472, 274700237, 286190994, 297592457, 308904352, 320126411, 331258378, 342300006, 353251056,
  364111298, 374880513, 385558488, 396145020, 406639915, 417042986, 427354057, 437572956, 447699522, 457733602,
  467675050, 477523727, 487279503, 496942255, 506511868, 515988232, 525371246, 534660817, 543856858, 552959287,
  561968032, 570883026, 579704208, 588431524, 597064927, 605604377, 614049837, 622401280, 630658681, 638822025,
  646891301, 654866502, 662747629, 670534688, 678227691, 685826653, 693331597, 700742551, 708059546, 715282620,
  722411816, 729447180, 736388765, 743236629, 749990831, 756651439, 763218524, 769692160, 776072427, 782359409,
  788553193, 794653873, 800661545, 806576308, 812398267, 818127531, 823764211, 829308424, 834760288, 840119927,
  845387468, 850563040, 855646778, 860638818, 865539301, 870348371, 875066173, 879692859, 884228582, 888673497,
  893027763, 897291544, 901465002, 905548307, 909541629, 913445140, 917259018, 920983439, 924618586, 928164641,
  931621791, 934990225, 938270132, 941461706, 944565143, 947580639, 950508395, 953348612, 956101495, 958767249,
  961346083, 963838206, 966243830, 968563170, 970796439, 972943857, 975005642, 976982014, 978873197, 980679414,
  982400891, 984037856, 985590958, 987060843, 988448150, 989753515, 990977569, 992120936, 993184237, 994168089,
  995073102, 995899883, 996649034, 997321152, 997916828, 998436653, 998881208, 999251073, 999546822, 999769026,
  999918250, 999995056, 1000000000, 999933636, 999796512, 999589172, 999312156, 998966001, 998551238, 998068396,
  997517996, 996900561, 996216604, 995466638, 994651170, 993770705, 992825742, 991816777, 990744303, 989608809,
  988410778, 987150693, 985829030, 984446264, 983002863, 981499295, 979936023, 978313505, 976632197, 974892552,
  973095019, 971240042, 969328064, 967359523, 965334854, 963254488, 961118856, 958928380, 956683484, 954384586,
  952032101, 949626442, 947168017, 944657233, 942094492, 939480193, 936814735, 934098509, 931331907, 928515316,
  925649120, 922733702, 919769439, 916756708, 913695882, 910587329, 907431418, 904228513, 900978975, 897683163,
  894341433, 890954138, 887521629, 884044253, 880522356, 876956279, 873346364, 869692946, 865996362, 862256942,
  858475016, 854650911, 850784953, 846877462, 842928758, 838939158, 834908977, 830838526, 826728117, 822578055,
  818388647, 814160194, 809892997, 805587355, 801243562, 796861912, 792442697, 787986206, 783492724, 778962538,
  774395928, 769793176, 765154559, 760480353, 755770832, 751026268, 746246930, 741433086, 736585000, 731702937,
  726787158, 721837922, 716855487, 711840107, 706792037, 701711528, 696598829, 691454188, 686277850, 681070061,
  675831061, 670592061, 665353061, 660114061, 654875061, 649636061, 644397061, 639158061, 633919061, 628680061,
  623441061, 618202061, 612963061, 607724061, 602485061, 597246061, 592007061, 586768061, 581529061, 576290061,
  571051061, 565812061, 560573061, 555334061, 550095061, 544856061, 539617061, 534378061, 529139061, 523900061,
  518661061, 513422061, 508183061, 502944061, 497705061, 492466061, 487227061, 481988061, 476749061, 471510061,
  466271061, 461032061, 455793061, 450554061, 445315061, 440076061, 434837061, 429598061, 424359061, 419120061,
  413881061, 408642061, 403403061, 398164061, 392925061, 387686061, 382447061, 377208061, 371969061, 366730061,
  361491061, 356252061, 351013061, 345774061, 340535061, 335296061, 330057061, 324818061, 319579061, 314340060,
  309101059, 303862058, 298623057, 293384056, 288145055, 282906054, 277667053, 272428052, 267189051, 261950050,
  256711049, 251472048, 246233047, 240994046, 235755045, 230516044, 225277043, 220038042, 214799041, 209560040,
  204321039, 199082038, 193843037, 188604036, 183365035, 178126034, 172887033, 167648032, 162409031, 157170030,
  151931029, 146692028, 141453027, 136214026, 130975025, 125736024, 120497023, 115258022, 110019021, 104780020,
  99541019, 94302018, 89063017, 83824016, 78585015, 73346014, 68107013, 62868012, 57629011, 52390010,
  47151009, 41912008, 36673007, 31434006, 26195005, 20956004, 15717003, 10478002, 5239001, 0]

private def u130 : List Nat :=
[0, 141079059, 281437224, 421074275, 559990012, 698184248, 835656815, 972407561, 1108436349, 1243743064,
  1378327599, 1512189864, 1645329783, 1777747295, 1909442349, 2040414911, 2170664959, 2300192483, 2428997484, 2557079977,
  2684439986, 2811077548, 2936992710, 3062185527, 3186656067, 3310404405, 3433430627, 3555734825, 3677317102, 3798177568,
  3918316341, 4037733546, 4156429313, 4274403781, 4391657095, 4508189406, 4624000870, 4739091646, 4853461901, 4967111805,
  5080041532, 5192251262, 5303741174, 5414511458, 5524562316, 5633893952, 5742506571, 5850400379, 5957575580, 6064032381,
  6169770988, 6274791607, 6379094448, 6482679717, 6585547620, 6687698362, 6789132143, 6889849161, 6989849610, 7089133683,
  7187701566, 7285553442, 7382689489, 7479109881, 7574814786, 7669804367, 7764078778, 7857638170, 7950482689, 8042612474,
  8134027657, 8224728359, 8314714695, 8403986769, 8492544675, 8580388498, 8667518313, 8753934183, 8839636159, 8924624281,
  9008898577, 9092459062, 9175305735, 9257438585, 9338857586, 9419562696, 9499553857, 9578830994, 9657394016, 9735242814,
  9812377262, 9888797212, 9964502500, 10039492939, 10113768322, 10187328420, 10260172981, 10332301731, 10403714368, 10474410568,
  10544389978, 10613652219, 10682196882, 10750023529, 10817131693, 10883520873, 10949190535, 11014140110, 11078368992, 11141876536,
  11204662058, 11266724831, 11328064083, 11388678998, 11448568710, 11507732303, 11566168804, 11623877186, 11680856359, 11737105170,
  11792622396, 11847406742, 11901456833, 11954771209, 12007348320, 12059186514, 12110284030, 12160638987, 12210249368, 12259113003,
  12307227548, 12354590448, 12401203827, 12447069852, 12492190571, 12536567870, 12580203683, 12623099905, 12665259115, 12706682531,
  12747371980, 12787329251, 12826556096, 12865054230, 12902825330, 12939871037, 12976192953, 13011792597, 13046671498, 13080831146,
  13114272993, 13146998454, 13179008906, 13210305640, 13240889957, 13270763119, 13299926350, 13328380836, 13356127674, 13383167972,
  13409502799, 13435133185, 13460060121, 13484284557, 13507807403, 13530629530, 13552751714, 13574174745, 13594899372, 13614926302,
  13634256201, 13652889693, 13670828034, 13688072998, 13704624950, 13720484325, 13735651399, 13750126405, 13763909648, 13777001269,
  13789401363, 13801110711, 13812129307, 13822457101, 13832093992, 13841039832, 13849294422, 13856857516, 13863728947, 13869908363,
  13875395362, 13880189487, 13884290366, 13887697434, 13890410068, 13892427734, 13893749693, 13894375592, 13894304720, 13893536153,
  13892068905, 13889901927, 13887034105, 13883464419, 13879191618, 13874214383, 13868531323, 13862140974, 13855041971, 13847232698,
  13838711458, 13829476478, 13819526161, 13808858701, 13797471801, 13785363495, 13772531627, 13758973774, 13744687730, 13729670842,
  13713920751, 13697434544, 13680209493, 13662242669, 13643531007, 13624071340, 13603860344, 13582894519, 13561170250, 13538683767,
  13515431140, 13491408288, 13466610911, 13441034713, 13414675004, 13387526886, 13359585240, 13330844711, 13301299694, 13270944319,
  13239772426, 13207777554, 13174952911, 13141291439, 13106785581, 13071427364, 13035208359, 12998119638, 12960151720, 12921294518,
  12881537262, 12840868455, 12799275679, 12756745528, 12713263451, 12668813551, 12623378342, 12576938383, 12529471830, 12480953771,
  12431354512, 12381279604, 12330736971, 12279713232, 12228189404, 12176173428, 12123662424, 12070747086, 12017253115, 11963260795,
  11908767117, 11853769026, 11798263428, 11742247184, 11685717113, 11628669988, 11571096635, 11512999640, 11454375636, 11395221204,
  11335532880, 11275307142, 11214534229, 11153216712, 11091350911, 11028933100, 10965959471, 10902419702, 10838316352, 10773645456,
  10708402960, 10642584755, 10576186666, 10509204449, 10441633789, 10373463371, 10304695668, 10235326142, 10165350175, 10094763065,
  10023560033, 9951823984, 9879623296, 9806776630, 9733293599, 9659153924, 9584352105, 9508897929, 9432770308, 9355963447,
  9278566465, 9200478169, 9121692378, 9042202816, 8962003046, 8881086512, 8799446536, 8717093416, 8634002990, 8550168135,
  8465581537, 8380253749, 8294159092, 8207289775, 8119656507, 8031232350, 7942066497, 7852112089, 7761340870, 7669743834,
  7577311706, 7484034988, 7389924790, 7294950200, 7199100938, 7102366462, 7004735893, 6906220541, 6806786393, 6706421592,
  6605113951, 6502885211, 6399706221, 6295511599, 6190341894, 6084170632, 5976960699, 5868737955, 5759442239, 5649108974,
  5537663766, 5425127816, 5311472332, 5196676491, 5080724384, 4963591737, 4845253072, 4725689493, 4604877365, 4482792187,
  4359410237, 4234699204, 4108655050, 3981222445, 3852369560, 3722062837, 3590266542, 3456942480, 3322050871, 3185548160,
  3047388923, 2907523820, 2765911404, 2622479813, 2477167247, 2329906678, 2180624585, 2029240278, 1875665331, 1719801182,
  1561542273, 1400757508, 1237305923, 1071025414, 901726397, 729186350, 553133613, 373236407, 189074267, 0]

private def c172_m0 : List Nat :=
[0, 117183511, 233778544, 349784915, 465202425, 580030864, 694270007, 807919618, 920979445, 1033449222,
  1145328668, 1256617487, 1367315367, 1477421981, 1586936983, 1695860010, 1804190682, 1911928599, 2019073343, 2125624475,
  2231581537, 2336944049, 2441711508, 2545883388, 2649459139, 2752438186, 2854819928, 2956603736, 3057788953, 3158374891,
  3258360832, 3357746025, 3456529685, 3554710989, 3652289077, 3749263046, 3845631952, 3941394804, 4036550562, 4131098133,
  4225036366, 4318364050, 4411079905, 4503182577, 4594670629, 4685542532, 4775796650, 4865431217, 4954447601, 5042847152,
  5130631201, 5217801061, 5304358387, 5390304982, 5475642089, 5560370933, 5644492698, 5728008574, 5810919733, 5893227330,
  5974932503, 6056036345, 6136539958, 6216444426, 6295750815, 6374460173, 6452573504, 6530091768, 6607015960, 6683347111,
  6759086125, 6834233862, 6908791274, 6982759265, 7056138751, 7128930767, 7201136135, 7272755630, 7343790037, 7414240180,
  7484106807, 7553390649, 7622092416, 7690212800, 7757752476, 7824712128, 7891092423, 7956893977, 8022117388, 8086763266,
  8150832202, 8214324828, 8277241696, 8339583244, 8401349954, 8462542287, 8523161231, 8583206752, 8642679285, 8701579244,
  8759907024, 8817662998, 8874847520, 8931460923, 8987503519, 9042975565, 9097877331, 9152209067, 9205971001, 9259163339,
  9311786266, 9363839909, 9415324409, 9466239885, 9516586434, 9566364129, 9615572984, 9664213027, 9712284263, 9759786673,
  9806720215, 9853084822, 9898880403, 9944106842, 9988763959, 10032851589, 10076369541, 10119317598, 10161695518, 10203503032,
  10244740355, 10285408097, 10325505812, 10365033110, 10403989488, 10442374412, 10480187409, 10517427885, 10554095217, 10590189304,
  10625709455, 10660654949, 10695025032, 10728818917, 10762035784, 10794674778, 10826735109, 10858215851, 10889116042, 10919434683,
  10949170843, 10978323446, 11006891377, 11034873590, 11062268888, 11089076368, 11115294858, 11140923030, 11165959511, 11190402881,
  11214251674, 11237504497, 11260159785, 11282215922, 11303671240, 11324524018, 11344772610, 11364415183, 11383449844, 11401874641,
  11419687759, 11436887225, 11453470696, 11469436079, 11484781139, 11499503438, 11513600703, 11527070323, 11539909909, 11552116653,
  11563687886, 11574620788, 11584912433, 11594559820, 11603559824, 11611909190, 11619604571, 11626642503, 11633019399, 11638731554,
  11643775097, 11648146156, 11651840559, 11654853973, 11657181895, 11658819639, 11659762325, 11660004868, 11659541961, 11658368062,
  11656477373, 11653863889, 11650521221, 11646442657, 11641621133, 11636049198, 11629718973, 11622622110, 11614749734, 11606092406,
  11596639976, 11586381531, 11575305275, 11563398371, 11550646755, 11537034853, 11522545232, 11507158074, 11490849539, 11474156639,
  11457077669, 11439610899, 11421754587, 11403568573, 11385080103, 11366194756, 11346910729, 11327221933, 11307130793, 11286635450,
  11265734024, 11244424614, 11222700913, 11200565372, 11178016031, 11155050907, 11131667999, 11107860762, 11083622565, 11058960452,
  11033881548, 11008365243, 10982404678, 10956016401, 10929193519, 10901938572, 10874273250, 10846161777, 10817597009, 10788581437,
  10759122490, 10729207962, 10698835423, 10668002404, 10636706428, 10604944976, 10572720601, 10540030755, 10506867684, 10473228732,
  10439116487, 10404528260, 10369471971, 10333934239, 10297896076, 10261365422, 10224339393, 10186908681, 10148898983, 10110390582,
  10071380464, 10031865572, 9991842809, 9951309033, 9910261059, 9868695657, 9826603650, 9783987621, 9740844199, 9697169963,
  9652961443, 9608215115, 9562921214, 9517082308, 9470694712, 9423754697, 9376258451, 9328195647, 9279568841, 9230374064,
  9180607257, 9130264307, 9079341034, 9027833191, 8975736456, 8923039511, 8869744824, 8815847852, 8761343971, 8706228476,
  8650496581, 8594231186, 8537500663, 8480123669, 8422109810, 8363438802, 8304105138, 8244118599, 8183458091, 8122117814,
  8060186878, 7997564083, 7934243243, 7870218073, 7805482130, 7740028849, 7673851546, 7606960510, 7539331571, 7470957599,
  7401831269, 7331963127, 7261327483, 7189916538, 7117740991, 7044773894, 6971064429, 6896565727, 6821249521, 6745106795,
  6668128259, 6590304404, 6511646328, 6432123107, 6351724446, 6270439790, 6188258245, 6105191107, 6021204346, 5936286090,
  5850424134, 5763640202, 5675905125, 5587153502, 5497425861, 5406695708, 5314925908, 5222142296, 5128284689, 5033388486,
  4937379265, 4840278200, 4742056470, 4642693222, 4542172514, 4440470038, 4337560281, 4233424307, 4128038441, 4021378140,
  3913419633, 3804130561, 3693506834, 3581493064, 3468057361, 3353166101, 3236783478, 3118871220, 2999389462, 2878294556,
  2755540974, 2631079264, 2504867854, 2376834741, 2246917967, 2115050325, 1981158089, 1845160333, 1706968356, 1566483272,
  1423599129, 1278184355, 1130097389, 979175360, 825227660, 668030335, 507309577, 342730025, 173864051, 0]

private def c172_out : List Nat :=
[0, 117183486, 233778494, 349784840, 465202325, 580030739, 694269858, 807919445, 920979248, 1033449001,
  1145328423, 1256617219, 1367315076, 1477421667, 1586936646, 1695859651, 1804190301, 1911928196, 2019072918, 2125624029,
  2231581070, 2336943561, 2441710999, 2545882858, 2649458589, 2752437616, 2854819338, 2956603126, 3057788323, 3158374242,
  3258360164, 3357745339, 3456528980, 3554710266, 3652288335, 3749262286, 3845631174, 3941394009, 4036549750, 4131097304,
  4225035520, 4318363187, 4411079025, 4503181681, 4594669717, 4685541604, 4775795706, 4865430258, 4954446627, 5042846162,
  5130630196, 5217800042, 5304357354, 5390303934, 5475641026, 5560369856, 5644491607, 5728007469, 5810918615, 5893226199,
  5974931359, 6056035189, 6136538790, 6216443246, 6295749623, 6374458969, 6452572288, 6530090541, 6607014722, 6683345862,
  6759084865, 6834232592, 6908789993, 6982757974, 7056137450, 7128929456, 7201134814, 7272754299, 7343788696, 7414238830,
  7484105448, 7553389281, 7622091039, 7690211415, 7757751083, 7824710727, 7891091014, 7956892560, 8022115964, 8086761835,
  8150830764, 8214323383, 8277240244, 8339581785, 8401348488, 8462540815, 8523159752, 8583205267, 8642677794, 8701577748,
  8759905522, 8817661491, 8874846008, 8931459406, 8987501997, 9042974038, 9097875799, 9152207530, 9205969459, 9259161793,
  9311784716, 9363838355, 9415322851, 9466238324, 9516584869, 9566362561, 9615571413, 9664211453, 9712282686, 9759785093,
  9806718632, 9853083236, 9898878814, 9944105251, 9988762366, 10032849994, 10076367944, 10119315999, 10161693917, 10203501430,
  10244738751, 10285406492, 10325504205, 10365031502, 10403987879, 10442372802, 10480185798, 10517426274, 10554093606, 10590187692,
  10625707843, 10660653337, 10695023420, 10728817305, 10762034172, 10794673166, 10826733497, 10858214239, 10889114431, 10919433073,
  10949169234, 10978321838, 11006889770, 11034871984, 11062267284, 11089074765, 11115293257, 11140921431, 11165957914, 11190401286,
  11214250081, 11237502906, 11260158196, 11282214335, 11303669656, 11324522437, 11344771032, 11364413608, 11383448272, 11401873072,
  11419686193, 11436885662, 11453469136, 11469434522, 11484779586, 11499501889, 11513599157, 11527068781, 11539908371, 11552115119,
  11563686357, 11574619263, 11584910913, 11594558305, 11603558314, 11611907685, 11619603071, 11626641008, 11633017909, 11638730069,
  11643773617, 11648144681, 11651839089, 11654852508, 11657180435, 11658818185, 11659760876, 11660003425, 11659540524, 11658366631,
  11656475948, 11653862470, 11650519808, 11646441250, 11641619733, 11636047804, 11629717586, 11622620730, 11614748361, 11606091040,
  11596638617, 11586380179, 11575303930, 11563397033, 11550645424, 11537033529, 11522543916, 11507156766, 11490848238, 11474155346,
  11457076384, 11439609621, 11421753317, 11403567311, 11385078849, 11366193510, 11346909491, 11327220703, 11307129571, 11286634236,
  11265732818, 11244423416, 11222699723, 11200564190, 11178014856, 11155049740, 11131666840, 11107859610, 11083621421, 11058959315,
  11033880419, 11008364122, 10982403565, 10956015295, 10929192421, 10901937482, 10874272167, 10846160701, 10817595940, 10788580376,
  10759121436, 10729206915, 10698834383, 10668001372, 10636705404, 10604943959, 10572719592, 10540029753, 10506866689, 10473227744,
  10439115506, 10404527286, 10369471005, 10333933281, 10297895126, 10261364479, 10224338457, 10186907753, 10148898063, 10110389670,
  10071379559, 10031864675, 9991841919, 9951308150, 9910260183, 9868694789, 9826602789, 9783986768, 9740843354, 9697169126,
  9652960614, 9608214294, 9562920400, 9517081502, 9470693914, 9423753907, 9376257668, 9328194872, 9279568074, 9230373305,
  9180606505, 9130263562, 9079340297, 9027832461, 8975735734, 8923038797, 8869744118, 8815847154, 8761343281, 8706227794,
  8650495906, 8594230518, 8537500003, 8480123017, 8422109166, 8363438165, 8304104508, 8244117977, 8183457476, 8122117206,
  8060186277, 7997563490, 7934242657, 7870217495, 7805481559, 7740028286, 7673850991, 7606959963, 7539331032, 7470957067,
  7401830744, 7331962609, 7261326973, 7189916036, 7117740497, 7044773408, 6971063951, 6896565257, 6821249059, 6745106340,
  6668127811, 6590303964, 6511645896, 6432122683, 6351724030, 6270439382, 6188257845, 6105190715, 6021203962, 5936285714,
  5850423765, 5763639840, 5675904770, 5587153154, 5497425520, 5406695375, 5314925582, 5222141978, 5128284379, 5033388184,
  4937378971, 4840277914, 4742056192, 4642692952, 4542172251, 4440469782, 4337560032, 4233424065, 4128038206, 4021377913,
  3913419414, 3804130349, 3693506629, 3581492867, 3468057172, 3353165920, 3236783305, 3118871055, 2999389304, 2878294405,
  2755540830, 2631079128, 2504867726, 2376834620, 2246917854, 2115050220, 1981157992, 1845160244, 1706968275, 1566483198,
  1423599063, 1278184297, 1130097338, 979175317, 825227624, 668030307, 507309556, 342730011, 173864044, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 389 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 259 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 72946533 73512010 1000000 tailC_130_1024 259 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 150977309988 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    150977309988 * 565477 ^ 40 ≤ 19 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 19 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 389, (runPrimalTours 389 130 1024 40 (gsInitList180 389)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 389) (b := 130) (epsP := 1024) (s_sub_b := 259) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 72946533) (bp := 73512010) (p := 565477) (q := 1000000)
    (D := 1000000000) (A := 150977309988) (B := 19) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 389 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 217) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 389 172 44000 2 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 217) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 389 172 44000 16 u130 = c172_out := by
  have ha0 : runPrimalTours 389 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 389 172 44000 16 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 389 172 44000 t u130) (show (16 : Nat) = 14 + 2 from rfl)).trans
      ((runPrimalTours_add 389 172 44000 14 2 u130).trans
        ((congrArg (runPrimalTours 389 172 44000 2) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 389 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 389 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 117183482 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 389 W14_D_FIN W14_EPS_172 (runCone 389 w14OuterCone c172_out) = 117183482 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 117183482 D24 (32863696 * 32863696) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 389 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 389 389 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 389 389 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 389, (gsSchedUQ24_180 389 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 389 w14OuterStages = (runPrimalTours 389 172 W14_EPS_172 16 (runPrimalTours 389 130 W14_EPS_PRE 40 (gsInitList180 389))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 389 w14OuterStages = (runPrimalTours 389 172 44000 16 (runPrimalTours 389 130 1024 40 (gsInitList180 389))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 16 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 389 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 389) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 389) (le_refl 389)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 389) (le_refl 389)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 117183482 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 389 W14_D_FIN W14_EPS_172
            (runCone 389 w14OuterCone (gsSchedUQ24_180 389 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 389 W14_D_FIN W14_EPS_172 (runCone 389 w14OuterCone c172_out) := hmono_n
      _ = 117183482 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((117183482 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((32863696 * 32863696 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
