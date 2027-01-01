import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 390` Hermite Multiplier (`gamma = 33144377 / 1000000 = 33.144377`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x17` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `117469807` (`gamma_exact = 33.144376 <= 33.144377`).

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
def W14_GAMMA_NUM : Nat := 33144377
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 17 W14_EPS_172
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
[0, 982570432, 1960089088, 2932555968, 3899971072, 4862334400, 5819645952, 6771905728, 7719113728, 8661269952,
  9598374400, 10530427072, 11457427968, 12379377088, 13296274432, 14208120000, 15114913792, 16016655808, 16913346048, 17804984512,
  18691571200, 19573106112, 20449589248, 21321020608, 22187400192, 23048728000, 23905004032, 24756228288, 25602400768, 26443521472,
  27279590400, 28110607552, 28936572928, 29757486528, 30573348352, 31384158400, 32189916672, 32990623168, 33786277888, 34576880832,
  35362432000, 36142931392, 36918379008, 37688774848, 38454118912, 39214411200, 39969651712, 40719840448, 41464977408, 42205062592,
  42940096000, 43670077632, 44395007488, 45114885568, 45829711872, 46539486400, 47244209152, 47943880128, 48638499328, 49328066752,
  50012582400, 50692046272, 51366458368, 52035818688, 52700127232, 53359384000, 54013588992, 54662742208, 55306843648, 55945893312,
  56579891200, 57208837312, 57832731648, 58451574208, 59065364992, 59674104000, 60277791232, 60876426688, 61470010368, 62058542272,
  62642022400, 63220450752, 63793827328, 64362152128, 64925425152, 65483646400, 66036815872, 66584933568, 67127999488, 67666013632,
  68198976000, 68726886592, 69249745408, 69767552448, 70280307712, 70788011200, 71290662912, 71788262848, 72280811008, 72768307392,
  73250752000, 73728144832, 74200485888, 74667775168, 75130012672, 75587198400, 76039332352, 76486414528, 76928444928, 77365423552,
  77797350400, 78224225472, 78646048768, 79062820288, 79474540032, 79881208000, 80282824192, 80679388608, 81070901248, 81457362112,
  81838771200, 82215128512, 82586434048, 82952687808, 83313889792, 83670040000, 84021138432, 84367185088, 84708179968, 85044123072,
  85375014400, 85700853952, 86021641728, 86337377728, 86648061952, 86953694400, 87254275072, 87549803968, 87840281088, 88125706432,
  88406080000, 88681401792, 88951671808, 89216890048, 89477056512, 89732171200, 89982234112, 90227245248, 90467204608, 90702112192,
  90931968000, 91156772032, 91376524288, 91591224768, 91800873472, 92005470400, 92205015552, 92399508928, 92588950528, 92773340352,
  92952678400, 93126964672, 93296199168, 93460381888, 93619512832, 93773592000, 93922619392, 94066595008, 94205518848, 94339390912,
  94468211200, 94591979712, 94710696448, 94824361408, 94932974592, 95036536000, 95135045632, 95228503488, 95316909568, 95400263872,
  95478566400, 95551817152, 95620016128, 95683163328, 95741258752, 95794302400, 95842294272, 95885234368, 95923122688, 95955959232,
  95983744000, 96006476992, 96024158208, 96036787648, 96044365312, 96046891200, 96044365312, 96036787648, 96024158208, 96006476992,
  95983744000, 95955959232, 95923122688, 95885234368, 95842294272, 95794302400, 95741258752, 95683163328, 95620016128, 95551817152,
  95478566400, 95400263872, 95316909568, 95228503488, 95135045632, 95036536000, 94932974592, 94824361408, 94710696448, 94591979712,
  94468211200, 94339390912, 94205518848, 94066595008, 93922619392, 93773592000, 93619512832, 93460381888, 93296199168, 93126964672,
  92952678400, 92773340352, 92588950528, 92399508928, 92205015552, 92005470400, 91800873472, 91591224768, 91376524288, 91156772032,
  90931968000, 90702112192, 90467204608, 90227245248, 89982234112, 89732171200, 89477056512, 89216890048, 88951671808, 88681401792,
  88406080000, 88125706432, 87840281088, 87549803968, 87254275072, 86953694400, 86648061952, 86337377728, 86021641728, 85700853952,
  85375014400, 85044123072, 84708179968, 84367185088, 84021138432, 83670040000, 83313889792, 82952687808, 82586434048, 82215128512,
  81838771200, 81457362112, 81070901248, 80679388608, 80282824192, 79881208000, 79474540032, 79062820288, 78646048768, 78224225472,
  77797350400, 77365423552, 76928444928, 76486414528, 76039332352, 75587198400, 75130012672, 74667775168, 74200485888, 73728144832,
  73250752000, 72768307392, 72280811008, 71788262848, 71290662912, 70788011200, 70280307712, 69767552448, 69249745408, 68726886592,
  68198976000, 67666013632, 67127999488, 66584933568, 66036815872, 65483646400, 64925425152, 64362152128, 63793827328, 63220450752,
  62642022400, 62058542272, 61470010368, 60876426688, 60277791232, 59674104000, 59065364992, 58451574208, 57832731648, 57208837312,
  56579891200, 55945893312, 55306843648, 54662742208, 54013588992, 53359384000, 52700127232, 52035818688, 51366458368, 50692046272,
  50012582400, 49328066752, 48638499328, 47943880128, 47244209152, 46539486400, 45829711872, 45114885568, 44395007488, 43670077632,
  42940096000, 42205062592, 41464977408, 40719840448, 39969651712, 39214411200, 38454118912, 37688774848, 36918379008, 36142931392,
  35362432000, 34576880832, 33786277888, 32990623168, 32189916672, 31384158400, 30573348352, 29757486528, 28936572928, 28110607552,
  27279590400, 26443521472, 25602400768, 24756228288, 23905004032, 23048728000, 22187400192, 21321020608, 20449589248, 19573106112,
  18691571200, 17804984512, 16913346048, 16016655808, 15114913792, 14208120000, 13296274432, 12379377088, 11457427968, 10530427072,
  9598374400, 8661269952, 7719113728, 6771905728, 5819645952, 4862334400, 3899971072, 2932555968, 1960089088, 982570432,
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
[0, 141436125, 282151594, 422146170, 561419632, 699971779, 837802425, 974911403, 1111298560, 1246963759,
  1381906884, 1516127830, 1649626506, 1782402836, 1914456758, 2045788223, 2176397196, 2306283655, 2435447589, 2563889001,
  2691607905, 2818604325, 2944878298, 3070429870, 3195259098, 3319366049, 3442750798, 3565413430, 3687354039, 3808572727,
  3929069604, 4048844788, 4167898403, 4286230581, 4403841460, 4520731185, 4636899907, 4752347781, 4867074968, 4981081634,
  5094367949, 5206934087, 5318780227, 5429906549, 5540313244, 5650000513, 5758968560, 5867217590, 5974747808, 6081559420,
  6187652632, 6293027650, 6397684680, 6501623931, 6604845611, 6707349925, 6809137078, 6910207270, 7010560699, 7110197559,
  7209118042, 7307322336, 7404810623, 7501583081, 7597639884, 7692981200, 7787607191, 7881518013, 7974713816, 8067194746,
  8158960942, 8250012536, 8340349649, 8429972396, 8518880880, 8607075197, 8694555431, 8781321657, 8867373938, 8952712325,
  9037336858, 9121247565, 9204444460, 9286927544, 9368696805, 9449752217, 9530093738, 9609721310, 9688634858, 9766834291,
  9844319500, 9921090358, 9997146719, 10072488418, 10147115268, 10221027062, 10294223571, 10366704543, 10438469704, 10509518752,
  10579851363, 10649467184, 10718365835, 10786546909, 10854009967, 10920754542, 10986780133, 11052086206, 11116672192, 11180537485,
  11243681440, 11306103373, 11367802557, 11428778220, 11489029546, 11548555669, 11607355672, 11665428584, 11722773377, 11779388961,
  11835274183, 11890427820, 11944848577, 11998535079, 12051485866, 12103699388, 12155173993, 12205907920, 12255899288, 12305146080,
  12353646126, 12401397082, 12448396393, 12494646183, 12540148619, 12584905749, 12628919459, 12672191683, 12714724316, 12756519937,
  12797579764, 12837905624, 12877499306, 12916362562, 12954497107, 12991904618, 13028586736, 13064545063, 13099781118, 13134296430,
  13168092489, 13201170747, 13233532619, 13265179482, 13296112627, 13326333355, 13355842928, 13384642570, 13412733467, 13440116716,
  13466793425, 13492764663, 13518031460, 13542594807, 13566455654, 13589614911, 13612073449, 13633832044, 13654891486, 13675252524,
  13694915865, 13713882175, 13732152078, 13749726830, 13766608205, 13782796568, 13798292354, 13813095839, 13827207256, 13840626910,
  13853354942, 13865391447, 13876737206, 13887392213, 13897356417, 13906629719, 13915211970, 13923102971, 13930302476, 13936810318,
  13942626145, 13947749555, 13952180091, 13955917382, 13958960861, 13961309906, 13962963983, 13963922353, 13964184663, 13963750202,
  13962618046, 13960787209, 13958256642, 13955025231, 13951091956, 13946455566, 13941114742, 13935068093, 13928314155, 13920851563,
  13912678701, 13903793873, 13894195304, 13883881398, 13872850349, 13861099860, 13848627965, 13835432508, 13821511066, 13806861433,
  13791480956, 13775367276, 13758517480, 13740928840, 13722598427, 13703523176, 13683699921, 13663125336, 13641795922, 13619708064,
  13596857992, 13573241776, 13548855335, 13523694369, 13497754582, 13471031284, 13443519577, 13415214342, 13386110225, 13356201619,
  13325482655, 13293947173, 13261588712, 13228400480, 13194375419, 13159505972, 13123784166, 13087201572, 13049749262, 13011417756,
  12972196965, 12932076120, 12891043724, 12849087359, 12806193619, 12762347953, 12717534464, 12671735666, 12624932118, 12577101976,
  12528220329, 12478257481, 12427818984, 12376912762, 12325525434, 12273638017, 12221258452, 12168383859, 12115104932, 12061247372,
  12006891464, 11952034197, 11896672517, 11840803330, 11784423497, 11727529837, 11670119123, 11612182180, 11553721596, 11494734003,
  11435215983, 11375164070, 11314574743, 11253438241, 11191757135, 11129527745, 11066746345, 11003409127, 10939505769, 10875038830,
  10810004346, 10744398261, 10678216467, 10611454789, 10544108983, 10476174734, 10407640727, 10338509435, 10268776320, 10198436764,
  10127486066, 10055919445, 9983819807, 9911255530, 9838045275, 9764198655, 9689695391, 9614529983, 9538712218, 9462221008,
  9385050559, 9307289988, 9228838103, 9149688723, 9069835572, 8989272213, 8907992090, 8825988525, 8743271816, 8659817801,
  8575619358, 8490669171, 8404977794, 8318519548, 8231286642, 8143289785, 8054502039, 7964972597, 7874654600, 7783519792,
  7691559168, 7598763451, 7505123144, 7410649357, 7315311178, 7219098327, 7122000262, 7024006104, 6925127163, 6825329426,
  6724601037, 6622929807, 6520337478, 6416794899, 6312236688, 6206703394, 6100168543, 5992595021, 5884008688, 5774349383,
  5663652530, 5551843733, 5438944194, 5324925121, 5209765691, 5093449995, 4975953759, 4857251505, 4737324337, 4616148620,
  4493699854, 4369954315, 4244879693, 4118471950, 3990675756, 3861459282, 3730788970, 3598629086, 3464941435, 3329686237,
  3192819938, 3054297112, 2914068420, 2772092415, 2628297235, 2482621080, 2334996922, 2185351240, 2033603344, 1879664808,
  1723437071, 1564814573, 1403666219, 1239851045, 1073206947, 903544341, 730640705, 554224379, 373963584, 189437855,
  0]

private def eVec130 : List Nat :=
[0, 13313964, 26548169, 39702090, 52775219, 65767058, 78677122, 91504937, 104250044, 116911994,
  129490349, 141984686, 154394589, 166719656, 178959497, 191113731, 203181988, 215163910, 227059150, 238867370,
  250588242, 262221449, 273766685, 285223653, 296592065, 307871644, 319062122, 330163239, 341174747, 352096405,
  362927981, 373669254, 384320010, 394880043, 405349157, 415727164, 426013883, 436209144, 446312782, 456324642,
  466244575, 476072442, 485808110, 495451453, 505002354, 514460702, 523826395, 533099335, 542279433, 551366608,
  560360783, 569261889, 578069864, 586784652, 595406203, 603934473, 612369427, 620711033, 628959264, 637114104,
  645175538, 653143558, 661018162, 668799355, 676487145, 684081547, 691582581, 698990270, 706304647, 713525745,
  720653605, 727688272, 734629796, 741478232, 748233638, 754896079, 761465624, 767942344, 774326318, 780617626,
  786816356, 792922595, 798936440, 804857987, 810687339, 816424602, 822069885, 827623302, 833084970, 838455010,
  843733546, 848920707, 854016624, 859021430, 863935266, 868758271, 873490590, 878132372, 882683766, 887144927,
  891516011, 895797179, 899988593, 904090418, 908102822, 912025977, 915860055, 919605234, 923261692, 926829609,
  930309171, 933700563, 937003973, 940219592, 943347614, 946388233, 949341647, 952208056, 954987662, 957680668,
  960287280, 962807705, 965242154, 967590837, 969853969, 972031764, 974124439, 976132213, 978055305, 979893939,
  981648337, 983318724, 984905328, 986408792, 987829756, 989168855, 990426718, 991603970, 992701232, 993719119,
  994658241, 995519204, 996302609, 997009053, 997639128, 998193422, 998672517, 999076992, 999407421, 999664373,
  999848414, 999960104, 1000000000, 999968654, 999866615, 999694426, 999452627, 999141752, 998762334, 998314900,
  997799973, 997218072, 996569713, 995855406, 995075659, 994230975, 993321853, 992348790, 991312278, 990212804,
  989050852, 987826904, 986541435, 985194921, 983787829, 982320626, 980793774, 979207733, 977562957, 975859899,
  974099006, 972280723, 970405493, 968473752, 966485936, 964442476, 962343801, 960190334, 957982497, 955720709,
  953405385, 951036936, 948615771, 946142295, 943616911, 941040019, 938412014, 935733289, 933004235, 930225239,
  927396686, 924518955, 921592426, 918617474, 915594471, 912523788, 909405790, 906240842, 903029305, 899771537,
  896467894, 893118729, 889724391, 886285230, 882801588, 879273809, 875702232, 872087194, 868429029, 864728068,
  860984642, 857199077, 853371696, 849502822, 845592774, 841641869, 837650420, 833618739, 829547137, 825435920,
  821285393, 817095858, 812867615, 808600963, 804296196, 799953608, 795573489, 791156129, 786701814, 782210828,
  777683453, 773119969, 768520655, 763885784, 759215632, 754510469, 749770565, 744996187, 740187600, 735345067,
  730468850, 725559207, 720616396, 715640671, 710632287, 705591494, 700518541, 695413676, 690277145, 685109190,
  679910054, 674679977, 669449900, 664219823, 658989746, 653759669, 648529592, 643299515, 638069438, 632839361,
  627609284, 622379207, 617149130, 611919053, 606688976, 601458899, 596228822, 590998745, 585768668, 580538591,
  575308514, 570078437, 564848360, 559618283, 554388206, 549158129, 543928052, 538697975, 533467898, 528237821,
  523007744, 517777667, 512547590, 507317513, 502087436, 496857359, 491627282, 486397205, 481167128, 475937051,
  470706974, 465476897, 460246820, 455016743, 449786666, 444556589, 439326512, 434096435, 428866358, 423636281,
  418406204, 413176127, 407946050, 402715973, 397485896, 392255819, 387025742, 381795665, 376565588, 371335511,
  366105434, 360875357, 355645280, 350415203, 345185126, 339955049, 334724972, 329494895, 324264818, 319034741,
  313804664, 308574587, 303344510, 298114433, 292884356, 287654279, 282424202, 277194125, 271964048, 266733971,
  261503894, 256273817, 251043740, 245813663, 240583586, 235353509, 230123432, 224893354, 219663276, 214433198,
  209203120, 203973042, 198742964, 193512886, 188282808, 183052730, 177822652, 172592574, 167362496, 162132418,
  156902340, 151672262, 146442184, 141212106, 135982028, 130751950, 125521872, 120291794, 115061716, 109831638,
  104601560, 99371482, 94141404, 88911326, 83681248, 78451170, 73221092, 67991014, 62760936, 57530858,
  52300780, 47070702, 41840624, 36610546, 31380468, 26150390, 20920312, 15690234, 10460156, 5230078,
  0]

private def u130 : List Nat :=
[0, 141436126, 282151595, 422146171, 561419634, 699971781, 837802427, 974911406, 1111298563, 1246963762,
  1381906887, 1516127834, 1649626510, 1782402840, 1914456762, 2045788228, 2176397201, 2306283660, 2435447594, 2563889007,
  2691607911, 2818604331, 2944878305, 3070429877, 3195259105, 3319366056, 3442750806, 3565413438, 3687354047, 3808572735,
  3929069612, 4048844797, 4167898412, 4286230590, 4403841469, 4520731195, 4636899917, 4752347791, 4867074978, 4981081645,
  5094367960, 5206934098, 5318780238, 5429906560, 5540313256, 5650000525, 5758968572, 5867217602, 5974747820, 6081559433,
  6187652645, 6293027663, 6397684693, 6501623944, 6604845625, 6707349939, 6809137092, 6910207284, 7010560713, 7110197574,
  7209118057, 7307322351, 7404810638, 7501583096, 7597639899, 7692981216, 7787607207, 7881518029, 7974713832, 8067194762,
  8158960958, 8250012553, 8340349666, 8429972413, 8518880897, 8607075214, 8694555448, 8781321674, 8867373956, 8952712343,
  9037336876, 9121247583, 9204444478, 9286927562, 9368696823, 9449752235, 9530093757, 9609721329, 9688634877, 9766834310,
  9844319519, 9921090377, 9997146738, 10072488437, 10147115288, 10221027082, 10294223591, 10366704563, 10438469724, 10509518772,
  10579851383, 10649467204, 10718365855, 10786546929, 10854009987, 10920754563, 10986780154, 11052086227, 11116672213, 11180537506,
  11243681461, 11306103394, 11367802578, 11428778241, 11489029567, 11548555690, 11607355693, 11665428605, 11722773399, 11779388983,
  11835274205, 11890427842, 11944848599, 11998535101, 12051485888, 12103699410, 12155174015, 12205907942, 12255899310, 12305146102,
  12353646148, 12401397104, 12448396415, 12494646205, 12540148641, 12584905771, 12628919481, 12672191705, 12714724338, 12756519959,
  12797579786, 12837905646, 12877499328, 12916362584, 12954497129, 12991904640, 13028586758, 13064545085, 13099781140, 13134296452,
  13168092511, 13201170769, 13233532641, 13265179504, 13296112649, 13326333377, 13355842950, 13384642592, 13412733489, 13440116738,
  13466793447, 13492764685, 13518031482, 13542594829, 13566455676, 13589614933, 13612073471, 13633832066, 13654891508, 13675252546,
  13694915887, 13713882197, 13732152100, 13749726852, 13766608227, 13782796590, 13798292376, 13813095861, 13827207278, 13840626932,
  13853354964, 13865391469, 13876737228, 13887392235, 13897356439, 13906629741, 13915211992, 13923102993, 13930302498, 13936810340,
  13942626166, 13947749576, 13952180112, 13955917403, 13958960882, 13961309927, 13962964004, 13963922374, 13964184684, 13963750223,
  13962618067, 13960787230, 13958256663, 13955025252, 13951091977, 13946455587, 13941114763, 13935068113, 13928314175, 13920851583,
  13912678721, 13903793893, 13894195324, 13883881418, 13872850369, 13861099880, 13848627985, 13835432528, 13821511086, 13806861453,
  13791480975, 13775367295, 13758517499, 13740928859, 13722598446, 13703523195, 13683699940, 13663125355, 13641795941, 13619708083,
  13596858011, 13573241794, 13548855353, 13523694387, 13497754600, 13471031302, 13443519595, 13415214360, 13386110243, 13356201637,
  13325482673, 13293947191, 13261588729, 13228400497, 13194375436, 13159505989, 13123784183, 13087201589, 13049749279, 13011417773,
  12972196982, 12932076136, 12891043740, 12849087375, 12806193635, 12762347969, 12717534480, 12671735682, 12624932134, 12577101992,
  12528220344, 12478257496, 12427818999, 12376912777, 12325525449, 12273638032, 12221258467, 12168383874, 12115104947, 12061247386,
  12006891478, 11952034211, 11896672531, 11840803344, 11784423511, 11727529851, 11670119137, 11612182194, 11553721609, 11494734016,
  11435215996, 11375164083, 11314574756, 11253438254, 11191757148, 11129527758, 11066746357, 11003409139, 10939505781, 10875038842,
  10810004358, 10744398273, 10678216479, 10611454801, 10544108995, 10476174745, 10407640738, 10338509446, 10268776331, 10198436775,
  10127486077, 10055919456, 9983819818, 9911255541, 9838045285, 9764198665, 9689695401, 9614529993, 9538712228, 9462221018,
  9385050569, 9307289998, 9228838112, 9149688732, 9069835581, 8989272222, 8907992099, 8825988534, 8743271825, 8659817810,
  8575619367, 8490669179, 8404977802, 8318519556, 8231286650, 8143289793, 8054502047, 7964972605, 7874654608, 7783519800,
  7691559175, 7598763458, 7505123151, 7410649364, 7315311185, 7219098334, 7122000269, 7024006111, 6925127169, 6825329432,
  6724601043, 6622929813, 6520337484, 6416794905, 6312236694, 6206703400, 6100168549, 5992595026, 5884008693, 5774349388,
  5663652535, 5551843738, 5438944199, 5324925126, 5209765696, 5093450000, 4975953763, 4857251509, 4737324341, 4616148624,
  4493699858, 4369954319, 4244879697, 4118471954, 3990675759, 3861459285, 3730788973, 3598629089, 3464941438, 3329686240,
  3192819941, 3054297115, 2914068423, 2772092417, 2628297237, 2482621082, 2334996924, 2185351242, 2033603346, 1879664810,
  1723437073, 1564814575, 1403666220, 1239851046, 1073206948, 903544342, 730640706, 554224380, 373963585, 189437856,
  0]

private def c172_m0 : List Nat :=
[0, 117469839, 234351373, 350644430, 466348824, 581464357, 695990819, 809927985, 923275619, 1036033469,
  1148201269, 1259778738, 1370765580, 1481161483, 1590966120, 1700179145, 1808800195, 1916828890, 2024264830, 2131107597,
  2237356752, 2343011837, 2448072372, 2552537854, 2656407757, 2759681531, 2862358601, 2964438366, 3065920197, 3166803436,
  3267087397, 3366771361, 3465854577, 3564336259, 3662215586, 3759491696, 3856163688, 3952230617, 4047691492, 4142545273,
  4236790866, 4330427122, 4423452828, 4515866705, 4607667399, 4698853474, 4789423399, 4879375539, 4968708128, 5057422534,
  5145520107, 5233002178, 5319870061, 5406125409, 5491770026, 5576805155, 5661232021, 5745051808, 5828265706, 5910874887,
  5992880507, 6074283702, 6155085566, 6235287201, 6314889691, 6393894102, 6472301482, 6550112835, 6627329121, 6703951335,
  6779980508, 6855417544, 6930263303, 7004518737, 7078184750, 7151262258, 7223752296, 7295655685, 7366973201, 7437705630,
  7507853795, 7577418444, 7646400307, 7714800095, 7782618501, 7849856199, 7916513873, 7982592189, 8048091765, 8113013198,
  8177357098, 8241124056, 8304314704, 8366929594, 8428969164, 8490433895, 8551324250, 8611641215, 8671384758, 8730555313,
  8789153294, 8847179095, 8904633091, 8961515635, 9017827059, 9073567676, 9128737743, 9183337531, 9237367288, 9290827243,
  9343717602, 9396038550, 9447790214, 9498972736, 9549586234, 9599630804, 9649106521, 9698013397, 9746351461, 9794120718,
  9841321149, 9887952712, 9934015340, 9979508942, 10024433402, 10068788540, 10112574191, 10155790164, 10198436242, 10240512183,
  10282017718, 10322953062, 10363318825, 10403114561, 10442339880, 10480994279, 10519077224, 10556588242, 10593526739, 10629892092,
  10665684200, 10700902372, 10735545887, 10769613991, 10803105897, 10836020785, 10868357800, 10900116151, 10931294914, 10961893126,
  10991909788, 11021343969, 11050194593, 11078460545, 11106140779, 11133234098, 11159739599, 11185656110, 11210982303, 11235716805,
  11259858196, 11283405010, 11306355854, 11328709162, 11350463319, 11371616658, 11392167457, 11412114070, 11431454664, 11450187346,
  11468310164, 11485821303, 11502718789, 11519000281, 11534663685, 11549706766, 11564127086, 11577922371, 11591090012, 11603627619,
  11615532384, 11626801638, 11637432561, 11647422227, 11656767635, 11665465660, 11673513047, 11680906449, 11687642402, 11693717318,
  11699127494, 11703869058, 11707938138, 11711330561, 11714041995, 11716067937, 11717403701, 11718044407, 11717984971, 11717220084,
  11715744205, 11713551536, 11710636072, 11706991424, 11702610880, 11697487376, 11691613461, 11684981257, 11677582414, 11669408058,
  11660448750, 11650694341, 11640133917, 11628755681, 11616546797, 11603493201, 11589579319, 11574787718, 11559098580, 11542488065,
  11525493185, 11508112236, 11490343486, 11472185195, 11453697202, 11434906753, 11415719426, 11396133419, 11376142644, 11355749525,
  11334952203, 11313748797, 11292137408, 11270111727, 11247674206, 11224822885, 11201555781, 11177870893, 11153761676, 11129221499,
  11104257406, 11078876523, 11053058239, 11026795695, 11000105438, 10972980577, 10945423650, 10917456348, 10889042895, 10860176147,
  10830858596, 10801097669, 10770881161, 10740206642, 10709071644, 10677473689, 10645410257, 10612883902, 10579892076, 10546427025,
  10512486093, 10478071868, 10443181661, 10407823393, 10371983681, 10335643539, 10298810905, 10261482896, 10223750204, 10185438526,
  10146628146, 10107316048, 10067499177, 10027174434, 9986338678, 9944988724, 9903121343, 9860727356, 9817809348, 9774363946,
  9730387731, 9685877231, 9640828923, 9595233042, 9549092156, 9502402580, 9455160585, 9407362359, 9358997575, 9310068789,
  9260572033, 9210503246, 9159858316, 9108633063, 9056823240, 9004424526, 8951425601, 8897828935, 8843629984, 8788824124,
  8733406650, 8677372775, 8620805400, 8563772898, 8506093924, 8447778086, 8388805098, 8329169454, 8268880935, 8207918447,
  8146276190, 8084043274, 8021118500, 7957495680, 7893168531, 7828130608, 7762375348, 7695896065, 7628703050, 7560772131,
  7492096179, 7422667869, 7352497747, 7281560124, 7209847200, 7137369673, 7064100596, 6990089152, 6915288470, 6839670285,
  6763225579, 6685945063, 6607819229, 6528859174, 6449033973, 6368333333, 6286746698, 6204263173, 6120894055, 6036605314,
  5951385078, 5865221142, 5778135230, 5690098173, 5601044570, 5511014949, 5419982817, 5327911037, 5234825446, 5140665859,
  5045467676, 4949156476, 4851753431, 4753229722, 4653564494, 4552741806, 4450737350, 4347525613, 4243087659, 4137399813,
  4030437532, 3922177046, 3812585994, 3701660287, 3589344537, 3475606855, 3360413615, 3243729013, 3125514775, 3005731037,
  2884334151, 2761278589, 2636514899, 2510001510, 2381666417, 2251447663, 2119278042, 1985083826, 1848784091, 1710290135,
  1569503071, 1426316948, 1280600195, 1132211249, 980987240, 826737560, 669238255, 508215517, 343333985, 174166031,
  0]

private def c172_out : List Nat :=
[0, 117469809, 234351313, 350644340, 466348705, 581464209, 695990642, 809927780, 923275386, 1036033208,
  1148200980, 1259778421, 1370765236, 1481161112, 1590965722, 1700178720, 1808799744, 1916828413, 2024264327, 2131107069,
  2237356199, 2343011259, 2448071769, 2552537226, 2656407105, 2759680855, 2862357901, 2964437642, 3065919449, 3166802665,
  3267086603, 3366770544, 3465853738, 3564335399, 3662214704, 3759490793, 3856162764, 3952229672, 4047690526, 4142544286,
  4236789859, 4330426095, 4423451782, 4515865640, 4607666315, 4698852371, 4789422277, 4879374398, 4968706969, 5057421357,
  5145518912, 5233000965, 5319868830, 5406124161, 5491768761, 5576803873, 5661230723, 5745050494, 5828264376, 5910873542,
  5992879146, 6074282326, 6155084175, 6235285796, 6314888272, 6393892669, 6472300035, 6550111374, 6627327647, 6703949848,
  6779979008, 6855416031, 6930261778, 7004517199, 7078183200, 7151260696, 7223750722, 7295654100, 7366971605, 7437704023,
  7507852177, 7577416816, 7646398669, 7714798447, 7782616843, 7849854531, 7916512195, 7982590502, 8048090068, 8113011492,
  8177355383, 8241122332, 8304312972, 8366927854, 8428967416, 8490432140, 8551322487, 8611639445, 8671382980, 8730553527,
  8789151501, 8847177296, 8904631285, 8961513822, 9017825240, 9073565851, 9128735912, 9183335694, 9237365446, 9290825396,
  9343715750, 9396036693, 9447788353, 9498970870, 9549584363, 9599628929, 9649104642, 9698011515, 9746349576, 9794118830,
  9841319258, 9887950818, 9934013443, 9979507042, 10024431500, 10068786636, 10112572284, 10155788255, 10198434331, 10240510270,
  10282015804, 10322951146, 10363316908, 10403112642, 10442337960, 10480992358, 10519075302, 10556586319, 10593524816, 10629890169,
  10665682276, 10700900448, 10735543963, 10769612067, 10803103973, 10836018861, 10868355876, 10900114228, 10931292991, 10961891204,
  10991907867, 11021342049, 11050192674, 11078458627, 11106138862, 11133232183, 11159737686, 11185654199, 11210980394, 11235714898,
  11259856291, 11283403108, 11306353954, 11328707265, 11350461426, 11371614768, 11392165570, 11412112187, 11431452784, 11450185469,
  11468308290, 11485819433, 11502716923, 11518998419, 11534661827, 11549704912, 11564125236, 11577920526, 11591088171, 11603625782,
  11615530552, 11626799811, 11637430739, 11647420410, 11656765823, 11665463853, 11673511245, 11680904653, 11687640612, 11693715534,
  11699125716, 11703867286, 11707936372, 11711328802, 11714040243, 11716066192, 11717401963, 11718042676, 11717983247, 11717218368,
  11715742496, 11713549835, 11710634379, 11706989739, 11702609203, 11697485707, 11691611800, 11684979603, 11677580768, 11669406420,
  11660447120, 11650692719, 11640132303, 11628754076, 11616545201, 11603491614, 11589577741, 11574786149, 11559097020, 11542486514,
  11525491643, 11508110703, 11490341962, 11472183680, 11453695696, 11434905256, 11415717938, 11396131940, 11376141174, 11355748064,
  11334950751, 11313747354, 11292135974, 11270110302, 11247672790, 11224821478, 11201554383, 11177869504, 11153760296, 11129220129,
  11104256045, 11078875171, 11053056896, 11026794361, 11000104113, 10972979261, 10945422343, 10917455050, 10889041606, 10860174867,
  10830857325, 10801096407, 10770879908, 10740205398, 10709070409, 10677472463, 10645409040, 10612882694, 10579890877, 10546425835,
  10512484912, 10478070696, 10443180498, 10407822239, 10371982536, 10335642403, 10298809778, 10261481778, 10223749095, 10185437426,
  10146627055, 10107314966, 10067498104, 10027173370, 9986337623, 9944987678, 9903120306, 9860726328, 9817808329, 9774362937,
  9730386731, 9685876240, 9640827942, 9595232070, 9549091193, 9502401627, 9455159641, 9407361424, 9358996649, 9310067872,
  9260571125, 9210502347, 9159857426, 9108632183, 9056822369, 9004423664, 8951424749, 8897828092, 8843629150, 8788823299,
  8733405834, 8677371968, 8620804602, 8563772109, 8506093144, 8447777315, 8388804336, 8329168701, 8268880191, 8207917712,
  8146275464, 8084042557, 8021117792, 7957494981, 7893167841, 7828129927, 7762374676, 7695895402, 7628702396, 7560771487,
  7492095544, 7422667243, 7352497130, 7281559516, 7209846601, 7137369083, 7064100015, 6990088580, 6915287908, 6839669732,
  6763225035, 6685944528, 6607818703, 6528858657, 6449033466, 6368332835, 6286746209, 6204262693, 6120893584, 6036604852,
  5951384625, 5865220698, 5778134795, 5690097747, 5601044153, 5511014541, 5419982418, 5327910647, 5234825065, 5140665487,
  5045467313, 4949156122, 4851753086, 4753229386, 4653564167, 4552741488, 4450737041, 4347525313, 4243087368, 4137399531,
  4030437259, 3922176782, 3812585739, 3701660041, 3589344300, 3475606627, 3360413396, 3243728803, 3125514574, 3005730845,
  2884333968, 2761278415, 2636514735, 2510001355, 2381666271, 2251447527, 2119277915, 1985083709, 1848783983, 1710290036,
  1569502981, 1426316867, 1280600123, 1132211186, 980987186, 826737515, 669238219, 508215490, 343333967, 174166022,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 390 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 260 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 73166865 73734050 1000000 tailC_130_1024 260 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 151648326660 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    151648326660 * 567185 ^ 40 ≤ 22 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 22 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 390, (runPrimalTours 390 130 1024 40 (gsInitList180 390)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 390) (b := 130) (epsP := 1024) (s_sub_b := 260) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 73166865) (bp := 73734050) (p := 567185) (q := 1000000)
    (D := 1000000000) (A := 151648326660) (B := 22) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 390 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 218) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 390 172 44000 3 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 218) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 390 172 44000 17 u130 = c172_out := by
  have ha0 : runPrimalTours 390 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 390 172 44000 17 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 390 172 44000 t u130) (show (17 : Nat) = 14 + 3 from rfl)).trans
      ((runPrimalTours_add 390 172 44000 14 3 u130).trans
        ((congrArg (runPrimalTours 390 172 44000 3) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 390 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 390 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 117469807 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 390 W14_D_FIN W14_EPS_172 (runCone 390 w14OuterCone c172_out) = 117469807 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 117469807 D24 (33144377 * 33144377) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 390 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 390 390 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 390 390 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 390, (gsSchedUQ24_180 390 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 390 w14OuterStages = (runPrimalTours 390 172 W14_EPS_172 17 (runPrimalTours 390 130 W14_EPS_PRE 40 (gsInitList180 390))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 390 w14OuterStages = (runPrimalTours 390 172 44000 17 (runPrimalTours 390 130 1024 40 (gsInitList180 390))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 17 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 390 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 390) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 390) (le_refl 390)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 390) (le_refl 390)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 117469807 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 390 W14_D_FIN W14_EPS_172
            (runCone 390 w14OuterCone (gsSchedUQ24_180 390 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 390 W14_D_FIN W14_EPS_172 (runCone 390 w14OuterCone c172_out) := hmono_n
      _ = 117469807 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((117469807 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((33144377 * 33144377 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
