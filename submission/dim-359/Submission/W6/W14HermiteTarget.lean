import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 359` Hermite Multiplier (`gamma = 25340437 / 1000000 = 25.340437`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x13` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `108461384` (`gamma_exact = 25.340430 <= 25.340437`).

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
def W14_GAMMA_NUM : Nat := 25340437
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 13 W14_EPS_172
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
[0, 904267904, 1803484032, 2697648384, 3586760960, 4470821760, 5349830784, 6223788032, 7092693504, 7956547200,
  8815349120, 9669099264, 10517797632, 11361444224, 12200039040, 13033582080, 13862073344, 14685512832, 15503900544, 16317236480,
  17125520640, 17928753024, 18726933632, 19520062464, 20308139520, 21091164800, 21869138304, 22642060032, 23409929984, 24172748160,
  24930514560, 25683229184, 26430892032, 27173503104, 27911062400, 28643569920, 29371025664, 30093429632, 30810781824, 31523082240,
  32230330880, 32932527744, 33629672832, 34321766144, 35008807680, 35690797440, 36367735424, 37039621632, 37706456064, 38368238720,
  39024969600, 39676648704, 40323276032, 40964851584, 41601375360, 42232847360, 42859267584, 43480636032, 44096952704, 44708217600,
  45314430720, 45915592064, 46511701632, 47102759424, 47688765440, 48269719680, 48845622144, 49416472832, 49982271744, 50543018880,
  51098714240, 51649357824, 52194949632, 52735489664, 53270977920, 53801414400, 54326799104, 54847132032, 55362413184, 55872642560,
  56377820160, 56877945984, 57373020032, 57863042304, 58348012800, 58827931520, 59302798464, 59772613632, 60237377024, 60697088640,
  61151748480, 61601356544, 62045912832, 62485417344, 62919870080, 63349271040, 63773620224, 64192917632, 64607163264, 65016357120,
  65420499200, 65819589504, 66213628032, 66602614784, 66986549760, 67365432960, 67739264384, 68108044032, 68471771904, 68830448000,
  69184072320, 69532644864, 69876165632, 70214634624, 70548051840, 70876417280, 71199730944, 71517992832, 71831202944, 72139361280,
  72442467840, 72740522624, 73033525632, 73321476864, 73604376320, 73882224000, 74155019904, 74422764032, 74685456384, 74943096960,
  75195685760, 75443222784, 75685708032, 75923141504, 76155523200, 76382853120, 76605131264, 76822357632, 77034532224, 77241655040,
  77443726080, 77640745344, 77832712832, 78019628544, 78201492480, 78378304640, 78550065024, 78716773632, 78878430464, 79035035520,
  79186588800, 79333090304, 79474540032, 79610937984, 79742284160, 79868578560, 79989821184, 80106012032, 80217151104, 80323238400,
  80424273920, 80520257664, 80611189632, 80697069824, 80777898240, 80853674880, 80924399744, 80990072832, 81050694144, 81106263680,
  81156781440, 81202247424, 81242661632, 81278024064, 81308334720, 81333593600, 81353800704, 81368956032, 81379059584, 81384111360,
  81384111360, 81379059584, 81368956032, 81353800704, 81333593600, 81308334720, 81278024064, 81242661632, 81202247424, 81156781440,
  81106263680, 81050694144, 80990072832, 80924399744, 80853674880, 80777898240, 80697069824, 80611189632, 80520257664, 80424273920,
  80323238400, 80217151104, 80106012032, 79989821184, 79868578560, 79742284160, 79610937984, 79474540032, 79333090304, 79186588800,
  79035035520, 78878430464, 78716773632, 78550065024, 78378304640, 78201492480, 78019628544, 77832712832, 77640745344, 77443726080,
  77241655040, 77034532224, 76822357632, 76605131264, 76382853120, 76155523200, 75923141504, 75685708032, 75443222784, 75195685760,
  74943096960, 74685456384, 74422764032, 74155019904, 73882224000, 73604376320, 73321476864, 73033525632, 72740522624, 72442467840,
  72139361280, 71831202944, 71517992832, 71199730944, 70876417280, 70548051840, 70214634624, 69876165632, 69532644864, 69184072320,
  68830448000, 68471771904, 68108044032, 67739264384, 67365432960, 66986549760, 66602614784, 66213628032, 65819589504, 65420499200,
  65016357120, 64607163264, 64192917632, 63773620224, 63349271040, 62919870080, 62485417344, 62045912832, 61601356544, 61151748480,
  60697088640, 60237377024, 59772613632, 59302798464, 58827931520, 58348012800, 57863042304, 57373020032, 56877945984, 56377820160,
  55872642560, 55362413184, 54847132032, 54326799104, 53801414400, 53270977920, 52735489664, 52194949632, 51649357824, 51098714240,
  50543018880, 49982271744, 49416472832, 48845622144, 48269719680, 47688765440, 47102759424, 46511701632, 45915592064, 45314430720,
  44708217600, 44096952704, 43480636032, 42859267584, 42232847360, 41601375360, 40964851584, 40323276032, 39676648704, 39024969600,
  38368238720, 37706456064, 37039621632, 36367735424, 35690797440, 35008807680, 34321766144, 33629672832, 32932527744, 32230330880,
  31523082240, 30810781824, 30093429632, 29371025664, 28643569920, 27911062400, 27173503104, 26430892032, 25683229184, 24930514560,
  24172748160, 23409929984, 22642060032, 21869138304, 21091164800, 20308139520, 19520062464, 18726933632, 17928753024, 17125520640,
  16317236480, 15503900544, 14685512832, 13862073344, 13033582080, 12200039040, 11361444224, 10517797632, 9669099264, 8815349120,
  7956547200, 7092693504, 6223788032, 5349830784, 4470821760, 3586760960, 2697648384, 1803484032, 904267904, 0]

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
[0, 130331734, 259942031, 388831029, 516998873, 644445714, 771171707, 897177013, 1022461798, 1147026232,
  1270870490, 1393994749, 1516399191, 1638084005, 1759049394, 1879295560, 1998822709, 2117631046, 2235720777, 2353092108,
  2469745245, 2585680394, 2700897764, 2815397563, 2929179997, 3042245269, 3154593580, 3266225128, 3377140108, 3487338710,
  3596821123, 3705587529, 3813638106, 3920973028, 4027592463, 4133496573, 4238685514, 4343159436, 4446918485, 4549962801,
  4652292514, 4753907747, 4854808613, 4954995216, 5054467652, 5153226005, 5251270350, 5348600750, 5445217256, 5541119908,
  5636308734, 5730783748, 5824544951, 5917592331, 6009925863, 6101545503, 6192451194, 6282642861, 6372120413, 6460883742,
  6548932719, 6636267200, 6722887018, 6808791987, 6893981900, 6978456528, 7062215620, 7145258900, 7227586068, 7309196798,
  7390090738, 7470267508, 7549726701, 7628467878, 7706490572, 7783794282, 7860378474, 7936242579, 8011385991, 8085808066,
  8159508118, 8232485421, 8304739203, 8376268648, 8447072890, 8517151012, 8586502043, 8655124955, 8723018658, 8790181999,
  8856613756, 8922312632, 8987277253, 9051506160, 9114997801, 9177750525, 9239762571, 9301032058, 9361556969, 9421335134,
  9480364209, 9538641640, 9596169549, 9652950104, 9708985353, 9764277183, 9818827526, 9872638278, 9925712018, 9978049964,
  10029653943, 10080525744, 10130667119, 10180079783, 10228765413, 10276725650, 10323962096, 10370476271, 10416269702, 10461343880,
  10505700257, 10549340249, 10592265231, 10634476495, 10675975342, 10716763034, 10756840795, 10796209811, 10834871179, 10872826007,
  10910075365, 10946620282, 10982461748, 11017600714, 11052038090, 11085774747, 11118811461, 11151149022, 11182788179, 11213729639,
  11243974068, 11273522090, 11302374962, 11330534456, 11358000938, 11384774843, 11410856448, 11436245984, 11460943757, 11484949908,
  11508264533, 11530888411, 11552821538, 11574063862, 11594615283, 11614475653, 11633644774, 11652122398, 11669908359, 11687002306,
  11703403835, 11719112490, 11734127900, 11748449498, 11762076662, 11775008858, 11787245347, 11798785776, 11809629434, 11819775397,
  11829222679, 11837970231, 11846016939, 11853361783, 11860003512, 11865940807, 11871172277, 11875696458, 11879511986, 11882617243,
  11885010535, 11886690085, 11887654298, 11887901368, 11887428998, 11886235222, 11884317885, 11881674563, 11878303049, 11874200691,
  11869365131, 11863793454, 11857482933, 11850430640, 11842633508, 11834088373, 11824791907, 11814740613, 11803930874, 11792358921,
  11780020824, 11766912502, 11753029655, 11738367987, 11722922808, 11706689220, 11689662104, 11671836106, 11653205620, 11633764775,
  11613507412, 11592427070, 11570516957, 11547770015, 11524178687, 11499735000, 11474430526, 11448256336, 11421202949, 11393260277,
  11364417551, 11334663274, 11303985028, 11272369407, 11239801860, 11206266490, 11171745812, 11136220383, 11099668360, 11062064833,
  11023380104, 10984219727, 10944591624, 10904482416, 10863873118, 10822771673, 10781175199, 10739174392, 10696594951, 10653517162,
  10609938014, 10565854454, 10521263386, 10476161672, 10430546131, 10384413536, 10337754713, 10290572249, 10242862775, 10194622874,
  10145849080, 10096537872, 10046679489, 9996276503, 9945325232, 9893821951, 9841762852, 9789137613, 9735948793, 9682192428,
  9627864462, 9572960787, 9517477228, 9461409542, 9404753412, 9347497524, 9289644351, 9231189356, 9172127919, 9112455340,
  9052166838, 8991345319, 8930059161, 8868127025, 8805558524, 8742333379, 8678446090, 8613906444, 8548693353, 8482801023,
  8416318572, 8349144806, 8281273545, 8212698513, 8143413273, 8073411269, 8002685823, 7931247233, 7859071337, 7786151013,
  7712478945, 7638065687, 7562885560, 7486930774, 7410212036, 7332702409, 7254451086, 7175411208, 7095554520, 7014872016,
  6933354418, 6850992230, 6767796562, 6683736502, 6598801770, 6512981824, 6426265785, 6338664964, 6250145346, 6160695076,
  6070301965, 5978987755, 5886723296, 5793443205, 5699188030, 5603931299, 5507635896, 5410327682, 5311946496, 5212527762,
  5111997084, 5010375664, 4907634710, 4803753400, 4698715823, 4592497706, 4485073572, 4376424523, 4266526925, 4155356279,
  4042888859, 3929092356, 3813962732, 3697444657, 3579506303, 3460114110, 3339232345, 3216822813, 3092845735, 2967257555,
  2840012848, 2711062275, 2580364390, 2447847329, 2313449293, 2177103255, 2038735692, 1898265915, 1755605498, 1610655881,
  1463311502, 1313441267, 1160904212, 1005538233, 847153746, 685528229, 520390022, 351407346, 178159736, 0]

private def eVec130 : List Nat :=
[0, 15046610, 29985988, 44817638, 59541078, 74155840, 88661470, 103057527, 117343583, 131519224,
  145584047, 159537665, 173379700, 187109788, 200727578, 214232730, 227624915, 240903818, 254069133, 267120567,
  280057839, 292880677, 305588822, 318182023, 330660042, 343022651, 355269632, 367400778, 379415890, 391314781,
  403097272, 414763197, 426312394, 437744716, 449060021, 460258178, 471339066, 482302569, 493148584, 503877014,
  514487772, 524980777, 535355958, 545613253, 555752605, 565773967, 575677300, 585462571, 595129755, 604678835,
  614109801, 623422650, 632617386, 641694019, 650652569, 659493058, 668215519, 676819989, 685306512, 693675138,
  701925924, 710058933, 718074233, 725971898, 733752010, 741414654, 748959922, 756387911, 763698725, 770892470,
  777969261, 784929216, 791772459, 798499118, 805109327, 811603224, 817980953, 824242661, 830388501, 836418630,
  842333209, 848132404, 853816385, 859385326, 864839407, 870178808, 875403718, 880514326, 885510826, 890393416,
  895162298, 899817678, 904359765, 908788770, 913104910, 917308404, 921399474, 925378346, 929245250, 933000417,
  936644082, 940176483, 943598477, 946910913, 950114633, 953210474, 956199265, 959081831, 961858987, 964531545,
  967100310, 969566080, 971929647, 974191797, 976353311, 978414963, 980377520, 982241746, 984008396, 985678221,
  987251966, 988730370, 990114166, 991404082, 992600841, 993705158, 994717745, 995639308, 996470547, 997212156,
  997864825, 998429238, 998906075, 999296008, 999599706, 999817833, 999951046, 1000000000, 999965342, 999847715,
  999647757, 999366102, 999003379, 998560210, 998037215, 997435008, 996754198, 995995389, 995159182, 994246173,
  993256951, 992192103, 991052211, 989837852, 988549599, 987188020, 985753679, 984247137, 982668948, 981019664,
  979299831, 977509993, 975650687, 973722448, 971725806, 969661288, 967529415, 965330706, 963065675, 960734832,
  958338684, 955877731, 953352474, 950763407, 948111020, 945395801, 942618233, 939778795, 936877964, 933916212,
  930894007, 927811814, 924670096, 921469309, 918209908, 914892344, 911517065, 908084514, 904595132, 901049356,
  897447620, 893790354, 890077985, 886310939, 882489634, 878614488, 874685916, 870704328, 866670133, 862583734,
  858445534, 854255931, 850015321, 845724095, 841382643, 836991352, 832550605, 828060782, 823522260, 818935416,
  814300619, 809618239, 804888642, 800112191, 795289247, 790420167, 785505307, 780545017, 775539649, 770489548,
  765395058, 760256522, 755074277, 749848661, 744580006, 739268644, 733914904, 728519110, 723081588, 717602657,
  712082637, 706562617, 701042597, 695522577, 690002557, 684482537, 678962517, 673442497, 667922477, 662402457,
  656882437, 651362417, 645842397, 640322377, 634802357, 629282337, 623762317, 618242297, 612722277, 607202257,
  601682237, 596162217, 590642197, 585122177, 579602157, 574082137, 568562117, 563042097, 557522077, 552002057,
  546482037, 540962017, 535441997, 529921977, 524401957, 518881937, 513361917, 507841897, 502321877, 496801857,
  491281837, 485761817, 480241797, 474721777, 469201757, 463681737, 458161717, 452641697, 447121677, 441601657,
  436081637, 430561617, 425041597, 419521577, 414001557, 408481537, 402961517, 397441497, 391921477, 386401457,
  380881437, 375361417, 369841397, 364321377, 358801357, 353281337, 347761317, 342241297, 336721277, 331201257,
  325681237, 320161217, 314641197, 309121176, 303601155, 298081134, 292561113, 287041092, 281521071, 276001050,
  270481029, 264961008, 259440987, 253920966, 248400945, 242880924, 237360903, 231840882, 226320861, 220800840,
  215280819, 209760798, 204240777, 198720756, 193200735, 187680714, 182160693, 176640672, 171120651, 165600630,
  160080609, 154560588, 149040567, 143520546, 138000525, 132480504, 126960483, 121440462, 115920441, 110400420,
  104880399, 99360378, 93840357, 88320336, 82800315, 77280294, 71760273, 66240252, 60720231, 55200210,
  49680189, 44160168, 38640147, 33120126, 27600105, 22080084, 16560063, 11040042, 5520021, 0]

private def u130 : List Nat :=
[0, 130331735, 259942032, 388831030, 516998874, 644445715, 771171708, 897177014, 1022461799, 1147026233,
  1270870491, 1393994750, 1516399192, 1638084006, 1759049395, 1879295561, 1998822710, 2117631047, 2235720778, 2353092109,
  2469745246, 2585680395, 2700897765, 2815397564, 2929179998, 3042245270, 3154593581, 3266225129, 3377140109, 3487338711,
  3596821124, 3705587530, 3813638107, 3920973029, 4027592464, 4133496574, 4238685515, 4343159437, 4446918486, 4549962802,
  4652292515, 4753907748, 4854808614, 4954995217, 5054467653, 5153226006, 5251270351, 5348600751, 5445217257, 5541119909,
  5636308735, 5730783749, 5824544952, 5917592332, 6009925864, 6101545504, 6192451195, 6282642862, 6372120414, 6460883743,
  6548932720, 6636267201, 6722887019, 6808791988, 6893981901, 6978456529, 7062215621, 7145258901, 7227586069, 7309196799,
  7390090739, 7470267509, 7549726702, 7628467879, 7706490573, 7783794283, 7860378475, 7936242580, 8011385992, 8085808067,
  8159508119, 8232485422, 8304739204, 8376268649, 8447072891, 8517151013, 8586502044, 8655124956, 8723018659, 8790182000,
  8856613757, 8922312633, 8987277254, 9051506161, 9114997802, 9177750526, 9239762572, 9301032059, 9361556970, 9421335135,
  9480364210, 9538641641, 9596169550, 9652950105, 9708985354, 9764277184, 9818827527, 9872638279, 9925712019, 9978049965,
  10029653944, 10080525745, 10130667120, 10180079784, 10228765414, 10276725651, 10323962097, 10370476272, 10416269703, 10461343881,
  10505700258, 10549340250, 10592265232, 10634476496, 10675975343, 10716763035, 10756840796, 10796209812, 10834871180, 10872826008,
  10910075366, 10946620283, 10982461749, 11017600715, 11052038091, 11085774748, 11118811462, 11151149023, 11182788180, 11213729640,
  11243974069, 11273522091, 11302374963, 11330534457, 11358000939, 11384774844, 11410856449, 11436245985, 11460943758, 11484949909,
  11508264534, 11530888412, 11552821539, 11574063863, 11594615284, 11614475654, 11633644775, 11652122399, 11669908360, 11687002307,
  11703403836, 11719112491, 11734127901, 11748449499, 11762076663, 11775008859, 11787245348, 11798785777, 11809629435, 11819775398,
  11829222680, 11837970232, 11846016940, 11853361784, 11860003513, 11865940808, 11871172278, 11875696459, 11879511987, 11882617244,
  11885010536, 11886690086, 11887654299, 11887901369, 11887428999, 11886235223, 11884317886, 11881674564, 11878303050, 11874200692,
  11869365132, 11863793455, 11857482934, 11850430641, 11842633509, 11834088374, 11824791908, 11814740614, 11803930875, 11792358922,
  11780020825, 11766912503, 11753029656, 11738367988, 11722922809, 11706689221, 11689662105, 11671836107, 11653205621, 11633764776,
  11613507413, 11592427071, 11570516958, 11547770016, 11524178688, 11499735001, 11474430527, 11448256337, 11421202950, 11393260278,
  11364417552, 11334663275, 11303985029, 11272369408, 11239801861, 11206266491, 11171745813, 11136220384, 11099668361, 11062064834,
  11023380105, 10984219728, 10944591625, 10904482417, 10863873119, 10822771674, 10781175200, 10739174393, 10696594952, 10653517163,
  10609938015, 10565854455, 10521263387, 10476161673, 10430546132, 10384413537, 10337754714, 10290572250, 10242862776, 10194622875,
  10145849081, 10096537873, 10046679490, 9996276504, 9945325233, 9893821952, 9841762853, 9789137614, 9735948794, 9682192429,
  9627864463, 9572960788, 9517477229, 9461409543, 9404753413, 9347497525, 9289644352, 9231189357, 9172127920, 9112455341,
  9052166839, 8991345320, 8930059162, 8868127026, 8805558525, 8742333380, 8678446091, 8613906445, 8548693354, 8482801024,
  8416318573, 8349144807, 8281273546, 8212698514, 8143413274, 8073411270, 8002685824, 7931247234, 7859071338, 7786151014,
  7712478946, 7638065688, 7562885561, 7486930775, 7410212037, 7332702410, 7254451087, 7175411209, 7095554521, 7014872017,
  6933354419, 6850992231, 6767796563, 6683736503, 6598801771, 6512981825, 6426265786, 6338664965, 6250145347, 6160695077,
  6070301966, 5978987756, 5886723297, 5793443206, 5699188031, 5603931300, 5507635897, 5410327683, 5311946497, 5212527763,
  5111997085, 5010375665, 4907634711, 4803753401, 4698715824, 4592497707, 4485073573, 4376424524, 4266526926, 4155356280,
  4042888860, 3929092357, 3813962733, 3697444658, 3579506304, 3460114111, 3339232346, 3216822814, 3092845736, 2967257556,
  2840012849, 2711062276, 2580364391, 2447847330, 2313449294, 2177103256, 2038735693, 1898265916, 1755605499, 1610655882,
  1463311503, 1313441268, 1160904213, 1005538234, 847153747, 685528230, 520390023, 351407347, 178159737, 0]

private def c172_out : List Nat :=
[0, 108461391, 216321248, 323578750, 430233035, 536283202, 641728306, 746567356, 850799312, 954423081,
  1057437513, 1159841396, 1261633450, 1362812321, 1463376573, 1563324675, 1662654992, 1761365759, 1859458343, 1956934094,
  2053794343, 2150040404, 2245673931, 2340696727, 2435110035, 2528915080, 2622113046, 2714705123, 2806692484, 2898076283,
  2988857658, 3079037702, 3168617517, 3257598187, 3345980779, 3433766340, 3520955874, 3607550341, 3693550736, 3778958090,
  3863773308, 3947997249, 4031630865, 4114675060, 4197130750, 4278998970, 4360280542, 4440976241, 4521086853, 4600613201,
  4679556034, 4757916081, 4835694053, 4912890643, 4989506525, 5065542383, 5140998884, 5215876644, 5290176262, 5363898347,
  5437043489, 5509612322, 5581605397, 5653023152, 5723866069, 5794134610, 5863829761, 5932951490, 6001500231, 6069476398,
  6136880386, 6203712568, 6269973298, 6335662909, 6400781713, 6465329967, 6529307942, 6592715887, 6655554030, 6717822577,
  6779521713, 6840651565, 6901212275, 6961203961, 7020626719, 7079480624, 7137765689, 7195481942, 7252629388, 7309208008,
  7365217760, 7420658577, 7475530368, 7529833018, 7583566346, 7636730186, 7689324349, 7741348617, 7792802748, 7843686473,
  7894000007, 7943743961, 7992917887, 8041521397, 8089553987, 8137015123, 8183904332, 8230221020, 8275964565, 8321134864,
  8365731227, 8409752934, 8453199230, 8496069328, 8538362407, 8580077613, 8621214156, 8661771111, 8701747515, 8741142370,
  8779954743, 8818183559, 8855827703, 8892886130, 8929357642, 8965241336, 9000536040, 9035240426, 9069353121, 9102872705,
  9135797712, 9168126749, 9199858251, 9230990602, 9261522135, 9291451128, 9320775935, 9349494723, 9377605599, 9405106611,
  9431995944, 9458271625, 9483931311, 9508972909, 9533394184, 9557192699, 9580366179, 9602912015, 9624827817, 9646110777,
  9666758226, 9686767344, 9706135205, 9724858809, 9742935030, 9760360612, 9777132210, 9793246359, 9808699472, 9823487844,
  9837607604, 9851054880, 9863825500, 9875915131, 9887319270, 9898033231, 9908052134, 9917370895, 9925984205, 9933886523,
  9941072051, 9947534784, 9953268334, 9958265988, 9962520682, 9966024965, 9968770958, 9970750313, 9971954155, 9972373045,
  9971996833, 9970814607, 9968814569, 9965983883, 9962308485, 9957772802, 9952359400, 9946048461, 9938816144, 9931199463,
  9923196712, 9914806160, 9906026067, 9896916272, 9887504021, 9877694893, 9867487085, 9856874508, 9845859587, 9834440463,
  9822615256, 9810382065, 9797734583, 9784675261, 9771202138, 9757313233, 9743006544, 9728275525, 9713113547, 9697527652,
  9681524967, 9665084881, 9648200535, 9630888476, 9613141813, 9594963085, 9576373981, 9557338726, 9537850176, 9517910823,
  9497528094, 9476689784, 9455393463, 9433636663, 9411416906, 9388731672, 9365583516, 9341969888, 9317883035, 9293320301,
  9268284274, 9242772266, 9216792196, 9190330683, 9163368739, 9135914304, 9107964493, 9079610000, 9050676521, 9021244339,
  8991310439, 8960871766, 8929925221, 8898467663, 8866495907, 8834006724, 8800990935, 8767451125, 8733383922, 8698785905,
  8663653604, 8627983495, 8591765812, 8555003125, 8517691748, 8479827952, 8441407924, 8402421339, 8362870752, 8322752194,
  8282061606, 8240794875, 8198947821, 8156516196, 8113495680, 8069874954, 8025656486, 7980835733, 7935408071, 7889368795,
  7842713118, 7795523941, 7747869637, 7699568862, 7650631222, 7601036432, 7550778987, 7499868667, 7448284377, 7396020318,
  7343165601, 7289619025, 7235374403, 7180425452, 7124765727, 7068388665, 7011287581, 6953472764, 6894920044, 6835622291,
  6775572179, 6714780255, 6653220830, 6590886104, 6527786776, 6463895898, 6399262652, 6333840169, 6267600182, 6200533675,
  6132631358, 6063883722, 5994301865, 5923854863, 5852532421, 5780323984, 5707218658, 5633227739, 5558317197, 5482475160,
  5405689422, 5327981708, 5249322850, 5169647445, 5088996022, 5007342088, 4924648506, 4840941113, 4756159725, 4670339741,
  4583406739, 4495381893, 4406236382, 4315949353, 4224504863, 4131878606, 4038045067, 3942985311, 3846675664, 3749091582,
  3650209294, 3549996440, 3448448931, 3345511380, 3241151896, 3135336855, 3028030451, 2919194412, 2808788872, 2696770184,
  2583092820, 2467707329, 2350572138, 2231615243, 2110774688, 1987983265, 1863167248, 1736245711, 1607129953, 1475721087,
  1341913163, 1205574608, 1066563860, 924718050, 779846568, 631725462, 480080922, 324577588, 164787832, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 359 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 229 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 65811414 66321580 1000000 tailC_130_1024 229 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 131540834356 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    131540834356 * 510166 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 359, (runPrimalTours 359 130 1024 40 (gsInitList180 359)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 359) (b := 130) (epsP := 1024) (s_sub_b := 229) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 65811414) (bp := 66321580) (p := 510166) (q := 1000000)
    (D := 1000000000) (A := 131540834356) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 359 172 44000 13 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 187) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 359 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 359 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 108461384 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 359 W14_D_FIN W14_EPS_172 (runCone 359 w14OuterCone c172_out) = 108461384 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 108461384 D24 (25340437 * 25340437) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 359 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 359 359 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 359 359 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 359, (gsSchedUQ24_180 359 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 359 w14OuterStages = (runPrimalTours 359 172 W14_EPS_172 13 (runPrimalTours 359 130 W14_EPS_PRE 40 (gsInitList180 359))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 359 w14OuterStages = (runPrimalTours 359 172 44000 13 (runPrimalTours 359 130 1024 40 (gsInitList180 359))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 13 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 359 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 359) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 359) (le_refl 359)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 359) (le_refl 359)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 108461384 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 359 W14_D_FIN W14_EPS_172
            (runCone 359 w14OuterCone (gsSchedUQ24_180 359 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 359 W14_D_FIN W14_EPS_172 (runCone 359 w14OuterCone c172_out) := hmono_n
      _ = 108461384 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((108461384 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((25340437 * 25340437 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
