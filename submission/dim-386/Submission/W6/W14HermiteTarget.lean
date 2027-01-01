import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 386` Hermite Multiplier (`gamma = 32032025 / 1000000 = 32.032025`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x16` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `116323660` (`gamma_exact = 32.031353 <= 32.032025`).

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
def W14_GAMMA_NUM : Nat := 32032025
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
[0, 972466880, 1939881984, 2902245312, 3859556864, 4811816640, 5759024640, 6701180864, 7638285312, 8570337984,
  9497338880, 10419288000, 11336185344, 12248030912, 13154824704, 14056566720, 14953256960, 15844895424, 16731482112, 17613017024,
  18489500160, 19360931520, 20227311104, 21088638912, 21944914944, 22796139200, 23642311680, 24483432384, 25319501312, 26150518464,
  26976483840, 27797397440, 28613259264, 29424069312, 30229827584, 31030534080, 31826188800, 32616791744, 33402342912, 34182842304,
  34958289920, 35728685760, 36494029824, 37254322112, 38009562624, 38759751360, 39504888320, 40244973504, 40980006912, 41709988544,
  42434918400, 43154796480, 43869622784, 44579397312, 45284120064, 45983791040, 46678410240, 47367977664, 48052493312, 48731957184,
  49406369280, 50075729600, 50740038144, 51399294912, 52053499904, 52702653120, 53346754560, 53985804224, 54619802112, 55248748224,
  55872642560, 56491485120, 57105275904, 57714014912, 58317702144, 58916337600, 59509921280, 60098453184, 60681933312, 61260361664,
  61833738240, 62402063040, 62965336064, 63523557312, 64076726784, 64624844480, 65167910400, 65705924544, 66238886912, 66766797504,
  67289656320, 67807463360, 68320218624, 68827922112, 69330573824, 69828173760, 70320721920, 70808218304, 71290662912, 71768055744,
  72240396800, 72707686080, 73169923584, 73627109312, 74079243264, 74526325440, 74968355840, 75405334464, 75837261312, 76264136384,
  76685959680, 77102731200, 77514450944, 77921118912, 78322735104, 78719299520, 79110812160, 79497273024, 79878682112, 80255039424,
  80626344960, 80992598720, 81353800704, 81709950912, 82061049344, 82407096000, 82748090880, 83084033984, 83414925312, 83740764864,
  84061552640, 84377288640, 84687972864, 84993605312, 85294185984, 85589714880, 85880192000, 86165617344, 86445990912, 86721312704,
  86991582720, 87256800960, 87516967424, 87772082112, 88022145024, 88267156160, 88507115520, 88742023104, 88971878912, 89196682944,
  89416435200, 89631135680, 89840784384, 90045381312, 90244926464, 90439419840, 90628861440, 90813251264, 90992589312, 91166875584,
  91336110080, 91500292800, 91659423744, 91813502912, 91962530304, 92106505920, 92245429760, 92379301824, 92508122112, 92631890624,
  92750607360, 92864272320, 92972885504, 93076446912, 93174956544, 93268414400, 93356820480, 93440174784, 93518477312, 93591728064,
  93659927040, 93723074240, 93781169664, 93834213312, 93882205184, 93925145280, 93963033600, 93995870144, 94023654912, 94046387904,
  94064069120, 94076698560, 94084276224, 94086802112, 94084276224, 94076698560, 94064069120, 94046387904, 94023654912, 93995870144,
  93963033600, 93925145280, 93882205184, 93834213312, 93781169664, 93723074240, 93659927040, 93591728064, 93518477312, 93440174784,
  93356820480, 93268414400, 93174956544, 93076446912, 92972885504, 92864272320, 92750607360, 92631890624, 92508122112, 92379301824,
  92245429760, 92106505920, 91962530304, 91813502912, 91659423744, 91500292800, 91336110080, 91166875584, 90992589312, 90813251264,
  90628861440, 90439419840, 90244926464, 90045381312, 89840784384, 89631135680, 89416435200, 89196682944, 88971878912, 88742023104,
  88507115520, 88267156160, 88022145024, 87772082112, 87516967424, 87256800960, 86991582720, 86721312704, 86445990912, 86165617344,
  85880192000, 85589714880, 85294185984, 84993605312, 84687972864, 84377288640, 84061552640, 83740764864, 83414925312, 83084033984,
  82748090880, 82407096000, 82061049344, 81709950912, 81353800704, 80992598720, 80626344960, 80255039424, 79878682112, 79497273024,
  79110812160, 78719299520, 78322735104, 77921118912, 77514450944, 77102731200, 76685959680, 76264136384, 75837261312, 75405334464,
  74968355840, 74526325440, 74079243264, 73627109312, 73169923584, 72707686080, 72240396800, 71768055744, 71290662912, 70808218304,
  70320721920, 69828173760, 69330573824, 68827922112, 68320218624, 67807463360, 67289656320, 66766797504, 66238886912, 65705924544,
  65167910400, 64624844480, 64076726784, 63523557312, 62965336064, 62402063040, 61833738240, 61260361664, 60681933312, 60098453184,
  59509921280, 58916337600, 58317702144, 57714014912, 57105275904, 56491485120, 55872642560, 55248748224, 54619802112, 53985804224,
  53346754560, 52702653120, 52053499904, 51399294912, 50740038144, 50075729600, 49406369280, 48731957184, 48052493312, 47367977664,
  46678410240, 45983791040, 45284120064, 44579397312, 43869622784, 43154796480, 42434918400, 41709988544, 40980006912, 40244973504,
  39504888320, 38759751360, 38009562624, 37254322112, 36494029824, 35728685760, 34958289920, 34182842304, 33402342912, 32616791744,
  31826188800, 31030534080, 30229827584, 29424069312, 28613259264, 27797397440, 26976483840, 26150518464, 25319501312, 24483432384,
  23642311680, 22796139200, 21944914944, 21088638912, 20227311104, 19360931520, 18489500160, 17613017024, 16731482112, 15844895424,
  14953256960, 14056566720, 13154824704, 12248030912, 11336185344, 10419288000, 9497338880, 8570337984, 7638285312, 6701180864,
  5759024640, 4811816640, 3859556864, 2902245312, 1939881984, 972466880, 0]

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
[0, 140006602, 279291703, 417855136, 555696748, 692816402, 829213982, 964889383, 1099842514, 1234073299,
  1367581676, 1500367596, 1632431024, 1763771938, 1894390327, 2024286194, 2153459553, 2281910428, 2409638856, 2536644883,
  2662928566, 2788489972, 2913329176, 3037446263, 3160841327, 3283514470, 3405465802, 3526695441, 3647203511, 3766990144,
  3886055478, 4004399658, 4122022835, 4238925164, 4355106806, 4470567927, 4585308697, 4699329290, 4812629885, 4925210662,
  5037071812, 5148213536, 5258636038, 5368339523, 5477324196, 5585590263, 5693137930, 5799967403, 5906078888, 6011472594,
  6116148729, 6220107498, 6323349106, 6425873753, 6527681637, 6628772952, 6729147890, 6828806639, 6927749381, 7025976294,
  7123487552, 7220283323, 7316363769, 7411729046, 7506379304, 7600314689, 7693535340, 7786041389, 7877832957, 7968910159,
  8059273098, 8148921870, 8237856559, 8326077240, 8413583976, 8500376818, 8586455806, 8671820968, 8756472318, 8840409857,
  8923633573, 9006143440, 9087939416, 9169021443, 9249389446, 9329043334, 9407982998, 9486208311, 9563719127, 9640515281,
  9716596586, 9791962835, 9866613799, 9940549226, 10013768842, 10086272345, 10158059411, 10229129687, 10299482793, 10369118322,
  10438035835, 10506234865, 10573714911, 10640475439, 10706515880, 10771835628, 10836434038, 10900310426, 10963464065, 11025894183,
  11087599964, 11148580542, 11208835000, 11268362367, 11327161615, 11385231654, 11442571331, 11499179423, 11555054635, 11610195592,
  11664600834, 11718268811, 11771197871, 11823386253, 11874832076, 11925533323, 11975487824, 12024693235, 12073147001, 12120851246,
  12167808137, 12214019722, 12259487887, 12304214566, 12348201654, 12391451730, 12433966012, 12475746327, 12516794464, 12557112175,
  12596701175, 12635563141, 12673699714, 12711112496, 12747803006, 12783772773, 12819023287, 12853556000, 12887372327, 12920473645,
  12952861245, 12984536428, 13015500456, 13045754553, 13075299905, 13104137609, 13132268773, 13159694466, 13186415718, 13212433520,
  13237748822, 13262362534, 13286275527, 13309488577, 13332002474, 13353817967, 13374935763, 13395356528, 13415080886, 13434110093,
  13452445923, 13470088741, 13487038982, 13503296922, 13518862794, 13533736903, 13547919390, 13561410350, 13574210564, 13586320026,
  13597738686, 13608466443, 13618503149, 13627848605, 13636502565, 13644464862, 13651735144, 13658313009, 13664198000, 13669389746,
  13673887680, 13677691180, 13680799712, 13683212537, 13684929302, 13685949296, 13686271595, 13685895213, 13684819101, 13683042145,
  13680563325, 13677381390, 13673495021, 13668902827, 13663603344, 13657595207, 13650876800, 13643446427, 13635302313, 13626442862,
  13616866268, 13606570234, 13595552794, 13583811792, 13571344805, 13558149627, 13544223605, 13529564380, 13514169039, 13498034854,
  13481158896, 13463538100, 13445169300, 13426049170, 13406174211, 13385540808, 13364145191, 13341983430, 13319051444, 13295344933,
  13270859601, 13245590758, 13219533506, 13192682726, 13165033064, 13136578913, 13107314404, 13077233377, 13046329371, 13014595594,
  12982024988, 12948609996, 12914342645, 12879214506, 12843216651, 12806339600, 12768573264, 12729906874, 12690328933, 12649827023,
  12608387738, 12565996527, 12522637493, 12478293150, 12432944057, 12386568370, 12339141178, 12290632785, 12241648743, 12192196976,
  12142264103, 12091831141, 12040906031, 11989485893, 11937661421, 11885258316, 11832356863, 11778954051, 11725046826, 11670632094,
  11615706716, 11560267511, 11504311252, 11447828765, 11390822636, 11333289498, 11275225933, 11216628475, 11157493603, 11097811556,
  11037584905, 10976809970, 10915483025, 10853600262, 10791151359, 10728138875, 10664558846, 10600407216, 10535679877, 10470372654,
  10404481303, 10338001509, 10270921957, 10203245120, 10134966460, 10066081359, 9996585116, 9926472950, 9855827767, 9784717945,
  9712962145, 9640569980, 9567521171, 9493810218, 9419446908, 9344410153, 9268694159, 9192388043, 9115390613, 9037695688,
  8959296992, 8880188088, 8800362420, 8719813310, 8638551056, 8556551496, 8473807508, 8390311776, 8306074854, 8221071063,
  8135292612, 8048750210, 7961416919, 7873341932, 7784478390, 7694798037, 7604291868, 7512950606, 7420764754, 7327745422,
  7233861698, 7139103302, 7043459692, 6946919989, 6849495503, 6751152221, 6651878287, 6551661512, 6450523638, 6348435514,
  6245331758, 6141252919, 6036172523, 5930053456, 5822921578, 5714716728, 5605474330, 5495119988, 5383674904, 5271110286,
  5157405311, 5042544070, 4926502289, 4809254490, 4690781777, 4571060515, 4450066204, 4327775120, 4204154953, 4079201665,
  3952859926, 3825097907, 3695882050, 3565176621, 3432943425, 3299142682, 3163730838, 3026662467, 2887888230, 2747366680,
  2605025955, 2460804255, 2314634552, 2166443325, 2016149884, 1863665803, 1708892521, 1551724478, 1392030579, 1229669860,
  1064480217, 896272066, 724822885, 549861014, 371054674, 187983400, 0]

private def eVec130 : List Nat :=
[0, 13517338, 26951785, 40302823, 53569949, 66752670, 79850507, 92862995, 105789677, 118630112,
  131383868, 144050528, 156629684, 169120940, 181523911, 193838224, 206063516, 218199436, 230245642, 242201805,
  254067603, 265842727, 277526878, 289119765, 300621109, 312030640, 323348096, 334573227, 345705791, 356745554,
  367692294, 378545796, 389305854, 399972270, 410544856, 421023432, 431407826, 441697874, 451893420, 461994318,
  472000426, 481911614, 491727757, 501448737, 511074447, 520604783, 530039650, 539378961, 548622636, 557770599,
  566822785, 575779132, 584639588, 593404103, 602072639, 610645160, 619121637, 627502049, 635786379, 643974617,
  652066759, 660062805, 667962763, 675766646, 683474470, 691086261, 698602046, 706021859, 713345740, 720573733,
  727705887, 734742257, 741682901, 748527883, 755277271, 761931139, 768489564, 774952628, 781320417, 787593023,
  793770540, 799853068, 805840709, 811733571, 817531765, 823235406, 828844614, 834359511, 839780223, 845106880,
  850339617, 855478570, 860523880, 865475691, 870334149, 875099407, 879771617, 884350937, 888837526, 893231547,
  897533167, 901742555, 905859882, 909885323, 913819055, 917661259, 921412117, 925071814, 928640540, 932118483,
  935505837, 938802797, 942009561, 945126329, 948153303, 951090687, 953938687, 956697514, 959367377, 961948489,
  964441066, 966845323, 969161480, 971389757, 973530376, 975583561, 977549540, 979428538, 981220785, 982926949,
  984547691, 986083669, 987535535, 988903936, 990189513, 991392905, 992514742, 993555653, 994516260, 995397181,
  996199029, 996922411, 997567932, 998136190, 998627781, 999043292, 999383311, 999648417, 999839187, 999956192,
  1000000000, 999971174, 999870273, 999697851, 999454459, 999140641, 998756941, 998303895, 997782037, 997191897,
  996533999, 995808865, 995017011, 994158952, 993235197, 992246250, 991192613, 990074785, 988893258, 987648522,
  986341065, 984971368, 983539910, 982047166, 980493608, 978879704, 977205917, 975472708, 973680535, 971829850,
  969921105, 967954745, 965931215, 963850952, 961714395, 959521976, 957274125, 954971268, 952613828, 950202225,
  947736876, 945218194, 942646590, 940022470, 937346239, 934618298, 931839043, 929008870, 926128171, 923197334,
  920216745, 917186787, 914107839, 910980278, 907804478, 904580811, 901309644, 897991343, 894626270, 891214785,
  887757246, 884254006, 880705417, 877111828, 873473585, 869791031, 866064508, 862294353, 858480903, 854624490,
  850725444, 846784094, 842800765, 838775780, 834709460, 830602122, 826454082, 822265653, 818037145, 813768868,
  809461126, 805114224, 800728463, 796304141, 791841556, 787341001, 782802768, 778227149, 773614429, 768964895,
  764278829, 759556513, 754798226, 750004244, 745174841, 740310291, 735410863, 730476827, 725508447, 720505989,
  715469714, 710399883, 705296754, 700160582, 694991622, 689790127, 684556346, 679290528, 674024710, 668758892,
  663493074, 658227256, 652961438, 647695620, 642429802, 637163984, 631898166, 626632348, 621366530, 616100712,
  610834894, 605569076, 600303258, 595037440, 589771622, 584505804, 579239986, 573974168, 568708350, 563442532,
  558176714, 552910896, 547645078, 542379260, 537113442, 531847624, 526581806, 521315988, 516050170, 510784352,
  505518534, 500252716, 494986898, 489721080, 484455262, 479189444, 473923626, 468657808, 463391990, 458126172,
  452860354, 447594536, 442328718, 437062900, 431797082, 426531264, 421265446, 415999628, 410733810, 405467992,
  400202174, 394936356, 389670538, 384404720, 379138902, 373873084, 368607266, 363341448, 358075630, 352809812,
  347543994, 342278176, 337012358, 331746540, 326480722, 321214904, 315949086, 310683268, 305417450, 300151632,
  294885814, 289619996, 284354178, 279088360, 273822542, 268556724, 263290906, 258025088, 252759270, 247493452,
  242227634, 236961816, 231695998, 226430180, 221164362, 215898544, 210632726, 205366908, 200101090, 194835272,
  189569454, 184303636, 179037818, 173772000, 168506182, 163240364, 157974546, 152708728, 147442910, 142177092,
  136911274, 131645456, 126379638, 121113820, 115848002, 110582184, 105316366, 100050548, 94784730, 89518912,
  84253094, 78987276, 73721458, 68455640, 63189822, 57924004, 52658186, 47392368, 42126550, 36860732,
  31594914, 26329095, 21063276, 15797457, 10531638, 5265819, 0]

private def u130 : List Nat :=
[0, 140006603, 279291704, 417855137, 555696749, 692816403, 829213984, 964889385, 1099842516, 1234073301,
  1367581678, 1500367598, 1632431027, 1763771941, 1894390330, 2024286197, 2153459556, 2281910431, 2409638859, 2536644887,
  2662928570, 2788489976, 2913329180, 3037446267, 3160841331, 3283514475, 3405465807, 3526695446, 3647203516, 3766990149,
  3886055483, 4004399663, 4122022841, 4238925170, 4355106812, 4470567933, 4585308703, 4699329296, 4812629891, 4925210669,
  5037071819, 5148213543, 5258636045, 5368339530, 5477324203, 5585590270, 5693137937, 5799967411, 5906078896, 6011472602,
  6116148737, 6220107506, 6323349114, 6425873761, 6527681645, 6628772960, 6729147899, 6828806648, 6927749390, 7025976303,
  7123487561, 7220283332, 7316363778, 7411729055, 7506379313, 7600314698, 7693535350, 7786041399, 7877832967, 7968910169,
  8059273108, 8148921880, 8237856569, 8326077250, 8413583986, 8500376828, 8586455816, 8671820979, 8756472329, 8840409868,
  8923633584, 9006143451, 9087939427, 9169021454, 9249389457, 9329043345, 9407983009, 9486208322, 9563719138, 9640515292,
  9716596598, 9791962847, 9866613811, 9940549238, 10013768854, 10086272357, 10158059423, 10229129699, 10299482805, 10369118334,
  10438035847, 10506234877, 10573714923, 10640475451, 10706515892, 10771835640, 10836434050, 10900310439, 10963464078, 11025894196,
  11087599977, 11148580555, 11208835013, 11268362380, 11327161628, 11385231667, 11442571344, 11499179436, 11555054648, 11610195605,
  11664600847, 11718268824, 11771197884, 11823386266, 11874832089, 11925533336, 11975487837, 12024693248, 12073147014, 12120851259,
  12167808150, 12214019735, 12259487900, 12304214579, 12348201667, 12391451743, 12433966025, 12475746340, 12516794477, 12557112188,
  12596701188, 12635563154, 12673699727, 12711112509, 12747803019, 12783772786, 12819023300, 12853556013, 12887372340, 12920473658,
  12952861258, 12984536441, 13015500469, 13045754566, 13075299918, 13104137622, 13132268786, 13159694479, 13186415731, 13212433533,
  13237748835, 13262362547, 13286275540, 13309488590, 13332002487, 13353817980, 13374935776, 13395356541, 13415080899, 13434110106,
  13452445936, 13470088754, 13487038995, 13503296935, 13518862807, 13533736916, 13547919403, 13561410363, 13574210577, 13586320039,
  13597738699, 13608466456, 13618503162, 13627848618, 13636502578, 13644464875, 13651735157, 13658313022, 13664198013, 13669389759,
  13673887693, 13677691193, 13680799725, 13683212550, 13684929315, 13685949309, 13686271608, 13685895226, 13684819114, 13683042158,
  13680563337, 13677381402, 13673495033, 13668902839, 13663603356, 13657595219, 13650876812, 13643446439, 13635302325, 13626442874,
  13616866280, 13606570246, 13595552806, 13583811804, 13571344817, 13558149639, 13544223617, 13529564392, 13514169051, 13498034866,
  13481158908, 13463538112, 13445169311, 13426049181, 13406174222, 13385540819, 13364145202, 13341983441, 13319051455, 13295344944,
  13270859612, 13245590769, 13219533517, 13192682737, 13165033075, 13136578924, 13107314415, 13077233388, 13046329382, 13014595604,
  12982024998, 12948610006, 12914342655, 12879214516, 12843216661, 12806339610, 12768573274, 12729906884, 12690328943, 12649827033,
  12608387748, 12565996537, 12522637503, 12478293160, 12432944067, 12386568379, 12339141187, 12290632794, 12241648752, 12192196985,
  12142264112, 12091831150, 12040906040, 11989485902, 11937661430, 11885258325, 11832356872, 11778954060, 11725046835, 11670632103,
  11615706724, 11560267519, 11504311260, 11447828773, 11390822644, 11333289506, 11275225941, 11216628483, 11157493611, 11097811564,
  11037584913, 10976809978, 10915483033, 10853600270, 10791151366, 10728138882, 10664558853, 10600407223, 10535679884, 10470372661,
  10404481310, 10338001516, 10270921964, 10203245127, 10134966467, 10066081366, 9996585123, 9926472957, 9855827774, 9784717951,
  9712962151, 9640569986, 9567521177, 9493810224, 9419446914, 9344410159, 9268694165, 9192388049, 9115390619, 9037695694,
  8959296998, 8880188094, 8800362426, 8719813315, 8638551061, 8556551501, 8473807513, 8390311781, 8306074859, 8221071068,
  8135292617, 8048750215, 7961416924, 7873341937, 7784478395, 7694798042, 7604291873, 7512950611, 7420764758, 7327745426,
  7233861702, 7139103306, 7043459696, 6946919993, 6849495507, 6751152225, 6651878291, 6551661516, 6450523642, 6348435518,
  6245331762, 6141252923, 6036172527, 5930053459, 5822921581, 5714716731, 5605474333, 5495119991, 5383674907, 5271110289,
  5157405314, 5042544073, 4926502292, 4809254493, 4690781780, 4571060518, 4450066207, 4327775122, 4204154955, 4079201667,
  3952859928, 3825097909, 3695882052, 3565176623, 3432943427, 3299142684, 3163730840, 3026662469, 2887888232, 2747366682,
  2605025957, 2460804257, 2314634553, 2166443326, 2016149885, 1863665804, 1708892522, 1551724479, 1392030580, 1229669861,
  1064480218, 896272067, 724822886, 549861015, 371054675, 187983401, 0]

private def c172_m0 : List Nat :=
[0, 116323683, 232058295, 347203611, 461759395, 575725395, 689101345, 801886964, 914081956, 1025686010,
  1136698797, 1247119972, 1356949173, 1466186018, 1574830109, 1682881027, 1790338333, 1897201569, 2003470255, 2109143888,
  2214221942, 2318703867, 2422589088, 2525877004, 2628566986, 2730658377, 2832150489, 2933042604, 3033333972, 3133023806,
  3232111284, 3330595546, 3428475690, 3525750771, 3622419798, 3718481731, 3813935476, 3908779884, 4003013743, 4096635773,
  4189644620, 4282038847, 4373816925, 4464977217, 4555517959, 4645440518, 4734746244, 4823436468, 4911512504, 4998976005,
  5085828775, 5172072057, 5257707076, 5342735016, 5427157067, 5510974402, 5594188175, 5676799524, 5758809542, 5840219331,
  5921029975, 6001242540, 6080858074, 6159877581, 6238302021, 6316132389, 6393369716, 6470014906, 6546068820, 6621532408,
  6696406575, 6770692237, 6844390429, 6917501973, 6990027644, 7061968227, 7133324547, 7204097351, 7274287369, 7343895312,
  7412921873, 7481367726, 7549233555, 7616520026, 7683227757, 7749357345, 7814909400, 7879884513, 7944283316, 8008106361,
  8071354086, 8134026973, 8196125483, 8257650604, 8318602302, 8378981012, 8438787149, 8498021106, 8556683258, 8614773958,
  8672293538, 8729242311, 8785620534, 8841428478, 8896666391, 8951334502, 9005433017, 9058962122, 9111921943, 9164312621,
  9216134275, 9267387002, 9318070875, 9368185908, 9417732129, 9466709543, 9515118131, 9562957850, 9610228634, 9656930392,
  9703063009, 9748626304, 9793620112, 9838044242, 9881898477, 9925182575, 9967896267, 10010039768, 10051613688, 10092617581,
  10133051058, 10172913614, 10212204716, 10250923891, 10289070546, 10326644057, 10363644322, 10400070652, 10435922325, 10471198587,
  10505898651, 10540021696, 10573566868, 10606533377, 10638920297, 10670726667, 10701951487, 10732593826, 10762652608, 10792126718,
  10821015110, 10849316587, 10877030246, 10904154915, 10930689266, 10956631926, 10981981475, 11006736447, 11030895449, 11054456916,
  11077419232, 11099780729, 11121539686, 11142694458, 11163243210, 11183184050, 11202515026, 11221234323, 11239339968, 11256829618,
  11273701180, 11289952419, 11305580897, 11320584341, 11334960140, 11348705905, 11361818828, 11374296241, 11386135323, 11397333148,
  11407886715, 11417792899, 11427048445, 11435650006, 11443594118, 11450877194, 11457495529, 11463445252, 11468722491, 11473323074,
  11477242668, 11480476769, 11483020693, 11484869558, 11486018281, 11486461554, 11486193834, 11485209325, 11483502021, 11481065533,
  11477893149, 11473977805, 11469312050, 11463888005, 11457697322, 11450731126, 11442979978, 11434433728, 11425081463, 11414911387,
  11403910663, 11392065227, 11379359505, 11365776064, 11351295086, 11335892731, 11320106011, 11303933222, 11287372632, 11270422501,
  11253142668, 11235560378, 11217581211, 11199203364, 11180420748, 11161235789, 11141646627, 11121651381, 11101248152, 11080430631,
  11059201270, 11037558109, 11015499165, 10993022437, 10970121380, 10946789363, 10923033430, 10898860707, 10874250582, 10849196197,
  10823714100, 10797797398, 10771448631, 10744689489, 10717484196, 10689825608, 10661716216, 10633163449, 10604155101, 10574688742,
  10544761903, 10514372108, 10483516836, 10452198641, 10420414975, 10388158084, 10355425312, 10322219247, 10288537200, 10254387092,
  10219755540, 10184623558, 10148999084, 10112879235, 10076354703, 10039251185, 10001648964, 9963545026, 9924936314, 9885819731,
  9846192135, 9806050341, 9765391120, 9724205293, 9682495444, 9640258202, 9597490147, 9554187807, 9510347659, 9465959938,
  9421027212, 9375545796, 9329511961, 9282921895, 9235765271, 9188044645, 9139756048, 9090895421, 9041458651, 8991441558,
  8940839895, 8889649341, 8837858576, 8785470069, 8732479277, 8678881576, 8624672261, 8569846546, 8514487331, 8458662989,
  8402192175, 8345084496, 8287319668, 8228892184, 8169811825, 8110057497, 8049623400, 7988598644, 7926882030, 7864467370,
  7801348381, 7737518618, 7672971518, 7607700395, 7541715540, 7474992781, 7407524989, 7339304839, 7270342877, 7200613413,
  7130108649, 7058839282, 6986778365, 6913975081, 6840382559, 6765972534, 6690735988, 6614663632, 6537745958, 6459994063,
  6381377022, 6301884541, 6221506066, 6140230701, 6058069743, 5974989162, 5890977086, 5806021310, 5720143558, 5633314661,
  5545469218, 5456647757, 5366823784, 5275960164, 5184082732, 5091131305, 4997141282, 4902038241, 4805843356, 4708527806,
  4610070738, 4510456210, 4409659914, 4307656337, 4204426543, 4099946857, 3994192736, 3887140410, 3778757518, 3669039971,
  3557932381, 3445402858, 3331417778, 3215941335, 3098935257, 2980359679, 2860170953, 2738323551, 2614768021, 2489462791,
  2362335858, 2233325264, 2102363803, 1969377747, 1834286172, 1697000375, 1557421471, 1415443508, 1270934915, 1123754129,
  973738280, 820696760, 664405615, 504591037, 340917665, 172957871, 0]

private def c172_out : List Nat :=
[0, 116323663, 232058255, 347203551, 461759315, 575725295, 689101226, 801886826, 914081799, 1025685834,
  1136698602, 1247119759, 1356948941, 1466185768, 1574829841, 1682880741, 1790338030, 1897201249, 2003469917, 2109143533,
  2214221570, 2318703479, 2422588684, 2525876584, 2628566550, 2730657925, 2832150021, 2933042121, 3033333473, 3133023292,
  3232110755, 3330595002, 3428475131, 3525750197, 3622419209, 3718481127, 3813934858, 3908779252, 4003013097, 4096635113,
  4189643946, 4282038160, 4373816225, 4464976505, 4555517234, 4645439781, 4734745494, 4823435706, 4911511730, 4998975220,
  5085827978, 5172071248, 5257706256, 5342734185, 5427156225, 5510973549, 5594187311, 5676798649, 5758808656, 5840218435,
  5921029069, 6001241624, 6080857148, 6159876645, 6238301075, 6316131434, 6393368751, 6470013932, 6546067837, 6621531416,
  6696405575, 6770691229, 6844389413, 6917500949, 6990026612, 7061967187, 7133323499, 7204096295, 7274286306, 7343894242,
  7412920796, 7481366642, 7549232464, 7616518929, 7683226653, 7749356235, 7814908284, 7879883391, 7944282188, 8008105227,
  8071352947, 8134025828, 8196124333, 8257649448, 8318601141, 8378979846, 8438785978, 8498019930, 8556682077, 8614772772,
  8672292348, 8729241117, 8785619336, 8841427276, 8896665185, 8951333292, 9005431804, 9058960905, 9111920722, 9164311397,
  9216133048, 9267385772, 9318069642, 9368184672, 9417730890, 9466708301, 9515116886, 9562956603, 9610227385, 9656929141,
  9703061756, 9748625049, 9793618855, 9838042983, 9881897217, 9925181314, 9967895005, 10010038505, 10051612424, 10092616316,
  10133049792, 10172912347, 10212203449, 10250922623, 10289069277, 10326642787, 10363643052, 10400069381, 10435921053, 10471197315,
  10505897379, 10540020424, 10573565596, 10606532105, 10638919026, 10670725396, 10701950217, 10732592556, 10762651338, 10792125449,
  10821013842, 10849315320, 10877028980, 10904153650, 10930688002, 10956630663, 10981980214, 11006735188, 11030894192, 11054455660,
  11077417978, 11099779477, 11121538436, 11142693210, 11163241964, 11183182806, 11202513784, 11221233084, 11239338731, 11256828384,
  11273699949, 11289951191, 11305579672, 11320583119, 11334958921, 11348704689, 11361817616, 11374295032, 11386134117, 11397331945,
  11407885515, 11417791702, 11427047251, 11435648816, 11443592932, 11450876011, 11457494350, 11463444077, 11468721320, 11473321907,
  11477241505, 11480475611, 11483019539, 11484868409, 11486017137, 11486460414, 11486192699, 11485208195, 11483500896, 11481064413,
  11477892034, 11473976695, 11469310945, 11463886905, 11457696227, 11450730036, 11442978893, 11434432649, 11425080390, 11414910319,
  11403909600, 11392064170, 11379358454, 11365775019, 11351294047, 11335891698, 11320104984, 11303932201, 11287371617, 11270421492,
  11253141665, 11235559381, 11217580220, 11199202379, 11180419769, 11161234816, 11141645660, 11121650420, 11101247197, 11080429682,
  11059200327, 11037557172, 11015498234, 10993021512, 10970120461, 10946788450, 10923032523, 10898859806, 10874249687, 10849195308,
  10823713217, 10797796521, 10771447760, 10744688624, 10717483337, 10689824755, 10661715370, 10633162609, 10604154267, 10574687914,
  10544761081, 10514371292, 10483516026, 10452197837, 10420414177, 10388157292, 10355424526, 10322218467, 10288536426, 10254386324,
  10219754778, 10184622802, 10148998334, 10112878491, 10076353965, 10039250453, 10001648238, 9963544306, 9924935600, 9885819023,
  9846191433, 9806049645, 9765390430, 9724204609, 9682494766, 9640257530, 9597489481, 9554187147, 9510347005, 9465959290,
  9421026570, 9375545160, 9329511331, 9282921271, 9235764653, 9188044033, 9139755442, 9090894821, 9041458057, 8991440970,
  8940839313, 8889648765, 8837858006, 8785469505, 8732478719, 8678881025, 8624671717, 8569846008, 8514486799, 8458662463,
  8402191655, 8345083983, 8287319161, 8228891683, 8169811330, 8110057008, 8049622917, 7988598167, 7926881559, 7864466905,
  7801347922, 7737518165, 7672971071, 7607699954, 7541715105, 7474992352, 7407524566, 7339304422, 7270342466, 7200613009,
  7130108251, 7058838890, 6986777979, 6913974701, 6840382185, 6765972166, 6690735626, 6614663276, 6537745608, 6459993719,
  6381376684, 6301884209, 6221505740, 6140230381, 6058069429, 5974988854, 5890976784, 5806021014, 5720143268, 5633314377,
  5545468940, 5456647485, 5366823518, 5275959904, 5184082479, 5091131058, 4997141041, 4902038006, 4805843127, 4708527584,
  4610070522, 4510456000, 4409659710, 4307656139, 4204426351, 4099946671, 3994192556, 3887140236, 3778757350, 3669039809,
  3557932225, 3445402708, 3331417634, 3215941197, 3098935125, 2980359553, 2860170833, 2738323437, 2614767913, 2489462689,
  2362335762, 2233325174, 2102363719, 1969377669, 1834286100, 1697000309, 1557421411, 1415443454, 1270934867, 1123754087,
  973738244, 820696730, 664405591, 504591019, 340917653, 172957865, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 386 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 256 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 72278958 72839260 1000000 tailC_130_1024 256 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 148976537174 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    148976537174 * 560302 ^ 40 ≤ 13 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 13 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 386, (runPrimalTours 386 130 1024 40 (gsInitList180 386)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 386) (b := 130) (epsP := 1024) (s_sub_b := 256) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 72278958) (bp := 72839260) (p := 560302) (q := 1000000)
    (D := 1000000000) (A := 148976537174) (B := 13) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 386 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 214) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 386 172 44000 2 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 214) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 386 172 44000 16 u130 = c172_out := by
  have ha0 : runPrimalTours 386 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 386 172 44000 16 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 386 172 44000 t u130) (show (16 : Nat) = 14 + 2 from rfl)).trans
      ((runPrimalTours_add 386 172 44000 14 2 u130).trans
        ((congrArg (runPrimalTours 386 172 44000 2) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 386 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 386 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 116323660 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 386 W14_D_FIN W14_EPS_172 (runCone 386 w14OuterCone c172_out) = 116323660 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 116323660 D24 (32032025 * 32032025) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 386 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 386 386 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 386 386 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 386, (gsSchedUQ24_180 386 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 386 w14OuterStages = (runPrimalTours 386 172 W14_EPS_172 16 (runPrimalTours 386 130 W14_EPS_PRE 40 (gsInitList180 386))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 386 w14OuterStages = (runPrimalTours 386 172 44000 16 (runPrimalTours 386 130 1024 40 (gsInitList180 386))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 16 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 386 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 386) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 386) (le_refl 386)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 386) (le_refl 386)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 116323660 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 386 W14_D_FIN W14_EPS_172
            (runCone 386 w14OuterCone (gsSchedUQ24_180 386 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 386 W14_D_FIN W14_EPS_172 (runCone 386 w14OuterCone c172_out) := hmono_n
      _ = 116323660 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((116323660 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((32032025 * 32032025 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
