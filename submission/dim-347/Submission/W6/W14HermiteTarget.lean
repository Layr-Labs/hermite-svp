import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 347` Hermite Multiplier (`gamma = 22730813 / 1000000 = 22.730813`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x13` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `104814696` (`gamma_exact = 22.730812 <= 22.730813`).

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
def W14_GAMMA_NUM : Nat := 22730813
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
[0, 873957248, 1742862720, 2606716416, 3465518336, 4319268480, 5167966848, 6011613440, 6850208256, 7683751296,
  8512242560, 9335682048, 10154069760, 10967405696, 11775689856, 12578922240, 13377102848, 14170231680, 14958308736, 15741334016,
  16519307520, 17292229248, 18060099200, 18822917376, 19580683776, 20333398400, 21081061248, 21823672320, 22561231616, 23293739136,
  24021194880, 24743598848, 25460951040, 26173251456, 26880500096, 27582696960, 28279842048, 28971935360, 29658976896, 30340966656,
  31017904640, 31689790848, 32356625280, 33018407936, 33675138816, 34326817920, 34973445248, 35615020800, 36251544576, 36883016576,
  37509436800, 38130805248, 38747121920, 39358386816, 39964599936, 40565761280, 41161870848, 41752928640, 42338934656, 42919888896,
  43495791360, 44066642048, 44632440960, 45193188096, 45748883456, 46299527040, 46845118848, 47385658880, 47921147136, 48451583616,
  48976968320, 49497301248, 50012582400, 50522811776, 51027989376, 51528115200, 52023189248, 52513211520, 52998182016, 53478100736,
  53952967680, 54422782848, 54887546240, 55347257856, 55801917696, 56251525760, 56696082048, 57135586560, 57570039296, 57999440256,
  58423789440, 58843086848, 59257332480, 59666526336, 60070668416, 60469758720, 60863797248, 61252784000, 61636718976, 62015602176,
  62389433600, 62758213248, 63121941120, 63480617216, 63834241536, 64182814080, 64526334848, 64864803840, 65198221056, 65526586496,
  65849900160, 66168162048, 66481372160, 66789530496, 67092637056, 67390691840, 67683694848, 67971646080, 68254545536, 68532393216,
  68805189120, 69072933248, 69335625600, 69593266176, 69845854976, 70093392000, 70335877248, 70573310720, 70805692416, 71033022336,
  71255300480, 71472526848, 71684701440, 71891824256, 72093895296, 72290914560, 72482882048, 72669797760, 72851661696, 73028473856,
  73200234240, 73366942848, 73528599680, 73685204736, 73836758016, 73983259520, 74124709248, 74261107200, 74392453376, 74518747776,
  74639990400, 74756181248, 74867320320, 74973407616, 75074443136, 75170426880, 75261358848, 75347239040, 75428067456, 75503844096,
  75574568960, 75640242048, 75700863360, 75756432896, 75806950656, 75852416640, 75892830848, 75928193280, 75958503936, 75983762816,
  76003969920, 76019125248, 76029228800, 76034280576, 76034280576, 76029228800, 76019125248, 76003969920, 75983762816, 75958503936,
  75928193280, 75892830848, 75852416640, 75806950656, 75756432896, 75700863360, 75640242048, 75574568960, 75503844096, 75428067456,
  75347239040, 75261358848, 75170426880, 75074443136, 74973407616, 74867320320, 74756181248, 74639990400, 74518747776, 74392453376,
  74261107200, 74124709248, 73983259520, 73836758016, 73685204736, 73528599680, 73366942848, 73200234240, 73028473856, 72851661696,
  72669797760, 72482882048, 72290914560, 72093895296, 71891824256, 71684701440, 71472526848, 71255300480, 71033022336, 70805692416,
  70573310720, 70335877248, 70093392000, 69845854976, 69593266176, 69335625600, 69072933248, 68805189120, 68532393216, 68254545536,
  67971646080, 67683694848, 67390691840, 67092637056, 66789530496, 66481372160, 66168162048, 65849900160, 65526586496, 65198221056,
  64864803840, 64526334848, 64182814080, 63834241536, 63480617216, 63121941120, 62758213248, 62389433600, 62015602176, 61636718976,
  61252784000, 60863797248, 60469758720, 60070668416, 59666526336, 59257332480, 58843086848, 58423789440, 57999440256, 57570039296,
  57135586560, 56696082048, 56251525760, 55801917696, 55347257856, 54887546240, 54422782848, 53952967680, 53478100736, 52998182016,
  52513211520, 52023189248, 51528115200, 51027989376, 50522811776, 50012582400, 49497301248, 48976968320, 48451583616, 47921147136,
  47385658880, 46845118848, 46299527040, 45748883456, 45193188096, 44632440960, 44066642048, 43495791360, 42919888896, 42338934656,
  41752928640, 41161870848, 40565761280, 39964599936, 39358386816, 38747121920, 38130805248, 37509436800, 36883016576, 36251544576,
  35615020800, 34973445248, 34326817920, 33675138816, 33018407936, 32356625280, 31689790848, 31017904640, 30340966656, 29658976896,
  28971935360, 28279842048, 27582696960, 26880500096, 26173251456, 25460951040, 24743598848, 24021194880, 23293739136, 22561231616,
  21823672320, 21081061248, 20333398400, 19580683776, 18822917376, 18060099200, 17292229248, 16519307520, 15741334016, 14958308736,
  14170231680, 13377102848, 12578922240, 11775689856, 10967405696, 10154069760, 9335682048, 8512242560, 7683751296, 6850208256,
  6011613440, 5167966848, 4319268480, 3465518336, 2606716416, 1742862720, 873957248, 0]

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
[0, 126054841, 251390256, 376006449, 499903624, 623081988, 745541745, 867283103, 988306267, 1108611442,
  1228198838, 1347068663, 1465221123, 1582656422, 1699374760, 1815376335, 1930661341, 2045229970, 2159082409, 2272218842,
  2384639446, 2496344395, 2607333856, 2717607992, 2827166960, 2936010909, 3044139985, 3151554327, 3258254066, 3364239325,
  3469510217, 3574066847, 3677909309, 3781037689, 3883452061, 3985152488, 4086139021, 4186411700, 4285970553, 4384815594,
  4482946824, 4580364231, 4677067789, 4773057456, 4868333173, 4962894867, 5056742446, 5149875801, 5242294805, 5333999312,
  5424989156, 5515264152, 5604824092, 5693668747, 5781797865, 5869211171, 5955908365, 6041889121, 6127153087, 6211699884,
  6295529103, 6378640307, 6461033027, 6542706764, 6623660983, 6703895115, 6783408554, 6862200655, 6940270734, 7017618063,
  7094241872, 7170141343, 7245315611, 7319763760, 7393484818, 7466477756, 7538741486, 7610274854, 7681076637, 7751145539,
  7820480186, 7889079119, 7956940786, 8024063537, 8090445610, 8156085124, 8220980061, 8285128253, 8348527355, 8411174812,
  8473072747, 8534223328, 8594628604, 8654290460, 8713210829, 8771391607, 8828835373, 8885543346, 8941517351, 8996759179,
  9051270581, 9105053272, 9158108929, 9210439192, 9262045664, 9312929865, 9363093323, 9412537528, 9461263932, 9509273950,
  9556568959, 9603150250, 9649019123, 9694176841, 9738624629, 9782363672, 9825395067, 9867719922, 9909339306, 9950254249,
  9990465741, 10029974733, 10068782136, 10106888819, 10144295560, 10181003148, 10217012331, 10252323818, 10286938274, 10320856322,
  10354079220, 10386608741, 10418445249, 10449589181, 10480040812, 10509800375, 10538868175, 10567244353, 10594929004, 10621922908,
  10648226061, 10673838411, 10698759858, 10722990254, 10746529401, 10769377052, 10791533039, 10812997012, 10833768568, 10853847250,
  10873232686, 10891924310, 10909921501, 10927223723, 10943830239, 10959740695, 10974954379, 10989470368, 11003287677, 11016405256,
  11028821991, 11040536861, 11051548617, 11061855938, 11071457434, 11080351642, 11088537196, 11096012480, 11102775798, 11108825375,
  11114159615, 11118776711, 11122674368, 11125850618, 11128303307, 11130030011, 11131028524, 11131296193, 11130830659, 11129629009,
  11127688515, 11125006248, 11121579142, 11117404033, 11112477593, 11106796325, 11100356613, 11093154687, 11085186617, 11076448321,
  11066935501, 11056643859, 11045568707, 11033705146, 11021048057, 11007592086, 10993331626, 10978260808, 10962373472, 10945663156,
  10928123069, 10909746153, 10890524852, 10870451191, 10849516743, 10827712579, 10805029218, 10781456572, 10756983873, 10731599623,
  10705291404, 10678045809, 10649848289, 10620682946, 10590532294, 10559376892, 10527194896, 10493961395, 10459646693, 10424856342,
  10389598265, 10353859083, 10317619812, 10280888393, 10243661945, 10206031164, 10167821749, 10129113987, 10089904865, 10050191331,
  10009970290, 9969238603, 9927993088, 9886230520, 9843941723, 9801129285, 9757789838, 9713919964, 9669516196, 9624575015,
  9579086658, 9533053698, 9486472454, 9439339200, 9391650128, 9343394915, 9294576122, 9245189783, 9195231844, 9144698196,
  9093584664, 9041887004, 8989600901, 8936715040, 8883231894, 8829146925, 8774455514, 8719152961, 8663234485, 8606782992,
  8549866860, 8492304751, 8434106277, 8375251159, 8315733897, 8255564277, 8194721212, 8133198909, 8071086484, 8008282745,
  7944781511, 7880576506, 7815661292, 7750029314, 7683673895, 7616605332, 7548799462, 7480249164, 7410947122, 7340903891,
  7270093790, 7198509030, 7126160319, 7053020719, 6979139423, 6904469572, 6828982910, 6752670432, 6675522860, 6597530698,
  6518705056, 6439015023, 6358450317, 6277000398, 6194654385, 6111423590, 6027273999, 5942193755, 5856170670, 5769226486,
  5681332053, 5592421988, 5502536839, 5411650134, 5319724758, 5226786570, 5132775410, 5037726702, 4941566051, 4844314658,
  4745943731, 4646432447, 4545764896, 4443916805, 4340862697, 4236583675, 4131056104, 4024255484, 3916158091, 3806731614,
  3695972017, 3583823969, 3470255641, 3355233475, 3238721737, 3120682232, 3001075180, 2879857027, 2756982346, 2632401799,
  2506073940, 2377926905, 2247898896, 2115922884, 1981925348, 1845825597, 1707535207, 1566955616, 1423981264, 1278481056,
  1130314027, 979318075, 825303614, 668048123, 507279942, 342667293, 173789709, 0]

private def eVec130 : List Nat :=
[0, 15836202, 31551853, 47146457, 62619532, 77970608, 93199234, 108304969, 123287388, 138146080,
  152880648, 167490706, 181975884, 196335824, 210570181, 224678621, 238660826, 252516488, 266245311, 279847013,
  293321321, 306667977, 319886732, 332977349, 345939603, 358773279, 371478173, 384054093, 396500856, 408818291,
  421006236, 433064539, 444993060, 456791665, 468460234, 479998655, 491406823, 502684646, 513832040, 524848928,
  535735244, 546490930, 557115938, 567610225, 577973761, 588206520, 598308487, 608279654, 618120020, 627829594,
  637408389, 646856429, 656173745, 665360372, 674416357, 683341749, 692136609, 700801001, 709334997, 717738675,
  726012122, 734155429, 742168692, 750052018, 757805515, 765429299, 772923494, 780288226, 787523629, 794629842,
  801607011, 808455284, 815174818, 821765773, 828228315, 834562614, 840768847, 846847193, 852797840, 858620976,
  864316797, 869885502, 875327295, 880642384, 885830982, 890893305, 895829575, 900640015, 905324856, 909884331,
  914319403, 918631029, 922820159, 926887736, 930834694, 934661962, 938370459, 941961100, 945434791, 948792432,
  952034915, 955163127, 958177946, 961080244, 963870888, 966550735, 969120639, 971581445, 973933991, 976179112,
  978317633, 980350374, 982278150, 984101767, 985822026, 987439723, 988955647, 990370580, 991685299, 992900576,
  994017175, 995035855, 995957370, 996782466, 997511886, 998146366, 998686635, 999133419, 999487437, 999749402,
  999920022, 1000000000, 999990033, 999890814, 999703028, 999427357, 999064477, 998615059, 998079769, 997459267,
  996754208, 995965243, 995093017, 994138172, 993101341, 991983157, 990784245, 989505226, 988146715, 986709326,
  985193663, 983600330, 981929924, 980183037, 978360259, 976462172, 974489357, 972442387, 970321834, 968128263,
  965862236, 963524311, 961115040, 958634973, 956084653, 953464622, 950775415, 948017565, 945191599, 942298043,
  939337415, 936310231, 933217004, 930058241, 926834447, 923546122, 920193762, 916777860, 913298904, 909757380,
  906153769, 902488549, 898762193, 894975172, 891127952, 887220997, 883254766, 879229714, 875146295, 871004957,
  866806147, 862550305, 858237871, 853869280, 849444963, 844965351, 840430868, 835841935, 831198973, 826502396,
  821752617, 816950045, 812095087, 807188145, 802229619, 797219906, 792159400, 787048491, 781887567, 776677014,
  771417211, 766108540, 760751374, 755346088, 749893052, 744392633, 738845195, 733251100, 727610707, 721970314,
  716329921, 710689528, 705049135, 699408742, 693768349, 688127956, 682487563, 676847170, 671206777, 665566384,
  659925991, 654285598, 648645205, 643004812, 637364419, 631724026, 626083633, 620443240, 614802847, 609162454,
  603522061, 597881668, 592241275, 586600882, 580960489, 575320096, 569679703, 564039310, 558398917, 552758524,
  547118131, 541477738, 535837345, 530196952, 524556559, 518916166, 513275773, 507635380, 501994987, 496354594,
  490714201, 485073808, 479433415, 473793022, 468152629, 462512236, 456871843, 451231450, 445591057, 439950664,
  434310271, 428669878, 423029485, 417389092, 411748699, 406108306, 400467913, 394827520, 389187127, 383546734,
  377906341, 372265948, 366625555, 360985162, 355344769, 349704376, 344063983, 338423590, 332783197, 327142804,
  321502411, 315862018, 310221625, 304581232, 298940839, 293300446, 287660053, 282019660, 276379267, 270738874,
  265098481, 259458088, 253817695, 248177302, 242536909, 236896516, 231256123, 225615730, 219975337, 214334944,
  208694551, 203054158, 197413765, 191773372, 186132979, 180492586, 174852193, 169211800, 163571407, 157931014,
  152290621, 146650228, 141009835, 135369442, 129729049, 124088656, 118448263, 112807870, 107167477, 101527084,
  95886691, 90246298, 84605905, 78965512, 73325119, 67684726, 62044333, 56403940, 50763546, 45123152,
  39482758, 33842364, 28201970, 22561576, 16921182, 11280788, 5640394, 0]

private def u130 : List Nat :=
[0, 126054842, 251390257, 376006450, 499903625, 623081989, 745541746, 867283104, 988306268, 1108611443,
  1228198839, 1347068664, 1465221124, 1582656423, 1699374761, 1815376336, 1930661342, 2045229971, 2159082410, 2272218843,
  2384639447, 2496344396, 2607333857, 2717607993, 2827166961, 2936010910, 3044139986, 3151554328, 3258254067, 3364239326,
  3469510218, 3574066848, 3677909310, 3781037690, 3883452062, 3985152489, 4086139022, 4186411701, 4285970554, 4384815595,
  4482946825, 4580364232, 4677067790, 4773057457, 4868333174, 4962894868, 5056742447, 5149875802, 5242294806, 5333999313,
  5424989157, 5515264153, 5604824093, 5693668748, 5781797866, 5869211172, 5955908366, 6041889122, 6127153088, 6211699885,
  6295529104, 6378640308, 6461033028, 6542706765, 6623660984, 6703895116, 6783408555, 6862200656, 6940270735, 7017618064,
  7094241873, 7170141344, 7245315612, 7319763761, 7393484819, 7466477757, 7538741487, 7610274855, 7681076638, 7751145540,
  7820480187, 7889079120, 7956940787, 8024063538, 8090445611, 8156085125, 8220980062, 8285128254, 8348527356, 8411174813,
  8473072748, 8534223329, 8594628605, 8654290461, 8713210830, 8771391608, 8828835374, 8885543347, 8941517352, 8996759180,
  9051270582, 9105053273, 9158108930, 9210439193, 9262045665, 9312929866, 9363093324, 9412537529, 9461263933, 9509273951,
  9556568960, 9603150251, 9649019124, 9694176842, 9738624630, 9782363673, 9825395068, 9867719923, 9909339307, 9950254250,
  9990465742, 10029974734, 10068782137, 10106888820, 10144295561, 10181003149, 10217012332, 10252323819, 10286938275, 10320856323,
  10354079221, 10386608742, 10418445250, 10449589182, 10480040813, 10509800376, 10538868176, 10567244354, 10594929005, 10621922909,
  10648226062, 10673838412, 10698759859, 10722990255, 10746529402, 10769377053, 10791533040, 10812997013, 10833768569, 10853847251,
  10873232687, 10891924311, 10909921502, 10927223724, 10943830240, 10959740696, 10974954380, 10989470369, 11003287678, 11016405257,
  11028821992, 11040536862, 11051548618, 11061855939, 11071457435, 11080351643, 11088537197, 11096012481, 11102775799, 11108825376,
  11114159616, 11118776712, 11122674369, 11125850619, 11128303308, 11130030012, 11131028525, 11131296194, 11130830660, 11129629010,
  11127688516, 11125006249, 11121579143, 11117404034, 11112477594, 11106796326, 11100356614, 11093154688, 11085186618, 11076448322,
  11066935502, 11056643860, 11045568708, 11033705147, 11021048058, 11007592087, 10993331627, 10978260809, 10962373473, 10945663157,
  10928123070, 10909746154, 10890524853, 10870451192, 10849516744, 10827712580, 10805029219, 10781456573, 10756983874, 10731599624,
  10705291405, 10678045810, 10649848290, 10620682947, 10590532295, 10559376893, 10527194897, 10493961396, 10459646694, 10424856343,
  10389598266, 10353859084, 10317619813, 10280888394, 10243661946, 10206031165, 10167821750, 10129113988, 10089904866, 10050191332,
  10009970291, 9969238604, 9927993089, 9886230521, 9843941724, 9801129286, 9757789839, 9713919965, 9669516197, 9624575016,
  9579086659, 9533053699, 9486472455, 9439339201, 9391650129, 9343394916, 9294576123, 9245189784, 9195231845, 9144698197,
  9093584665, 9041887005, 8989600902, 8936715041, 8883231895, 8829146926, 8774455515, 8719152962, 8663234486, 8606782993,
  8549866861, 8492304752, 8434106278, 8375251160, 8315733898, 8255564278, 8194721213, 8133198910, 8071086485, 8008282746,
  7944781512, 7880576507, 7815661293, 7750029315, 7683673896, 7616605333, 7548799463, 7480249165, 7410947123, 7340903892,
  7270093791, 7198509031, 7126160320, 7053020720, 6979139424, 6904469573, 6828982911, 6752670433, 6675522861, 6597530699,
  6518705057, 6439015024, 6358450318, 6277000399, 6194654386, 6111423591, 6027274000, 5942193756, 5856170671, 5769226487,
  5681332054, 5592421989, 5502536840, 5411650135, 5319724759, 5226786571, 5132775411, 5037726703, 4941566052, 4844314659,
  4745943732, 4646432448, 4545764897, 4443916806, 4340862698, 4236583676, 4131056105, 4024255485, 3916158092, 3806731615,
  3695972018, 3583823970, 3470255642, 3355233476, 3238721738, 3120682233, 3001075181, 2879857028, 2756982347, 2632401800,
  2506073941, 2377926906, 2247898897, 2115922885, 1981925349, 1845825598, 1707535208, 1566955617, 1423981265, 1278481057,
  1130314028, 979318076, 825303615, 668048124, 507279943, 342667294, 173789710, 0]

private def c172_out : List Nat :=
[0, 104814698, 209014777, 312598707, 415564851, 517911445, 619639856, 720751434, 821247510, 921129398,
  1020398752, 1119057375, 1217106510, 1314547383, 1411381177, 1507609082, 1603232271, 1698251898, 1792669101, 1886484973,
  1979700616, 2072317114, 2164335534, 2255756923, 2346582285, 2436812580, 2526448803, 2615491985, 2703943031, 2791802801,
  2879072245, 2965752269, 3051843787, 3137347836, 3222265237, 3306596765, 3390343205, 3473505382, 3556084043, 3638079919,
  3719493720, 3800326139, 3880577849, 3960249536, 4039341866, 4117855455, 4195790902, 4273148816, 4349929788, 4426134450,
  4501763354, 4576816938, 4651295684, 4725200054, 4798531034, 4871288592, 4943473162, 5015085159, 5086124976, 5156592988,
  5226489548, 5295814989, 5364569623, 5432753707, 5500367511, 5567411285, 5633885257, 5699789634, 5765124600, 5829890282,
  5894086821, 5957714337, 6020772925, 6083262660, 6145183555, 6206535638, 6267318914, 6327533364, 6387178946, 6446255593,
  6504763214, 6562701694, 6620070852, 6676870523, 6733100516, 6788760615, 6843850577, 6898370133, 6952319497, 7005699281,
  7058509038, 7110748378, 7162416798, 7213513764, 7264038803, 7313991322, 7363370697, 7412176826, 7460409020, 7508066557,
  7555148683, 7601654612, 7647583522, 7692934559, 7737706933, 7781899719, 7825511954, 7868542639, 7910990843, 7952855490,
  7994135465, 8034829723, 8074937066, 8114456591, 8153387126, 8191727343, 8229475869, 8266631284, 8303192123, 8339156991,
  8374524324, 8409292507, 8443459871, 8477024695, 8509985334, 8542339953, 8574086660, 8605223503, 8635748668, 8665660180,
  8694955698, 8723633128, 8751690235, 8779124581, 8805933893, 8832115560, 8857667193, 8882585985, 8906869266, 8930514216,
  8953517909, 8975877344, 8997589396, 9018650810, 9039058240, 9058808221, 9077897165, 9096321369, 9114076961, 9131160069,
  9147566521, 9163291984, 9178331955, 9192681748, 9206336483, 9219291076, 9231540218, 9243078368, 9253899728, 9263998294,
  9273367676, 9282001162, 9289891688, 9297031803, 9303413628, 9309028815, 9313868489, 9317923211, 9321182832, 9323636438,
  9325272232, 9326077378, 9326037813, 9325137962, 9323360392, 9320685285, 9317088801, 9313107952, 9308741034, 9303986315,
  9298842055, 9293368093, 9287591674, 9281418378, 9274846402, 9267869657, 9260490569, 9252707278, 9244517903, 9235920544,
  9226908894, 9217485404, 9207648114, 9197395041, 9186724184, 9175628998, 9164102852, 9152152790, 9139785938, 9126981684,
  9113733170, 9100056944, 9085946113, 9071403217, 9056449946, 9041050524, 9025197807, 9008894286, 8992147390, 8974944913,
  8957284425, 8939163457, 8920579532, 8901530131, 8882017807, 8862040012, 8841588992, 8820662091, 8799261897, 8777385721,
  8755041484, 8732215803, 8708889691, 8685071088, 8660757110, 8636038449, 8610740802, 8584944452, 8558646385, 8531843544,
  8504532832, 8476711107, 8448375184, 8419521833, 8390141877, 8360237899, 8329806528, 8298844343, 8267347874, 8235313597,
  8202731747, 8169604892, 8135929347, 8101701383, 8066917188, 8031566435, 7995651680, 7959168954, 7922114198, 7884483299,
  7846272077, 7807476285, 7768091602, 7728106708, 7687524072, 7646339151, 7604547321, 7562143877, 7519124033, 7475570689,
  7431552218, 7386887275, 7341585467, 7295626510, 7249004897, 7201730409, 7153781952, 7105153726, 7055934841, 7006024098,
  6955415309, 6904102191, 6852078299, 6799337070, 6745871818, 6691692834, 6636775946, 6581114025, 6524699746, 6467543655,
  6409620062, 6350921168, 6291457672, 6231202626, 6170205212, 6108418561, 6045814406, 5982383731, 5918117246, 5853005443,
  5787059419, 5720248249, 5652561639, 5583989035, 5514519541, 5444164454, 5372889744, 5300683539, 5227533634, 5153461753,
  5078438727, 5002399155, 4925383565, 4847365463, 4768307714, 4688236153, 4607090597, 4524906445, 4441609275, 4357220261,
  4271710582, 4185059385, 4097250728, 4008260303, 3918062597, 3826638674, 3733964859, 3640016609, 3544770154, 3448193133,
  3350281457, 3250979738, 3150256086, 3048076877, 2944406305, 2839206098, 2732436391, 2624053536, 2514012005, 2402262346,
  2288762987, 2173441925, 2056237202, 1937081611, 1815901426, 1692615721, 1567135795, 1439362762, 1309190670, 1176487947,
  1041113032, 902903054, 761667405, 617182131, 469173424, 317305923, 161152000, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 347 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 217 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 62659041 63144770 1000000 tailC_130_1024 217 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 124134508866 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    124134508866 * 485729 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 347, (runPrimalTours 347 130 1024 40 (gsInitList180 347)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 347) (b := 130) (epsP := 1024) (s_sub_b := 217) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 62659041) (bp := 63144770) (p := 485729) (q := 1000000)
    (D := 1000000000) (A := 124134508866) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 347 172 44000 13 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 175) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 347 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 347 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 104814696 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 347 W14_D_FIN W14_EPS_172 (runCone 347 w14OuterCone c172_out) = 104814696 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 104814696 D24 (22730813 * 22730813) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 347 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 347 347 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 347 347 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 347, (gsSchedUQ24_180 347 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 347 w14OuterStages = (runPrimalTours 347 172 W14_EPS_172 13 (runPrimalTours 347 130 W14_EPS_PRE 40 (gsInitList180 347))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 347 w14OuterStages = (runPrimalTours 347 172 44000 13 (runPrimalTours 347 130 1024 40 (gsInitList180 347))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 13 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 347 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 347) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 347) (le_refl 347)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 347) (le_refl 347)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 104814696 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 347 W14_D_FIN W14_EPS_172
            (runCone 347 w14OuterCone (gsSchedUQ24_180 347 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 347 W14_D_FIN W14_EPS_172 (runCone 347 w14OuterCone c172_out) := hmono_n
      _ = 104814696 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((104814696 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((22730813 * 22730813 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
