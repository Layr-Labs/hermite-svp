import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 488` Hermite Multiplier (`gamma = 771817 / 10000 = 77.181700`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 171x6 -> 172x21` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `145832879` (`gamma_exact = 77.181398 <= 77.181700`).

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
def W14_GAMMA_NUM : Nat := 771817
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 171 6 W14_EPS_172
  , .primal 172 21 W14_EPS_172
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
[0, 1230107456, 2455163136, 3675167040, 4890119168, 6100019520, 7304868096, 8504664896, 9699409920, 10889103168,
  12073744640, 13253334336, 14427872256, 15597358400, 16761792768, 17921175360, 19075506176, 20224785216, 21369012480, 22508187968,
  23642311680, 24771383616, 25895403776, 27014372160, 28128288768, 29237153600, 30340966656, 31439727936, 32533437440, 33622095168,
  34705701120, 35784255296, 36857757696, 37926208320, 38989607168, 40047954240, 41101249536, 42149493056, 43192684800, 44230824768,
  45263912960, 46291949376, 47314934016, 48332866880, 49345747968, 50353577280, 51356354816, 52354080576, 53346754560, 54334376768,
  55316947200, 56294465856, 57266932736, 58234347840, 59196711168, 60154022720, 61106282496, 62053490496, 62995646720, 63932751168,
  64864803840, 65791804736, 66713753856, 67630651200, 68542496768, 69449290560, 70351032576, 71247722816, 72139361280, 73025947968,
  73907482880, 74783966016, 75655397376, 76521776960, 77383104768, 78239380800, 79090605056, 79936777536, 80777898240, 81613967168,
  82444984320, 83270949696, 84091863296, 84907725120, 85718535168, 86524293440, 87324999936, 88120654656, 88911257600, 89696808768,
  90477308160, 91252755776, 92023151616, 92788495680, 93548787968, 94304028480, 95054217216, 95799354176, 96539439360, 97274472768,
  98004454400, 98729384256, 99449262336, 100164088640, 100873863168, 101578585920, 102278256896, 102972876096, 103662443520, 104346959168,
  105026423040, 105700835136, 106370195456, 107034504000, 107693760768, 108347965760, 108997118976, 109641220416, 110280270080, 110914267968,
  111543214080, 112167108416, 112785950976, 113399741760, 114008480768, 114612168000, 115210803456, 115804387136, 116392919040, 116976399168,
  117554827520, 118128204096, 118696528896, 119259801920, 119818023168, 120371192640, 120919310336, 121462376256, 122000390400, 122533352768,
  123061263360, 123584122176, 124101929216, 124614684480, 125122387968, 125625039680, 126122639616, 126615187776, 127102684160, 127585128768,
  128062521600, 128534862656, 129002151936, 129464389440, 129921575168, 130373709120, 130820791296, 131262821696, 131699800320, 132131727168,
  132558602240, 132980425536, 133397197056, 133808916800, 134215584768, 134617200960, 135013765376, 135405278016, 135791738880, 136173147968,
  136549505280, 136920810816, 137287064576, 137648266560, 138004416768, 138355515200, 138701561856, 139042556736, 139378499840, 139709391168,
  140035230720, 140356018496, 140671754496, 140982438720, 141288071168, 141588651840, 141884180736, 142174657856, 142460083200, 142740456768,
  143015778560, 143286048576, 143551266816, 143811433280, 144066547968, 144316610880, 144561622016, 144801581376, 145036488960, 145266344768,
  145491148800, 145710901056, 145925601536, 146135250240, 146339847168, 146539392320, 146733885696, 146923327296, 147107717120, 147287055168,
  147461341440, 147630575936, 147794758656, 147953889600, 148107968768, 148256996160, 148400971776, 148539895616, 148673767680, 148802587968,
  148926356480, 149045073216, 149158738176, 149267351360, 149370912768, 149469422400, 149562880256, 149651286336, 149734640640, 149812943168,
  149886193920, 149954392896, 150017540096, 150075635520, 150128679168, 150176671040, 150219611136, 150257499456, 150290336000, 150318120768,
  150340853760, 150358534976, 150371164416, 150378742080, 150381267968, 150378742080, 150371164416, 150358534976, 150340853760, 150318120768,
  150290336000, 150257499456, 150219611136, 150176671040, 150128679168, 150075635520, 150017540096, 149954392896, 149886193920, 149812943168,
  149734640640, 149651286336, 149562880256, 149469422400, 149370912768, 149267351360, 149158738176, 149045073216, 148926356480, 148802587968,
  148673767680, 148539895616, 148400971776, 148256996160, 148107968768, 147953889600, 147794758656, 147630575936, 147461341440, 147287055168,
  147107717120, 146923327296, 146733885696, 146539392320, 146339847168, 146135250240, 145925601536, 145710901056, 145491148800, 145266344768,
  145036488960, 144801581376, 144561622016, 144316610880, 144066547968, 143811433280, 143551266816, 143286048576, 143015778560, 142740456768,
  142460083200, 142174657856, 141884180736, 141588651840, 141288071168, 140982438720, 140671754496, 140356018496, 140035230720, 139709391168,
  139378499840, 139042556736, 138701561856, 138355515200, 138004416768, 137648266560, 137287064576, 136920810816, 136549505280, 136173147968,
  135791738880, 135405278016, 135013765376, 134617200960, 134215584768, 133808916800, 133397197056, 132980425536, 132558602240, 132131727168,
  131699800320, 131262821696, 130820791296, 130373709120, 129921575168, 129464389440, 129002151936, 128534862656, 128062521600, 127585128768,
  127102684160, 126615187776, 126122639616, 125625039680, 125122387968, 124614684480, 124101929216, 123584122176, 123061263360, 122533352768,
  122000390400, 121462376256, 120919310336, 120371192640, 119818023168, 119259801920, 118696528896, 118128204096, 117554827520, 116976399168,
  116392919040, 115804387136, 115210803456, 114612168000, 114008480768, 113399741760, 112785950976, 112167108416, 111543214080, 110914267968,
  110280270080, 109641220416, 108997118976, 108347965760, 107693760768, 107034504000, 106370195456, 105700835136, 105026423040, 104346959168,
  103662443520, 102972876096, 102278256896, 101578585920, 100873863168, 100164088640, 99449262336, 98729384256, 98004454400, 97274472768,
  96539439360, 95799354176, 95054217216, 94304028480, 93548787968, 92788495680, 92023151616, 91252755776, 90477308160, 89696808768,
  88911257600, 88120654656, 87324999936, 86524293440, 85718535168, 84907725120, 84091863296, 83270949696, 82444984320, 81613967168,
  80777898240, 79936777536, 79090605056, 78239380800, 77383104768, 76521776960, 75655397376, 74783966016, 73907482880, 73025947968,
  72139361280, 71247722816, 70351032576, 69449290560, 68542496768, 67630651200, 66713753856, 65791804736, 64864803840, 63932751168,
  62995646720, 62053490496, 61106282496, 60154022720, 59196711168, 58234347840, 57266932736, 56294465856, 55316947200, 54334376768,
  53346754560, 52354080576, 51356354816, 50353577280, 49345747968, 48332866880, 47314934016, 46291949376, 45263912960, 44230824768,
  43192684800, 42149493056, 41101249536, 40047954240, 38989607168, 37926208320, 36857757696, 35784255296, 34705701120, 33622095168,
  32533437440, 31439727936, 30340966656, 29237153600, 28128288768, 27014372160, 25895403776, 24771383616, 23642311680, 22508187968,
  21369012480, 20224785216, 19075506176, 17921175360, 16761792768, 15597358400, 14427872256, 13253334336, 12073744640, 10889103168,
  9699409920, 8504664896, 7304868096, 6100019520, 4890119168, 3675167040, 2455163136, 1230107456, 0]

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
[0, 176369602, 352019296, 526949072, 701158920, 874648832, 1047418801, 1219468821, 1390798888, 1561408999,
  1731299152, 1900469347, 2068919584, 2236649867, 2403660199, 2569950586, 2735521035, 2900371555, 3064502156, 3227912850,
  3390603650, 3552574571, 3713825628, 3874356840, 4034168225, 4193259804, 4351631599, 4509283633, 4666215930, 4822428517,
  4977921420, 5132694668, 5286748290, 5440082317, 5592696781, 5744591714, 5895767149, 6046223121, 6195959665, 6344976818,
  6493274616, 6640853097, 6787712299, 6933852260, 7079273020, 7223974617, 7367957092, 7511220484, 7653764833, 7795590179,
  7936696562, 8077084022, 8216752598, 8355702329, 8493933253, 8631445408, 8768238831, 8904313559, 9039669626, 9174307067,
  9308225914, 9441426200, 9573907954, 9705671204, 9836715977, 9967042298, 10096650189, 10225539670, 10353710758, 10481163469,
  10607897815, 10733913805, 10859211446, 10983790739, 11107651684, 11230794276, 11353218506, 11474924360, 11595911821, 11716180866,
  11835731468, 11954563593, 12072677202, 12190072251, 12306748689, 12422706458, 12537945493, 12652465721, 12766267063, 12879349431,
  12991712727, 13103356846, 13214281671, 13324487076, 13433972924, 13542739066, 13650785340, 13758111572, 13864717573, 13970603140,
  14075768052, 14180212070, 14283934974, 14386936563, 14489216652, 14590775072, 14691611671, 14791726312, 14891118879, 14989789267,
  15087737385, 15184963157, 15281466521, 15377247428, 15472305843, 15566641744, 15660255121, 15753145975, 15845314321, 15936760184,
  16027483599, 16117484613, 16206763283, 16295319676, 16383153867, 16470265941, 16556655992, 16642324123, 16727270442, 16811495068,
  16894998125, 16977779745, 17059840066, 17141179233, 17221797397, 17301694713, 17380871342, 17459327450, 17537063207, 17614078787,
  17690374369, 17765950134, 17840806271, 17914942983, 17988360472, 18061058944, 18133038604, 18204299658, 18274842312, 18344666772,
  18413773244, 18482161937, 18549833059, 18616786816, 18683023411, 18748543045, 18813345916, 18877432218, 18940802143, 19003455879,
  19065393608, 19126615508, 19187121753, 19246912511, 19305987944, 19364348208, 19421993453, 19478923825, 19535139463, 19590640499,
  19645427055, 19699499244, 19752857170, 19805500929, 19857430605, 19908646273, 19959147996, 20008935825, 20058009800, 20106369949,
  20154016286, 20200948812, 20247167515, 20292672370, 20337463333, 20381540347, 20424903337, 20467552212, 20509486863, 20550707163,
  20591212967, 20631004108, 20670080400, 20708441636, 20746087587, 20783018002, 20819232605, 20854731095, 20889513148, 20923578411,
  20956926504, 20989557020, 21021469520, 21052663537, 21083138570, 21112894085, 21141929513, 21170244248, 21197837646, 21224709021,
  21250857647, 21276282752, 21300983520, 21324959085, 21348208530, 21370730884, 21392525119, 21413590145, 21433924809, 21453527888,
  21472398087, 21490534031, 21507934260, 21524597224, 21540521271, 21555704640, 21570145450, 21583841684, 21596791172, 21608991570,
  21620440323, 21631139555, 21641091433, 21650298005, 21658761157, 21666482823, 21673464898, 21679709961, 21685219230, 21689994532,
  21694037656, 21697350354, 21699934341, 21701791294, 21702922854, 21703330623, 21703016120, 21701980874, 21700226375, 21697754075,
  21694565389, 21690661694, 21686044281, 21680714451, 21674673466, 21667922550, 21660462889, 21652295580, 21643421731, 21633842412,
  21623558652, 21612571441, 21600881730, 21588490429, 21575398409, 21561606446, 21547115330, 21531925810, 21516038593, 21499454345,
  21482173690, 21464197884, 21445528701, 21426166506, 21406111734, 21385364662, 21363925521, 21341794617, 21318972091, 21295458038,
  21271253239, 21246357689, 21220771336, 21194494080, 21167525773, 21139866217, 21111515164, 21082472448, 21052737717, 21022310569,
  20991190547, 20959377280, 20926870201, 20893668688, 20859772207, 20825180019, 20789891771, 20753906752, 20717224038, 20679842643,
  20641761518, 20602979549, 20563495716, 20523308768, 20482417386, 20440820179, 20398515683, 20355502533, 20311779113, 20267343728,
  20222194601, 20176330137, 20129748530, 20082447483, 20034425030, 19985679016, 19936207017, 19886006826, 19835075791, 19783411554,
  19731011200, 19677872002, 19623991031, 19569365222, 19513991409, 19457866266, 19400986295, 19343347879, 19284947249, 19225780475,
  19165843476, 19105131952, 19043641607, 18981367751, 18918305486, 18854449693, 18789795018, 18724335855, 18658066333, 18590980293,
  18523071274, 18454332484, 18384756865, 18314336860, 18243064496, 18170931345, 18097928477, 18024046413, 17949275064, 17873603661,
  17797020707, 17719513784, 17641069486, 17561673262, 17481309215, 17399959860, 17317605754, 17234225054, 17149792850, 17064279444,
  16978290389, 16891833609, 16804895724, 16717457749, 16629527626, 16541102475, 16452272991, 16362864873, 16272958407, 16182550582,
  16091638344, 16000218599, 15908288208, 15815843990, 15722882718, 15629395218, 15535384076, 15440845925, 15345777347, 15250174876,
  15154034991, 15057347931, 14960116268, 14862336320, 14764004362, 14665116586, 14565662670, 14465645173, 14365060131, 14263903488,
  14162171136, 14059858900, 13956962537, 13853477730, 13749393165, 13644711315, 13539427643, 13433537529, 13327036273, 13219919094,
  13112268898, 13004154063, 12895393250, 12785996072, 12675942250, 12565226284, 12453857961, 12341816193, 12229095186, 12115784058,
  12001781615, 11887081677, 11771677968, 11655564051, 11538733370, 11421179247, 11302911980, 11183907407, 11064158406, 10943657661,
  10822415726, 10700406922, 10577623458, 10454076043, 10329737739, 10204657739, 10078789184, 9952103819, 9824592638, 9696246363,
  9567055498, 9437031153, 9306142416, 9174379007, 9041730384, 8908185668, 8773756170, 8638407875, 8502128928, 8364907140,
  8226764253, 8087671117, 7947562349, 7806478497, 7664393089, 7521269009, 7377132118, 7231922255, 7085674844, 6938315489,
  6789865392, 6640295761, 6489585773, 6337719519, 6184672725, 6030419913, 5874942187, 5718215912, 5560216589, 5400920492,
  5240295312, 5078337011, 4914990259, 4750223228, 4584002358, 4416291916, 4247053707, 4076247952, 3903831095, 3729757711,
  3553978461, 3376451899, 3197106161, 3015879448, 2832704733, 2647508493, 2460210039, 2270720945, 2078942651, 1884769595,
  1688070683, 1488704951, 1286510295, 1081297131, 872842937, 660876053, 445064700, 224988413, 0]

private def eVec130 : List Nat :=
[0, 9665447, 19294620, 28887226, 38442975, 47961581, 57442758, 66886225, 76291703, 85658916,
  94987591, 104277459, 113528250, 122739701, 131911550, 141043538, 150135410, 159186910, 168197790, 177167802,
  186096701, 194984245, 203830194, 212634313, 221396368, 230116128, 238793366, 247427857, 256019377, 264567708,
  273072633, 281533938, 289951412, 298324847, 306654036, 314938778, 323178871, 331374119, 339524327, 347629303,
  355688857, 363702804, 371670960, 379593143, 387469174, 395298880, 403082085, 410818620, 418508317, 426151011,
  433746539, 441294742, 448795461, 456248544, 463653836, 471011190, 478320457, 485581494, 492794158, 499958311,
  507073815, 514140536, 521158342, 528127105, 535046696, 541916993, 548737872, 555509214, 562230903, 568902824,
  575524863, 582096912, 588618863, 595090611, 601512053, 607883089, 614203620, 620473551, 626692788, 632861239,
  638978817, 645045435, 651061007, 657025451, 662938689, 668800641, 674611233, 680370391, 686078043, 691734121,
  697338558, 702891288, 708392250, 713841382, 719238626, 724583925, 729877226, 735118475, 740307623, 745444621,
  750529423, 755561984, 760542264, 765470226, 770345837, 775169068, 779939891, 784658286, 789324232, 793937714,
  798498719, 803007239, 807463269, 811866804, 816217846, 820516399, 824762468, 828956064, 833097200, 837185891,
  841222155, 845206014, 849137492, 853016615, 856843413, 860617918, 864340165, 868010190, 871628035, 875193740,
  878707350, 882168914, 885578480, 888936099, 892241826, 895495718, 898697832, 901848230, 904946974, 907994129,
  910989761, 913933941, 916826739, 919668227, 922458481, 925197577, 927885594, 930522612, 933108714, 935643982,
  938128504, 940562366, 942945657, 945278469, 947560892, 949793021, 951974951, 954106779, 956188603, 958220524,
  960202642, 962135059, 964017880, 965851211, 967635157, 969369826, 971055329, 972691774, 974279275, 975817942,
  977307891, 978749237, 980142096, 981486584, 982782821, 984030926, 985231019, 986383222, 987487656, 988544446,
  989553716, 990515590, 991430195, 992297658, 993118106, 993891668, 994618474, 995298654, 995932338, 996519658,
  997060747, 997555738, 998004765, 998407961, 998765463, 999077406, 999343926, 999565160, 999741246, 999872323,
  999958527, 1000000000, 999996880, 999949308, 999857424, 999721370, 999541287, 999317317, 999049603, 998738288,
  998383514, 997985425, 997544166, 997059881, 996532714, 995962810, 995350315, 994695374, 993998134, 993258739,
  992477338, 991654075, 990789099, 989882556, 988934594, 987945359, 986915000, 985843665, 984731501, 983578657,
  982385281, 981151685, 979878177, 978565066, 977212656, 975821248, 974391144, 972922640, 971416033, 969871614,
  968289676, 966670506, 965014391, 963321616, 961592462, 959827209, 958026134, 956189514, 954317622, 952410729,
  950469104, 948493014, 946482725, 944438500, 942360600, 940249283, 938104807, 935927427, 933717396, 931474965,
  929200383, 926893898, 924555755, 922186198, 919785468, 917353805, 914891447, 912398630, 909875589, 907322555,
  904739760, 902127433, 899485800, 896815087, 894115519, 891387316, 888630699, 885845887, 883033096, 880192542,
  877324439, 874428998, 871506429, 868556941, 865580742, 862578036, 859549028, 856493920, 853412913, 850306205,
  847173996, 844016480, 840833852, 837626306, 834394034, 831137225, 827856068, 824550751, 821221460, 817868378,
  814491689, 811091574, 807668214, 804221788, 800752472, 797260443, 793745876, 790208944, 786649819, 783068672,
  779465672, 775840987, 772194784, 768527229, 764838486, 761128718, 757398086, 753646751, 749874873, 746082609,
  742270116, 738437550, 734585065, 730712814, 726820950, 722909623, 718978984, 715029179, 711060358, 707072666,
  703066249, 699041250, 694997812, 690936078, 686856188, 682758281, 678642497, 674508972, 670357844, 666189247,
  662003316, 657800185, 653579985, 649342849, 645088905, 640818284, 636531114, 632227522, 627907635, 623571577,
  619219474, 614851448, 610467622, 606068118, 601653056, 597222556, 592776737, 588315716, 583839610, 579348537,
  574857464, 570366391, 565875318, 561384245, 556893172, 552402099, 547911026, 543419953, 538928880, 534437806,
  529946732, 525455658, 520964584, 516473510, 511982436, 507491362, 503000288, 498509214, 494018140, 489527066,
  485035992, 480544918, 476053844, 471562770, 467071696, 462580622, 458089548, 453598474, 449107400, 444616326,
  440125252, 435634178, 431143104, 426652030, 422160956, 417669882, 413178808, 408687734, 404196660, 399705586,
  395214512, 390723438, 386232364, 381741290, 377250216, 372759142, 368268068, 363776994, 359285920, 354794846,
  350303772, 345812698, 341321624, 336830550, 332339476, 327848402, 323357328, 318866254, 314375180, 309884106,
  305393032, 300901958, 296410884, 291919810, 287428736, 282937662, 278446588, 273955514, 269464440, 264973366,
  260482292, 255991218, 251500144, 247009070, 242517996, 238026922, 233535848, 229044774, 224553700, 220062626,
  215571552, 211080478, 206589404, 202098330, 197607256, 193116182, 188625108, 184134034, 179642960, 175151886,
  170660812, 166169738, 161678664, 157187590, 152696516, 148205442, 143714368, 139223294, 134732220, 130241146,
  125750072, 121258998, 116767924, 112276850, 107785776, 103294702, 98803628, 94312554, 89821480, 85330406,
  80839332, 76348258, 71857184, 67366110, 62875036, 58383962, 53892888, 49401814, 44910740, 40419666,
  35928592, 31437518, 26946444, 22455370, 17964296, 13473222, 8982148, 4491074, 0]

private def u130 : List Nat :=
[0, 176369603, 352019297, 526949073, 701158921, 874648833, 1047418802, 1219468822, 1390798889, 1561409000,
  1731299153, 1900469348, 2068919585, 2236649868, 2403660200, 2569950587, 2735521036, 2900371556, 3064502157, 3227912851,
  3390603651, 3552574572, 3713825629, 3874356841, 4034168226, 4193259805, 4351631600, 4509283634, 4666215931, 4822428518,
  4977921421, 5132694669, 5286748291, 5440082318, 5592696782, 5744591715, 5895767150, 6046223122, 6195959666, 6344976819,
  6493274617, 6640853098, 6787712300, 6933852261, 7079273021, 7223974618, 7367957093, 7511220485, 7653764834, 7795590180,
  7936696563, 8077084023, 8216752599, 8355702330, 8493933254, 8631445409, 8768238832, 8904313560, 9039669627, 9174307068,
  9308225915, 9441426201, 9573907955, 9705671205, 9836715978, 9967042299, 10096650190, 10225539671, 10353710759, 10481163470,
  10607897816, 10733913806, 10859211447, 10983790740, 11107651685, 11230794277, 11353218507, 11474924361, 11595911822, 11716180867,
  11835731469, 11954563594, 12072677203, 12190072252, 12306748690, 12422706459, 12537945494, 12652465722, 12766267064, 12879349432,
  12991712728, 13103356847, 13214281672, 13324487077, 13433972925, 13542739067, 13650785341, 13758111573, 13864717574, 13970603141,
  14075768053, 14180212071, 14283934975, 14386936564, 14489216653, 14590775073, 14691611672, 14791726313, 14891118880, 14989789268,
  15087737386, 15184963158, 15281466522, 15377247429, 15472305844, 15566641745, 15660255122, 15753145976, 15845314322, 15936760185,
  16027483600, 16117484614, 16206763284, 16295319677, 16383153868, 16470265942, 16556655993, 16642324124, 16727270443, 16811495069,
  16894998126, 16977779746, 17059840067, 17141179234, 17221797398, 17301694714, 17380871343, 17459327451, 17537063208, 17614078788,
  17690374370, 17765950135, 17840806272, 17914942984, 17988360473, 18061058945, 18133038605, 18204299659, 18274842313, 18344666773,
  18413773245, 18482161938, 18549833060, 18616786817, 18683023412, 18748543046, 18813345917, 18877432219, 18940802144, 19003455880,
  19065393609, 19126615509, 19187121754, 19246912512, 19305987945, 19364348209, 19421993454, 19478923826, 19535139464, 19590640500,
  19645427056, 19699499245, 19752857171, 19805500930, 19857430606, 19908646274, 19959147997, 20008935826, 20058009801, 20106369950,
  20154016287, 20200948813, 20247167516, 20292672371, 20337463334, 20381540348, 20424903338, 20467552213, 20509486864, 20550707164,
  20591212968, 20631004109, 20670080401, 20708441637, 20746087588, 20783018003, 20819232606, 20854731096, 20889513149, 20923578412,
  20956926505, 20989557021, 21021469521, 21052663538, 21083138571, 21112894086, 21141929514, 21170244249, 21197837647, 21224709022,
  21250857648, 21276282753, 21300983521, 21324959086, 21348208531, 21370730885, 21392525120, 21413590146, 21433924810, 21453527889,
  21472398088, 21490534032, 21507934261, 21524597225, 21540521272, 21555704641, 21570145451, 21583841685, 21596791173, 21608991571,
  21620440324, 21631139556, 21641091434, 21650298006, 21658761158, 21666482824, 21673464899, 21679709962, 21685219231, 21689994533,
  21694037657, 21697350355, 21699934342, 21701791295, 21702922855, 21703330624, 21703016121, 21701980875, 21700226376, 21697754076,
  21694565390, 21690661695, 21686044282, 21680714452, 21674673467, 21667922551, 21660462890, 21652295581, 21643421732, 21633842413,
  21623558653, 21612571442, 21600881731, 21588490430, 21575398410, 21561606447, 21547115331, 21531925811, 21516038594, 21499454346,
  21482173691, 21464197885, 21445528702, 21426166507, 21406111735, 21385364663, 21363925522, 21341794618, 21318972092, 21295458039,
  21271253240, 21246357690, 21220771337, 21194494081, 21167525774, 21139866218, 21111515165, 21082472449, 21052737718, 21022310570,
  20991190548, 20959377281, 20926870202, 20893668689, 20859772208, 20825180020, 20789891772, 20753906753, 20717224039, 20679842644,
  20641761519, 20602979550, 20563495717, 20523308769, 20482417387, 20440820180, 20398515684, 20355502534, 20311779114, 20267343729,
  20222194602, 20176330138, 20129748531, 20082447484, 20034425031, 19985679017, 19936207018, 19886006827, 19835075792, 19783411555,
  19731011201, 19677872003, 19623991032, 19569365223, 19513991410, 19457866267, 19400986296, 19343347880, 19284947250, 19225780476,
  19165843477, 19105131953, 19043641608, 18981367752, 18918305487, 18854449694, 18789795019, 18724335856, 18658066334, 18590980294,
  18523071275, 18454332485, 18384756866, 18314336861, 18243064497, 18170931346, 18097928478, 18024046414, 17949275065, 17873603662,
  17797020708, 17719513785, 17641069487, 17561673263, 17481309216, 17399959861, 17317605755, 17234225055, 17149792851, 17064279445,
  16978290390, 16891833610, 16804895725, 16717457750, 16629527627, 16541102476, 16452272992, 16362864874, 16272958408, 16182550583,
  16091638345, 16000218600, 15908288209, 15815843991, 15722882719, 15629395219, 15535384077, 15440845926, 15345777348, 15250174877,
  15154034992, 15057347932, 14960116269, 14862336321, 14764004363, 14665116587, 14565662671, 14465645174, 14365060132, 14263903489,
  14162171137, 14059858901, 13956962538, 13853477731, 13749393166, 13644711316, 13539427644, 13433537530, 13327036274, 13219919095,
  13112268899, 13004154064, 12895393251, 12785996073, 12675942251, 12565226285, 12453857962, 12341816194, 12229095187, 12115784059,
  12001781616, 11887081678, 11771677969, 11655564052, 11538733371, 11421179248, 11302911981, 11183907408, 11064158407, 10943657662,
  10822415727, 10700406923, 10577623459, 10454076044, 10329737740, 10204657740, 10078789185, 9952103820, 9824592639, 9696246364,
  9567055499, 9437031154, 9306142417, 9174379008, 9041730385, 8908185669, 8773756171, 8638407876, 8502128929, 8364907141,
  8226764254, 8087671118, 7947562350, 7806478498, 7664393090, 7521269010, 7377132119, 7231922256, 7085674845, 6938315490,
  6789865393, 6640295762, 6489585774, 6337719520, 6184672726, 6030419914, 5874942188, 5718215913, 5560216590, 5400920493,
  5240295313, 5078337012, 4914990260, 4750223229, 4584002359, 4416291917, 4247053708, 4076247953, 3903831096, 3729757712,
  3553978462, 3376451900, 3197106162, 3015879449, 2832704734, 2647508494, 2460210040, 2270720946, 2078942652, 1884769596,
  1688070684, 1488704952, 1286510296, 1081297132, 872842938, 660876054, 445064701, 224988414, 0]

private def c171_out : List Nat :=
[0, 147522744, 294443212, 440761406, 586477333, 731591007, 876102446, 1020011674, 1163318719, 1306023615,
  1448126400, 1589627117, 1730525813, 1870822540, 2010517352, 2149610310, 2288101476, 2425990918, 2563278706, 2699964914,
  2836049620, 2971532905, 3106414854, 3240695554, 3374375094, 3507453566, 3639931068, 3771807697, 3903083554, 4033758740,
  4163833359, 4293307518, 4422181324, 4550454887, 4678128317, 4805201728, 4931675232, 5057548945, 5182822982, 5307497460,
  5431572497, 5555048210, 5677924718, 5800202139, 5921880592, 6042960196, 6163441070, 6283323332, 6402607100, 6521292492,
  6639379625, 6756868616, 6873759579, 6990052630, 7105747881, 7220845443, 7335345427, 7449247942, 7562553094, 7675260988,
  7787371731, 7898885431, 8009802194, 8120122125, 8229845323, 8338971885, 8447501906, 8555435475, 8662772679, 8769513603,
  8875658328, 8981206931, 9086159483, 9190516053, 9294276702, 9397441488, 9500010464, 9601983677, 9703361168, 9804142973,
  9904329122, 10003919639, 10102914542, 10201313842, 10299117544, 10396325648, 10492938146, 10588955025, 10684376262, 10779201827,
  10873431681, 10967065779, 11060104066, 11152546478, 11244392943, 11335643378, 11426297692, 11516355784, 11605817542, 11694682845,
  11782951560, 11870623545, 11957698645, 12044176694, 12130057514, 12215340914, 12300026690, 12384114625, 12467604490, 12550496040,
  12632789016, 12714483145, 12795578138, 12876073691, 12955969482, 13035265174, 13113960411, 13192054820, 13269548009, 13346439566,
  13422729059, 13498416037, 13573500027, 13647980533, 13721857036, 13795128992, 13867795833, 13939856964, 14011311762, 14082159576,
  14152399725, 14222031496, 14291054143, 14359466886, 14427268908, 14494459353, 14561037323, 14627001877, 14692352029, 14757086741,
  14821204923, 14884705427, 14947587043, 15009848493, 15071488423, 15132505396, 15192897881, 15252664240, 15311802705, 15370314689,
  15428201589, 15485464782, 15542105987, 15598127073, 15653529345, 15708314090, 15762482553, 15816035985, 15868975619, 15921302670,
  15973018334, 16024123763, 16074620118, 16124508541, 16173790155, 16222466066, 16270537335, 16318004977, 16364870043, 16411133620,
  16456796667, 16501860098, 16546324918, 16590192087, 16633462572, 16676137464, 16718217636, 16759703915, 16800597138, 16840898181,
  16880607842, 16919726901, 16958256119, 16996196238, 17033547981, 17070312082, 17106489255, 17142080165, 17177085458, 17211505790,
  17245341799, 17278594165, 17311263485, 17343350243, 17374854965, 17405778158, 17436120856, 17465883068, 17495065272, 17523667926,
  17551691467, 17579136312, 17606002857, 17632291477, 17658002525, 17683136300, 17707693113, 17731673254, 17755076990, 17777904569,
  17800156214, 17821832092, 17842932382, 17863457242, 17883406806, 17902781185, 17921580430, 17939804607, 17957453756, 17974527896,
  17991027019, 18006951095, 18022300068, 18037073857, 18051272316, 18064895314, 18077942694, 18090414273, 18102309841, 18113629162,
  18124372487, 18134540463, 18144132675, 18153148766, 18161588261, 18169450658, 18176735513, 18183442262, 18189570311, 18195119590,
  18200089437, 18204479159, 18208288029, 18211515288, 18214160142, 18216221763, 18217699388, 18218592116, 18218899012, 18218619101,
  18217751477, 18216295088, 18214248844, 18211611723, 18208382551, 18204560449, 18200144269, 18195132705, 18189524404, 18183317969,
  18176511954, 18169104988, 18161095525, 18152481969, 18143262671, 18133435929, 18123000116, 18111953416, 18100293954, 18088019795,
  18075129142, 18061620038, 18047490155, 18032737415, 18017359598, 18001354280, 17984719202, 17967451766, 17949549596, 17931009895,
  17911830007, 17892007121, 17871538323, 17850420620, 17828650897, 17806225906, 17783142309, 17759396648, 17734985341, 17709904690,
  17684150828, 17657719886, 17630607695, 17602809924, 17574322070, 17545139447, 17515257173, 17484670161, 17453373099, 17421360439,
  17388626377, 17355164899, 17320969606, 17286033774, 17250350325, 17213911791, 17176710275, 17138737407, 17099984288, 17060441451,
  17020098716, 16978945133, 16936968865, 16894157029, 16850495507, 16805968664, 16760558994, 16714246593, 16667007511, 16619382360,
  16571369408, 16522966915, 16474234720, 16425200069, 16375768540, 16325938331, 16275703354, 16225066033, 16174024509, 16122576901,
  16070721310, 16018451427, 15965769704, 15912674181, 15859162875, 15805233785, 15750880366, 15696095988, 15640887693, 15585262608,
  15529200122, 15472693376, 15415758917, 15358389854, 15300588725, 15242377221, 15183719566, 15124608616, 15065046863, 15005041734,
  14944581024, 14883662303, 14822283103, 14760440946, 14698133312, 14635362755, 14572126727, 14508417474, 14444232340, 14379573913,
  14314439504, 14248837034, 14182753120, 14116168776, 14049091940, 13981519729, 13913542835, 13844986955, 13775932373, 13706376073,
  13636315000, 13565746055, 13494666097, 13423071941, 13350960358, 13278322169, 13205159959, 13131470356, 13057249939, 12982495237,
  12907202728, 12831362645, 12754977557, 12678043780, 12600557583, 12522515155, 12443906169, 12364733181, 12284992223, 12204679234,
  12123790102, 12042320648, 11960266623, 11877623707, 11794380581, 11710539713, 11626096560, 11541046498, 11455384822, 11369106745,
  11282295168, 11195018464, 11107095288, 11018535248, 10929318058, 10839438212, 10748905491, 10657698801, 10565812342, 10473335224,
  10380166248, 10286299226, 10191727875, 10096445750, 10000446288, 9903722803, 9806285586, 9708110466, 9609190312, 9509517800,
  9409103476, 9307921651, 9205964525, 9103242797, 8999729518, 8895473872, 8790428989, 8684566602, 8577877694, 8470352976,
  8361982940, 8252778683, 8142709281, 8031764439, 7919933602, 7807205875, 7693592555, 7579059613, 7463595175, 7347187037,
  7229856923, 7111575664, 6992277859, 6872004036, 6750727702, 6628411720, 6505081927, 6380678138, 6255235753, 6128680351,
  6001033104, 5872265193, 5742355763, 5611288873, 5479040215, 5345584276, 5210902120, 5074970072, 4937763589, 4799258901,
  4659423647, 4518253738, 4375693786, 4231711902, 4086274460, 3939345656, 3790887216, 3640859276, 3489218188, 3335918424,
  3180910533, 3024152942, 2865573647, 2705110692, 2542696869, 2378258452, 2211714515, 2042976357, 1871945091, 1698514766,
  1522553811, 1343920663, 1162452452, 977958570, 790215063, 598948123, 403822389, 204410233, 0]

private def c172_m0 : List Nat :=
[0, 145833148, 291072136, 435717004, 579767794, 723224555, 866087338, 1008356200, 1150031202, 1291112407,
  1431599884, 1571493705, 1710793945, 1849500683, 1987614001, 2125133984, 2262060721, 2398394303, 2534134824, 2669282382,
  2803837076, 2937799009, 3071168285, 3203945010, 3336129295, 3467721251, 3598720991, 3729128628, 3858944279, 3988168061,
  4116800092, 4244840493, 4372289384, 4499146887, 4625413125, 4751088222, 4876172302, 5000665489, 5124567908, 5247879683,
  5370600940, 5492731804, 5614272400, 5735222852, 5855583284, 5975353819, 6094534580, 6213125688, 6331127265, 6448539430,
  6565362302, 6681595998, 6797240633, 6912296321, 7026763174, 7140641302, 7253930814, 7366631815, 7478744411, 7590268712,
  7701204825, 7811552852, 7921312894, 8030485046, 8139069401, 8247066048, 8354475072, 8461296557, 8567530581, 8673177219,
  8778236540, 8882708609, 8986593486, 9089891225, 9192601875, 9294725479, 9396262076, 9497211697, 9597574368, 9697350109,
  9796538933, 9895140847, 9993155851, 10090583940, 10187425101, 10283679315, 10379346554, 10474426783, 10568919958, 10662826027,
  10756144929, 10848876594, 10941020944, 11032577890, 11123547334, 11213929169, 11303723276, 11392929527, 11481547784, 11569577897,
  11657019704, 11743873033, 11830137698, 11915813501, 12000900231, 12085397664, 12169305564, 12252623678, 12335351741, 12417489472,
  12499036575, 12579992738, 12660357633, 12740130915, 12819312221, 12897901170, 12975897364, 13053300383, 13130109789, 13206325124,
  13281945907, 13356971636, 13431401785, 13505235804, 13578473118, 13651113125, 13723155197, 13794598676, 13865442875, 13935687076,
  14005330528, 14074372446, 14142812007, 14210648350, 14277880573, 14344507732, 14410528836, 14475942845, 14540748665, 14604945147,
  14668531078, 14731505179, 14793866095, 14855612391, 14916742536, 14977254895, 15037147702, 15096422325, 15155080113, 15213122398,
  15270550494, 15327366054, 15383570882, 15439166220, 15494153295, 15548533289, 15602307393, 15655476779, 15708042603, 15760006001,
  15811368067, 15862129903, 15912292593, 15961857203, 16010824781, 16059196331, 16106972813, 16154155222, 16200744588, 16246741817,
  16292147768, 16336963392, 16381189595, 16424827291, 16467877516, 16510341092, 16552218794, 16593511407, 16634219756, 16674344588,
  16713886633, 16752846602, 16791225188, 16829023065, 16866240917, 16902879410, 16938939162, 16974420770, 17009324844, 17043651975,
  17077402796, 17110577858, 17143177599, 17175202500, 17206653024, 17237530157, 17267833867, 17297564588, 17326722734, 17355308700,
  17383322860, 17410765567, 17437637154, 17463937933, 17489668161, 17514828108, 17539418024, 17563438137, 17586888654, 17609769759,
  17632081579, 17653824255, 17674997907, 17695602631, 17715638500, 17735105528, 17754003743, 17772333150, 17790093731, 17807285442,
  17823908218, 17839961967, 17855446574, 17870361858, 17884707654, 17898483771, 17911689993, 17924326077, 17936391754, 17947887239,
  17958813143, 17969169019, 17978954478, 17988169015, 17996812098, 18004883253, 18012381887, 18019307376, 18025659619, 18031437925,
  18036641574, 18041269811, 18045321850, 18048796869, 18051694015, 18054012497, 18055751389, 18056909730, 18057486521, 18057480830,
  18056891581, 18055717659, 18053958019, 18051611463, 18048677088, 18045153723, 18041040039, 18036334663, 18031036176, 18025143112,
  18018654077, 18011567506, 18003881783, 17995595241, 17986706159, 17977212890, 17967113601, 17956406400, 17945089334, 17933160589,
  17920618191, 17907459797, 17893683315, 17879286509, 17864266942, 17848622340, 17832350092, 17815447810, 17797912685, 17779742049,
  17760933082, 17741482857, 17721388374, 17700646507, 17679254001, 17657207510, 17634503569, 17611138592, 17587108873, 17562410542,
  17537039726, 17510992254, 17484263792, 17456849837, 17428745704, 17399946512, 17370447178, 17340242393, 17309326615, 17277694047,
  17245338683, 17212254135, 17178433690, 17143870285, 17108556468, 17072484361, 17035645615, 16998031356, 16959632144, 16920437830,
  16880437501, 16839619360, 16797970570, 16755477068, 16712123280, 16667891772, 16622762727, 16576712304, 16530277516, 16483456659,
  16436248001, 16388649802, 16340721901, 16292491544, 16243864310, 16194838395, 16145407712, 16095574685, 16045337455, 15994694141,
  15943642844, 15892177256, 15840299828, 15788008599, 15735301588, 15682176792, 15628627667, 15574647583, 15520243582, 15465422791,
  15410164599, 15354462147, 15298331982, 15241767213, 15184770379, 15127363169, 15069509808, 15011203152, 14952445693, 14893244858,
  14833588442, 14773474015, 14712899109, 14651861246, 14590357906, 14528391644, 14465959910, 14403054951, 14339674111, 14275819978,
  14211489863, 14146691687, 14081412067, 14015632017, 13949359475, 13882591558, 13815418958, 13747667372, 13679417084, 13610665078,
  13541408299, 13471643648, 13401367984, 13330578122, 13259270833, 13187436938, 13115079022, 13042193713, 12968777590, 12894827182,
  12820338967, 12745303178, 12669722385, 12593592902, 12516910999, 12439672865, 12361868174, 12283499480, 12204562816, 12125054121,
  12044969283, 11964304123, 11883054392, 11801215770, 11718776938, 11635740364, 11552101505, 11467855737, 11382998355, 11297524572,
  11211517289, 11125044879, 11037925997, 10950170251, 10861757355, 10772681803, 10682953376, 10592550980, 10501468815, 10409795991,
  10317431309, 10224368581, 10130601524, 10036123693, 9940928525, 9845009335, 9748376412, 9651005586, 9552889726, 9454021508,
  9354411478, 9254033947, 9152881115, 9050963681, 8948254696, 8844803344, 8740562755, 8635504662, 8529620048, 8422899624,
  8315333882, 8206933919, 8097668811, 7987528263, 7876501720, 7764578288, 7651769262, 7538040614, 7423380471, 7307776627,
  7191250807, 7073773842, 6955280331, 6835810802, 6715338762, 6593827074, 6471301575, 6347702081, 6223063991, 6097312883,
  5970469931, 5842506314, 5713401178, 5583138582, 5451694218, 5319042573, 5185164711, 5050036957, 4913634769, 4775934375,
  4636903415, 4496537800, 4354782142, 4211604552, 4066971404, 3920846894, 3773192748, 3623969102, 3473132308, 3320636838,
  3166433241, 3010479944, 2852704943, 2693046282, 2531436753, 2367802630, 2202062987, 2034129123, 1863902151, 1691276120,
  1516119459, 1338290605, 1157626688, 973937100, 786997887, 596535241, 402213801, 203605939, 0]

private def c172_out : List Nat :=
[0, 145832882, 291071606, 435716210, 579766738, 723223238, 866085762, 1008354366, 1150029111, 1291110061,
  1431597285, 1571490854, 1710790843, 1849497331, 1987610401, 2125130138, 2262056630, 2398389968, 2534130247, 2669277564,
  2803832019, 2937793714, 3071162753, 3203939243, 3336123295, 3467715019, 3598714528, 3729121936, 3858937359, 3988160914,
  4116792720, 4244832897, 4372281566, 4499138849, 4625404868, 4751079747, 4876163610, 5000656582, 5124558787, 5247870351,
  5370591398, 5492722053, 5614262442, 5735212688, 5855572916, 5975343248, 6094523808, 6213114717, 6331116096, 6448528064,
  6565350741, 6681584243, 6797228686, 6912284183, 7026750847, 7140628788, 7253918114, 7366618930, 7478731343, 7590255463,
  7701191396, 7811539245, 7921299110, 8030471087, 8139055268, 8247051743, 8354460596, 8461281911, 8567515767, 8673162238,
  8778221394, 8882693300, 8986578015, 9089875593, 9192586084, 9294709531, 9396245972, 9497195439, 9597557957, 9697333547,
  9796522221, 9895123987, 9993138844, 10090566787, 10187407805, 10283661877, 10379328976, 10474409066, 10568902103, 10662808035,
  10756126802, 10848858334, 10941002552, 11032559368, 11123528683, 11213910391, 11303704373, 11392910500, 11481528634, 11569558626,
  11657000314, 11743853525, 11830118073, 11915793760, 12000880376, 12085377697, 12169285486, 12252603491, 12335331446, 12417469071,
  12499016069, 12579972129, 12660336922, 12740110104, 12819291311, 12897880163, 12975876261, 13053279186, 13130088499, 13206303742,
  13281924435, 13356950076, 13431380138, 13505214071, 13578451301, 13651091226, 13723133217, 13794576617, 13865420738, 13935664863,
  14005308240, 14074350084, 14142789572, 14210625844, 14277857998, 14344485089, 14410506126, 14475920069, 14540725825, 14604922244,
  14668508114, 14731482155, 14793843013, 14855589252, 14916719342, 14977231647, 15037124402, 15096398974, 15155056712, 15213098949,
  15270526998, 15327342513, 15383547296, 15439142592, 15494129625, 15548509579, 15602283644, 15655452993, 15708018781, 15759982144,
  15811344177, 15862105981, 15912268640, 15961833220, 16010800769, 16059172292, 16106948748, 16154131132, 16200720475, 16246717681,
  16292123611, 16336939215, 16381165399, 16424803078, 16467853287, 16510316848, 16552194536, 16593487137, 16634195474, 16674320296,
  16713862332, 16752822293, 16791200872, 16828998743, 16866216591, 16902855081, 16938914831, 16974396438, 17009300512, 17043627644,
  17077378467, 17110553532, 17143153277, 17175178184, 17206628714, 17237505855, 17267809573, 17297540304, 17326698461, 17355284439,
  17383298611, 17410741331, 17437612932, 17463913726, 17489643971, 17514803936, 17539393871, 17563414004, 17586864541, 17609745668,
  17632057511, 17653800211, 17674973887, 17695578636, 17715614532, 17735081588, 17753979832, 17772309269, 17790069880, 17807261623,
  17823884431, 17839938213, 17855422854, 17870338173, 17884684004, 17898460158, 17911666417, 17924302539, 17936368256, 17947863781,
  17958789726, 17969145643, 17978931144, 17988145725, 17996788852, 18004860052, 18012358732, 18019284268, 18025636558, 18031414913,
  18036618611, 18041246898, 18045298987, 18048774058, 18051671256, 18053989791, 18055728737, 18056887133, 18057463979, 18057458344,
  18056869152, 18055695288, 18053935706, 18051589210, 18048654896, 18045131592, 18041017970, 18036312657, 18031014233, 18025121233,
  18018632262, 18011545756, 18003860099, 17995573624, 17986684609, 17977191409, 17967092189, 17956385057, 17945068061, 17933139387,
  17920597060, 17907438739, 17893662330, 17879265598, 17864246105, 17848601578, 17832329406, 17815427200, 17797892152, 17779721594,
  17760912705, 17741462559, 17721368155, 17700626368, 17679233943, 17657187534, 17634483676, 17611118781, 17587089146, 17562390899,
  17537020168, 17510972781, 17484244405, 17456830537, 17428726491, 17399927387, 17370428141, 17340223444, 17309307755, 17277675277,
  17245320004, 17212235547, 17178415194, 17143851881, 17108538157, 17072466143, 17035627491, 16998013326, 16959614209, 16920419991,
  16880419758, 16839601713, 16797953020, 16755459616, 16712105926, 16667874517, 16622745571, 16576695248, 16530260560, 16483439803,
  16436231245, 16388633146, 16340705345, 16292475087, 16243847952, 16194822137, 16145391553, 16095558626, 16045321496, 15994678282,
  15943627085, 15892161596, 15840284267, 15787993138, 15735286226, 15682161530, 15628612505, 15574632520, 15520228619, 15465407928,
  15410149835, 15354447482, 15298317417, 15241752747, 15184756012, 15127348902, 15069495641, 15011189085, 14952431726, 14893230991,
  14833574675, 14773460348, 14712885542, 14651847779, 14590344539, 14528378376, 14465946742, 14403041883, 14339661143, 14275807110,
  14211477095, 14146679019, 14081399499, 14015619549, 13949347107, 13882579290, 13815406790, 13747655304, 13679405116, 13610653210,
  13541396530, 13471631979, 13401356415, 13330566653, 13259259464, 13187425669, 13115067852, 13042182642, 12968766619, 12894816311,
  12820328195, 12745292506, 12669711812, 12593582428, 12516900625, 12439662591, 12361857999, 12283489405, 12204552841, 12125044246,
  12044959508, 11964294447, 11883044816, 11801206294, 11718767561, 11635731086, 11552092326, 11467846658, 11382989376, 11297515693,
  11211508510, 11125036200, 11037917418, 10950161772, 10861748976, 10772673524, 10682945197, 10592542901, 10501460836, 10409788112,
  10317423530, 10224360902, 10130593945, 10036116214, 9940921146, 9845002055, 9748369232, 9650998505, 9552882745, 9454014627,
  9354404697, 9254027266, 9152874534, 9050957199, 8948248314, 8844797062, 8740556572, 8635498579, 8529614065, 8422893741,
  8315328099, 8206928236, 8097663227, 7987522778, 7876496335, 7764573002, 7651764076, 7538035527, 7423375483, 7307771739,
  7191246019, 7073769154, 6955275743, 6835806314, 6715334374, 6593822786, 6471297387, 6347697992, 6223060001, 6097308992,
  5970466139, 5842502622, 5713397586, 5583135090, 5451690826, 5319039281, 5185161519, 5050033865, 4913631776, 4775931482,
  4636900622, 4496535107, 4354779549, 4211602058, 4066969010, 3920844599, 3773190553, 3623967007, 3473130313, 3320634943,
  3166431445, 3010478247, 2852703346, 2693044784, 2531435355, 2367801331, 2202061788, 2034128023, 1863901151, 1691275220,
  1516118659, 1338289905, 1157626088, 973936600, 786997487, 596534941, 402213601, 203605839, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 488 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 358 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 90216150 90915500 1000000 tailC_130_1024 358 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 223803714435 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    223803714435 * 699350 ^ 80 ≤ 1 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 488, (runPrimalTours 488 130 1024 80 (gsInitList180 488)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 488) (b := 130) (epsP := 1024) (s_sub_b := 358) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 90216150) (bp := 90915500) (p := 699350) (q := 1000000)
    (D := 1000000000) (A := 223803714435) (B := 1) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c171_all : runPrimalTours 488 171 44000 6 u130 = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 317) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 488 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 316) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 488 172 44000 7 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 316) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 488 172 44000 21 c171_out = c172_out := by
  have ha0 : runPrimalTours 488 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 488 172 44000 21 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 488 172 44000 t c171_out) (show (21 : Nat) = 14 + 7 from rfl)).trans
      ((runPrimalTours_add 488 172 44000 14 7 c171_out).trans
        ((congrArg (runPrimalTours 488 172 44000 7) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 488 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 488 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 145832879 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 488 W14_D_FIN W14_EPS_172 (runCone 488 w14OuterCone c172_out) = 145832879 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 145832879 D24 (771817 * 771817) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 488 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 488 488 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 488 488 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 488, (gsSchedUQ24_180 488 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 488 w14OuterStages = (runPrimalTours 488 172 W14_EPS_172 21 (runPrimalTours 488 171 W14_EPS_172 6 (runPrimalTours 488 130 W14_EPS_PRE 80 (gsInitList180 488)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 488 w14OuterStages = (runPrimalTours 488 172 44000 21 (runPrimalTours 488 171 44000 6 (runPrimalTours 488 130 1024 80 (gsInitList180 488)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 488, (runPrimalTours 488 171 44000 6 (runPrimalTours 488 130 1024 80 (gsInitList180 488))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 21 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 488 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 488) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 488) (le_refl 488)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 488) (le_refl 488)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 145832879 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 488 W14_D_FIN W14_EPS_172
            (runCone 488 w14OuterCone (gsSchedUQ24_180 488 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 488 W14_D_FIN W14_EPS_172 (runCone 488 w14OuterCone c172_out) := hmono_n
      _ = 145832879 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((145832879 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((771817 * 771817 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
