import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 368` Hermite Multiplier (`gamma = 27428182 / 1000000 = 27.428182`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x14` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `111117825` (`gamma_exact = 27.428133 <= 27.428182`).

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
def W14_GAMMA_NUM : Nat := 27428182
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 14 W14_EPS_172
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
[0, 927000896, 1848950016, 2765847360, 3677692928, 4584486720, 5486228736, 6382918976, 7274557440, 8161144128,
  9042679040, 9919162176, 10790593536, 11656973120, 12518300928, 13374576960, 14225801216, 15071973696, 15913094400, 16749163328,
  17580180480, 18406145856, 19227059456, 20042921280, 20853731328, 21659489600, 22460196096, 23255850816, 24046453760, 24832004928,
  25612504320, 26387951936, 27158347776, 27923691840, 28683984128, 29439224640, 30189413376, 30934550336, 31674635520, 32409668928,
  33139650560, 33864580416, 34584458496, 35299284800, 36009059328, 36713782080, 37413453056, 38108072256, 38797639680, 39482155328,
  40161619200, 40836031296, 41505391616, 42169700160, 42828956928, 43483161920, 44132315136, 44776416576, 45415466240, 46049464128,
  46678410240, 47302304576, 47921147136, 48534937920, 49143676928, 49747364160, 50345999616, 50939583296, 51528115200, 52111595328,
  52690023680, 53263400256, 53831725056, 54394998080, 54953219328, 55506388800, 56054506496, 56597572416, 57135586560, 57668548928,
  58196459520, 58719318336, 59237125376, 59749880640, 60257584128, 60760235840, 61257835776, 61750383936, 62237880320, 62720324928,
  63197717760, 63670058816, 64137348096, 64599585600, 65056771328, 65508905280, 65955987456, 66398017856, 66834996480, 67266923328,
  67693798400, 68115621696, 68532393216, 68944112960, 69350780928, 69752397120, 70148961536, 70540474176, 70926935040, 71308344128,
  71684701440, 72056006976, 72422260736, 72783462720, 73139612928, 73490711360, 73836758016, 74177752896, 74513696000, 74844587328,
  75170426880, 75491214656, 75806950656, 76117634880, 76423267328, 76723848000, 77019376896, 77309854016, 77595279360, 77875652928,
  78150974720, 78421244736, 78686462976, 78946629440, 79201744128, 79451807040, 79696818176, 79936777536, 80171685120, 80401540928,
  80626344960, 80846097216, 81060797696, 81270446400, 81475043328, 81674588480, 81869081856, 82058523456, 82242913280, 82422251328,
  82596537600, 82765772096, 82929954816, 83089085760, 83243164928, 83392192320, 83536167936, 83675091776, 83808963840, 83937784128,
  84061552640, 84180269376, 84293934336, 84402547520, 84506108928, 84604618560, 84698076416, 84786482496, 84869836800, 84948139328,
  85021390080, 85089589056, 85152736256, 85210831680, 85263875328, 85311867200, 85354807296, 85392695616, 85425532160, 85453316928,
  85476049920, 85493731136, 85506360576, 85513938240, 85516464128, 85513938240, 85506360576, 85493731136, 85476049920, 85453316928,
  85425532160, 85392695616, 85354807296, 85311867200, 85263875328, 85210831680, 85152736256, 85089589056, 85021390080, 84948139328,
  84869836800, 84786482496, 84698076416, 84604618560, 84506108928, 84402547520, 84293934336, 84180269376, 84061552640, 83937784128,
  83808963840, 83675091776, 83536167936, 83392192320, 83243164928, 83089085760, 82929954816, 82765772096, 82596537600, 82422251328,
  82242913280, 82058523456, 81869081856, 81674588480, 81475043328, 81270446400, 81060797696, 80846097216, 80626344960, 80401540928,
  80171685120, 79936777536, 79696818176, 79451807040, 79201744128, 78946629440, 78686462976, 78421244736, 78150974720, 77875652928,
  77595279360, 77309854016, 77019376896, 76723848000, 76423267328, 76117634880, 75806950656, 75491214656, 75170426880, 74844587328,
  74513696000, 74177752896, 73836758016, 73490711360, 73139612928, 72783462720, 72422260736, 72056006976, 71684701440, 71308344128,
  70926935040, 70540474176, 70148961536, 69752397120, 69350780928, 68944112960, 68532393216, 68115621696, 67693798400, 67266923328,
  66834996480, 66398017856, 65955987456, 65508905280, 65056771328, 64599585600, 64137348096, 63670058816, 63197717760, 62720324928,
  62237880320, 61750383936, 61257835776, 60760235840, 60257584128, 59749880640, 59237125376, 58719318336, 58196459520, 57668548928,
  57135586560, 56597572416, 56054506496, 55506388800, 54953219328, 54394998080, 53831725056, 53263400256, 52690023680, 52111595328,
  51528115200, 50939583296, 50345999616, 49747364160, 49143676928, 48534937920, 47921147136, 47302304576, 46678410240, 46049464128,
  45415466240, 44776416576, 44132315136, 43483161920, 42828956928, 42169700160, 41505391616, 40836031296, 40161619200, 39482155328,
  38797639680, 38108072256, 37413453056, 36713782080, 36009059328, 35299284800, 34584458496, 33864580416, 33139650560, 32409668928,
  31674635520, 30934550336, 30189413376, 29439224640, 28683984128, 27923691840, 27158347776, 26387951936, 25612504320, 24832004928,
  24046453760, 23255850816, 22460196096, 21659489600, 20853731328, 20042921280, 19227059456, 18406145856, 17580180480, 16749163328,
  15913094400, 15071973696, 14225801216, 13374576960, 12518300928, 11656973120, 10790593536, 9919162176, 9042679040, 8161144128,
  7274557440, 6382918976, 5486228736, 4584486720, 3677692928, 2765847360, 1848950016, 927000896, 0]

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
[0, 133553959, 266385574, 398494912, 529882048, 660547067, 790490063, 919711138, 1048210402, 1175987973,
  1303043975, 1429378540, 1554991806, 1679883918, 1804055026, 1927505287, 2050234861, 2172243914, 2293532616, 2414101141,
  2533949667, 2653078376, 2771487458, 2889177114, 3006147548, 3122398964, 3237931569, 3352745567, 3466841166, 3580218571,
  3692877987, 3804819624, 3916043690, 4026550391, 4136339931, 4245412510, 4353768326, 4461407573, 4568330443, 4674537123,
  4780027797, 4884802642, 4988861832, 5092205534, 5194833911, 5296747120, 5397945310, 5498428627, 5598197210, 5697251190,
  5795590690, 5893215823, 5990126694, 6086323397, 6181806018, 6276574631, 6370629298, 6463970072, 6556596992, 6648510086,
  6739709368, 6830194839, 6919966487, 7009024286, 7097368194, 7184998152, 7271914087, 7358115907, 7443603503, 7528376748,
  7612435496, 7695779581, 7778408818, 7860322999, 7941521895, 8022005254, 8101772801, 8180824236, 8259159233, 8336777440,
  8413678478, 8489861938, 8565327383, 8640074344, 8714102322, 8787410782, 8859999155, 8931866835, 9003013177, 9073437497,
  9143139067, 9212117117, 9280370829, 9347899338, 9414701728, 9480777027, 9546124206, 9610742177, 9674629786, 9737785810,
  9800208953, 9861897841, 9922851015, 9983066923, 10042543915, 10101280229, 10159273984, 10216523162, 10273025595, 10328778938,
  10383780636, 10438032812, 10491537634, 10544297151, 10596313248, 10647587858, 10698122877, 10747920884, 10796983098, 10845311344,
  10892907413, 10939773056, 10985909988, 11031319886, 11076004390, 11119965103, 11163203545, 11205721244, 11247519690, 11288600335,
  11328964594, 11368613844, 11407549376, 11445772490, 11483284449, 11520086478, 11556179762, 11591565398, 11626244494, 11660218119,
  11693487303, 11726053036, 11757916269, 11789077913, 11819538837, 11849299819, 11878361648, 11906725072, 11934390800, 11961359496,
  11987631785, 12013208924, 12038092686, 12062283435, 12085781608, 12108587480, 12130701284, 12152123325, 12172853744, 12192892636,
  12212240781, 12230898175, 12248864766, 12266140454, 12282725091, 12298618479, 12313820371, 12328330599, 12342148813, 12355274610,
  12367707533, 12379447210, 12390493075, 12400844507, 12410500970, 12419461727, 12427726424, 12435294349, 12442164579, 12448336129,
  12453807949, 12458578925, 12462648036, 12466014033, 12468675595, 12470631332, 12471879781, 12472419576, 12472249101, 12471366660,
  12469770477, 12467458958, 12464430295, 12460682193, 12456212684, 12451019614, 12445100559, 12438453313, 12431075223, 12422963930,
  12414116521, 12404530268, 12394202242, 12383129377, 12371308509, 12358736310, 12345409283, 12331323812, 12316476127, 12300862298,
  12284478243, 12267319664, 12249382263, 12230661352, 12211152032, 12190849184, 12169747454, 12147841235, 12125124658, 12101591563,
  12077235488, 12052049642, 12026026967, 11999159907, 11971440487, 11942860280, 11913410357, 11883081237, 11851862832, 11819744374,
  11786714365, 11752760387, 11717869033, 11682025754, 11645214652, 11607418241, 11568617080, 11528789325, 11487910065, 11445949604,
  11403513494, 11360609658, 11317224717, 11273339687, 11228962509, 11184090302, 11138813762, 11092958588, 11046605067, 10999750186,
  10952390893, 10904524093, 10856146647, 10807255373, 10757847046, 10707912490, 10657454293, 10606469087, 10554953454, 10502903927,
  10450316987, 10397182871, 10343504152, 10289277149, 10234498136, 10179163305, 10123262333, 10066797781, 10009765683, 9952161985,
  9893982578, 9835223287, 9775879868, 9715948006, 9655416386, 9594287481, 9532556753, 9470219583, 9407271271, 9343707036,
  9279609784, 9215047893, 9149840025, 9083995792, 9017494915, 8950331894, 8882516515, 8814027691, 8744859629, 8675101445,
  8604651947, 8533504954, 8461654190, 8389093217, 8315815480, 8241814302, 8167099980, 8091648351, 8015452294, 7938504493,
  7860815503, 7782359643, 7703129124, 7623134654, 7542349295, 7460822240, 7378506630, 7295374209, 7211415972, 7126622641,
  7040984720, 6954513319, 6867177527, 6778967062, 6689871384, 6599879612, 6509003058, 6417207708, 6324481705, 6230812861,
  6136222918, 6040682726, 5944126902, 5846595994, 5748063530, 5648492395, 5547908448, 5446251529, 5343557062, 5239750652,
  5134853500, 5028836814, 4921679771, 4813366461, 4703872611, 4593172744, 4481247963, 4368074633, 4253628254, 4137885102,
  4020812866, 3902407510, 3782613703, 3661399616, 3538731691, 3414574194, 3288888930, 3161636119, 3032772207, 2902251767,
  2770025461, 2636051843, 2500259049, 2362585281, 2222963510, 2081320215, 1937574705, 1791638556, 1643413206, 1492793095,
  1339647128, 1183834340, 1025192629, 863532409, 698631159, 530217219, 357958811, 181435468, 0]

private def eVec130 : List Nat :=
[0, 14502958, 28907527, 43213207, 57419512, 71525969, 85532120, 99437517, 113241727, 126944329,
  140544914, 154043086, 167438462, 180730668, 193919345, 207004143, 219984726, 232860768, 245631954, 258297981,
  270858555, 283313395, 295662228, 307904795, 320040844, 332070135, 343992437, 355807529, 367515200, 379115250,
  390607485, 401991723, 413267791, 424435525, 435494769, 446445376, 457287208, 468020136, 478644039, 489158803,
  499564326, 509860510, 520047266, 530124514, 540092181, 549950202, 559698519, 569337080, 578865844, 588284774,
  597593841, 606793023, 615882304, 624861677, 633731139, 642490695, 651140356, 659680140, 668110069, 676430175,
  684640493, 692741065, 700731938, 708613165, 716384807, 724046927, 731599595, 739042888, 746376886, 753601675,
  760717347, 767723997, 774621728, 781410644, 788090858, 794662484, 801125644, 807480461, 813727067, 819865593,
  825896180, 831818968, 837634105, 843341742, 848942032, 854435136, 859821216, 865100439, 870272974, 875338995,
  880298682, 885152213, 889899776, 894541557, 899077747, 903508543, 907834143, 912054746, 916170558, 920181787,
  924088643, 927891338, 931590091, 935185119, 938676645, 942064894, 945350092, 948532471, 951612261, 954589699,
  957465022, 960239015, 962912458, 965486124, 967960781, 970337190, 972616108, 974798283, 976884461, 978875380,
  980771772, 982574364, 984283879, 985901032, 987426533, 988861088, 990205396, 991460151, 992626043, 993703755,
  994693964, 995597345, 996414565, 997146287, 997793169, 998355863, 998835016, 999231272, 999545268, 999777637,
  999929007, 1000000000, 999991236, 999903327, 999736882, 999492507, 999170799, 998772354, 998297762, 997747610,
  997122477, 996422941, 995649575, 994802946, 993883617, 992892148, 991829095, 990695007, 989490431, 988215909,
  986871979, 985459175, 983978028, 982429062, 980812799, 979129757, 977380451, 975565388, 973685076, 971740016,
  969730706, 967657640, 965521309, 963322200, 961060796, 958737575, 956353013, 953907582, 951401750, 948835982,
  946210740, 943526479, 940783655, 937982718, 935124114, 932208288, 929235680, 926206726, 923121860, 919981512,
  916786109, 913536073, 910231827, 906873786, 903462364, 899997972, 896481018, 892911905, 889291035, 885618806,
  881895613, 878121849, 874297901, 870424157, 866500999, 862528808, 858507960, 854438830, 850321789, 846157205,
  841945446, 837686872, 833381845, 829030722, 824633857, 820191603, 815704308, 811172319, 806595979, 801975630,
  797311611, 792604257, 787853901, 783060875, 778225507, 773348122, 768429043, 763468592, 758467087, 753424842,
  748342173, 743219389, 738056799, 732854710, 727613425, 722333245, 717014471, 711657399, 706262323, 700829536,
  695396749, 689963962, 684531175, 679098388, 673665601, 668232814, 662800027, 657367240, 651934453, 646501666,
  641068879, 635636092, 630203305, 624770518, 619337731, 613904944, 608472157, 603039370, 597606583, 592173796,
  586741009, 581308222, 575875435, 570442648, 565009861, 559577074, 554144287, 548711500, 543278713, 537845926,
  532413139, 526980352, 521547565, 516114778, 510681991, 505249204, 499816417, 494383630, 488950843, 483518056,
  478085269, 472652482, 467219695, 461786908, 456354121, 450921334, 445488547, 440055760, 434622973, 429190186,
  423757399, 418324612, 412891825, 407459038, 402026251, 396593464, 391160677, 385727890, 380295103, 374862316,
  369429529, 363996742, 358563955, 353131168, 347698381, 342265594, 336832807, 331400020, 325967233, 320534446,
  315101659, 309668872, 304236085, 298803298, 293370511, 287937724, 282504937, 277072150, 271639363, 266206576,
  260773789, 255341002, 249908215, 244475428, 239042641, 233609854, 228177067, 222744280, 217311493, 211878706,
  206445919, 201013132, 195580345, 190147558, 184714771, 179281984, 173849197, 168416410, 162983623, 157550836,
  152118049, 146685262, 141252475, 135819688, 130386901, 124954114, 119521327, 114088540, 108655753, 103222966,
  97790179, 92357392, 86924605, 81491818, 76059031, 70626244, 65193456, 59760668, 54327880, 48895092,
  43462304, 38029516, 32596728, 27163940, 21731152, 16298364, 10865576, 5432788, 0]

private def u130 : List Nat :=
[0, 133553960, 266385575, 398494913, 529882049, 660547068, 790490064, 919711139, 1048210403, 1175987974,
  1303043976, 1429378541, 1554991807, 1679883919, 1804055027, 1927505288, 2050234862, 2172243915, 2293532617, 2414101142,
  2533949668, 2653078377, 2771487459, 2889177115, 3006147549, 3122398965, 3237931570, 3352745568, 3466841167, 3580218572,
  3692877988, 3804819625, 3916043691, 4026550392, 4136339932, 4245412511, 4353768327, 4461407574, 4568330444, 4674537124,
  4780027798, 4884802644, 4988861834, 5092205536, 5194833913, 5296747122, 5397945312, 5498428629, 5598197212, 5697251192,
  5795590692, 5893215825, 5990126696, 6086323399, 6181806020, 6276574633, 6370629300, 6463970074, 6556596994, 6648510088,
  6739709370, 6830194841, 6919966489, 7009024288, 7097368196, 7184998154, 7271914089, 7358115909, 7443603505, 7528376750,
  7612435498, 7695779583, 7778408820, 7860323001, 7941521897, 8022005256, 8101772803, 8180824238, 8259159235, 8336777442,
  8413678480, 8489861940, 8565327385, 8640074346, 8714102324, 8787410784, 8859999157, 8931866837, 9003013179, 9073437499,
  9143139069, 9212117119, 9280370831, 9347899340, 9414701730, 9480777029, 9546124208, 9610742179, 9674629788, 9737785812,
  9800208955, 9861897843, 9922851017, 9983066925, 10042543917, 10101280231, 10159273986, 10216523164, 10273025597, 10328778940,
  10383780638, 10438032814, 10491537636, 10544297153, 10596313250, 10647587860, 10698122879, 10747920886, 10796983100, 10845311346,
  10892907415, 10939773058, 10985909990, 11031319888, 11076004392, 11119965105, 11163203547, 11205721246, 11247519692, 11288600337,
  11328964596, 11368613846, 11407549378, 11445772492, 11483284451, 11520086480, 11556179764, 11591565400, 11626244496, 11660218121,
  11693487305, 11726053038, 11757916271, 11789077915, 11819538839, 11849299821, 11878361650, 11906725074, 11934390802, 11961359498,
  11987631787, 12013208926, 12038092688, 12062283437, 12085781610, 12108587482, 12130701286, 12152123327, 12172853746, 12192892638,
  12212240783, 12230898177, 12248864768, 12266140456, 12282725093, 12298618481, 12313820373, 12328330601, 12342148815, 12355274612,
  12367707535, 12379447212, 12390493077, 12400844509, 12410500972, 12419461729, 12427726426, 12435294351, 12442164581, 12448336131,
  12453807951, 12458578927, 12462648038, 12466014035, 12468675597, 12470631334, 12471879783, 12472419578, 12472249103, 12471366662,
  12469770479, 12467458960, 12464430297, 12460682195, 12456212686, 12451019616, 12445100561, 12438453315, 12431075225, 12422963932,
  12414116523, 12404530270, 12394202244, 12383129379, 12371308511, 12358736312, 12345409285, 12331323814, 12316476129, 12300862300,
  12284478245, 12267319666, 12249382265, 12230661354, 12211152034, 12190849186, 12169747456, 12147841237, 12125124660, 12101591565,
  12077235490, 12052049644, 12026026969, 11999159909, 11971440489, 11942860282, 11913410359, 11883081239, 11851862834, 11819744376,
  11786714367, 11752760389, 11717869035, 11682025756, 11645214654, 11607418243, 11568617082, 11528789327, 11487910067, 11445949606,
  11403513496, 11360609660, 11317224719, 11273339689, 11228962511, 11184090304, 11138813764, 11092958590, 11046605069, 10999750188,
  10952390895, 10904524095, 10856146649, 10807255375, 10757847048, 10707912492, 10657454295, 10606469089, 10554953456, 10502903929,
  10450316989, 10397182873, 10343504154, 10289277151, 10234498138, 10179163307, 10123262335, 10066797783, 10009765685, 9952161987,
  9893982580, 9835223289, 9775879870, 9715948008, 9655416388, 9594287483, 9532556754, 9470219584, 9407271272, 9343707037,
  9279609785, 9215047894, 9149840026, 9083995793, 9017494916, 8950331895, 8882516516, 8814027692, 8744859630, 8675101446,
  8604651948, 8533504955, 8461654191, 8389093218, 8315815481, 8241814303, 8167099981, 8091648352, 8015452295, 7938504494,
  7860815504, 7782359644, 7703129125, 7623134655, 7542349296, 7460822241, 7378506631, 7295374210, 7211415973, 7126622642,
  7040984721, 6954513320, 6867177528, 6778967063, 6689871385, 6599879613, 6509003059, 6417207709, 6324481706, 6230812862,
  6136222919, 6040682727, 5944126903, 5846595995, 5748063531, 5648492396, 5547908449, 5446251530, 5343557063, 5239750653,
  5134853501, 5028836815, 4921679772, 4813366462, 4703872612, 4593172745, 4481247964, 4368074634, 4253628255, 4137885103,
  4020812867, 3902407511, 3782613704, 3661399617, 3538731692, 3414574195, 3288888931, 3161636120, 3032772208, 2902251768,
  2770025462, 2636051844, 2500259050, 2362585282, 2222963511, 2081320216, 1937574706, 1791638557, 1643413207, 1492793096,
  1339647129, 1183834341, 1025192630, 863532410, 698631160, 530217220, 357958812, 181435469, 0]

private def c172_out : List Nat :=
[0, 111117830, 221640081, 331566204, 440895623, 549627737, 657761917, 765297506, 872233816, 978570130,
  1084305696, 1189439729, 1293971406, 1397899867, 1501224210, 1603943490, 1706056716, 1807562848, 1908460793, 2008749401,
  2108427460, 2207493690, 2305946737, 2403785164, 2501007442, 2597611935, 2693596878, 2788963638, 2883713565, 2977847990,
  3071368227, 3164275930, 3256572902, 3348260386, 3439339607, 3529811749, 3619678002, 3708939539, 3797597515, 3885653066,
  3973107287, 4059961279, 4146216126, 4231872894, 4316932631, 4401396341, 4485264985, 4568539557, 4651221087, 4733310481,
  4814808599, 4895716391, 4976034763, 5055764629, 5134907026, 5213462775, 5291432651, 5368817439, 5445617964, 5521834973,
  5597469196, 5672521345, 5746992112, 5820882170, 5894192205, 5966922882, 6039074819, 6110648614, 6181644876, 6252064195,
  6321907205, 6391174457, 6459866389, 6527983483, 6595526201, 6662495529, 6728891434, 6794714352, 6859964696, 6924642861,
  6988749220, 7052284127, 7115247915, 7177640896, 7239463327, 7300715479, 7361397601, 7421509921, 7481052645, 7540025958,
  7598429987, 7656264874, 7713530737, 7770227673, 7826355755, 7881914997, 7936905427, 7991327050, 8045179848, 8098463777,
  8151178771, 8203324739, 8254901566, 8305909071, 8356347089, 8406215429, 8455513875, 8504242184, 8552400087, 8599987799,
  8647005930, 8693454034, 8739331722, 8784638489, 8829373803, 8873537189, 8917128055, 8960145777, 9002590253, 9044460794,
  9085756678, 9126477151, 9166621427, 9206188684, 9245178068, 9283588789, 9321419921, 9358670503, 9395339535, 9431426086,
  9466929080, 9501847402, 9536180006, 9569925696, 9603083567, 9635652449, 9667631013, 9699017886, 9729811648, 9760010833,
  9789614048, 9818619728, 9847026257, 9874831968, 9902035139, 9928634124, 9954627090, 9980012144, 10004787334, 10028950845,
  10052500704, 10075434568, 10097750344, 10119445798, 10140518491, 10160966149, 10180786163, 10199976143, 10218533281, 10236454909,
  10253738205, 10270380245, 10286378027, 10301728426, 10316428187, 10330473963, 10343862290, 10356589581, 10368652131, 10380046069,
  10390767523, 10400812321, 10410176130, 10418854447, 10426842586, 10434135667, 10440728606, 10446616095, 10451792591, 10456252298,
  10459989210, 10462996938, 10465268770, 10466797642, 10467576103, 10467596274, 10466849807, 10465327827, 10463020895, 10459918862,
  10456010814, 10451284955, 10445728448, 10439327229, 10432065724, 10423926500, 10414889739, 10404931601, 10394589098, 10383860526,
  10372744153, 10361238239, 10349402623, 10337264551, 10324729601, 10311795971, 10298457573, 10284716831, 10270571886, 10256020857,
  10241061845, 10225688541, 10209903397, 10193704453, 10177089726, 10160057215, 10142600375, 10124712575, 10106400859, 10087672353,
  10068506445, 10048896278, 10028858398, 10008385914, 9987481364, 9966166439, 9944405363, 9922190992, 9899525818, 9876417268,
  9852853137, 9828830995, 9804348374, 9779402796, 9753991741, 9728117763, 9701778314, 9674965640, 9647677085, 9619915237,
  9591677407, 9562971516, 9533784181, 9504096416, 9473916159, 9443240527, 9412160212, 9380500911, 9348342908, 9315683187,
  9282518693, 9248846327, 9214662948, 9179965371, 9144750367, 9109008757, 9072743126, 9035950101, 8998626263, 8960768140,
  8922372209, 8883428705, 8843940196, 8803902997, 8763313379, 8722167530, 8680455123, 8638178714, 8595334335, 8551917925,
  8507925372, 8463352496, 8418195050, 8372448713, 8326102165, 8279157876, 8231611302, 8183457819, 8134692722, 8085311224,
  8035396226, 7985016101, 7933989504, 7882326043, 7830005432, 7777022165, 7723386023, 7669075912, 7614086032, 7558505493,
  7502233096, 7445262653, 7387587881, 7329202335, 7270099452, 7210272546, 7149731908, 7088453366, 7026429791, 6963653858,
  6900136113, 6835850867, 6770790320, 6704965170, 6638348470, 6570989403, 6502841098, 6433875290, 6364082961, 6293454822,
  6221981365, 6149673687, 6076500863, 6002452600, 5927518342, 5851687194, 5774970453, 5697334089, 5618766230, 5539254671,
  5458821136, 5377436456, 5295035230, 5211657986, 5127278231, 5041858828, 4955425614, 4867918404, 4779372598, 4689713775,
  4598963107, 4507091775, 4414078924, 4319908613, 4224556534, 4127997174, 4030211597, 3931176128, 3830866224, 3729258115,
  3626319440, 3522046110, 3416382737, 3309297431, 3200756568, 3090724342, 2979162481, 2866031120, 2751286611, 2634883426,
  2516772113, 2396911101, 2275228385, 2151662008, 2026144764, 1898602925, 1768955567, 1637113988, 1502979301, 1366445555,
  1227381179, 1085644610, 941072978, 793475675, 642628747, 488258386, 330029231, 167513654, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 368 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 238 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 68061303 68588910 1000000 tailC_130_1024 238 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 137234404877 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    137234404877 * 527607 ^ 40 ≤ 2 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 368, (runPrimalTours 368 130 1024 40 (gsInitList180 368)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 368) (b := 130) (epsP := 1024) (s_sub_b := 238) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 68061303) (bp := 68588910) (p := 527607) (q := 1000000)
    (D := 1000000000) (A := 137234404877) (B := 2) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 368 172 44000 14 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 196) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 368 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 368 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 111117825 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 368 W14_D_FIN W14_EPS_172 (runCone 368 w14OuterCone c172_out) = 111117825 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 111117825 D24 (27428182 * 27428182) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 368 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 368 368 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 368 368 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 368, (gsSchedUQ24_180 368 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 368 w14OuterStages = (runPrimalTours 368 172 W14_EPS_172 14 (runPrimalTours 368 130 W14_EPS_PRE 40 (gsInitList180 368))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 368 w14OuterStages = (runPrimalTours 368 172 44000 14 (runPrimalTours 368 130 1024 40 (gsInitList180 368))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 14 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 368 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 368) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 368) (le_refl 368)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 368) (le_refl 368)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 111117825 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 368 W14_D_FIN W14_EPS_172
            (runCone 368 w14OuterCone (gsSchedUQ24_180 368 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 368 W14_D_FIN W14_EPS_172 (runCone 368 w14OuterCone c172_out) := hmono_n
      _ = 111117825 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((111117825 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((27428182 * 27428182 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
