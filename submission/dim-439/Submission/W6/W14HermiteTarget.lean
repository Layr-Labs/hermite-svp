import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 439` Hermite Multiplier (`gamma = 503687 / 10000 = 50.368700`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x22` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `131511804` (`gamma_exact = 50.368057 <= 50.368700`).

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
def W14_GAMMA_NUM : Nat := 503687
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 22 W14_EPS_172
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
[0, 1106338944, 2207626112, 3303861504, 4395045120, 5481176960, 6562257024, 7638285312, 8709261824, 9775186560,
  10836059520, 11891880704, 12942650112, 13988367744, 15029033600, 16064647680, 17095209984, 18120720512, 19141179264, 20156586240,
  21166941440, 22172244864, 23172496512, 24167696384, 25157844480, 26142940800, 27122985344, 28097978112, 29067919104, 30032808320,
  30992645760, 31947431424, 32897165312, 33841847424, 34781477760, 35716056320, 36645583104, 37570058112, 38489481344, 39403852800,
  40313172480, 41217440384, 42116656512, 43010820864, 43899933440, 44783994240, 45663003264, 46536960512, 47405865984, 48269719680,
  49128521600, 49982271744, 50830970112, 51674616704, 52513211520, 53346754560, 54175245824, 54998685312, 55817073024, 56630408960,
  57438693120, 58241925504, 59040106112, 59833234944, 60621312000, 61404337280, 62182310784, 62955232512, 63723102464, 64485920640,
  65243687040, 65996401664, 66744064512, 67486675584, 68224234880, 68956742400, 69684198144, 70406602112, 71123954304, 71836254720,
  72543503360, 73245700224, 73942845312, 74634938624, 75321980160, 76003969920, 76680907904, 77352794112, 78019628544, 78681411200,
  79338142080, 79989821184, 80636448512, 81278024064, 81914547840, 82546019840, 83172440064, 83793808512, 84410125184, 85021390080,
  85627603200, 86228764544, 86824874112, 87415931904, 88001937920, 88582892160, 89158794624, 89729645312, 90295444224, 90856191360,
  91411886720, 91962530304, 92508122112, 93048662144, 93584150400, 94114586880, 94639971584, 95160304512, 95675585664, 96185815040,
  96690992640, 97191118464, 97686192512, 98176214784, 98661185280, 99141104000, 99615970944, 100085786112, 100550549504, 101010261120,
  101464920960, 101914529024, 102359085312, 102798589824, 103233042560, 103662443520, 104086792704, 104506090112, 104920335744, 105329529600,
  105733671680, 106132761984, 106526800512, 106915787264, 107299722240, 107678605440, 108052436864, 108421216512, 108784944384, 109143620480,
  109497244800, 109845817344, 110189338112, 110527807104, 110861224320, 111189589760, 111512903424, 111831165312, 112144375424, 112452533760,
  112755640320, 113053695104, 113346698112, 113634649344, 113917548800, 114195396480, 114468192384, 114735936512, 114998628864, 115256269440,
  115508858240, 115756395264, 115998880512, 116236313984, 116468695680, 116696025600, 116918303744, 117135530112, 117347704704, 117554827520,
  117756898560, 117953917824, 118145885312, 118332801024, 118514664960, 118691477120, 118863237504, 119029946112, 119191602944, 119348208000,
  119499761280, 119646262784, 119787712512, 119924110464, 120055456640, 120181751040, 120302993664, 120419184512, 120530323584, 120636410880,
  120737446400, 120833430144, 120924362112, 121010242304, 121091070720, 121166847360, 121237572224, 121303245312, 121363866624, 121419436160,
  121469953920, 121515419904, 121555834112, 121591196544, 121621507200, 121646766080, 121666973184, 121682128512, 121692232064, 121697283840,
  121697283840, 121692232064, 121682128512, 121666973184, 121646766080, 121621507200, 121591196544, 121555834112, 121515419904, 121469953920,
  121419436160, 121363866624, 121303245312, 121237572224, 121166847360, 121091070720, 121010242304, 120924362112, 120833430144, 120737446400,
  120636410880, 120530323584, 120419184512, 120302993664, 120181751040, 120055456640, 119924110464, 119787712512, 119646262784, 119499761280,
  119348208000, 119191602944, 119029946112, 118863237504, 118691477120, 118514664960, 118332801024, 118145885312, 117953917824, 117756898560,
  117554827520, 117347704704, 117135530112, 116918303744, 116696025600, 116468695680, 116236313984, 115998880512, 115756395264, 115508858240,
  115256269440, 114998628864, 114735936512, 114468192384, 114195396480, 113917548800, 113634649344, 113346698112, 113053695104, 112755640320,
  112452533760, 112144375424, 111831165312, 111512903424, 111189589760, 110861224320, 110527807104, 110189338112, 109845817344, 109497244800,
  109143620480, 108784944384, 108421216512, 108052436864, 107678605440, 107299722240, 106915787264, 106526800512, 106132761984, 105733671680,
  105329529600, 104920335744, 104506090112, 104086792704, 103662443520, 103233042560, 102798589824, 102359085312, 101914529024, 101464920960,
  101010261120, 100550549504, 100085786112, 99615970944, 99141104000, 98661185280, 98176214784, 97686192512, 97191118464, 96690992640,
  96185815040, 95675585664, 95160304512, 94639971584, 94114586880, 93584150400, 93048662144, 92508122112, 91962530304, 91411886720,
  90856191360, 90295444224, 89729645312, 89158794624, 88582892160, 88001937920, 87415931904, 86824874112, 86228764544, 85627603200,
  85021390080, 84410125184, 83793808512, 83172440064, 82546019840, 81914547840, 81278024064, 80636448512, 79989821184, 79338142080,
  78681411200, 78019628544, 77352794112, 76680907904, 76003969920, 75321980160, 74634938624, 73942845312, 73245700224, 72543503360,
  71836254720, 71123954304, 70406602112, 69684198144, 68956742400, 68224234880, 67486675584, 66744064512, 65996401664, 65243687040,
  64485920640, 63723102464, 62955232512, 62182310784, 61404337280, 60621312000, 59833234944, 59040106112, 58241925504, 57438693120,
  56630408960, 55817073024, 54998685312, 54175245824, 53346754560, 52513211520, 51674616704, 50830970112, 49982271744, 49128521600,
  48269719680, 47405865984, 46536960512, 45663003264, 44783994240, 43899933440, 43010820864, 42116656512, 41217440384, 40313172480,
  39403852800, 38489481344, 37570058112, 36645583104, 35716056320, 34781477760, 33841847424, 32897165312, 31947431424, 30992645760,
  30032808320, 29067919104, 28097978112, 27122985344, 26142940800, 25157844480, 24167696384, 23172496512, 22172244864, 21166941440,
  20156586240, 19141179264, 18120720512, 17095209984, 16064647680, 15029033600, 13988367744, 12942650112, 11891880704, 10836059520,
  9775186560, 8709261824, 7638285312, 6562257024, 5481176960, 4395045120, 3303861504, 2207626112, 1106338944, 0]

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
[0, 158863992, 317009061, 474435246, 631142585, 787131118, 942400882, 1096951914, 1250784250, 1403897926,
  1556292975, 1707969431, 1858927325, 2009166687, 2158687546, 2307489928, 2455573857, 2602939356, 2749586445, 2895515142,
  3040725462, 3185217417, 3328991016, 3472046265, 3614383167, 3756001721, 3896901922, 4037083760, 4176547223, 4315292293,
  4453318947, 4590627157, 4727216891, 4863088109, 4998240767, 5132674813, 5266390190, 5399386833, 5531664670, 5663223621,
  5794063597, 5924184502, 6053586229, 6182268663, 6310231677, 6437475133, 6563998883, 6689802766, 6814886607, 6939250217,
  7062893392, 7185815912, 7308017539, 7429498052, 7550257249, 7670294946, 7789610974, 7908205181, 8026077430, 8143227606,
  8259655603, 8375361330, 8490344711, 8604605683, 8718144199, 8830960223, 8943053732, 9054424717, 9165073180, 9274999135,
  9384202606, 9492683630, 9600442253, 9707478532, 9813792534, 9919384334, 10024254017, 10128401677, 10231827416, 10334531344,
  10436513579, 10537774245, 10638313474, 10738131404, 10837228180, 10935603952, 11033258877, 11130193115, 11226406832, 11321900198,
  11416673387, 11510726577, 11604059950, 11696673696, 11788568016, 11879743114, 11970199194, 12059936463, 12148955125, 12237255388,
  12324837457, 12411701537, 12497847838, 12583276568, 12667987933, 12751982137, 12835259380, 12917819860, 12999663771, 13080791305,
  13161202649, 13240897987, 13319877496, 13398141350, 13475689716, 13552522757, 13628640630, 13704043484, 13778731465, 13852704712,
  13925963356, 13998507520, 14070337317, 14141452852, 14211854219, 14281541504, 14350514781, 14418774113, 14486319551, 14553151135,
  14619268893, 14684672839, 14749362974, 14813339286, 14876601749, 14939150321, 15000984943, 15062105542, 15122512026, 15182204286,
  15241182195, 15299445607, 15356994356, 15413828257, 15469947102, 15525350662, 15580038685, 15634010896, 15687266995, 15739806656,
  15791629527, 15842735229, 15893123353, 15942793462, 15991745087, 16039977729, 16087490853, 16134283890, 16180356234, 16225707240,
  16270336224, 16314242458, 16357425172, 16399883548, 16441616721, 16482623775, 16522903738, 16562455581, 16601278216, 16639370489,
  16676731177, 16713358984, 16749252536, 16784410374, 16818830946, 16852512602, 16885453580, 16917651999, 16949105841, 16979812938,
  17009770945, 17038977307, 17067434147, 17095143633, 17122107814, 17148328575, 17173807849, 17198547532, 17222550203, 17245817081,
  17268349992, 17290150725, 17311221032, 17331562628, 17351177190, 17370066358, 17388231735, 17405674841, 17422397204, 17438400314,
  17453685623, 17468254546, 17482108460, 17495248656, 17507676434, 17519393058, 17530399751, 17540697699, 17550287999, 17559171759,
  17567350048, 17574823896, 17581594293, 17587662190, 17593028498, 17597694086, 17601659732, 17604926225, 17607494313, 17609364705,
  17610538066, 17611015019, 17610796822, 17609885248, 17608280661, 17605983498, 17602994034, 17599312502, 17594939207, 17589874290,
  17584117846, 17577670655, 17570532713, 17562703968, 17554184320, 17544973621, 17535071673, 17524478229, 17513193121, 17501215999,
  17488546460, 17475184047, 17461128388, 17446378917, 17430935013, 17414796140, 17397961561, 17380430922, 17362203511, 17343278405,
  17323654619, 17303331103, 17282306743, 17260580518, 17238151179, 17215017405, 17191177806, 17166630919, 17141375378, 17115409567,
  17088731790, 17061340272, 17033233417, 17004409418, 16974865980, 16944601135, 16913612729, 16881898338, 16849455756, 16816282330,
  16782375701, 16747732956, 16712351367, 16676228005, 16639359804, 16601743600, 16563376065, 16524253702, 16484372895, 16443729874,
  16402320709, 16360141318, 16317187403, 16273454666, 16228938419, 16183633763, 16137535579, 16090638513, 16042936958, 15994425045,
  15945096614, 15894945203, 15843964021, 15792146010, 15739483614, 15685968858, 15631593315, 15576348056, 15520223600, 15463209859,
  15405296065, 15346470720, 15286721406, 15226034716, 15164396101, 15101789663, 15038197916, 14973601419, 14907978328, 14841303732,
  14773547935, 14705316489, 14636617317, 14567437040, 14497756674, 14427584160, 14356916617, 14285844741, 14214194231, 14142045374,
  14069395157, 13996240528, 13922578392, 13848405610, 13773719001, 13698515338, 13622785446, 13546531913, 13469751371, 13392440402,
  13314595539, 13236213263, 13157283811, 13077809756, 12997787417, 12917213068, 12836082901, 12754386593, 12672126705, 12589299271,
  12505900237, 12421925494, 12337370867, 12252232112, 12166504914, 12080177958, 11993253717, 11905727653, 11817595147, 11728851500,
  11639491929, 11549599341, 11459242114, 11368238910, 11276599341, 11184303128, 11091344771, 10997734057, 10903449897, 10808486499,
  10712932979, 10616688145, 10519745816, 10422099716, 10323743407, 10224670334, 10124873820, 10024364162, 9923117197, 9821125804,
  9718382667, 9614898341, 9510647146, 9405621291, 9299831485, 9193250790, 9085928399, 8977817453, 8868889696, 8759136123,
  8648547456, 8537114199, 8424847462, 8311716334, 8197710534, 8082819520, 7967032413, 7850360523, 7732769837, 7614248498,
  7494784319, 7374399040, 7253063512, 7130712352, 7007386109, 6883058309, 6757691838, 6631312555, 6503860300, 6375370497,
  6245768751, 6115076263, 5983264241, 5850311862, 5716203217, 5580914032, 5444418829, 5306698712, 5167730046, 5027488331,
  4885949843, 4743082271, 4598881579, 4453292436, 4306283013, 4157819752, 4007866919, 3856386319, 3703338172, 3548678924,
  3392363148, 3234341507, 3074572553, 2912984423, 2749515319, 2584098212, 2416659581, 2247118736, 2075387251, 1901366565,
  1724951118, 1546009815, 1364401691, 1179964644, 992509088, 801812503, 607603227, 409549483, 207230804, 0]

private def eVec130 : List Nat :=
[0, 11209237, 22366258, 33470687, 44522152, 55520285, 66464725, 77355112, 88191094, 98972319,
  109698445, 120369130, 130984038, 141542837, 152045200, 162490804, 172879330, 183210464, 193483895, 203699318,
  213856432, 223954938, 233994544, 243974961, 253895904, 263757092, 273558250, 283299104, 292979388, 302598836,
  312157188, 321654190, 331089588, 340463135, 349774587, 359023705, 368210251, 377333995, 386394708, 395392165,
  404326147, 413196437, 422002822, 430745094, 439423047, 448036480, 456585195, 465068999, 473487701, 481841115,
  490129059, 498351352, 506507820, 514598293, 522622610, 530580613, 538472153, 546297088, 554055278, 561746594,
  569370909, 576928104, 584418066, 591840686, 599195862, 606483498, 613703502, 620855789, 627940277, 634956891,
  641905562, 648786225, 655598818, 662343288, 669019584, 675627660, 682167477, 688638997, 695042190, 701377029,
  707643491, 713841558, 719971216, 726032457, 732025275, 737949668, 743805640, 749593198, 755312352, 760963117,
  766545512, 772059559, 777505285, 782882718, 788191892, 793432845, 798605615, 803710248, 808746789, 813715290,
  818615804, 823448388, 828213101, 832910008, 837539173, 842100666, 846594560, 851020928, 855379850, 859671405,
  863895676, 868052751, 872142717, 876165666, 880121691, 884010890, 887833361, 891589205, 895278526, 898901430,
  902458026, 905948424, 909372737, 912731080, 916023569, 919250325, 922411469, 925507124, 928537416, 931502470,
  934402418, 937237390, 940007518, 942712938, 945353786, 947930200, 950442321, 952890288, 955274247, 957594341,
  959850717, 962043522, 964172907, 966239022, 968242018, 970182051, 972059274, 973873844, 975625920, 977315659,
  978943222, 980508770, 982012467, 983454475, 984834960, 986154088, 987412026, 988608942, 989745006, 990820387,
  991835257, 992789788, 993684152, 994518525, 995293081, 996007996, 996663446, 997259609, 997796663, 998274786,
  998694159, 999054962, 999357377, 999601584, 999787766, 999916107, 999986790, 1000000000, 999955921, 999854739,
  999696639, 999481809, 999210685, 998883699, 998501282, 998063860, 997571855, 997025688, 996425776, 995772532,
  995066365, 994307684, 993496892, 992634390, 991720576, 990755845, 989740587, 988675192, 987560046, 986395531,
  985182027, 983919911, 982609556, 981251334, 979845614, 978392759, 976893134, 975347097, 973755006, 972117215,
  970434076, 968705937, 966933144, 965116042, 963254970, 961350268, 959402270, 957411310, 955377718, 953301822,
  951183948, 949024418, 946823554, 944581672, 942299088, 939976116, 937613067, 935210247, 932767964, 930286521,
  927766219, 925207357, 922610232, 919975138, 917302367, 914592209, 911844952, 909060880, 906240277, 903383425,
  900490601, 897562083, 894598146, 891599061, 888565099, 885496528, 882393615, 879256624, 876085816, 872881452,
  869643791, 866373088, 863069597, 859733570, 856365259, 852964911, 849532772, 846069088, 842574101, 839048051,
  835491178, 831903719, 828285908, 824637980, 820960166, 817252697, 813515799, 809749700, 805954624, 802130794,
  798278431, 794397755, 790488983, 786552333, 782588017, 778596249, 774577240, 770531200, 766458336, 762358855,
  758232962, 754080859, 749902749, 745698831, 741469305, 737214366, 732934211, 728629033, 724299025, 719944378,
  715565281, 711161923, 706734490, 702283168, 697808139, 693309587, 688787692, 684242634, 679674592, 675083741,
  670470258, 665834316, 661176088, 656495746, 651793460, 647069399, 642323729, 637556618, 632768230, 627958729,
  623128278, 618297827, 613467376, 608636925, 603806474, 598976023, 594145572, 589315121, 584484670, 579654219,
  574823768, 569993317, 565162866, 560332415, 555501964, 550671513, 545841062, 541010611, 536180160, 531349709,
  526519258, 521688807, 516858356, 512027905, 507197454, 502367003, 497536552, 492706101, 487875650, 483045199,
  478214748, 473384296, 468553844, 463723392, 458892940, 454062488, 449232036, 444401584, 439571132, 434740680,
  429910228, 425079776, 420249324, 415418872, 410588420, 405757968, 400927516, 396097064, 391266612, 386436160,
  381605708, 376775256, 371944804, 367114352, 362283900, 357453448, 352622996, 347792544, 342962092, 338131640,
  333301188, 328470736, 323640284, 318809832, 313979380, 309148928, 304318476, 299488024, 294657572, 289827120,
  284996668, 280166216, 275335764, 270505312, 265674860, 260844408, 256013956, 251183504, 246353052, 241522600,
  236692148, 231861696, 227031244, 222200792, 217370340, 212539888, 207709436, 202878984, 198048532, 193218080,
  188387628, 183557176, 178726724, 173896272, 169065820, 164235368, 159404916, 154574464, 149744012, 144913560,
  140083108, 135252656, 130422204, 125591752, 120761300, 115930848, 111100396, 106269944, 101439492, 96609040,
  91778588, 86948136, 82117684, 77287232, 72456780, 67626328, 62795876, 57965424, 53134972, 48304520,
  43474068, 38643616, 33813164, 28982712, 24152260, 19321808, 14491356, 9660904, 4830452, 0]

private def u130 : List Nat :=
[0, 158863993, 317009062, 474435247, 631142586, 787131119, 942400883, 1096951915, 1250784251, 1403897927,
  1556292976, 1707969432, 1858927326, 2009166688, 2158687547, 2307489929, 2455573858, 2602939357, 2749586446, 2895515143,
  3040725463, 3185217418, 3328991017, 3472046266, 3614383168, 3756001722, 3896901923, 4037083761, 4176547224, 4315292294,
  4453318948, 4590627158, 4727216892, 4863088110, 4998240768, 5132674814, 5266390191, 5399386834, 5531664671, 5663223622,
  5794063598, 5924184503, 6053586230, 6182268664, 6310231678, 6437475134, 6563998884, 6689802767, 6814886608, 6939250218,
  7062893393, 7185815913, 7308017540, 7429498053, 7550257250, 7670294947, 7789610975, 7908205182, 8026077431, 8143227607,
  8259655604, 8375361331, 8490344712, 8604605684, 8718144200, 8830960224, 8943053733, 9054424718, 9165073181, 9274999136,
  9384202607, 9492683631, 9600442254, 9707478533, 9813792535, 9919384335, 10024254018, 10128401678, 10231827417, 10334531345,
  10436513580, 10537774246, 10638313475, 10738131405, 10837228181, 10935603953, 11033258878, 11130193116, 11226406833, 11321900199,
  11416673388, 11510726578, 11604059951, 11696673697, 11788568017, 11879743115, 11970199195, 12059936464, 12148955126, 12237255389,
  12324837458, 12411701538, 12497847839, 12583276569, 12667987934, 12751982138, 12835259381, 12917819861, 12999663772, 13080791306,
  13161202650, 13240897988, 13319877497, 13398141351, 13475689717, 13552522758, 13628640631, 13704043485, 13778731466, 13852704713,
  13925963357, 13998507521, 14070337318, 14141452853, 14211854220, 14281541505, 14350514782, 14418774114, 14486319552, 14553151136,
  14619268894, 14684672840, 14749362975, 14813339287, 14876601750, 14939150322, 15000984944, 15062105543, 15122512027, 15182204287,
  15241182196, 15299445608, 15356994357, 15413828258, 15469947103, 15525350663, 15580038686, 15634010897, 15687266996, 15739806657,
  15791629528, 15842735230, 15893123354, 15942793463, 15991745088, 16039977730, 16087490854, 16134283891, 16180356235, 16225707241,
  16270336225, 16314242459, 16357425173, 16399883549, 16441616722, 16482623776, 16522903739, 16562455582, 16601278217, 16639370490,
  16676731178, 16713358985, 16749252537, 16784410375, 16818830947, 16852512603, 16885453581, 16917652000, 16949105842, 16979812939,
  17009770946, 17038977308, 17067434148, 17095143634, 17122107815, 17148328576, 17173807850, 17198547533, 17222550204, 17245817082,
  17268349993, 17290150726, 17311221033, 17331562629, 17351177191, 17370066359, 17388231736, 17405674842, 17422397205, 17438400315,
  17453685624, 17468254547, 17482108461, 17495248657, 17507676435, 17519393059, 17530399752, 17540697700, 17550288000, 17559171760,
  17567350049, 17574823897, 17581594294, 17587662191, 17593028499, 17597694087, 17601659733, 17604926226, 17607494314, 17609364706,
  17610538067, 17611015020, 17610796823, 17609885249, 17608280662, 17605983499, 17602994035, 17599312503, 17594939208, 17589874291,
  17584117847, 17577670656, 17570532714, 17562703969, 17554184321, 17544973622, 17535071674, 17524478230, 17513193122, 17501216000,
  17488546461, 17475184048, 17461128389, 17446378918, 17430935014, 17414796141, 17397961562, 17380430923, 17362203512, 17343278406,
  17323654620, 17303331104, 17282306744, 17260580519, 17238151180, 17215017406, 17191177807, 17166630920, 17141375379, 17115409568,
  17088731791, 17061340273, 17033233418, 17004409419, 16974865981, 16944601136, 16913612730, 16881898339, 16849455757, 16816282331,
  16782375702, 16747732957, 16712351368, 16676228006, 16639359805, 16601743601, 16563376066, 16524253703, 16484372896, 16443729875,
  16402320710, 16360141319, 16317187404, 16273454667, 16228938420, 16183633764, 16137535580, 16090638514, 16042936959, 15994425046,
  15945096615, 15894945204, 15843964022, 15792146011, 15739483615, 15685968859, 15631593316, 15576348057, 15520223601, 15463209860,
  15405296066, 15346470721, 15286721407, 15226034717, 15164396102, 15101789664, 15038197917, 14973601420, 14907978329, 14841303733,
  14773547936, 14705316490, 14636617318, 14567437041, 14497756675, 14427584161, 14356916618, 14285844742, 14214194232, 14142045375,
  14069395158, 13996240529, 13922578393, 13848405611, 13773719002, 13698515339, 13622785447, 13546531914, 13469751372, 13392440403,
  13314595540, 13236213264, 13157283812, 13077809757, 12997787418, 12917213069, 12836082902, 12754386594, 12672126706, 12589299272,
  12505900238, 12421925495, 12337370868, 12252232113, 12166504915, 12080177959, 11993253718, 11905727654, 11817595148, 11728851501,
  11639491930, 11549599342, 11459242115, 11368238911, 11276599342, 11184303129, 11091344772, 10997734058, 10903449898, 10808486500,
  10712932980, 10616688146, 10519745817, 10422099717, 10323743408, 10224670335, 10124873821, 10024364163, 9923117198, 9821125805,
  9718382668, 9614898342, 9510647147, 9405621292, 9299831486, 9193250791, 9085928400, 8977817454, 8868889697, 8759136124,
  8648547457, 8537114200, 8424847463, 8311716335, 8197710535, 8082819521, 7967032414, 7850360524, 7732769838, 7614248499,
  7494784320, 7374399041, 7253063513, 7130712353, 7007386110, 6883058310, 6757691839, 6631312556, 6503860301, 6375370498,
  6245768752, 6115076264, 5983264242, 5850311863, 5716203218, 5580914033, 5444418830, 5306698713, 5167730047, 5027488332,
  4885949844, 4743082272, 4598881580, 4453292437, 4306283014, 4157819753, 4007866920, 3856386320, 3703338173, 3548678925,
  3392363149, 3234341508, 3074572554, 2912984424, 2749515320, 2584098213, 2416659582, 2247118737, 2075387252, 1901366566,
  1724951119, 1546009816, 1364401692, 1179964645, 992509089, 801812504, 607603228, 409549484, 207230805, 0]

private def c172_m0 : List Nat :=
[0, 131512519, 262435859, 392770135, 522515461, 651671949, 780239710, 908218851, 1035609478, 1162411698,
  1288625620, 1414251350, 1539288991, 1663738644, 1787600404, 1910874364, 2033560613, 2155659236, 2277170316, 2398093932,
  2518430159, 2638179066, 2757340718, 2875915175, 2993902490, 3111302713, 3228115888, 3344342052, 3459981237, 3575033469,
  3689498767, 3803377145, 3916668610, 4029373162, 4141490795, 4253021498, 4363965251, 4474322026, 4584091787, 4693274490,
  4801870084, 4909878508, 5017299692, 5124133557, 5230380015, 5336038968, 5441110309, 5545593919, 5649489670, 5752797423,
  5855517029, 5957648326, 6059191141, 6160145289, 6260510571, 6360286777, 6459473683, 6558071052, 6656078633, 6753496159,
  6850323350, 6946559910, 7042205526, 7137259871, 7231722600, 7325593349, 7418871739, 7511557369, 7603649822, 7695148659,
  7786053421, 7876363628, 7966078777, 8055198343, 8143721776, 8231648500, 8318977914, 8405709390, 8491842270, 8577375867,
  8662309463, 8746642306, 8830373611, 8913502556, 8996028280, 9077949881, 9159266415, 9239976890, 9320080266, 9399575451,
  9478461294, 9556736583, 9634400038, 9711450306, 9787885950, 9863705440, 9938907140, 10013489285, 10087453243, 10160800363,
  10233531977, 10305649398, 10377154281, 10448048428, 10518333082, 10588009470, 10657078774, 10725542185, 10793400875, 10860655999,
  10927308695, 10993360056, 11058811184, 11123663163, 11187917058, 11251573919, 11314634749, 11377100508, 11438972191, 11500250828,
  11560937325, 11621032542, 11680537429, 11739452892, 11797779845, 11855519325, 11912672153, 11969239104, 12025220964, 12080618556,
  12135432629, 12189663912, 12243313117, 12296380936, 12348868043, 12400775123, 12452102841, 12502851815, 12553022643, 12602615935,
  12651632281, 12700072314, 12747936585, 12795225533, 12841939639, 12888079365, 12933645698, 12978638605, 13023058521, 13066905860,
  13110181016, 13152884364, 13195016256, 13236577026, 13277566985, 13317986391, 13357835514, 13397114604, 13435823889, 13473963575,
  13511533847, 13548534832, 13584966671, 13620829483, 13656123365, 13690848390, 13725004572, 13758591939, 13791610496, 13824060224,
  13855941081, 13887253000, 13917995890, 13948169636, 13977774057, 14006808987, 14035274237, 14063169589, 14090494802, 14117249606,
  14143434216, 14169049242, 14194094238, 14218568815, 14242472469, 14265804667, 14288564935, 14310752680, 14332367278, 14353408628,
  14373876040, 14393768792, 14413086130, 14431827268, 14449991385, 14467577626, 14484585202, 14501013186, 14516860617, 14532126496,
  14546809891, 14560909727, 14574424889, 14587354330, 14599696854, 14611451557, 14622617268, 14633192659, 14643176356, 14652566940,
  14661362945, 14669562977, 14677165472, 14684168814, 14690571335, 14696371314, 14701567105, 14706156874, 14710138729, 14713510718,
  14716271026, 14718417679, 14719948335, 14720860901, 14721153142, 14720822620, 14719867061, 14718283856, 14716070615, 14713224530,
  14709742932, 14705623001, 14700861811, 14695456361, 14689403526, 14682700051, 14675342589, 14667327676, 14658651725, 14649311031,
  14639301723, 14628619929, 14617261477, 14605222034, 14592497097, 14579081980, 14564971803, 14550161482, 14534645709, 14518418942,
  14501475383, 14483809027, 14465413485, 14446282046, 14426407645, 14405782831, 14384399726, 14362249981, 14339324721, 14315614507,
  14291109190, 14265797856, 14239668709, 14212708912, 14184904402, 14156239604, 14126697085, 14096257028, 14064895592, 14033149791,
  14001017921, 13968498250, 13935589038, 13902350124, 13868808753, 13834870505, 13800533577, 13765791880, 13730647840, 13695099597,
  13659145270, 13622782959, 13586006357, 13548817915, 13511215673, 13473197648, 13434761839, 13395901701, 13356610603, 13316895589,
  13276763785, 13236194579, 13195181113, 13153739935, 13111864152, 13069556304, 13026838081, 12983673707, 12940056038, 12895987565,
  12851475717, 12806508288, 12761082848, 12715196928, 12668848051, 12622033698, 12574756422, 12527013675, 12478797703, 12430105850,
  12380940704, 12331299576, 12281190387, 12230599754, 12179508690, 12127925135, 12075846205, 12023362592, 11970299993, 11916738691,
  11862675672, 11808107879, 11753032215, 11697445538, 11641344663, 11584726360, 11527581452, 11469912522, 11411716199, 11352989062,
  11293727641, 11233928412, 11173581610, 11112689803, 11051249306, 10989256390, 10926707243, 10863591538, 10799911831, 10735664153,
  10670844445, 10605448594, 10539472420, 10472911676, 10405762041, 10338012195, 10269664607, 10200714734, 10131157952, 10060989556,
  9990204760, 9918886464, 9847103041, 9774673146, 9701606386, 9627882477, 9553495912, 9478456472, 9402743063, 9326349885,
  9249366048, 9171690353, 9093316612, 9014238542, 8934449698, 8853943517, 8772713313, 8690769377, 8608087537, 8524660664,
  8440481433, 8355560390, 8269871845, 8183407999, 8096179551, 8008159553, 7919397187, 7829845584, 7739476477, 7648280850,
  7556249413, 7463372658, 7369661682, 7275085560, 7179633998, 7083296442, 6986061996, 6887941957, 6788902295, 6688931138,
  6588016281, 6486179448, 6383391470, 6279586946, 6174806404, 6069023350, 5962200649, 5854364136, 5745453628, 5635504524,
  5524442402, 5412288436, 5299013805, 5184597656, 5069024047, 4952268670, 4834306012, 4715117137, 4594678370, 4472965168,
  4349953761, 4225611788, 4099935160, 3972868489, 3844379885, 3714435724, 3583000200, 3450035041, 3315500382, 3179352575,
  3041546092, 2902031481, 2760767170, 2617681156, 2472711481, 2325790938, 2176845801, 2025795144, 1872550266, 1717012281,
  1559075237, 1398607563, 1235467696, 1069492766, 900492165, 728241939, 552468280, 372835827, 188916952, 0]

private def c172_out : List Nat :=
[0, 131511805, 262434436, 392768008, 522512634, 651668427, 780235496, 908213950, 1035603895, 1162405437,
  1288618686, 1414243747, 1539280725, 1663729718, 1787590823, 1910864133, 2033549737, 2155647719, 2277158163, 2398081148,
  2518416748, 2638165033, 2757326068, 2875899912, 2993886619, 3111286239, 3228098815, 3344324385, 3459962980, 3575014627,
  3689479346, 3803357149, 3916648044, 4029352030, 4141469102, 4252999249, 4363942450, 4474298678, 4584067897, 4693250063,
  4801845125, 4909853021, 5017273682, 5124107029, 5230352974, 5336011419, 5441082256, 5545565367, 5649460623, 5752767886,
  5855487007, 5957617824, 6059160164, 6160113841, 6260478658, 6360254404, 6459440854, 6558037772, 6656044906, 6753461991,
  6850288745, 6946524872, 7042170061, 7137223984, 7231686295, 7325556631, 7418834612, 7511519839, 7603611893, 7695110336,
  7786014709, 7876324532, 7966039302, 8055158493, 8143681556, 8231607915, 8318936969, 8405668089, 8491800618, 8577333869,
  8662267123, 8746599630, 8830330603, 8913459221, 8995984622, 9077905905, 9159222126, 9239932293, 9320035366, 9399530252,
  9478415801, 9556690801, 9634353972, 9711403960, 9787839328, 9863658547, 9938859981, 10013441865, 10087405566, 10160752434,
  10233483800, 10305600978, 10377105622, 10447999535, 10518283960, 10587960123, 10657029207, 10725492402, 10793350881, 10860605798,
  10927258291, 10993309453, 11058760386, 11123612174, 11187865884, 11251522563, 11314583215, 11377048800, 11438920314, 11500198786,
  11560885122, 11620980182, 11680484916, 11739400230, 11797727039, 11855466378, 11912619069, 11969185887, 12025167618, 12080565085,
  12135379037, 12189610203, 12243259294, 12296327003, 12348814004, 12400720981, 12452048601, 12502797480, 12552968217, 12602561421,
  12651577683, 12700017636, 12747881831, 12795170706, 12841884743, 12888024403, 12933590674, 12978583522, 13023003382, 13066850669,
  13110125777, 13152829079, 13194960929, 13236521660, 13277511584, 13317930958, 13357780053, 13397059118, 13435768381, 13473908048,
  13511478304, 13548479277, 13584911107, 13620773913, 13656067792, 13690792818, 13724949004, 13758536378, 13791554945, 13824004686,
  13855885559, 13887197497, 13917940409, 13948114180, 13977718629, 14006753590, 14035218874, 14063114263, 14090439515, 14117194362,
  14143379017, 14168994092, 14194039139, 14218513770, 14242417481, 14265749738, 14288510068, 14310697878, 14332312544, 14353353964,
  14373821449, 14393714277, 14413031694, 14431772914, 14449937115, 14467523443, 14484531108, 14500959185, 14516806711, 14532072687,
  14546756182, 14560856120, 14574371386, 14587300935, 14599643569, 14611398385, 14622564211, 14633139719, 14643123536, 14652514243,
  14661310373, 14669510533, 14677113158, 14684116632, 14690519287, 14696319402, 14701515332, 14706105242, 14710087241, 14713459375,
  14716219831, 14718366635, 14719897444, 14720810165, 14721102563, 14720772200, 14719816803, 14718233761, 14716020686, 14713174769,
  14709693341, 14705573582, 14700812566, 14695407293, 14689354637, 14682651343, 14675294064, 14667279336, 14658603572, 14649263067,
  14639253950, 14628572349, 14617214092, 14605174846, 14592450108, 14579035192, 14564925218, 14550115102, 14534599536, 14518372977,
  14501429629, 14483763486, 14465368159, 14446236936, 14426362753, 14405738159, 14384355276, 14362205755, 14339280721, 14315570735,
  14291065647, 14265754544, 14239625630, 14212666068, 14184861794, 14156197234, 14126654956, 14096215141, 14064853948, 14033108391,
  14000976764, 13968457336, 13935548367, 13902309696, 13868768569, 13834830565, 13800493881, 13765752428, 13730608631, 13695060631,
  13659106548, 13622744481, 13585968123, 13548779925, 13511177926, 13473160145, 13434724580, 13395864685, 13356573831, 13316859060,
  13276727499, 13236158537, 13195145315, 13153704380, 13111828841, 13069521237, 13026803257, 12983639126, 12940021700, 12895953471,
  12851441866, 12806474680, 12761049483, 12715163807, 12668815174, 12622001064, 12574724032, 12526981528, 12478765799, 12430074189,
  12380909286, 12331268402, 12281159456, 12230569067, 12179478247, 12127894936, 12075816249, 12023332880, 11970270525, 11916709467,
  11862646691, 11808079142, 11753003721, 11697417287, 11641316655, 11584698596, 11527553931, 11469885245, 11411689166, 11352962273,
  11293701096, 11233902111, 11173555552, 11112663989, 11051223736, 10989231064, 10926682160, 10863566699, 10799887236, 10735639802,
  10670820337, 10605424729, 10539448799, 10472888298, 10405738906, 10337989304, 10269641960, 10200692331, 10131135793, 10060967641,
  9990183088, 9918865035, 9847081855, 9774652204, 9701585688, 9627862022, 9553475700, 9478436504, 9402723338, 9326330403,
  9249346809, 9171671357, 9093297859, 9014220032, 8934431431, 8853925493, 8772695533, 8690751840, 8608070244, 8524643615,
  8440464627, 8355543827, 8269855526, 8183391924, 8096163720, 8008143966, 7919381844, 7829830485, 7739461622, 7648266238,
  7556235045, 7463358533, 7369647800, 7275071922, 7179620604, 7083283291, 6986049089, 6887929294, 6788889876, 6688918963,
  6588004349, 6486167759, 6383380025, 6279575744, 6174795445, 6069012635, 5962190177, 5854353908, 5745443644, 5635494784,
  5524432906, 5412279184, 5299004797, 5184588892, 5069015526, 4952260392, 4834297977, 4715109345, 4594670821, 4472957863,
  4349946699, 4225604969, 4099928584, 3972862157, 3844373797, 3714429880, 3582994600, 3450029685, 3315495269, 3179347705,
  3041541465, 2902027098, 2760763031, 2617677260, 2472707829, 2325787530, 2176842637, 2025792224, 1872547590, 1717009848,
  1559073048, 1398605617, 1235465993, 1069491307, 900490949, 728240967, 552467551, 372835341, 188916709, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 439 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 309 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 82722153 83363410 1000000 tailC_130_1024 309 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 186133334935 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    186133334935 * 641257 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 439, (runPrimalTours 439 130 1024 60 (gsInitList180 439)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 439) (b := 130) (epsP := 1024) (s_sub_b := 309) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 82722153) (bp := 83363410) (p := 641257) (q := 1000000)
    (D := 1000000000) (A := 186133334935) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 439 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 267) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 439 172 44000 8 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 267) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 439 172 44000 22 u130 = c172_out := by
  have ha0 : runPrimalTours 439 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 439 172 44000 22 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 439 172 44000 t u130) (show (22 : Nat) = 14 + 8 from rfl)).trans
      ((runPrimalTours_add 439 172 44000 14 8 u130).trans
        ((congrArg (runPrimalTours 439 172 44000 8) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 439 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 439 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 131511804 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 439 W14_D_FIN W14_EPS_172 (runCone 439 w14OuterCone c172_out) = 131511804 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 131511804 D24 (503687 * 503687) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 439 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 439 439 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 439 439 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 439, (gsSchedUQ24_180 439 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 439 w14OuterStages = (runPrimalTours 439 172 W14_EPS_172 22 (runPrimalTours 439 130 W14_EPS_PRE 60 (gsInitList180 439))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 439 w14OuterStages = (runPrimalTours 439 172 44000 22 (runPrimalTours 439 130 1024 60 (gsInitList180 439))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 22 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 439 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 439) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 439) (le_refl 439)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 439) (le_refl 439)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 131511804 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 439 W14_D_FIN W14_EPS_172
            (runCone 439 w14OuterCone (gsSchedUQ24_180 439 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 439 W14_D_FIN W14_EPS_172 (runCone 439 w14OuterCone c172_out) := hmono_n
      _ = 131511804 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((131511804 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((503687 * 503687 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
