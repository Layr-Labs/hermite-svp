import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 494` Hermite Multiplier (`gamma = 813602 / 10000 = 81.360200`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 171x5 -> 172x24` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `147601830` (`gamma_exact = 81.359477 <= 81.360200`).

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
def W14_GAMMA_NUM : Nat := 813602
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 171 5 W14_EPS_172
  , .primal 172 24 W14_EPS_172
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
[0, 1245262784, 2485473792, 3720633024, 4950740480, 6175796160, 7395800064, 8610752192, 9820652544, 11025501120,
  12225297920, 13420042944, 14609736192, 15794377664, 16973967360, 18148505280, 19317991424, 20482425792, 21641808384, 22796139200,
  23945418240, 25089645504, 26228820992, 27362944704, 28492016640, 29616036800, 30735005184, 31848921792, 32957786624, 34061599680,
  35160360960, 36254070464, 37342728192, 38426334144, 39504888320, 40578390720, 41646841344, 42710240192, 43768587264, 44821882560,
  45870126080, 46913317824, 47951457792, 48984545984, 50012582400, 51035567040, 52053499904, 53066380992, 54074210304, 55076987840,
  56074713600, 57067387584, 58055009792, 59037580224, 60015098880, 60987565760, 61954980864, 62917344192, 63874655744, 64826915520,
  65774123520, 66716279744, 67653384192, 68585436864, 69512437760, 70434386880, 71351284224, 72263129792, 73169923584, 74071665600,
  74968355840, 75859994304, 76746580992, 77628115904, 78504599040, 79376030400, 80242409984, 81103737792, 81960013824, 82811238080,
  83657410560, 84498531264, 85334600192, 86165617344, 86991582720, 87812496320, 88628358144, 89439168192, 90244926464, 91045632960,
  91841287680, 92631890624, 93417441792, 94197941184, 94973388800, 95743784640, 96509128704, 97269420992, 98024661504, 98774850240,
  99519987200, 100260072384, 100995105792, 101725087424, 102450017280, 103169895360, 103884721664, 104594496192, 105299218944, 105998889920,
  106693509120, 107383076544, 108067592192, 108747056064, 109421468160, 110090828480, 110755137024, 111414393792, 112068598784, 112717752000,
  113361853440, 114000903104, 114634900992, 115263847104, 115887741440, 116506584000, 117120374784, 117729113792, 118332801024, 118931436480,
  119525020160, 120113552064, 120697032192, 121275460544, 121848837120, 122417161920, 122980434944, 123538656192, 124091825664, 124639943360,
  125183009280, 125721023424, 126253985792, 126781896384, 127304755200, 127822562240, 128335317504, 128843020992, 129345672704, 129843272640,
  130335820800, 130823317184, 131305761792, 131783154624, 132255495680, 132722784960, 133185022464, 133642208192, 134094342144, 134541424320,
  134983454720, 135420433344, 135852360192, 136279235264, 136701058560, 137117830080, 137529549824, 137936217792, 138337833984, 138734398400,
  139125911040, 139512371904, 139893780992, 140270138304, 140641443840, 141007697600, 141368899584, 141725049792, 142076148224, 142422194880,
  142763189760, 143099132864, 143430024192, 143755863744, 144076651520, 144392387520, 144703071744, 145008704192, 145309284864, 145604813760,
  145895290880, 146180716224, 146461089792, 146736411584, 147006681600, 147271899840, 147532066304, 147787180992, 148037243904, 148282255040,
  148522214400, 148757121984, 148986977792, 149211781824, 149431534080, 149646234560, 149855883264, 150060480192, 150260025344, 150454518720,
  150643960320, 150828350144, 151007688192, 151181974464, 151351208960, 151515391680, 151674522624, 151828601792, 151977629184, 152121604800,
  152260528640, 152394400704, 152523220992, 152646989504, 152765706240, 152879371200, 152987984384, 153091545792, 153190055424, 153283513280,
  153371919360, 153455273664, 153533576192, 153606826944, 153675025920, 153738173120, 153796268544, 153849312192, 153897304064, 153940244160,
  153978132480, 154010969024, 154038753792, 154061486784, 154079168000, 154091797440, 154099375104, 154101900992, 154099375104, 154091797440,
  154079168000, 154061486784, 154038753792, 154010969024, 153978132480, 153940244160, 153897304064, 153849312192, 153796268544, 153738173120,
  153675025920, 153606826944, 153533576192, 153455273664, 153371919360, 153283513280, 153190055424, 153091545792, 152987984384, 152879371200,
  152765706240, 152646989504, 152523220992, 152394400704, 152260528640, 152121604800, 151977629184, 151828601792, 151674522624, 151515391680,
  151351208960, 151181974464, 151007688192, 150828350144, 150643960320, 150454518720, 150260025344, 150060480192, 149855883264, 149646234560,
  149431534080, 149211781824, 148986977792, 148757121984, 148522214400, 148282255040, 148037243904, 147787180992, 147532066304, 147271899840,
  147006681600, 146736411584, 146461089792, 146180716224, 145895290880, 145604813760, 145309284864, 145008704192, 144703071744, 144392387520,
  144076651520, 143755863744, 143430024192, 143099132864, 142763189760, 142422194880, 142076148224, 141725049792, 141368899584, 141007697600,
  140641443840, 140270138304, 139893780992, 139512371904, 139125911040, 138734398400, 138337833984, 137936217792, 137529549824, 137117830080,
  136701058560, 136279235264, 135852360192, 135420433344, 134983454720, 134541424320, 134094342144, 133642208192, 133185022464, 132722784960,
  132255495680, 131783154624, 131305761792, 130823317184, 130335820800, 129843272640, 129345672704, 128843020992, 128335317504, 127822562240,
  127304755200, 126781896384, 126253985792, 125721023424, 125183009280, 124639943360, 124091825664, 123538656192, 122980434944, 122417161920,
  121848837120, 121275460544, 120697032192, 120113552064, 119525020160, 118931436480, 118332801024, 117729113792, 117120374784, 116506584000,
  115887741440, 115263847104, 114634900992, 114000903104, 113361853440, 112717752000, 112068598784, 111414393792, 110755137024, 110090828480,
  109421468160, 108747056064, 108067592192, 107383076544, 106693509120, 105998889920, 105299218944, 104594496192, 103884721664, 103169895360,
  102450017280, 101725087424, 100995105792, 100260072384, 99519987200, 98774850240, 98024661504, 97269420992, 96509128704, 95743784640,
  94973388800, 94197941184, 93417441792, 92631890624, 91841287680, 91045632960, 90244926464, 89439168192, 88628358144, 87812496320,
  86991582720, 86165617344, 85334600192, 84498531264, 83657410560, 82811238080, 81960013824, 81103737792, 80242409984, 79376030400,
  78504599040, 77628115904, 76746580992, 75859994304, 74968355840, 74071665600, 73169923584, 72263129792, 71351284224, 70434386880,
  69512437760, 68585436864, 67653384192, 66716279744, 65774123520, 64826915520, 63874655744, 62917344192, 61954980864, 60987565760,
  60015098880, 59037580224, 58055009792, 57067387584, 56074713600, 55076987840, 54074210304, 53066380992, 52053499904, 51035567040,
  50012582400, 48984545984, 47951457792, 46913317824, 45870126080, 44821882560, 43768587264, 42710240192, 41646841344, 40578390720,
  39504888320, 38426334144, 37342728192, 36254070464, 35160360960, 34061599680, 32957786624, 31848921792, 30735005184, 29616036800,
  28492016640, 27362944704, 26228820992, 25089645504, 23945418240, 22796139200, 21641808384, 20482425792, 19317991424, 18148505280,
  16973967360, 15794377664, 14609736192, 13420042944, 12225297920, 11025501120, 9820652544, 8610752192, 7395800064, 6175796160,
  4950740480, 3720633024, 2485473792, 1245262784, 0]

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
[0, 178516018, 356312215, 533388574, 709745080, 885381717, 1060298471, 1234495330, 1407972281, 1580729314,
  1752766419, 1924083588, 2094680814, 2264558091, 2433715415, 2602152783, 2769870193, 2936867645, 3103145140, 3268702680,
  3433540269, 3597657914, 3761055621, 3923733399, 4085691258, 4246929209, 4407447266, 4567245444, 4726323758, 4884682227,
  5042320869, 5199239705, 5355438757, 5510918048, 5665677603, 5819717447, 5973037608, 6125638113, 6277518993, 6428680277,
  6579121998, 6728844188, 6877846880, 7026130109, 7173693911, 7320538321, 7466663376, 7612069114, 7756755573, 7900722791,
  8043970808, 8186499663, 8328309395, 8469400044, 8609771651, 8749424255, 8888357896, 9026572613, 9164068446, 9300845434,
  9436903615, 9572243027, 9706863707, 9840765692, 9973949016, 10106413714, 10238159819, 10369187362, 10499496373, 10629086880,
  10757958910, 10886112488, 11013547636, 11140264374, 11266262720, 11391542688, 11516104291, 11639947539, 11763072437, 11885478988,
  12007167190, 12128137039, 12248388526, 12367921638, 12486736356, 12604832659, 12722210518, 12838869900, 12954810767, 13070033073,
  13184536768, 13298321794, 13411388086, 13523735572, 13635364171, 13746273796, 13856464350, 13965935726, 14074687808, 14182720470,
  14290033575, 14396626974, 14502500505, 14607653994, 14712087253, 14815800077, 14918792246, 15021063521, 15122613682, 15223442528,
  15323549874, 15422935551, 15521599407, 15619541305, 15716761129, 15813258774, 15909034149, 16004087178, 16098417799, 16192025963,
  16284911635, 16377074793, 16468515427, 16559233539, 16649229142, 16738502262, 16827052934, 16914881206, 17001987134, 17088370784,
  17174032232, 17258971564, 17343188873, 17426684261, 17509457838, 17591509721, 17672840035, 17753448912, 17833336491, 17912502915,
  17990948336, 18068672909, 18145676795, 18221960160, 18297523174, 18372366012, 18446488851, 18519891873, 18592575267, 18664539236,
  18735783982, 18806309711, 18876116628, 18945204939, 19013574850, 19081226568, 19148160297, 19214376247, 19279874626, 19344655640,
  19408719492, 19472066383, 19534696511, 19596610071, 19657807254, 19718288247, 19778053233, 19837102390, 19895435892, 19953053907,
  20009956597, 20066144118, 20121616620, 20176374249, 20230417145, 20283745438, 20336359251, 20388258697, 20439443880, 20489914896,
  20539671829, 20588714754, 20637043734, 20684658820, 20731560052, 20777747458, 20823221053, 20867980836, 20912026796, 20955358908,
  20997977128, 21039881399, 21081071647, 21121547779, 21161309688, 21200357245, 21238690306, 21276308704, 21313212253, 21349400746,
  21384873954, 21419631626, 21453673486, 21486999234, 21519608544, 21551501064, 21582676415, 21613134188, 21642873945, 21671895219,
  21700197509, 21727780282, 21754642968, 21780784960, 21806205615, 21830904247, 21854880130, 21878132493, 21900660518, 21922463340,
  21943540042, 21963889653, 21983511145, 22002403429, 22020565350, 22037995687, 22054693143, 22070656344, 22085883831, 22100374052,
  22114125356, 22127135983, 22139404050, 22150927541, 22161704286, 22171731941, 22181007952, 22189534441, 22197313576, 22204347405,
  22210637815, 22216186738, 22220996070, 22225068390, 22228404916, 22231007475, 22232877856, 22234017811, 22234429055, 22234113266,
  22233072083, 22231307109, 22228819864, 22225611875, 22221684633, 22217039591, 22211678163, 22205601725, 22198811569, 22191308996,
  22183095268, 22174171610, 22164539207, 22154199155, 22143152564, 22131400502, 22118943999, 22105784045, 22091921591, 22077357547,
  22062092784, 22046128078, 22029464219, 22012101956, 21994041996, 21975285005, 21955831607, 21935683059, 21914841134, 21893306196,
  21871078681, 21848158866, 21824546982, 21800243336, 21775248068, 21749561273, 21723183731, 21696115438, 21668356342, 21639906343,
  21610765293, 21580932994, 21550409198, 21519193739, 21487286266, 21454686375, 21421393610, 21387407600, 21352727778, 21317353522,
  21281284298, 21244519368, 21207058378, 21168900616, 21130045159, 21090491021, 21050237154, 21009282442, 20967625866, 20925266175,
  20882202050, 20838432100, 20793954862, 20748768970, 20702872807, 20656264679, 20608942809, 20560905603, 20512151253, 20462677463,
  20412482267, 20361563510, 20309918768, 20257545834, 20204442057, 20150605077, 20096031981, 20040720040, 19984666327, 19927867775,
  19870321220, 19812023334, 19752970620, 19693159462, 19632586089, 19571246573, 19509136831, 19446252564, 19382589476, 19318142877,
  19252907869, 19186879334, 19120051917, 19052420011, 18983977747, 18914718965, 18844637203, 18773725670, 18701977308, 18629384560,
  18555939453, 18481633559, 18406457949, 18330403142, 18253459050, 18175614905, 18096859208, 18017179543, 17936562502, 17854993535,
  17772456746, 17688934648, 17604407800, 17518854357, 17432249410, 17344563261, 17256401464, 17167771941, 17078661313, 16989050595,
  16898947730, 16808349836, 16717347609, 16625766748, 16533687540, 16441106972, 16348021992, 16254429504, 16160326371, 16065709410,
  15970575396, 15874915153, 15778731269, 15682020375, 15584779055, 15487003841, 15388691213, 15289831410, 15190427004, 15090474313,
  14989969613, 14888909094, 14787282435, 14685092195, 14582334410, 14479005024, 14375099929, 14270614950, 14165545844, 14059888294,
  13953630986, 13846776394, 13739319979, 13631257122, 13522583123, 13413293201, 13303470262, 13193182684, 13082249129, 12970679209,
  12858452644, 12745563935, 12632022869, 12517808358, 12402914609, 12287430738, 12171255553, 12054382873, 11936806422, 11818519762,
  11699516338, 11579789472, 11459349462, 11338172146, 11216250402, 11093576914, 10970162236, 10845980689, 10721024483, 10595304326,
  10468793280, 10341540537, 10213499239, 10084641131, 9954957207, 9824438189, 9693074581, 9560877493, 9427816014, 9293879862,
  9159058497, 9023341038, 8886738797, 8749217759, 8610766069, 8471371538, 8331055908, 8189790029, 8047508518, 7904251923,
  7759993772, 7614696950, 7468387316, 7321004710, 7172584556, 7023052459, 6872429619, 6720687245, 6567804515, 6413765518,
  6258545981, 6102120427, 5944469958, 5785570940, 5625398874, 5463930035, 5301132112, 5137001069, 4971481575, 4804541801,
  4636148188, 4466265003, 4294854052, 4121875554, 3947285954, 3771039827, 3593087834, 3413388529, 3231870048, 3048470592,
  2863123134, 2675754151, 2486282954, 2294621117, 2100670080, 1904324281, 1705452627, 1503914152, 1299546753, 1092160846,
  881533909, 667394282, 449410186, 227161156, 0]

private def eVec130 : List Nat :=
[0, 9504072, 18973368, 28407603, 37806496, 47169767, 56497139, 65788340, 75043098, 84261144,
  93442213, 102586041, 111692368, 120760936, 129791491, 138783778, 147737550, 156652558, 165528559, 174365310,
  183162572, 191920109, 200637687, 209315076, 217952046, 226548372, 235103832, 243618203, 252091270, 260522816,
  268912629, 277260500, 285566220, 293829587, 302050397, 310228452, 318363555, 326455512, 334504131, 342509223,
  350470603, 358388087, 366261493, 374090644, 381875363, 389615477, 397310815, 404961209, 412566493, 420126504,
  427641081, 435110067, 442533305, 449910642, 457241928, 464527015, 471765756, 478958009, 486103632, 493202488,
  500254440, 507259355, 514217101, 521127550, 527990576, 534806054, 541573863, 548293884, 554965999, 561590094,
  568166057, 574693778, 581173149, 587604065, 593986423, 600320121, 606605061, 612841147, 619028284, 625166382,
  631255349, 637295098, 643285545, 649226605, 655118198, 660960245, 666752669, 672495396, 678188352, 683831467,
  689424674, 694967905, 700461096, 705904185, 711297113, 716639819, 721932250, 727174349, 732366065, 737507348,
  742598149, 747638422, 752628122, 757567207, 762455636, 767293371, 772080373, 776816609, 781502047, 786136659,
  790720419, 795253307, 799735305, 804166399, 808546576, 812875830, 817154154, 821381546, 825558009, 829683545,
  833758163, 837781871, 841754683, 845676615, 849547684, 853367912, 857137322, 860855942, 864523800, 868140928,
  871707359, 875223131, 878688282, 882102855, 885466891, 888780439, 892043546, 895256263, 898418642, 901530739,
  904592611, 907604317, 910565919, 913477478, 916339062, 919150737, 921912573, 924624640, 927287011, 929899762,
  932462968, 934976709, 937441063, 939856114, 942221943, 944538637, 946806281, 949024965, 951194777, 953315810,
  955388155, 957411908, 959387163, 961314018, 963192571, 965022922, 966805171, 968539423, 970225779, 971864346,
  973455229, 974998535, 976494373, 977942853, 979344085, 980698182, 982005255, 983265420, 984478791, 985645485,
  986765617, 987839307, 988866673, 989847835, 990782913, 991672030, 992515307, 993312869, 994064839, 994771342,
  995432503, 996048450, 996619309, 997145208, 997626276, 998062642, 998454437, 998801790, 999104833, 999363697,
  999578516, 999749422, 999876548, 999960029, 1000000000, 999996595, 999949951, 999860202, 999727487, 999551941,
  999333703, 999072910, 998769701, 998424214, 998036588, 997606963, 997135478, 996622274, 996067491, 995471270,
  994833751, 994155077, 993435388, 992674826, 991873534, 991031654, 990149329, 989226700, 988263912, 987261106,
  986218428, 985136019, 984014023, 982852586, 981651849, 980411957, 979133055, 977815443, 976459417, 975065274,
  973633308, 972163807, 970657063, 969113361, 967532985, 965916217, 964263338, 962574625, 960850353, 959090798,
  957296228, 955466915, 953603126, 951705125, 949773175, 947807539, 945808474, 943776239, 941711088, 939613274,
  937483049, 935320663, 933126361, 930900391, 928642995, 926354416, 924034892, 921684663, 919303965, 916893031,
  914452094, 911981386, 909481134, 906951568, 904392911, 901805388, 899189220, 896544629, 893871832, 891171047,
  888442489, 885686372, 882902907, 880092305, 877254775, 874390524, 871499758, 868582679, 865639492, 862670396,
  859675591, 856655275, 853609643, 850538891, 847443213, 844322798, 841177839, 838008523, 834815039, 831597571,
  828356305, 825091424, 821803108, 818491539, 815156896, 811799355, 808419093, 805016285, 801591104, 798143723,
  794674311, 791183039, 787670075, 784135585, 780579735, 777002689, 773404611, 769785663, 766146004, 762485794,
  758805191, 755104353, 751383434, 747642589, 743881972, 740101734, 736302027, 732483000, 728644801, 724787580,
  720911480, 717016649, 713103230, 709171365, 705221198, 701252868, 697266515, 693262278, 689240295, 685200702,
  681143634, 677069227, 672977612, 668868924, 664743292, 660600848, 656441720, 652266038, 648073927, 643865516,
  639640928, 635400289, 631143723, 626871350, 622583294, 618279675, 613960612, 609626224, 605276629, 600911945,
  596532287, 592137770, 587728509, 583304617, 578866207, 574413391, 569960575, 565507759, 561054942, 556602125,
  552149308, 547696491, 543243674, 538790857, 534338040, 529885223, 525432406, 520979589, 516526772, 512073955,
  507621138, 503168321, 498715504, 494262687, 489809870, 485357053, 480904236, 476451419, 471998602, 467545785,
  463092968, 458640151, 454187334, 449734517, 445281700, 440828883, 436376066, 431923249, 427470432, 423017615,
  418564798, 414111981, 409659164, 405206347, 400753530, 396300713, 391847896, 387395079, 382942262, 378489445,
  374036628, 369583811, 365130994, 360678177, 356225360, 351772543, 347319726, 342866909, 338414092, 333961275,
  329508458, 325055641, 320602824, 316150007, 311697190, 307244373, 302791556, 298338739, 293885922, 289433105,
  284980288, 280527471, 276074654, 271621837, 267169020, 262716203, 258263386, 253810569, 249357752, 244904935,
  240452118, 235999301, 231546484, 227093667, 222640850, 218188033, 213735216, 209282399, 204829582, 200376765,
  195923948, 191471131, 187018314, 182565497, 178112680, 173659863, 169207046, 164754229, 160301412, 155848595,
  151395778, 146942961, 142490144, 138037327, 133584510, 129131693, 124678876, 120226059, 115773242, 111320425,
  106867608, 102414791, 97961974, 93509157, 89056340, 84603523, 80150706, 75697889, 71245072, 66792255,
  62339438, 57886621, 53433804, 48980987, 44528170, 40075353, 35622536, 31169719, 26716902, 22264085,
  17811268, 13358451, 8905634, 4452817, 0]

private def u130 : List Nat :=
[0, 178516019, 356312216, 533388575, 709745081, 885381718, 1060298472, 1234495331, 1407972282, 1580729315,
  1752766420, 1924083589, 2094680815, 2264558092, 2433715416, 2602152784, 2769870194, 2936867646, 3103145141, 3268702681,
  3433540270, 3597657915, 3761055622, 3923733400, 4085691259, 4246929210, 4407447267, 4567245445, 4726323759, 4884682228,
  5042320870, 5199239706, 5355438758, 5510918049, 5665677604, 5819717448, 5973037609, 6125638114, 6277518994, 6428680278,
  6579121999, 6728844189, 6877846881, 7026130110, 7173693912, 7320538322, 7466663377, 7612069115, 7756755574, 7900722792,
  8043970809, 8186499664, 8328309396, 8469400045, 8609771652, 8749424256, 8888357897, 9026572614, 9164068447, 9300845435,
  9436903616, 9572243028, 9706863708, 9840765693, 9973949017, 10106413715, 10238159820, 10369187363, 10499496374, 10629086881,
  10757958911, 10886112489, 11013547637, 11140264375, 11266262721, 11391542689, 11516104292, 11639947540, 11763072438, 11885478989,
  12007167191, 12128137040, 12248388527, 12367921639, 12486736357, 12604832660, 12722210519, 12838869901, 12954810768, 13070033074,
  13184536769, 13298321795, 13411388087, 13523735573, 13635364172, 13746273797, 13856464351, 13965935727, 14074687809, 14182720471,
  14290033576, 14396626975, 14502500506, 14607653995, 14712087254, 14815800078, 14918792247, 15021063522, 15122613683, 15223442529,
  15323549875, 15422935552, 15521599408, 15619541306, 15716761130, 15813258775, 15909034150, 16004087179, 16098417800, 16192025964,
  16284911636, 16377074794, 16468515428, 16559233540, 16649229143, 16738502263, 16827052935, 16914881207, 17001987135, 17088370785,
  17174032233, 17258971565, 17343188874, 17426684262, 17509457839, 17591509722, 17672840036, 17753448913, 17833336492, 17912502916,
  17990948337, 18068672910, 18145676796, 18221960161, 18297523175, 18372366013, 18446488852, 18519891874, 18592575268, 18664539237,
  18735783983, 18806309712, 18876116629, 18945204940, 19013574851, 19081226569, 19148160298, 19214376248, 19279874627, 19344655641,
  19408719493, 19472066384, 19534696512, 19596610072, 19657807255, 19718288248, 19778053234, 19837102391, 19895435893, 19953053908,
  20009956598, 20066144119, 20121616621, 20176374250, 20230417146, 20283745439, 20336359252, 20388258698, 20439443881, 20489914897,
  20539671830, 20588714755, 20637043735, 20684658821, 20731560053, 20777747459, 20823221054, 20867980837, 20912026797, 20955358909,
  20997977129, 21039881400, 21081071648, 21121547780, 21161309689, 21200357246, 21238690307, 21276308705, 21313212254, 21349400747,
  21384873955, 21419631627, 21453673487, 21486999235, 21519608545, 21551501065, 21582676416, 21613134189, 21642873946, 21671895220,
  21700197510, 21727780283, 21754642969, 21780784961, 21806205616, 21830904248, 21854880131, 21878132494, 21900660519, 21922463341,
  21943540043, 21963889654, 21983511146, 22002403430, 22020565351, 22037995688, 22054693144, 22070656345, 22085883832, 22100374053,
  22114125357, 22127135984, 22139404051, 22150927542, 22161704287, 22171731942, 22181007953, 22189534442, 22197313577, 22204347406,
  22210637816, 22216186739, 22220996071, 22225068391, 22228404917, 22231007476, 22232877857, 22234017812, 22234429056, 22234113267,
  22233072084, 22231307110, 22228819865, 22225611876, 22221684634, 22217039592, 22211678164, 22205601726, 22198811570, 22191308997,
  22183095269, 22174171611, 22164539208, 22154199156, 22143152565, 22131400503, 22118944000, 22105784046, 22091921592, 22077357548,
  22062092785, 22046128079, 22029464220, 22012101957, 21994041997, 21975285006, 21955831608, 21935683060, 21914841135, 21893306197,
  21871078682, 21848158867, 21824546983, 21800243337, 21775248069, 21749561274, 21723183732, 21696115439, 21668356343, 21639906344,
  21610765294, 21580932995, 21550409199, 21519193740, 21487286267, 21454686376, 21421393611, 21387407601, 21352727779, 21317353523,
  21281284299, 21244519369, 21207058379, 21168900617, 21130045160, 21090491022, 21050237155, 21009282443, 20967625867, 20925266176,
  20882202051, 20838432101, 20793954863, 20748768971, 20702872808, 20656264680, 20608942810, 20560905604, 20512151254, 20462677464,
  20412482268, 20361563511, 20309918769, 20257545835, 20204442058, 20150605078, 20096031982, 20040720041, 19984666328, 19927867776,
  19870321221, 19812023335, 19752970621, 19693159463, 19632586090, 19571246574, 19509136832, 19446252565, 19382589477, 19318142878,
  19252907870, 19186879335, 19120051918, 19052420012, 18983977748, 18914718966, 18844637204, 18773725671, 18701977309, 18629384561,
  18555939454, 18481633560, 18406457950, 18330403143, 18253459051, 18175614906, 18096859209, 18017179544, 17936562503, 17854993536,
  17772456747, 17688934649, 17604407801, 17518854358, 17432249411, 17344563262, 17256401465, 17167771942, 17078661314, 16989050596,
  16898947731, 16808349837, 16717347610, 16625766749, 16533687541, 16441106973, 16348021993, 16254429505, 16160326372, 16065709411,
  15970575397, 15874915154, 15778731270, 15682020376, 15584779056, 15487003842, 15388691214, 15289831411, 15190427005, 15090474314,
  14989969614, 14888909095, 14787282436, 14685092196, 14582334411, 14479005025, 14375099930, 14270614951, 14165545845, 14059888295,
  13953630987, 13846776395, 13739319980, 13631257123, 13522583124, 13413293202, 13303470263, 13193182685, 13082249130, 12970679210,
  12858452645, 12745563936, 12632022870, 12517808359, 12402914610, 12287430739, 12171255554, 12054382874, 11936806423, 11818519763,
  11699516339, 11579789473, 11459349463, 11338172147, 11216250403, 11093576915, 10970162237, 10845980690, 10721024484, 10595304327,
  10468793281, 10341540538, 10213499240, 10084641132, 9954957208, 9824438190, 9693074582, 9560877494, 9427816015, 9293879863,
  9159058498, 9023341039, 8886738798, 8749217760, 8610766070, 8471371539, 8331055909, 8189790030, 8047508519, 7904251924,
  7759993773, 7614696951, 7468387317, 7321004711, 7172584557, 7023052460, 6872429620, 6720687246, 6567804516, 6413765519,
  6258545982, 6102120428, 5944469959, 5785570941, 5625398875, 5463930036, 5301132113, 5137001070, 4971481576, 4804541802,
  4636148189, 4466265004, 4294854053, 4121875555, 3947285955, 3771039828, 3593087835, 3413388530, 3231870049, 3048470593,
  2863123135, 2675754152, 2486282955, 2294621118, 2100670081, 1904324282, 1705452628, 1503914153, 1299546754, 1092160847,
  881533910, 667394283, 449410187, 227161157, 0]

private def c171_out : List Nat :=
[0, 150445347, 300282872, 449512519, 598134237, 746147984, 893553723, 1040351423, 1186541061, 1332122618,
  1477096083, 1621461452, 1765218725, 1908367908, 2050909013, 2192842057, 2334167062, 2474884055, 2614993067, 2754494134,
  2893387298, 3031672603, 3169350099, 3306419839, 3442881881, 3578736286, 3713983119, 3848622449, 3982654349, 4116078894,
  4248896163, 4381106237, 4512709203, 4643705149, 4774094165, 4903876343, 5033051778, 5161620568, 5289582812, 5416938611,
  5543688068, 5669831289, 5795368379, 5920299446, 6044624600, 6168343951, 6291457610, 6413965689, 6535868301, 6657165559,
  6777857577, 6897944469, 7017426350, 7136303334, 7254575535, 7372243067, 7489306044, 7605764579, 7721618785, 7836868773,
  7951514654, 8065556537, 8178994531, 8291828742, 8404059276, 8515686237, 8626709730, 8737129863, 8846946741, 8956160469,
  9064771146, 9172778869, 9280183733, 9386985828, 9493185241, 9598782059, 9703776364, 9808168234, 9911957743, 10015144960,
  10117729949, 10219712770, 10321093478, 10421872122, 10522048747, 10621623391, 10720596088, 10818966865, 10916735743, 11013902737,
  11110467856, 11206431103, 11301792475, 11396551963, 11490709549, 11584265207, 11677218904, 11769570598, 11861320240, 11952467772,
  12043013126, 12132956226, 12222296986, 12311035311, 12399171095, 12486704223, 12573634569, 12659961997, 12745686358, 12830807493,
  12915325231, 12999239387, 13082549766, 13165256157, 13247358338, 13328856072, 13409749108, 13490037181, 13569720009, 13648797295,
  13727268727, 13805133975, 13882392692, 13959044513, 14035089054, 14110525912, 14185354665, 14259574870, 14333186062, 14406187755,
  14478579438, 14550360578, 14621530615, 14692088964, 14762035012, 14831368117, 14900087607, 14968192780, 15035682900, 15102557196,
  15168814861, 15234455049, 15299476873, 15363879403, 15427661662, 15490822623, 15553361207, 15615276276, 15676566631, 15737231005,
  15797268054, 15856676353, 15915454381, 15973600512, 16031112988, 16087993257, 16144242748, 16199862872, 16254855382, 16309222178,
  16362964600, 16416083967, 16468581555, 16520458648, 16571716510, 16622356388, 16672379511, 16721787062, 16770580232, 16818760195,
  16866328105, 16913285098, 16959632265, 17005370653, 17050501342, 17095025449, 17138943963, 17182257828, 17224968078, 17267075702,
  17308581697, 17349487182, 17389793059, 17429500184, 17468609422, 17507121676, 17545037774, 17582358524, 17619084714, 17655217113,
  17690756473, 17725703554, 17760059097, 17793823795, 17826998320, 17859583355, 17891579564, 17922987653, 17953808247, 17984041854,
  18013689027, 18042750298, 18071226728, 18099118350, 18126425668, 18153149165, 18179289303, 18204846524, 18229821248, 18254213875,
  18278024782, 18301254292, 18323902741, 18345970442, 18367457688, 18388364748, 18408691871, 18428439245, 18447607074, 18466195538,
  18484204795, 18501634979, 18518486163, 18534758435, 18550451859, 18565566475, 18580102298, 18594059320, 18607437507, 18620236800,
  18632457074, 18644098220, 18655160102, 18665642559, 18675545402, 18684868417, 18693611874, 18701776442, 18709361727, 18716367391,
  18722792981, 18728638014, 18733902068, 18738584598, 18742685030, 18746203314, 18749138808, 18751490838, 18753258698, 18754441647,
  18755038911, 18755049680, 18754473211, 18753308622, 18751554996, 18749211378, 18746276880, 18742750469, 18738631073, 18733917688,
  18728609158, 18722704623, 18716202953, 18709102859, 18701403007, 18693102017, 18684198461, 18674690984, 18664578058, 18653858105,
  18642529493, 18630590536, 18618039625, 18604874961, 18591094686, 18576696880, 18561679764, 18546041397, 18529779467, 18512891913,
  18495376532, 18477230915, 18458452818, 18439039660, 18418989081, 18398298300, 18376964675, 18354985412, 18332357611, 18309078297,
  18285144368, 18260552592, 18235299646, 18209382086, 18182796347, 18155538744, 18127605425, 18098992536, 18069695923, 18039711269,
  18009034085, 17977659700, 17945583246, 17912799650, 17879303614, 17845089604, 17810151830, 17774484292, 17738080605, 17700934058,
  17663037587, 17624383737, 17584964625, 17544771894, 17503796658, 17462029464, 17419460144, 17376077762, 17331870493, 17286825467,
  17240928580, 17194164209, 17146514860, 17097960642, 17048477619, 16998608526, 16948351632, 16897705197, 16846729060, 16795450467,
  16743774997, 16691700846, 16639221927, 16586340664, 16533055198, 16479363649, 16425264116, 16370750292, 16315824628, 16260485163,
  16204729916, 16148556885, 16091959524, 16034931204, 15977478967, 15919609940, 15861303512, 15802552824, 15743374423, 15683761418,
  15623716348, 15563260902, 15502359305, 15441004413, 15379198718, 15316949647, 15254244995, 15191082332, 15127459190, 15063373091,
  14998821515, 14933807017, 14868327047, 14802373852, 14735944776, 14669042407, 14601664056, 14533817644, 14465489788, 14396661502,
  14327340724, 14257524571, 14187303736, 14116503915, 14045205391, 13973405149, 13901100134, 13828287247, 13754963347, 13681125249,
  13606769724, 13531887593, 13456481441, 13380547896, 13304083537, 13227084894, 13149548443, 13071464418, 12992835389, 12913657670,
  12833927532, 12753641162, 12672788235, 12591371306, 12509386406, 12426829475, 12343696401, 12259983005, 12175685038, 12090798180,
  12005311112, 11919226302, 11832539207, 11745245203, 11657339585, 11568817566, 11479762047, 11390241401, 11300074284, 11209270302,
  11117809170, 11025685382, 10932908720, 10839458088, 10745327687, 10650606627, 10555193709, 10459082745, 10362267452, 10264741385,
  10166497981, 10067530555, 9967849396, 9867430334, 9766266238, 9664349784, 9561691518, 9458265751, 9354064683, 9249099013,
  9143341793, 9036842205, 8929553380, 8821447051, 8712514201, 8602745541, 8492131563, 8380683364, 8268370020, 8155181236,
  8041106457, 7926134789, 7810277527, 7693500643, 7575792264, 7457140184, 7337566128, 7217040927, 7095499180, 6972981415,
  6849461139, 6724901215, 6599327480, 6472679750, 6344993424, 6216194080, 6086302892, 5955291039, 5823137668, 5689826836,
  5555334236, 5419634355, 5282708257, 5144532267, 5005081843, 4864333213, 4722254017, 4578840166, 4434036273, 4287810447,
  4140129064, 3990956318, 3840253937, 3687982055, 3534097025, 3378553319, 3221301486, 3062299953, 2901476716, 2738769819,
  2574112054, 2407429695, 2238641816, 2067659716, 1894384508, 1718710242, 1540505345, 1359628255, 1175916103, 989178279,
  799190831, 605679949, 408310273, 206654175, 0]

private def c172_m0 : List Nat :=
[0, 147602358, 294610435, 441024237, 586843778, 732069074, 876700148, 1020737028, 1164179748, 1307028346,
  1449282865, 1590943353, 1732009862, 1872482449, 2012361174, 2151646102, 2290337300, 2428434840, 2565938798, 2702849252,
  2839166285, 2974889982, 3110020431, 3244557724, 3378501955, 3511853221, 3644611622, 3776777261, 3908350241, 4039330669,
  4169718656, 4299514312, 4428717750, 4557329085, 4685348432, 4812775908, 4939611632, 5065855724, 5191508305, 5316569497,
  5441039423, 5564918206, 5688205970, 5810902840, 5933008940, 6054524396, 6175449332, 6295783874, 6415528146, 6534682273,
  6653246378, 6771220585, 6888605016, 7005399794, 7121605039, 7237220870, 7352247407, 7466684766, 7580533063, 7693792412,
  7806462924, 7918544710, 8030037878, 8140942534, 8251258784, 8360986738, 8470126501, 8578678177, 8686641866, 8794017664,
  8900805664, 9007005955, 9112618621, 9217643746, 9322081409, 9425931685, 9529194643, 9631870347, 9733958857, 9835460228,
  9936374508, 10036701742, 10136441966, 10235595213, 10334161509, 10432140873, 10529533319, 10626338854, 10722557477, 10818189183,
  10913233961, 11007691790, 11101562643, 11194846484, 11287543270, 11379652948, 11471175458, 11562110730, 11652458685, 11742219234,
  11831392280, 11919977716, 12007975423, 12095385272, 12182207126, 12268440834, 12354086235, 12439143156, 12523611412, 12607490804,
  12690781122, 12773482142, 12855593627, 12937115325, 13018046971, 13098388283, 13178138966, 13257298708, 13335867180, 13413844038,
  13491228918, 13568021440, 13644221205, 13719827795, 13794840770, 13869259672, 13943084021, 14016313315, 14088947027, 14160984608,
  14232425483, 14303269050, 14373514680, 14443161716, 14512209471, 14580657227, 14648504232, 14715749701, 14782392812, 14848432704,
  14913868475, 14978699180, 15042923829, 15106541381, 15169550743, 15231950765, 15293740235, 15354917874, 15415482327, 15475432158,
  15534765837, 15593481728, 15651578067, 15709056220, 15765917537, 15822163350, 15877794972, 15932814057, 15987222408, 16041021269,
  16094211865, 16146795379, 16198773002, 16250145906, 16300915246, 16351082159, 16400647739, 16449613088, 16497979289, 16545747409,
  16592918496, 16639493554, 16685473543, 16730859457, 16775652328, 16819853060, 16863462513, 16906481638, 16948911341, 16990752536,
  17032006259, 17072673332, 17112754530, 17152250638, 17191162480, 17229490804, 17267236341, 17304399801, 17340981876, 17376983241,
  17412404580, 17447246560, 17481509797, 17515194890, 17548302448, 17580833061, 17612787363, 17644165905, 17674969125, 17705197504,
  17734851505, 17763932114, 17792439299, 17820373494, 17847735114, 17874524552, 17900742183, 17926388360, 17951463416, 17975967663,
  17999901358, 18023264772, 18046058154, 18068281732, 18089935712, 18111020280, 18131535562, 18151481700, 18170858812, 18189666995,
  18207906323, 18225576809, 18242678481, 18259211344, 18275175380, 18290570546, 18305396775, 18319653976, 18333342034, 18346460769,
  18359010015, 18370989581, 18382399251, 18393238783, 18403507907, 18413206838, 18422336187, 18430895507, 18438884409, 18446302389,
  18453148914, 18459423510, 18465125584, 18470254513, 18474810194, 18478791939, 18482199025, 18485030699, 18487286173, 18488964628,
  18490065208, 18490587124, 18490529449, 18489891222, 18488671444, 18486869183, 18484483364, 18481512872, 18477956660, 18473813532,
  18469082585, 18463762647, 18457852389, 18451350439, 18444255377, 18436565736, 18428280124, 18419396975, 18409914674, 18399831553,
  18389145891, 18377856042, 18365960172, 18353456389, 18340342741, 18326617413, 18312278431, 18297323453, 18281750386, 18265556995,
  18248740842, 18231299653, 18213230818, 18194531948, 18175200235, 18155233011, 18134627454, 18113380639, 18091489565, 18068951107,
  18045762010, 18021918927, 17997418394, 17972256823, 17946430510, 17919935584, 17892768173, 17864924105, 17836399047, 17807188495,
  17777287765, 17746691975, 17715396042, 17683394658, 17650682280, 17617253112, 17583101148, 17548219999, 17512602952, 17476242945,
  17439132525, 17401263815, 17362628466, 17323217603, 17283021786, 17242030867, 17200233932, 17157619185, 17114173789, 17069883680,
  17024733284, 16978705168, 16931779514, 16883932482, 16835701085, 16787083619, 16738078352, 16688683544, 16638959034, 16588932068,
  16538508224, 16487685700, 16436458407, 16384828771, 16332794932, 16280355009, 16227507103, 16174244905, 16120570867, 16066483029,
  16011979408, 15957058003, 15901712269, 15845935575, 15789734965, 15733117565, 15676062763, 15618563702, 15560636928, 15502275550,
  15443482106, 15384278287, 15324628317, 15264525052, 15203970984, 15142973540, 15081520515, 15019609479, 14957237964, 14894403492,
  14831103543, 14767340671, 14703112328, 14638410760, 14573233311, 14507582569, 14441455845, 14374861060, 14307784831, 14240208172,
  14172139021, 14103574495, 14034605286, 13965057091, 13895010194, 13824461579, 13753408190, 13681846930, 13609774657, 13537188186,
  13464084288, 13390453784, 13316299258, 13241617339, 13166404607, 13090657590, 13014372765, 12937540367, 12860162964, 12782236871,
  12703758359, 12624723616, 12545122315, 12464957012, 12384223739, 12302918435, 12221036988, 12138575218, 12055528878, 11971893647,
  11887658205, 11802825022, 11717389553, 11631347176, 11544693185, 11457422793, 11369618901, 11281349882, 11192434391, 11102882036,
  11012672531, 10921800370, 10830275334, 10738076329, 10645197555, 10551728122, 10457566831, 10362707494, 10267143828, 10170869388,
  10073877611, 9976161811, 9877732279, 9778564843, 9678652374, 9577987547, 9476580908, 9374406768, 9271457327, 9167743283,
  9063237689, 8957989728, 8851952529, 8745097827, 8637416604, 8528899571, 8419537220, 8309340648, 8198278930, 8086341772,
  7973518620, 7859798578, 7745192943, 7629667685, 7513210932, 7395810479, 7277488050, 7158214476, 7037924356, 6916658218,
  6794389569, 6671081272, 6546759164, 6421363060, 6294928360, 6167380642, 6038741080, 5908980854, 5778079109, 5646019904,
  5512778931, 5378330677, 5242656206, 5105731843, 4967533045, 4828036042, 4687208473, 4545046249, 4401493982, 4256519782,
  4110090025, 3962168905, 3812718150, 3661697895, 3509064492, 3354772413, 3198772206, 3041022299, 2881450689, 2719995418,
  2556589280, 2391158547, 2223622295, 2053891822, 1881868241, 1707445601, 1530492331, 1350866868, 1168406342, 982920145,
  794184323, 601925068, 405807019, 205402548, 0]

private def c172_out : List Nat :=
[0, 147601831, 294609383, 441022664, 586841686, 732066466, 876697027, 1020733396, 1164175607, 1307023699,
  1449277715, 1590937703, 1732003715, 1872475807, 2012354040, 2151638478, 2290329189, 2428426246, 2565929723, 2702839699,
  2839156257, 2974879481, 3110009460, 3244546286, 3378490052, 3511840857, 3644598800, 3776763983, 3908336510, 4039316487,
  4169704026, 4299499238, 4428702235, 4557313131, 4685332042, 4812759085, 4939594379, 5065838044, 5191490201, 5316550972,
  5441020479, 5564898846, 5688186197, 5810882657, 5932988351, 6054503403, 6175427938, 6295762082, 6415505959, 6534659693,
  6653223409, 6771197229, 6888581277, 7005375674, 7121580541, 7237195998, 7352222163, 7466659153, 7580507084, 7693766070,
  7806436222, 7918517651, 8030010465, 8140914769, 8251230671, 8360958279, 8470097700, 8578649037, 8686612390, 8793987855,
  8900775525, 9006975488, 9112587830, 9217612633, 9322049977, 9425899937, 9529162582, 9631837976, 9733926180, 9835427247,
  9936341226, 10036668161, 10136408090, 10235561045, 10334127052, 10432106130, 10529498293, 10626303547, 10722521893, 10818153325,
  10913197831, 11007655392, 11101525979, 11194809558, 11287506084, 11379615505, 11471137761, 11562072782, 11652420489, 11742180793,
  11831353597, 11919938793, 12007936264, 12095345880, 12182167503, 12268400984, 12354046161, 12439102860, 12523570897, 12607450073,
  12690740178, 12773440988, 12855552266, 12937073760, 13018005204, 13098346318, 13178096805, 13257256354, 13335824636, 13413801306,
  13491186002, 13567978343, 13644177930, 13719784344, 13794797146, 13869215878, 13943040060, 14016269190, 14088902741, 14160940163,
  14232380882, 14303224296, 14373469776, 14443116665, 14512164275, 14580611889, 14648458755, 14715704088, 14782347065, 14848386826,
  14913822469, 14978653049, 15042877576, 15106495009, 15169504255, 15231904163, 15293693522, 15354871052, 15415435400, 15475385128,
  15534718707, 15593434501, 15651530745, 15709008806, 15765870034, 15822115760, 15877747298, 15932766302, 15987174575, 16040973360,
  16094163883, 16146747326, 16198724881, 16250097719, 16300866996, 16351033849, 16400599371, 16449564664, 16497930812, 16545698881,
  16592869920, 16639444932, 16685424877, 16730810750, 16775603582, 16819804278, 16863413698, 16906432792, 16948862466, 16990703634,
  17031957333, 17072624384, 17112705562, 17152201652, 17191113479, 17229441790, 17267187316, 17304350767, 17340932836, 17376934197,
  17412355534, 17447197514, 17481460753, 17515145850, 17548253414, 17580784036, 17612738348, 17644116903, 17674920138, 17705148534,
  17734802554, 17763883184, 17792390392, 17820324612, 17847686259, 17874475727, 17900693389, 17926339599, 17951414690, 17975918974,
  17999852708, 18023216163, 18046009588, 18068233211, 18089887238, 18110971854, 18131487187, 18151433377, 18170810543, 18189618782,
  18207858168, 18225528714, 18242630448, 18259163375, 18275127476, 18290522709, 18305349007, 18319606279, 18333294410, 18346413219,
  18358962540, 18370942184, 18382351933, 18393191545, 18403460752, 18413159767, 18422289202, 18430848609, 18438837600, 18446255671,
  18453102288, 18459376978, 18465079148, 18470208174, 18474763954, 18478745799, 18482152987, 18484984764, 18487240344, 18488918905,
  18490019593, 18490541618, 18490484055, 18489845941, 18488626277, 18486824132, 18484438430, 18481468056, 18477911965, 18473768959,
  18469038135, 18463718321, 18457808189, 18451306366, 18444211433, 18436521923, 18428236443, 18419353428, 18409871262, 18399788277,
  18389102752, 18377813042, 18365917312, 18353413671, 18340300165, 18326574981, 18312236145, 18297281314, 18281708395, 18265515153,
  18248699150, 18231258113, 18213189431, 18194490716, 18175159159, 18155192091, 18134586692, 18113340036, 18091449123, 18068910827,
  18045721893, 18021878974, 17997378606, 17972217202, 17946391057, 17919896300, 17892729059, 17864885162, 17836360276, 17807149898,
  17777249342, 17746653728, 17715357972, 17683356766, 17650644568, 17617215580, 17583063797, 17548182830, 17512565967, 17476206144,
  17439095910, 17401227387, 17362592226, 17323181552, 17282985926, 17241995198, 17200198455, 17157583901, 17114138699, 17069848785,
  17024698585, 16978670667, 16931745212, 16883898379, 16835667182, 16787049915, 16738044847, 16688650238, 16638925927, 16588899160,
  16538475516, 16487653192, 16436426099, 16384796662, 16332763022, 16280323299, 16227475592, 16174213594, 16120539756, 16066452117,
  16011948696, 15957027491, 15901681956, 15845905462, 15789705051, 15733087850, 15676033248, 15618534386, 15560607811, 15502246632,
  15443453388, 15384249768, 15324599997, 15264496931, 15203943062, 15142945817, 15081492991, 15019582154, 14957210838, 14894376565,
  14831076815, 14767314143, 14703085999, 14638384630, 14573207380, 14507556837, 14441430313, 14374835727, 14307759698, 14240183238,
  14172114287, 14103549960, 14034580951, 13965032956, 13894986258, 13824437842, 13753384653, 13681823592, 13609751518, 13537165246,
  13464061547, 13390431242, 13316276916, 13241595197, 13166382664, 13090635847, 13014351222, 12937519023, 12860141820, 12782215927,
  12703737615, 12624703071, 12545101970, 12464936867, 12384203793, 12302898689, 12221017442, 12138555872, 12055509731, 11971874699,
  11887639457, 11802806473, 11717371204, 11631329026, 11544675234, 11457405041, 11369601348, 11281332528, 11192417237, 11102865081,
  11012655775, 10921783814, 10830258978, 10738060172, 10645181597, 10551712364, 10457551272, 10362692134, 10267128667, 10170854426,
  10073862848, 9976147248, 9877717915, 9778550679, 9678638410, 9577973782, 9476567342, 9374393401, 9271444159, 9167730315,
  9063224921, 8957977159, 8851940160, 8745085657, 8637404634, 8528887801, 8419525649, 8309329276, 8198267758, 8086330800,
  7973507847, 7859788005, 7745182570, 7629657512, 7513200959, 7395800705, 7277478475, 7158205101, 7037915180, 6916649241,
  6794380791, 6671072693, 6546750784, 6421354880, 6294920380, 6167372862, 6038733500, 5908973473, 5778071928, 5646012922,
  5512772149, 5378324094, 5242649822, 5105725659, 4967527061, 4828030257, 4687202888, 4545040863, 4401488796, 4256514796,
  4110085239, 3962164319, 3812713764, 3661693708, 3509060504, 3354768624, 3198768617, 3041018910, 2881447499, 2719992428,
  2556586489, 2391155956, 2223619903, 2053889629, 1881866247, 1707443807, 1530490736, 1350865472, 1168405146, 982919148,
  794183526, 601924470, 405806620, 205402348, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 494 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 364 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 91017111 91722670 1000000 tailC_130_1024 364 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 228642144513 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    228642144513 * 705559 ^ 80 ≤ 1 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 494, (runPrimalTours 494 130 1024 80 (gsInitList180 494)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 494) (b := 130) (epsP := 1024) (s_sub_b := 364) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 91017111) (bp := 91722670) (p := 705559) (q := 1000000)
    (D := 1000000000) (A := 228642144513) (B := 1) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c171_all : runPrimalTours 494 171 44000 5 u130 = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 323) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 494 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 322) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 494 172 44000 10 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 322) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 494 172 44000 24 c171_out = c172_out := by
  have ha0 : runPrimalTours 494 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 494 172 44000 24 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 494 172 44000 t c171_out) (show (24 : Nat) = 14 + 10 from rfl)).trans
      ((runPrimalTours_add 494 172 44000 14 10 c171_out).trans
        ((congrArg (runPrimalTours 494 172 44000 10) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 494 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 494 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 147601830 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 494 W14_D_FIN W14_EPS_172 (runCone 494 w14OuterCone c172_out) = 147601830 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 147601830 D24 (813602 * 813602) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 494 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 494 494 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 494 494 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 494, (gsSchedUQ24_180 494 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 494 w14OuterStages = (runPrimalTours 494 172 W14_EPS_172 24 (runPrimalTours 494 171 W14_EPS_172 5 (runPrimalTours 494 130 W14_EPS_PRE 80 (gsInitList180 494)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 494 w14OuterStages = (runPrimalTours 494 172 44000 24 (runPrimalTours 494 171 44000 5 (runPrimalTours 494 130 1024 80 (gsInitList180 494)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 494, (runPrimalTours 494 171 44000 5 (runPrimalTours 494 130 1024 80 (gsInitList180 494))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 24 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 494 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 494) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 494) (le_refl 494)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 494) (le_refl 494)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 147601830 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 494 W14_D_FIN W14_EPS_172
            (runCone 494 w14OuterCone (gsSchedUQ24_180 494 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 494 W14_D_FIN W14_EPS_172 (runCone 494 w14OuterCone c172_out) := hmono_n
      _ = 147601830 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((147601830 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((813602 * 813602 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
