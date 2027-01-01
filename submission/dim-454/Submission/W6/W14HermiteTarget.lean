import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 454` Hermite Multiplier (`gamma = 573420 / 10000 = 57.342000`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x24` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `135862993` (`gamma_exact = 57.341964 <= 57.342000`).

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
def W14_GAMMA_NUM : Nat := 573420
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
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
[0, 1144227264, 2283402752, 3417526464, 4546598400, 5670618560, 6789586944, 7903503552, 9012368384, 10116181440,
  11214942720, 12308652224, 13397309952, 14480915904, 15559470080, 16632972480, 17701423104, 18764821952, 19823169024, 20876464320,
  21924707840, 22967899584, 24006039552, 25039127744, 26067164160, 27090148800, 28108081664, 29120962752, 30128792064, 31131569600,
  32129295360, 33121969344, 34109591552, 35092161984, 36069680640, 37042147520, 38009562624, 38971925952, 39929237504, 40881497280,
  41828705280, 42770861504, 43707965952, 44640018624, 45567019520, 46488968640, 47405865984, 48317711552, 49224505344, 50126247360,
  51022937600, 51914576064, 52801162752, 53682697664, 54559180800, 55430612160, 56296991744, 57158319552, 58014595584, 58865819840,
  59711992320, 60553113024, 61389181952, 62220199104, 63046164480, 63867078080, 64682939904, 65493749952, 66299508224, 67100214720,
  67895869440, 68686472384, 69472023552, 70252522944, 71027970560, 71798366400, 72563710464, 73324002752, 74079243264, 74829432000,
  75574568960, 76314654144, 77049687552, 77779669184, 78504599040, 79224477120, 79939303424, 80649077952, 81353800704, 82053471680,
  82748090880, 83437658304, 84122173952, 84801637824, 85476049920, 86145410240, 86809718784, 87468975552, 88123180544, 88772333760,
  89416435200, 90055484864, 90689482752, 91318428864, 91942323200, 92561165760, 93174956544, 93783695552, 94387382784, 94986018240,
  95579601920, 96168133824, 96751613952, 97330042304, 97903418880, 98471743680, 99035016704, 99593237952, 100146407424, 100694525120,
  101237591040, 101775605184, 102308567552, 102836478144, 103359336960, 103877144000, 104389899264, 104897602752, 105400254464, 105897854400,
  106390402560, 106877898944, 107360343552, 107837736384, 108310077440, 108777366720, 109239604224, 109696789952, 110148923904, 110596006080,
  111038036480, 111475015104, 111906941952, 112333817024, 112755640320, 113172411840, 113584131584, 113990799552, 114392415744, 114788980160,
  115180492800, 115566953664, 115948362752, 116324720064, 116696025600, 117062279360, 117423481344, 117779631552, 118130729984, 118476776640,
  118817771520, 119153714624, 119484605952, 119810445504, 120131233280, 120446969280, 120757653504, 121063285952, 121363866624, 121659395520,
  121949872640, 122235297984, 122515671552, 122790993344, 123061263360, 123326481600, 123586648064, 123841762752, 124091825664, 124336836800,
  124576796160, 124811703744, 125041559552, 125266363584, 125486115840, 125700816320, 125910465024, 126115061952, 126314607104, 126509100480,
  126698542080, 126882931904, 127062269952, 127236556224, 127405790720, 127569973440, 127729104384, 127883183552, 128032210944, 128176186560,
  128315110400, 128448982464, 128577802752, 128701571264, 128820288000, 128933952960, 129042566144, 129146127552, 129244637184, 129338095040,
  129426501120, 129509855424, 129588157952, 129661408704, 129729607680, 129792754880, 129850850304, 129903893952, 129951885824, 129994825920,
  130032714240, 130065550784, 130093335552, 130116068544, 130133749760, 130146379200, 130153956864, 130156482752, 130153956864, 130146379200,
  130133749760, 130116068544, 130093335552, 130065550784, 130032714240, 129994825920, 129951885824, 129903893952, 129850850304, 129792754880,
  129729607680, 129661408704, 129588157952, 129509855424, 129426501120, 129338095040, 129244637184, 129146127552, 129042566144, 128933952960,
  128820288000, 128701571264, 128577802752, 128448982464, 128315110400, 128176186560, 128032210944, 127883183552, 127729104384, 127569973440,
  127405790720, 127236556224, 127062269952, 126882931904, 126698542080, 126509100480, 126314607104, 126115061952, 125910465024, 125700816320,
  125486115840, 125266363584, 125041559552, 124811703744, 124576796160, 124336836800, 124091825664, 123841762752, 123586648064, 123326481600,
  123061263360, 122790993344, 122515671552, 122235297984, 121949872640, 121659395520, 121363866624, 121063285952, 120757653504, 120446969280,
  120131233280, 119810445504, 119484605952, 119153714624, 118817771520, 118476776640, 118130729984, 117779631552, 117423481344, 117062279360,
  116696025600, 116324720064, 115948362752, 115566953664, 115180492800, 114788980160, 114392415744, 113990799552, 113584131584, 113172411840,
  112755640320, 112333817024, 111906941952, 111475015104, 111038036480, 110596006080, 110148923904, 109696789952, 109239604224, 108777366720,
  108310077440, 107837736384, 107360343552, 106877898944, 106390402560, 105897854400, 105400254464, 104897602752, 104389899264, 103877144000,
  103359336960, 102836478144, 102308567552, 101775605184, 101237591040, 100694525120, 100146407424, 99593237952, 99035016704, 98471743680,
  97903418880, 97330042304, 96751613952, 96168133824, 95579601920, 94986018240, 94387382784, 93783695552, 93174956544, 92561165760,
  91942323200, 91318428864, 90689482752, 90055484864, 89416435200, 88772333760, 88123180544, 87468975552, 86809718784, 86145410240,
  85476049920, 84801637824, 84122173952, 83437658304, 82748090880, 82053471680, 81353800704, 80649077952, 79939303424, 79224477120,
  78504599040, 77779669184, 77049687552, 76314654144, 75574568960, 74829432000, 74079243264, 73324002752, 72563710464, 71798366400,
  71027970560, 70252522944, 69472023552, 68686472384, 67895869440, 67100214720, 66299508224, 65493749952, 64682939904, 63867078080,
  63046164480, 62220199104, 61389181952, 60553113024, 59711992320, 58865819840, 58014595584, 57158319552, 56296991744, 55430612160,
  54559180800, 53682697664, 52801162752, 51914576064, 51022937600, 50126247360, 49224505344, 48317711552, 47405865984, 46488968640,
  45567019520, 44640018624, 43707965952, 42770861504, 41828705280, 40881497280, 39929237504, 38971925952, 38009562624, 37042147520,
  36069680640, 35092161984, 34109591552, 33121969344, 32129295360, 31131569600, 30128792064, 29120962752, 28108081664, 27090148800,
  26067164160, 25039127744, 24006039552, 22967899584, 21924707840, 20876464320, 19823169024, 18764821952, 17701423104, 16632972480,
  15559470080, 14480915904, 13397309952, 12308652224, 11214942720, 10116181440, 9012368384, 7903503552, 6789586944, 5670618560,
  4546598400, 3417526464, 2283402752, 1144227264, 0]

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
[0, 164213648, 327707798, 490482485, 652537745, 813873613, 974490126, 1134387322, 1293565239, 1452023915,
  1609763390, 1766783703, 1923084893, 2078667000, 2233530065, 2387674127, 2541099226, 2693805401, 2845792692, 2997061138,
  3147610777, 3297441647, 3446553786, 3594947229, 3742622011, 3889578167, 4035815730, 4181334731, 4326135200, 4470217165,
  4613580653, 4756225689, 4898152295, 5039360491, 5179850295, 5319621722, 5458674784, 5597009490, 5734625846, 5871523855,
  6007703516, 6143164823, 6277907768, 6411932338, 6545238515, 6677826276, 6809695593, 6940846433, 7071278758, 7200992522,
  7329987675, 7458264159, 7585821909, 7712660853, 7838780911, 7964181994, 8088864006, 8212826840, 8336070380, 8458594500,
  8580399063, 8701483920, 8821848910, 8941493858, 9060418575, 9178622857, 9296106484, 9412869217, 9528910837, 9644231141,
  9758829945, 9872707080, 9985862394, 10098295750, 10210007032, 10320996135, 10431262968, 10540807455, 10649629534, 10757729156,
  10865106286, 10971760902, 11077692994, 11182902564, 11287389625, 11391154203, 11494196333, 11596516063, 11698113449, 11798988557,
  11899141464, 11998572254, 12097281021, 12195267867, 12292532902, 12389076243, 12484898015, 12579998350, 12674377387, 12768035270,
  12860972149, 12953188180, 13044683525, 13135458349, 13225512822, 13314847118, 13403461415, 13491355895, 13578530747, 13664986174,
  13750722379, 13835739566, 13920037941, 14003617710, 14086479079, 14168622255, 14250047442, 14330754850, 14410744687, 14490017159,
  14568572469, 14646410818, 14723532404, 14799937422, 14875626063, 14950598514, 15024854958, 15098395573, 15171220533, 15243330006,
  15314724154, 15385403134, 15455367095, 15524616183, 15593150537, 15660970288, 15728075559, 15794466463, 15860143104, 15925105578,
  15989353970, 16052888354, 16115708792, 16177815336, 16239208027, 16299886892, 16359851945, 16419103186, 16477640604, 16535464174,
  16592573852, 16648969581, 16704651287, 16759618877, 16813872244, 16867411259, 16920235778, 16972345634, 17023740641, 17074420593,
  17124385260, 17173634390, 17222167708, 17269984914, 17317085682, 17363469660, 17409136469, 17454085700, 17498316915, 17541829647,
  17584623395, 17626697626, 17668051770, 17708685221, 17748597334, 17787787424, 17826254765, 17863998586, 17901018069, 17937312349,
  17972880509, 18007721579, 18041834529, 18075218271, 18107871651, 18139793446, 18170982360, 18201437019, 18231155964, 18260137643,
  18288380405, 18315882490, 18342642015, 18368656964, 18393925167, 18418444281, 18442211750, 18465229697, 18487500290, 18509025577,
  18529807445, 18549847826, 18569148616, 18587712394, 18605540379, 18622634396, 18638996235, 18654627649, 18669530351, 18683706020,
  18697156295, 18709882779, 18721886992, 18733170461, 18743734677, 18753581093, 18762711123, 18771126144, 18778827446, 18785816331,
  18792094061, 18797661861, 18802520916, 18806672323, 18810117190, 18812856586, 18814891541, 18816223045, 18816852049, 18816779463,
  18816006158, 18814532911, 18812360511, 18809489706, 18805921204, 18801655671, 18796693731, 18791036641, 18784686174, 18777642694,
  18769906637, 18761478280, 18752357855, 18742545667, 18732041857, 18720846520, 18708960436, 18696383601, 18683115963, 18669157422,
  18654507830, 18639166989, 18623134651, 18606410650, 18588994635, 18570886202, 18552084896, 18532590344, 18512401980, 18491519183,
  18469941417, 18447667945, 18424698413, 18401032109, 18376668110, 18351605431, 18325843022, 18299379769, 18272214651, 18244346419,
  18215773752, 18186495260, 18156509480, 18125815046, 18094410342, 18062293672, 18029463260, 17995917512, 17961654620, 17926672288,
  17890968550, 17854541251, 17817387967, 17779506491, 17740894172, 17701548650, 17661467012, 17620646529, 17579084274, 17536777180,
  17493722083, 17449915655, 17405354399, 17360034699, 17313952784, 17267104726, 17219486442, 17171093634, 17121922004, 17071966863,
  17021223313, 16969686236, 16917350277, 16864209829, 16810259023, 16755491699, 16699901395, 16643481320, 16586224416, 16528123127,
  16469169478, 16409355042, 16348670890, 16287107541, 16224654907, 16161302220, 16097037982, 16031849775, 15965724192, 15898646683,
  15830601352, 15761570712, 15691535322, 15620473338, 15548359849, 15475165158, 15401494819, 15327356754, 15252737584, 15177618325,
  15102006918, 15025900482, 14949389713, 14872300310, 14794712560, 14716623450, 14638029928, 14558928898, 14479317223, 14399191720,
  14318549164, 14237380379, 14155687953, 14073468517, 13990718655, 13907434899, 13823613730, 13739245385, 13654332437, 13568871205,
  13482857963, 13396288902, 13309153701, 13221454919, 13133188592, 13044350665, 12954937029, 12864943508, 12774365860, 12683199768,
  12591433919, 12499070785, 12406105828, 12312534429, 12218351888, 12123553424, 12028221943, 11932425823, 11835983726, 11738905264,
  11641170158, 11542772907, 11443723299, 11344000246, 11243597955, 11142605542, 11040921815, 10938540593, 10835455600, 10731660398,
  10627148432, 10521913025, 10415964474, 10309278616, 10201848330, 10093666300, 9984743081, 9875052992, 9764588244, 9653359545,
  9541339957, 9428578673, 9315028834, 9200662184, 9085469718, 8969442158, 8852570008, 8734864378, 8616294357, 8496849663,
  8376519756, 8255293755, 8133182972, 8010153393, 7886193161, 7761290088, 7635465916, 7508691495, 7380901442, 7252136305,
  7122369612, 6991564248, 6859746072, 6726854924, 6592926228, 6457885589, 6321754207, 6184503292, 6046112020, 5906564481,
  5765836402, 5623902306, 5480743295, 5336335735, 5190655127, 5043677746, 4895371281, 4745731696, 4594703660, 4442255344,
  4288353190, 4132961464, 3976041971, 3817554931, 3657456789, 3495702120, 3332241585, 3167033738, 3000006715, 2831098718,
  2660242718, 2487365193, 2312385454, 2135215076, 1955755497, 1773901157, 1589520961, 1402473944, 1212598004, 1019703555,
  823568076, 623919907, 420427270, 212669698, 0]

private def eVec130 : List Nat :=
[0, 10688280, 21330057, 31924984, 42472719, 52972922, 63425258, 73829396, 84185008, 94491772,
  104749367, 114957478, 125115792, 135224003, 145281806, 155288900, 165244989, 175149781, 185002987, 194804320,
  204553502, 214250252, 223894299, 233485372, 243023203, 252507532, 261938098, 271314647, 280636927, 289904690,
  299117691, 308275690, 317378450, 326425736, 335417320, 344352975, 353232478, 362055609, 370822153, 379531897,
  388184632, 396780153, 405318259, 413798749, 422221430, 430586110, 438892599, 447140713, 455330271, 463461093,
  471533006, 479545836, 487499415, 495393579, 503228164, 511003013, 518717969, 526372880, 533967597, 541501973,
  548975866, 556389134, 563741643, 571033257, 578263845, 585433281, 592541438, 599588197, 606573439, 613497055,
  620358938, 627158989, 633897113, 640573218, 647187222, 653739044, 660228608, 666655844, 673020688, 679323079,
  685562959, 691740279, 697854990, 703907051, 709896422, 715823071, 721686967, 727488084, 733226402, 738901902,
  744514572, 750064402, 755551387, 760975523, 766336814, 771635266, 776870886, 782043688, 787153689, 792200908,
  797185369, 802107097, 806966123, 811762481, 816496205, 821167337, 825775918, 830321993, 834805613, 839226828,
  843585692, 847882263, 852116602, 856288770, 860398835, 864446863, 868432926, 872357098, 876219453, 880020072,
  883759035, 887436425, 891052327, 894606831, 898100027, 901532006, 904902864, 908212698, 911461606, 914649691,
  917777055, 920843803, 923850043, 926795884, 929681436, 932506813, 935272130, 937977503, 940623050, 943208891,
  945735149, 948201945, 950609407, 952957659, 955246830, 957477051, 959648451, 961761164, 963815324, 965811066,
  967748528, 969627847, 971449163, 973212617, 974918351, 976566508, 978157233, 979690672, 981166972, 982586280,
  983948746, 985254520, 986503754, 987696599, 988833208, 989913737, 990938341, 991907175, 992820397, 993678164,
  994480636, 995227971, 995920332, 996557878, 997140772, 997669176, 998143255, 998563172, 998929093, 999241182,
  999499606, 999704532, 999856128, 999954561, 1000000000, 999992614, 999932574, 999820048, 999655209, 999438226,
  999169272, 998848519, 998476140, 998052307, 997577193, 997050973, 996473820, 995846127, 995168281, 994440670,
  993663675, 992837676, 991963051, 991040174, 990069415, 989051143, 987985724, 986873519, 985714890, 984510193,
  983259782, 981964010, 980623225, 979237773, 977807997, 976334240, 974816839, 973256130, 971652446, 970006118,
  968317473, 966586838, 964814534, 963000884, 961146204, 959250811, 957315017, 955339133, 953323468, 951268328,
  949174016, 947040834, 944869081, 942659053, 940411045, 938125349, 935802255, 933442050, 931045021, 928611449,
  926141617, 923635804, 921094285, 918517336, 915905230, 913258236, 910576624, 907860658, 905110605, 902326725,
  899509279, 896658526, 893774721, 890858119, 887908972, 884927530, 881914042, 878868754, 875791912, 872683756,
  869544530, 866374471, 863173816, 859942802, 856681661, 853390625, 850069925, 846719788, 843340441, 839932109,
  836495014, 833029378, 829535420, 826013359, 822463410, 818885787, 815280705, 811648374, 807989003, 804302801,
  800589974, 796850726, 793085262, 789293783, 785476488, 781633577, 777765246, 773871691, 769953106, 766009684,
  762041616, 758049090, 754032296, 749991420, 745926647, 741838162, 737726146, 733590780, 729432245, 725250717,
  721046375, 716819394, 712569948, 708298209, 704004350, 699688539, 695350947, 690991741, 686611086, 682209149,
  677786092, 673342078, 668877269, 664391824, 659885902, 655359660, 650813255, 646246843, 641660576, 637054608,
  632429090, 627784172, 623120004, 618436734, 613734509, 609013475, 604292441, 599571407, 594850373, 590129339,
  585408305, 580687271, 575966237, 571245203, 566524169, 561803135, 557082101, 552361067, 547640033, 542918999,
  538197965, 533476931, 528755897, 524034863, 519313829, 514592795, 509871761, 505150727, 500429693, 495708659,
  490987625, 486266591, 481545557, 476824523, 472103489, 467382455, 462661421, 457940387, 453219353, 448498319,
  443777285, 439056251, 434335217, 429614183, 424893149, 420172115, 415451080, 410730045, 406009010, 401287975,
  396566940, 391845905, 387124870, 382403835, 377682800, 372961765, 368240730, 363519695, 358798660, 354077625,
  349356590, 344635555, 339914520, 335193485, 330472450, 325751415, 321030380, 316309345, 311588310, 306867275,
  302146240, 297425205, 292704170, 287983135, 283262100, 278541065, 273820030, 269098995, 264377960, 259656925,
  254935890, 250214855, 245493820, 240772785, 236051750, 231330715, 226609680, 221888645, 217167610, 212446575,
  207725540, 203004505, 198283470, 193562435, 188841400, 184120365, 179399330, 174678295, 169957260, 165236225,
  160515190, 155794155, 151073120, 146352085, 141631050, 136910015, 132188980, 127467945, 122746910, 118025875,
  113304840, 108583805, 103862770, 99141735, 94420700, 89699665, 84978630, 80257595, 75536560, 70815525,
  66094490, 61373455, 56652420, 51931385, 47210350, 42489315, 37768280, 33047245, 28326210, 23605175,
  18884140, 14163105, 9442070, 4721035, 0]

private def u130 : List Nat :=
[0, 164213649, 327707799, 490482486, 652537746, 813873614, 974490127, 1134387323, 1293565240, 1452023916,
  1609763391, 1766783704, 1923084894, 2078667001, 2233530066, 2387674128, 2541099227, 2693805402, 2845792693, 2997061139,
  3147610778, 3297441648, 3446553787, 3594947230, 3742622012, 3889578169, 4035815732, 4181334733, 4326135202, 4470217167,
  4613580655, 4756225691, 4898152297, 5039360493, 5179850297, 5319621724, 5458674786, 5597009492, 5734625848, 5871523857,
  6007703518, 6143164825, 6277907770, 6411932340, 6545238517, 6677826278, 6809695595, 6940846435, 7071278760, 7200992524,
  7329987677, 7458264161, 7585821911, 7712660855, 7838780914, 7964181997, 8088864009, 8212826843, 8336070383, 8458594503,
  8580399066, 8701483923, 8821848913, 8941493861, 9060418578, 9178622860, 9296106487, 9412869220, 9528910840, 9644231144,
  9758829948, 9872707083, 9985862397, 10098295753, 10210007035, 10320996138, 10431262971, 10540807458, 10649629537, 10757729159,
  10865106289, 10971760905, 11077692997, 11182902567, 11287389628, 11391154206, 11494196336, 11596516066, 11698113452, 11798988560,
  11899141467, 11998572258, 12097281025, 12195267871, 12292532906, 12389076247, 12484898019, 12579998354, 12674377391, 12768035274,
  12860972153, 12953188184, 13044683529, 13135458353, 13225512826, 13314847122, 13403461419, 13491355899, 13578530751, 13664986178,
  13750722383, 13835739570, 13920037945, 14003617714, 14086479083, 14168622259, 14250047446, 14330754854, 14410744691, 14490017163,
  14568572473, 14646410822, 14723532408, 14799937426, 14875626067, 14950598518, 15024854962, 15098395577, 15171220537, 15243330010,
  15314724158, 15385403138, 15455367099, 15524616187, 15593150541, 15660970292, 15728075563, 15794466467, 15860143108, 15925105582,
  15989353974, 16052888358, 16115708796, 16177815340, 16239208031, 16299886896, 16359851949, 16419103190, 16477640608, 16535464178,
  16592573856, 16648969585, 16704651291, 16759618881, 16813872248, 16867411263, 16920235782, 16972345638, 17023740645, 17074420597,
  17124385264, 17173634394, 17222167712, 17269984918, 17317085686, 17363469664, 17409136473, 17454085704, 17498316919, 17541829651,
  17584623399, 17626697630, 17668051774, 17708685225, 17748597338, 17787787428, 17826254769, 17863998590, 17901018073, 17937312353,
  17972880513, 18007721583, 18041834533, 18075218275, 18107871655, 18139793450, 18170982364, 18201437023, 18231155968, 18260137647,
  18288380409, 18315882494, 18342642019, 18368656968, 18393925171, 18418444285, 18442211754, 18465229701, 18487500294, 18509025581,
  18529807449, 18549847830, 18569148620, 18587712398, 18605540383, 18622634400, 18638996239, 18654627653, 18669530355, 18683706024,
  18697156299, 18709882783, 18721886996, 18733170465, 18743734681, 18753581097, 18762711127, 18771126148, 18778827450, 18785816335,
  18792094065, 18797661865, 18802520920, 18806672327, 18810117194, 18812856590, 18814891545, 18816223049, 18816852053, 18816779467,
  18816006162, 18814532915, 18812360515, 18809489710, 18805921208, 18801655675, 18796693735, 18791036645, 18784686178, 18777642698,
  18769906641, 18761478284, 18752357859, 18742545671, 18732041861, 18720846524, 18708960440, 18696383605, 18683115967, 18669157426,
  18654507834, 18639166993, 18623134655, 18606410654, 18588994639, 18570886206, 18552084900, 18532590348, 18512401984, 18491519187,
  18469941421, 18447667949, 18424698417, 18401032113, 18376668114, 18351605435, 18325843026, 18299379773, 18272214655, 18244346423,
  18215773756, 18186495264, 18156509484, 18125815050, 18094410346, 18062293676, 18029463264, 17995917516, 17961654624, 17926672292,
  17890968554, 17854541255, 17817387971, 17779506495, 17740894176, 17701548654, 17661467016, 17620646533, 17579084278, 17536777184,
  17493722087, 17449915659, 17405354403, 17360034702, 17313952787, 17267104729, 17219486445, 17171093637, 17121922007, 17071966866,
  17021223316, 16969686239, 16917350280, 16864209832, 16810259026, 16755491702, 16699901398, 16643481323, 16586224419, 16528123130,
  16469169481, 16409355045, 16348670893, 16287107544, 16224654910, 16161302223, 16097037985, 16031849778, 15965724195, 15898646686,
  15830601355, 15761570715, 15691535325, 15620473341, 15548359852, 15475165161, 15401494822, 15327356757, 15252737587, 15177618328,
  15102006921, 15025900485, 14949389716, 14872300313, 14794712563, 14716623453, 14638029931, 14558928901, 14479317226, 14399191723,
  14318549167, 14237380382, 14155687956, 14073468520, 13990718658, 13907434902, 13823613733, 13739245388, 13654332440, 13568871207,
  13482857965, 13396288904, 13309153703, 13221454921, 13133188594, 13044350667, 12954937031, 12864943510, 12774365862, 12683199770,
  12591433921, 12499070787, 12406105830, 12312534431, 12218351890, 12123553426, 12028221945, 11932425825, 11835983728, 11738905266,
  11641170160, 11542772909, 11443723301, 11344000248, 11243597957, 11142605544, 11040921817, 10938540595, 10835455602, 10731660400,
  10627148434, 10521913027, 10415964476, 10309278618, 10201848332, 10093666302, 9984743083, 9875052994, 9764588246, 9653359547,
  9541339959, 9428578675, 9315028836, 9200662186, 9085469720, 8969442160, 8852570010, 8734864380, 8616294359, 8496849665,
  8376519758, 8255293757, 8133182973, 8010153394, 7886193162, 7761290089, 7635465917, 7508691496, 7380901443, 7252136306,
  7122369613, 6991564249, 6859746073, 6726854925, 6592926229, 6457885590, 6321754208, 6184503293, 6046112021, 5906564482,
  5765836403, 5623902307, 5480743296, 5336335736, 5190655128, 5043677747, 4895371282, 4745731697, 4594703661, 4442255345,
  4288353191, 4132961465, 3976041972, 3817554932, 3657456790, 3495702121, 3332241586, 3167033739, 3000006716, 2831098719,
  2660242719, 2487365194, 2312385455, 2135215077, 1955755498, 1773901158, 1589520962, 1402473945, 1212598005, 1019703556,
  823568077, 623919908, 420427271, 212669699, 0]

private def c172_m0 : List Nat :=
[0, 135864516, 271138008, 405820599, 539912415, 673413580, 806324219, 938644458, 1070374421, 1201514232,
  1332064015, 1462023894, 1591393991, 1720174428, 1848365326, 1975966804, 2102978981, 2229401974, 2355235899, 2480480869,
  2605136996, 2729204391, 2852683161, 2975573412, 3097875251, 3219588787, 3340714127, 3461251373, 3581200626, 3700561981,
  3819335532, 3937521367, 4055119571, 4172130227, 4288553414, 4404389207, 4519637676, 4634298885, 4748372893, 4861859755,
  4974759520, 5087072231, 5198797927, 5309936639, 5420488393, 5530453209, 5639831100, 5748622072, 5856826126, 5964443257,
  6071473452, 6177916692, 6283772949, 6389042188, 6493724364, 6597819426, 6701327313, 6804247955, 6906581274, 7008327181,
  7109485578, 7210056357, 7310039401, 7409434581, 7508241758, 7606460783, 7704091494, 7801133718, 7897587270, 7993451952,
  8088727553, 8183413849, 8277510604, 8371017565, 8463934467, 8556261028, 8647996953, 8739141930, 8829695631, 8919657711,
  9009027807, 9097805538, 9185990505, 9273582290, 9360580454, 9446984538, 9532794062, 9618008524, 9702627398, 9786650134,
  9870076157, 9952904865, 10035135630, 10116767794, 10197800670, 10278233540, 10358065653, 10437296223, 10515924428, 10593949407,
  10671370259, 10748186039, 10824395755, 10899998368, 10974992785, 11049377855, 11123152367, 11196315040, 11268864521, 11340799373,
  11412118067, 11482818967, 11552900307, 11622363455, 11691209760, 11759440555, 11827057153, 11894061207, 11960454521, 12026238338,
  12091413884, 12155982342, 12219944903, 12283302739, 12346057005, 12408208838, 12469759331, 12530709587, 12591060690, 12650813705,
  12709969681, 12768529622, 12826494488, 12883865274, 12940643011, 12996828603, 13052422911, 13107426885, 13161841431, 13215667464,
  13268906019, 13321557918, 13373623936, 13425104859, 13476001511, 13526314640, 13576044975, 13625193228, 13673760091, 13721746239,
  13769152356, 13815979108, 13862227112, 13907896966, 13952989280, 13997504645, 14041443693, 14084806976, 14127594932, 14169808043,
  14211446770, 14252512101, 14293004003, 14332922910, 14372269236, 14411043376, 14449245704, 14486876573, 14523936317, 14560425247,
  14596343620, 14631691707, 14666469758, 14700678000, 14734316640, 14767385863, 14799885796, 14831816580, 14863178333, 14893971153,
  14924195113, 14953850227, 14982936523, 15011454006, 15039402657, 15066782433, 15093593268, 15119835072, 15145507728, 15170611056,
  15195144891, 15219109043, 15242503294, 15265327403, 15287581100, 15309264600, 15330378514, 15350922395, 15370895854, 15390298387,
  15409129461, 15427388602, 15445075218, 15462188684, 15478728899, 15494695173, 15510086785, 15524902981, 15539142974, 15552805943,
  15565891034, 15578397457, 15590324286, 15601670559, 15612435277, 15622617509, 15632216179, 15641230172, 15649658442, 15657499793,
  15664753320, 15671417853, 15677492063, 15682974577, 15687863976, 15692158793, 15695857635, 15698958937, 15701461084, 15703362407,
  15704661186, 15705355775, 15705444340, 15704924988, 15703795768, 15702054864, 15699700304, 15696729744, 15693141092, 15688932113,
  15684100369, 15678643586, 15672559154, 15665844684, 15658497368, 15650514537, 15641893370, 15632630942, 15622724252, 15612170175,
  15600965456, 15589106748, 15576590587, 15563413386, 15549571440, 15535060878, 15519877828, 15504018118, 15487477415, 15470251216,
  15452334835, 15433723392, 15414411803, 15394394760, 15373666721, 15352221889, 15330054258, 15307157439, 15283524721, 15259149039,
  15234022942, 15208138552, 15181487520, 15154060972, 15125849468, 15096842859, 15067030232, 15036399790, 15004938696, 14972632887,
  14939466789, 14905422968, 14870481607, 14834618865, 14798371758, 14761738582, 14724717605, 14687307087, 14649566867, 14611524191,
  14573084637, 14534246403, 14495003401, 14455358055, 14415308506, 14374852873, 14333989257, 14292711350, 14251021602, 14208918054,
  14166398723, 14123461608, 14080100164, 14036307761, 13992091441, 13947458331, 13902387820, 13856873049, 13810930565, 13764553477,
  13717744323, 13670524794, 13622859114, 13574740139, 13526170361, 13477157207, 13427688472, 13377761726, 13327374501, 13276524319,
  13225208660, 13173430078, 13121186025, 13068468747, 13015275588, 12961609136, 12907466702, 12852856207, 12797764268, 12742171899,
  12686087038, 12629506802, 12572521883, 12514957978, 12456895371, 12398331046, 12339261948, 12279684978, 12219596995, 12158994814,
  12097875206, 12036228992, 11974058757, 11911361129, 11848132687, 11784369960, 11720069426, 11655221318, 11589828205, 11523886403,
  11457392181, 11390341728, 11322724717, 11254543704, 11185794721, 11116473707, 11046576550, 10976099071, 10905037021, 10833386080,
  10761134929, 10688286036, 10614834858, 10540776771, 10466107070, 10390820968, 10315001366, 10238716637, 10161785436, 10084217371,
  10005992156, 9927104285, 9847563539, 9767348824, 9686454340, 9604969197, 9522792196, 9439917149, 9356337773, 9272047623,
  9187040136, 9101308626, 9014863384, 8927680239, 8839752060, 8751071523, 8661649174, 8571459324, 8480494173, 8388764420,
  8296243116, 8202979445, 8108926537, 8014056125, 7918359192, 7821826449, 7724448388, 7626236106, 7527158679, 7427205812,
  7326366950, 7224631198, 7122009853, 7018468886, 6913996424, 6808580261, 6702242122, 6594952838, 6486647008, 6377365160,
  6267080801, 6155756794, 6043418976, 5930007162, 5815556752, 5699993325, 5583338053, 5465562117, 5346644662, 5226569747,
  5105313064, 4982849100, 4859158919, 4734218846, 4608004339, 4480491626, 4351648347, 4221470413, 4089902436, 3956912527,
  3822467060, 3686530231, 3549063766, 3410027801, 3269378688, 3127070899, 2983054983, 2837289367, 2689702047, 2540231067,
  2388809219, 2235362777, 2079810815, 1922064632, 1762025341, 1599586991, 1434618011, 1266976838, 1096500602, 922998695,
  746247163, 565972198, 381838439, 193418258, 0]

private def c172_out : List Nat :=
[0, 135862994, 271134972, 405816059, 539906379, 673406057, 806315219, 938633989, 1070362492, 1201500853,
  1332049195, 1462007642, 1591376316, 1720155340, 1848344834, 1975944917, 2102955709, 2229377326, 2355209884, 2480453496,
  2605108275, 2729174331, 2852651771, 2975540702, 3097841230, 3219553465, 3340677513, 3461213477, 3581161457, 3700521549,
  3819293845, 3937478435, 4055075403, 4172084833, 4288506804, 4404341390, 4519588661, 4634248682, 4748321512, 4861807205,
  4974705811, 5087017373, 5198741929, 5309879511, 5420430144, 5530393849, 5639770638, 5748560519, 5856763491, 5964379550,
  6071408683, 6177850870, 6283706084, 6388974289, 6493655441, 6597749489, 6701256371, 6804176018, 6906508351, 7008253282,
  7109410713, 7209980536, 7309962633, 7409356876, 7508163126, 7606381234, 7704011037, 7801052363, 7897505027, 7993368830,
  8088643562, 8183328999, 8277424904, 8370931025, 8463847096, 8556172836, 8647907950, 8739052125, 8829605034, 8919566331,
  9008935654, 9097712622, 9185896835, 9273487876, 9360485305, 9446888664, 9532697473, 9617911229, 9702529407, 9786551456,
  9869976801, 9952804841, 10035034947, 10116666462, 10197698699, 10278130939, 10357962432, 10437192392, 10515819996, 10593844384,
  10671264654, 10748079861, 10824289014, 10899891073, 10974884945, 11049269480, 11123043466, 11196205623, 11268754597, 11340688952,
  11412007158, 11482707579, 11552788449, 11622251137, 11691096991, 11759327344, 11826943509, 11893947140, 11960340039, 12026123450,
  12091298599, 12155866669, 12219828850, 12283186315, 12345940219, 12408091698, 12469641847, 12530591767, 12590942542, 12650695238,
  12709850903, 12768410542, 12826375114, 12883745614, 12940523073, 12996708396, 13052302442, 13107306163, 13161720463, 13215546258,
  13268784583, 13321436260, 13373502064, 13424982781, 13475879234, 13526192172, 13575922324, 13625070402, 13673637097, 13721623084,
  13769029048, 13815855654, 13862103520, 13907773244, 13952865435, 13997380683, 14041319622, 14084682803, 14127470664, 14169683687,
  14211322334, 14252387591, 14292879426, 14332798273, 14372144547, 14410918641, 14449120930, 14486751767, 14523811485, 14560300396,
  14596218757, 14631566839, 14666344890, 14700553139, 14734191793, 14767261036, 14799760995, 14831691812, 14863053605, 14893846471,
  14924070483, 14953725655, 14982812015, 15011329568, 15039278295, 15066658154, 15093469078, 15119710976, 15145383733, 15170487168,
  15195021116, 15218985386, 15242379762, 15265204001, 15287457834, 15309141476, 15330255537, 15350799571, 15370773189, 15390175887,
  15409007131, 15427266448, 15444953244, 15462066897, 15478607304, 15494573776, 15509965591, 15524781995, 15539022201, 15552685389,
  15565770704, 15578277356, 15590204419, 15601550932, 15612315895, 15622498377, 15632097302, 15641111555, 15649540090, 15657381711,
  15664635513, 15671300326, 15677374821, 15682857625, 15687747318, 15692042434, 15695741580, 15698843191, 15701345651, 15703247293,
  15704546395, 15705241311, 15705330208, 15704811193, 15703682314, 15701941756, 15699587546, 15696617341, 15693029049, 15688820434,
  15683989058, 15678532648, 15672448593, 15665734504, 15658387573, 15650405132, 15641784360, 15632522331, 15622616044, 15612062374,
  15600858066, 15588999774, 15576484033, 15563307255, 15549465737, 15534955607, 15519772993, 15503913723, 15487373464, 15470147712,
  15452231783, 15433620796, 15414309667, 15394293087, 15373565515, 15352121154, 15329953998, 15307057658, 15283425422, 15259050226,
  15233924619, 15208040722, 15181390187, 15153964139, 15125753139, 15096747038, 15066934922, 15036304994, 15004844419, 14972539132,
  14939373559, 14905330267, 14870389438, 14834527232, 14798280661, 14761648021, 14724627580, 14687217598, 14649477914, 14611435774,
  14572996756, 14534159058, 14494916592, 14455271782, 14415222769, 14374767672, 14333904592, 14292627220, 14250938008, 14208834996,
  14166316201, 14123379622, 14080018714, 14036226846, 13992011062, 13947378488, 13902308512, 13856794277, 13810852329, 13764475777,
  13717667159, 13670448166, 13622783022, 13574664583, 13526095341, 13477082723, 13427614524, 13377688314, 13327301625, 13276451979,
  13225136856, 13173358810, 13121115293, 13068398551, 13015205928, 12961540012, 12907398114, 12852788155, 12797696752, 12742104919,
  12686020594, 12629440894, 12572456511, 12514893142, 12456831071, 12398267282, 12339198719, 12279622285, 12219534838, 12158933193,
  12097814121, 12036168443, 11973998744, 11911301651, 11848073745, 11784311554, 11720011555, 11655163983, 11589771406, 11523830139,
  11457336453, 11390286536, 11322670061, 11254489584, 11185741137, 11116420659, 11046524038, 10976047094, 10904985580, 10833335175,
  10761084559, 10688236202, 10614785560, 10540728009, 10466058844, 10390773278, 10314954212, 10238670019, 10161739354, 10084171825,
  10005947146, 9927059811, 9847519601, 9767305422, 9686411474, 9604926867, 9522750402, 9439875891, 9356297051, 9272007437,
  9187000486, 9101269512, 9014824806, 8927642196, 8839714553, 8751034552, 8661612739, 8571423425, 8480458810, 8388729592,
  8296208824, 8202945689, 8108893316, 8014023440, 7918327043, 7821794836, 7724417311, 7626205565, 7527128673, 7427176341,
  7326338015, 7224602799, 7121981990, 7018441558, 6913969631, 6808554004, 6702216401, 6594927653, 6486622359, 6377341047,
  6267057224, 6155733753, 6043396471, 5929985193, 5815535319, 5699972428, 5583317692, 5465542292, 5346625373, 5226550994,
  5105294847, 4982831419, 4859141774, 4734202237, 4607988265, 4480476088, 4351633345, 4221455947, 4089888506, 3956899132,
  3822454201, 3686517907, 3549051978, 3410016549, 3269367972, 3127060719, 2983045338, 2837280257, 2689693473, 2540223028,
  2388801716, 2235355809, 2079804383, 1922058736, 1762019981, 1599582167, 1434613723, 1266973086, 1096497386, 922996015,
  746245019, 565970590, 381837367, 193417722, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 454 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 324 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 85210434 85870980 1000000 tailC_130_1024 324 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 197320622703 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    197320622703 * 660546 ^ 60 ≤ 4 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 4 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 454, (runPrimalTours 454 130 1024 60 (gsInitList180 454)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 454) (b := 130) (epsP := 1024) (s_sub_b := 324) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 85210434) (bp := 85870980) (p := 660546) (q := 1000000)
    (D := 1000000000) (A := 197320622703) (B := 4) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 454 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 282) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 454 172 44000 10 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 282) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 454 172 44000 24 u130 = c172_out := by
  have ha0 : runPrimalTours 454 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 454 172 44000 24 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 454 172 44000 t u130) (show (24 : Nat) = 14 + 10 from rfl)).trans
      ((runPrimalTours_add 454 172 44000 14 10 u130).trans
        ((congrArg (runPrimalTours 454 172 44000 10) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 454 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 454 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 135862993 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 454 W14_D_FIN W14_EPS_172 (runCone 454 w14OuterCone c172_out) = 135862993 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 135862993 D24 (573420 * 573420) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 454 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 454 454 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 454 454 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 454, (gsSchedUQ24_180 454 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 454 w14OuterStages = (runPrimalTours 454 172 W14_EPS_172 24 (runPrimalTours 454 130 W14_EPS_PRE 60 (gsInitList180 454))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 454 w14OuterStages = (runPrimalTours 454 172 44000 24 (runPrimalTours 454 130 1024 60 (gsInitList180 454))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 24 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 454 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 454) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 454) (le_refl 454)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 454) (le_refl 454)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 135862993 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 454 W14_D_FIN W14_EPS_172
            (runCone 454 w14OuterCone (gsSchedUQ24_180 454 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 454 W14_D_FIN W14_EPS_172 (runCone 454 w14OuterCone c172_out) := hmono_n
      _ = 135862993 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((135862993 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((573420 * 573420 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
