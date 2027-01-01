import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 309` Hermite Multiplier (`gamma = 16226480 / 1000000 = 16.226480`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x10` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `93504237` (`gamma_exact = 16.226463 <= 16.226480`).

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
def W14_GAMMA_NUM : Nat := 16226480
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 10 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  []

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
[0, 777973504, 1550895232, 2318765184, 3081583360, 3839349760, 4592064384, 5339727232, 6082338304, 6819897600,
  7552405120, 8279860864, 9002264832, 9719617024, 10431917440, 11139166080, 11841362944, 12538508032, 13230601344, 13917642880,
  14599632640, 15276570624, 15948456832, 16615291264, 17277073920, 17933804800, 18585483904, 19232111232, 19873686784, 20510210560,
  21141682560, 21768102784, 22389471232, 23005787904, 23617052800, 24223265920, 24824427264, 25420536832, 26011594624, 26597600640,
  27178554880, 27754457344, 28325308032, 28891106944, 29451854080, 30007549440, 30558193024, 31103784832, 31644324864, 32179813120,
  32710249600, 33235634304, 33755967232, 34271248384, 34781477760, 35286655360, 35786781184, 36281855232, 36771877504, 37256848000,
  37736766720, 38211633664, 38681448832, 39146212224, 39605923840, 40060583680, 40510191744, 40954748032, 41394252544, 41828705280,
  42258106240, 42682455424, 43101752832, 43515998464, 43925192320, 44329334400, 44728424704, 45122463232, 45511449984, 45895384960,
  46274268160, 46648099584, 47016879232, 47380607104, 47739283200, 48092907520, 48441480064, 48785000832, 49123469824, 49456887040,
  49785252480, 50108566144, 50426828032, 50740038144, 51048196480, 51351303040, 51649357824, 51942360832, 52230312064, 52513211520,
  52791059200, 53063855104, 53331599232, 53594291584, 53851932160, 54104520960, 54352057984, 54594543232, 54831976704, 55064358400,
  55291688320, 55513966464, 55731192832, 55943367424, 56150490240, 56352561280, 56549580544, 56741548032, 56928463744, 57110327680,
  57287139840, 57458900224, 57625608832, 57787265664, 57943870720, 58095424000, 58241925504, 58383375232, 58519773184, 58651119360,
  58777413760, 58898656384, 59014847232, 59125986304, 59232073600, 59333109120, 59429092864, 59520024832, 59605905024, 59686733440,
  59762510080, 59833234944, 59898908032, 59959529344, 60015098880, 60065616640, 60111082624, 60151496832, 60186859264, 60217169920,
  60242428800, 60262635904, 60277791232, 60287894784, 60292946560, 60292946560, 60287894784, 60277791232, 60262635904, 60242428800,
  60217169920, 60186859264, 60151496832, 60111082624, 60065616640, 60015098880, 59959529344, 59898908032, 59833234944, 59762510080,
  59686733440, 59605905024, 59520024832, 59429092864, 59333109120, 59232073600, 59125986304, 59014847232, 58898656384, 58777413760,
  58651119360, 58519773184, 58383375232, 58241925504, 58095424000, 57943870720, 57787265664, 57625608832, 57458900224, 57287139840,
  57110327680, 56928463744, 56741548032, 56549580544, 56352561280, 56150490240, 55943367424, 55731192832, 55513966464, 55291688320,
  55064358400, 54831976704, 54594543232, 54352057984, 54104520960, 53851932160, 53594291584, 53331599232, 53063855104, 52791059200,
  52513211520, 52230312064, 51942360832, 51649357824, 51351303040, 51048196480, 50740038144, 50426828032, 50108566144, 49785252480,
  49456887040, 49123469824, 48785000832, 48441480064, 48092907520, 47739283200, 47380607104, 47016879232, 46648099584, 46274268160,
  45895384960, 45511449984, 45122463232, 44728424704, 44329334400, 43925192320, 43515998464, 43101752832, 42682455424, 42258106240,
  41828705280, 41394252544, 40954748032, 40510191744, 40060583680, 39605923840, 39146212224, 38681448832, 38211633664, 37736766720,
  37256848000, 36771877504, 36281855232, 35786781184, 35286655360, 34781477760, 34271248384, 33755967232, 33235634304, 32710249600,
  32179813120, 31644324864, 31103784832, 30558193024, 30007549440, 29451854080, 28891106944, 28325308032, 27754457344, 27178554880,
  26597600640, 26011594624, 25420536832, 24824427264, 24223265920, 23617052800, 23005787904, 22389471232, 21768102784, 21141682560,
  20510210560, 19873686784, 19232111232, 18585483904, 17933804800, 17277073920, 16615291264, 15948456832, 15276570624, 14599632640,
  13917642880, 13230601344, 12538508032, 11841362944, 11139166080, 10431917440, 9719617024, 9002264832, 8279860864, 7552405120,
  6819897600, 6082338304, 5339727232, 4592064384, 3839349760, 3081583360, 2318765184, 1550895232, 777973504, 0]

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
[0, 112715496, 224717180, 336005041, 446579054, 556439175, 665585347, 774017496, 881735529, 988739339,
  1095028797, 1200603759, 1305464058, 1409609508, 1513039903, 1615755013, 1717754586, 1819038347, 1919605996, 2019457207,
  2118591628, 2217008880, 2314708554, 2411690212, 2507953387, 2603497578, 2698322252, 2792426839, 2885810733, 2978473289,
  3070413822, 3161631606, 3252125870, 3341895796, 3430940519, 3519259122, 3606850635, 3693714028, 3779848213, 3865252036,
  3949924274, 4033863631, 4117068733, 4199538121, 4281270243, 4362263448, 4442515976, 4522025944, 4600791336, 4678809982,
  4756079539, 4832597451, 4908365841, 4983386877, 5057662607, 5131194918, 5203985742, 5276036975, 5347351196, 5417929624,
  5487774084, 5556886366, 5625268223, 5692921368, 5759847480, 5826048198, 5891525125, 5956279781, 6020313694, 6083628353,
  6146225212, 6208105685, 6269271149, 6329722894, 6389462222, 6448490395, 6506808638, 6564418136, 6621319986, 6677515296,
  6733005135, 6787790533, 6841872480, 6895251927, 6947929785, 6999906923, 7051184119, 7101762162, 7151641800, 7200823741,
  7249308651, 7297097154, 7344190507, 7390590483, 7436297446, 7481311832, 7525633918, 7569263936, 7612202191, 7654448824,
  7696003930, 7736868289, 7777041897, 7816524702, 7855316604, 7893417455, 7930827057, 7967545162, 8003571604, 8038906032,
  8073548042, 8107497179, 8140753070, 8173315149, 8205182795, 8236355472, 8266832443, 8296613354, 8325697493, 8354083937,
  8381771701, 8408759735, 8435046925, 8460632250, 8485514461, 8509692237, 8533164188, 8555928851, 8577984860, 8599330599,
  8619964372, 8639884403, 8659089098, 8677576649, 8695344760, 8712391465, 8728714609, 8744311768, 8759180735, 8773318859,
  8786723780, 8799392585, 8811322545, 8822510733, 8832954082, 8842649428, 8851593443, 8859782630, 8867213373, 8873881901,
  8879784286, 8884916445, 8889274080, 8892852893, 8895648195, 8897655088, 8898868454, 8899282938, 8898892933, 8897692570,
  8895675689, 8892835828, 8889166196, 8884659735, 8879308889, 8873105683, 8866041690, 8858107981, 8849295075, 8839592884,
  8828990640, 8817476845, 8805039081, 8791663941, 8777336875, 8762041987, 8745761790, 8728476843, 8710165302, 8690802256,
  8670358008, 8649438112, 8628050490, 8606181763, 8583812947, 8560951983, 8537595990, 8513835664, 8489496704, 8464659397,
  8439320730, 8413477651, 8387127064, 8360265832, 8332890772, 8304998659, 8276580317, 8247638334, 8218169342, 8188169923,
  8157636610, 8126565884, 8094947982, 8062785477, 8030074688, 7996811889, 7962993271, 7928608513, 7893660174, 7858144290,
  7822056806, 7785393613, 7748150536, 7710323331, 7671907682, 7632892276, 7593279585, 7553065071, 7512244115, 7470812017,
  7428763996, 7386182958, 7343137281, 7299445627, 7255117608, 7210132945, 7164486137, 7118186972, 7071214362, 7023562514,
  6975320544, 6926387260, 6876756481, 6826421931, 6775377172, 6723615649, 6671130685, 6617932577, 6563997162, 6509317319,
  6453885732, 6397712956, 6340773310, 6283059005, 6224580749, 6165311604, 6105300763, 6044501367, 5982885160, 5920443137,
  5857166020, 5793044313, 5728089126, 5662269548, 5595575297, 5527995833, 5459520275, 5390159935, 5319880799, 5248671010,
  5176518380, 5103444651, 5029420673, 4954381063, 4878366369, 4801350119, 4723295198, 4644227465, 4564086760, 4482908507,
  4400618311, 4317237373, 4232736901, 4147096072, 4060298976, 3972321340, 3883137687, 3792729119, 3701072002, 3608141837,
  3513914899, 3418358877, 3321469735, 3223192142, 3123494269, 3022342558, 2919701275, 2815532225, 2709795628, 2602447929,
  2493443703, 2382733611, 2270276207, 2155999627, 2039842073, 1921736516, 1801609434, 1679380138, 1554960203, 1428251067,
  1299147170, 1167517417, 1033220843, 896095346, 755951340, 612566304, 465668578, 314926384, 159919255, 0]

private def eVec130 : List Nat :=
[0, 18988808, 37795713, 56420140, 74861535, 93119361, 111193102, 129082260, 146786355, 164304927,
  181637532, 198783745, 215743159, 232515383, 249100044, 265496785, 281705266, 297725164, 313556172, 329197998,
  344650365, 359913014, 374985700, 389868191, 404560273, 419061744, 433372418, 447492124, 461420701, 475158006,
  488703908, 502058288, 515221042, 528192078, 540971317, 553558693, 565954152, 578157651, 590169161, 601988664,
  613616153, 625051634, 636295122, 647346646, 658206243, 668873962, 679349864, 689634019, 699726506, 709627417,
  719336852, 728854921, 738183097, 747322839, 756275598, 765042812, 773625908, 782026303, 790245401, 798284598,
  806145277, 813828812, 821336565, 828669888, 835830123, 842818601, 849636645, 856285564, 862766660, 869081223,
  875230535, 881215867, 887038481, 892699627, 898200548, 903542477, 908726636, 913754239, 918626491, 923344586,
  927909710, 932323040, 936585744, 940698979, 944663897, 948481638, 952153334, 955680108, 959063076, 962303342,
  965402006, 968360157, 971178874, 973859232, 976402293, 978809115, 981080745, 983218223, 985222582, 987094844,
  988836027, 990447138, 991929178, 993283140, 994510010, 995610764, 996586373, 997437800, 998165999, 998771919,
  999256501, 999620677, 999865374, 999991511, 1000000000, 999891746, 999667647, 999328594, 998875471, 998309157,
  997630520, 996840427, 995939733, 994929289, 993809941, 992582526, 991247874, 989806811, 988260155, 986608719,
  984853309, 982994724, 981033758, 978971199, 976807827, 974544420, 972181745, 969720567, 967161644, 964505726,
  961753561, 958905889, 955963445, 952926956, 949797148, 946574737, 943260437, 939854953, 936358987, 932773236,
  929098390, 925335134, 921484148, 917546108, 913521682, 909411536, 905216329, 900936714, 896573343, 892126857,
  887597898, 882987099, 878295090, 873522496, 868669936, 863738026, 858727375, 853638591, 848472273, 843229019,
  837909419, 832514062, 827043529, 821498400, 815879248, 810186643, 804421149, 798583327, 792673734, 786692922,
  780641438, 774589954, 768538470, 762486986, 756435502, 750384018, 744332534, 738281050, 732229566, 726178082,
  720126598, 714075114, 708023630, 701972146, 695920662, 689869178, 683817694, 677766210, 671714726, 665663242,
  659611758, 653560274, 647508790, 641457306, 635405822, 629354338, 623302854, 617251370, 611199886, 605148402,
  599096918, 593045434, 586993950, 580942466, 574890982, 568839498, 562788014, 556736530, 550685046, 544633562,
  538582078, 532530594, 526479110, 520427626, 514376142, 508324658, 502273174, 496221690, 490170206, 484118722,
  478067238, 472015754, 465964270, 459912786, 453861302, 447809818, 441758334, 435706850, 429655366, 423603882,
  417552398, 411500914, 405449430, 399397946, 393346462, 387294978, 381243494, 375192010, 369140526, 363089042,
  357037558, 350986074, 344934590, 338883106, 332831622, 326780138, 320728654, 314677170, 308625686, 302574202,
  296522718, 290471234, 284419750, 278368266, 272316782, 266265298, 260213814, 254162330, 248110846, 242059362,
  236007878, 229956394, 223904910, 217853426, 211801942, 205750458, 199698974, 193647490, 187596006, 181544522,
  175493038, 169441554, 163390070, 157338586, 151287102, 145235618, 139184134, 133132650, 127081166, 121029682,
  114978198, 108926714, 102875230, 96823746, 90772262, 84720778, 78669294, 72617810, 66566326, 60514842,
  54463358, 48411874, 42360390, 36308906, 30257422, 24205938, 18154454, 12102970, 6051485, 0]

private def u130 : List Nat :=
[0, 112715497, 224717181, 336005042, 446579055, 556439176, 665585348, 774017497, 881735530, 988739340,
  1095028798, 1200603760, 1305464059, 1409609509, 1513039904, 1615755014, 1717754587, 1819038348, 1919605997, 2019457208,
  2118591629, 2217008881, 2314708555, 2411690213, 2507953388, 2603497579, 2698322253, 2792426840, 2885810734, 2978473290,
  3070413823, 3161631607, 3252125871, 3341895797, 3430940520, 3519259123, 3606850636, 3693714029, 3779848214, 3865252037,
  3949924275, 4033863632, 4117068734, 4199538122, 4281270244, 4362263449, 4442515977, 4522025945, 4600791337, 4678809983,
  4756079540, 4832597452, 4908365842, 4983386878, 5057662608, 5131194919, 5203985743, 5276036976, 5347351197, 5417929625,
  5487774085, 5556886367, 5625268224, 5692921369, 5759847481, 5826048199, 5891525126, 5956279782, 6020313695, 6083628354,
  6146225213, 6208105686, 6269271150, 6329722895, 6389462223, 6448490396, 6506808639, 6564418137, 6621319987, 6677515297,
  6733005136, 6787790534, 6841872481, 6895251928, 6947929786, 6999906924, 7051184120, 7101762163, 7151641801, 7200823742,
  7249308652, 7297097155, 7344190508, 7390590484, 7436297447, 7481311833, 7525633919, 7569263937, 7612202192, 7654448825,
  7696003931, 7736868290, 7777041898, 7816524703, 7855316605, 7893417456, 7930827058, 7967545163, 8003571605, 8038906033,
  8073548043, 8107497180, 8140753071, 8173315150, 8205182796, 8236355473, 8266832444, 8296613355, 8325697494, 8354083938,
  8381771702, 8408759736, 8435046926, 8460632251, 8485514462, 8509692238, 8533164189, 8555928852, 8577984861, 8599330600,
  8619964373, 8639884404, 8659089099, 8677576650, 8695344761, 8712391466, 8728714610, 8744311769, 8759180736, 8773318860,
  8786723781, 8799392586, 8811322546, 8822510734, 8832954083, 8842649429, 8851593444, 8859782631, 8867213374, 8873881902,
  8879784287, 8884916446, 8889274081, 8892852894, 8895648196, 8897655089, 8898868455, 8899282939, 8898892934, 8897692571,
  8895675690, 8892835829, 8889166197, 8884659736, 8879308890, 8873105684, 8866041691, 8858107982, 8849295076, 8839592885,
  8828990641, 8817476846, 8805039082, 8791663942, 8777336876, 8762041988, 8745761791, 8728476844, 8710165303, 8690802257,
  8670358009, 8649438113, 8628050491, 8606181764, 8583812948, 8560951984, 8537595991, 8513835665, 8489496705, 8464659398,
  8439320731, 8413477652, 8387127065, 8360265833, 8332890773, 8304998660, 8276580318, 8247638335, 8218169343, 8188169924,
  8157636611, 8126565885, 8094947983, 8062785478, 8030074689, 7996811890, 7962993272, 7928608514, 7893660175, 7858144291,
  7822056807, 7785393614, 7748150537, 7710323332, 7671907683, 7632892277, 7593279586, 7553065072, 7512244116, 7470812018,
  7428763997, 7386182959, 7343137282, 7299445628, 7255117609, 7210132946, 7164486138, 7118186973, 7071214363, 7023562515,
  6975320545, 6926387261, 6876756482, 6826421932, 6775377173, 6723615650, 6671130686, 6617932578, 6563997163, 6509317320,
  6453885733, 6397712957, 6340773311, 6283059006, 6224580750, 6165311605, 6105300764, 6044501368, 5982885161, 5920443138,
  5857166021, 5793044314, 5728089127, 5662269549, 5595575298, 5527995834, 5459520276, 5390159936, 5319880800, 5248671011,
  5176518381, 5103444652, 5029420674, 4954381064, 4878366370, 4801350120, 4723295199, 4644227466, 4564086761, 4482908508,
  4400618312, 4317237374, 4232736902, 4147096073, 4060298977, 3972321341, 3883137688, 3792729120, 3701072003, 3608141838,
  3513914900, 3418358878, 3321469736, 3223192143, 3123494270, 3022342559, 2919701276, 2815532226, 2709795629, 2602447930,
  2493443704, 2382733612, 2270276208, 2155999628, 2039842074, 1921736517, 1801609435, 1679380139, 1554960204, 1428251068,
  1299147171, 1167517418, 1033220844, 896095347, 755951341, 612566305, 465668579, 314926385, 159919256, 0]

private def c172_out : List Nat :=
[0, 93504239, 186426404, 278767187, 370527261, 461707312, 552308005, 642329958, 731773769, 820640047,
  908929382, 996642408, 1083779676, 1170341624, 1256328734, 1341741468, 1426580812, 1510846734, 1594539668, 1677660028,
  1760208209, 1842184584, 1923589507, 2004423311, 2084686308, 2164378755, 2243500923, 2322053061, 2400035397, 2477448137,
  2554291466, 2630565512, 2706270415, 2781406294, 2855973246, 2929971344, 3003400602, 3076261048, 3148552687, 3220275501,
  3291429446, 3362014456, 3432030440, 3501477283, 3570354804, 3638662838, 3706401194, 3773569656, 3840167981, 3906195900,
  3971653628, 4036541775, 4100859895, 4164607599, 4227784382, 4290389712, 4352423114, 4413883996, 4474771734, 4535086227,
  4594826784, 4653992684, 4712583173, 4770597465, 4828034738, 4884894138, 4941174875, 4996876024, 5051996622, 5106535670,
  5160492237, 5213865247, 5266653585, 5318856205, 5370471911, 5421499799, 5471938697, 5521787277, 5571044166, 5619707944,
  5667777145, 5715250376, 5762126072, 5808402617, 5854078344, 5899151531, 5943620532, 5987483514, 6030738584, 6073383790,
  6115417317, 6156837192, 6197641072, 6237826865, 6277392335, 6316335044, 6354652718, 6392342748, 6429402744, 6465829898,
  6501621542, 6536774854, 6571286910, 6605154708, 6638375123, 6670944900, 6702860692, 6734119035, 6764716342, 6794648908,
  6823912862, 6852504332, 6880419146, 6907652971, 6934201304, 6960059459, 6985222556, 7009685511, 7033443016, 7056489529,
  7078819252, 7100426180, 7121303924, 7141445772, 7160844660, 7179493137, 7197383325, 7214506875, 7230854912, 7246417996,
  7261185979, 7275147947, 7288292104, 7300605613, 7312074410, 7322682921, 7332413713, 7341246968, 7349158846, 7356686359,
  7363827803, 7370581446, 7376945548, 7382979948, 7388711892, 7394046958, 7398983344, 7403514962, 7407644236, 7411369307,
  7414688294, 7417599298, 7420096010, 7422180882, 7423851954, 7425107243, 7425944748, 7426357924, 7426340141, 7425898441,
  7425039951, 7423744060, 7422003909, 7419836045, 7417233577, 7414199043, 7410754134, 7406863074, 7402518719, 7397723561,
  7392485027, 7386790912, 7380638786, 7374026181, 7366950619, 7359409580, 7351405618, 7342936185, 7333993527, 7324574988,
  7314683156, 7304315342, 7293479467, 7282162148, 7270344399, 7258034158, 7245228542, 7232018243, 7218228958, 7203940971,
  7189151266, 7173856788, 7158054438, 7141741075, 7124913514, 7107568526, 7089696932, 7071301317, 7052378309, 7032924487,
  7012936380, 6992410466, 6971336978, 6949718485, 6927551303, 6904831701, 6881555868, 6857713477, 6833307084, 6808332721,
  6782786327, 6756663790, 6729960931, 6702673501, 6674797180, 6646320649, 6617246376, 6587569818, 6557286351, 6526391270,
  6494879788, 6462834806, 6430324697, 6397168116, 6363374671, 6328924076, 6293810825, 6258044699, 6221604604, 6184484740,
  6146774217, 6108371836, 6069271409, 6029466653, 5988951123, 5947718256, 5905761366, 5863090744, 5819682219, 5775528660,
  5730622743, 5684975014, 5638559784, 5591369253, 5543414120, 5494667436, 5445178385, 5394900097, 5343804305, 5291881992,
  5239123869, 5185520428, 5131082766, 5075779959, 5019601712, 4962537470, 4904576338, 4845729613, 4785963266, 4725265424,
  4663623881, 4601060362, 4537545698, 4473014488, 4407507260, 4340997521, 4273448134, 4204884936, 4135247742, 4064571952,
  3992783145, 3919902493, 3845901177, 3770758342, 3694458047, 3616975984, 3538286640, 3458371079, 3377205626, 3294765739,
  3211027646, 3125958987, 3039555673, 2951762316, 2862547027, 2771876180, 2679713971, 2586022126, 2490760781, 2393886288,
  2295353119, 2195111823, 2093120827, 1989308127, 1883611767, 1775964539, 1666292717, 1554515375, 1440543812, 1324279141,
  1205615411, 1084421051, 960554498, 833852882, 704125595, 571148683, 434648338, 294289199, 149643638, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 309 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 179 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 51469323 51868310 1000000 tailC_130_1024 179 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 102132658183 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    102132658183 * 398987 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 309, (runPrimalTours 309 130 1024 40 (gsInitList180 309)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 309) (b := 130) (epsP := 1024) (s_sub_b := 179) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 51469323) (bp := 51868310) (p := 398987) (q := 1000000)
    (D := 1000000000) (A := 102132658183) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 309 172 44000 10 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 137) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 309 W14_D_FIN W14_EPS_172 (runCone 309 w14OuterCone c172_out) = 93504237 := by
  change gsClosingVal 309 172 44000 c172_out = 93504237
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 93504237 D24 (16226480 * 16226480) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 309 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 309 309 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 309 309 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 309, (gsSchedUQ24_180 309 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 309 w14OuterStages = (runPrimalTours 309 172 W14_EPS_172 10 (runPrimalTours 309 130 W14_EPS_PRE 40 (gsInitList180 309))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 309 w14OuterStages = (runPrimalTours 309 172 44000 10 (runPrimalTours 309 130 1024 40 (gsInitList180 309))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 10 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 309 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 309) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 309) (le_refl 309)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 309) (le_refl 309)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 93504237 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 309 W14_D_FIN W14_EPS_172
            (runCone 309 w14OuterCone (gsSchedUQ24_180 309 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 309 W14_D_FIN W14_EPS_172 (runCone 309 w14OuterCone c172_out) := hmono_n
      _ = 93504237 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((93504237 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((16226480 * 16226480 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
