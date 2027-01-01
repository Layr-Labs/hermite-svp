import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 329` Hermite Multiplier (`gamma = 19265922 / 1000000 = 19.265922`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x12` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `99264713` (`gamma_exact = 19.265559 <= 19.265922`).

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
def W14_GAMMA_NUM : Nat := 19265922
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 12 W14_EPS_172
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
[0, 828491264, 1651930752, 2470318464, 3283654400, 4091938560, 4895170944, 5693351552, 6486480384, 7274557440,
  8057582720, 8835556224, 9608477952, 10376347904, 11139166080, 11896932480, 12649647104, 13397309952, 14139921024, 14877480320,
  15609987840, 16337443584, 17059847552, 17777199744, 18489500160, 19196748800, 19898945664, 20596090752, 21288184064, 21975225600,
  22657215360, 23334153344, 24006039552, 24672873984, 25334656640, 25991387520, 26643066624, 27289693952, 27931269504, 28567793280,
  29199265280, 29825685504, 30447053952, 31063370624, 31674635520, 32280848640, 32882009984, 33478119552, 34069177344, 34655183360,
  35236137600, 35812040064, 36382890752, 36948689664, 37509436800, 38065132160, 38615775744, 39161367552, 39701907584, 40237395840,
  40767832320, 41293217024, 41813549952, 42328831104, 42839060480, 43344238080, 43844363904, 44339437952, 44829460224, 45314430720,
  45794349440, 46269216384, 46739031552, 47203794944, 47663506560, 48118166400, 48567774464, 49012330752, 49451835264, 49886288000,
  50315688960, 50740038144, 51159335552, 51573581184, 51982775040, 52386917120, 52786007424, 53180045952, 53569032704, 53952967680,
  54331850880, 54705682304, 55074461952, 55438189824, 55796865920, 56150490240, 56499062784, 56842583552, 57181052544, 57514469760,
  57842835200, 58166148864, 58484410752, 58797620864, 59105779200, 59408885760, 59706940544, 59999943552, 60287894784, 60570794240,
  60848641920, 61121437824, 61389181952, 61651874304, 61909514880, 62162103680, 62409640704, 62652125952, 62889559424, 63121941120,
  63349271040, 63571549184, 63788775552, 64000950144, 64208072960, 64410144000, 64607163264, 64799130752, 64986046464, 65167910400,
  65344722560, 65516482944, 65683191552, 65844848384, 66001453440, 66153006720, 66299508224, 66440957952, 66577355904, 66708702080,
  66834996480, 66956239104, 67072429952, 67183569024, 67289656320, 67390691840, 67486675584, 67577607552, 67663487744, 67744316160,
  67820092800, 67890817664, 67956490752, 68017112064, 68072681600, 68123199360, 68168665344, 68209079552, 68244441984, 68274752640,
  68300011520, 68320218624, 68335373952, 68345477504, 68350529280, 68350529280, 68345477504, 68335373952, 68320218624, 68300011520,
  68274752640, 68244441984, 68209079552, 68168665344, 68123199360, 68072681600, 68017112064, 67956490752, 67890817664, 67820092800,
  67744316160, 67663487744, 67577607552, 67486675584, 67390691840, 67289656320, 67183569024, 67072429952, 66956239104, 66834996480,
  66708702080, 66577355904, 66440957952, 66299508224, 66153006720, 66001453440, 65844848384, 65683191552, 65516482944, 65344722560,
  65167910400, 64986046464, 64799130752, 64607163264, 64410144000, 64208072960, 64000950144, 63788775552, 63571549184, 63349271040,
  63121941120, 62889559424, 62652125952, 62409640704, 62162103680, 61909514880, 61651874304, 61389181952, 61121437824, 60848641920,
  60570794240, 60287894784, 59999943552, 59706940544, 59408885760, 59105779200, 58797620864, 58484410752, 58166148864, 57842835200,
  57514469760, 57181052544, 56842583552, 56499062784, 56150490240, 55796865920, 55438189824, 55074461952, 54705682304, 54331850880,
  53952967680, 53569032704, 53180045952, 52786007424, 52386917120, 51982775040, 51573581184, 51159335552, 50740038144, 50315688960,
  49886288000, 49451835264, 49012330752, 48567774464, 48118166400, 47663506560, 47203794944, 46739031552, 46269216384, 45794349440,
  45314430720, 44829460224, 44339437952, 43844363904, 43344238080, 42839060480, 42328831104, 41813549952, 41293217024, 40767832320,
  40237395840, 39701907584, 39161367552, 38615775744, 38065132160, 37509436800, 36948689664, 36382890752, 35812040064, 35236137600,
  34655183360, 34069177344, 33478119552, 32882009984, 32280848640, 31674635520, 31063370624, 30447053952, 29825685504, 29199265280,
  28567793280, 27931269504, 27289693952, 26643066624, 25991387520, 25334656640, 24672873984, 24006039552, 23334153344, 22657215360,
  21975225600, 21288184064, 20596090752, 19898945664, 19196748800, 18489500160, 17777199744, 17059847552, 16337443584, 15609987840,
  14877480320, 14139921024, 13397309952, 12649647104, 11896932480, 11139166080, 10376347904, 9608477952, 8835556224, 8057582720,
  7274557440, 6486480384, 5693351552, 4895170944, 4091938560, 3283654400, 2470318464, 1651930752, 828491264, 0]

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
[0, 119698993, 238682157, 356949666, 474501688, 591338385, 707459913, 822866422, 937558058, 1051534961,
  1164797261, 1277345081, 1389178534, 1500297724, 1610702747, 1720393687, 1829370619, 1937633606, 2045182699, 2152017938,
  2258139351, 2363546952, 2468240742, 2572220709, 2675486828, 2778039055, 2879877333, 2981001587, 3081411726, 3181107642,
  3280089206, 3378356274, 3475908679, 3572746235, 3668868735, 3764275950, 3858967629, 3952943496, 4046203251, 4138746568,
  4230573095, 4321682452, 4412074232, 4501747996, 4590703277, 4678939574, 4766456353, 4853253045, 4939329044, 5024683706,
  5109316345, 5193226235, 5276412604, 5358874636, 5440611465, 5521622174, 5601905792, 5681461291, 5760287581, 5838383509,
  5915747853, 5992379316, 6068276524, 6143438018, 6217862246, 6291547557, 6364492190, 6436694264, 6508151762, 6578862514,
  6648824176, 6718034194, 6786494690, 6854207832, 6921175668, 6987400085, 7052883015, 7117626354, 7181632681, 7244903214,
  7307439780, 7369244168, 7430318130, 7490663381, 7550281598, 7609174422, 7667343455, 7724790217, 7781516235, 7837523000,
  7892811964, 7947384543, 8001242112, 8054385963, 8106817397, 8158537676, 8209548024, 8259849627, 8309443582, 8358330997,
  8406512942, 8453990446, 8500764499, 8546836052, 8592206015, 8636875259, 8680844560, 8724114708, 8766686452, 8808560499,
  8849737515, 8890218124, 8930003583, 8969095664, 9007494733, 9045201225, 9082215417, 9118537540, 9154167900, 9189106638,
  9223353850, 9256910315, 9289776029, 9321950940, 9353434948, 9384227905, 9414329613, 9443739824, 9472458372, 9500484906,
  9527819022, 9554460264, 9580408261, 9605662446, 9630222197, 9654086980, 9677256056, 9699729072, 9721505317, 9742583867,
  9762963736, 9782643875, 9801623170, 9819900601, 9837474917, 9854344799, 9870508856, 9885965624, 9900713739, 9914751583,
  9928077462, 9940689599, 9952586399, 9963766056, 9974226273, 9983965084, 9992980334, 10001269599, 10008830672, 10015660901,
  10021757928, 10027118838, 10031740904, 10035621198, 10038756653, 10041144105, 10042780226, 10043661519, 10043784367, 10043145001,
  10041739491, 10039563756, 10036613496, 10032884415, 10028371823, 10023070822, 10016976293, 10010082882, 10002384983, 9993876725,
  9984551949, 9974404194, 9963426668, 9951612313, 9938953572, 9925442472, 9911070585, 9895828982, 9879708182, 9862698097,
  9844787958, 9825966268, 9806220609, 9785537575, 9763902615, 9741299832, 9717711741, 9693118899, 9667499463, 9640828523,
  9613076381, 9584848591, 9556153075, 9526976454, 9497299743, 9467130885, 9436466998, 9405398778, 9373751924, 9341606722,
  9308960161, 9275809188, 9242150707, 9207981580, 9173298626, 9138098618, 9102372382, 9066122505, 9029345618, 8992038304,
  8954197097, 8915818476, 8876892680, 8837422281, 8797403597, 8756832903, 8715706391, 8674013739, 8631757506, 8588933728,
  8545538349, 8501567261, 8457016289, 8411881190, 8366157647, 8319834346, 8272913760, 8225391352, 8177262502, 8128522510,
  8079166595, 8029277663, 7978924092, 7927924543, 7876288629, 7823996071, 7771041369, 7717434310, 7663153806, 7608194063,
  7552644199, 7496403020, 7439464346, 7381821901, 7323469248, 7264399831, 7204606972, 7144100969, 7082857660, 7020869923,
  6958130442, 6894649771, 6830402231, 6765380032, 6699593881, 6633016841, 6565698105, 6497590814, 6428666713, 6358916796,
  6288331785, 6216902184, 6144639103, 6071511630, 5997509485, 5922622126, 5846838674, 5770170440, 5692583409, 5614065726,
  5534605202, 5454223579, 5372891707, 5290544203, 5207221615, 5122897471, 5037534655, 4951159028, 4863710429, 4775224282,
  4685626191, 4594937358, 4503128991, 4410180268, 4316075278, 4220789748, 4124298201, 4026581739, 3927616728, 3827378669,
  3725843836, 3622979920, 3518782883, 3413197395, 3306191628, 3197732022, 3087782844, 2976305899, 2863261408, 2748605815,
  2632293695, 2514275709, 2394510411, 2272925937, 2149460488, 2024047037, 1896612061, 1767074871, 1635347041, 1501330011,
  1364918219, 1225980571, 1084376103, 939942711, 792490811, 641797881, 487592261, 329542172, 167227149, 0]

private def eVec130 : List Nat :=
[0, 17188305, 34231601, 51129371, 67881114, 84486346, 100944600, 117255423, 133418378, 149433044,
  165299017, 181015904, 196583330, 212000933, 227268367, 242385298, 257351408, 272166392, 286829959, 301341830,
  315701740, 329909439, 343964688, 357867259, 371616940, 385213530, 398656839, 411946689, 425082917, 438065367,
  450893898, 463568378, 476088688, 488454719, 500666372, 512723561, 524626207, 536374245, 547967618, 559406279,
  570690192, 581819330, 592793675, 603613220, 614277965, 624787923, 635143111, 645343558, 655389301, 665280387,
  675016869, 684598809, 694026279, 703299356, 712418128, 721382689, 730193141, 738849593, 747352163, 755700975,
  763896161, 771937859, 779826215, 787561382, 795143518, 802572790, 809849369, 816973434, 823945171, 830764771,
  837432430, 843948352, 850313704, 856529645, 862597323, 868517880, 874292446, 879922146, 885408092, 890751392,
  895953142, 901014431, 905936340, 910719940, 915366297, 919876464, 924251491, 928492416, 932600272, 936576081,
  940420860, 944135616, 947721350, 951179054, 954509712, 957714303, 960793796, 963749153, 966581329, 969291272,
  971879922, 974348211, 976697067, 978927407, 981040143, 983036180, 984916416, 986681740, 988333038, 989871187,
  991297056, 992611509, 993815404, 994909591, 995894914, 996772210, 997542310, 998206039, 998764215, 999217649,
  999567149, 999813513, 999957534, 1000000000, 999941692, 999783385, 999525849, 999169846, 998716134, 998165465,
  997518585, 996776233, 995939145, 995008048, 993983666, 992866716, 991657911, 990357958, 988967556, 987487402,
  985918187, 984260596, 982515308, 980682997, 978764334, 976759983, 974670602, 972496847, 970239365, 967898800,
  965475793, 962970977, 960384982, 957718431, 954971945, 952146138, 949241621, 946258999, 943198873, 940061839,
  936848489, 933559409, 930195183, 926756388, 923243598, 919657382, 915998305, 912266927, 908463805, 904589490,
  900644530, 896629469, 892544845, 888391194, 884169048, 879878931, 875521369, 871096878, 866605975, 862049170,
  857426970, 852739878, 847988393, 843173010, 838294222, 833352515, 828348374, 823282279, 818154707, 812966130,
  807717018, 802407837, 797039048, 791611110, 786124478, 780579603, 774976934, 769316915, 763599988, 757826589,
  751997154, 746167719, 740338284, 734508849, 728679414, 722849979, 717020544, 711191109, 705361674, 699532239,
  693702804, 687873369, 682043934, 676214499, 670385064, 664555629, 658726194, 652896759, 647067324, 641237889,
  635408454, 629579019, 623749584, 617920149, 612090714, 606261279, 600431844, 594602409, 588772974, 582943539,
  577114104, 571284669, 565455234, 559625799, 553796364, 547966929, 542137494, 536308059, 530478624, 524649189,
  518819754, 512990319, 507160884, 501331449, 495502014, 489672579, 483843144, 478013709, 472184274, 466354839,
  460525404, 454695969, 448866534, 443037099, 437207664, 431378229, 425548794, 419719359, 413889924, 408060489,
  402231054, 396401619, 390572184, 384742749, 378913314, 373083879, 367254444, 361425009, 355595574, 349766139,
  343936704, 338107269, 332277834, 326448399, 320618964, 314789529, 308960094, 303130659, 297301224, 291471789,
  285642354, 279812919, 273983484, 268154049, 262324614, 256495179, 250665744, 244836309, 239006874, 233177439,
  227348004, 221518568, 215689132, 209859696, 204030260, 198200824, 192371388, 186541952, 180712516, 174883080,
  169053644, 163224208, 157394772, 151565336, 145735900, 139906464, 134077028, 128247592, 122418156, 116588720,
  110759284, 104929848, 99100412, 93270976, 87441540, 81612104, 75782668, 69953232, 64123796, 58294360,
  52464924, 46635488, 40806052, 34976616, 29147180, 23317744, 17488308, 11658872, 5829436, 0]

private def u130 : List Nat :=
[0, 119698994, 238682158, 356949667, 474501689, 591338386, 707459914, 822866423, 937558059, 1051534962,
  1164797262, 1277345082, 1389178535, 1500297725, 1610702748, 1720393688, 1829370620, 1937633607, 2045182700, 2152017939,
  2258139352, 2363546953, 2468240743, 2572220710, 2675486829, 2778039056, 2879877334, 2981001588, 3081411727, 3181107643,
  3280089207, 3378356275, 3475908680, 3572746236, 3668868736, 3764275951, 3858967630, 3952943497, 4046203252, 4138746569,
  4230573096, 4321682453, 4412074233, 4501747997, 4590703278, 4678939575, 4766456354, 4853253046, 4939329045, 5024683707,
  5109316346, 5193226236, 5276412605, 5358874637, 5440611466, 5521622175, 5601905793, 5681461292, 5760287582, 5838383510,
  5915747854, 5992379317, 6068276525, 6143438019, 6217862247, 6291547558, 6364492191, 6436694265, 6508151763, 6578862515,
  6648824177, 6718034195, 6786494691, 6854207833, 6921175669, 6987400086, 7052883016, 7117626355, 7181632682, 7244903215,
  7307439781, 7369244169, 7430318131, 7490663382, 7550281599, 7609174423, 7667343456, 7724790218, 7781516236, 7837523001,
  7892811965, 7947384544, 8001242113, 8054385964, 8106817398, 8158537677, 8209548025, 8259849628, 8309443583, 8358330998,
  8406512943, 8453990447, 8500764500, 8546836053, 8592206016, 8636875260, 8680844561, 8724114709, 8766686453, 8808560500,
  8849737516, 8890218125, 8930003584, 8969095665, 9007494734, 9045201226, 9082215418, 9118537541, 9154167901, 9189106639,
  9223353851, 9256910316, 9289776030, 9321950941, 9353434949, 9384227906, 9414329614, 9443739825, 9472458373, 9500484907,
  9527819023, 9554460265, 9580408262, 9605662447, 9630222198, 9654086981, 9677256057, 9699729073, 9721505318, 9742583868,
  9762963737, 9782643876, 9801623171, 9819900602, 9837474918, 9854344800, 9870508857, 9885965625, 9900713740, 9914751584,
  9928077463, 9940689600, 9952586400, 9963766057, 9974226274, 9983965085, 9992980335, 10001269600, 10008830673, 10015660902,
  10021757929, 10027118839, 10031740905, 10035621199, 10038756654, 10041144106, 10042780227, 10043661520, 10043784368, 10043145002,
  10041739492, 10039563757, 10036613497, 10032884416, 10028371824, 10023070823, 10016976294, 10010082883, 10002384984, 9993876726,
  9984551950, 9974404195, 9963426669, 9951612314, 9938953573, 9925442473, 9911070586, 9895828983, 9879708183, 9862698098,
  9844787959, 9825966269, 9806220610, 9785537576, 9763902616, 9741299833, 9717711742, 9693118900, 9667499464, 9640828524,
  9613076382, 9584848592, 9556153076, 9526976455, 9497299744, 9467130886, 9436466999, 9405398779, 9373751925, 9341606723,
  9308960162, 9275809189, 9242150708, 9207981581, 9173298627, 9138098619, 9102372383, 9066122506, 9029345619, 8992038305,
  8954197098, 8915818477, 8876892681, 8837422282, 8797403598, 8756832904, 8715706392, 8674013740, 8631757507, 8588933729,
  8545538350, 8501567262, 8457016290, 8411881191, 8366157648, 8319834347, 8272913761, 8225391353, 8177262503, 8128522511,
  8079166596, 8029277664, 7978924093, 7927924544, 7876288630, 7823996072, 7771041370, 7717434311, 7663153807, 7608194064,
  7552644200, 7496403021, 7439464347, 7381821902, 7323469249, 7264399832, 7204606973, 7144100970, 7082857661, 7020869924,
  6958130443, 6894649772, 6830402232, 6765380033, 6699593882, 6633016842, 6565698106, 6497590815, 6428666714, 6358916797,
  6288331786, 6216902185, 6144639104, 6071511631, 5997509486, 5922622127, 5846838675, 5770170441, 5692583410, 5614065727,
  5534605203, 5454223580, 5372891708, 5290544204, 5207221616, 5122897472, 5037534656, 4951159029, 4863710430, 4775224283,
  4685626192, 4594937359, 4503128992, 4410180269, 4316075279, 4220789749, 4124298202, 4026581740, 3927616729, 3827378670,
  3725843837, 3622979921, 3518782884, 3413197396, 3306191629, 3197732023, 3087782845, 2976305900, 2863261409, 2748605816,
  2632293696, 2514275710, 2394510412, 2272925938, 2149460489, 2024047038, 1896612062, 1767074872, 1635347042, 1501330012,
  1364918220, 1225980572, 1084376104, 939942712, 792490812, 641797882, 487592262, 329542173, 167227150, 0]

private def c172_out : List Nat :=
[0, 99264714, 197929199, 295994539, 393461800, 490332031, 586606235, 682285372, 777370437, 871862461,
  965762349, 1059070960, 1151789246, 1243918111, 1335458471, 1426411361, 1516777603, 1606557973, 1695753255, 1784364273,
  1872391776, 1959836493, 2046699136, 2132980397, 2218680949, 2303801478, 2388342649, 2472305080, 2555689369, 2638496125,
  2720725938, 2802379442, 2883457188, 2963959614, 3043887202, 3123240414, 3202020236, 3280226636, 3357860048, 3434920886,
  3511409545, 3587326399, 3662671801, 3737446084, 3811649560, 3885282486, 3958345132, 4030837748, 4102760562, 4174113781,
  4244897589, 4315112113, 4384757494, 4453833852, 4522341282, 4590279859, 4657649596, 4724450521, 4790682639, 4856345931,
  4921440355, 4985965844, 5049922307, 5113309629, 5176127629, 5238376142, 5300054977, 5361163918, 5421702722, 5481671120,
  5541069327, 5599897953, 5658156552, 5715844735, 5772961997, 5829507806, 5885481687, 5940883048, 5995711265, 6049966237,
  6103647273, 6156753652, 6209284621, 6261239392, 6312617144, 6363417023, 6413638239, 6463279867, 6512340944, 6560820472,
  6608717518, 6656031007, 6702759825, 6748902925, 6794459110, 6839427477, 6883806854, 6927595913, 6970793281, 7013397539,
  7055407220, 7096820931, 7137637107, 7177854132, 7217470338, 7256484004, 7294893485, 7332696946, 7369892496, 7406478182,
  7442452189, 7477812544, 7512556904, 7546683176, 7580189125, 7613072313, 7645330467, 7676960976, 7707961452, 7738329086,
  7768061209, 7797155001, 7825607536, 7853415814, 7880576709, 7907086966, 7932943238, 7958142061, 7982679848, 8006552894,
  8029757328, 8052289278, 8074144572, 8095318877, 8115807690, 8135606325, 8154709902, 8173113337, 8190811322, 8207798314,
  8224068517, 8239615925, 8254434149, 8268516477, 8281855845, 8294444802, 8306275470, 8317339499, 8327628016, 8337131580,
  8345840043, 8353742491, 8360827128, 8367081117, 8372490394, 8377039385, 8380710657, 8383484392, 8385336750, 8386804743,
  8387886667, 8388580790, 8388885372, 8388860252, 8388532676, 8387808223, 8386685089, 8385157187, 8383226941, 8380892492,
  8378151959, 8375003443, 8371440636, 8367465989, 8363077541, 8358273311, 8353051296, 8347404952, 8341327649, 8334826429,
  8327908419, 8320553008, 8312753337, 8304525953, 8295863965, 8286769912, 8277265483, 8267314903, 8256911028, 8246056350,
  8234758296, 8223004661, 8210793015, 8198120890, 8184985808, 8171385249, 8157321768, 8142792815, 8127790637, 8112312578,
  8096361226, 8079933892, 8063038497, 8045661658, 8027784389, 8009414628, 7990549492, 7971279673, 7951430869, 7931083362,
  7910234137, 7888880139, 7867018269, 7844645386, 7821758305, 7798353797, 7774422683, 7749967548, 7724985020, 7699471678,
  7673424051, 7646838617, 7619705609, 7592027597, 7563800895, 7535021773, 7505686420, 7475784510, 7445318597, 7414284714,
  7382678800, 7350496743, 7317734364, 7284387414, 7250451573, 7215915522, 7180781729, 7145045651, 7108702664, 7071748063,
  7034177061, 6996072559, 6957502930, 6918286829, 6878433864, 6837923749, 6796750978, 6754925332, 6712425717, 6669246333,
  6625476290, 6581014389, 6535854442, 6489990166, 6443415116, 6396122729, 6348106320, 6299376178, 6249908133, 6199695054,
  6148729617, 6097022368, 6044547618, 5991297567, 5937282914, 5882476710, 5826928139, 5770590331, 5713435019, 5655453186,
  5596635543, 5536972582, 5476475400, 5415113073, 5352875306, 5289751544, 5225730893, 5160824648, 5094998781, 5028241419,
  4960540356, 4891917317, 4822343133, 4751752403, 4680185655, 4607616396, 4534007489, 4459384771, 4383688058, 4306952749,
  4229104422, 4150164251, 4070103415, 3988901060, 3906541245, 3822999662, 3738250798, 3652275717, 3565050744, 3476551337,
  3386753724, 3295625545, 3203162711, 3109309835, 3014035026, 2917304659, 2819082930, 2719331565, 2618010700, 2515076687,
  2410483998, 2304183182, 2196132666, 2086260446, 1974504566, 1860797818, 1745066476, 1627229614, 1507198531, 1384874340,
  1260151090, 1132897210, 1002971137, 870210001, 734423194, 595386763, 452826898, 306408239, 155703158, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 329 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 199 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 57591534 58037980 1000000 tailC_130_1024 199 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 113435350350 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    113435350350 * 446446 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 329, (runPrimalTours 329 130 1024 40 (gsInitList180 329)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 329) (b := 130) (epsP := 1024) (s_sub_b := 199) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 57591534) (bp := 58037980) (p := 446446) (q := 1000000)
    (D := 1000000000) (A := 113435350350) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 329 172 44000 12 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 157) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 329 W14_D_FIN W14_EPS_172 (runCone 329 w14OuterCone c172_out) = 99264713 := by
  change gsClosingVal 329 172 44000 c172_out = 99264713
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 99264713 D24 (19265922 * 19265922) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 329 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 329 329 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 329 329 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 329, (gsSchedUQ24_180 329 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 329 w14OuterStages = (runPrimalTours 329 172 W14_EPS_172 12 (runPrimalTours 329 130 W14_EPS_PRE 40 (gsInitList180 329))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 329 w14OuterStages = (runPrimalTours 329 172 44000 12 (runPrimalTours 329 130 1024 40 (gsInitList180 329))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 12 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 329 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 329) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 329) (le_refl 329)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 329) (le_refl 329)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 99264713 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 329 W14_D_FIN W14_EPS_172
            (runCone 329 w14OuterCone (gsSchedUQ24_180 329 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 329 W14_D_FIN W14_EPS_172 (runCone 329 w14OuterCone c172_out) := hmono_n
      _ = 99264713 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((99264713 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((19265922 * 19265922 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
