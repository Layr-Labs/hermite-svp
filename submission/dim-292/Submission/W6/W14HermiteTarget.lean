import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 292` Hermite Multiplier (`gamma = 14132045 / 1000000 = 14.132045`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x9` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `88867064` (`gamma_exact = 14.132045 <= 14.132045`).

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
def W14_GAMMA_NUM : Nat := 14132045
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 9 W14_EPS_172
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
[0, 735033408, 1465015040, 2189944896, 2909822976, 3624649280, 4334423808, 5039146560, 5738817536, 6433436736,
  7123004160, 7807519808, 8486983680, 9161395776, 9830756096, 10495064640, 11154321408, 11808526400, 12457679616, 13101781056,
  13740830720, 14374828608, 15003774720, 15627669056, 16246511616, 16860302400, 17469041408, 18072728640, 18671364096, 19264947776,
  19853479680, 20436959808, 21015388160, 21588764736, 22157089536, 22720362560, 23278583808, 23831753280, 24379870976, 24922936896,
  25460951040, 25993913408, 26521824000, 27044682816, 27562489856, 28075245120, 28582948608, 29085600320, 29583200256, 30075748416,
  30563244800, 31045689408, 31523082240, 31995423296, 32462712576, 32924950080, 33382135808, 33834269760, 34281351936, 34723382336,
  35160360960, 35592287808, 36019162880, 36440986176, 36857757696, 37269477440, 37676145408, 38077761600, 38474326016, 38865838656,
  39252299520, 39633708608, 40010065920, 40381371456, 40747625216, 41108827200, 41464977408, 41816075840, 42162122496, 42503117376,
  42839060480, 43169951808, 43495791360, 43816579136, 44132315136, 44442999360, 44748631808, 45049212480, 45344741376, 45635218496,
  45920643840, 46201017408, 46476339200, 46746609216, 47011827456, 47271993920, 47527108608, 47777171520, 48022182656, 48262142016,
  48497049600, 48726905408, 48951709440, 49171461696, 49386162176, 49595810880, 49800407808, 49999952960, 50194446336, 50383887936,
  50568277760, 50747615808, 50921902080, 51091136576, 51255319296, 51414450240, 51568529408, 51717556800, 51861532416, 52000456256,
  52134328320, 52263148608, 52386917120, 52505633856, 52619298816, 52727912000, 52831473408, 52929983040, 53023440896, 53111846976,
  53195201280, 53273503808, 53346754560, 53414953536, 53478100736, 53536196160, 53589239808, 53637231680, 53680171776, 53718060096,
  53750896640, 53778681408, 53801414400, 53819095616, 53831725056, 53839302720, 53841828608, 53839302720, 53831725056, 53819095616,
  53801414400, 53778681408, 53750896640, 53718060096, 53680171776, 53637231680, 53589239808, 53536196160, 53478100736, 53414953536,
  53346754560, 53273503808, 53195201280, 53111846976, 53023440896, 52929983040, 52831473408, 52727912000, 52619298816, 52505633856,
  52386917120, 52263148608, 52134328320, 52000456256, 51861532416, 51717556800, 51568529408, 51414450240, 51255319296, 51091136576,
  50921902080, 50747615808, 50568277760, 50383887936, 50194446336, 49999952960, 49800407808, 49595810880, 49386162176, 49171461696,
  48951709440, 48726905408, 48497049600, 48262142016, 48022182656, 47777171520, 47527108608, 47271993920, 47011827456, 46746609216,
  46476339200, 46201017408, 45920643840, 45635218496, 45344741376, 45049212480, 44748631808, 44442999360, 44132315136, 43816579136,
  43495791360, 43169951808, 42839060480, 42503117376, 42162122496, 41816075840, 41464977408, 41108827200, 40747625216, 40381371456,
  40010065920, 39633708608, 39252299520, 38865838656, 38474326016, 38077761600, 37676145408, 37269477440, 36857757696, 36440986176,
  36019162880, 35592287808, 35160360960, 34723382336, 34281351936, 33834269760, 33382135808, 32924950080, 32462712576, 31995423296,
  31523082240, 31045689408, 30563244800, 30075748416, 29583200256, 29085600320, 28582948608, 28075245120, 27562489856, 27044682816,
  26521824000, 25993913408, 25460951040, 24922936896, 24379870976, 23831753280, 23278583808, 22720362560, 22157089536, 21588764736,
  21015388160, 20436959808, 19853479680, 19264947776, 18671364096, 18072728640, 17469041408, 16860302400, 16246511616, 15627669056,
  15003774720, 14374828608, 13740830720, 13101781056, 12457679616, 11808526400, 11154321408, 10495064640, 9830756096, 9161395776,
  8486983680, 7807519808, 7123004160, 6433436736, 5738817536, 5039146560, 4334423808, 3624649280, 2909822976, 2189944896,
  1465015040, 735033408, 0]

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
[0, 106797232, 212878027, 318242032, 422888867, 526818125, 630029367, 732522125, 834295900, 935350157,
  1035684327, 1135297804, 1234189943, 1332360060, 1429807428, 1526531275, 1622530785, 1717805092, 1812353279, 1906174375,
  1999267352, 2091631120, 2183264526, 2274166347, 2364335288, 2453769974, 2542468945, 2630430651, 2717653440, 2804135551,
  2889875103, 2974870078, 3059118308, 3142617448, 3225364943, 3307362917, 3388613537, 3469118851, 3548880745, 3627901152,
  3706181969, 3783725774, 3860533785, 3936607829, 4011949695, 4086561135, 4160443864, 4233599559, 4306029861, 4377736372,
  4448720611, 4518984107, 4588528350, 4657354792, 4725464848, 4792859895, 4859541224, 4925510135, 4990767892, 5055315718,
  5119154799, 5182286232, 5244711125, 5306430547, 5367445528, 5427757059, 5487366089, 5546273530, 5604480252, 5661987031,
  5718794657, 5774903879, 5830315404, 5885029898, 5939047985, 5992370921, 6045000480, 6096937027, 6148180997, 6198732666,
  6248592267, 6297760105, 6346236321, 6394021010, 6441114952, 6487518143, 6533230531, 6578252017, 6622582451, 6666221636,
  6709169325, 6751425351, 6792989362, 6833860956, 6874039676, 6913525150, 6952316813, 6990414042, 7027816302, 7064522856,
  7100533350, 7135847072, 7170463099, 7204380446, 7237598063, 7270114836, 7301929745, 7333041539, 7363448899, 7393150434,
  7422144680, 7450430272, 7478005594, 7504868950, 7531018565, 7556452843, 7581169977, 7605167672, 7628443961, 7650996688,
  7672823430, 7693921981, 7714289688, 7733924192, 7752822580, 7770982124, 7788399895, 7805072828, 7820997757, 7836171356,
  7850590126, 7864250452, 7877148564, 7889280532, 7900642274, 7911229492, 7921037889, 7930062775, 7938299252, 7945742201,
  7952386268, 7958225846, 7963255066, 7967467768, 7970857490, 7973417441, 7975140563, 7976019300, 7976045678, 7975211268,
  7973507142, 7970923819, 7967451212, 7963078551, 7957794339, 7951586158, 7944440602, 7936343120, 7927277815, 7917227201,
  7906171837, 7894089879, 7880956416, 7866741752, 7852051439, 7836893401, 7821254257, 7805115024, 7788483643, 7771357234,
  7753826491, 7735717115, 7717109391, 7698000308, 7678386812, 7658265809, 7637634160, 7616488684, 7594826154, 7572637395,
  7549924995, 7526685586, 7502915750, 7478612020, 7453770877, 7428382558, 7402449636, 7375968430, 7348935214, 7321346180,
  7293191006, 7264472251, 7235185951, 7205328050, 7174894440, 7143880946, 7112283324, 7080097259, 7047311436, 7013928328,
  6979943397, 6945352025, 6910149511, 6874331073, 6837979619, 6801163526, 6763701455, 6725603019, 6686847939, 6647430715,
  6607361134, 6566618108, 6525195843, 6483183456, 6440479755, 6397078559, 6352973592, 6308158417, 6262626478, 6216371097,
  6169402572, 6121696741, 6073246482, 6024044478, 5974101285, 5923391223, 5871906501, 5819657828, 5766618266, 5712837008,
  5658267195, 5602880571, 5546668131, 5489620598, 5431728475, 5373002872, 5313412877, 5252948210, 5191598329, 5129352355,
  5066221598, 5002172045, 4937191840, 4871268794, 4804424649, 4736630254, 4667820227, 4598035117, 4527248450, 4455423112,
  4382584962, 4308673840, 4233725171, 4157664558, 4080513203, 4002242314, 3922831068, 3842263556, 3760515504, 3677561434,
  3593382450, 3507954917, 3421254335, 3333256980, 3243930542, 3153270983, 3061222973, 2967754683, 2872832555, 2776420855,
  2678481388, 2578974374, 2477856259, 2375081616, 2270601108, 2164373287, 2056326291, 1946398320, 1834522346, 1720624848,
  1604625136, 1486434784, 1365955231, 1243080917, 1117680747, 989613757, 858717843, 724803421, 587647969, 446979827,
  302467216, 153689671, 0]

private def eVec130 : List Nat :=
[0, 20819179, 41411709, 61776920, 81914164, 101822815, 121502274, 140951961, 160171321, 179159819,
  197916944, 216442206, 234735134, 252795282, 270622220, 288215543, 305574862, 322699810, 339590040, 356245222,
  372665047, 388849224, 404797480, 420509560, 435985228, 451224265, 466226468, 480991655, 495519656, 509810320,
  523863513, 537679117, 551257027, 564597158, 577699438, 590565695, 603197746, 615597393, 627766422, 639706608,
  651419712, 662907479, 674171644, 685213927, 696036033, 706639658, 717026481, 727198170, 737156380, 746902753,
  756438920, 765766496, 774887086, 783802283, 792513666, 801022803, 809331250, 817440551, 825352238, 833067830,
  840588837, 847916754, 855053068, 861999251, 868756768, 875327068, 881711593, 887911770, 893929019, 899764746,
  905420348, 910897210, 916196707, 921320204, 926269054, 931044600, 935648177, 940081106, 944344701, 948440264,
  952369087, 956132453, 959731635, 963167896, 966442489, 969556658, 972511637, 975308649, 977948911, 980433629,
  982763997, 984941205, 986966430, 988840841, 990565599, 992141854, 993570748, 994853416, 995990982, 996984563,
  997835265, 998544189, 999112424, 999541053, 999831149, 999983779, 1000000000, 999880861, 999627403, 999240659,
  998721656, 998071409, 997290930, 996381218, 995343270, 994178071, 992886599, 991469827, 989928718, 988264228,
  986477307, 984568896, 982539930, 980391337, 978124036, 975738941, 973236957, 970618984, 967885915, 965038634,
  962078020, 959004944, 955820273, 952524864, 949119569, 945605233, 941982696, 938252789, 934416339, 930474164,
  926427079, 922275890, 918021399, 913664399, 909205679, 904646022, 899986204, 895226995, 890369161, 885413460,
  880360644, 875211461, 869966651, 864626952, 859193092, 853665795, 848045781, 842333763, 836530448, 830636539,
  824652733, 818579721, 812418189, 806168819, 799919449, 793670079, 787420709, 781171339, 774921969, 768672599,
  762423229, 756173859, 749924489, 743675119, 737425749, 731176379, 724927009, 718677639, 712428269, 706178899,
  699929529, 693680159, 687430789, 681181419, 674932049, 668682679, 662433309, 656183939, 649934569, 643685199,
  637435829, 631186459, 624937089, 618687719, 612438349, 606188979, 599939609, 593690239, 587440869, 581191499,
  574942129, 568692759, 562443389, 556194019, 549944648, 543695277, 537445906, 531196535, 524947164, 518697793,
  512448422, 506199051, 499949680, 493700309, 487450938, 481201567, 474952196, 468702825, 462453454, 456204083,
  449954712, 443705341, 437455970, 431206599, 424957228, 418707857, 412458486, 406209115, 399959744, 393710373,
  387461002, 381211631, 374962260, 368712889, 362463518, 356214147, 349964776, 343715405, 337466034, 331216663,
  324967292, 318717921, 312468550, 306219179, 299969808, 293720437, 287471066, 281221695, 274972324, 268722953,
  262473582, 256224211, 249974840, 243725469, 237476098, 231226727, 224977356, 218727985, 212478614, 206229243,
  199979872, 193730501, 187481130, 181231759, 174982388, 168733017, 162483646, 156234275, 149984904, 143735533,
  137486162, 131236791, 124987420, 118738049, 112488678, 106239307, 99989936, 93740565, 87491194, 81241823,
  74992452, 68743081, 62493710, 56244339, 49994968, 43745597, 37496226, 31246855, 24997484, 18748113,
  12498742, 6249371, 0]

private def u130 : List Nat :=
[0, 106797233, 212878028, 318242033, 422888868, 526818126, 630029368, 732522126, 834295901, 935350158,
  1035684328, 1135297805, 1234189944, 1332360061, 1429807429, 1526531276, 1622530786, 1717805093, 1812353280, 1906174376,
  1999267353, 2091631121, 2183264527, 2274166348, 2364335289, 2453769975, 2542468946, 2630430652, 2717653441, 2804135552,
  2889875104, 2974870079, 3059118309, 3142617449, 3225364944, 3307362918, 3388613538, 3469118852, 3548880746, 3627901153,
  3706181970, 3783725775, 3860533786, 3936607830, 4011949696, 4086561136, 4160443865, 4233599560, 4306029862, 4377736373,
  4448720612, 4518984108, 4588528351, 4657354793, 4725464849, 4792859896, 4859541225, 4925510136, 4990767893, 5055315719,
  5119154800, 5182286233, 5244711126, 5306430548, 5367445529, 5427757060, 5487366090, 5546273531, 5604480253, 5661987032,
  5718794658, 5774903880, 5830315405, 5885029899, 5939047986, 5992370922, 6045000481, 6096937028, 6148180998, 6198732667,
  6248592268, 6297760106, 6346236322, 6394021011, 6441114953, 6487518144, 6533230532, 6578252018, 6622582452, 6666221637,
  6709169326, 6751425352, 6792989363, 6833860957, 6874039677, 6913525151, 6952316814, 6990414043, 7027816303, 7064522857,
  7100533351, 7135847073, 7170463100, 7204380447, 7237598064, 7270114837, 7301929746, 7333041540, 7363448900, 7393150435,
  7422144681, 7450430273, 7478005595, 7504868951, 7531018566, 7556452844, 7581169978, 7605167673, 7628443962, 7650996689,
  7672823431, 7693921982, 7714289689, 7733924193, 7752822581, 7770982125, 7788399896, 7805072829, 7820997758, 7836171357,
  7850590127, 7864250453, 7877148565, 7889280533, 7900642275, 7911229493, 7921037890, 7930062776, 7938299253, 7945742202,
  7952386269, 7958225847, 7963255067, 7967467769, 7970857491, 7973417442, 7975140564, 7976019301, 7976045679, 7975211269,
  7973507143, 7970923820, 7967451213, 7963078552, 7957794340, 7951586159, 7944440603, 7936343121, 7927277816, 7917227202,
  7906171838, 7894089880, 7880956417, 7866741753, 7852051440, 7836893402, 7821254258, 7805115025, 7788483644, 7771357235,
  7753826492, 7735717116, 7717109392, 7698000309, 7678386813, 7658265810, 7637634161, 7616488685, 7594826155, 7572637396,
  7549924996, 7526685587, 7502915751, 7478612021, 7453770878, 7428382559, 7402449637, 7375968431, 7348935215, 7321346181,
  7293191007, 7264472252, 7235185952, 7205328051, 7174894441, 7143880947, 7112283325, 7080097260, 7047311437, 7013928329,
  6979943398, 6945352026, 6910149512, 6874331074, 6837979620, 6801163527, 6763701456, 6725603020, 6686847940, 6647430716,
  6607361135, 6566618109, 6525195844, 6483183457, 6440479756, 6397078560, 6352973593, 6308158418, 6262626479, 6216371098,
  6169402573, 6121696742, 6073246483, 6024044479, 5974101286, 5923391224, 5871906502, 5819657829, 5766618267, 5712837009,
  5658267196, 5602880572, 5546668132, 5489620599, 5431728476, 5373002873, 5313412878, 5252948211, 5191598330, 5129352356,
  5066221599, 5002172046, 4937191841, 4871268795, 4804424650, 4736630255, 4667820228, 4598035118, 4527248451, 4455423113,
  4382584963, 4308673841, 4233725172, 4157664559, 4080513204, 4002242315, 3922831069, 3842263557, 3760515505, 3677561435,
  3593382451, 3507954918, 3421254336, 3333256981, 3243930543, 3153270984, 3061222974, 2967754684, 2872832556, 2776420856,
  2678481389, 2578974375, 2477856260, 2375081617, 2270601109, 2164373288, 2056326292, 1946398321, 1834522347, 1720624849,
  1604625137, 1486434785, 1365955232, 1243080918, 1117680748, 989613758, 858717844, 724803422, 587647970, 446979828,
  302467217, 153689672, 0]

private def c172_out : List Nat :=
[0, 88867066, 177161559, 264883872, 352034380, 438613436, 524621373, 610058503, 694925083, 779221384,
  862947654, 946104122, 1028690995, 1110708457, 1192156635, 1273035670, 1353345682, 1433086766, 1512258997, 1590862388,
  1668896967, 1746362739, 1823259685, 1899587763, 1975346906, 2050537023, 2125157999, 2199209653, 2272691820, 2345604309,
  2417946903, 2489719360, 2560921412, 2631553272, 2701615552, 2771107804, 2840029640, 2908380556, 2976160018, 3043367553,
  3110002568, 3176064439, 3241553064, 3306467754, 3370807787, 3434572409, 3497760833, 3560372239, 3622405772, 3683860642,
  3744735923, 3805030654, 3864743835, 3923874535, 3982421678, 4040384149, 4097760902, 4154550741, 4210752761, 4266365792,
  4321388505, 4375819527, 4429657438, 4482900772, 4535548136, 4587597965, 4639048643, 4689898502, 4740145822, 4789788956,
  4838826070, 4887255273, 4935074612, 4982282272, 5028876280, 5074854293, 5120214218, 5164953820, 5209070661, 5252562468,
  5295426631, 5337660760, 5379262047, 5420227823, 5460555268, 5500241456, 5539283387, 5577677935, 5615421844, 5652511769,
  5688944245, 5724715685, 5759822384, 5794260471, 5828026074, 5861115021, 5893522979, 5925245445, 5956277733, 5986614963,
  6016252051, 6045183688, 6073404333, 6100908189, 6127689250, 6153741127, 6179057108, 6203630129, 6227452739, 6250517059,
  6272814741, 6294336910, 6315074127, 6335016243, 6354152344, 6372470633, 6389958274, 6406601204, 6422383848, 6437288773,
  6451296161, 6464382172, 6477083818, 6489399394, 6501327170, 6512865404, 6524073936, 6534980012, 6545489211, 6555599730,
  6565305480, 6574608886, 6583508089, 6592001209, 6600086345, 6607757190, 6615016195, 6621861400, 6628290822, 6634302460,
  6639889769, 6645046118, 6649778551, 6654094193, 6657972434, 6661406415, 6664412684, 6666984348, 6669123947, 6670853171,
  6672136244, 6672966022, 6673344996, 6673280595, 6672760613, 6671782620, 6670344147, 6668442717, 6666075811, 6663245982,
  6659950682, 6656182157, 6651937751, 6647220052, 6642026371, 6636364628, 6630221442, 6623577825, 6616441717, 6608810234,
  6600774068, 6592158916, 6583045061, 6573429489, 6563309143, 6552680926, 6541541696, 6529888268, 6517717412, 6505019951,
  6491798468, 6478049592, 6463769902, 6448955928, 6433604146, 6417704791, 6401260431, 6384267381, 6366721912, 6348620212,
  6329951954, 6310719694, 6290919463, 6270547202, 6249598798, 6228070071, 6205956774, 6183254585, 6159952186, 6136052045,
  6111549619, 6086440284, 6060719335, 6034381986, 6007511137, 5980175160, 5952192712, 5923573399, 5894296937, 5864357819,
  5833765826, 5802499864, 5770554133, 5738017743, 5704789495, 5670863201, 5636232577, 5600891180, 5564832445, 5528049688,
  5490553198, 5452318805, 5413339379, 5373607595, 5333133999, 5291892901, 5249876502, 5207095501, 5163522950, 5119208031,
  5074103875, 5028182215, 4981434035, 4933850045, 4885420736, 4836157206, 4786028531, 4735024416, 4683134306, 4630347307,
  4576674715, 4522082500, 4466558790, 4410091380, 4352701994, 4294361463, 4235004386, 4174671291, 4113335684, 4050960430,
  3987571364, 3923108303, 3857606646, 3790991971, 3723285452, 3654458268, 3584489566, 3513363404, 3441055474, 3367540263,
  3292798835, 3216807515, 3139541760, 3060977799, 2981083273, 2899854092, 2817234868, 2733193711, 2647696997, 2560708920,
  2472191208, 2382103996, 2290403636, 2197044600, 2101977436, 2005160572, 1906522005, 1805999777, 1703526681, 1599028991,
  1492425781, 1383628350, 1272537812, 1159048215, 1043027987, 924335567, 802808084, 678254930, 550452151, 419125939,
  283940933, 144469505, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 292 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 162 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 45858984 46214480 1000000 tailC_130_1024 162 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 93024359892 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    93024359892 * 355496 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 292, (runPrimalTours 292 130 1024 40 (gsInitList180 292)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 292) (b := 130) (epsP := 1024) (s_sub_b := 162) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 45858984) (bp := 46214480) (p := 355496) (q := 1000000)
    (D := 1000000000) (A := 93024359892) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 292 172 44000 9 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 120) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 292 W14_D_FIN W14_EPS_172 (runCone 292 w14OuterCone c172_out) = 88867064 := by
  change gsClosingVal 292 172 44000 c172_out = 88867064
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 88867064 D24 (14132045 * 14132045) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 292 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 292 292 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 292 292 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 292, (gsSchedUQ24_180 292 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 292 w14OuterStages = (runPrimalTours 292 172 W14_EPS_172 9 (runPrimalTours 292 130 W14_EPS_PRE 40 (gsInitList180 292))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 292 w14OuterStages = (runPrimalTours 292 172 44000 9 (runPrimalTours 292 130 1024 40 (gsInitList180 292))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 9 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 292 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 292) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 292) (le_refl 292)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 292) (le_refl 292)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 88867064 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 292 W14_D_FIN W14_EPS_172
            (runCone 292 w14OuterCone (gsSchedUQ24_180 292 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 292 W14_D_FIN W14_EPS_172 (runCone 292 w14OuterCone c172_out) := hmono_n
      _ = 88867064 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((88867064 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((14132045 * 14132045 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
