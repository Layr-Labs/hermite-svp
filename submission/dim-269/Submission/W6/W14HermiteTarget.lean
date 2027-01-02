import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 269` Hermite Multiplier (`gamma = 11802056 / 1000000 = 11.802056`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x8` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `82820806` (`gamma_exact = 11.801804 <= 11.802056`).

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
def W14_GAMMA_NUM : Nat := 11802056
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 8 W14_EPS_172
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
[0, 676937984, 1348824192, 2015658624, 2677441280, 3334172160, 3985851264, 4632478592, 5274054144, 5910577920,
  6542049920, 7168470144, 7789838592, 8406155264, 9017420160, 9623633280, 10224794624, 10820904192, 11411961984, 11997968000,
  12578922240, 13154824704, 13725675392, 14291474304, 14852221440, 15407916800, 15958560384, 16504152192, 17044692224, 17580180480,
  18110616960, 18636001664, 19156334592, 19671615744, 20181845120, 20687022720, 21187148544, 21682222592, 22172244864, 22657215360,
  23137134080, 23612001024, 24081816192, 24546579584, 25006291200, 25460951040, 25910559104, 26355115392, 26794619904, 27229072640,
  27658473600, 28082822784, 28502120192, 28916365824, 29325559680, 29729701760, 30128792064, 30522830592, 30911817344, 31295752320,
  31674635520, 32048466944, 32417246592, 32780974464, 33139650560, 33493274880, 33841847424, 34185368192, 34523837184, 34857254400,
  35185619840, 35508933504, 35827195392, 36140405504, 36448563840, 36751670400, 37049725184, 37342728192, 37630679424, 37913578880,
  38191426560, 38464222464, 38731966592, 38994658944, 39252299520, 39504888320, 39752425344, 39994910592, 40232344064, 40464725760,
  40692055680, 40914333824, 41131560192, 41343734784, 41550857600, 41752928640, 41949947904, 42141915392, 42328831104, 42510695040,
  42687507200, 42859267584, 43025976192, 43187633024, 43344238080, 43495791360, 43642292864, 43783742592, 43920140544, 44051486720,
  44177781120, 44299023744, 44415214592, 44526353664, 44632440960, 44733476480, 44829460224, 44920392192, 45006272384, 45087100800,
  45162877440, 45233602304, 45299275392, 45359896704, 45415466240, 45465984000, 45511449984, 45551864192, 45587226624, 45617537280,
  45642796160, 45663003264, 45678158592, 45688262144, 45693313920, 45693313920, 45688262144, 45678158592, 45663003264, 45642796160,
  45617537280, 45587226624, 45551864192, 45511449984, 45465984000, 45415466240, 45359896704, 45299275392, 45233602304, 45162877440,
  45087100800, 45006272384, 44920392192, 44829460224, 44733476480, 44632440960, 44526353664, 44415214592, 44299023744, 44177781120,
  44051486720, 43920140544, 43783742592, 43642292864, 43495791360, 43344238080, 43187633024, 43025976192, 42859267584, 42687507200,
  42510695040, 42328831104, 42141915392, 41949947904, 41752928640, 41550857600, 41343734784, 41131560192, 40914333824, 40692055680,
  40464725760, 40232344064, 39994910592, 39752425344, 39504888320, 39252299520, 38994658944, 38731966592, 38464222464, 38191426560,
  37913578880, 37630679424, 37342728192, 37049725184, 36751670400, 36448563840, 36140405504, 35827195392, 35508933504, 35185619840,
  34857254400, 34523837184, 34185368192, 33841847424, 33493274880, 33139650560, 32780974464, 32417246592, 32048466944, 31674635520,
  31295752320, 30911817344, 30522830592, 30128792064, 29729701760, 29325559680, 28916365824, 28502120192, 28082822784, 27658473600,
  27229072640, 26794619904, 26355115392, 25910559104, 25460951040, 25006291200, 24546579584, 24081816192, 23612001024, 23137134080,
  22657215360, 22172244864, 21682222592, 21187148544, 20687022720, 20181845120, 19671615744, 19156334592, 18636001664, 18110616960,
  17580180480, 17044692224, 16504152192, 15958560384, 15407916800, 14852221440, 14291474304, 13725675392, 13154824704, 12578922240,
  11997968000, 11411961984, 10820904192, 10224794624, 9623633280, 9017420160, 8406155264, 7789838592, 7168470144, 6542049920,
  5910577920, 5274054144, 4632478592, 3985851264, 3334172160, 2677441280, 2015658624, 1348824192, 676937984, 0]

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
[0, 98623091, 196511927, 293665048, 390080904, 485757843, 580694104, 674887806, 768336931, 861039311,
  952992601, 1044194246, 1134646370, 1224351140, 1313310604, 1401526648, 1489001205, 1575736172, 1661734127, 1746996288,
  1831524482, 1915320498, 1998386088, 2080722967, 2162332812, 2243217264, 2323377925, 2402816314, 2481533960, 2559532353,
  2636812945, 2713377151, 2789226348, 2864361827, 2938784888, 3012496795, 3085498771, 3157792002, 3229377585, 3300256628,
  3370430200, 3439899331, 3508665012, 3576728192, 3644089783, 3710750655, 3776711584, 3841973360, 3906536732, 3970402407,
  4033571051, 4096043288, 4157820374, 4218904083, 4279294780, 4338992900, 4397998719, 4456312470, 4513934458, 4570864824,
  4627103663, 4682651755, 4737509096, 4791675634, 4845151270, 4897935854, 4950029189, 5001431028, 5052141204, 5102159365,
  5151485109, 5200117979, 5248057603, 5295303416, 5341854795, 5387711205, 5432871909, 5477336553, 5521104425, 5564174602,
  5606546099, 5648217866, 5689188789, 5729457848, 5769023792, 5807885302, 5846040987, 5883489383, 5920229125, 5956258597,
  5991576103, 6026179868, 6060068296, 6093239580, 6125691425, 6157421864, 6188428741, 6218709633, 6248262334, 6277084191,
  6305172845, 6332525383, 6359139077, 6385010998, 6410138081, 6434517160, 6458144909, 6481017829, 6503132305, 6524484567,
  6545070685, 6564886577, 6583927945, 6602190492, 6619669528, 6636360155, 6652257254, 6667355471, 6681649199, 6695132569,
  6707799421, 6719643293, 6730657394, 6740834666, 6750167553, 6758648081, 6766267821, 6773017845, 6778888672, 6783870215,
  6787951704, 6791121642, 6793367611, 6794676205, 6795032873, 6794421718, 6792825254, 6790224040, 6786596232, 6781916919,
  6776156405, 6769920242, 6763216354, 6756031360, 6748346277, 6740169046, 6731496787, 6722420194, 6712764968, 6702611394,
  6691956461, 6680797115, 6669130262, 6656952763, 6644261437, 6631053057, 6617318448, 6603060198, 6588274939, 6572959253,
  6557109673, 6540722680, 6523788511, 6506309739, 6488282683, 6469703617, 6450568733, 6430867709, 6410603104, 6389770954,
  6368367203, 6346387743, 6323828399, 6300684927, 6276953012, 6252621339, 6227692381, 6202161600, 6176024377, 6149276013,
  6121911725, 6094014420, 6065652477, 6036644556, 6007000270, 5976699340, 5945736266, 5914120835, 5881831959, 5848863844,
  5815305607, 5781056056, 5746109010, 5710458193, 5674097168, 5637019379, 5599218148, 5560703773, 5521452092, 5481455983,
  5440708129, 5399219086, 5356963174, 5313932602, 5270138079, 5225552667, 5180225559, 5134109896, 5087177422, 5039419132,
  4990825749, 4941387776, 4891116323, 4839980478, 4787969961, 4735074230, 4681282406, 4626605799, 4571010396, 4514484341,
  4457015445, 4398625450, 4339285205, 4278929328, 4217598368, 4155265851, 4091894663, 4027510663, 3962053691, 3895559172,
  3827952709, 3759255504, 3689438765, 3618481669, 3546368307, 3473074405, 3398574485, 3322849651, 3245876268, 3167629836,
  3088086631, 3007214343, 2925008934, 2841415074, 2756400934, 2669932956, 2581975406, 2492490089, 2401437225, 2308773260,
  2214452767, 2118426409, 2020652738, 1921059892, 1819586071, 1716164247, 1610720899, 1503175337, 1393439135, 1281413732,
  1166993568, 1050047548, 930434708, 807992944, 682532672, 553831370, 421617378, 285558917, 145235521, 0]

private def eVec130 : List Nat :=
[0, 23708447, 47092763, 70152020, 92885320, 115291803, 137370638, 159121028, 180542206, 201633437,
  222394017, 242823273, 262923753, 282697987, 302148483, 321277732, 340088205, 358582354, 376762613, 394631397,
  412191100, 429444101, 446392759, 463039414, 479386391, 495435994, 511190511, 526652211, 541823348, 556706156,
  571302853, 585615640, 599646700, 613398202, 626872295, 640071114, 652996776, 665651381, 678037016, 690155749,
  702009633, 713600706, 724930988, 736002488, 746817193, 757377082, 767684112, 777740230, 787547365, 797107434,
  806422335, 815493956, 824324167, 832914825, 841267774, 849384842, 857267843, 864918578, 872338833, 879530382,
  886494983, 893234383, 899750313, 906044493, 912118629, 917974413, 923613524, 929037630, 934248384, 939247428,
  944036390, 948616886, 952990520, 957158883, 961123553, 964886098, 968448073, 971811021, 974976472, 977945945,
  980720949, 983302978, 985693518, 987894042, 989906011, 991730875, 993370074, 994825037, 996097179, 997187908,
  998098619, 998830697, 999385516, 999764439, 999968819, 1000000000, 999859313, 999548081, 999067615, 998419217,
  997604179, 996623782, 995479300, 994171993, 992703115, 991073909, 989285606, 987339433, 985236602, 982978319,
  980565780, 978000170, 975282669, 972414444, 969396654, 966230450, 962916974, 959457359, 955852728, 952104197,
  948212874, 944179856, 940006233, 935693088, 931241493, 926652513, 921927205, 917066618, 912071792, 906943760,
  901683547, 896292170, 890770637, 885119949, 879341100, 873435077, 867402857, 861245410, 854963701, 848558685,
  842031311, 835503937, 828976563, 822449189, 815921815, 809394441, 802867067, 796339693, 789812319, 783284945,
  776757571, 770230197, 763702823, 757175449, 750648075, 744120701, 737593327, 731065953, 724538579, 718011205,
  711483831, 704956457, 698429083, 691901709, 685374335, 678846961, 672319587, 665792213, 659264839, 652737465,
  646210091, 639682717, 633155343, 626627969, 620100595, 613573221, 607045847, 600518473, 593991099, 587463725,
  580936351, 574408977, 567881603, 561354229, 554826855, 548299481, 541772107, 535244733, 528717359, 522189985,
  515662611, 509135237, 502607863, 496080489, 489553115, 483025741, 476498367, 469970993, 463443619, 456916245,
  450388871, 443861497, 437334123, 430806749, 424279375, 417752000, 411224625, 404697250, 398169875, 391642500,
  385115125, 378587750, 372060375, 365533000, 359005625, 352478250, 345950875, 339423500, 332896125, 326368750,
  319841375, 313314000, 306786625, 300259250, 293731875, 287204500, 280677125, 274149750, 267622375, 261095000,
  254567625, 248040250, 241512875, 234985500, 228458125, 221930750, 215403375, 208876000, 202348625, 195821250,
  189293875, 182766500, 176239125, 169711750, 163184375, 156657000, 150129625, 143602250, 137074875, 130547500,
  124020125, 117492750, 110965375, 104438000, 97910625, 91383250, 84855875, 78328500, 71801125, 65273750,
  58746375, 52219000, 45691625, 39164250, 32636875, 26109500, 19582125, 13054750, 6527375, 0]

private def u130 : List Nat :=
[0, 98623092, 196511928, 293665049, 390080905, 485757844, 580694105, 674887807, 768336932, 861039312,
  952992602, 1044194247, 1134646371, 1224351141, 1313310605, 1401526649, 1489001206, 1575736173, 1661734128, 1746996289,
  1831524483, 1915320499, 1998386089, 2080722968, 2162332813, 2243217265, 2323377926, 2402816315, 2481533961, 2559532354,
  2636812946, 2713377152, 2789226349, 2864361828, 2938784889, 3012496796, 3085498772, 3157792003, 3229377586, 3300256629,
  3370430201, 3439899332, 3508665013, 3576728193, 3644089784, 3710750656, 3776711585, 3841973361, 3906536733, 3970402408,
  4033571052, 4096043289, 4157820375, 4218904084, 4279294781, 4338992901, 4397998720, 4456312471, 4513934459, 4570864825,
  4627103664, 4682651756, 4737509097, 4791675635, 4845151271, 4897935855, 4950029190, 5001431029, 5052141205, 5102159366,
  5151485110, 5200117980, 5248057604, 5295303417, 5341854796, 5387711206, 5432871910, 5477336554, 5521104426, 5564174603,
  5606546100, 5648217867, 5689188790, 5729457849, 5769023793, 5807885303, 5846040988, 5883489384, 5920229126, 5956258598,
  5991576104, 6026179869, 6060068297, 6093239581, 6125691426, 6157421865, 6188428742, 6218709634, 6248262335, 6277084192,
  6305172846, 6332525384, 6359139078, 6385010999, 6410138082, 6434517161, 6458144910, 6481017830, 6503132306, 6524484568,
  6545070686, 6564886578, 6583927946, 6602190493, 6619669529, 6636360156, 6652257255, 6667355472, 6681649200, 6695132570,
  6707799422, 6719643294, 6730657395, 6740834667, 6750167554, 6758648082, 6766267822, 6773017846, 6778888673, 6783870216,
  6787951705, 6791121643, 6793367612, 6794676206, 6795032874, 6794421719, 6792825255, 6790224041, 6786596233, 6781916920,
  6776156406, 6769920243, 6763216355, 6756031361, 6748346278, 6740169047, 6731496788, 6722420195, 6712764969, 6702611395,
  6691956462, 6680797116, 6669130263, 6656952764, 6644261438, 6631053058, 6617318449, 6603060199, 6588274940, 6572959254,
  6557109674, 6540722681, 6523788512, 6506309740, 6488282684, 6469703618, 6450568734, 6430867710, 6410603105, 6389770955,
  6368367204, 6346387744, 6323828400, 6300684928, 6276953013, 6252621340, 6227692382, 6202161601, 6176024378, 6149276014,
  6121911726, 6094014421, 6065652478, 6036644557, 6007000271, 5976699341, 5945736267, 5914120836, 5881831960, 5848863845,
  5815305608, 5781056057, 5746109011, 5710458194, 5674097169, 5637019380, 5599218149, 5560703774, 5521452093, 5481455984,
  5440708130, 5399219087, 5356963175, 5313932603, 5270138080, 5225552668, 5180225560, 5134109897, 5087177423, 5039419133,
  4990825750, 4941387777, 4891116324, 4839980479, 4787969962, 4735074231, 4681282407, 4626605800, 4571010397, 4514484342,
  4457015446, 4398625451, 4339285206, 4278929329, 4217598369, 4155265852, 4091894664, 4027510664, 3962053692, 3895559173,
  3827952710, 3759255505, 3689438766, 3618481670, 3546368308, 3473074406, 3398574486, 3322849652, 3245876269, 3167629837,
  3088086632, 3007214344, 2925008935, 2841415075, 2756400935, 2669932957, 2581975407, 2492490090, 2401437226, 2308773261,
  2214452768, 2118426410, 2020652739, 1921059893, 1819586072, 1716164248, 1610720900, 1503175338, 1393439136, 1281413733,
  1166993569, 1050047549, 930434709, 807992945, 682532673, 553831371, 421617379, 285558918, 145235522, 0]

private def c172_out : List Nat :=
[0, 82820807, 165072588, 246755227, 327868545, 408412375, 488386527, 567790785, 646624906, 724888621,
  802582145, 879706089, 956260005, 1032243505, 1107656085, 1182497211, 1256766410, 1330463089, 1403586624, 1476136913,
  1548113267, 1619514964, 1690341250, 1760591338, 1830264408, 1899359605, 1967876139, 2035813084, 2103169479, 2169944324,
  2236136688, 2301745495, 2366769630, 2431208047, 2495059550, 2558323234, 2620997929, 2683082306, 2744574992, 2805474567,
  2865779565, 2925488593, 2984600086, 3043112428, 3101023952, 3158332936, 3215037734, 3271136513, 3326627380, 3381508383,
  3435777707, 3489433379, 3542473056, 3594894645, 3646695912, 3697874418, 3748427889, 3798353716, 3847649509, 3896312460,
  3944339901, 3991729010, 4038476863, 4084580458, 4130036670, 4174842244, 4218993833, 4262487973, 4305321077, 4347489440,
  4388989192, 4429816459, 4469967070, 4509436692, 4548220822, 4586314775, 4623713669, 4660412421, 4696405723, 4731688033,
  4766253553, 4800096278, 4833209819, 4865587464, 4897222150, 4928106425, 4958232410, 4987591757, 5016175591, 5043974473,
  5070978253, 5097176019, 5122555973, 5147105279, 5170809873, 5193654182, 5215620772, 5236689825, 5256837500, 5276600811,
  5295978052, 5314967492, 5333567391, 5351837588, 5369805329, 5387376193, 5404548377, 5421315792, 5437680863, 5453641731,
  5469196516, 5484343317, 5499075827, 5513396497, 5527303366, 5540794453, 5553867756, 5566516729, 5578734743, 5590528840,
  5601906147, 5612846053, 5623341699, 5633409632, 5643042961, 5652244225, 5661035113, 5669379850, 5677271292, 5684711931,
  5691709194, 5698250876, 5704334547, 5709957739, 5715117974, 5719812732, 5724044568, 5727810932, 5731104071, 5733921329,
  5736265294, 5738133278, 5739533200, 5740451679, 5740869727, 5740795284, 5740225465, 5739250964, 5737697477, 5735645287,
  5733091379, 5730032698, 5726466145, 5722388579, 5717796815, 5712687624, 5707051828, 5700892010, 5694204799, 5686986774,
  5679234465, 5670944348, 5662106658, 5652723963, 5642792578, 5632308774, 5621268738, 5609662145, 5597491550, 5584752984,
  5571442388, 5557555649, 5543088587, 5528036954, 5512396430, 5496155696, 5479317220, 5461876459, 5443828789, 5425169505,
  5405893820, 5386084635, 5365810323, 5344889540, 5323331892, 5301117094, 5278239641, 5254709313, 5230505016, 5205620949,
  5180146224, 5153979640, 5127115010, 5099546051, 5071266318, 5042269248, 5012548156, 4982113331, 4950940603, 4919022842,
  4886352723, 4852940791, 4818761358, 4783806624, 4748087288, 4711576402, 4674323148, 4636280657, 4597420662, 4557734147,
  4517211822, 4475844178, 4433642313, 4390575303, 4346632853, 4301804408, 4256079074, 4209468147, 4161937597, 4113475552,
  4064069806, 4013742084, 3962463218, 3910167805, 3856896375, 3802622433, 3747308843, 3690981442, 3633580046, 3575140054,
  3515587044, 3454942190, 3393176671, 3330269634, 3266205137, 3200958872, 3134505325, 3066825562, 2997895907, 2927691817,
  2856189521, 2783356660, 2709189143, 2633631584, 2556652092, 2478217043, 2398290631, 2316834584, 2233809037, 2149170342,
  2062872970, 1974867471, 1885112272, 1793535369, 1700074806, 1604663375, 1507227350, 1407685805, 1305950039, 1201921166,
  1095493234, 986534671, 874903916, 760438098, 642946608, 522205494, 397940946, 269817604, 137407840, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 269 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 139 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 37742949 38035530 1000000 tailC_130_1024 139 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 81457318295 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    81457318295 * 292581 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 269, (runPrimalTours 269 130 1024 40 (gsInitList180 269)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 269) (b := 130) (epsP := 1024) (s_sub_b := 139) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 37742949) (bp := 38035530) (p := 292581) (q := 1000000)
    (D := 1000000000) (A := 81457318295) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 269 172 44000 8 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 97) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 269 W14_D_FIN W14_EPS_172 (runCone 269 w14OuterCone c172_out) = 82820806 := by
  change gsClosingVal 269 172 44000 c172_out = 82820806
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 82820806 D24 (11802056 * 11802056) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 269 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 269 269 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 269 269 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 269, (gsSchedUQ24_180 269 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 269 w14OuterStages = (runPrimalTours 269 172 W14_EPS_172 8 (runPrimalTours 269 130 W14_EPS_PRE 40 (gsInitList180 269))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 269 w14OuterStages = (runPrimalTours 269 172 44000 8 (runPrimalTours 269 130 1024 40 (gsInitList180 269))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 8 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 269 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 269) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 269) (le_refl 269)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 269) (le_refl 269)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 82820806 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 269 W14_D_FIN W14_EPS_172
            (runCone 269 w14OuterCone (gsSchedUQ24_180 269 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 269 W14_D_FIN W14_EPS_172 (runCone 269 w14OuterCone c172_out) := hmono_n
      _ = 82820806 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((82820806 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((11802056 * 11802056 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
