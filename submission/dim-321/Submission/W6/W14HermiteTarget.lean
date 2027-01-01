import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 321` Hermite Multiplier (`gamma = 17962054 / 1000000 = 17.962054`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x11` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `96913738` (`gamma_exact = 17.961929 <= 17.962054`).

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
def W14_GAMMA_NUM : Nat := 17962054
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 11 W14_EPS_172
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
[0, 808284160, 1611516544, 2409697152, 3202825984, 3990903040, 4773928320, 5551901824, 6324823552, 7092693504,
  7855511680, 8613278080, 9365992704, 10113655552, 10856266624, 11593825920, 12326333440, 13053789184, 13776193152, 14493545344,
  15205845760, 15913094400, 16615291264, 17312436352, 18004529664, 18691571200, 19373560960, 20050498944, 20722385152, 21389219584,
  22051002240, 22707733120, 23359412224, 24006039552, 24647615104, 25284138880, 25915610880, 26542031104, 27163399552, 27779716224,
  28390981120, 28997194240, 29598355584, 30194465152, 30785522944, 31371528960, 31952483200, 32528385664, 33099236352, 33665035264,
  34225782400, 34781477760, 35332121344, 35877713152, 36418253184, 36953741440, 37484177920, 38009562624, 38529895552, 39045176704,
  39555406080, 40060583680, 40560709504, 41055783552, 41545805824, 42030776320, 42510695040, 42985561984, 43455377152, 43920140544,
  44379852160, 44834512000, 45284120064, 45728676352, 46168180864, 46602633600, 47032034560, 47456383744, 47875681152, 48289926784,
  48699120640, 49103262720, 49502353024, 49896391552, 50285378304, 50669313280, 51048196480, 51422027904, 51790807552, 52154535424,
  52513211520, 52866835840, 53215408384, 53558929152, 53897398144, 54230815360, 54559180800, 54882494464, 55200756352, 55513966464,
  55822124800, 56125231360, 56423286144, 56716289152, 57004240384, 57287139840, 57564987520, 57837783424, 58105527552, 58368219904,
  58625860480, 58878449280, 59125986304, 59368471552, 59605905024, 59838286720, 60065616640, 60287894784, 60505121152, 60717295744,
  60924418560, 61126489600, 61323508864, 61515476352, 61702392064, 61884256000, 62061068160, 62232828544, 62399537152, 62561193984,
  62717799040, 62869352320, 63015853824, 63157303552, 63293701504, 63425047680, 63551342080, 63672584704, 63788775552, 63899914624,
  64006001920, 64107037440, 64203021184, 64293953152, 64379833344, 64460661760, 64536438400, 64607163264, 64672836352, 64733457664,
  64789027200, 64839544960, 64885010944, 64925425152, 64960787584, 64991098240, 65016357120, 65036564224, 65051719552, 65061823104,
  65066874880, 65066874880, 65061823104, 65051719552, 65036564224, 65016357120, 64991098240, 64960787584, 64925425152, 64885010944,
  64839544960, 64789027200, 64733457664, 64672836352, 64607163264, 64536438400, 64460661760, 64379833344, 64293953152, 64203021184,
  64107037440, 64006001920, 63899914624, 63788775552, 63672584704, 63551342080, 63425047680, 63293701504, 63157303552, 63015853824,
  62869352320, 62717799040, 62561193984, 62399537152, 62232828544, 62061068160, 61884256000, 61702392064, 61515476352, 61323508864,
  61126489600, 60924418560, 60717295744, 60505121152, 60287894784, 60065616640, 59838286720, 59605905024, 59368471552, 59125986304,
  58878449280, 58625860480, 58368219904, 58105527552, 57837783424, 57564987520, 57287139840, 57004240384, 56716289152, 56423286144,
  56125231360, 55822124800, 55513966464, 55200756352, 54882494464, 54559180800, 54230815360, 53897398144, 53558929152, 53215408384,
  52866835840, 52513211520, 52154535424, 51790807552, 51422027904, 51048196480, 50669313280, 50285378304, 49896391552, 49502353024,
  49103262720, 48699120640, 48289926784, 47875681152, 47456383744, 47032034560, 46602633600, 46168180864, 45728676352, 45284120064,
  44834512000, 44379852160, 43920140544, 43455377152, 42985561984, 42510695040, 42030776320, 41545805824, 41055783552, 40560709504,
  40060583680, 39555406080, 39045176704, 38529895552, 38009562624, 37484177920, 36953741440, 36418253184, 35877713152, 35332121344,
  34781477760, 34225782400, 33665035264, 33099236352, 32528385664, 31952483200, 31371528960, 30785522944, 30194465152, 29598355584,
  28997194240, 28390981120, 27779716224, 27163399552, 26542031104, 25915610880, 25284138880, 24647615104, 24006039552, 23359412224,
  22707733120, 22051002240, 21389219584, 20722385152, 20050498944, 19373560960, 18691571200, 18004529664, 17312436352, 16615291264,
  15913094400, 15205845760, 14493545344, 13776193152, 13053789184, 12326333440, 11593825920, 10856266624, 10113655552, 9365992704,
  8613278080, 7855511680, 7092693504, 6324823552, 5551901824, 4773928320, 3990903040, 3202825984, 2409697152, 1611516544,
  808284160, 0]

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
[0, 116897644, 233080685, 348549246, 463303440, 577343372, 690669136, 803280818, 915178492, 1026362221,
  1136832056, 1246588037, 1355630192, 1463958535, 1571573067, 1678473776, 1784660636, 1890133605, 1994892624, 2098937620,
  2202268501, 2304885158, 2406787464, 2507975273, 2608448419, 2708206717, 2807249959, 2905577916, 3003190336, 3100086944,
  3196267440, 3291731498, 3386478767, 3480508866, 3573821387, 3666415893, 3758291915, 3849448954, 3939886475, 4029603909,
  4118600650, 4206876053, 4294429434, 4381260065, 4467367176, 4552749949, 4637407519, 4721338970, 4804543330, 4887019571,
  4968766603, 5049783273, 5130068358, 5209620563, 5288438512, 5366520747, 5443865717, 5520471770, 5596337145, 5671459961,
  5745838200, 5819469694, 5892352098, 5964482857, 6035864095, 6106497979, 6176386557, 6245531715, 6313935386, 6381599466,
  6448526534, 6514717809, 6580175117, 6644900247, 6708894951, 6772160944, 6834699903, 6896513468, 6957603242, 7017970745,
  7077617505, 7136545012, 7194754718, 7252248038, 7309026349, 7365090942, 7420443117, 7475084138, 7529015228, 7582237573,
  7634752270, 7686560427, 7737663113, 7788061358, 7837756153, 7886748447, 7935039152, 7982629137, 8029519180, 8075710070,
  8121202556, 8165997345, 8210095103, 8253496453, 8296202653, 8338215476, 8379535286, 8420162520, 8460097453, 8499340318,
  8537891420, 8575750900, 8612918853, 8649396059, 8685182514, 8720278166, 8754682916, 8788396614, 8821419063, 8853750016,
  8885389305, 8916336580, 8946591438, 8976153422, 9005022160, 9033197087, 9060677580, 9087463104, 9113552922, 9138946680,
  9163643666, 9187642957, 9210943568, 9233544449, 9255444486, 9276642658, 9297137716, 9316928339, 9336013138, 9354390648,
  9372059504, 9389018090, 9405264710, 9420797589, 9435615131, 9449715529, 9463096488, 9475756041, 9487692032, 9498902038,
  9509383853, 9519134824, 9528152592, 9536434244, 9543977052, 9550778087, 9556834284, 9562142477, 9566699340, 9570501374,
  9573544964, 9575826340, 9577341572, 9578086578, 9578057060, 9577248721, 9575656871, 9573276612, 9570102825, 9566130156,
  9561352998, 9555765482, 9549361448, 9542134434, 9534077649, 9525184035, 9515446036, 9504855678, 9493404532, 9481083670,
  9467883611, 9453794268, 9438804871, 9422903923, 9406079006, 9388316714, 9369602496, 9349920455, 9329253105, 9307581005,
  9284882311, 9261132112, 9236300712, 9210993663, 9185218888, 9158963008, 9132207039, 9104958922, 9077215776, 9049068297,
  9020342185, 8991117725, 8961391905, 8931161673, 8900423934, 8869175549, 8837413337, 8805134071, 8772328576, 8738999440,
  8705143295, 8670756723, 8635836257, 8600378378, 8564373323, 8527823665, 8490725723, 8453075771, 8414870001, 8376098090,
  8336762599, 8296859563, 8256384926, 8215334580, 8173704350, 8131489992, 8088687191, 8045284632, 8001284788, 7956683121,
  7911475012, 7865655762, 7819220588, 7772252397, 7724819568, 7676740761, 7628025589, 7578653773, 7528619813, 7477933496,
  7426573734, 7374534733, 7321905610, 7268585173, 7214567241, 7159845538, 7104413627, 7048264951, 6991392834, 6933807573,
  6875485006, 6816418010, 6756599270, 6696039341, 6634712543, 6572611085, 6509745676, 6446089378, 6381691384, 6316504835,
  6250501475, 6183672299, 6116008029, 6047499169, 5978156829, 5907950098, 5836868695, 5764902078, 5692039368, 5618291875,
  5543625586, 5468028645, 5391488863, 5314027982, 5235616851, 5156190088, 5075788242, 4994384839, 4911942765, 4828487879,
  4743960021, 4658394615, 4571717266, 4483949175, 4395061550, 4305033568, 4213849320, 4121484532, 4027913726, 3933118006,
  3837073737, 3739756419, 3641142328, 3541199153, 3439922858, 3337258112, 3233173086, 3127634222, 3020605786, 2912049583,
  2801925833, 2690190982, 2576799603, 2461702359, 2344857802, 2226194070, 2105649363, 1983156653, 1858642419, 1732025971,
  1603218883, 1472122594, 1338631544, 1202614638, 1063930912, 922418262, 777887103, 630114915, 478830036, 323700689,
  164306407, 0]

private def eVec130 : List Nat :=
[0, 17866593, 35574942, 53124511, 70514785, 87745262, 104815462, 121724917, 138473180, 155059817,
  171484413, 187746566, 203845892, 219782022, 235554603, 251163294, 266607774, 281887731, 297002873, 311952918,
  326737600, 341356666, 355809879, 370097011, 384217852, 398172203, 411959876, 425580700, 439034513, 452321166,
  465440524, 478392462, 491176868, 503793640, 516242689, 528523938, 540637319, 552582776, 564360264, 575969749,
  587411205, 598684620, 609789990, 620727321, 631496629, 642097940, 652531290, 662796724, 672894294, 682824066,
  692586110, 702180508, 711607350, 720866733, 729958764, 738883558, 747641238, 756231935, 764655788, 772912943,
  781003555, 788927785, 796685803, 804277785, 811705007, 818968738, 826070235, 833010746, 839791509, 846413753,
  852878697, 859187552, 865341518, 871341787, 877189541, 882885953, 888432187, 893829399, 899078734, 904181331,
  909138318, 913950815, 918619933, 923146776, 927532438, 931778006, 935884555, 939853157, 943684872, 947380752,
  950941844, 954369184, 957663800, 960826714, 963858939, 966761479, 969535334, 972181491, 974700935, 977094639,
  979363570, 981508690, 983530949, 985431293, 987210660, 988869980, 990410177, 991832167, 993136860, 994325157,
  995397955, 996356141, 997200597, 997932198, 998551812, 999060301, 999458519, 999747315, 999927530, 1000000000,
  999965553, 999825012, 999579193, 999228905, 998774953, 998218134, 997559238, 996799052, 995938355, 994977918,
  993918511, 992760894, 991505822, 990154046, 988706309, 987163348, 985525898, 983794684, 981970429, 980053846,
  978045648, 975946538, 973757216, 971478375, 969110705, 966654889, 964111604, 961481524, 958765316, 955963643,
  953077162, 950106525, 947052380, 943915370, 940696131, 937395297, 934013494, 930551346, 927009471, 923388482,
  919688987, 915911591, 912056892, 908125486, 904117962, 900034907, 895876900, 891644519, 887338335, 882958916,
  878506827, 873982624, 869386865, 864720098, 859982870, 855175723, 850299195, 845353820, 840340127, 835258641,
  830109885, 824894375, 819612625, 814265146, 808852441, 803375013, 797833361, 792227977, 786559352, 780827973,
  775034322, 769178879, 763262119, 757345359, 751428599, 745511839, 739595079, 733678319, 727761559, 721844799,
  715928039, 710011279, 704094519, 698177759, 692260999, 686344239, 680427479, 674510719, 668593959, 662677199,
  656760439, 650843679, 644926919, 639010159, 633093399, 627176639, 621259879, 615343119, 609426359, 603509599,
  597592839, 591676079, 585759319, 579842559, 573925799, 568009039, 562092279, 556175519, 550258759, 544341999,
  538425239, 532508479, 526591719, 520674959, 514758199, 508841439, 502924679, 497007919, 491091159, 485174399,
  479257639, 473340879, 467424119, 461507358, 455590597, 449673836, 443757075, 437840314, 431923553, 426006792,
  420090031, 414173270, 408256509, 402339748, 396422987, 390506226, 384589465, 378672704, 372755943, 366839182,
  360922421, 355005660, 349088899, 343172138, 337255377, 331338616, 325421855, 319505094, 313588333, 307671572,
  301754811, 295838050, 289921289, 284004528, 278087767, 272171006, 266254245, 260337484, 254420723, 248503962,
  242587201, 236670440, 230753679, 224836918, 218920157, 213003396, 207086635, 201169874, 195253113, 189336352,
  183419591, 177502830, 171586069, 165669308, 159752547, 153835786, 147919025, 142002264, 136085503, 130168742,
  124251981, 118335220, 112418459, 106501698, 100584937, 94668176, 88751415, 82834654, 76917893, 71001132,
  65084371, 59167610, 53250849, 47334088, 41417327, 35500566, 29583805, 23667044, 17750283, 11833522,
  5916761, 0]

private def u130 : List Nat :=
[0, 116897645, 233080686, 348549247, 463303441, 577343373, 690669137, 803280819, 915178493, 1026362222,
  1136832057, 1246588038, 1355630193, 1463958536, 1571573068, 1678473777, 1784660637, 1890133606, 1994892625, 2098937621,
  2202268502, 2304885159, 2406787465, 2507975274, 2608448420, 2708206718, 2807249960, 2905577917, 3003190337, 3100086945,
  3196267441, 3291731499, 3386478768, 3480508867, 3573821388, 3666415894, 3758291916, 3849448955, 3939886476, 4029603910,
  4118600651, 4206876054, 4294429435, 4381260066, 4467367177, 4552749950, 4637407520, 4721338971, 4804543331, 4887019572,
  4968766604, 5049783274, 5130068359, 5209620564, 5288438513, 5366520748, 5443865718, 5520471771, 5596337146, 5671459962,
  5745838201, 5819469695, 5892352099, 5964482858, 6035864096, 6106497980, 6176386558, 6245531716, 6313935387, 6381599467,
  6448526535, 6514717810, 6580175118, 6644900248, 6708894952, 6772160945, 6834699904, 6896513469, 6957603243, 7017970746,
  7077617506, 7136545013, 7194754719, 7252248039, 7309026350, 7365090943, 7420443118, 7475084139, 7529015229, 7582237574,
  7634752271, 7686560428, 7737663114, 7788061359, 7837756154, 7886748448, 7935039153, 7982629138, 8029519181, 8075710071,
  8121202557, 8165997346, 8210095104, 8253496454, 8296202654, 8338215477, 8379535287, 8420162521, 8460097454, 8499340319,
  8537891421, 8575750901, 8612918854, 8649396060, 8685182515, 8720278167, 8754682917, 8788396615, 8821419064, 8853750017,
  8885389306, 8916336581, 8946591439, 8976153423, 9005022161, 9033197088, 9060677581, 9087463105, 9113552923, 9138946681,
  9163643667, 9187642958, 9210943569, 9233544450, 9255444487, 9276642659, 9297137717, 9316928340, 9336013139, 9354390649,
  9372059505, 9389018091, 9405264711, 9420797590, 9435615132, 9449715530, 9463096489, 9475756042, 9487692033, 9498902039,
  9509383854, 9519134825, 9528152593, 9536434245, 9543977053, 9550778088, 9556834285, 9562142478, 9566699341, 9570501375,
  9573544965, 9575826341, 9577341573, 9578086579, 9578057061, 9577248722, 9575656872, 9573276613, 9570102826, 9566130157,
  9561352999, 9555765483, 9549361449, 9542134435, 9534077650, 9525184036, 9515446037, 9504855679, 9493404533, 9481083671,
  9467883612, 9453794269, 9438804872, 9422903924, 9406079007, 9388316715, 9369602497, 9349920456, 9329253106, 9307581006,
  9284882312, 9261132113, 9236300713, 9210993664, 9185218889, 9158963009, 9132207040, 9104958923, 9077215777, 9049068298,
  9020342186, 8991117726, 8961391906, 8931161674, 8900423935, 8869175550, 8837413338, 8805134072, 8772328577, 8738999441,
  8705143296, 8670756724, 8635836258, 8600378379, 8564373324, 8527823666, 8490725724, 8453075772, 8414870002, 8376098091,
  8336762600, 8296859564, 8256384927, 8215334581, 8173704351, 8131489993, 8088687192, 8045284633, 8001284789, 7956683122,
  7911475013, 7865655763, 7819220589, 7772252398, 7724819569, 7676740762, 7628025590, 7578653774, 7528619814, 7477933497,
  7426573735, 7374534734, 7321905611, 7268585174, 7214567242, 7159845539, 7104413628, 7048264952, 6991392835, 6933807574,
  6875485007, 6816418011, 6756599271, 6696039342, 6634712544, 6572611086, 6509745677, 6446089379, 6381691385, 6316504836,
  6250501476, 6183672300, 6116008030, 6047499170, 5978156830, 5907950099, 5836868696, 5764902079, 5692039369, 5618291876,
  5543625587, 5468028646, 5391488864, 5314027983, 5235616852, 5156190089, 5075788243, 4994384840, 4911942766, 4828487880,
  4743960022, 4658394616, 4571717267, 4483949176, 4395061551, 4305033569, 4213849321, 4121484533, 4027913727, 3933118007,
  3837073738, 3739756420, 3641142329, 3541199154, 3439922859, 3337258113, 3233173087, 3127634223, 3020605787, 2912049584,
  2801925834, 2690190983, 2576799604, 2461702360, 2344857803, 2226194071, 2105649364, 1983156654, 1858642420, 1732025972,
  1603218884, 1472122595, 1338631545, 1202614639, 1063930913, 922418263, 777887104, 630114916, 478830037, 323700690,
  164306408, 0]

private def c172_out : List Nat :=
[0, 96913740, 193235344, 288965671, 384105673, 478656254, 572618330, 665992936, 758780894, 850982979,
  942599977, 1033632711, 1124081930, 1213948363, 1303232721, 1391935697, 1480057965, 1567600209, 1654563096, 1740947243,
  1826753247, 1911981718, 1996633247, 2080708467, 2164207929, 2247132071, 2329481375, 2411256302, 2492457839, 2573085954,
  2653141081, 2732623635, 2811534010, 2889872579, 2967639696, 3044835694, 3121460885, 3197515526, 3272999888, 3347914220,
  3422258750, 3496033684, 3569239207, 3641875446, 3713942543, 3785440616, 3856369762, 3926730054, 3996521506, 4065744146,
  4134397979, 4202482986, 4269999125, 4336946329, 4403324507, 4469133544, 4534373259, 4599043487, 4663144037, 4726674693,
  4789635212, 4852025325, 4913845247, 4975095588, 5035775902, 5095885800, 5155424777, 5214392301, 5272787898, 5330610974,
  5387860906, 5444537593, 5500640344, 5556168438, 5611121122, 5665497608, 5719297075, 5772518669, 5825161600, 5877224943,
  5928707735, 5979608978, 6029927739, 6079662943, 6128813476, 6177378291, 6225356191, 6272746273, 6319547365, 6365758139,
  6411377222, 6456403195, 6500834591, 6544670017, 6587907907, 6630546647, 6672584568, 6714019949, 6754851145, 6795076321,
  6834693585, 6873700985, 6912096707, 6949878776, 6987044851, 7023592838, 7059520502, 7094825405, 7129505274, 7163557498,
  7196979688, 7229769037, 7261922875, 7293438382, 7324312632, 7354542624, 7384125233, 7413057204, 7441335191, 7468955729,
  7495915230, 7522209991, 7547836140, 7572789805, 7597066814, 7620662834, 7643573361, 7665793711, 7687319003, 7708144153,
  7728263852, 7747672559, 7766364476, 7784333599, 7801573538, 7818077581, 7833838664, 7848849336, 7863101718, 7876587462,
  7889297693, 7901222972, 7912353150, 7922677313, 7932183664, 7940859367, 7948690359, 7955661065, 7961754052, 7966949502,
  7971223575, 7975113283, 7978616921, 7981732758, 7984459054, 7986855648, 7988949786, 7990647047, 7991945628, 7992839440,
  7993330908, 7993418173, 7993099355, 7992372553, 7991231460, 7989678527, 7987711794, 7985329278, 7982528978, 7979304348,
  7975648759, 7971569254, 7967072958, 7962139261, 7956761304, 7950955635, 7944715361, 7938043022, 7930960308, 7923431443,
  7915449283, 7907016319, 7898139980, 7888808060, 7879018129, 7868767718, 7858054350, 7846875505, 7835233738, 7823126500,
  7810546037, 7797489693, 7783960056, 7769954437, 7755480756, 7740525632, 7725070077, 7709122031, 7692678610, 7675830506,
  7658403416, 7640477623, 7622050113, 7603117829, 7583677674, 7563726506, 7543261140, 7522278346, 7500768947, 7478735526,
  7456174712, 7433083084, 7409457172, 7385293452, 7360582159, 7335325861, 7309520873, 7283163466, 7256249828, 7228769632,
  7200725434, 7172113265, 7142929066, 7113168724, 7082828059, 7051902824, 7020388697, 6988274360, 6955562281, 6922247917,
  6888326644, 6853793757, 6818644470, 6782961683, 6746813768, 6710019382, 6672588131, 6634499731, 6595748675, 6556344744,
  6516266844, 6475509175, 6434160847, 6392120660, 6349382428, 6305939866, 6261786531, 6216915858, 6171321163, 6125012735,
  6077966404, 6030175040, 5981631318, 5932345784, 5882292748, 5831464411, 5779871472, 5727486983, 5674360126, 5620444032,
  5565710434, 5510150316, 5453754388, 5396513141, 5338437673, 5279497060, 5219681007, 5158978959, 5097380022, 5034895492,
  4971491339, 4907155691, 4841876343, 4775675019, 4708522550, 4640353535, 4571208502, 4501060957, 4429873765, 4357672761,
  4284397762, 4210084167, 4134657554, 4058139097, 3980499975, 3901719335, 3821781235, 3740661367, 3658334218, 3574780852,
  3489977594, 3403899901, 3316524002, 3227817538, 3137776419, 3046345257, 2953492162, 2859183510, 2763383495, 2666053845,
  2567154695, 2466642397, 2364471423, 2260592321, 2154963519, 2047513014, 1938178848, 1826893814, 1713584186, 1598169038,
  1480559669, 1360657193, 1238355658, 1113523492, 986019134, 855679713, 722314621, 585699904, 445561753, 301564809,
  153281443, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 321 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 191 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 55205421 55633370 1000000 tailC_130_1024 191 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 108839575065 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    108839575065 * 427949 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 321, (runPrimalTours 321 130 1024 40 (gsInitList180 321)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 321) (b := 130) (epsP := 1024) (s_sub_b := 191) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 55205421) (bp := 55633370) (p := 427949) (q := 1000000)
    (D := 1000000000) (A := 108839575065) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 321 172 44000 11 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 149) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 321 W14_D_FIN W14_EPS_172 (runCone 321 w14OuterCone c172_out) = 96913738 := by
  change gsClosingVal 321 172 44000 c172_out = 96913738
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 96913738 D24 (17962054 * 17962054) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 321 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 321 321 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 321 321 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 321, (gsSchedUQ24_180 321 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 321 w14OuterStages = (runPrimalTours 321 172 W14_EPS_172 11 (runPrimalTours 321 130 W14_EPS_PRE 40 (gsInitList180 321))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 321 w14OuterStages = (runPrimalTours 321 172 44000 11 (runPrimalTours 321 130 1024 40 (gsInitList180 321))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 11 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 321 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 321) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 321) (le_refl 321)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 321) (le_refl 321)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 96913738 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 321 W14_D_FIN W14_EPS_172
            (runCone 321 w14OuterCone (gsSchedUQ24_180 321 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 321 W14_D_FIN W14_EPS_172 (runCone 321 w14OuterCone c172_out) := hmono_n
      _ = 96913738 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((96913738 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((17962054 * 17962054 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
