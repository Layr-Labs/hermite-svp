import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 325` Hermite Multiplier (`gamma = 18597920 / 1000000 = 18.597920`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x12` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `98080881` (`gamma_exact = 18.597702 <= 18.597920`).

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
def W14_GAMMA_NUM : Nat := 18597920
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
[0, 818387712, 1631723648, 2440007808, 3243240192, 4041420800, 4834549632, 5622626688, 6405651968, 7183625472,
  7956547200, 8724417152, 9487235328, 10245001728, 10997716352, 11745379200, 12487990272, 13225549568, 13958057088, 14685512832,
  15407916800, 16125268992, 16837569408, 17544818048, 18247014912, 18944160000, 19636253312, 20323294848, 21005284608, 21682222592,
  22354108800, 23020943232, 23682725888, 24339456768, 24991135872, 25637763200, 26279338752, 26915862528, 27547334528, 28173754752,
  28795123200, 29411439872, 30022704768, 30628917888, 31230079232, 31826188800, 32417246592, 33003252608, 33584206848, 34160109312,
  34730960000, 35296758912, 35857506048, 36413201408, 36963844992, 37509436800, 38049976832, 38585465088, 39115901568, 39641286272,
  40161619200, 40676900352, 41187129728, 41692307328, 42192433152, 42687507200, 43177529472, 43662499968, 44142418688, 44617285632,
  45087100800, 45551864192, 46011575808, 46466235648, 46915843712, 47360400000, 47799904512, 48234357248, 48663758208, 49088107392,
  49507404800, 49921650432, 50330844288, 50734986368, 51134076672, 51528115200, 51917101952, 52301036928, 52679920128, 53053751552,
  53422531200, 53786259072, 54144935168, 54498559488, 54847132032, 55190652800, 55529121792, 55862539008, 56190904448, 56514218112,
  56832480000, 57145690112, 57453848448, 57756955008, 58055009792, 58348012800, 58635964032, 58918863488, 59196711168, 59469507072,
  59737251200, 59999943552, 60257584128, 60510172928, 60757709952, 61000195200, 61237628672, 61470010368, 61697340288, 61919618432,
  62136844800, 62349019392, 62556142208, 62758213248, 62955232512, 63147200000, 63334115712, 63515979648, 63692791808, 63864552192,
  64031260800, 64192917632, 64349522688, 64501075968, 64647577472, 64789027200, 64925425152, 65056771328, 65183065728, 65304308352,
  65420499200, 65531638272, 65637725568, 65738761088, 65834744832, 65925676800, 66011556992, 66092385408, 66168162048, 66238886912,
  66304560000, 66365181312, 66420750848, 66471268608, 66516734592, 66557148800, 66592511232, 66622821888, 66648080768, 66668287872,
  66683443200, 66693546752, 66698598528, 66698598528, 66693546752, 66683443200, 66668287872, 66648080768, 66622821888, 66592511232,
  66557148800, 66516734592, 66471268608, 66420750848, 66365181312, 66304560000, 66238886912, 66168162048, 66092385408, 66011556992,
  65925676800, 65834744832, 65738761088, 65637725568, 65531638272, 65420499200, 65304308352, 65183065728, 65056771328, 64925425152,
  64789027200, 64647577472, 64501075968, 64349522688, 64192917632, 64031260800, 63864552192, 63692791808, 63515979648, 63334115712,
  63147200000, 62955232512, 62758213248, 62556142208, 62349019392, 62136844800, 61919618432, 61697340288, 61470010368, 61237628672,
  61000195200, 60757709952, 60510172928, 60257584128, 59999943552, 59737251200, 59469507072, 59196711168, 58918863488, 58635964032,
  58348012800, 58055009792, 57756955008, 57453848448, 57145690112, 56832480000, 56514218112, 56190904448, 55862539008, 55529121792,
  55190652800, 54847132032, 54498559488, 54144935168, 53786259072, 53422531200, 53053751552, 52679920128, 52301036928, 51917101952,
  51528115200, 51134076672, 50734986368, 50330844288, 49921650432, 49507404800, 49088107392, 48663758208, 48234357248, 47799904512,
  47360400000, 46915843712, 46466235648, 46011575808, 45551864192, 45087100800, 44617285632, 44142418688, 43662499968, 43177529472,
  42687507200, 42192433152, 41692307328, 41187129728, 40676900352, 40161619200, 39641286272, 39115901568, 38585465088, 38049976832,
  37509436800, 36963844992, 36413201408, 35857506048, 35296758912, 34730960000, 34160109312, 33584206848, 33003252608, 32417246592,
  31826188800, 31230079232, 30628917888, 30022704768, 29411439872, 28795123200, 28173754752, 27547334528, 26915862528, 26279338752,
  25637763200, 24991135872, 24339456768, 23682725888, 23020943232, 22354108800, 21682222592, 21005284608, 20323294848, 19636253312,
  18944160000, 18247014912, 17544818048, 16837569408, 16125268992, 15407916800, 14685512832, 13958057088, 13225549568, 12487990272,
  11745379200, 10997716352, 10245001728, 9487235328, 8724417152, 7956547200, 7183625472, 6405651968, 5622626688, 4834549632,
  4041420800, 3243240192, 2440007808, 1631723648, 818387712, 0]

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
[0, 118296702, 235878235, 352744750, 468896392, 584333300, 699055605, 813063430, 926356888, 1038936083,
  1150801111, 1261952057, 1372388994, 1482111986, 1591121084, 1699416329, 1806997747, 1913865354, 2020019149, 2125459121,
  2230185245, 2334197477, 2437495760, 2540080020, 2641950164, 2743106085, 2843547654, 2943274727, 3042287137, 3140584698,
  3238167203, 3335034423, 3431186107, 3526621979, 3621341739, 3715345061, 3808631593, 3901200956, 3993052741, 4084186510,
  4174601796, 4264298098, 4353274883, 4441531581, 4529067585, 4615882252, 4701974896, 4787344791, 4871991166, 4955913203,
  5039110037, 5121580751, 5203324374, 5284339878, 5364626174, 5444182107, 5523006456, 5601097924, 5678455137, 5755076636,
  5830960869, 5906106185, 5980510824, 6054172903, 6127090406, 6199261163, 6270682830, 6341352853, 6411273354, 6480446501,
  6548874342, 6616558764, 6683501699, 6749705043, 6815171375, 6879901913, 6943898484, 7007162877, 7069696844, 7131502100,
  7192580323, 7252933152, 7312562190, 7371468957, 7429654980, 7487121750, 7543870720, 7599903304, 7655220879, 7709824735,
  7763716174, 7816896458, 7869366812, 7921128421, 7972182381, 8022529802, 8072171752, 8121109261, 8169343319, 8216874877,
  8263704845, 8309834094, 8355263400, 8399993553, 8444025302, 8487359354, 8529996375, 8571936989, 8613182453, 8653734540,
  8693593614, 8732760111, 8771234308, 8809016436, 8846106802, 8882505546, 8918212763, 8953229233, 8987554952, 9021189868,
  9054133881, 9086386843, 9117948556, 9148818772, 9178997325, 9208483864, 9237277985, 9265379232, 9292787234, 9319501424,
  9345521180, 9370845968, 9395475050, 9419408072, 9442644322, 9465182877, 9487022751, 9508162896, 9528602196, 9548339632,
  9567373953, 9585703840, 9603327902, 9620244676, 9636452796, 9651950645, 9666736529, 9680808671, 9694165477, 9706805139,
  9718725361, 9729924177, 9740399432, 9750148702, 9759169780, 9767460015, 9775017047, 9781837963, 9787920034, 9793260333,
  9797855793, 9801703250, 9804799376, 9807140674, 9808723528, 9809544167, 9809598663, 9808882933, 9807392679, 9805123603,
  9802071016, 9798230020, 9793595497, 9788162092, 9781924198, 9774875946, 9767011176, 9758323426, 9748805905, 9738451555,
  9727252819, 9715201724, 9702289842, 9688508244, 9673847449, 9658297369, 9641847236, 9624485551, 9606199898, 9586976869,
  9566801914, 9545659137, 9523531051, 9500398215, 9476238784, 9451027849, 9424735712, 9397967927, 9370732416, 9343015800,
  9314799094, 9286090241, 9256886359, 9227278144, 9197091295, 9166406099, 9135219543, 9103528575, 9071330099, 9038620978,
  9005398029, 8971658027, 8937391796, 8902601924, 8867285042, 8831437734, 8795056532, 8758137916, 8720672125, 8682661731,
  8644103052, 8604992364, 8565325857, 8525093210, 8484296982, 8442933209, 8400997835, 8358486752, 8315395785, 8271720691,
  8227457153, 8182593857, 8137133277, 8091070874, 8044402029, 7997122042, 7949226132, 7900797205, 7851903639, 7802364096,
  7752188188, 7701355636, 7649860939, 7597713885, 7544893386, 7491393649, 7437303790, 7382522617, 7327043949, 7270861510,
  7213968862, 7156359450, 7098026596, 7038980598, 6979197294, 6918669562, 6857390086, 6795369420, 6732581885, 6669019691,
  6604693546, 6539576512, 6473717781, 6407070495, 6339606399, 6271316487, 6202191481, 6132221885, 6061418809, 5989751342,
  5917209202, 5843781849, 5769458402, 5694250173, 5618123147, 5541065469, 5463064950, 5384143332, 5304271465, 5223383966,
  5141521383, 5058657244, 4974754434, 4889838812, 4803850218, 4716824076, 4628685991, 4539457163, 4449108801, 4357620083,
  4264975098, 4171149573, 4076118031, 3979861574, 3882356568, 3783578514, 3683503687, 3582099776, 3479362745, 3375237263,
  3269691501, 3162691900, 3054202727, 2944185788, 2832601302, 2719405714, 2604553599, 2487995618, 2369690325, 2249565856,
  2127560412, 2003606966, 1877631995, 1749554810, 1619286985, 1486729960, 1351778173, 1214300531, 1074156068, 931182681,
  785190786, 635957861, 483212246, 326622162, 165767144, 0]

private def eVec130 : List Nat :=
[0, 17520892, 34890376, 52107926, 69173034, 86085210, 102843978, 119448881, 135899476, 152195338,
  168336055, 184321234, 200150493, 215823468, 231339810, 246699183, 261901267, 276945754, 291832353, 306560784,
  321130783, 335542097, 349794489, 363887732, 377821615, 391595937, 405210512, 418665164, 431959731, 445094061,
  458068016, 470881468, 483534301, 496026410, 508357702, 520528094, 532537515, 544385902, 556073206, 567599385,
  578964409, 590168259, 601210924, 612092402, 622812703, 633371844, 643769854, 654006769, 664082634, 673997504,
  683751442, 693344519, 702776816, 712048420, 721159428, 730109945, 738900084, 747529963, 755999712, 764309465,
  772459365, 780449562, 788280213, 795951482, 803463541, 810816568, 818010746, 825046267, 831924352, 838646211,
  845213047, 851626051, 857886407, 863995290, 869953864, 875763286, 881424702, 886939252, 892308066, 897532264,
  902612958, 907551253, 912348244, 917005018, 921522653, 925902221, 930144782, 934251391, 938223093, 942060927,
  945765922, 949339099, 952781474, 956094051, 959277831, 962333802, 965262949, 968066246, 970744663, 973299159,
  975730689, 978040197, 980228622, 982296897, 984245944, 986076681, 987790019, 989386860, 990868101, 992234630,
  993487330, 994627077, 995654740, 996571180, 997377254, 998073810, 998661691, 999141732, 999514764, 999781609,
  999943084, 1000000000, 999953161, 999803365, 999551404, 999198065, 998744126, 998190362, 997537540, 996786423,
  995937767, 994992321, 993950832, 992814036, 991582668, 990257455, 988839118, 987328375, 985725936, 984032506,
  982248785, 980375468, 978413244, 976362797, 974224806, 971999943, 969688878, 967292273, 964810786, 962245070,
  959595774, 956863539, 954049005, 951152803, 948175564, 945117908, 941980456, 938763821, 935468613, 932095435,
  928644887, 925117565, 921514059, 917834955, 914080835, 910252275, 906349849, 902374124, 898325665, 894205030,
  890012776, 885749452, 881415606, 877011781, 872538513, 867996339, 863385787, 858707383, 853961650, 849149106,
  844270264, 839325635, 834315724, 829241033, 824102062, 818899304, 813633250, 808304387, 802913198, 797460163,
  791945757, 786370452, 780734717, 775039017, 769283812, 763469562, 757596720, 751723878, 745851036, 739978194,
  734105352, 728232510, 722359668, 716486826, 710613984, 704741142, 698868300, 692995458, 687122616, 681249774,
  675376932, 669504090, 663631248, 657758406, 651885564, 646012722, 640139880, 634267038, 628394196, 622521354,
  616648512, 610775670, 604902828, 599029986, 593157143, 587284300, 581411457, 575538614, 569665771, 563792928,
  557920085, 552047242, 546174399, 540301556, 534428713, 528555870, 522683027, 516810184, 510937341, 505064498,
  499191655, 493318812, 487445969, 481573126, 475700283, 469827440, 463954597, 458081754, 452208911, 446336068,
  440463225, 434590382, 428717539, 422844696, 416971853, 411099010, 405226167, 399353324, 393480481, 387607638,
  381734795, 375861952, 369989109, 364116266, 358243423, 352370580, 346497737, 340624894, 334752051, 328879208,
  323006365, 317133522, 311260679, 305387836, 299514993, 293642150, 287769307, 281896464, 276023621, 270150778,
  264277935, 258405092, 252532249, 246659406, 240786563, 234913720, 229040877, 223168034, 217295191, 211422348,
  205549505, 199676662, 193803819, 187930976, 182058133, 176185290, 170312447, 164439604, 158566761, 152693918,
  146821075, 140948232, 135075389, 129202546, 123329703, 117456860, 111584017, 105711174, 99838331, 93965488,
  88092645, 82219802, 76346959, 70474116, 64601273, 58728430, 52855587, 46982744, 41109901, 35237058,
  29364215, 23491372, 17618529, 11745686, 5872843, 0]

private def u130 : List Nat :=
[0, 118296703, 235878236, 352744751, 468896393, 584333301, 699055606, 813063431, 926356889, 1038936084,
  1150801112, 1261952058, 1372388995, 1482111987, 1591121085, 1699416330, 1806997748, 1913865355, 2020019150, 2125459122,
  2230185246, 2334197478, 2437495761, 2540080021, 2641950165, 2743106086, 2843547655, 2943274728, 3042287138, 3140584699,
  3238167204, 3335034424, 3431186108, 3526621980, 3621341740, 3715345062, 3808631594, 3901200957, 3993052742, 4084186511,
  4174601797, 4264298099, 4353274884, 4441531582, 4529067586, 4615882253, 4701974897, 4787344792, 4871991167, 4955913204,
  5039110038, 5121580752, 5203324375, 5284339879, 5364626175, 5444182108, 5523006457, 5601097925, 5678455138, 5755076637,
  5830960870, 5906106186, 5980510825, 6054172904, 6127090407, 6199261164, 6270682831, 6341352854, 6411273355, 6480446502,
  6548874343, 6616558765, 6683501700, 6749705044, 6815171376, 6879901914, 6943898485, 7007162878, 7069696845, 7131502101,
  7192580324, 7252933153, 7312562191, 7371468958, 7429654981, 7487121751, 7543870721, 7599903305, 7655220880, 7709824736,
  7763716175, 7816896459, 7869366813, 7921128422, 7972182382, 8022529803, 8072171753, 8121109262, 8169343320, 8216874878,
  8263704846, 8309834095, 8355263401, 8399993554, 8444025303, 8487359355, 8529996376, 8571936990, 8613182454, 8653734541,
  8693593615, 8732760112, 8771234309, 8809016437, 8846106803, 8882505547, 8918212764, 8953229234, 8987554953, 9021189869,
  9054133882, 9086386844, 9117948557, 9148818773, 9178997326, 9208483865, 9237277986, 9265379233, 9292787235, 9319501425,
  9345521181, 9370845969, 9395475051, 9419408073, 9442644323, 9465182878, 9487022752, 9508162897, 9528602197, 9548339633,
  9567373954, 9585703841, 9603327903, 9620244677, 9636452797, 9651950646, 9666736530, 9680808672, 9694165478, 9706805140,
  9718725362, 9729924178, 9740399433, 9750148703, 9759169781, 9767460016, 9775017048, 9781837964, 9787920035, 9793260334,
  9797855794, 9801703251, 9804799377, 9807140675, 9808723529, 9809544168, 9809598664, 9808882934, 9807392680, 9805123604,
  9802071017, 9798230021, 9793595498, 9788162093, 9781924199, 9774875947, 9767011177, 9758323427, 9748805906, 9738451556,
  9727252820, 9715201725, 9702289843, 9688508245, 9673847450, 9658297370, 9641847237, 9624485552, 9606199899, 9586976870,
  9566801915, 9545659138, 9523531052, 9500398216, 9476238785, 9451027850, 9424735713, 9397967928, 9370732417, 9343015801,
  9314799095, 9286090242, 9256886360, 9227278145, 9197091296, 9166406100, 9135219544, 9103528576, 9071330100, 9038620979,
  9005398030, 8971658028, 8937391797, 8902601925, 8867285043, 8831437735, 8795056533, 8758137917, 8720672126, 8682661732,
  8644103053, 8604992365, 8565325858, 8525093211, 8484296983, 8442933210, 8400997836, 8358486753, 8315395786, 8271720692,
  8227457154, 8182593858, 8137133278, 8091070875, 8044402030, 7997122043, 7949226133, 7900797206, 7851903640, 7802364097,
  7752188189, 7701355637, 7649860940, 7597713886, 7544893387, 7491393650, 7437303791, 7382522618, 7327043950, 7270861511,
  7213968863, 7156359451, 7098026597, 7038980599, 6979197295, 6918669563, 6857390087, 6795369421, 6732581886, 6669019692,
  6604693547, 6539576513, 6473717782, 6407070496, 6339606400, 6271316488, 6202191482, 6132221886, 6061418810, 5989751343,
  5917209203, 5843781850, 5769458403, 5694250174, 5618123148, 5541065470, 5463064951, 5384143333, 5304271466, 5223383967,
  5141521384, 5058657245, 4974754435, 4889838813, 4803850219, 4716824077, 4628685992, 4539457164, 4449108802, 4357620084,
  4264975099, 4171149574, 4076118032, 3979861575, 3882356569, 3783578515, 3683503688, 3582099777, 3479362746, 3375237264,
  3269691502, 3162691901, 3054202728, 2944185789, 2832601303, 2719405715, 2604553600, 2487995619, 2369690326, 2249565857,
  2127560413, 2003606967, 1877631996, 1749554811, 1619286986, 1486729961, 1351778174, 1214300532, 1074156069, 931182682,
  785190787, 635957862, 483212247, 326622163, 165767145, 0]

private def c172_out : List Nat :=
[0, 98080882, 195565737, 292455525, 388751241, 484453916, 579564455, 674083718, 768012655, 861352172,
  954103184, 1046266726, 1137843620, 1228834641, 1319240574, 1409062244, 1498300398, 1586955767, 1675029061, 1762520973,
  1849432177, 1935763357, 2021515180, 2106688262, 2191283202, 2275300609, 2358741074, 2441605229, 2523893627, 2605606705,
  2686744944, 2767308807, 2847299280, 2926716331, 3005560394, 3083831884, 3161531195, 3238658700, 3315214753, 3391199687,
  3466613814, 3541457391, 3615730689, 3689433957, 3762567423, 3835131293, 3907125752, 3978550927, 4049406960, 4119693969,
  4189412051, 4258561280, 4327141668, 4395153245, 4462596015, 4529469959, 4595775034, 4661511175, 4726678290, 4791276263,
  4855304914, 4918764078, 4981653564, 5043973156, 5105722611, 5166901660, 5227510518, 5287549796, 5347019046, 5405917880,
  5464245794, 5522002254, 5579186787, 5635798800, 5691837669, 5747303292, 5802194980, 5856512011, 5910253631, 5963419053,
  6016007457, 6068017988, 6119449856, 6170302135, 6220573864, 6270264043, 6319371741, 6367895882, 6415835351, 6463189102,
  6509955939, 6556134957, 6601724986, 6646724697, 6691132717, 6734947626, 6778167958, 6820792320, 6862819147, 6904246823,
  6945073681, 6985297999, 7024918131, 7063932244, 7102338445, 7140134782, 7177319441, 7213890447, 7249845459, 7285182383,
  7319898984, 7353992824, 7387461630, 7420302791, 7452513918, 7484092204, 7515034979, 7545339423, 7575002610, 7604021539,
  7632393085, 7660113993, 7687180917, 7713590392, 7739338830, 7764422528, 7788837614, 7812580216, 7835646162, 7858031119,
  7879730584, 7900739871, 7921054100, 7940668187, 7959576823, 7977774467, 7995255322, 8012013382, 8028042258, 8043335238,
  8057885258, 8071684867, 8084726186, 8097000867, 8108500035, 8119214251, 8129133366, 8138246466, 8146541755, 8154006396,
  8160626325, 8166385968, 8171267892, 8175252279, 8178315289, 8180993934, 8183286510, 8185191285, 8186706519, 8187892051,
  8188775127, 8189261325, 8189348843, 8189031593, 8188311999, 8187188202, 8185658321, 8183720457, 8181368301, 8178604305,
  8175426509, 8171832930, 8167821567, 8163385875, 8158519223, 8153228655, 8147521297, 8141376538, 8134787519, 8127770787,
  8120319451, 8112436049, 8104142272, 8095402344, 8086209121, 8076565095, 8066477693, 8055934710, 8044933716, 8033472243,
  8021547813, 8009157906, 7996305076, 7982986775, 7969195249, 7954927842, 7940187142, 7924970460, 7909285717, 7893119530,
  7876452913, 7859293804, 7841639320, 7823580153, 7804942000, 7785805145, 7766166572, 7746023226, 7725372008, 7704209777,
  7682533348, 7660339492, 7637619030, 7614374547, 7590602670, 7566299980, 7541463005, 7516088223, 7490165867, 7463698506,
  7436682455, 7409113985, 7380989284, 7352298025, 7323042764, 7293219533, 7262824271, 7231852866, 7200301138, 7168164840,
  7135439651, 7102114251, 7068191110, 7033665684, 6998533349, 6962789400, 6926429050, 6889535200, 6852176223, 6814170774,
  6775528461, 6736228998, 6696266879, 6655651885, 6614362922, 6572394190, 6529834799, 6486583550, 6442634255, 6397980631,
  6352616233, 6306534498, 6259728740, 6212209250, 6163951856, 6114949429, 6065194644, 6014698047, 5963433949, 5911394550,
  5858590548, 5804994996, 5750657077, 5695529920, 5639585260, 5582814079, 5525207088, 5466754779, 5407468249, 5347316573,
  5286289458, 5224376348, 5161566348, 5097870755, 5033255539, 4967708828, 4901218417, 4833806030, 4765442498, 4696062420,
  4625706324, 4554347717, 4481949462, 4408537396, 4334051334, 4258526676, 4181889001, 4104159481, 4025309297, 3945317594,
  3864168431, 3781837500, 3698299288, 3613534859, 3527520538, 3440231782, 3351644821, 3261727294, 3170475112, 3077832887,
  2983768730, 2888249015, 2791237938, 2692697225, 2592587012, 2490863651, 2387481614, 2282391449, 2175551585, 2066890017,
  1956344788, 1843848692, 1729328001, 1612701791, 1493881360, 1372767821, 1249255223, 1123211995, 994496574, 862946090,
  728369935, 590544155, 449194942, 303986935, 154492506, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 325 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 195 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 56408862 56846140 1000000 tailC_130_1024 195 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 111125151482 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    111125151482 * 437278 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 325, (runPrimalTours 325 130 1024 40 (gsInitList180 325)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 325) (b := 130) (epsP := 1024) (s_sub_b := 195) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 56408862) (bp := 56846140) (p := 437278) (q := 1000000)
    (D := 1000000000) (A := 111125151482) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 325 172 44000 12 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 153) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 325 W14_D_FIN W14_EPS_172 (runCone 325 w14OuterCone c172_out) = 98080881 := by
  change gsClosingVal 325 172 44000 c172_out = 98080881
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 98080881 D24 (18597920 * 18597920) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 325 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 325 325 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 325 325 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 325, (gsSchedUQ24_180 325 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 325 w14OuterStages = (runPrimalTours 325 172 W14_EPS_172 12 (runPrimalTours 325 130 W14_EPS_PRE 40 (gsInitList180 325))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 325 w14OuterStages = (runPrimalTours 325 172 44000 12 (runPrimalTours 325 130 1024 40 (gsInitList180 325))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 12 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 325 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 325) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 325) (le_refl 325)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 325) (le_refl 325)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 98080881 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 325 W14_D_FIN W14_EPS_172
            (runCone 325 w14OuterCone (gsSchedUQ24_180 325 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 325 W14_D_FIN W14_EPS_172 (runCone 325 w14OuterCone c172_out) := hmono_n
      _ = 98080881 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((98080881 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((18597920 * 18597920 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
