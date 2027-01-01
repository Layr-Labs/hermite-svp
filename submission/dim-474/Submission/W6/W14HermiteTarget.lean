import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 474` Hermite Multiplier (`gamma = 682637 / 10000 = 68.263700`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x29` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `141713004` (`gamma_exact = 68.263597 <= 68.263700`).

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
def W14_GAMMA_NUM : Nat := 682637
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 29 W14_EPS_172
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
[0, 1194745024, 2384438272, 3569079744, 4748669440, 5923207360, 7092693504, 8257127872, 9416510464, 10570841280,
  11720120320, 12864347584, 14003523072, 15137646784, 16266718720, 17390738880, 18509707264, 19623623872, 20732488704, 21836301760,
  22935063040, 24028772544, 25117430272, 26201036224, 27279590400, 28353092800, 29421543424, 30484942272, 31543289344, 32596584640,
  33644828160, 34688019904, 35726159872, 36759248064, 37787284480, 38810269120, 39828201984, 40841083072, 41848912384, 42851689920,
  43849415680, 44842089664, 45829711872, 46812282304, 47789800960, 48762267840, 49729682944, 50692046272, 51649357824, 52601617600,
  53548825600, 54490981824, 55428086272, 56360138944, 57287139840, 58209088960, 59125986304, 60037831872, 60944625664, 61846367680,
  62743057920, 63634696384, 64521283072, 65402817984, 66279301120, 67150732480, 68017112064, 68878439872, 69734715904, 70585940160,
  71432112640, 72273233344, 73109302272, 73940319424, 74766284800, 75587198400, 76403060224, 77213870272, 78019628544, 78820335040,
  79615989760, 80406592704, 81192143872, 81972643264, 82748090880, 83518486720, 84283830784, 85044123072, 85799363584, 86549552320,
  87294689280, 88034774464, 88769807872, 89499789504, 90224719360, 90944597440, 91659423744, 92369198272, 93073921024, 93773592000,
  94468211200, 95157778624, 95842294272, 96521758144, 97196170240, 97865530560, 98529839104, 99189095872, 99843300864, 100492454080,
  101136555520, 101775605184, 102409603072, 103038549184, 103662443520, 104281286080, 104895076864, 105503815872, 106107503104, 106706138560,
  107299722240, 107888254144, 108471734272, 109050162624, 109623539200, 110191864000, 110755137024, 111313358272, 111866527744, 112414645440,
  112957711360, 113495725504, 114028687872, 114556598464, 115079457280, 115597264320, 116110019584, 116617723072, 117120374784, 117617974720,
  118110522880, 118598019264, 119080463872, 119557856704, 120030197760, 120497487040, 120959724544, 121416910272, 121869044224, 122316126400,
  122758156800, 123195135424, 123627062272, 124053937344, 124475760640, 124892532160, 125304251904, 125710919872, 126112536064, 126509100480,
  126900613120, 127287073984, 127668483072, 128044840384, 128416145920, 128782399680, 129143601664, 129499751872, 129850850304, 130196896960,
  130537891840, 130873834944, 131204726272, 131530565824, 131851353600, 132167089600, 132477773824, 132783406272, 133083986944, 133379515840,
  133669992960, 133955418304, 134235791872, 134511113664, 134781383680, 135046601920, 135306768384, 135561883072, 135811945984, 136056957120,
  136296916480, 136531824064, 136761679872, 136986483904, 137206236160, 137420936640, 137630585344, 137835182272, 138034727424, 138229220800,
  138418662400, 138603052224, 138782390272, 138956676544, 139125911040, 139290093760, 139449224704, 139603303872, 139752331264, 139896306880,
  140035230720, 140169102784, 140297923072, 140421691584, 140540408320, 140654073280, 140762686464, 140866247872, 140964757504, 141058215360,
  141146621440, 141229975744, 141308278272, 141381529024, 141449728000, 141512875200, 141570970624, 141624014272, 141672006144, 141714946240,
  141752834560, 141785671104, 141813455872, 141836188864, 141853870080, 141866499520, 141874077184, 141876603072, 141874077184, 141866499520,
  141853870080, 141836188864, 141813455872, 141785671104, 141752834560, 141714946240, 141672006144, 141624014272, 141570970624, 141512875200,
  141449728000, 141381529024, 141308278272, 141229975744, 141146621440, 141058215360, 140964757504, 140866247872, 140762686464, 140654073280,
  140540408320, 140421691584, 140297923072, 140169102784, 140035230720, 139896306880, 139752331264, 139603303872, 139449224704, 139290093760,
  139125911040, 138956676544, 138782390272, 138603052224, 138418662400, 138229220800, 138034727424, 137835182272, 137630585344, 137420936640,
  137206236160, 136986483904, 136761679872, 136531824064, 136296916480, 136056957120, 135811945984, 135561883072, 135306768384, 135046601920,
  134781383680, 134511113664, 134235791872, 133955418304, 133669992960, 133379515840, 133083986944, 132783406272, 132477773824, 132167089600,
  131851353600, 131530565824, 131204726272, 130873834944, 130537891840, 130196896960, 129850850304, 129499751872, 129143601664, 128782399680,
  128416145920, 128044840384, 127668483072, 127287073984, 126900613120, 126509100480, 126112536064, 125710919872, 125304251904, 124892532160,
  124475760640, 124053937344, 123627062272, 123195135424, 122758156800, 122316126400, 121869044224, 121416910272, 120959724544, 120497487040,
  120030197760, 119557856704, 119080463872, 118598019264, 118110522880, 117617974720, 117120374784, 116617723072, 116110019584, 115597264320,
  115079457280, 114556598464, 114028687872, 113495725504, 112957711360, 112414645440, 111866527744, 111313358272, 110755137024, 110191864000,
  109623539200, 109050162624, 108471734272, 107888254144, 107299722240, 106706138560, 106107503104, 105503815872, 104895076864, 104281286080,
  103662443520, 103038549184, 102409603072, 101775605184, 101136555520, 100492454080, 99843300864, 99189095872, 98529839104, 97865530560,
  97196170240, 96521758144, 95842294272, 95157778624, 94468211200, 93773592000, 93073921024, 92369198272, 91659423744, 90944597440,
  90224719360, 89499789504, 88769807872, 88034774464, 87294689280, 86549552320, 85799363584, 85044123072, 84283830784, 83518486720,
  82748090880, 81972643264, 81192143872, 80406592704, 79615989760, 78820335040, 78019628544, 77213870272, 76403060224, 75587198400,
  74766284800, 73940319424, 73109302272, 72273233344, 71432112640, 70585940160, 69734715904, 68878439872, 68017112064, 67150732480,
  66279301120, 65402817984, 64521283072, 63634696384, 62743057920, 61846367680, 60944625664, 60037831872, 59125986304, 58209088960,
  57287139840, 56360138944, 55428086272, 54490981824, 53548825600, 52601617600, 51649357824, 50692046272, 49729682944, 48762267840,
  47789800960, 46812282304, 45829711872, 44842089664, 43849415680, 42851689920, 41848912384, 40841083072, 39828201984, 38810269120,
  37787284480, 36759248064, 35726159872, 34688019904, 33644828160, 32596584640, 31543289344, 30484942272, 29421543424, 28353092800,
  27279590400, 26201036224, 25117430272, 24028772544, 22935063040, 21836301760, 20732488704, 19623623872, 18509707264, 17390738880,
  16266718720, 15137646784, 14003523072, 12864347584, 11720120320, 10570841280, 9416510464, 8257127872, 7092693504, 5923207360,
  4748669440, 3569079744, 2384438272, 1194745024, 0]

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
[0, 171361400, 342002863, 511924396, 681126010, 849607717, 1017369530, 1184411464, 1350733534, 1516335759,
  1681218157, 1845380749, 2008823557, 2171546604, 2333549914, 2494833514, 2655397430, 2815241691, 2974366327, 3132771367,
  3290456844, 3447422790, 3603669238, 3759196223, 3914003781, 4068091947, 4221460758, 4374110252, 4526040467, 4677251441,
  4827743214, 4977515824, 5126569312, 5274903717, 5422519079, 5569415439, 5715592836, 5861051309, 6005790898, 6149811642,
  6293113579, 6435696747, 6577561183, 6718706924, 6859134004, 6998842458, 7137832319, 7276103618, 7413656385, 7550490648,
  7686606434, 7822003768, 7956682672, 8090643166, 8223885268, 8356408992, 8488214351, 8619301355, 8749670009, 8879320316,
  9008252274, 9136465879, 9263961122, 9390737990, 9516796464, 9642136522, 9766758137, 9890661275, 10013845898, 10136311960,
  10258059411, 10379088193, 10499398241, 10618989483, 10737861838, 10856015219, 10973449528, 11090164660, 11206160498, 11321436916,
  11435993777, 11549830932, 11662948219, 11775345464, 11887022478, 11997979058, 12108214983, 12217730014, 12326523931, 12434596533,
  12541947635, 12648577068, 12754484680, 12859670334, 12964133914, 13067875315, 13170894446, 13273191231, 13374765608, 13475617528,
  13575746956, 13675153870, 13773838260, 13871800127, 13969039486, 14065556362, 14161350790, 14256422817, 14350772501, 14444399907,
  14537305111, 14629488198, 14720949262, 14811688406, 14901705739, 14991001378, 15079575448, 15167428081, 15254559415, 15340969595,
  15426658772, 15511627101, 15595874743, 15679401864, 15762208634, 15844295228, 15925661823, 16006308601, 16086235751, 16165443476,
  16243931978, 16321701463, 16398752136, 16475084203, 16550697870, 16625593343, 16699770828, 16773230534, 16845972669, 16917997439,
  16989305047, 17059895694, 17129769578, 17198926894, 17267367832, 17335092581, 17402101323, 17468394236, 17533971494, 17598833265,
  17662979711, 17726410988, 17789127246, 17851128631, 17912415283, 17972987332, 18032844901, 18091988103, 18150417042, 18208131814,
  18265132503, 18321419184, 18376991920, 18431850762, 18485995750, 18539426912, 18592144262, 18644147801, 18695437517, 18746013385,
  18795875361, 18845023388, 18893457391, 18941177279, 18988182944, 19034474257, 19080051074, 19124913228, 19169060533, 19212492782,
  19255209746, 19297211174, 19338496790, 19379066294, 19418919360, 19458055636, 19496474742, 19534176271, 19571159784, 19607424814,
  19642970860, 19677797388, 19711903829, 19745289577, 19777953988, 19809896376, 19841116015, 19871612133, 19901383914, 19930430492,
  19958750950, 19986344317, 20013209565, 20039345604, 20064751281, 20089425374, 20113366586, 20136573543, 20159044786, 20180778763,
  20201773823, 20222028205, 20241540028, 20260307275, 20278327776, 20295599187, 20312118954, 20327889199, 20342912090, 20357189675,
  20370723841, 20383516520, 20395569608, 20406885684, 20417465966, 20427312281, 20436426418, 20444810129, 20452465129, 20459393095,
  20465595668, 20471074450, 20475830961, 20479866728, 20483183242, 20485781955, 20487664282, 20488831600, 20489285200, 20489026383,
  20488056411, 20486376508, 20483987860, 20480891564, 20477088728, 20472580422, 20467367675, 20461451477, 20454832779, 20447512491,
  20439491484, 20430770534, 20421350431, 20411231924, 20400415720, 20388902485, 20376692843, 20363788051, 20350189881, 20335898699,
  20320914940, 20305238881, 20288870753, 20271810862, 20254059349, 20235616310, 20216482524, 20196657987, 20176142647, 20154936404,
  20133039110, 20110450567, 20087170527, 20063198824, 20038535107, 20013178972, 19987129963, 19960387709, 19932951643, 19904821143,
  19875995675, 19846474500, 19816257265, 19785343259, 19753731558, 19721421176, 19688411064, 19654700108, 19620287288, 19585171353,
  19549350984, 19512824790, 19475591307, 19437649171, 19398996764, 19359632392, 19319554278, 19278760827, 19237250233, 19195020199,
  19152068759, 19108393758, 19063992772, 19018863594, 18973003572, 18926410348, 18879081007, 18831012822, 18782202865, 18732648069,
  18682345270, 18631291140, 18579482182, 18526914779, 18473585162, 18419489401, 18364623415, 18308982904, 18252563572, 18195360729,
  18137369477, 18078584697, 18019001035, 17958612885, 17897414376, 17835399349, 17772561343, 17708893566, 17644388960, 17579039968,
  17512838617, 17445776479, 17377844625, 17309033574, 17239333238, 17168732848, 17097220907, 17024784997, 16951411712, 16877086501,
  16801793467, 16725515125, 16648232032, 16569922345, 16490561154, 16410118761, 16329200720, 16247814953, 16165948081, 16083581119,
  16000722010, 15917367872, 15833609401, 15749272296, 15664436843, 15579100031, 15493258807, 15406910075, 15320050697, 15232677492,
  15144787233, 15056370746, 14967430617, 14877963479, 14787965914, 14697434456, 14606365584, 14514749537, 14422588887, 14329879952,
  14236619007, 14142802244, 14048419341, 13953472857, 13857958828, 13761873198, 13665211859, 13567970636, 13470145286, 13371731492,
  13272717940, 13173107103, 13072894444, 12972075343, 12870645100, 12768598934, 12666019751, 12562975929, 12459286129, 12354959964,
  12249977155, 12144332202, 12038034892, 11931064137, 11823414143, 11715174028, 11606242598, 11496613673, 11386280977, 11275238073,
  11163478405, 11050995295, 10937799041, 10823865481, 10709187493, 10593757761, 10477586839, 10360649048, 10242936598, 10124460196,
  10005192905, 9885183918, 9764386376, 9642772024, 9520331856, 9397056594, 9272936742, 9147983410, 9022165686, 8895473290,
  8767895680, 8639421977, 8510063492, 8379786210, 8248578276, 8116427501, 7983355627, 7849333504, 7714295749, 7578282910,
  7441268515, 7303215448, 7164149570, 7024010720, 6882834322, 6740545980, 6597166896, 6452668278, 6307029304, 6160234063,
  6012258282, 5863076484, 5712669771, 5561014509, 5408086199, 5253861115, 5098306948, 4941419660, 4783143921, 4623447903,
  4462298046, 4299658617, 4135491421, 3969756679, 3802410835, 3633408464, 3462700227, 3290244678, 3115969953, 2939814253,
  2761710551, 2581585324, 2399357883, 2214939802, 2028232521, 1839130478, 1647502579, 1453207860, 1256084217, 1055942066,
  852558885, 645663014, 434922674, 219917400, 0]

private def eVec130 : List Nat :=
[0, 10062934, 20085770, 30068195, 40009898, 49910571, 59769912, 69587618, 79363393, 89096943,
  98787976, 108436205, 118041346, 127603117, 137121240, 146595441, 156025448, 165410993, 174751810, 184047638,
  193298218, 202503295, 211662616, 220775932, 229842997, 238863568, 247837405, 256764273, 265643938, 274476168,
  283260738, 291997423, 300686002, 309326258, 317917975, 326460942, 334954949, 343399793, 351795269, 360141178,
  368437324, 376683514, 384879555, 393025262, 401120449, 409164935, 417158540, 425101089, 432992410, 440832331,
  448620687, 456357312, 464042045, 471674729, 479255206, 486783324, 494258933, 501681886, 509052039, 516369248,
  523633377, 530844287, 538001846, 545105923, 552156389, 559153120, 566095992, 572984886, 579819683, 586600269,
  593326531, 599998360, 606615649, 613178293, 619686190, 626139241, 632537348, 638880418, 645168357, 651401077,
  657578490, 663700512, 669767061, 675778056, 681733420, 687633079, 693476959, 699264990, 704997106, 710673246,
  716293351, 721857369, 727365251, 732816951, 738212429, 743551648, 748834573, 754061178, 759231434, 764345322,
  769402822, 774403920, 779348605, 784236870, 789068711, 793844127, 798563120, 803225698, 807831869, 812381645,
  816875043, 821312080, 825692780, 830017166, 834285267, 838497112, 842652736, 846752174, 850795467, 854782654,
  858713782, 862588898, 866408050, 870171291, 873878676, 877530262, 881126109, 884666279, 888150836, 891579847,
  894953381, 898271509, 901534304, 904741842, 907894201, 910991460, 914033700, 917021007, 919953465, 922831162,
  925654187, 928422632, 931136591, 933796158, 936401430, 938952505, 941449484, 943892469, 946281563, 948616871,
  950898500, 953126558, 955301156, 957422403, 959490413, 961505300, 963467179, 965376168, 967232384, 969035947,
  970786977, 972485598, 974131931, 975726103, 977268237, 978758461, 980196903, 981583693, 982918959, 984202834,
  985435449, 986616938, 987747435, 988827075, 989855995, 990834330, 991762220, 992639803, 993467218, 994244606,
  994972109, 995649867, 996278025, 996856726, 997386114, 997866333, 998297530, 998679852, 999013444, 999298455,
  999535033, 999723327, 999863486, 999955660, 1000000000, 999996656, 999945781, 999847526, 999702044, 999509488,
  999270010, 998983766, 998650909, 998271594, 997845976, 997374210, 996856452, 996292858, 995683584, 995028788,
  994328626, 993583255, 992792833, 991957518, 991077467, 990152840, 989183793, 988170670, 987113809, 986013547,
  984870217, 983684151, 982455677, 981185122, 979872810, 978519060, 977124194, 975688526, 974212370, 972696038,
  971139840, 969544080, 967909065, 966235096, 964522473, 962771492, 960982449, 959155637, 957291346, 955389865,
  953451480, 951476474, 949465129, 947417725, 945334539, 943215847, 941061921, 938873033, 936649451, 934391442,
  932099272, 929773203, 927413495, 925020408, 922594198, 920135120, 917643427, 915119370, 912563197, 909975156,
  907355492, 904704449, 902022266, 899309185, 896565443, 893791275, 890986916, 888152597, 885288550, 882395003,
  879472183, 876520315, 873539623, 870530328, 867492650, 864426808, 861333018, 858211495, 855062453, 851886103,
  848682656, 845452319, 842195300, 838911804, 835602035, 832266194, 828904482, 825517099, 822104241, 818666105,
  815202884, 811714773, 808201963, 804664643, 801103002, 797517227, 793907504, 790274016, 786616948, 782936480,
  779232792, 775506063, 771756469, 767984188, 764189393, 760372258, 756532954, 752671652, 748788522, 744883730,
  740957445, 737009830, 733041050, 729051269, 725040647, 721009345, 716957521, 712885335, 708792942, 704680497,
  700548156, 696396071, 692224394, 688033275, 683822865, 679593311, 675344762, 671077362, 666791258, 662486592,
  658163508, 653822147, 649462651, 645085158, 640689806, 636276735, 631846078, 627397973, 622932552, 618449950,
  613950298, 609433728, 604900370, 600350352, 595783804, 591200852, 586617900, 582034948, 577451996, 572869044,
  568286092, 563703140, 559120188, 554537236, 549954284, 545371332, 540788380, 536205428, 531622476, 527039524,
  522456572, 517873620, 513290668, 508707716, 504124764, 499541812, 494958860, 490375908, 485792956, 481210004,
  476627052, 472044100, 467461148, 462878196, 458295244, 453712292, 449129340, 444546388, 439963436, 435380484,
  430797532, 426214580, 421631628, 417048676, 412465724, 407882772, 403299820, 398716868, 394133916, 389550964,
  384968012, 380385060, 375802108, 371219156, 366636204, 362053252, 357470300, 352887348, 348304396, 343721444,
  339138492, 334555540, 329972588, 325389636, 320806684, 316223732, 311640780, 307057828, 302474876, 297891924,
  293308972, 288726020, 284143068, 279560116, 274977164, 270394212, 265811260, 261228308, 256645356, 252062404,
  247479452, 242896500, 238313548, 233730596, 229147644, 224564692, 219981740, 215398788, 210815836, 206232884,
  201649932, 197066979, 192484026, 187901073, 183318120, 178735167, 174152214, 169569261, 164986308, 160403355,
  155820402, 151237449, 146654496, 142071543, 137488590, 132905637, 128322684, 123739731, 119156778, 114573825,
  109990872, 105407919, 100824966, 96242013, 91659060, 87076107, 82493154, 77910201, 73327248, 68744295,
  64161342, 59578389, 54995436, 50412483, 45829530, 41246577, 36663624, 32080671, 27497718, 22914765,
  18331812, 13748859, 9165906, 4582953, 0]

private def u130 : List Nat :=
[0, 171361401, 342002864, 511924397, 681126012, 849607719, 1017369532, 1184411466, 1350733537, 1516335762,
  1681218160, 1845380753, 2008823561, 2171546608, 2333549918, 2494833519, 2655397435, 2815241696, 2974366332, 3132771373,
  3290456850, 3447422796, 3603669244, 3759196230, 3914003788, 4068091954, 4221460765, 4374110260, 4526040475, 4677251449,
  4827743222, 4977515833, 5126569321, 5274903726, 5422519088, 5569415449, 5715592846, 5861051319, 6005790908, 6149811653,
  6293113590, 6435696758, 6577561194, 6718706936, 6859134016, 6998842470, 7137832331, 7276103630, 7413656398, 7550490661,
  7686606447, 7822003781, 7956682685, 8090643180, 8223885282, 8356409006, 8488214365, 8619301370, 8749670024, 8879320331,
  9008252289, 9136465894, 9263961138, 9390738006, 9516796480, 9642136538, 9766758153, 9890661292, 10013845915, 10136311977,
  10258059428, 10379088210, 10499398258, 10618989501, 10737861856, 10856015237, 10973449546, 11090164678, 11206160517, 11321436935,
  11435993796, 11549830951, 11662948238, 11775345483, 11887022498, 11997979078, 12108215003, 12217730034, 12326523951, 12434596553,
  12541947656, 12648577089, 12754484701, 12859670355, 12964133935, 13067875336, 13170894467, 13273191253, 13374765630, 13475617550,
  13575746978, 13675153892, 13773838282, 13871800149, 13969039509, 14065556385, 14161350813, 14256422840, 14350772524, 14444399930,
  14537305134, 14629488221, 14720949286, 14811688430, 14901705763, 14991001402, 15079575472, 15167428105, 15254559439, 15340969619,
  15426658797, 15511627126, 15595874768, 15679401889, 15762208659, 15844295253, 15925661848, 16006308626, 16086235776, 16165443501,
  16243932004, 16321701489, 16398752162, 16475084229, 16550697896, 16625593369, 16699770854, 16773230560, 16845972695, 16917997465,
  16989305073, 17059895720, 17129769605, 17198926921, 17267367859, 17335092608, 17402101350, 17468394263, 17533971521, 17598833292,
  17662979738, 17726411015, 17789127273, 17851128658, 17912415310, 17972987359, 18032844928, 18091988131, 18150417070, 18208131842,
  18265132531, 18321419212, 18376991948, 18431850790, 18485995778, 18539426940, 18592144290, 18644147829, 18695437545, 18746013413,
  18795875389, 18845023416, 18893457419, 18941177307, 18988182972, 19034474285, 19080051102, 19124913256, 19169060561, 19212492810,
  19255209774, 19297211202, 19338496818, 19379066322, 19418919388, 19458055664, 19496474770, 19534176299, 19571159812, 19607424842,
  19642970888, 19677797416, 19711903857, 19745289605, 19777954016, 19809896404, 19841116043, 19871612161, 19901383942, 19930430520,
  19958750978, 19986344345, 20013209593, 20039345632, 20064751309, 20089425402, 20113366614, 20136573571, 20159044814, 20180778791,
  20201773851, 20222028233, 20241540056, 20260307303, 20278327804, 20295599215, 20312118982, 20327889227, 20342912118, 20357189703,
  20370723869, 20383516548, 20395569636, 20406885712, 20417465994, 20427312309, 20436426446, 20444810157, 20452465157, 20459393123,
  20465595696, 20471074478, 20475830989, 20479866756, 20483183270, 20485781982, 20487664309, 20488831627, 20489285227, 20489026410,
  20488056438, 20486376535, 20483987887, 20480891591, 20477088755, 20472580449, 20467367702, 20461451504, 20454832806, 20447512518,
  20439491511, 20430770561, 20421350457, 20411231950, 20400415746, 20388902511, 20376692869, 20363788077, 20350189907, 20335898725,
  20320914966, 20305238907, 20288870779, 20271810888, 20254059375, 20235616336, 20216482549, 20196658012, 20176142672, 20154936429,
  20133039135, 20110450592, 20087170552, 20063198849, 20038535132, 20013178997, 19987129988, 19960387734, 19932951667, 19904821167,
  19875995699, 19846474524, 19816257289, 19785343283, 19753731582, 19721421200, 19688411088, 19654700132, 19620287312, 19585171376,
  19549351007, 19512824813, 19475591330, 19437649194, 19398996787, 19359632415, 19319554301, 19278760850, 19237250256, 19195020221,
  19152068781, 19108393780, 19063992794, 19018863616, 18973003594, 18926410370, 18879081029, 18831012844, 18782202886, 18732648090,
  18682345291, 18631291161, 18579482203, 18526914800, 18473585183, 18419489422, 18364623436, 18308982924, 18252563592, 18195360749,
  18137369497, 18078584717, 18019001055, 17958612905, 17897414396, 17835399369, 17772561362, 17708893585, 17644388979, 17579039987,
  17512838636, 17445776498, 17377844644, 17309033593, 17239333256, 17168732866, 17097220925, 17024785015, 16951411730, 16877086519,
  16801793485, 16725515143, 16648232049, 16569922362, 16490561171, 16410118778, 16329200737, 16247814970, 16165948098, 16083581136,
  16000722026, 15917367888, 15833609417, 15749272312, 15664436859, 15579100047, 15493258823, 15406910091, 15320050712, 15232677507,
  15144787248, 15056370761, 14967430632, 14877963494, 14787965929, 14697434470, 14606365598, 14514749551, 14422588901, 14329879966,
  14236619021, 14142802258, 14048419355, 13953472870, 13857958841, 13761873211, 13665211872, 13567970649, 13470145299, 13371731505,
  13272717953, 13173107115, 13072894456, 12972075355, 12870645112, 12768598946, 12666019763, 12562975941, 12459286141, 12354959975,
  12249977166, 12144332213, 12038034903, 11931064148, 11823414154, 11715174039, 11606242609, 11496613683, 11386280987, 11275238083,
  11163478415, 11050995305, 10937799051, 10823865491, 10709187502, 10593757770, 10477586848, 10360649057, 10242936607, 10124460205,
  10005192914, 9885183927, 9764386384, 9642772032, 9520331864, 9397056602, 9272936750, 9147983418, 9022165694, 8895473298,
  8767895687, 8639421984, 8510063499, 8379786217, 8248578283, 8116427508, 7983355634, 7849333511, 7714295755, 7578282916,
  7441268521, 7303215454, 7164149576, 7024010726, 6882834328, 6740545986, 6597166901, 6452668283, 6307029309, 6160234068,
  6012258287, 5863076489, 5712669776, 5561014513, 5408086203, 5253861119, 5098306952, 4941419664, 4783143925, 4623447907,
  4462298050, 4299658620, 4135491424, 3969756682, 3802410838, 3633408467, 3462700230, 3290244681, 3115969956, 2939814255,
  2761710553, 2581585326, 2399357885, 2214939804, 2028232523, 1839130480, 1647502581, 1453207861, 1256084218, 1055942067,
  852558886, 645663015, 434922675, 219917401, 0]

private def c172_m0 : List Nat :=
[0, 141716744, 282840223, 423370528, 563307753, 702651996, 841403356, 979561936, 1117127839, 1254101172,
  1390482047, 1526270573, 1661466863, 1796071032, 1930083195, 2063503469, 2196331973, 2328568827, 2460214151, 2591268068,
  2721730700, 2851602171, 2980882605, 3109572126, 3237670859, 3365178929, 3492096461, 3618423580, 3744160410, 3869307076,
  3993863702, 4117830411, 4241207326, 4363994568, 4486192258, 4607800516, 4728819461, 4849249209, 4969089876, 5088341576,
  5207004420, 5325078519, 5442563981, 5559460912, 5675769418, 5791489608, 5906621589, 6021165464, 6135121333, 6248489292,
  6361269433, 6473461846, 6585066615, 6696083824, 6806513551, 6916355872, 7025610855, 7134278566, 7242359064, 7349852403,
  7456758632, 7563077795, 7668809930, 7773955068, 7878513236, 7982484453, 8085868732, 8188666080, 8290876498, 8392499980,
  8493536514, 8593986080, 8693848650, 8793124189, 8891812653, 8989913990, 9087428140, 9184355033, 9280694589, 9376446721,
  9471611330, 9566188310, 9660177542, 9753578897, 9846392237, 9938617412, 10030254261, 10121302611, 10211762276, 10301633059,
  10390914748, 10479607120, 10567709938, 10655222950, 10742145890, 10828478478, 10914220417, 10999371396, 11083931087, 11167899144,
  11251275205, 11334058889, 11416249797, 11497847510, 11578851590, 11659261578, 11739076994, 11818297336, 11896922077, 11974950668,
  12052382534, 12129217073, 12205453657, 12281091628, 12356130299, 12430568952, 12504406836, 12577643165, 12650277118, 12722307833,
  12793734408, 12864555899, 12934771315, 13004379616, 13073379709, 13141770443, 13209550607, 13276718921, 13343274031, 13409214501,
  13474538800, 13539245293, 13603332215, 13666800934, 13729652799, 13791889141, 13853511275, 13914520854, 13974919682, 14034709002,
  14093890040, 14152463978, 14210432008, 14267795302, 14324555015, 14380712284, 14436268203, 14491223874, 14545580381, 14599338790,
  14652500150, 14705065464, 14757035693, 14808411831, 14859194910, 14909385834, 14958985463, 15007994749, 15056414597, 15104245921,
  15151489758, 15198146929, 15244218210, 15289704386, 15334606281, 15378924643, 15422660202, 15465813669, 15508385737, 15550377080,
  15591788383, 15632620311, 15672873482, 15712548494, 15751645957, 15790166462, 15828110641, 15865479046, 15902272115, 15938490330,
  15974134153, 16009204570, 16043701549, 16077625525, 16110976912, 16143756104, 16175963476, 16207599380, 16238664150, 16269158098,
  16299081481, 16328434570, 16357217614, 16385430841, 16413074458, 16440148650, 16466653544, 16492589281, 16517955980, 16542753737,
  16566982627, 16590642663, 16613733873, 16636256262, 16658209811, 16679594478, 16700410197, 16720656876, 16740334401, 16759442590,
  16777981279, 16795950277, 16813349367, 16830178307, 16846436828, 16862125145, 16877243869, 16891792553, 16905770808, 16919178130,
  16932013986, 16944277902, 16955969285, 16967087512, 16977632481, 16987603503, 16996999856, 17005820786, 17014065506, 17021733196,
  17028823001, 17035334131, 17041265661, 17046616629, 17051386035, 17055572949, 17059176294, 17062194956, 17064627889, 17066473896,
  17067732074, 17068401251, 17068480099, 17067967245, 17066861270, 17065160707, 17062864163, 17059970073, 17056476822, 17052382741,
  17047686110, 17042385283, 17036478426, 17029963647, 17022838994, 17015102652, 17006752647, 16997786638, 16988202531, 16977998091,
  16967170880, 16955718625, 16943638715, 16930928762, 16917585957, 16903607632, 16888990966, 16873733034, 16857830835, 16841281243,
  16824081004, 16806226771, 16787715080, 16768542343, 16748704856, 16728198748, 16707020147, 16685164881, 16662628617, 16639406852,
  16615494901, 16590887883, 16565580714, 16539568086, 16512844457, 16485404030, 16457240799, 16428348376, 16398720049, 16368348753,
  16337227038, 16305347025, 16272700366, 16239278186, 16205071045, 16170068795, 16134260522, 16097634429, 16060177681, 16021876213,
  15982714451, 15942674963, 15901737930, 15859879512, 15817636729, 15775007877, 15731991224, 15688585030, 15644849134, 15600810781,
  15556375551, 15511541641, 15466302962, 15420661940, 15374616715, 15328165406, 15281306113, 15234032529, 15186347105, 15138247881,
  15089732874, 15040800083, 14991442963, 14941654883, 14891442887, 14840814101, 14789747913, 14738237465, 14686299305, 14633926540,
  14581121710, 14527906505, 14474245149, 14420130498, 14365565043, 14310556213, 14255091802, 14199169380, 14142786478, 14085940619,
  14028629284, 13970855026, 13912615297, 13853902343, 13794713508, 13735051380, 13674913270, 13614307099, 13553219484, 13491631438,
  13429550901, 13366974989, 13303994394, 13240434813, 13176376529, 13111816528, 13046751753, 12981179107, 12915095448, 12848497591,
  12781382306, 12713740416, 12645574504, 12576881199, 12507657080, 12437898677, 12367602466, 12296758682, 12225369893, 12153432414,
  12080942516, 12007896387, 11934283700, 11860107011, 11785362351, 11710045661, 11634152828, 11557679672, 11480621946, 11402975329,
  11324728501, 11245883931, 11166437076, 11086383312, 11005717934, 10924436156, 10842620878, 10760340473, 10677413596, 10593849854,
  10509628963, 10424745416, 10339208994, 10252998603, 10166108443, 10078627624, 9990454947, 9901584224, 9812009172, 9721723346,
  9630720183, 9538992997, 9446552079, 9353373257, 9259449402, 9164773189, 9069355164, 8973169637, 8876208809, 8778483379,
  8679966399, 8580707052, 8480658467, 8379792379, 8278099770, 8175571351, 8072197614, 7967989656, 7862916552, 7756968008,
  7650133470, 7542402042, 7433785021, 7324248377, 7213780238, 7102368399, 6990034584, 6876749624, 6762448118, 6647170594,
  6530890558, 6413570875, 6295237380, 6175829890, 6055383804, 5933824700, 5811173752, 5687402139, 5562489008, 5436418417,
  5309166058, 5180706418, 5051020561, 4920084812, 4787874628, 4654366239, 4519527284, 4383353674, 4245790021, 4106804435,
  3966363292, 3824430786, 3680968645, 3535937004, 3389292215, 3240988750, 3090977157, 2939215864, 2785632868, 2630166211,
  2472748686, 2313306567, 2151758928, 1988017068, 1821982101, 1653548075, 1482583419, 1308946570, 1132474658, 952977075,
  770229867, 583959226, 393829791, 199413934, 0]

private def c172_m1 : List Nat :=
[0, 141713005, 282832765, 423359371, 563292918, 702633503, 841381226, 979536189, 1117098496, 1254068254,
  1390445574, 1526230566, 1661423343, 1796024019, 1930032710, 2063449534, 2196274609, 2328508055, 2460149993, 2591200544,
  2721659832, 2851527980, 2980805112, 3109491353, 3237586827, 3365091659, 3492005975, 3618329899, 3744063556, 3869207071,
  3993760567, 4117724168, 4241097996, 4363882174, 4486076822, 4607682059, 4728698004, 4849124775, 4968962487, 5088211253,
  5206871186, 5324942396, 5442424990, 5559319075, 5675624757, 5791342146, 5906471348, 6021012466, 6134965600, 6248330846,
  6361108296, 6473298040, 6584900162, 6695914746, 6806341871, 6916181611, 7025434036, 7134099211, 7242177195, 7349668042,
  7456571802, 7562888518, 7668618228, 7773760964, 7878316751, 7982285610, 8085667554, 8188462589, 8290670716, 8392291929,
  8493326216, 8593773557, 8693633925, 8792907284, 8891593591, 8989692793, 9087204830, 9184129632, 9280467120, 9376217205,
  9471379790, 9565954767, 9659942018, 9753341415, 9846152819, 9938376081, 10030011039, 10121057519, 10211515337, 10301384294,
  10390664180, 10479354771, 10567455830, 10654967105, 10741888330, 10828219225, 10913959493, 10999108823, 11083666886, 11167633337,
  11251007814, 11333789936, 11415979304, 11497575499, 11578578082, 11658986595, 11738800558, 11818019468, 11896642800, 11974670003,
  12052100503, 12128933698, 12205168959, 12280805629, 12355843020, 12430280415, 12504117062, 12577352176, 12649984934, 12722014476,
  12793439900, 12864260261, 12934474568, 13004081782, 13073080809, 13141470498, 13209249638, 13276416949, 13342971078, 13408910587,
  13474233947, 13538939522, 13603025547, 13666493389, 13729344398, 13791579905, 13853201224, 13914210009, 13974608063, 14034396629,
  14093576933, 14152150157, 14210117493, 14267480112, 14324239170, 14380395804, 14435951107, 14490906181, 14545262110, 14599019960,
  14652180780, 14704745573, 14756715299, 14808090953, 14858873566, 14909064043, 14958663243, 15007672118, 15056091573, 15103922522,
  15151166002, 15197822834, 15243893793, 15289379664, 15334281272, 15378599364, 15422334671, 15465487903, 15508059753, 15550050895,
  15591462013, 15632293774, 15672546794, 15712221672, 15751319017, 15789839420, 15827783513, 15865151849, 15901944865, 15938163043,
  15973806844, 16008877256, 16043374245, 16077298246, 16110649674, 16143428923, 16175636366, 16207272357, 16238337229, 16268831294,
  16298754809, 16328108045, 16356891251, 16385104655, 16412748463, 16439822861, 16466327975, 16492263946, 16517630893, 16542428913,
  16566658080, 16590318407, 16613409922, 16635932630, 16657886512, 16679271526, 16700087605, 16720334658, 16740012570, 16759121160,
  16777660263, 16795629688, 16813029218, 16829858612, 16846117600, 16861806396, 16876925612, 16891474801, 16905453573, 16918861425,
  16931697823, 16943962294, 16955654245, 16966773052, 16977318614, 16987290240, 16996687209, 17005508768, 17013754129, 17021422471,
  17028512940, 17035024747, 17040956965, 17046308632, 17051078750, 17055266386, 17058870465, 17061889873, 17064323563, 17066170338,
  17067429295, 17068099263, 17068178913, 17067666871, 17066561719, 17064861990, 17062566291, 17059673057, 17056180672, 17052087468,
  17047391725, 17042091796, 17036185848, 17029671988, 17022548264, 17014812861, 17006463806, 16997498756, 16987915618, 16977712157,
  16966885936, 16955434680, 16943355780, 16930646846, 16917305070, 16903327784, 16888712166, 16873455292, 16857554160, 16841005645,
  16823806492, 16805953354, 16787442767, 16768271144, 16748434780, 16727929805, 16706752345, 16684898229, 16662363125, 16639142528,
  16615231754, 16590625922, 16565319947, 16539308522, 16512586105, 16485146898, 16456984896, 16428093711, 16398466630, 16368096589,
  16336976137, 16305097395, 16272452015, 16239031122, 16204825277, 16169824331, 16134017370, 16097392597, 16059937176, 16021637044,
  15982476626, 15942438489, 15901502815, 15859645764, 15817404348, 15774776863, 15731761577, 15688356750, 15644622221, 15600585235,
  15556151372, 15511318829, 15466081517, 15420441862, 15374398003, 15327948061, 15281090135, 15233817918, 15186133861, 15138036004,
  15089522364, 15040590940, 14991235187, 14941448474, 14891237845, 14840610426, 14789545605, 14738036524, 14686099731, 14633728333,
  14580924870, 14527711032, 14474051043, 14419937759, 14365373671, 14310366208, 14254903164, 14198982109, 14142600574, 14085756082,
  14028446114, 13970673223, 13912434861, 13853723274, 13794535806, 13734875045, 13674738302, 13614133498, 13553047250, 13491460571,
  13429381401, 13366806856, 13303827628, 13240269414, 13176212497, 13111653863, 13046590455, 12981019176, 12914936884, 12848340394,
  12781226476, 12713585953, 12645421408, 12576729470, 12507506718, 12437749682, 12367454838, 12296612421, 12225224999, 12153288887,
  12080800356, 12007755594, 11934144274, 11859968952, 11785225659, 11709910336, 11634018870, 11557547081, 11480490722, 11402845471,
  11324600010, 11245756807, 11166311319, 11086258922, 11005594911, 10924314500, 10842500589, 10760221551, 10677296041, 10593733666,
  10509514142, 10424631962, 10339096907, 10252887883, 10165999090, 10078519638, 9990348328, 9901478972, 9811905286, 9721620827,
  9630619030, 9538893211, 9446453659, 9353276204, 9259353716, 9164678870, 9069262212, 8973078052, 8876118591, 8778394528,
  8679878915, 8580620934, 8480573716, 8379708994, 8278017752, 8175490700, 8072118330, 7967911739, 7862840002, 7756892825,
  7650059653, 7542329592, 7433713938, 7324178661, 7213711889, 7102301417, 6989968969, 6876685376, 6762385237, 6647109080,
  6530830411, 6413512095, 6295179967, 6175773844, 6055329125, 5933771388, 5811121807, 5687351561, 5562439797, 5436370573,
  5309119581, 5180661308, 5050976818, 4920042436, 4787833619, 4654326597, 4519489009, 4383316766, 4245754480, 4106770261,
  3966330485, 3824399346, 3680938572, 3535908298, 3389264876, 3240962778, 3090952552, 2939192626, 2785610997, 2630145707,
  2472729549, 2313288797, 2151742525, 1988002032, 1821968432, 1653535773, 1482572483, 1308937001, 1132466456, 952970240,
  770224399, 583955125, 393827057, 199412567, 0]

private def c172_out : List Nat :=
[0, 141713005, 282832765, 423359371, 563292918, 702633503, 841381226, 979536189, 1117098496, 1254068254,
  1390445574, 1526230566, 1661423343, 1796024019, 1930032710, 2063449534, 2196274609, 2328508054, 2460149991, 2591200542,
  2721659830, 2851527978, 2980805110, 3109491350, 3237586824, 3365091656, 3492005972, 3618329896, 3744063553, 3869207068,
  3993760564, 4117724165, 4241097993, 4363882170, 4486076817, 4607682054, 4728697999, 4849124770, 4968962482, 5088211248,
  5206871181, 5324942391, 5442424985, 5559319070, 5675624752, 5791342141, 5906471342, 6021012460, 6134965594, 6248330840,
  6361108290, 6473298034, 6584900156, 6695914740, 6806341865, 6916181605, 7025434030, 7134099205, 7242177189, 7349668036,
  7456571796, 7562888512, 7668618222, 7773760958, 7878316745, 7982285604, 8085667547, 8188462582, 8290670708, 8392291921,
  8493326208, 8593773549, 8693633917, 8792907276, 8891593582, 8989692784, 9087204820, 9184129621, 9280467108, 9376217193,
  9471379778, 9565954755, 9659942006, 9753341403, 9846152807, 9938376069, 10030011026, 10121057506, 10211515324, 10301384281,
  10390664167, 10479354758, 10567455817, 10654967092, 10741888317, 10828219211, 10913959479, 10999108809, 11083666872, 11167633323,
  11251007800, 11333789922, 11415979290, 11497575485, 11578578068, 11658986581, 11738800544, 11818019454, 11896642786, 11974669989,
  12052100489, 12128933684, 12205168945, 12280805615, 12355843006, 12430280401, 12504117048, 12577352162, 12649984920, 12722014462,
  12793439886, 12864260247, 12934474554, 13004081767, 13073080794, 13141470483, 13209249623, 13276416934, 13342971063, 13408910572,
  13474233932, 13538939507, 13603025532, 13666493374, 13729344383, 13791579890, 13853201209, 13914209994, 13974608048, 14034396614,
  14093576918, 14152150142, 14210117478, 14267480097, 14324239155, 14380395789, 14435951092, 14490906166, 14545262095, 14599019945,
  14652180765, 14704745558, 14756715284, 14808090938, 14858873551, 14909064028, 14958663229, 15007672104, 15056091559, 15103922508,
  15151165988, 15197822820, 15243893779, 15289379650, 15334281258, 15378599350, 15422334657, 15465487889, 15508059739, 15550050881,
  15591461999, 15632293760, 15672546780, 15712221658, 15751319003, 15789839406, 15827783500, 15865151836, 15901944852, 15938163030,
  15973806831, 16008877243, 16043374232, 16077298234, 16110649662, 16143428911, 16175636354, 16207272345, 16238337217, 16268831282,
  16298754798, 16328108034, 16356891240, 16385104644, 16412748452, 16439822850, 16466327964, 16492263935, 16517630882, 16542428902,
  16566658069, 16590318396, 16613409911, 16635932619, 16657886501, 16679271515, 16700087594, 16720334647, 16740012559, 16759121149,
  16777660252, 16795629677, 16813029207, 16829858601, 16846117589, 16861806385, 16876925601, 16891474790, 16905453563, 16918861415,
  16931697814, 16943962285, 16955654236, 16966773043, 16977318605, 16987290231, 16996687200, 17005508759, 17013754120, 17021422462,
  17028512931, 17035024738, 17040956956, 17046308623, 17051078741, 17055266377, 17058870456, 17061889864, 17064323554, 17066170329,
  17067429286, 17068099254, 17068178904, 17067666862, 17066561710, 17064861981, 17062566282, 17059673048, 17056180663, 17052087459,
  17047391716, 17042091787, 17036185839, 17029671979, 17022548255, 17014812852, 17006463797, 16997498747, 16987915609, 16977712149,
  16966885928, 16955434672, 16943355772, 16930646838, 16917305062, 16903327776, 16888712158, 16873455284, 16857554152, 16841005637,
  16823806484, 16805953346, 16787442759, 16768271136, 16748434772, 16727929797, 16706752338, 16684898223, 16662363119, 16639142522,
  16615231748, 16590625916, 16565319941, 16539308516, 16512586099, 16485146892, 16456984890, 16428093705, 16398466624, 16368096583,
  16336976131, 16305097389, 16272452009, 16239031116, 16204825271, 16169824325, 16134017364, 16097392591, 16059937170, 16021637038,
  15982476620, 15942438483, 15901502809, 15859645758, 15817404342, 15774776857, 15731761571, 15688356744, 15644622215, 15600585229,
  15556151366, 15511318823, 15466081511, 15420441856, 15374397998, 15327948056, 15281090130, 15233817913, 15186133856, 15138035999,
  15089522359, 15040590935, 14991235182, 14941448469, 14891237840, 14840610421, 14789545600, 14738036519, 14686099726, 14633728328,
  14580924865, 14527711027, 14474051038, 14419937754, 14365373666, 14310366203, 14254903159, 14198982104, 14142600569, 14085756077,
  14028446109, 13970673218, 13912434856, 13853723269, 13794535801, 13734875040, 13674738297, 13614133493, 13553047245, 13491460566,
  13429381396, 13366806851, 13303827623, 13240269409, 13176212492, 13111653858, 13046590450, 12981019171, 12914936879, 12848340389,
  12781226471, 12713585948, 12645421403, 12576729465, 12507506713, 12437749677, 12367454833, 12296612416, 12225224994, 12153288882,
  12080800351, 12007755589, 11934144269, 11859968947, 11785225654, 11709910331, 11634018865, 11557547076, 11480490717, 11402845467,
  11324600006, 11245756803, 11166311315, 11086258918, 11005594907, 10924314496, 10842500585, 10760221547, 10677296037, 10593733662,
  10509514138, 10424631958, 10339096903, 10252887879, 10165999086, 10078519634, 9990348324, 9901478968, 9811905283, 9721620824,
  9630619028, 9538893209, 9446453658, 9353276203, 9259353715, 9164678869, 9069262211, 8973078051, 8876118590, 8778394527,
  8679878914, 8580620933, 8480573715, 8379708993, 8278017751, 8175490699, 8072118329, 7967911738, 7862840001, 7756892824,
  7650059653, 7542329592, 7433713938, 7324178661, 7213711889, 7102301417, 6989968969, 6876685376, 6762385237, 6647109080,
  6530830411, 6413512095, 6295179967, 6175773844, 6055329125, 5933771388, 5811121807, 5687351561, 5562439797, 5436370573,
  5309119581, 5180661308, 5050976818, 4920042436, 4787833619, 4654326597, 4519489009, 4383316766, 4245754480, 4106770261,
  3966330485, 3824399346, 3680938572, 3535908298, 3389264876, 3240962778, 3090952552, 2939192626, 2785610997, 2630145707,
  2472729549, 2313288797, 2151742525, 1988002032, 1821968432, 1653535773, 1482572483, 1308937001, 1132466456, 952970240,
  770224399, 583955125, 393827057, 199412567, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 474 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 344 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 88254834 88938980 1000000 tailC_130_1024 344 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 212707314258 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    212707314258 * 684146 ^ 60 ≤ 28 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 28 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 474, (runPrimalTours 474 130 1024 60 (gsInitList180 474)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 474) (b := 130) (epsP := 1024) (s_sub_b := 344) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 88254834) (bp := 88938980) (p := 684146) (q := 1000000)
    (D := 1000000000) (A := 212707314258) (B := 28) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 474 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 302) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 474 172 44000 14 c172_m0 = c172_m1 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 302) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch2 : runPrimalTours 474 172 44000 1 c172_m1 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 302) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 474 172 44000 29 u130 = c172_out := by
  have ha0 : runPrimalTours 474 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 474 172 44000 28 u130 = c172_m1 :=
    (congrArg (fun t => runPrimalTours 474 172 44000 t u130) (show (28 : Nat) = 14 + 14 from rfl)).trans
      ((runPrimalTours_add 474 172 44000 14 14 u130).trans
        ((congrArg (runPrimalTours 474 172 44000 14) ha0).trans h_c172_ch1))
  have ha2 : runPrimalTours 474 172 44000 29 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 474 172 44000 t u130) (show (29 : Nat) = 28 + 1 from rfl)).trans
      ((runPrimalTours_add 474 172 44000 28 1 u130).trans
        ((congrArg (runPrimalTours 474 172 44000 1) ha1).trans h_c172_ch2))
  exact ha2

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 474 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 474 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 141713004 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 474 W14_D_FIN W14_EPS_172 (runCone 474 w14OuterCone c172_out) = 141713004 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 141713004 D24 (682637 * 682637) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 474 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 474 474 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 474 474 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 474, (gsSchedUQ24_180 474 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 474 w14OuterStages = (runPrimalTours 474 172 W14_EPS_172 29 (runPrimalTours 474 130 W14_EPS_PRE 60 (gsInitList180 474))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 474 w14OuterStages = (runPrimalTours 474 172 44000 29 (runPrimalTours 474 130 1024 60 (gsInitList180 474))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 29 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 474 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 474) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 474) (le_refl 474)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 474) (le_refl 474)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 141713004 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 474 W14_D_FIN W14_EPS_172
            (runCone 474 w14OuterCone (gsSchedUQ24_180 474 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 474 W14_D_FIN W14_EPS_172 (runCone 474 w14OuterCone c172_out) := hmono_n
      _ = 141713004 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((141713004 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((682637 * 682637 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
