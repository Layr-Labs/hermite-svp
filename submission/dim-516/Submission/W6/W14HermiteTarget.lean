import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 516` Hermite Multiplier (`gamma = 986871 / 10000 = 98.687100`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 170x8 -> 172x23` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `154080392` (`gamma_exact = 98.687029 <= 98.687100`).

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
def W14_GAMMA_NUM : Nat := 986871
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 170 8 W14_EPS_172
  , .primal 172 23 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨343, 172, W14_EPS_172⟩
  , ⟨172, 172, W14_EPS_172⟩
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
[0, 1300832320, 2596612864, 3887341632, 5173018624, 6453643840, 7729217280, 8999738944, 10265208832, 11525626944,
  12780993280, 14031307840, 15276570624, 16516781632, 17751940864, 18982048320, 20207104000, 21427107904, 22642060032, 23851960384,
  25056808960, 26256605760, 27451350784, 28641044032, 29825685504, 31005275200, 32179813120, 33349299264, 34513733632, 35673116224,
  36827447040, 37976726080, 39120953344, 40260128832, 41394252544, 42523324480, 43647344640, 44766313024, 45880229632, 46989094464,
  48092907520, 49191668800, 50285378304, 51374036032, 52457641984, 53536196160, 54609698560, 55678149184, 56741548032, 57799895104,
  58853190400, 59901433920, 60944625664, 61982765632, 63015853824, 64043890240, 65066874880, 66084807744, 67097688832, 68105518144,
  69108295680, 70106021440, 71098695424, 72086317632, 73068888064, 74046406720, 75018873600, 75986288704, 76948652032, 77905963584,
  78858223360, 79805431360, 80747587584, 81684692032, 82616744704, 83543745600, 84465694720, 85382592064, 86294437632, 87201231424,
  88102973440, 88999663680, 89891302144, 90777888832, 91659423744, 92535906880, 93407338240, 94273717824, 95135045632, 95991321664,
  96842545920, 97688718400, 98529839104, 99365908032, 100196925184, 101022890560, 101843804160, 102659665984, 103470476032, 104276234304,
  105076940800, 105872595520, 106663198464, 107448749632, 108229249024, 109004696640, 109775092480, 110540436544, 111300728832, 112055969344,
  112806158080, 113551295040, 114291380224, 115026413632, 115756395264, 116481325120, 117201203200, 117916029504, 118625804032, 119330526784,
  120030197760, 120724816960, 121414384384, 122098900032, 122778363904, 123452776000, 124122136320, 124786444864, 125445701632, 126099906624,
  126749059840, 127393161280, 128032210944, 128666208832, 129295154944, 129919049280, 130537891840, 131151682624, 131760421632, 132364108864,
  132962744320, 133556328000, 134144859904, 134728340032, 135306768384, 135880144960, 136448469760, 137011742784, 137569964032, 138123133504,
  138671251200, 139214317120, 139752331264, 140285293632, 140813204224, 141336063040, 141853870080, 142366625344, 142874328832, 143376980544,
  143874580480, 144367128640, 144854625024, 145337069632, 145814462464, 146286803520, 146754092800, 147216330304, 147673516032, 148125649984,
  148572732160, 149014762560, 149451741184, 149883668032, 150310543104, 150732366400, 151149137920, 151560857664, 151967525632, 152369141824,
  152765706240, 153157218880, 153543679744, 153925088832, 154301446144, 154672751680, 155039005440, 155400207424, 155756357632, 156107456064,
  156453502720, 156794497600, 157130440704, 157461332032, 157787171584, 158107959360, 158423695360, 158734379584, 159040012032, 159340592704,
  159636121600, 159926598720, 160212024064, 160492397632, 160767719424, 161037989440, 161303207680, 161563374144, 161818488832, 162068551744,
  162313562880, 162553522240, 162788429824, 163018285632, 163243089664, 163462841920, 163677542400, 163887191104, 164091788032, 164291333184,
  164485826560, 164675268160, 164859657984, 165038996032, 165213282304, 165382516800, 165546699520, 165705830464, 165859909632, 166008937024,
  166152912640, 166291836480, 166425708544, 166554528832, 166678297344, 166797014080, 166910679040, 167019292224, 167122853632, 167221363264,
  167314821120, 167403227200, 167486581504, 167564884032, 167638134784, 167706333760, 167769480960, 167827576384, 167880620032, 167928611904,
  167971552000, 168009440320, 168042276864, 168070061632, 168092794624, 168110475840, 168123105280, 168130682944, 168133208832, 168130682944,
  168123105280, 168110475840, 168092794624, 168070061632, 168042276864, 168009440320, 167971552000, 167928611904, 167880620032, 167827576384,
  167769480960, 167706333760, 167638134784, 167564884032, 167486581504, 167403227200, 167314821120, 167221363264, 167122853632, 167019292224,
  166910679040, 166797014080, 166678297344, 166554528832, 166425708544, 166291836480, 166152912640, 166008937024, 165859909632, 165705830464,
  165546699520, 165382516800, 165213282304, 165038996032, 164859657984, 164675268160, 164485826560, 164291333184, 164091788032, 163887191104,
  163677542400, 163462841920, 163243089664, 163018285632, 162788429824, 162553522240, 162313562880, 162068551744, 161818488832, 161563374144,
  161303207680, 161037989440, 160767719424, 160492397632, 160212024064, 159926598720, 159636121600, 159340592704, 159040012032, 158734379584,
  158423695360, 158107959360, 157787171584, 157461332032, 157130440704, 156794497600, 156453502720, 156107456064, 155756357632, 155400207424,
  155039005440, 154672751680, 154301446144, 153925088832, 153543679744, 153157218880, 152765706240, 152369141824, 151967525632, 151560857664,
  151149137920, 150732366400, 150310543104, 149883668032, 149451741184, 149014762560, 148572732160, 148125649984, 147673516032, 147216330304,
  146754092800, 146286803520, 145814462464, 145337069632, 144854625024, 144367128640, 143874580480, 143376980544, 142874328832, 142366625344,
  141853870080, 141336063040, 140813204224, 140285293632, 139752331264, 139214317120, 138671251200, 138123133504, 137569964032, 137011742784,
  136448469760, 135880144960, 135306768384, 134728340032, 134144859904, 133556328000, 132962744320, 132364108864, 131760421632, 131151682624,
  130537891840, 129919049280, 129295154944, 128666208832, 128032210944, 127393161280, 126749059840, 126099906624, 125445701632, 124786444864,
  124122136320, 123452776000, 122778363904, 122098900032, 121414384384, 120724816960, 120030197760, 119330526784, 118625804032, 117916029504,
  117201203200, 116481325120, 115756395264, 115026413632, 114291380224, 113551295040, 112806158080, 112055969344, 111300728832, 110540436544,
  109775092480, 109004696640, 108229249024, 107448749632, 106663198464, 105872595520, 105076940800, 104276234304, 103470476032, 102659665984,
  101843804160, 101022890560, 100196925184, 99365908032, 98529839104, 97688718400, 96842545920, 95991321664, 95135045632, 94273717824,
  93407338240, 92535906880, 91659423744, 90777888832, 89891302144, 88999663680, 88102973440, 87201231424, 86294437632, 85382592064,
  84465694720, 83543745600, 82616744704, 81684692032, 80747587584, 79805431360, 78858223360, 77905963584, 76948652032, 75986288704,
  75018873600, 74046406720, 73068888064, 72086317632, 71098695424, 70106021440, 69108295680, 68105518144, 67097688832, 66084807744,
  65066874880, 64043890240, 63015853824, 61982765632, 60944625664, 59901433920, 58853190400, 57799895104, 56741548032, 55678149184,
  54609698560, 53536196160, 52457641984, 51374036032, 50285378304, 49191668800, 48092907520, 46989094464, 45880229632, 44766313024,
  43647344640, 42523324480, 41394252544, 40260128832, 39120953344, 37976726080, 36827447040, 35673116224, 34513733632, 33349299264,
  32179813120, 31005275200, 29825685504, 28641044032, 27451350784, 26256605760, 25056808960, 23851960384, 22642060032, 21427107904,
  20207104000, 18982048320, 17751940864, 16516781632, 15276570624, 14031307840, 12780993280, 11525626944, 10265208832, 8999738944,
  7729217280, 6453643840, 5173018624, 3887341632, 2596612864, 1300832320, 0]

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

private def tailC_170_44000 : List Nat :=
[50416069, 50326588, 50236610, 50207726, 50207726, 50115138, 50022038, 49924153, 49829983, 49735283,
  49640045, 49544263, 49443543, 49346630, 49249154, 49151108, 49052487, 48948762, 48839834, 48739360,
  48647499, 48536591, 48420281, 48321958, 48218326, 48118801, 48042584, 47932395, 47816652, 47704974,
  47602348, 47489230, 47375344, 47260670, 47145218, 47028965, 46917005, 46804293, 46685646, 46566144,
  46451052, 46335156, 46229088, 46111653, 45977188, 45852514, 45726917, 45693998, 45489553, 45366797,
  45243136, 45118557, 44993046, 44866589, 44739172, 44610781, 44475498, 44345065, 44213610, 44081117,
  43947570, 43812951, 43671053, 43534189, 43396199, 43257077, 43116779, 42968831, 42826092, 42682142,
  42536933, 42390456, 42242689, 42093610, 41943194, 41784491, 41631265, 41476628, 41320552, 41163010,
  41003976, 40931195, 40931195, 40755197, 40592230, 40412636, 40231083, 40062920, 39877523, 39690069,
  39595536, 39404887, 39212032, 39016950, 38819557, 38619814, 38417681, 38230218, 38023290, 37813796,
  37601635, 37404774, 37187343, 36967077, 36762582, 36536610, 36365127, 36153114, 35918725, 35681036,
  35439910, 35195268, 34967862, 34716188, 34460680, 34201243, 33937710, 33692451, 33420760, 33144574,
  32863765, 32612478, 32340760, 32012315, 31732217, 31434866, 31109647, 30819316, 30479114, 30183911,
  29825491, 29498403, 29154012, 28800440, 28442992, 28073881, 27692302, 27305246, 26908643, 26502229,
  26087431, 25656432, 25238078, 24782779, 24314030, 23831034, 23332631, 22817458, 22285115, 21733163,
  21161145, 20566762, 19959660, 19312054, 18635397, 17926889, 17182787, 16399020, 15571384, 14693857,
  13764184, 12762907, 11686078, 10520455, 9248193, 7848207, 6286825, 4523640, 2499038]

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
[0, 186382839, 372046309, 556990393, 741215074, 924720333, 1107506151, 1289572507, 1470919381, 1651546751,
  1831454595, 2010642891, 2189111617, 2366860750, 2543890268, 2720200149, 2895790370, 3070660909, 3244811745, 3418242856,
  3590954223, 3762945825, 3934217642, 4104769656, 4274601850, 4443714206, 4612106709, 4779779343, 4946732094, 5112964949,
  5278477897, 5443270927, 5607344029, 5770697195, 5933330418, 6095243692, 6256437013, 6416910378, 6576663785, 6735697233,
  6894010724, 7051604261, 7208477847, 7364631488, 7520065191, 7674778965, 7828772820, 7982046768, 8134600822, 8286434996,
  8437549307, 8587943773, 8737618412, 8886573245, 9034808294, 9182323582, 9329119133, 9475194974, 9620551131, 9765187633,
  9909104509, 10052301790, 10194779508, 10336537695, 10477576384, 10617895610, 10757495408, 10896375815, 11034536867, 11171978602,
  11308701058, 11444704273, 11579988286, 11714553137, 11848398866, 11981525512, 12113933115, 12245621715, 12376591352, 12506842066,
  12636373896, 12765186881, 12893281059, 13020656468, 13147313145, 13273251126, 13398470447, 13522971142, 13646753243, 13769816783,
  13892161791, 14013788295, 14134696322, 14254885897, 14374357042, 14493109777, 14611144119, 14728460084, 14845057684, 14960936928,
  15076097823, 15190540370, 15304264569, 15417270415, 15529557899, 15641127007, 15751977722, 15862110021, 15971523877, 16080219256,
  16188196119, 16295454422, 16401994114, 16507815136, 16612917425, 16717300907, 16820965503, 16923911125, 17026137675, 17127645048,
  17228433127, 17328501786, 17427850888, 17526480284, 17624389812, 17721579298, 17818048553, 17913797374, 18008825539, 18103132811,
  18196718969, 18289583812, 18381727155, 18473148829, 18563848682, 18653826577, 18743082398, 18831616040, 18919427412, 19006516438,
  19092883056, 19178527217, 19263448886, 19347648041, 19431124671, 19513878779, 19595910379, 19677219495, 19757806164, 19837670432,
  19916812356, 19995232003, 20072929448, 20149904776, 20226158081, 20301689465, 20376499038, 20450586918, 20523953229, 20596598103,
  20668521678, 20739724099, 20810205517, 20879966087, 20949005970, 21017325332, 21084924343, 21151803177, 21217962013, 21283401032,
  21348120423, 21412120389, 21475401132, 21537962858, 21599805772, 21660930080, 21721335988, 21781023702, 21839993428, 21898245375,
  21955779751, 22012596761, 22068696610, 22124079498, 22178745623, 22232695179, 22285928358, 22338445348, 22390246331, 22441331485,
  22491700984, 22541354996, 22590293683, 22638517201, 22686025700, 22732819326, 22778898218, 22824262508, 22868912317, 22912847760,
  22956068940, 22998575953, 23040368883, 23081447805, 23121812782, 23161463865, 23200401094, 23238624497, 23276134088, 23312929868,
  23349011825, 23384379933, 23419034150, 23452974418, 23486200662, 23518712791, 23550510696, 23581594250, 23611963307, 23641617702,
  23670557248, 23698781738, 23726290943, 23753084612, 23779162469, 23804524213, 23829169520, 23853098037, 23876309384, 23898803154,
  23920578908, 23941636179, 23961974466, 23981593235, 24000491917, 24018669906, 24036126557, 24052861186, 24068873066, 24084161425,
  24098725447, 24112564266, 24125676965, 24138062573, 24149720062, 24160648342, 24170846260, 24180312593, 24189046046, 24197045244,
  24204308727, 24210834945, 24216622246, 24221668869, 24225972933, 24229532421, 24232345163, 24234408815, 24235720822, 24236283308,
  24236098440, 24235168266, 24233494672, 24231079592, 24227924921, 24224033238, 24219405761, 24214044317, 24207950695, 24201126647,
  24193573888, 24185294095, 24176288909, 24166559932, 24156108683, 24144936691, 24133045446, 24120436400, 24107110968, 24093070527,
  24078316368, 24062849792, 24046672061, 24029784399, 24012187992, 23993883937, 23974873342, 23955157276, 23934736769, 23913612812,
  23891786355, 23869258308, 23846029542, 23822100833, 23797472971, 23772146705, 23746122742, 23719401748, 23691984347, 23663871795,
  23635065866, 23605566925, 23575375407, 23544491588, 23512915701, 23480648051, 23447688779, 23414037980, 23379696435, 23344664138,
  23308941039, 23272527037, 23235421984, 23197625682, 23159137883, 23119958421, 23080086944, 23039523050, 22998266282, 22956316269,
  22913672444, 22870334185, 22826300958, 22781572024, 22736147030, 22690025265, 22643205805, 22595687664, 22547469793, 22498551078,
  22448930499, 22398606805, 22347578677, 22295844724, 22243403482, 22190253586, 22136393420, 22081821288, 22026535415, 21970534205,
  21913815852, 21856378059, 21798218860, 21739336099, 21679727353, 21619390416, 21558322635, 21496521651, 21433984551, 21370708607,
  21306690890, 21241928335, 21176417776, 21110155887, 21043139169, 20975364007, 20906826631, 20837523111, 20767449366, 20696601096,
  20624974005, 20552563403, 20479364392, 20405371853, 20330580432, 20254984522, 20178578254, 20101355468, 20023309703, 19944434167,
  19864721802, 19784165051, 19702755941, 19620486043, 19537346429, 19453327619, 19368419524, 19282611375, 19195891675, 19108248006,
  19019666962, 18930133992, 18839633199, 18748147097, 18655656245, 18562138799, 18467569848, 18371919696, 18275793895, 18179200369,
  18082125737, 17984551016, 17886484147, 17787922250, 17688956019, 17589411155, 17489367943, 17388823372, 17287774388, 17186217897,
  17084150760, 16981569796, 16878471778, 16774847532, 16670699644, 16566024747, 16460819423, 16355080206, 16248803575, 16141979769,
  16034611359, 15926694665, 15818225961, 15709201439, 15599610777, 15489456534, 15378734746, 15267441357, 15155572259, 15043123277,
  14930090167, 14816468614, 14702247303, 14587428707, 14472008288, 14355981428, 14239343426, 14122089501, 14004302559, 13886050978,
  13767153419, 13647619495, 13527428927, 13406576215, 13285071146, 13162892632, 13040034879, 12916587004, 12792447815, 12667611131,
  12542070676, 12415820013, 12288852586, 12161161717, 12032757704, 11903616385, 11773730638, 11643093147, 11511714466, 11379568916,
  11246648706, 11112964545, 10978489495, 10843272749, 10707267448, 10570445336, 10432797408, 10294314387, 10154986776, 10014825685,
  9873800202, 9731900047, 9589114678, 9445433216, 9300866971, 9155381930, 9008966237, 8861607703, 8713328070, 8564098187,
  8413852672, 8262632074, 8110409919, 7957149093, 7802875456, 7647528847, 7491144690, 7333648589, 7175061746, 7015355369,
  6854508635, 6692505635, 6529322095, 6364932537, 6199318065, 6032455044, 5864318974, 5694886131, 5524124205, 5352029158,
  5178545660, 5003641882, 4827284266, 4649437078, 4470062123, 4289119621, 4106566018, 3922355888, 3736439892, 3548776583,
  3359294099, 3167930640, 2974619178, 2779286192, 2581850992, 2382225152, 2180310111, 1976000309, 1769164651, 1559662173,
  1347330771, 1131980861, 913389921, 691286291, 465338192, 235125159, 0]

private def eVec130 : List Nat :=
[0, 8953435, 17876947, 26770282, 35633190, 44465418, 53266720, 62036850, 70775564, 79482619,
  88157777, 96800799, 105411449, 113989494, 122534703, 131046845, 139525694, 147971025, 156382614, 164760240,
  173103684, 181412730, 189687163, 197926771, 206131342, 214300670, 222434548, 230532773, 238595141, 246621455,
  254611516, 262565130, 270482104, 278362245, 286205367, 294011282, 301779806, 309510757, 317203955, 324859222,
  332476382, 340055262, 347595690, 355097498, 362560518, 369984585, 377369538, 384715214, 392021456, 399288108,
  406515016, 413702027, 420848991, 427955762, 435022193, 442048141, 449033465, 455978025, 462881685, 469744309,
  476565764, 483345920, 490084649, 496781822, 503437316, 510051008, 516622778, 523152508, 529640080, 536085381,
  542488299, 548848722, 555166544, 561441657, 567673958, 573863343, 580009714, 586112971, 592173019, 598189763,
  604163110, 610092970, 615979255, 621821877, 627620754, 633375800, 639086936, 644754083, 650377164, 655956102,
  661490826, 666981263, 672427344, 677829000, 683186167, 688498779, 693766774, 698990092, 704168673, 709302461,
  714391401, 719435438, 724434521, 729388600, 734297627, 739161555, 743980338, 748753935, 753482302, 758165401,
  762803192, 767395640, 771942709, 776444367, 780900580, 785311320, 789676558, 793996266, 798270420, 802498996,
  806681970, 810819324, 814911037, 818957091, 822957472, 826912163, 830821152, 834684427, 838501978, 842273796,
  845999876, 849680213, 853314808, 856903663, 860446783, 863944175, 867395851, 870801822, 874162103, 877476714,
  880745673, 883969003, 887146730, 890278880, 893365484, 896406572, 899402178, 902352340, 905257095, 908116483,
  910930547, 913699332, 916422883, 919101250, 921734482, 924322633, 926865755, 929363905, 931817142, 934225523,
  936589111, 938907969, 941182161, 943411754, 945596815, 947737414, 949833623, 951885513, 953893159, 955856637,
  957776024, 959651398, 961482839, 963270428, 965014249, 966714384, 968370920, 969983942, 971553540, 973079801,
  974562815, 976002675, 977399473, 978753302, 980064257, 981332434, 982557931, 983740844, 984881273, 985979318,
  987035080, 988048661, 989020163, 989949690, 990837348, 991683241, 992487476, 993250160, 993971401, 994651308,
  995289991, 995887560, 996444125, 996959800, 997434696, 997868926, 998262605, 998615847, 998928767, 999201481,
  999434106, 999626758, 999779555, 999892615, 999966057, 1000000000, 999994564, 999949868, 999866034, 999743183,
  999581436, 999380915, 999141743, 998864043, 998547937, 998193551, 997801006, 997370429, 996901944, 996395675,
  995851748, 995270289, 994651424, 993995279, 993301981, 992571655, 991804430, 991000433, 990159791, 989282632,
  988369083, 987419274, 986433331, 985411384, 984353562, 983259992, 982130805, 980966128, 979766091, 978530824,
  977260456, 975955116, 974614934, 973240040, 971830562, 970386632, 968908378, 967395931, 965849421, 964269109,
  962655256, 961008120, 959327956, 957615019, 955869560, 954091831, 952282078, 950440550, 948567489, 946663139,
  944727739, 942761530, 940764748, 938737629, 936680404, 934593307, 932476567, 930330412, 928155068, 925950760,
  923717710, 921456140, 919166269, 916848315, 914502494, 912129019, 909728105, 907299962, 904844798, 902362823,
  899854243, 897319262, 894758083, 892170907, 889557936, 886919366, 884255395, 881566219, 878852032, 876113025,
  873349389, 870561315, 867748990, 864912600, 862052331, 859168367, 856260889, 853330079, 850376115, 847399177,
  844399441, 841377082, 838332275, 835265191, 832176002, 829064879, 825931990, 822777503, 819601583, 816404396,
  813186104, 809946872, 806686858, 803406224, 800105128, 796783728, 793442179, 790080637, 786699255, 783298185,
  779877581, 776437591, 772978365, 769500051, 766002795, 762486743, 758952041, 755398831, 751827255, 748237456,
  744629573, 741003745, 737360110, 733698806, 730019968, 726323731, 722610229, 718879595, 715131960, 711367456,
  707586212, 703788356, 699974017, 696143322, 692296396, 688433364, 684554350, 680659476, 676748866, 672822640,
  668880918, 664923819, 660951461, 656963963, 652961440, 648944008, 644911781, 640864875, 636803400, 632727470,
  628637196, 624532687, 620414055, 616281406, 612134849, 607974491, 603800439, 599612796, 595411669, 591197161,
  586969374, 582728411, 578474373, 574207360, 569927474, 565634811, 561329472, 557011553, 552693634, 548375715,
  544057796, 539739877, 535421958, 531104039, 526786120, 522468201, 518150282, 513832363, 509514444, 505196525,
  500878606, 496560687, 492242768, 487924849, 483606930, 479289011, 474971092, 470653173, 466335254, 462017335,
  457699416, 453381497, 449063578, 444745659, 440427740, 436109821, 431791902, 427473983, 423156064, 418838145,
  414520226, 410202307, 405884388, 401566469, 397248550, 392930631, 388612712, 384294793, 379976874, 375658955,
  371341036, 367023117, 362705198, 358387279, 354069360, 349751441, 345433522, 341115603, 336797684, 332479765,
  328161846, 323843927, 319526008, 315208089, 310890170, 306572251, 302254332, 297936413, 293618494, 289300575,
  284982656, 280664737, 276346818, 272028899, 267710980, 263393061, 259075142, 254757223, 250439304, 246121385,
  241803466, 237485547, 233167628, 228849709, 224531790, 220213871, 215895952, 211578033, 207260114, 202942195,
  198624276, 194306357, 189988438, 185670519, 181352600, 177034681, 172716762, 168398843, 164080924, 159763005,
  155445086, 151127167, 146809248, 142491329, 138173410, 133855491, 129537572, 125219653, 120901734, 116583815,
  112265896, 107947977, 103630058, 99312139, 94994220, 90676301, 86358382, 82040463, 77722544, 73404625,
  69086706, 64768787, 60450868, 56132949, 51815030, 47497111, 43179192, 38861273, 34543354, 30225435,
  25907516, 21589597, 17271678, 12953759, 8635840, 4317920, 0]

private def u130 : List Nat :=
[0, 186382840, 372046310, 556990394, 741215075, 924720334, 1107506152, 1289572508, 1470919382, 1651546752,
  1831454596, 2010642892, 2189111618, 2366860751, 2543890269, 2720200150, 2895790371, 3070660910, 3244811746, 3418242857,
  3590954224, 3762945826, 3934217643, 4104769657, 4274601851, 4443714207, 4612106710, 4779779344, 4946732095, 5112964950,
  5278477898, 5443270928, 5607344030, 5770697196, 5933330419, 6095243693, 6256437014, 6416910379, 6576663786, 6735697234,
  6894010725, 7051604263, 7208477849, 7364631490, 7520065193, 7674778967, 7828772822, 7982046770, 8134600824, 8286434998,
  8437549309, 8587943775, 8737618414, 8886573247, 9034808296, 9182323584, 9329119135, 9475194976, 9620551133, 9765187635,
  9909104511, 10052301792, 10194779510, 10336537697, 10477576386, 10617895612, 10757495410, 10896375817, 11034536869, 11171978604,
  11308701060, 11444704275, 11579988288, 11714553139, 11848398868, 11981525514, 12113933117, 12245621717, 12376591354, 12506842068,
  12636373898, 12765186883, 12893281061, 13020656470, 13147313147, 13273251128, 13398470449, 13522971144, 13646753245, 13769816785,
  13892161793, 14013788298, 14134696325, 14254885900, 14374357045, 14493109780, 14611144122, 14728460087, 14845057687, 14960936931,
  15076097826, 15190540373, 15304264572, 15417270418, 15529557902, 15641127010, 15751977725, 15862110024, 15971523880, 16080219259,
  16188196122, 16295454425, 16401994117, 16507815139, 16612917428, 16717300910, 16820965506, 16923911128, 17026137678, 17127645051,
  17228433130, 17328501789, 17427850891, 17526480287, 17624389815, 17721579301, 17818048556, 17913797377, 18008825542, 18103132814,
  18196718972, 18289583815, 18381727158, 18473148832, 18563848685, 18653826580, 18743082401, 18831616043, 18919427415, 19006516441,
  19092883059, 19178527220, 19263448889, 19347648044, 19431124674, 19513878782, 19595910382, 19677219498, 19757806167, 19837670435,
  19916812359, 19995232006, 20072929451, 20149904779, 20226158084, 20301689468, 20376499041, 20450586921, 20523953232, 20596598106,
  20668521681, 20739724102, 20810205520, 20879966090, 20949005973, 21017325335, 21084924346, 21151803180, 21217962016, 21283401035,
  21348120426, 21412120392, 21475401135, 21537962861, 21599805775, 21660930083, 21721335991, 21781023705, 21839993431, 21898245378,
  21955779754, 22012596764, 22068696613, 22124079501, 22178745626, 22232695182, 22285928361, 22338445351, 22390246334, 22441331488,
  22491700987, 22541354999, 22590293686, 22638517204, 22686025703, 22732819329, 22778898221, 22824262511, 22868912320, 22912847763,
  22956068943, 22998575956, 23040368886, 23081447808, 23121812785, 23161463868, 23200401097, 23238624500, 23276134091, 23312929871,
  23349011828, 23384379936, 23419034153, 23452974421, 23486200665, 23518712794, 23550510699, 23581594253, 23611963310, 23641617705,
  23670557251, 23698781741, 23726290946, 23753084615, 23779162472, 23804524216, 23829169523, 23853098040, 23876309387, 23898803157,
  23920578911, 23941636182, 23961974469, 23981593238, 24000491920, 24018669909, 24036126560, 24052861189, 24068873069, 24084161428,
  24098725450, 24112564269, 24125676968, 24138062576, 24149720065, 24160648345, 24170846263, 24180312596, 24189046049, 24197045247,
  24204308730, 24210834948, 24216622249, 24221668872, 24225972936, 24229532424, 24232345166, 24234408818, 24235720825, 24236283311,
  24236098443, 24235168269, 24233494675, 24231079595, 24227924924, 24224033241, 24219405764, 24214044320, 24207950698, 24201126650,
  24193573891, 24185294098, 24176288912, 24166559935, 24156108686, 24144936694, 24133045449, 24120436403, 24107110971, 24093070530,
  24078316371, 24062849795, 24046672064, 24029784402, 24012187995, 23993883940, 23974873345, 23955157279, 23934736772, 23913612815,
  23891786358, 23869258311, 23846029545, 23822100836, 23797472974, 23772146708, 23746122745, 23719401751, 23691984350, 23663871798,
  23635065869, 23605566928, 23575375410, 23544491591, 23512915704, 23480648054, 23447688782, 23414037983, 23379696438, 23344664141,
  23308941042, 23272527040, 23235421987, 23197625685, 23159137886, 23119958424, 23080086947, 23039523053, 22998266285, 22956316272,
  22913672447, 22870334188, 22826300961, 22781572027, 22736147033, 22690025268, 22643205808, 22595687667, 22547469796, 22498551081,
  22448930502, 22398606808, 22347578680, 22295844727, 22243403485, 22190253589, 22136393423, 22081821291, 22026535418, 21970534208,
  21913815855, 21856378062, 21798218863, 21739336102, 21679727356, 21619390419, 21558322638, 21496521654, 21433984554, 21370708610,
  21306690893, 21241928338, 21176417779, 21110155890, 21043139172, 20975364010, 20906826634, 20837523114, 20767449369, 20696601099,
  20624974008, 20552563405, 20479364394, 20405371855, 20330580434, 20254984524, 20178578256, 20101355470, 20023309705, 19944434169,
  19864721804, 19784165053, 19702755943, 19620486045, 19537346431, 19453327621, 19368419526, 19282611377, 19195891677, 19108248008,
  19019666964, 18930133994, 18839633201, 18748147099, 18655656247, 18562138801, 18467569850, 18371919698, 18275793897, 18179200371,
  18082125739, 17984551018, 17886484149, 17787922252, 17688956021, 17589411157, 17489367945, 17388823374, 17287774390, 17186217899,
  17084150762, 16981569798, 16878471780, 16774847534, 16670699646, 16566024749, 16460819425, 16355080208, 16248803577, 16141979771,
  16034611361, 15926694667, 15818225963, 15709201441, 15599610779, 15489456536, 15378734748, 15267441359, 15155572261, 15043123279,
  14930090169, 14816468616, 14702247305, 14587428709, 14472008290, 14355981430, 14239343428, 14122089503, 14004302561, 13886050980,
  13767153421, 13647619497, 13527428929, 13406576217, 13285071148, 13162892634, 13040034881, 12916587006, 12792447817, 12667611132,
  12542070677, 12415820014, 12288852587, 12161161718, 12032757705, 11903616386, 11773730639, 11643093148, 11511714467, 11379568917,
  11246648707, 11112964546, 10978489496, 10843272750, 10707267449, 10570445337, 10432797409, 10294314388, 10154986777, 10014825686,
  9873800203, 9731900048, 9589114679, 9445433217, 9300866972, 9155381931, 9008966238, 8861607704, 8713328071, 8564098188,
  8413852673, 8262632075, 8110409920, 7957149094, 7802875457, 7647528848, 7491144691, 7333648590, 7175061747, 7015355370,
  6854508636, 6692505636, 6529322096, 6364932538, 6199318066, 6032455045, 5864318975, 5694886132, 5524124206, 5352029159,
  5178545661, 5003641883, 4827284267, 4649437079, 4470062124, 4289119622, 4106566019, 3922355889, 3736439893, 3548776584,
  3359294100, 3167930641, 2974619179, 2779286193, 2581850993, 2382225153, 2180310112, 1976000310, 1769164652, 1559662174,
  1347330772, 1131980862, 913389922, 691286292, 465338193, 235125160, 0]

private def c170_out : List Nat :=
[0, 155886175, 311172951, 465860205, 619947808, 773435624, 926323508, 1078611308, 1230298862, 1381385999,
  1531872558, 1681758387, 1831043344, 1979727300, 2127810135, 2275291736, 2422171999, 2568450829, 2714128137, 2859203843,
  3003677874, 3147550166, 3290820660, 3433489306, 3575556060, 3717020885, 3857883750, 3998144632, 4137803514, 4276860384,
  4415315238, 4553168075, 4690418903, 4827067733, 4963114584, 5098559479, 5233402448, 5367643526, 5501282751, 5634320168,
  5766755825, 5898589775, 6029822076, 6160452789, 6290481979, 6419909716, 6548736073, 6676961127, 6804584959, 6931607652,
  7058029293, 7183849973, 7309069786, 7433688829, 7557707200, 7681125000, 7803942336, 7926159315, 8047776045, 8168792637,
  8289209204, 8409025861, 8528242724, 8646859910, 8764877540, 8882295734, 8999114613, 9115334301, 9230954921, 9345976598,
  9460399457, 9574223624, 9687449224, 9800076383, 9912105228, 10023535885, 10134368480, 10244603138, 10354239985, 10463279145,
  10571720742, 10679564898, 10786811736, 10893461377, 10999513939, 11104969541, 11209828299, 11314090328, 11417755740, 11520824646,
  11623297158, 11725173390, 11826453455, 11927137461, 12027225514, 12126717716, 12225614166, 12323914959, 12421620186, 12518729938,
  12615244300, 12711163353, 12806487174, 12901215834, 12995349400, 13088887933, 13181831489, 13274180119, 13365933869, 13457092777,
  13547656877, 13637626196, 13727000755, 13815780568, 13903965642, 13991555980, 14078551577, 14164952422, 14250758494, 14335969765,
  14420586199, 14504607751, 14588034369, 14670865990, 14753102542, 14834743945, 14915790108, 14996240930, 15076096301, 15155356099,
  15234020193, 15312088441, 15389560687, 15466436765, 15542716496, 15618399688, 15693486138, 15767975627, 15841867925, 15915162785,
  15987859947, 16059959136, 16131460061, 16202362416, 16272665877, 16342370103, 16411474736, 16479979400, 16547883699, 16615187217,
  16681889520, 16747990152, 16813488635, 16878384469, 16942677129, 17006366067, 17069450709, 17131930454, 17193804674, 17255072710,
  17315733874, 17375787447, 17435232675, 17494068770, 17552294906, 17609910218, 17666913800, 17723304701, 17779081923, 17834244418,
  17888791085, 17942720764, 17996032231, 18048724195, 18100795288, 18152244057, 18203068955, 18253268326, 18302840382, 18351786533,
  18400108168, 18447807022, 18494884980, 18541343358, 18587183457, 18632406532, 18677013846, 18721006644, 18764386151, 18807153576,
  18849310081, 18890856838, 18931795000, 18972125700, 19011850055, 19050969135, 19089483966, 19127395608, 19164705158, 19201413584,
  19237521809, 19273030848, 19307941669, 19342255250, 19375972689, 19409094869, 19441622625, 19473556802, 19504898283, 19535647875,
  19565806365, 19595374522, 19624353095, 19652742814, 19680544420, 19707758634, 19734386128, 19760427554, 19785883575, 19810754835,
  19835042021, 19858745736, 19881866468, 19904404750, 19926361094, 19947736543, 19968531108, 19988745272, 20008379499, 20027434230,
  20045909887, 20063806870, 20081125558, 20097866309, 20114029426, 20129615223, 20144623995, 20159056013, 20172911527, 20186190765,
  20198893895, 20211021100, 20222572541, 20233548355, 20243948656, 20253773497, 20263022945, 20271697044, 20279795813, 20287319248,
  20294267319, 20300639972, 20306437128, 20311658641, 20316304382, 20320374194, 20323867895, 20326785277, 20329126103, 20330890627,
  20332079503, 20332692314, 20332728703, 20332188195, 20331070285, 20329374529, 20327100362, 20324247188, 20320814938, 20316802948,
  20312210523, 20307036934, 20301281419, 20294943181, 20288021389, 20280515277, 20272423941, 20263746442, 20254481802, 20244629111,
  20234187314, 20223155315, 20211532089, 20199316457, 20186507537, 20173104176, 20159105062, 20144508838, 20129314099, 20113519394,
  20097123345, 20080124400, 20062520956, 20044311357, 20025493893, 20006066930, 19986028644, 19965377151, 19944110507, 19922226908,
  19899724388, 19876600607, 19852853479, 19828480774, 19803480056, 19777849055, 19751585162, 19724685990, 19697148728, 19668970708,
  19640149106, 19610680994, 19580563366, 19549793091, 19518366906, 19486281457, 19453533269, 19420118745, 19386034167, 19351275650,
  19315839307, 19279720949, 19242916224, 19205420606, 19167229388, 19128337663, 19088740319, 19048432018, 19007407185, 18965659987,
  18923184381, 18879973936, 18836021894, 18791321142, 18745864175, 18699643055, 18652649371, 18604874177, 18556307959, 18506940484,
  18456760747, 18405756849, 18353915839, 18301223526, 18247664192, 18193220239, 18137871655, 18081594362, 18024929268, 17967874633,
  17910490296, 17852803503, 17794719832, 17736237481, 17677350362, 17618060899, 17558367233, 17498267483, 17437759750, 17376837725,
  17315503860, 17253756195, 17191592747, 17129011515, 17066005954, 17002569434, 16938708997, 16874431770, 16809717142, 16744558254,
  16678971653, 16612950448, 16546497177, 16479633531, 16412323734, 16344560642, 16276346747, 16207689476, 16138576624, 16069005761,
  15998974419, 15928480120, 15857520344, 15786097645, 15714209475, 15641848080, 15569010804, 15495700235, 15421913684, 15347659072,
  15272923016, 15197686530, 15121957552, 15045733199, 14969104163, 14891896141, 14814189417, 14735980975, 14657267760, 14578046673,
  14498314573, 14418068275, 14337304550, 14256014219, 14174199867, 14091858122, 14008985563, 13925578719, 13841634068, 13757141843,
  13672104613, 13586518694, 13500380355, 13413685785, 13326424657, 13238599527, 13150206427, 13061241296, 12971700022, 12881578426,
  12790872259, 12699577201, 12607681932, 12515188922, 12422093627, 12328391423, 12234077605, 12139147386, 12043683667, 11947754821,
  11851179503, 11753967321, 11656097989, 11557566001, 11458381138, 11358522306, 11257983705, 11156854445, 11055033327, 10952514163,
  10849290670, 10745356403, 10640704799, 10535329172, 10429239813, 10322412551, 10214840255, 10106515601, 9997449135, 9887615168,
  9777005900, 9665632029, 9553466608, 9440558820, 9326861794, 9212347265, 9097006215, 8980829355, 8863807177, 8745950778,
  8627229234, 8507632250, 8387149271, 8265769402, 8143503940, 8020318855, 7896202275, 7771141995, 7645159739, 7518226338,
  7390276391, 7261350426, 7131421950, 7000453826, 6868471891, 6735415960, 6601321433, 6466113889, 6329814500, 6192394447,
  6053832875, 5914113843, 5773213043, 5631104962, 5487770664, 5343186474, 5197327849, 5050171019, 4901683623, 4751861572,
  4600649478, 4448015452, 4293925868, 4138344922, 3981234340, 3822554258, 3662261028, 3500309122, 3336649089, 3171239356,
  3004007919, 2834892822, 2663826857, 2490736298, 2315540219, 2138149919, 1958466511, 1776384044, 1591770947, 1404485657,
  1214365304, 1021219280, 824823631, 624904549, 421126673, 213062375, 0]

private def c172_m0 : List Nat :=
[0, 154081258, 307569785, 460465426, 612768034, 764477470, 915593604, 1066116315, 1216045491, 1365381033,
  1514122848, 1662270852, 1809824968, 1956785126, 2103151263, 2248923324, 2394101260, 2538685029, 2682674596, 2826069932,
  2968871015, 3111077829, 3252690363, 3393708613, 3534132579, 3673962270, 3813197697, 3951838878, 4089885835, 4227338597,
  4364197196, 4500461672, 4636132068, 4771208431, 4905690814, 5039579273, 5172873868, 5305574664, 5437681729, 5569195134,
  5700114955, 5830441271, 5960174164, 6089313719, 6217860025, 6345813173, 6473173257, 6599940375, 6726114626, 6851696113,
  6976684940, 7101081213, 7224885043, 7348096541, 7470715820, 7592742993, 7714178177, 7835021488, 7955273046, 8074932970,
  8194001382, 8312478403, 8430364156, 8547658764, 8664362352, 8780475044, 8895996965, 9010928239, 9125268992, 9239019349,
  9352179434, 9464749372, 9576729287, 9688119303, 9798919541, 9909130124, 10018751172, 10127782805, 10236225142, 10344078300,
  10451342394, 10558017538, 10664103844, 10769601422, 10874510380, 10978830824, 11082562861, 11185706600, 11288262147, 11390229606,
  11491609076, 11592400654, 11692604432, 11792220499, 11891248939, 11989689837, 12087543271, 12184809316, 12281488041, 12377579511,
  12473083786, 12568000920, 12662330962, 12756073955, 12849229938, 12941798942, 13033780993, 13125176111, 13215984309, 13306205594,
  13395839966, 13484887419, 13573347942, 13661221515, 13748508110, 13835207692, 13921320217, 14006845632, 14091783878, 14176134884,
  14259898572, 14343074853, 14425663629, 14507664793, 14589078227, 14669903802, 14750141379, 14829790810, 14908851932, 14987324572,
  15065208545, 15142503653, 15219209686, 15295326419, 15370853616, 15445791024, 15520138378, 15593895397, 15667061785, 15739637230,
  15811621405, 15883013963, 15953814543, 16024022763, 16093638225, 16162660509, 16231089178, 16298923772, 16366163812, 16432808795,
  16498858195, 16564311462, 16629168021, 16693427271, 16757088583, 16820151299, 16882614733, 16944478166, 17005740847, 17066401991,
  17126460775, 17185916338, 17244767779, 17303014153, 17360654469, 17417687687, 17474112714, 17529928399, 17585133531, 17639726830,
  17693706942, 17747072430, 17799821765, 17851953311, 17903465303, 17954359108, 18004636075, 18054297537, 18103344807, 18151779539,
  18199603535, 18246818040, 18293424278, 18339423433, 18384816696, 18429605239, 18473790216, 18517372765, 18560353980, 18602734962,
  18644516796, 18685700547, 18726287264, 18766277950, 18805673566, 18844475106, 18882683601, 18920299957, 18957325033, 18993759779,
  19029605102, 19064861916, 19099531257, 19133613946, 19167110759, 19200022481, 19232349936, 19264093872, 19295255019, 19325834088,
  19355831772, 19385248744, 19414085689, 19442343273, 19470022114, 19497122809, 19523645968, 19549592182, 19574962083, 19599756223,
  19623975040, 19647619016, 19670688612, 19693184815, 19715107593, 19736457380, 19757234591, 19777439619, 19797072839, 19816134604,
  19834625247, 19852545080, 19869894360, 19886673358, 19902882323, 19918521483, 19933591045, 19948091193, 19962022054, 19975383770,
  19988176459, 20000400218, 20012055121, 20023141181, 20033658427, 20043606863, 20052986470, 20061797207, 20070039006, 20077711776,
  20084815403, 20091349705, 20097314517, 20102709649, 20107534884, 20111789979, 20115474666, 20118589159, 20121134069, 20123108949,
  20124513411, 20125346950, 20125609033, 20125299186, 20124416816, 20122961300, 20120932536, 20118329834, 20115152473, 20111399699,
  20107070725, 20102164730, 20096680860, 20090618325, 20083976199, 20076753520, 20068949289, 20060562574, 20051592300, 20042037352,
  20031896684, 20021169099, 20009853694, 19997949297, 19985454580, 19972368170, 19958688647, 19944414545, 19929544471, 19914076860,
  19898010096, 19881342511, 19864072384, 19846198070, 19827717734, 19808629484, 19788931368, 19768621572, 19747698121, 19726158674,
  19704001137, 19681223275, 19657822650, 19633796989, 19609143681, 19583860338, 19557944151, 19531392451, 19504202418, 19476371127,
  19447895576, 19418772640, 19388999064, 19358571502, 19327486489, 19295740438, 19263329645, 19230250238, 19196498345, 19162069794,
  19126960253, 19091165218, 19054680003, 19017499729, 18979619311, 18941033441, 18901736577, 18861722921, 18820986469, 18779520831,
  18737319296, 18694374799, 18650679890, 18606226689, 18561006849, 18515011494, 18468231185, 18420655773, 18372274345, 18323075104,
  18273045213, 18222170609, 18170435718, 18117823106, 18064312956, 18009881427, 17955065533, 17899863570, 17844273806, 17788294501,
  17731985494, 17675374031, 17618365691, 17560958670, 17503146881, 17444932748, 17386314412, 17327289992, 17267857589, 17208010895,
  17147752361, 17087080026, 17025991909, 16964486007, 16902555776, 16840194586, 16777409479, 16714207582, 16650568284, 16586484726,
  16521973455, 16457027580, 16391649640, 16325861324, 16259626857, 16192939095, 16125800530, 16058218589, 15990181067, 15921685534,
  15852729522, 15783310553, 15713426107, 15643078739, 15572265899, 15500979834, 15429217888, 15356982649, 15284271428, 15211092146,
  15137431420, 15063270264, 14988616616, 14913467593, 14837913887, 14761781196, 14685149802, 14608016690, 14530378805, 14452233048,
  14373576278, 14294405310, 14214716915, 14134501914, 14053762892, 13972496477, 13890699248, 13808367734, 13725498413, 13642081518,
  13558119619, 13473609030, 13388546021, 13302926781, 13216740984, 13129991184, 13042673414, 12954783613, 12866317669, 12777271403,
  12687640566, 12597420838, 12506600900, 12415183220, 12323163255, 12230536381, 12137297893, 12043443004, 11949054615, 11854201099,
  11758701111, 11662564259, 11565770257, 11468313599, 11370204066, 11271420564, 11171957293, 11071903363, 10971157575, 10869713741,
  10767565578, 10664706641, 10561130367, 10456830071, 10351816042, 10246064110, 10139567144, 10032317820, 9924326684, 9815568047,
  9706034109, 9595735569, 9484645478, 9372813020, 9260191325, 9146752126, 9032486406, 8917384876, 8801438028, 8684656959,
  8567010745, 8448489091, 8329081442, 8208776904, 8087586772, 7965477018, 7842435769, 7718450819, 7593543893, 7467685822,
  7340811205, 7212960570, 7084107424, 6954214630, 6823308025, 6691327425, 6558308229, 6424176015, 6288951957, 6152607234,
  6015120992, 5876477290, 5736651820, 5595619069, 5453360101, 5309851241, 5165067947, 5018986447, 4871574381, 4722827660,
  4572690897, 4421132201, 4268117947, 4113612331, 3957577079, 3799972327, 3640754427, 3479877851, 3317293148, 3152958745,
  2986802638, 2818762871, 2648772236, 2476757007, 2302636258, 2126321288, 1947713210, 1766706073, 1583168306, 1396958346,
  1207913323, 1015842629, 820522311, 621678559, 418976013, 211987045, 0]

private def c172_out : List Nat :=
[0, 154080397, 307568067, 460462855, 612764613, 764473203, 915588495, 1066110368, 1216038711, 1365373423,
  1514114413, 1662261596, 1809814894, 1956774238, 2103139566, 2248910822, 2394087957, 2538670929, 2682659703, 2826054251,
  2968854550, 3111060584, 3252672342, 3393689820, 3534113019, 3673941947, 3813176615, 3951817041, 4089863248, 4227315264,
  4364173122, 4500436861, 4636106524, 4771182159, 4905663817, 5039551556, 5172845436, 5305545521, 5437651879, 5569164582,
  5700083705, 5830409328, 5960141532, 6089280403, 6217826029, 6345778501, 6473137914, 6599904365, 6726077954, 6851658783,
  6976646956, 7101042580, 7224845766, 7348056624, 7470675267, 7592701809, 7714136366, 7834979055, 7955229995, 8074889306,
  8193957109, 8312433526, 8430318679, 8547612692, 8664315689, 8780427795, 8895949134, 9010879832, 9125220013, 9238969802,
  9352129325, 9464698705, 9576678067, 9688067533, 9798867227, 9909077270, 10018697783, 10127728885, 10236170696, 10344023332,
  10451286909, 10557961540, 10664047338, 10769544413, 10874452872, 10978772822, 11082504369, 11185647623, 11288202689, 11390169672,
  11491548670, 11592339780, 11692543095, 11792158704, 11891186691, 11989627140, 12087480130, 12184745735, 12281424025, 12377515065,
  12473018914, 12567935626, 12662265251, 12756007832, 12849163407, 12941732007, 13033713659, 13125108382, 13215916190, 13306137089,
  13395771080, 13484818157, 13573278308, 13661151514, 13748437746, 13835136970, 13921249141, 14006774207, 14091712108, 14176062774,
  14259826126, 14343002075, 14425590524, 14507591365, 14589004480, 14669829741, 14750067009, 14829716135, 14908776956, 14987249300,
  15065132982, 15142427803, 15219133553, 15295250008, 15370776930, 15445714068, 15520061157, 15593817915, 15666984047, 15739559240,
  15811543167, 15882935482, 15953735822, 16023943807, 16093559038, 16162581096, 16231009543, 16298843920, 16366083746, 16432728520,
  16498777715, 16564230782, 16629087145, 16693346203, 16757007327, 16820069860, 16882533114, 16944396372, 17005658882, 17066319859,
  17126378480, 17185833885, 17244685172, 17302931396, 17360571566, 17417604642, 17474029531, 17529845083, 17585050086, 17639643260,
  17693623251, 17746988623, 17799737846, 17851869284, 17903381171, 17954274876, 18004551747, 18054213117, 18103260299, 18151694947,
  18199518863, 18246733291, 18293339457, 18339338544, 18384731742, 18429520224, 18473705144, 18517287640, 18560268806, 18602649743,
  18644431535, 18685615248, 18726201930, 18766192585, 18805588174, 18844389691, 18882598167, 18920214506, 18957239569, 18993674306,
  19029519623, 19064776435, 19099445777, 19133528471, 19167025292, 19199937026, 19232264496, 19264008450, 19295169619, 19325748713,
  19355746425, 19385163429, 19414000409, 19442258032, 19469936914, 19497037654, 19523560861, 19549507126, 19574877081, 19599671279,
  19623890157, 19647534196, 19670603859, 19693100132, 19715022983, 19736372846, 19757150136, 19777355246, 19796988551, 19816050404,
  19834541138, 19852461065, 19869810442, 19886589540, 19902798608, 19918437873, 19933507543, 19948007802, 19961938777, 19975300610,
  19988093419, 20000317301, 20011972329, 20023058517, 20033575893, 20043524462, 20052904205, 20061715080, 20069957020, 20077629934,
  20084733707, 20091268158, 20097233122, 20102628408, 20107453800, 20111709055, 20115393904, 20118508562, 20121053639, 20123028689,
  20124433323, 20125267036, 20125529296, 20125219629, 20124337441, 20122882109, 20120853532, 20118251019, 20115073849, 20111321269,
  20106992491, 20102086694, 20096603024, 20090540691, 20083898770, 20076676298, 20068872277, 20060485774, 20051515714, 20041960983,
  20031820534, 20021093170, 20009777988, 19997873816, 19985379326, 19972293145, 19958613854, 19944339986, 19929470148, 19914002775,
  19897936251, 19881268908, 19863999025, 19846124957, 19827644869, 19808556870, 19788859006, 19768549464, 19747626270, 19726087081,
  19703929804, 19681152204, 19657751843, 19633726448, 19609073408, 19583790335, 19557874420, 19531322994, 19504133237, 19476302223,
  19447826951, 19418704297, 19388931004, 19358503727, 19327419001, 19295673239, 19263262736, 19230183621, 19196432022, 19162003767,
  19126894523, 19091099787, 19054614873, 19017434901, 18979554787, 18940969223, 18901672666, 18861659320, 18820923179, 18779457854,
  18737256633, 18694312452, 18650617860, 18606164978, 18560945458, 18514950425, 18468170440, 18420595354, 18372214253, 18323015341,
  18272985781, 18222111509, 18170376951, 18117764674, 18064254860, 18009823669, 17955008113, 17899806488, 17844217062, 17788238095,
  17731929426, 17675318301, 17618310298, 17560903615, 17503092163, 17444878368, 17386260370, 17327236288, 17267804223, 17207957866,
  17147699669, 17087027672, 17025939892, 16964434328, 16902504435, 16840143582, 16777358813, 16714157254, 16650518293, 16586435073,
  16521924140, 16456978603, 16391601000, 16325813022, 16259578893, 16192891469, 16125753242, 16058171639, 15990134455, 15921639260,
  15852683586, 15783264955, 15713380847, 15643033816, 15572221314, 15500935587, 15429173979, 15356939078, 15284228195, 15211049251,
  15137388863, 15063228045, 14988574735, 14913426050, 14837872682, 14761740328, 14685109272, 14607976498, 14530338950, 14452193531,
  14373537099, 14294366469, 14214678412, 14134463749, 14053725065, 13972458987, 13890662096, 13808330920, 13725461936, 13642045379,
  13558083817, 13473573565, 13388510894, 13302891992, 13216706532, 13129957070, 13042639638, 12954750175, 12866284569, 12777238640,
  12687608141, 12597388751, 12506569150, 12415151808, 12323132180, 12230505644, 12137267494, 12043412943, 11949024892, 11854171714,
  11758672064, 11662535550, 11565741886, 11468285566, 11370176371, 11271393207, 11171930274, 11071876682, 10971131232, 10869687736,
  10767539911, 10664681312, 10561105376, 10456805417, 10351791726, 10246040131, 10139543503, 10032294517, 9924303719, 9815545420,
  9706011820, 9595713617, 9484623864, 9372791744, 9260170386, 9146731525, 9032466143, 8917364951, 8801418441, 8684637710,
  8566991833, 8448470516, 8329063205, 8208759004, 8087569210, 7965459793, 7842418881, 7718434269, 7593527681, 7467669948,
  7340795669, 7212945372, 7084092564, 6954200108, 6823293841, 6691313578, 6558294719, 6424162843, 6288939122, 6152594737,
  6015108833, 5876465469, 5736640337, 5595607924, 5453349294, 5309840772, 5165057815, 5018976653, 4871564925, 4722818542,
  4572682116, 4421123757, 4268109841, 4113604562, 3957569648, 3799965234, 3640747672, 3479871434, 3317287068, 3152953002,
  2986797233, 2818757803, 2648767506, 2476752614, 2302632203, 2126317571, 1947709831, 1766703032, 1583165603, 1396955981,
  1207911296, 1015840940, 820520959, 621677545, 418975337, 211986707, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 516 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 386 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 93765327 94492190 1000000 tailC_130_1024 386 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 246810307046 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    246810307046 * 726863 ^ 80 ≤ 3 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 3 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 516, (runPrimalTours 516 130 1024 80 (gsInitList180 516)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 516) (b := 130) (epsP := 1024) (s_sub_b := 386) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 93765327) (bp := 94492190) (p := 726863) (q := 1000000)
    (D := 1000000000) (A := 246810307046) (B := 3) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 516 170 44000 8 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 346) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 516 172 44000 14 c170_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 344) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 516 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 344) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 516 172 44000 23 c170_out = c172_out := by
  have ha0 : runPrimalTours 516 172 44000 14 c170_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 516 172 44000 23 c170_out = c172_out :=
    (congrArg (fun t => runPrimalTours 516 172 44000 t c170_out) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 516 172 44000 14 9 c170_out).trans
        ((congrArg (runPrimalTours 516 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 516 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 516 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 154080392 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 516 W14_D_FIN W14_EPS_172 (runCone 516 w14OuterCone c172_out) = 154080392 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 154080392 D24 (986871 * 986871) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 516 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 516 516 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 516 516 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 516, (gsSchedUQ24_180 516 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 516 w14OuterStages = (runPrimalTours 516 172 W14_EPS_172 23 (runPrimalTours 516 170 W14_EPS_172 8 (runPrimalTours 516 130 W14_EPS_PRE 80 (gsInitList180 516)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 516 w14OuterStages = (runPrimalTours 516 172 44000 23 (runPrimalTours 516 170 44000 8 (runPrimalTours 516 130 1024 80 (gsInitList180 516)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 516, (runPrimalTours 516 170 44000 8 (runPrimalTours 516 130 1024 80 (gsInitList180 516))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 8 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 516 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 516) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 516) (le_refl 516)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 516) (le_refl 516)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 154080392 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 516 W14_D_FIN W14_EPS_172
            (runCone 516 w14OuterCone (gsSchedUQ24_180 516 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 516 W14_D_FIN W14_EPS_172 (runCone 516 w14OuterCone c172_out) := hmono_n
      _ = 154080392 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((154080392 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((986871 * 986871 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
