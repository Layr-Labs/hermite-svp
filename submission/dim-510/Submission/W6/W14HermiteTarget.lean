import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 510` Hermite Multiplier (`gamma = 936351 / 10000 = 93.635100`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 170x8 -> 171x1 -> 172x23` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `152317140` (`gamma_exact = 93.635025 <= 93.635100`).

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
def W14_GAMMA_NUM : Nat := 936351
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 170 8 W14_EPS_172
  , .primal 171 1 W14_EPS_172
  , .primal 172 23 W14_EPS_172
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
[0, 1285676992, 2566302208, 3841875648, 5112397312, 6377867200, 7638285312, 8893651648, 10143966208, 11389228992,
  12629440000, 13864599232, 15094706688, 16319762368, 17539766272, 18754718400, 19964618752, 21169467328, 22369264128, 23564009152,
  24753702400, 25938343872, 27117933568, 28292471488, 29461957632, 30626392000, 31785774592, 32940105408, 34089384448, 35233611712,
  36372787200, 37506910912, 38635982848, 39760003008, 40878971392, 41992888000, 43101752832, 44205565888, 45304327168, 46398036672,
  47486694400, 48570300352, 49648854528, 50722356928, 51790807552, 52854206400, 53912553472, 54965848768, 56014092288, 57057284032,
  58095424000, 59128512192, 60156548608, 61179533248, 62197466112, 63210347200, 64218176512, 65220954048, 66218679808, 67211353792,
  68198976000, 69181546432, 70159065088, 71131531968, 72098947072, 73061310400, 74018621952, 74970881728, 75918089728, 76860245952,
  77797350400, 78729403072, 79656403968, 80578353088, 81495250432, 82407096000, 83313889792, 84215631808, 85112322048, 86003960512,
  86890547200, 87772082112, 88648565248, 89519996608, 90386376192, 91247704000, 92103980032, 92955204288, 93801376768, 94642497472,
  95478566400, 96309583552, 97135548928, 97956462528, 98772324352, 99583134400, 100388892672, 101189599168, 101985253888, 102775856832,
  103561408000, 104341907392, 105117355008, 105887750848, 106653094912, 107413387200, 108168627712, 108918816448, 109663953408, 110404038592,
  111139072000, 111869053632, 112593983488, 113313861568, 114028687872, 114738462400, 115443185152, 116142856128, 116837475328, 117527042752,
  118211558400, 118891022272, 119565434368, 120234794688, 120899103232, 121558360000, 122212564992, 122861718208, 123505819648, 124144869312,
  124778867200, 125407813312, 126031707648, 126650550208, 127264340992, 127873080000, 128476767232, 129075402688, 129668986368, 130257518272,
  130840998400, 131419426752, 131992803328, 132561128128, 133124401152, 133682622400, 134235791872, 134783909568, 135326975488, 135864989632,
  136397952000, 136925862592, 137448721408, 137966528448, 138479283712, 138986987200, 139489638912, 139987238848, 140479787008, 140967283392,
  141449728000, 141927120832, 142399461888, 142866751168, 143328988672, 143786174400, 144238308352, 144685390528, 145127420928, 145564399552,
  145996326400, 146423201472, 146845024768, 147261796288, 147673516032, 148080184000, 148481800192, 148878364608, 149269877248, 149656338112,
  150037747200, 150414104512, 150785410048, 151151663808, 151512865792, 151869016000, 152220114432, 152566161088, 152907155968, 153243099072,
  153573990400, 153899829952, 154220617728, 154536353728, 154847037952, 155152670400, 155453251072, 155748779968, 156039257088, 156324682432,
  156605056000, 156880377792, 157150647808, 157415866048, 157676032512, 157931147200, 158181210112, 158426221248, 158666180608, 158901088192,
  159130944000, 159355748032, 159575500288, 159790200768, 159999849472, 160204446400, 160403991552, 160598484928, 160787926528, 160972316352,
  161151654400, 161325940672, 161495175168, 161659357888, 161818488832, 161972568000, 162121595392, 162265571008, 162404494848, 162538366912,
  162667187200, 162790955712, 162909672448, 163023337408, 163131950592, 163235512000, 163334021632, 163427479488, 163515885568, 163599239872,
  163677542400, 163750793152, 163818992128, 163882139328, 163940234752, 163993278400, 164041270272, 164084210368, 164122098688, 164154935232,
  164182720000, 164205452992, 164223134208, 164235763648, 164243341312, 164245867200, 164243341312, 164235763648, 164223134208, 164205452992,
  164182720000, 164154935232, 164122098688, 164084210368, 164041270272, 163993278400, 163940234752, 163882139328, 163818992128, 163750793152,
  163677542400, 163599239872, 163515885568, 163427479488, 163334021632, 163235512000, 163131950592, 163023337408, 162909672448, 162790955712,
  162667187200, 162538366912, 162404494848, 162265571008, 162121595392, 161972568000, 161818488832, 161659357888, 161495175168, 161325940672,
  161151654400, 160972316352, 160787926528, 160598484928, 160403991552, 160204446400, 159999849472, 159790200768, 159575500288, 159355748032,
  159130944000, 158901088192, 158666180608, 158426221248, 158181210112, 157931147200, 157676032512, 157415866048, 157150647808, 156880377792,
  156605056000, 156324682432, 156039257088, 155748779968, 155453251072, 155152670400, 154847037952, 154536353728, 154220617728, 153899829952,
  153573990400, 153243099072, 152907155968, 152566161088, 152220114432, 151869016000, 151512865792, 151151663808, 150785410048, 150414104512,
  150037747200, 149656338112, 149269877248, 148878364608, 148481800192, 148080184000, 147673516032, 147261796288, 146845024768, 146423201472,
  145996326400, 145564399552, 145127420928, 144685390528, 144238308352, 143786174400, 143328988672, 142866751168, 142399461888, 141927120832,
  141449728000, 140967283392, 140479787008, 139987238848, 139489638912, 138986987200, 138479283712, 137966528448, 137448721408, 136925862592,
  136397952000, 135864989632, 135326975488, 134783909568, 134235791872, 133682622400, 133124401152, 132561128128, 131992803328, 131419426752,
  130840998400, 130257518272, 129668986368, 129075402688, 128476767232, 127873080000, 127264340992, 126650550208, 126031707648, 125407813312,
  124778867200, 124144869312, 123505819648, 122861718208, 122212564992, 121558360000, 120899103232, 120234794688, 119565434368, 118891022272,
  118211558400, 117527042752, 116837475328, 116142856128, 115443185152, 114738462400, 114028687872, 113313861568, 112593983488, 111869053632,
  111139072000, 110404038592, 109663953408, 108918816448, 108168627712, 107413387200, 106653094912, 105887750848, 105117355008, 104341907392,
  103561408000, 102775856832, 101985253888, 101189599168, 100388892672, 99583134400, 98772324352, 97956462528, 97135548928, 96309583552,
  95478566400, 94642497472, 93801376768, 92955204288, 92103980032, 91247704000, 90386376192, 89519996608, 88648565248, 87772082112,
  86890547200, 86003960512, 85112322048, 84215631808, 83313889792, 82407096000, 81495250432, 80578353088, 79656403968, 78729403072,
  77797350400, 76860245952, 75918089728, 74970881728, 74018621952, 73061310400, 72098947072, 71131531968, 70159065088, 69181546432,
  68198976000, 67211353792, 66218679808, 65220954048, 64218176512, 63210347200, 62197466112, 61179533248, 60156548608, 59128512192,
  58095424000, 57057284032, 56014092288, 54965848768, 53912553472, 52854206400, 51790807552, 50722356928, 49648854528, 48570300352,
  47486694400, 46398036672, 45304327168, 44205565888, 43101752832, 41992888000, 40878971392, 39760003008, 38635982848, 37506910912,
  36372787200, 35233611712, 34089384448, 32940105408, 31785774592, 30626392000, 29461957632, 28292471488, 27117933568, 25938343872,
  24753702400, 23564009152, 22369264128, 21169467328, 19964618752, 18754718400, 17539766272, 16319762368, 15094706688, 13864599232,
  12629440000, 11389228992, 10143966208, 8893651648, 7638285312, 6377867200, 5112397312, 3841875648, 2566302208, 1285676992,
  0]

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
[0, 184237937, 367756392, 550555343, 732634768, 913994645, 1094634952, 1274555666, 1453756765, 1632238226,
  1810000027, 1987042147, 2163364564, 2338967256, 2513850203, 2688013385, 2861456783, 3034180378, 3206184152, 3377468089,
  3548032172, 3717876387, 3887000719, 4055405155, 4223089684, 4390054294, 4556298977, 4721823724, 4886628528, 5050713383,
  5214078285, 5376723230, 5538648217, 5699853246, 5860338318, 6020103435, 6179148602, 6337473824, 6495079108, 6651964463,
  6808129899, 6963575428, 7118301063, 7272306818, 7425592710, 7578158756, 7730004976, 7881131390, 8031538019, 8181224887,
  8330192019, 8478439440, 8625967178, 8772775261, 8918863718, 9064232580, 9208881878, 9352811645, 9496021915, 9638512722,
  9780284101, 9921336088, 10061668721, 10201282036, 10340176072, 10478350868, 10615806462, 10752542894, 10888560203, 11023858430,
  11158437614, 11292297795, 11425439013, 11557861308, 11689564719, 11820549284, 11950815043, 12080362033, 12209190291, 12337299853,
  12464690755, 12591363030, 12717316712, 12842551832, 12967068420, 13090866505, 13213946113, 13336307268, 13457949993, 13578874308,
  13699080231, 13818567777, 13937336958, 14055387783, 14172720258, 14289334386, 14405230166, 14520407593, 14634866657, 14748607346,
  14861629642, 14973933522, 15085518958, 15196385918, 15306534362, 15415964246, 15524675518, 15632668121, 15739941990, 15846497053,
  15952333230, 16057450432, 16161848563, 16265527516, 16368487176, 16470727416, 16572248098, 16673049074, 16773130183, 16872491250,
  16971132086, 17069052487, 17166252233, 17262731086, 17358488825, 17453525248, 17547840171, 17641433425, 17734304858, 17826454333,
  17917881735, 18008586958, 18098569911, 18187830518, 18276368716, 18364184458, 18451277708, 18537648443, 18623296654, 18708222343,
  18792425524, 18875906221, 18958664471, 19040700320, 19122013825, 19202605053, 19282474079, 19361620988, 19440045874, 19517748839,
  19594729993, 19670989454, 19746527346, 19821343801, 19895438957, 19968812959, 20041465957, 20113398108, 20184609572, 20255100515,
  20324871107, 20393921522, 20462251938, 20529862537, 20596753509, 20662925055, 20728377379, 20793110685, 20857125180, 20920421068,
  20982998557, 21044857852, 21105999158, 21166422685, 21226128641, 21285117232, 21343388662, 21400943131, 21457780837, 21513901974,
  21569306734, 21623995304, 21677967868, 21731224603, 21783765683, 21835591275, 21886701542, 21937096641, 21986776721, 22035741928,
  22083992401, 22131528271, 22178349661, 22224456684, 22269849445, 22314528038, 22358492549, 22401743052, 22444279610, 22486102274,
  22527211084, 22567606068, 22607287240, 22646254601, 22684508139, 22722047828, 22758873626, 22794985474, 22830383299, 22865067009,
  22899036495, 22932291630, 22964832268, 22996658243, 23027769370, 23058165441, 23087846227, 23116811476, 23145060913, 23172594238,
  23199411125, 23225511222, 23250894150, 23275559500, 23299506835, 23322735686, 23345245554, 23367035904, 23388106167, 23408455737,
  23428083969, 23446990179, 23465173639, 23482633579, 23499369181, 23515379580, 23530663860, 23545221049, 23559050118, 23572149979,
  23584519478, 23596157392, 23607062425, 23617233203, 23626668267, 23635366065, 23643324947, 23650543151, 23657018796, 23662749864,
  23667734187, 23671969420, 23675453008, 23678187074, 23680173786, 23681415193, 23681913180, 23681669680, 23680686589, 23678966486,
  23676510590, 23673320726, 23669398685, 23664746218, 23659365040, 23653256828, 23646423222, 23638865825, 23630586157, 23621585746,
  23611866082, 23601428617, 23590274766, 23578405906, 23565823328, 23552528332, 23538522181, 23523806100, 23508381274, 23492248800,
  23475409786, 23457865301, 23439616375, 23420663998, 23401009121, 23380652655, 23359595469, 23337838341, 23315382060, 23292227374,
  23268374992, 23243825579, 23218579758, 23192638787, 23166004439, 23138677078, 23110657141, 23081944903, 23052540597, 23022444528,
  22991656837, 22960177619, 22928007654, 22895146938, 22861595419, 22827352997, 22792419524, 22756794802, 22720478584, 22683470702,
  22645770806, 22607378493, 22568293306, 22528514873, 22488042628, 22446875950, 22405014303, 22362456950, 22319203537, 22275253352,
  22230605472, 22185258912, 22139212622, 22092465488, 22045016489, 21996864376, 21948007828, 21898445455, 21848175794, 21797197479,
  21745508894, 21693108343, 21639994051, 21586164422, 21531617649, 21476351437, 21420363818, 21363652638, 21306215473, 21248050117,
  21189153917, 21129524514, 21069158995, 21008054632, 20946208496, 20883617521, 20820278543, 20756188234, 20691343097, 20625739516,
  20559373721, 20492241782, 20424339617, 20355662928, 20286207417, 20215968396, 20144940966, 20073120008, 20000500168, 19927075839,
  19852841152, 19777789947, 19701915762, 19625211806, 19547671021, 19469285851, 19390048321, 19309950004, 19228981971, 19147134741,
  19064398226, 18980761658, 18896213539, 18810741451, 18724331987, 18636970598, 18548641386, 18459326865, 18369007594, 18277661729,
  18185264359, 18091785788, 17997831568, 17903409622, 17808506571, 17713103431, 17617208143, 17520817826, 17424023176, 17326649892,
  17228778261, 17130405270, 17031527867, 16932142957, 16832247401, 16731838017, 16630911580, 16529458914, 16427482607, 16324979291,
  16221945548, 16118377911, 16014272861, 15909620635, 15804423806, 15698678693, 15592381570, 15485528629, 15378109547, 15270126885,
  15161576677, 15052454869, 14942757352, 14832479951, 14721618422, 14610168450, 14498118720, 14385471705, 14272222867, 14158367587,
  14043901165, 13928818820, 13813203458, 13697123457, 13580397479, 13463035136, 13345016149, 13226335018, 13107001530, 12986994596,
  12866308424, 12745032130, 12623064522, 12500399419, 12377030545, 12252951462, 12128155615, 12002636327, 11876403895, 11749434156,
  11621719989, 11493254078, 11364046978, 11234073009, 11103324380, 10971811800, 10839508331, 10706463166, 10572629446, 10437978915,
  10302502568, 10166191127, 10029035096, 9891045585, 9752191683, 9612463108, 9471849320, 9330339438, 9187944774, 9044631314,
  8900387201, 8755200247, 8609092194, 8462033892, 8313959958, 8164910941, 8014860367, 7863771122, 7711669065, 7558494036,
  7404281459, 7248956939, 7092541677, 6935006881, 6776331728, 6616500309, 6455488349, 6293270372, 6129827481, 5965136041,
  5799171552, 5631910290, 5463319944, 5293396478, 5122084561, 4949352364, 4775166329, 4599490722, 4422287348, 4243516427,
  4063134405, 3881095855, 3697351440, 3511859712, 3324548808, 3135356930, 2944217049, 2751055644, 2555792024, 2358337765,
  2158594305, 1956456084, 1751792007, 1544461109, 1334301288, 1121122958, 904703599, 684771549, 460995031, 232953578,
  0]

private def eVec130 : List Nat :=
[0, 9097562, 18163970, 27198963, 36202281, 45173666, 54112862, 63019616, 71893676, 80734793,
  89542721, 98317215, 107058032, 115764932, 124437677, 133076032, 141679763, 150248639, 158782430, 167280912,
  175743858, 184171047, 192562259, 200917277, 209235885, 217517871, 225763024, 233971135, 242141999, 250275411,
  258371171, 266429079, 274448938, 282430553, 290373733, 298278288, 306144029, 313970771, 321758332, 329506529,
  337215186, 344884125, 352513173, 360102158, 367650910, 375159263, 382627051, 390054111, 397440284, 404785411,
  412089336, 419351906, 426572969, 433752377, 440889981, 447985637, 455039204, 462050539, 469019506, 475945968,
  482829792, 489670846, 496469000, 503224128, 509936104, 516604805, 523230111, 529811902, 536350063, 542844478,
  549295036, 555701627, 562064141, 568382474, 574656520, 580886179, 587071350, 593211936, 599307841, 605358970,
  611365233, 617326540, 623242802, 629113934, 634939853, 640720477, 646455725, 652145520, 657789786, 663388449,
  668941436, 674448679, 679910107, 685325656, 690695260, 696018857, 701296386, 706527788, 711713006, 716851985,
  721944670, 726991012, 731990958, 736944462, 741851477, 746711959, 751525864, 756293151, 761013782, 765687718,
  770314923, 774895364, 779429007, 783915821, 788355778, 792748849, 797095009, 801394233, 805646498, 809851784,
  814010070, 818121338, 822185573, 826202758, 830172883, 834095938, 837971918, 841800818, 845582639, 849317384,
  853005057, 856645666, 860239222, 863785739, 867285232, 870737719, 874143221, 877501762, 880813367, 884078065,
  887295885, 890466861, 893591028, 896668422, 899699084, 902683055, 905620378, 908511100, 911355269, 914152934,
  916904146, 919608961, 922267434, 924879623, 927445586, 929965386, 932439085, 934866749, 937248443, 939584237,
  941874200, 944118404, 946316923, 948469830, 950577202, 952639118, 954655656, 956626898, 958552925, 960433822,
  962269674, 964060567, 965806588, 967507827, 969164375, 970776323, 972343763, 973866791, 975345500, 976779989,
  978170353, 979516693, 980819107, 982077697, 983292564, 984463812, 985591544, 986675866, 987716882, 988714701,
  989669429, 990581175, 991450050, 992276162, 993059624, 993800548, 994499046, 995155231, 995769219, 996341125,
  996871063, 997359152, 997805507, 998210247, 998573491, 998895358, 999175967, 999415439, 999613895, 999771457,
  999888247, 999964386, 1000000000, 999995211, 999950144, 999864922, 999739673, 999574520, 999369591, 999125011,
  998840908, 998517408, 998154640, 997752731, 997311810, 996832006, 996313447, 995756263, 995160584, 994526540,
  993854260, 993143875, 992395517, 991609316, 990785403, 989923909, 989024967, 988088709, 987115265, 986104769,
  985057353, 983973150, 982852292, 981694911, 980501142, 979271116, 978004968, 976702830, 975364836, 973991119,
  972581813, 971137051, 969656967, 968141832, 966591917, 965007489, 963388813, 961736152, 960049769, 958329922,
  956576869, 954790865, 952972164, 951121018, 949237675, 947322384, 945375391, 943396938, 941387269, 939346623,
  937275239, 935173353, 933041199, 930879011, 928687020, 926465454, 924214541, 921934508, 919625578, 917287973,
  914921914, 912527620, 910105307, 907655193, 905177489, 902672410, 900140164, 897580961, 894995010, 892382514,
  889743679, 887078706, 884387798, 881671154, 878928971, 876161446, 873368775, 870551149, 867708762, 864841804,
  861950464, 859034929, 856095386, 853132018, 850145011, 847134544, 844100800, 841043956, 837964191, 834861680,
  831736600, 828589123, 825419421, 822227666, 819014028, 815778674, 812521772, 809243487, 805943984, 802623426,
  799281975, 795919792, 792537037, 789133867, 785710439, 782266910, 778803434, 775320164, 771817253, 768294852,
  764753111, 761192178, 757612201, 754013327, 750395701, 746759467, 743104768, 739431747, 735740544, 732031299,
  728304152, 724559239, 720796697, 717016662, 713219269, 709404651, 705572941, 701724269, 697858767, 693976564,
  690077789, 686162568, 682231029, 678283296, 674319495, 670339750, 666344182, 662332913, 658306065, 654263757,
  650206108, 646133236, 642045258, 637942290, 633824448, 629691846, 625544597, 621382815, 617206611, 613016096,
  608811380, 604592572, 600359781, 596113114, 591852678, 587578579, 583290923, 578989812, 574675351, 570347643,
  566006789, 561652891, 557298993, 552945095, 548591197, 544237299, 539883401, 535529503, 531175605, 526821707,
  522467809, 518113911, 513760013, 509406115, 505052217, 500698319, 496344421, 491990523, 487636625, 483282727,
  478928829, 474574931, 470221033, 465867135, 461513237, 457159339, 452805441, 448451543, 444097645, 439743747,
  435389849, 431035951, 426682053, 422328155, 417974257, 413620359, 409266461, 404912563, 400558665, 396204767,
  391850869, 387496971, 383143073, 378789175, 374435277, 370081379, 365727481, 361373583, 357019685, 352665787,
  348311889, 343957991, 339604093, 335250195, 330896297, 326542399, 322188501, 317834603, 313480705, 309126807,
  304772909, 300419011, 296065113, 291711215, 287357317, 283003419, 278649521, 274295623, 269941725, 265587827,
  261233929, 256880031, 252526133, 248172235, 243818337, 239464439, 235110541, 230756643, 226402745, 222048847,
  217694949, 213341051, 208987152, 204633253, 200279354, 195925455, 191571556, 187217657, 182863758, 178509859,
  174155960, 169802061, 165448162, 161094263, 156740364, 152386465, 148032566, 143678667, 139324768, 134970869,
  130616970, 126263071, 121909172, 117555273, 113201374, 108847475, 104493576, 100139677, 95785778, 91431879,
  87077980, 82724081, 78370182, 74016283, 69662384, 65308485, 60954586, 56600687, 52246788, 47892889,
  43538990, 39185091, 34831192, 30477293, 26123394, 21769495, 17415596, 13061697, 8707798, 4353899,
  0]

private def u130 : List Nat :=
[0, 184237938, 367756393, 550555344, 732634769, 913994646, 1094634953, 1274555667, 1453756766, 1632238227,
  1810000028, 1987042148, 2163364565, 2338967257, 2513850204, 2688013386, 2861456784, 3034180379, 3206184153, 3377468090,
  3548032173, 3717876388, 3887000720, 4055405156, 4223089685, 4390054295, 4556298978, 4721823725, 4886628529, 5050713384,
  5214078286, 5376723231, 5538648218, 5699853247, 5860338319, 6020103436, 6179148603, 6337473825, 6495079109, 6651964464,
  6808129900, 6963575429, 7118301064, 7272306819, 7425592711, 7578158757, 7730004977, 7881131391, 8031538020, 8181224888,
  8330192020, 8478439441, 8625967179, 8772775262, 8918863719, 9064232581, 9208881879, 9352811646, 9496021916, 9638512723,
  9780284102, 9921336089, 10061668722, 10201282038, 10340176074, 10478350870, 10615806464, 10752542896, 10888560205, 11023858432,
  11158437616, 11292297797, 11425439015, 11557861310, 11689564721, 11820549286, 11950815045, 12080362035, 12209190293, 12337299855,
  12464690757, 12591363032, 12717316714, 12842551834, 12967068422, 13090866507, 13213946115, 13336307270, 13457949995, 13578874310,
  13699080233, 13818567779, 13937336960, 14055387785, 14172720260, 14289334388, 14405230168, 14520407595, 14634866659, 14748607348,
  14861629644, 14973933524, 15085518960, 15196385920, 15306534364, 15415964248, 15524675520, 15632668123, 15739941992, 15846497055,
  15952333232, 16057450434, 16161848565, 16265527518, 16368487178, 16470727418, 16572248100, 16673049076, 16773130185, 16872491252,
  16971132088, 17069052489, 17166252235, 17262731088, 17358488827, 17453525250, 17547840173, 17641433427, 17734304860, 17826454335,
  17917881737, 18008586960, 18098569913, 18187830520, 18276368718, 18364184460, 18451277710, 18537648445, 18623296656, 18708222345,
  18792425526, 18875906223, 18958664473, 19040700322, 19122013827, 19202605055, 19282474081, 19361620990, 19440045876, 19517748841,
  19594729995, 19670989456, 19746527348, 19821343803, 19895438959, 19968812961, 20041465959, 20113398110, 20184609574, 20255100517,
  20324871109, 20393921524, 20462251940, 20529862539, 20596753511, 20662925057, 20728377381, 20793110687, 20857125182, 20920421070,
  20982998559, 21044857854, 21105999160, 21166422687, 21226128643, 21285117234, 21343388664, 21400943133, 21457780839, 21513901976,
  21569306736, 21623995306, 21677967870, 21731224605, 21783765685, 21835591277, 21886701544, 21937096643, 21986776723, 22035741930,
  22083992403, 22131528273, 22178349663, 22224456686, 22269849447, 22314528040, 22358492551, 22401743054, 22444279612, 22486102276,
  22527211086, 22567606070, 22607287242, 22646254603, 22684508141, 22722047830, 22758873628, 22794985476, 22830383301, 22865067011,
  22899036497, 22932291632, 22964832270, 22996658245, 23027769372, 23058165443, 23087846229, 23116811478, 23145060915, 23172594240,
  23199411127, 23225511224, 23250894152, 23275559502, 23299506837, 23322735688, 23345245556, 23367035906, 23388106169, 23408455739,
  23428083971, 23446990181, 23465173641, 23482633581, 23499369183, 23515379582, 23530663862, 23545221051, 23559050120, 23572149981,
  23584519480, 23596157394, 23607062427, 23617233205, 23626668269, 23635366067, 23643324949, 23650543153, 23657018798, 23662749866,
  23667734189, 23671969422, 23675453010, 23678187076, 23680173788, 23681415195, 23681913182, 23681669682, 23680686591, 23678966488,
  23676510592, 23673320728, 23669398687, 23664746220, 23659365042, 23653256830, 23646423224, 23638865827, 23630586159, 23621585748,
  23611866084, 23601428619, 23590274768, 23578405908, 23565823330, 23552528334, 23538522183, 23523806102, 23508381276, 23492248802,
  23475409788, 23457865303, 23439616377, 23420664000, 23401009123, 23380652657, 23359595471, 23337838343, 23315382062, 23292227376,
  23268374994, 23243825581, 23218579760, 23192638789, 23166004441, 23138677080, 23110657143, 23081944905, 23052540599, 23022444530,
  22991656839, 22960177621, 22928007656, 22895146940, 22861595421, 22827352999, 22792419526, 22756794804, 22720478586, 22683470704,
  22645770808, 22607378495, 22568293308, 22528514875, 22488042630, 22446875952, 22405014305, 22362456952, 22319203539, 22275253354,
  22230605474, 22185258914, 22139212624, 22092465490, 22045016491, 21996864378, 21948007830, 21898445457, 21848175796, 21797197481,
  21745508896, 21693108345, 21639994053, 21586164424, 21531617651, 21476351439, 21420363820, 21363652640, 21306215475, 21248050119,
  21189153919, 21129524516, 21069158997, 21008054634, 20946208498, 20883617523, 20820278545, 20756188236, 20691343099, 20625739518,
  20559373723, 20492241784, 20424339619, 20355662930, 20286207419, 20215968398, 20144940968, 20073120010, 20000500170, 19927075841,
  19852841154, 19777789949, 19701915764, 19625211808, 19547671023, 19469285853, 19390048323, 19309950006, 19228981973, 19147134743,
  19064398228, 18980761660, 18896213541, 18810741453, 18724331989, 18636970600, 18548641388, 18459326867, 18369007596, 18277661731,
  18185264361, 18091785790, 17997831570, 17903409624, 17808506573, 17713103433, 17617208145, 17520817828, 17424023178, 17326649894,
  17228778263, 17130405272, 17031527869, 16932142959, 16832247403, 16731838019, 16630911581, 16529458915, 16427482608, 16324979292,
  16221945549, 16118377912, 16014272862, 15909620636, 15804423807, 15698678694, 15592381571, 15485528630, 15378109548, 15270126886,
  15161576678, 15052454870, 14942757353, 14832479952, 14721618423, 14610168451, 14498118721, 14385471706, 14272222868, 14158367588,
  14043901166, 13928818821, 13813203459, 13697123458, 13580397480, 13463035137, 13345016150, 13226335019, 13107001531, 12986994597,
  12866308425, 12745032131, 12623064523, 12500399420, 12377030546, 12252951463, 12128155616, 12002636328, 11876403896, 11749434157,
  11621719990, 11493254079, 11364046979, 11234073010, 11103324381, 10971811801, 10839508332, 10706463167, 10572629447, 10437978916,
  10302502569, 10166191128, 10029035097, 9891045586, 9752191684, 9612463109, 9471849321, 9330339439, 9187944775, 9044631315,
  8900387202, 8755200248, 8609092195, 8462033893, 8313959959, 8164910942, 8014860368, 7863771123, 7711669066, 7558494037,
  7404281460, 7248956940, 7092541678, 6935006882, 6776331729, 6616500310, 6455488350, 6293270373, 6129827482, 5965136042,
  5799171553, 5631910291, 5463319945, 5293396479, 5122084562, 4949352365, 4775166330, 4599490723, 4422287349, 4243516428,
  4063134406, 3881095856, 3697351441, 3511859713, 3324548809, 3135356931, 2944217050, 2751055645, 2555792025, 2358337766,
  2158594306, 1956456085, 1751792008, 1544461110, 1334301289, 1121122959, 904703600, 684771550, 460995032, 232953579,
  0]

private def c170_out : List Nat :=
[0, 154052529, 307505096, 460357530, 612609670, 764261364, 915312471, 1065762862, 1215612417, 1364861024,
  1513508579, 1661554987, 1809000159, 1955844016, 2102086485, 2247727501, 2392767007, 2537204952, 2681041292, 2824275991,
  2966909018, 3108940350, 3250369969, 3391197865, 3531424032, 3671048472, 3810071190, 3948492199, 4086311517, 4223529168,
  4360145182, 4496159593, 4631572440, 4766383767, 4900593622, 5034202059, 5167209135, 5299614911, 5431419453, 5562622830,
  5693225116, 5823226387, 5952626723, 6081426208, 6209624930, 6337222979, 6464220448, 6590617434, 6716414035, 6841610353,
  6966206494, 7090202565, 7213598674, 7336394931, 7458591449, 7580188343, 7701185729, 7821583724, 7941382448, 8060582021,
  8179182565, 8297184202, 8414587056, 8531391251, 8647596912, 8763204165, 8878213134, 8992623946, 9106436727, 9219651602,
  9332268698, 9444288139, 9555710050, 9666534555, 9776761778, 9886391842, 9995424868, 10103860976, 10211700286, 10318942915,
  10425588979, 10531638592, 10637091867, 10741948914, 10846209844, 10949874772, 11052943809, 11155417063, 11257294640, 11358576642,
  11459263167, 11559354310, 11658850161, 11757750810, 11856056343, 11953766840, 12050882377, 12147403025, 12243328851, 12338659915,
  12433396273, 12527537976, 12621085068, 12714037587, 12806395567, 12898159035, 12989328010, 13079902507, 13169882532, 13259268088,
  13348059169, 13436255763, 13523857849, 13610865399, 13697278375, 13783096733, 13868320420, 13952949372, 14036983518, 14120422775,
  14203267053, 14285516251, 14367170258, 14448228951, 14528692199, 14608559858, 14687831773, 14766507777, 14844587691, 14922071323,
  14998958468, 15075248907, 15150942409, 15226038727, 15300537601, 15374438754, 15447741895, 15520446717, 15592552896, 15664060091,
  15734967943, 15805276075, 15874984091, 15944091575, 16012598091, 16080503182, 16147806371, 16214507157, 16280605014, 16346099394,
  16410989722, 16475275397, 16538955789, 16602030239, 16664498059, 16726358529, 16787610895, 16848254368, 16908288121, 16967711289,
  17026522964, 17084722196, 17142307986, 17199279285, 17255634992, 17311373945, 17366494921, 17420996628, 17474877697, 17528136674,
  17580772012, 17632782055, 17684165014, 17734922297, 17785055293, 17834565734, 17883455504, 17931725919, 17979378277, 18026413832,
  18072833847, 18118639564, 18163832208, 18208412986, 18252383059, 18295743598, 18338495754, 18380640660, 18422179430, 18463113134,
  18503442796, 18543169476, 18582294268, 18620818141, 18658742016, 18696066906, 18732793778, 18768923609, 18804457496, 18839396321,
  18873740917, 18907492129, 18940650838, 18973217850, 19005193952, 19036579911, 19067376474, 19097584371, 19127204342, 19156237106,
  19184683335, 19212543679, 19239818800, 19266509341, 19292615988, 19318139343, 19343079894, 19367438171, 19391214686, 19414410481,
  19437025566, 19459060423, 19480515514, 19501391280, 19521688142, 19541406498, 19560546728, 19579109188, 19597094179, 19614502015,
  19631332990, 19647587374, 19663265416, 19678367342, 19692893321, 19706843534, 19720218141, 19733017278, 19745241059, 19756889535,
  19767962773, 19778460815, 19788383680, 19797731362, 19806503831, 19814701032, 19822322885, 19829369244, 19835839978, 19841734930,
  19847053917, 19851796729, 19855963129, 19859553370, 19862568105, 19865006917, 19866869447, 19868155220, 19868863730, 19868994532,
  19868547061, 19867520719, 19865915436, 19863730549, 19860965361, 19857619142, 19853691129, 19849180525, 19844086498, 19838408281,
  19832144970, 19825295625, 19817859266, 19809834984, 19801221722, 19792018384, 19782223943, 19771837220, 19760857333, 19749283128,
  19737113292, 19724346467, 19710981248, 19697016183, 19682449893, 19667280825, 19651507376, 19635127889, 19618140653, 19600544034,
  19582336207, 19563515288, 19544079332, 19524026533, 19503354925, 19482062169, 19460146177, 19437604718, 19414435355, 19390635819,
  19366203499, 19341136007, 19315430533, 19289084407, 19262094806, 19234458799, 19206173381, 19177235420, 19147641653, 19117388725,
  19086473160, 19054891360, 19022639607, 18989714016, 18956110699, 18921825466, 18886853964, 18851191668, 18814833869, 18777775660,
  18740011929, 18701537336, 18662346307, 18622433008, 18581791395, 18540415036, 18498297173, 18455430693, 18411808089, 18367421424,
  18322262285, 18276321727, 18229590235, 18182057575, 18133712742, 18084543835, 18034537905, 17983680759, 17931956679, 17879348065,
  17825834906, 17771393123, 17716563539, 17661344414, 17605795587, 17549944304, 17493696144, 17437049304, 17379997695, 17322543742,
  17264685586, 17206421347, 17147749124, 17088662610, 17029164256, 16969252101, 16908924164, 16848178443, 16787008392, 16725407382,
  16663382455, 16600940738, 16538061620, 16474738242, 16410987151, 16346801456, 16282183696, 16217155560, 16151681273, 16085753691,
  16019375306, 15952553545, 15885276203, 15817540850, 15749345018, 15680686229, 15611561963, 15541974775, 15471922115, 15401396230,
  15330394464, 15258919405, 15186968365, 15114549263, 15041648718, 14968247742, 14894354275, 14819965432, 14745171907, 14669799396,
  14593928182, 14517555250, 14440677545, 14363291968, 14285395378, 14206984590, 14128056375, 14048601554, 13968622712, 13888116477,
  13807079428, 13725508095, 13643398954, 13560742239, 13477540520, 13393790111, 13309487283, 13224628223, 13139202606, 13053212987,
  12966655397, 12879525777, 12791820014, 12703533928, 12614663271, 12525203723, 12435143965, 12344486465, 12253226680, 12161359986,
  12068881678, 11975786969, 11882158760, 11788065424, 11693325617, 11597948945, 11501915123, 11405218646, 11307869294, 11209845972,
  11111142881, 11011849131, 10911863523, 10811179869, 10709791886, 10607693129, 10504877035, 10401336919, 10297083070, 10192091318,
  10086354533, 9979865389, 9872634433, 9764635976, 9655862218, 9546323858, 9435993948, 9324921670, 9213060155, 9100381136,
  8986875596, 8872534247, 8757347579, 8641326690, 8524440656, 8406679182, 8288031713, 8168487355, 8048057404, 7926707830,
  7804426761, 7681201991, 7557055245, 7431957355, 7305842918, 7178752463, 7050659497, 6921526883, 6791380458, 6660160038,
  6527901022, 6394528988, 6260065110, 6124480567, 5987754506, 5849870984, 5710805695, 5570533124, 5429034336, 5286285656,
  5142262542, 4996941222, 4850289336, 4702302795, 4552926212, 4402127696, 4249873623, 4096128187, 3940853116, 3784008544,
  3625550824, 3465434428, 3303609905, 3140035682, 2974639755, 2807360168, 2638129713, 2466874664, 2293514095, 2117959305,
  1940111407, 1759864451, 1577086864, 1391637084, 1203352242, 1012041728, 817481590, 619398018, 417455652, 211226864,
  0]

private def c171_out : List Nat :=
[0, 153620735, 306643588, 459068397, 610895008, 762123279, 912753079, 1062784286, 1212216787, 1361050475,
  1509285253, 1656921030, 1803957725, 1950395262, 2096233574, 2241472601, 2386112290, 2530152594, 2673593474, 2816434897,
  2958676836, 3100319270, 3241362186, 3381805575, 3521649435, 3660893769, 3799538586, 3937583900, 4075029732, 4211876108,
  4348123058, 4483770618, 4618818828, 4753267732, 4887117380, 5020367825, 5153019125, 5285071341, 5416524538, 5547378785,
  5677634155, 5807290723, 5936348569, 6064807776, 6192668430, 6319930620, 6446594438, 6572659978, 6698127337, 6822996616,
  6947267918, 7070941346, 7194017006, 7316495005, 7438375454, 7559658464, 7680344148, 7800432620, 7919923995, 8038818391,
  8157115925, 8274816715, 8391920881, 8508428542, 8624339819, 8739654833, 8854373704, 8968496553, 9082023501, 9194954669,
  9307290176, 9419030143, 9530174688, 9640723930, 9750677986, 9860036972, 9968801004, 10076970196, 10184544660, 10291524507,
  10397909846, 10503700785, 10608897428, 10713499882, 10817508255, 10920922654, 11023743183, 11125969941, 11227603025, 11328642529,
  11429088542, 11528941149, 11628200435, 11726866480, 11824939360, 11922419146, 12019305904, 12115599695, 12211300575, 12306408595,
  12400923800, 12494846230, 12588175918, 12680912893, 12773057176, 12864608783, 12955567723, 13045933999, 13135707607, 13224888538,
  13313476774, 13401472291, 13488875055, 13575685024, 13661902150, 13747526374, 13832557629, 13916995839, 14000840918, 14084092770,
  14166751291, 14248816365, 14330287866, 14411165657, 14491449592, 14571139511, 14650235244, 14728736607, 14806643405, 14883955429,
  14960672457, 15036794253, 15112320568, 15187251138, 15261585684, 15335323911, 15408465508, 15481010149, 15552957489, 15624307167,
  15695058802, 15765211996, 15834766331, 15903721368, 15972076649, 16039831693, 16106985997, 16173539034, 16239490253, 16304839078,
  16369584905, 16433727104, 16497265015, 16560197948, 16622525182, 16684245963, 16745359500, 16805864967, 16865761498, 16925048185,
  16983724078, 17041788179, 17099239440, 17156076760, 17212298980, 17267904878, 17322893163, 17377262468, 17431011344, 17484138247,
  17536641524, 17588519391, 17639773238, 17690404436, 17740414698, 17789805887, 17838579302, 17886736224, 17934277891, 17981205549,
  18027520424, 18073223726, 18118316644, 18162800326, 18206675926, 18249944580, 18292607406, 18334665503, 18376119927, 18416971688,
  18457221831, 18496871437, 18535921459, 18574372806, 18612226478, 18649483429, 18686144621, 18722211139, 18757683851, 18792563579,
  18826851154, 18860547447, 18893653250, 18926169339, 18958096469, 18989435378, 19020186783, 19050351412, 19079929975, 19108923132,
  19137331524, 19165155802, 19192396598, 19219054588, 19245130364, 19270624405, 19295537233, 19319869349, 19343621783, 19366794539,
  19389388090, 19411402890, 19432839371, 19453697945, 19473979004, 19493682918, 19512810035, 19531360650, 19549335069, 19566733578,
  19583556440, 19599803898, 19615476171, 19630573421, 19645095823, 19659043530, 19672416673, 19685215358, 19697439632, 19709089556,
  19720165167, 19730666478, 19740593479, 19749946134, 19758724384, 19766928144, 19774557264, 19781611608, 19788091016, 19793995300,
  19799324247, 19804077618, 19808255658, 19811859011, 19814887258, 19817340038, 19819216873, 19820517256, 19821240739, 19821386756,
  19820954708, 19819944521, 19818355531, 19816187040, 19813438318, 19810108601, 19806197093, 19801702961, 19796625439, 19790963623,
  19784716574, 19777883313, 19770462931, 19762454374, 19753856546, 19744668423, 19734888827, 19724516877, 19713551420, 19701991147,
  19689834703, 19677080687, 19663727649, 19649774214, 19635218834, 19620059910, 19604295790, 19587924768, 19570945214, 19553355309,
  19535153175, 19516336874, 19496904605, 19476854408, 19456183953, 19434891159, 19412973802, 19390429455, 19367255856, 19343450405,
  19319010722, 19293934008, 19268217603, 19241858694, 19214854363, 19187201616, 19158897334, 19129938266, 19100321071, 19070042289,
  19039098335, 19007485508, 18975199938, 18942237754, 18908594784, 18874266694, 18839248978, 18803536948, 18767125719, 18730010201,
  18692185080, 18653644805, 18614383570, 18574395358, 18533673768, 18492212072, 18450003191, 18407039654, 18363313561, 18318816540,
  18273539689, 18227473539, 18180607907, 18132931842, 18084433503, 18035100005, 17984917229, 17933869536, 17881939418, 17829106968,
  17775348235, 17721203433, 17666670830, 17611748686, 17556496840, 17500942537, 17444991357, 17388641497, 17331886868, 17274729896,
  17217168721, 17159201462, 17100826219, 17042036685, 16982835311, 16923220137, 16863189180, 16802740439, 16741867369, 16680563339,
  16618835393, 16556690657, 16494108519, 16431082121, 16367628011, 16303739296, 16239418516, 16174687361, 16109510055, 16043879454,
  15977798049, 15911273269, 15844292908, 15776854536, 15708955684, 15640593875, 15571766590, 15502476382, 15432720703, 15362491799,
  15291787014, 15220608936, 15148954876, 15076832755, 15004229190, 14931125194, 14857528707, 14783436845, 14708940300, 14633864769,
  14558290535, 14482214584, 14405633859, 14328545263, 14250945654, 14172831847, 14094200612, 14015042772, 13935360910, 13855151655,
  13774411586, 13693137233, 13611325072, 13528965338, 13446060599, 13362607170, 13278601322, 13194039243, 13108910606, 13023217967,
  12936957357, 12850124717, 12762715934, 12674726828, 12586153152, 12496990584, 12407227806, 12316867286, 12225904481, 12134334767,
  12042153439, 11949355711, 11856024483, 11762228128, 11667785301, 11572705609, 11476968768, 11380569271, 11283516899, 11185790558,
  11087384448, 10988387679, 10888699052, 10788312379, 10687221377, 10585419601, 10482900487, 10379657351, 10275700482, 10171005710,
  10065565905, 9959373742, 9852439767, 9744738290, 9636261512, 9527020132, 9416987202, 9306211904, 9194647369, 9082265330,
  8969056771, 8855012402, 8740122715, 8624398807, 8507809753, 8390345259, 8271994771, 8152747393, 8032614422, 7911561828,
  7789577739, 7666649950, 7542800185, 7417999275, 7292181819, 7165388345, 7037592359, 6908756726, 6778907281, 6647983841,
  6516021805, 6382946751, 6248779853, 6113492290, 5977063209, 5839476668, 5700708359, 5560732769, 5419530962, 5277079263,
  5133353129, 4988328790, 4841973885, 4694284325, 4545204722, 4394703186, 4242746093, 4089297637, 3934319546, 3777771955,
  3619611216, 3459791801, 3298264258, 3134987015, 2969888069, 2802905462, 2633971987, 2463013918, 2289950329, 2114692519,
  1937141602, 1757191626, 1574711019, 1389558220, 1201570358, 1010556825, 816293667, 618507076, 416861691, 210929884,
  0]

private def c172_m0 : List Nat :=
[0, 152317648, 304041763, 455172246, 605709004, 755651952, 905001014, 1053756119, 1201917205, 1349484217,
  1496457105, 1642835828, 1788620351, 1933810645, 2078406687, 2222408462, 2365815959, 2508629173, 2650848106, 2792472765,
  2933503162, 3073939315, 3213781246, 3353028983, 3491682560, 3629742015, 3767207391, 3904078737, 4040356104, 4176039549,
  4311129132, 4445624918, 4579526974, 4712835373, 4845550189, 4977671502, 5109199394, 5240133950, 5370475258, 5500223410,
  5629378500, 5757940626, 5885909887, 6013286385, 6140070225, 6266261513, 6391860360, 6516866877, 6641281176, 6765103372,
  6888333580, 7010971918, 7133018504, 7254473458, 7375336901, 7495608955, 7615289743, 7734379389, 7852878016, 7970785749,
  8088102713, 8204829032, 8320964832, 8436510237, 8551465373, 8665830364, 8779605333, 8892790404, 9005385700, 9117391343,
  9228807453, 9339634150, 9449871552, 9559519777, 9668578940, 9777049155, 9884930534, 9992223187, 10098927222, 10205042745,
  10310569862, 10415508683, 10519859314, 10623621858, 10726796416, 10829383083, 10931381952, 11032793112, 11133616647, 11233852641,
  11333501174, 11432562319, 11531036147, 11628922721, 11726222102, 11822934343, 11919059494, 12014597599, 12109548695, 12203912814,
  12297689982, 12390880219, 12483483537, 12575499944, 12666929440, 12757772020, 12848027671, 12937696374, 13026778101, 13115272816,
  13203180476, 13290501028, 13377234412, 13463380559, 13548939389, 13633910814, 13718294736, 13802091048, 13885299631, 13967920357,
  14049953087, 14131397673, 14212253952, 14292521751, 14372200885, 14451291155, 14529792352, 14607704251, 14685026615, 14761759192,
  14837901717, 14913453909, 14988415472, 15062786094, 15136565447, 15209753185, 15282348946, 15354352350, 15425762997, 15496580468,
  15566804325, 15636434110, 15705469342, 15773909518, 15841754113, 15909002577, 15975654335, 16041708785, 16107165299, 16172023219,
  16236281858, 16299940498, 16362998388, 16425454742, 16487308738, 16548559515, 16609206172, 16669247764, 16728683299, 16787511738,
  16845731987, 16903342897, 16960343255, 17016731782, 17072507123, 17127667842, 17182212410, 17236139190, 17289446418, 17342135460,
  17394207667, 17445664370, 17496506882, 17546736858, 17596356100, 17645365852, 17693767339, 17741561745, 17788750260, 17835334056,
  17881314288, 17926692094, 17971468567, 18015644809, 18059221904, 18102200917, 18144582898, 18186368850, 18227559733, 18268156542,
  18308160307, 18347571934, 18386392282, 18424622303, 18462262901, 18499314992, 18535779611, 18571657580, 18606949674, 18641656678,
  18675779417, 18709318638, 18742275072, 18774649429, 18806442402, 18837654665, 18868286902, 18898339780, 18927813915, 18956709906,
  18985028362, 19012769874, 19039935075, 19066524516, 19092538635, 19117977914, 19142842815, 19167134324, 19190852409, 19213997505,
  19236570025, 19258570364, 19279998896, 19300855974, 19321141932, 19340857081, 19360001678, 19378575994, 19396580278, 19414014758,
  19430879641, 19447175112, 19462901297, 19478058338, 19492646353, 19506665439, 19520115670, 19532997060, 19545309636, 19557053403,
  19568228343, 19578834413, 19588871547, 19598339653, 19607238616, 19615568256, 19623328407, 19630518879, 19637139455, 19643189892,
  19648669922, 19653579759, 19657920014, 19661690240, 19664890049, 19667518936, 19669576368, 19671061871, 19671974852, 19672314688,
  19672081277, 19671273929, 19669891923, 19667934505, 19665400888, 19662290251, 19658601739, 19654334563, 19649487797, 19644060479,
  19638051610, 19631460259, 19624285349, 19616525766, 19608180464, 19599248246, 19589728208, 19579619180, 19568919832, 19557628792,
  19545744640, 19533265910, 19520191209, 19506518971, 19492247581, 19477375371, 19461900620, 19445821682, 19429136724, 19411843853,
  19393941117, 19375426701, 19356298631, 19336554565, 19316192410, 19295209931, 19273604690, 19251374414, 19228516492, 19205028535,
  19180907735, 19156151424, 19130756780, 19104720878, 19078040717, 19050713172, 19022734988, 18994102819, 18964813199, 18934862542,
  18904247143, 18872963131, 18841006634, 18808373480, 18775059336, 18741059699, 18706369883, 18670985008, 18634899990, 18598109521,
  18560608058, 18522389805, 18483448756, 18443778522, 18403372391, 18362223299, 18320323795, 18277666001, 18234241568, 18190041621,
  18145056721, 18099276718, 18052690700, 18005286869, 17957052389, 17907973196, 17858033717, 17807216518, 17755501781, 17702865666,
  17649845186, 17596438637, 17542644287, 17488460396, 17433946803, 17379130754, 17323917827, 17268306220, 17212289845, 17155871126,
  17099048204, 17041819198, 16984182209, 16926130928, 16867667807, 16808790886, 16749498182, 16689787694, 16629652877, 16569087100,
  16508097407, 16446690924, 16384847039, 16322558895, 16259843038, 16196692577, 16133110050, 16069117148, 16004678095, 15939785747,
  15874442596, 15808656069, 15742413961, 15675713842, 15608553244, 15540929689, 15472840657, 15404288702, 15335271276, 15265780625,
  15195814093, 15125374268, 15054458461, 14983074593, 14911209281, 14838843539, 14765985305, 14692631696, 14618873404, 14544536126,
  14469700146, 14394362448, 14318519977, 14242169634, 14165308278, 14087932724, 14010039743, 13931620156, 13852676548, 13773205546,
  13693203731, 13612667631, 13531593723, 13449972242, 13367805756, 13285090580, 13201822985, 13117999159, 13033608775, 12948654389,
  12863132033, 12777037646, 12690367116, 12603116263, 12515280840, 12426856526, 12337832001, 12248209735, 12157985184, 12067153724,
  11975710650, 11883651175, 11791058200, 11698000098, 11604295524, 11509954086, 11414955498, 11319294254, 11222980135, 11125992047,
  11028324190, 10930065674, 10831115300, 10731466880, 10631114131, 10530050608, 10428269748, 10325764865, 10222546250, 10118589731,
  10013888179, 9908434269, 9802238547, 9695275324, 9587536800, 9479033673, 9369738996, 9259701952, 9148875670, 9037231885,
  8924761579, 8811455463, 8697304029, 8582318374, 8466467573, 8349741333, 8232129098, 8113619973, 7994225255, 7873910914,
  7752665078, 7630475542, 7507364030, 7383301373, 7258222170, 7132166949, 7005109217, 6877011837, 6747900646, 6617715459,
  6486491676, 6354154876, 6220726231, 6086176922, 5950486094, 5813637806, 5675607750, 5536370413, 5395906859, 5254193413,
  5111205532, 4966919446, 4821302794, 4674351487, 4526010137, 4376246855, 4225028015, 4072317813, 3918077975, 3762268637,
  3604846151, 3445764989, 3284975699, 3122436710, 2958076017, 2791831663, 2623636442, 2453416626, 2281091291, 2106571735,
  1929759071, 1750547348, 1568804995, 1384390449, 1197140840, 1006865560, 813340655, 616292317, 415385185, 210191631,
  0]

private def c172_out : List Nat :=
[0, 152317142, 304040754, 455170736, 605706995, 755649447, 904998015, 1053752629, 1201913226, 1349479751,
  1496452155, 1642830397, 1788614441, 1933804258, 2078399826, 2222401129, 2365808156, 2508620903, 2650839371, 2792463568,
  2933493506, 3073929202, 3213770679, 3353017964, 3491671091, 3629730099, 3767195031, 3904065935, 4040342863, 4176025871,
  4311115020, 4445610374, 4579512002, 4712819975, 4845534368, 4977655260, 5109182734, 5240116874, 5370457769, 5500205511,
  5629360193, 5757921913, 5885890772, 6013266871, 6140050314, 6266241207, 6391839662, 6516845790, 6641259703, 6765081515,
  6888311342, 7010949301, 7132995511, 7254450092, 7375313165, 7495584852, 7615265275, 7734354558, 7852852825, 7970760201,
  8088076810, 8204802778, 8320938229, 8436483288, 8551438080, 8665802730, 8779577361, 8892762097, 9005357061, 9117362374,
  9228778157, 9339604529, 9449841610, 9559489516, 9668548363, 9777018264, 9884899332, 9992191677, 10098895406, 10205010626,
  10310537443, 10415475967, 10519826304, 10623588557, 10726762826, 10829349207, 10931347792, 11032758671, 11133581928, 11233817647,
  11333465907, 11432526782, 11531000342, 11628886652, 11726185771, 11822897753, 11919022648, 12014560499, 12109511344, 12203875214,
  12297652136, 12390842130, 12483445208, 12575461378, 12666890639, 12757732986, 12847988408, 12937656884, 13026738387, 13115232881,
  13203140322, 13290460658, 13377193829, 13463339765, 13548898387, 13633869607, 13718253327, 13802049439, 13885257825, 13967878356,
  14049910894, 14131355290, 14212211382, 14292478997, 14372157949, 14451248041, 14529749062, 14607660787, 14684982980, 14761715389,
  14837857748, 14913409777, 14988371179, 15062741643, 15136520840, 15209708426, 15282304037, 15354307293, 15425717795, 15496535124,
  15566758842, 15636388490, 15705423587, 15773863632, 15841708098, 15908956436, 15975608070, 16041662399, 16107118794, 16171976598,
  16236235123, 16299893652, 16362951433, 16425407681, 16487261573, 16548512249, 16609158807, 16669200302, 16728635744, 16787464092,
  16845684253, 16903295076, 16960295350, 17016683795, 17072459058, 17127619701, 17182164195, 17236090904, 17289398063, 17342087039,
  17394159182, 17445615823, 17496458276, 17546688195, 17596307383, 17645317083, 17693718520, 17741512878, 17788701347, 17835285100,
  17881265292, 17926643059, 17971419496, 18015595704, 18059172767, 18102151751, 18144533704, 18186319631, 18227510491, 18268107279,
  18308111026, 18347522637, 18386342971, 18424572980, 18462213568, 18499265651, 18535730264, 18571608229, 18606900322, 18641607327,
  18675730069, 18709269295, 18742225735, 18774600101, 18806393085, 18837605360, 18868237612, 18898290506, 18927764660, 18956660672,
  18984979151, 19012720687, 19039885914, 19066475383, 19092489532, 19117928843, 19142793778, 19167085323, 19190803446, 19213948581,
  19236521142, 19258521524, 19279950101, 19300807226, 19321093232, 19340808431, 19359953080, 19378527449, 19396531788, 19413966325,
  19430831267, 19447126798, 19462853045, 19478010149, 19492598230, 19506617383, 19520067683, 19532949143, 19545261791, 19557005632,
  19568180647, 19578786794, 19588824006, 19598292192, 19607191237, 19615520960, 19623281196, 19630471754, 19637092418, 19643142945,
  19648623066, 19653532996, 19657873345, 19661643667, 19664843573, 19667472558, 19669530090, 19671015695, 19671928779, 19672268719,
  19672035414, 19671228173, 19669846276, 19667888968, 19665355462, 19662244938, 19658556541, 19654289481, 19649442832, 19644015632,
  19638006883, 19631415653, 19624240866, 19616481407, 19608136230, 19599204138, 19589684228, 19579575329, 19568876112, 19557585203,
  19545701184, 19533222588, 19520148022, 19506475921, 19492204669, 19477332598, 19461857988, 19445779192, 19429094377, 19411801650,
  19393899059, 19375384789, 19356256867, 19336512950, 19316150945, 19295168617, 19273563529, 19251333406, 19228475639, 19204987838,
  19180867195, 19156111041, 19130716556, 19104680815, 19078000816, 19050673434, 19022695414, 18994063409, 18964773955, 18934823465,
  18904208234, 18872924391, 18840968064, 18808335081, 18775021109, 18741021645, 18706332004, 18670947304, 18634862462, 18598072170,
  18560570886, 18522352812, 18483411943, 18443741890, 18403335941, 18362187033, 18320287714, 18277630105, 18234205858, 18190006098,
  18145021386, 18099241572, 18052655744, 18005252104, 17957017816, 17907938816, 17857999531, 17807182527, 17755467986, 17702832067,
  17649811784, 17596405431, 17542611277, 17488427582, 17433914185, 17379098332, 17323885602, 17268274192, 17212258013, 17155839490,
  17099016764, 17041787955, 16984151162, 16926100078, 16867637154, 16808760429, 16749467922, 16689757631, 16629623010, 16569057430,
  16508067933, 16446661646, 16384817958, 16322530010, 16259814349, 16196664084, 16133081754, 16069089049, 16004650192, 15939758040,
  15874415085, 15808628754, 15742386842, 15675686920, 15608526518, 15540903159, 15472814323, 15404262565, 15335245335, 15265754880,
  15195788544, 15125348915, 15054433305, 14983049633, 14911184518, 14838818972, 14765960935, 14692607522, 14618849427, 14544512346,
  14469676562, 14394339060, 14318496785, 14242146638, 14165285478, 14087910121, 14010017336, 13931597946, 13852654534, 13773183729,
  13693182110, 13612646207, 13531572496, 13449951212, 13367784923, 13285069944, 13201802546, 13117978916, 13033588729, 12948634540,
  12863112380, 12777018190, 12690347857, 12603097201, 12515261974, 12426837856, 12337813528, 12248191458, 12157967103, 12067135839,
  11975692961, 11883633682, 11791040904, 11697982998, 11604278621, 11509937379, 11414938988, 11319277941, 11222964019, 11125976128,
  11028308468, 10930050149, 10831099971, 10731451747, 10631099194, 10530035867, 10428255203, 10325750517, 10222532098, 10118575776,
  10013874421, 9908420708, 9802225182, 9695262155, 9587523827, 9479020897, 9369726417, 9259689569, 9148863484, 9037219895,
  8924749786, 8811443867, 8697292629, 8582307170, 8466456566, 8349730522, 8232118483, 8113609555, 7994215034, 7873900890,
  7752655251, 7630465911, 7507354595, 7383292135, 7258213128, 7132158104, 7005100568, 6877003384, 6747892389, 6617707399,
  6486483813, 6354147209, 6220718761, 6086169648, 5950479017, 5813630926, 5675601067, 5536363926, 5395900569, 5254187320,
  5111199636, 4966913746, 4821297291, 4674346181, 4526005028, 4376241942, 4225023299, 4072313293, 3918073652, 3762264511,
  3604842222, 3445761256, 3284972163, 3122433370, 2958072873, 2791828716, 2623633691, 2453414072, 2281088933, 2106569573,
  1929757106, 1750545580, 1568803423, 1384389074, 1197139662, 1006864578, 813339870, 616291728, 415384792, 210191434,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 510 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 380 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 93043959 93765230 1000000 tailC_130_1024 380 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 241788662071 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    241788662071 * 721271 ^ 80 ≤ 2 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 510, (runPrimalTours 510 130 1024 80 (gsInitList180 510)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 510) (b := 130) (epsP := 1024) (s_sub_b := 380) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 93043959) (bp := 93765230) (p := 721271) (q := 1000000)
    (D := 1000000000) (A := 241788662071) (B := 2) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 510 170 44000 8 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 340) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 510 171 44000 1 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 339) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 510 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 338) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 510 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 338) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 510 172 44000 23 c171_out = c172_out := by
  have ha0 : runPrimalTours 510 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 510 172 44000 23 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 510 172 44000 t c171_out) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 510 172 44000 14 9 c171_out).trans
        ((congrArg (runPrimalTours 510 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 510 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 510 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 152317140 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 510 W14_D_FIN W14_EPS_172 (runCone 510 w14OuterCone c172_out) = 152317140 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 152317140 D24 (936351 * 936351) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 510 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 510 510 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 510 510 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 510, (gsSchedUQ24_180 510 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 510 w14OuterStages = (runPrimalTours 510 172 W14_EPS_172 23 (runPrimalTours 510 171 W14_EPS_172 1 (runPrimalTours 510 170 W14_EPS_172 8 (runPrimalTours 510 130 W14_EPS_PRE 80 (gsInitList180 510))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 510 w14OuterStages = (runPrimalTours 510 172 44000 23 (runPrimalTours 510 171 44000 1 (runPrimalTours 510 170 44000 8 (runPrimalTours 510 130 1024 80 (gsInitList180 510))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 510, (runPrimalTours 510 170 44000 8 (runPrimalTours 510 130 1024 80 (gsInitList180 510))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 8 h_stage0_le r hr
  have h2 : ∀ r ≤ 510, (runPrimalTours 510 171 44000 1 (runPrimalTours 510 170 44000 8 (runPrimalTours 510 130 1024 80 (gsInitList180 510)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 510 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 510) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 510) (le_refl 510)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 510) (le_refl 510)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 152317140 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 510 W14_D_FIN W14_EPS_172
            (runCone 510 w14OuterCone (gsSchedUQ24_180 510 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 510 W14_D_FIN W14_EPS_172 (runCone 510 w14OuterCone c172_out) := hmono_n
      _ = 152317140 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((152317140 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((936351 * 936351 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
