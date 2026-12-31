import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 517` Hermite Multiplier (`gamma = 995538 / 10000 = 99.553800`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 170x8 -> 172x23` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `154373798` (`gamma_exact = 99.553750 <= 99.553800`).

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
def W14_GAMMA_NUM : Nat := 995538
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
[0, 1303358208, 2601664640, 3894919296, 5183122176, 6466273280, 7744372608, 9017420160, 10285415936, 11548359936,
  12806252160, 14059092608, 15306881280, 16549618176, 17787303296, 19019936640, 20247518208, 21470048000, 22687526016, 23899952256,
  25107326720, 26309649408, 27506920320, 28699139456, 29886306816, 31068422400, 32245486208, 33417498240, 34584458496, 35746366976,
  36903223680, 38055028608, 39201781760, 40343483136, 41480132736, 42611730560, 43738276608, 44859770880, 45976213376, 47087604096,
  48193943040, 49295230208, 50391465600, 51482649216, 52568781056, 53649861120, 54725889408, 55796865920, 56862790656, 57923663616,
  58979484800, 60030254208, 61075971840, 62116637696, 63152251776, 64182814080, 65208324608, 66228783360, 67244190336, 68254545536,
  69259848960, 70260100608, 71255300480, 72245448576, 73230544896, 74210589440, 75185582208, 76155523200, 77120412416, 78080249856,
  79035035520, 79984769408, 80929451520, 81869081856, 82803660416, 83733187200, 84657662208, 85577085440, 86491456896, 87400776576,
  88305044480, 89204260608, 90098424960, 90987537536, 91871598336, 92750607360, 93624564608, 94493470080, 95357323776, 96216125696,
  97069875840, 97918574208, 98762220800, 99600815616, 100434358656, 101262849920, 102086289408, 102904677120, 103718013056, 104526297216,
  105329529600, 106127710208, 106920839040, 107708916096, 108491941376, 109269914880, 110042836608, 110810706560, 111573524736, 112331291136,
  113084005760, 113831668608, 114574279680, 115311838976, 116044346496, 116771802240, 117494206208, 118211558400, 118923858816, 119631107456,
  120333304320, 121030449408, 121722542720, 122409584256, 123091574016, 123768512000, 124440398208, 125107232640, 125769015296, 126425746176,
  127077425280, 127724052608, 128365628160, 129002151936, 129633623936, 130260044160, 130881412608, 131497729280, 132108994176, 132715207296,
  133316368640, 133912478208, 134503536000, 135089542016, 135670496256, 136246398720, 136817249408, 137383048320, 137943795456, 138499490816,
  139050134400, 139595726208, 140136266240, 140671754496, 141202190976, 141727575680, 142247908608, 142763189760, 143273419136, 143778596736,
  144278722560, 144773796608, 145263818880, 145748789376, 146228708096, 146703575040, 147173390208, 147638153600, 148097865216, 148552525056,
  149002133120, 149446689408, 149886193920, 150320646656, 150750047616, 151174396800, 151593694208, 152007939840, 152417133696, 152821275776,
  153220366080, 153614404608, 154003391360, 154387326336, 154766209536, 155140040960, 155508820608, 155872548480, 156231224576, 156584848896,
  156933421440, 157276942208, 157615411200, 157948828416, 158277193856, 158600507520, 158918769408, 159231979520, 159540137856, 159843244416,
  160141299200, 160434302208, 160722253440, 161005152896, 161283000576, 161555796480, 161823540608, 162086232960, 162343873536, 162596462336,
  162843999360, 163086484608, 163323918080, 163556299776, 163783629696, 164005907840, 164223134208, 164435308800, 164642431616, 164844502656,
  165041521920, 165233489408, 165420405120, 165602269056, 165779081216, 165950841600, 166117550208, 166279207040, 166435812096, 166587365376,
  166733866880, 166875316608, 167011714560, 167143060736, 167269355136, 167390597760, 167506788608, 167617927680, 167724014976, 167825050496,
  167921034240, 168011966208, 168097846400, 168178674816, 168254451456, 168325176320, 168390849408, 168451470720, 168507040256, 168557558016,
  168603024000, 168643438208, 168678800640, 168709111296, 168734370176, 168754577280, 168769732608, 168779836160, 168784887936, 168784887936,
  168779836160, 168769732608, 168754577280, 168734370176, 168709111296, 168678800640, 168643438208, 168603024000, 168557558016, 168507040256,
  168451470720, 168390849408, 168325176320, 168254451456, 168178674816, 168097846400, 168011966208, 167921034240, 167825050496, 167724014976,
  167617927680, 167506788608, 167390597760, 167269355136, 167143060736, 167011714560, 166875316608, 166733866880, 166587365376, 166435812096,
  166279207040, 166117550208, 165950841600, 165779081216, 165602269056, 165420405120, 165233489408, 165041521920, 164844502656, 164642431616,
  164435308800, 164223134208, 164005907840, 163783629696, 163556299776, 163323918080, 163086484608, 162843999360, 162596462336, 162343873536,
  162086232960, 161823540608, 161555796480, 161283000576, 161005152896, 160722253440, 160434302208, 160141299200, 159843244416, 159540137856,
  159231979520, 158918769408, 158600507520, 158277193856, 157948828416, 157615411200, 157276942208, 156933421440, 156584848896, 156231224576,
  155872548480, 155508820608, 155140040960, 154766209536, 154387326336, 154003391360, 153614404608, 153220366080, 152821275776, 152417133696,
  152007939840, 151593694208, 151174396800, 150750047616, 150320646656, 149886193920, 149446689408, 149002133120, 148552525056, 148097865216,
  147638153600, 147173390208, 146703575040, 146228708096, 145748789376, 145263818880, 144773796608, 144278722560, 143778596736, 143273419136,
  142763189760, 142247908608, 141727575680, 141202190976, 140671754496, 140136266240, 139595726208, 139050134400, 138499490816, 137943795456,
  137383048320, 136817249408, 136246398720, 135670496256, 135089542016, 134503536000, 133912478208, 133316368640, 132715207296, 132108994176,
  131497729280, 130881412608, 130260044160, 129633623936, 129002151936, 128365628160, 127724052608, 127077425280, 126425746176, 125769015296,
  125107232640, 124440398208, 123768512000, 123091574016, 122409584256, 121722542720, 121030449408, 120333304320, 119631107456, 118923858816,
  118211558400, 117494206208, 116771802240, 116044346496, 115311838976, 114574279680, 113831668608, 113084005760, 112331291136, 111573524736,
  110810706560, 110042836608, 109269914880, 108491941376, 107708916096, 106920839040, 106127710208, 105329529600, 104526297216, 103718013056,
  102904677120, 102086289408, 101262849920, 100434358656, 99600815616, 98762220800, 97918574208, 97069875840, 96216125696, 95357323776,
  94493470080, 93624564608, 92750607360, 91871598336, 90987537536, 90098424960, 89204260608, 88305044480, 87400776576, 86491456896,
  85577085440, 84657662208, 83733187200, 82803660416, 81869081856, 80929451520, 79984769408, 79035035520, 78080249856, 77120412416,
  76155523200, 75185582208, 74210589440, 73230544896, 72245448576, 71255300480, 70260100608, 69259848960, 68254545536, 67244190336,
  66228783360, 65208324608, 64182814080, 63152251776, 62116637696, 61075971840, 60030254208, 58979484800, 57923663616, 56862790656,
  55796865920, 54725889408, 53649861120, 52568781056, 51482649216, 50391465600, 49295230208, 48193943040, 47087604096, 45976213376,
  44859770880, 43738276608, 42611730560, 41480132736, 40343483136, 39201781760, 38055028608, 36903223680, 35746366976, 34584458496,
  33417498240, 32245486208, 31068422400, 29886306816, 28699139456, 27506920320, 26309649408, 25107326720, 23899952256, 22687526016,
  21470048000, 20247518208, 19019936640, 17787303296, 16549618176, 15306881280, 14059092608, 12806252160, 11548359936, 10285415936,
  9017420160, 7744372608, 6466273280, 5183122176, 3894919296, 2601664640, 1303358208, 0]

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
[0, 186740293, 372761232, 558062802, 742644986, 926507767, 1109651126, 1292075044, 1473779501, 1654764475,
  1835029945, 2014575890, 2193402287, 2371509113, 2548896347, 2725563965, 2901511946, 3076740267, 3251248906, 3425037842,
  3598107054, 3770456521, 3942086223, 4112996141, 4283186256, 4452656550, 4621407006, 4789437609, 4956748343, 5123339194,
  5289210150, 5454361198, 5618792328, 5782503530, 5945494796, 6107766119, 6269317493, 6430148914, 6590260379, 6749651886,
  6908323435, 7066275027, 7223506664, 7380018350, 7535810091, 7690881895, 7845233769, 7998865725, 8151777773, 8303969927,
  8455442202, 8606194613, 8756227179, 8905539918, 9054132851, 9202006000, 9349159388, 9495593040, 9641306981, 9786301239,
  9930575841, 10074130818, 10216966199, 10359082017, 10500478304, 10641155093, 10781112419, 10920350318, 11058868825, 11196667977,
  11333747812, 11470108368, 11605749683, 11740671797, 11874874749, 12008358578, 12141123324, 12273169027, 12404495728, 12535103466,
  12664992280, 12794162210, 12922613295, 13050345573, 13177359082, 13303653859, 13429229941, 13554087362, 13678226157, 13801646359,
  13924347999, 14046331107, 14167595711, 14288141838, 14407969513, 14527078758, 14645469593, 14763142036, 14880096101, 14996331801,
  15111849146, 15226648141, 15340728789, 15454091088, 15566735034, 15678660618, 15789867827, 15900356642, 16010127041, 16119178997,
  16227512476, 16335127440, 16442023843, 16548201635, 16653660758, 16758401147, 16862422730, 16965725426, 17068309148, 17170173798,
  17271319271, 17371745450, 17471452209, 17570439411, 17668706907, 17766254535, 17863082121, 17959189477, 18054576398, 18149242664,
  18243188036, 18336412294, 18428915237, 18520696680, 18611756454, 18702094407, 18791710402, 18880604323, 18968776065, 19056225537,
  19142952663, 19228957381, 19314239642, 19398799411, 19482636666, 19565751397, 19648143606, 19729813306, 19810760523, 19890985292,
  19970487660, 20049267685, 20127325432, 20204660977, 20281274406, 20357165812, 20432335297, 20506782971, 20580508951, 20653513362,
  20725796336, 20797358011, 20868198532, 20938318050, 21007716720, 21076394703, 21144352165, 21211589276, 21278106211, 21343903147,
  21408980266, 21473337757, 21536975823, 21599894666, 21662094492, 21723575506, 21784337914, 21844381922, 21903707737, 21962315563,
  22020205610, 22077378086, 22133833197, 22189571146, 22244592134, 22298896359, 22352484016, 22405355296, 22457510386, 22508949469,
  22559672723, 22609680322, 22658972434, 22707549221, 22755410839, 22802557438, 22848989164, 22894706157, 22939708547, 22983996457,
  23027570000, 23070429280, 23112574393, 23154005423, 23194722445, 23234725522, 23274014705, 23312590034, 23350451537, 23387599228,
  23424033108, 23459753165, 23494759374, 23529051691, 23562630059, 23595494403, 23627644632, 23659080638, 23689802292, 23719809450,
  23749101945, 23777679591, 23805542181, 23832689486, 23859121255, 23884837212, 23909837057, 23934120464, 23957687081, 23980536528,
  24002668398, 24024082252, 24044777623, 24064754010, 24084010879, 24102547661, 24120363750, 24137458502, 24153831231, 24169481211,
  24184407670, 24198609792, 24212086711, 24224837510, 24236861218, 24248156807, 24258723187, 24268559205, 24277663639, 24286035192,
  24293672490, 24300574074, 24306738392, 24312163793, 24316848516, 24320790680, 24323988268, 24326439110, 24328140862, 24329090970,
  24329291556, 24328744788, 24327452714, 24325417221, 24322640241, 24319123670, 24314870087, 24309880710, 24304157366, 24297701844,
  24290515896, 24282601237, 24273959544, 24264592458, 24254501581, 24243688433, 24232154541, 24219901396, 24206930450, 24193243119,
  24178840778, 24163724719, 24147896243, 24131356612, 24114107050, 24096148743, 24077482788, 24058110293, 24038032328, 24017249922,
  23995764065, 23973575708, 23950685761, 23927095095, 23902804486, 23877814724, 23852126558, 23825740695, 23798657801, 23770878500,
  23742404049, 23713236220, 23683375379, 23652821961, 23621576243, 23589638456, 23557008906, 23523687734, 23489675036, 23454971591,
  23419577395, 23383492396, 23346716494, 23309249541, 23271091339, 23232241640, 23192700278, 23152466902, 23111541108, 23069922440,
  23027610527, 22984604802, 22940904643, 22896509516, 22851418682, 22805631788, 22759148123, 22711966763, 22664086722, 22615506951,
  22566226336, 22516243857, 22465558263, 22414168235, 22362072382, 22309269240, 22255757445, 22201535379, 22146601348, 22090953575,
  22034590465, 21977510212, 21919710519, 21861189420, 21801944760, 21741974115, 21681275278, 21619845597, 21557682714, 21494783714,
  21431145870, 21366766254, 21301641799, 21235769341, 21169145552, 21101766935, 21033629873, 20964730597, 20895065177, 20824629532,
  20753419362, 20681430371, 20608657869, 20535096958, 20460742519, 20385589198, 20309631389, 20232863221, 20155278535, 20076870870,
  19997633434, 19917559169, 19836640518, 19754869508, 19672237711, 19588736198, 19504355488, 19419085493, 19332915444, 19245833844,
  19157828275, 19068885331, 18978990461, 18888127768, 18796279767, 18703427015, 18609547669, 18514616819, 18418604767, 18322117067,
  18225161641, 18127725110, 18029788489, 17931359721, 17832435924, 17733107794, 17633201030, 17532795918, 17431889447, 17330478564,
  17228560173, 17126131136, 17023188272, 16919728354, 16815742208, 16711232421, 16606195624, 16500628401, 16394527284, 16287888753,
  16180703047, 16072972738, 15964694144, 15855863540, 15746477118, 15636524556, 15526008413, 15414924725, 15303269436, 15191038438,
  15078227556, 14964832547, 14850849094, 14736265883, 14621085387, 14505303069, 14388914309, 14271914407, 14154298582, 14036149740,
  13917536259, 13798276800, 13678380976, 13557828508, 13436613896, 13314746927, 13192206513, 13068986860, 12945177086, 12820675997,
  12695477413, 12569575058, 12442962495, 12315633168, 12187580399, 12058814486, 11929311267, 11799063620, 11668064229, 11536323648,
  11403816198, 11270534089, 11136488028, 11001651078, 10866072432, 10729705231, 10592521220, 10454511393, 10315666472, 10175976961,
  10035453970, 9894066588, 9751804533, 9608657265, 9464613903, 9319685759, 9173838818, 9027061225, 8879340791, 8730699258,
  8581107476, 8430500062, 8278917564, 8126333510, 7972710785, 7818075248, 7662366739, 7505620682, 7347762681, 7188813938,
  7028745661, 6867537028, 6705172128, 6541626688, 6376875231, 6210898859, 6043673938, 5875175969, 5705381226, 5534257400,
  5361800453, 5187955055, 5012689378, 4835969862, 4657760774, 4478023919, 4296719518, 4113804015, 3929231985, 3742954089,
  3554928881, 3365084497, 3173359138, 2979685777, 2783990891, 2586193791, 2386206051, 2183929111, 1979257409, 1772059851,
  1562195473, 1349502171, 1133790361, 914837521, 692371991, 466061992, 235487059, 0]

private def eVec130 : List Nat :=
[0, 8929812, 17829900, 26700012, 35539896, 44349305, 53127991, 61875710, 70592220, 79277279,
  87930649, 96552094, 105141378, 113698269, 122222537, 130713954, 139172292, 147597328, 155988840, 164346607,
  172670412, 180960039, 189215274, 197435905, 205621723, 213772521, 221888093, 229968236, 238012749, 246021434,
  253994093, 261930533, 269830561, 277693986, 285520621, 293310279, 301062777, 308777933, 316455568, 324095504,
  331697567, 339261582, 346787380, 354274791, 361723649, 369133789, 376505050, 383837270, 391130293, 398383961,
  405598121, 412772622, 419907313, 427002049, 434056682, 441071070, 448045072, 454978549, 461871364, 468723381,
  475534469, 482304497, 489033336, 495720859, 502366942, 508971462, 515534300, 522055336, 528534455, 534971542,
  541366485, 547719174, 554029500, 560297357, 566522641, 572705249, 578845082, 584942040, 590996028, 597006951,
  602974717, 608899234, 614780415, 620618173, 626412422, 632163079, 637870065, 643533299, 649152704, 654728206,
  660259729, 665747203, 671190557, 676589724, 681944638, 687255233, 692521446, 697743219, 702920490, 708053203,
  713141302, 718184733, 723183444, 728137385, 733046507, 737910763, 742730108, 747504498, 752233891, 756918247,
  761557528, 766151695, 770700715, 775204553, 779663178, 784076557, 788444664, 792767470, 797044949, 801277078,
  805463834, 809605195, 813701142, 817751657, 821756723, 825716324, 829630449, 833499083, 837322218, 841099842,
  844831949, 848518534, 852159593, 855755129, 859305143, 862809642, 866268634, 869682130, 873050144, 876372692,
  879649792, 882881464, 886067733, 889208624, 892304164, 895354384, 898359316, 901318994, 904233455, 907102738,
  909926885, 912705936, 915439938, 918128938, 920772984, 923372127, 925926420, 928435916, 930900673, 933320748,
  935696202, 938027095, 940313492, 942555456, 944753054, 946906356, 949015429, 951080346, 953101180, 955078004,
  957010894, 958899928, 960745184, 962546742, 964304684, 966019092, 967690050, 969317643, 970901958, 972443083,
  973941106, 975396119, 976808211, 978177476, 979504007, 980787899, 982029248, 983228150, 984384703, 985499006,
  986571159, 987601263, 988589419, 989535730, 990440300, 991303233, 992124634, 992904609, 993643266, 994340712,
  994997055, 995612406, 996186874, 996720570, 997213605, 997666092, 998078143, 998449873, 998781395, 999072824,
  999324276, 999535866, 999707712, 999839930, 999932639, 999985956, 1000000000, 999974891, 999910748, 999807692,
  999665843, 999485322, 999266252, 999008754, 998712950, 998378964, 998006918, 997596936, 997149142, 996663660,
  996140615, 995580132, 994982335, 994347350, 993675304, 992966322, 992220529, 991438054, 990619022, 989763561,
  988871797, 987943858, 986979872, 985979966, 984944268, 983872907, 982766010, 981623706, 980446123, 979233390,
  977985636, 976702989, 975385578, 974033533, 972646982, 971226054, 969770879, 968281586, 966758304, 965201162,
  963610421, 961986339, 960329173, 958639178, 956916605, 955161705, 953374727, 951555918, 949705523, 947823784,
  945910943, 943967239, 941992909, 939988190, 937953314, 935888513, 933794019, 931670058, 929516859, 927334646,
  925123641, 922884067, 920616144, 918320089, 915996118, 913644447, 911265289, 908858854, 906425354, 903964995,
  901477985, 898964529, 896424829, 893859089, 891267508, 888650285, 886007617, 883339700, 880646729, 877928895,
  875186391, 872419405, 869628127, 866812743, 863973439, 861110398, 858223803, 855313836, 852380676, 849424501,
  846445489, 843443816, 840419654, 837373179, 834304561, 831213970, 828101575, 824967545, 821812046, 818635243,
  815437299, 812218378, 808978640, 805718247, 802437355, 799136125, 795814711, 792473270, 789111954, 785730918,
  782330312, 778910288, 775470994, 772012579, 768535191, 765038974, 761524074, 757990634, 754438798, 750868706,
  747280499, 743674316, 740050296, 736408576, 732749292, 729072580, 725378572, 721667403, 717939203, 714194105,
  710432239, 706653732, 702858714, 699047311, 695219649, 691375854, 687516049, 683640357, 679748902, 675841803,
  671919182, 667981158, 664027849, 660059373, 656075846, 652077385, 648064103, 644036116, 639993537, 635936477,
  631865047, 627779360, 623679523, 619565646, 615437838, 611296204, 607140852, 602971888, 598789414, 594593537,
  590384358, 586161981, 581926506, 577678034, 573416666, 569142500, 564855635, 560556169, 556244199, 551932229,
  547620259, 543308289, 538996319, 534684349, 530372379, 526060409, 521748439, 517436469, 513124499, 508812529,
  504500559, 500188589, 495876619, 491564649, 487252679, 482940709, 478628739, 474316769, 470004799, 465692829,
  461380859, 457068889, 452756919, 448444949, 444132979, 439821009, 435509039, 431197069, 426885099, 422573129,
  418261159, 413949189, 409637219, 405325249, 401013279, 396701309, 392389339, 388077369, 383765399, 379453429,
  375141459, 370829489, 366517519, 362205549, 357893579, 353581609, 349269639, 344957669, 340645699, 336333729,
  332021759, 327709789, 323397819, 319085849, 314773879, 310461909, 306149939, 301837969, 297525999, 293214028,
  288902057, 284590086, 280278115, 275966144, 271654173, 267342202, 263030231, 258718260, 254406289, 250094318,
  245782347, 241470376, 237158405, 232846434, 228534463, 224222492, 219910521, 215598550, 211286579, 206974608,
  202662637, 198350666, 194038695, 189726724, 185414753, 181102782, 176790811, 172478840, 168166869, 163854898,
  159542927, 155230956, 150918985, 146607014, 142295043, 137983072, 133671101, 129359130, 125047159, 120735188,
  116423217, 112111246, 107799275, 103487304, 99175333, 94863362, 90551391, 86239420, 81927449, 77615478,
  73303507, 68991536, 64679565, 60367594, 56055623, 51743652, 47431681, 43119710, 38807739, 34495768,
  30183797, 25871826, 21559855, 17247884, 12935913, 8623942, 4311971, 0]

private def u130 : List Nat :=
[0, 186740294, 372761233, 558062803, 742644987, 926507768, 1109651127, 1292075045, 1473779502, 1654764476,
  1835029946, 2014575891, 2193402288, 2371509114, 2548896348, 2725563966, 2901511947, 3076740268, 3251248907, 3425037843,
  3598107055, 3770456522, 3942086224, 4112996142, 4283186257, 4452656551, 4621407007, 4789437610, 4956748344, 5123339195,
  5289210151, 5454361199, 5618792329, 5782503531, 5945494797, 6107766120, 6269317494, 6430148915, 6590260380, 6749651887,
  6908323436, 7066275029, 7223506666, 7380018352, 7535810093, 7690881897, 7845233771, 7998865727, 8151777775, 8303969929,
  8455442204, 8606194615, 8756227181, 8905539920, 9054132853, 9202006002, 9349159390, 9495593042, 9641306983, 9786301241,
  9930575843, 10074130820, 10216966201, 10359082019, 10500478306, 10641155095, 10781112421, 10920350320, 11058868827, 11196667979,
  11333747814, 11470108370, 11605749685, 11740671799, 11874874751, 12008358580, 12141123326, 12273169029, 12404495730, 12535103468,
  12664992282, 12794162212, 12922613297, 13050345575, 13177359084, 13303653861, 13429229943, 13554087364, 13678226159, 13801646361,
  13924348001, 14046331109, 14167595714, 14288141841, 14407969516, 14527078761, 14645469596, 14763142039, 14880096104, 14996331804,
  15111849149, 15226648144, 15340728792, 15454091091, 15566735037, 15678660621, 15789867830, 15900356645, 16010127044, 16119179000,
  16227512479, 16335127443, 16442023846, 16548201638, 16653660761, 16758401150, 16862422733, 16965725429, 17068309151, 17170173801,
  17271319274, 17371745453, 17471452212, 17570439414, 17668706910, 17766254538, 17863082124, 17959189480, 18054576401, 18149242667,
  18243188039, 18336412297, 18428915240, 18520696683, 18611756457, 18702094410, 18791710405, 18880604326, 18968776068, 19056225540,
  19142952666, 19228957384, 19314239645, 19398799414, 19482636669, 19565751400, 19648143609, 19729813309, 19810760526, 19890985295,
  19970487663, 20049267688, 20127325435, 20204660980, 20281274409, 20357165815, 20432335300, 20506782974, 20580508954, 20653513365,
  20725796339, 20797358014, 20868198535, 20938318053, 21007716723, 21076394706, 21144352168, 21211589279, 21278106214, 21343903150,
  21408980269, 21473337760, 21536975826, 21599894669, 21662094495, 21723575509, 21784337917, 21844381925, 21903707740, 21962315566,
  22020205613, 22077378089, 22133833200, 22189571149, 22244592137, 22298896362, 22352484019, 22405355299, 22457510389, 22508949472,
  22559672726, 22609680325, 22658972437, 22707549224, 22755410842, 22802557441, 22848989167, 22894706160, 22939708550, 22983996460,
  23027570003, 23070429283, 23112574396, 23154005426, 23194722448, 23234725525, 23274014708, 23312590037, 23350451540, 23387599231,
  23424033111, 23459753168, 23494759377, 23529051694, 23562630062, 23595494406, 23627644635, 23659080641, 23689802295, 23719809453,
  23749101948, 23777679594, 23805542184, 23832689489, 23859121258, 23884837215, 23909837060, 23934120467, 23957687084, 23980536531,
  24002668401, 24024082255, 24044777626, 24064754013, 24084010882, 24102547664, 24120363753, 24137458505, 24153831234, 24169481214,
  24184407673, 24198609795, 24212086714, 24224837513, 24236861221, 24248156810, 24258723190, 24268559208, 24277663642, 24286035195,
  24293672493, 24300574077, 24306738395, 24312163796, 24316848519, 24320790683, 24323988271, 24326439113, 24328140865, 24329090973,
  24329291559, 24328744791, 24327452717, 24325417224, 24322640244, 24319123673, 24314870090, 24309880713, 24304157369, 24297701847,
  24290515899, 24282601240, 24273959547, 24264592461, 24254501584, 24243688436, 24232154544, 24219901399, 24206930453, 24193243122,
  24178840781, 24163724722, 24147896246, 24131356615, 24114107053, 24096148746, 24077482791, 24058110296, 24038032331, 24017249925,
  23995764068, 23973575711, 23950685764, 23927095098, 23902804489, 23877814727, 23852126561, 23825740698, 23798657804, 23770878503,
  23742404052, 23713236223, 23683375382, 23652821964, 23621576246, 23589638459, 23557008909, 23523687737, 23489675039, 23454971594,
  23419577398, 23383492399, 23346716497, 23309249544, 23271091342, 23232241643, 23192700281, 23152466905, 23111541111, 23069922443,
  23027610530, 22984604805, 22940904646, 22896509519, 22851418685, 22805631791, 22759148126, 22711966766, 22664086725, 22615506954,
  22566226339, 22516243860, 22465558266, 22414168238, 22362072385, 22309269243, 22255757448, 22201535382, 22146601351, 22090953578,
  22034590468, 21977510215, 21919710522, 21861189423, 21801944763, 21741974118, 21681275281, 21619845600, 21557682717, 21494783717,
  21431145873, 21366766257, 21301641802, 21235769344, 21169145555, 21101766938, 21033629876, 20964730600, 20895065180, 20824629535,
  20753419365, 20681430374, 20608657871, 20535096960, 20460742521, 20385589200, 20309631391, 20232863223, 20155278537, 20076870872,
  19997633436, 19917559171, 19836640520, 19754869510, 19672237713, 19588736200, 19504355490, 19419085495, 19332915446, 19245833846,
  19157828277, 19068885333, 18978990463, 18888127770, 18796279769, 18703427017, 18609547671, 18514616821, 18418604769, 18322117069,
  18225161643, 18127725112, 18029788491, 17931359723, 17832435926, 17733107796, 17633201032, 17532795920, 17431889449, 17330478566,
  17228560175, 17126131138, 17023188274, 16919728356, 16815742210, 16711232423, 16606195626, 16500628403, 16394527286, 16287888755,
  16180703049, 16072972740, 15964694146, 15855863542, 15746477120, 15636524558, 15526008415, 15414924727, 15303269438, 15191038440,
  15078227558, 14964832549, 14850849096, 14736265885, 14621085389, 14505303071, 14388914311, 14271914409, 14154298584, 14036149742,
  13917536261, 13798276802, 13678380978, 13557828510, 13436613898, 13314746929, 13192206515, 13068986862, 12945177088, 12820675999,
  12695477414, 12569575059, 12442962496, 12315633169, 12187580400, 12058814487, 11929311268, 11799063621, 11668064230, 11536323649,
  11403816199, 11270534090, 11136488029, 11001651079, 10866072433, 10729705232, 10592521221, 10454511394, 10315666473, 10175976962,
  10035453971, 9894066589, 9751804534, 9608657266, 9464613904, 9319685760, 9173838819, 9027061226, 8879340792, 8730699259,
  8581107477, 8430500063, 8278917565, 8126333511, 7972710786, 7818075249, 7662366740, 7505620683, 7347762682, 7188813939,
  7028745662, 6867537029, 6705172129, 6541626689, 6376875232, 6210898860, 6043673939, 5875175970, 5705381227, 5534257401,
  5361800454, 5187955056, 5012689379, 4835969863, 4657760775, 4478023920, 4296719519, 4113804016, 3929231986, 3742954090,
  3554928882, 3365084498, 3173359139, 2979685778, 2783990892, 2586193792, 2386206052, 2183929112, 1979257410, 1772059852,
  1562195474, 1349502172, 1133790362, 914837522, 692371992, 466061993, 235487060, 0]

private def c170_out : List Nat :=
[0, 156191880, 311784428, 466777528, 621171057, 774964887, 928158880, 1080752892, 1232746771, 1384140355,
  1534933473, 1685125964, 1834717675, 1983708465, 2132098205, 2279886774, 2427074060, 2573659959, 2719644375, 2865027219,
  3009808412, 3153987881, 3297565560, 3440541392, 3582915326, 3724687318, 3865857331, 4006425335, 4146391306, 4285755227,
  4424517087, 4562676880, 4700234607, 4837190275, 4973543895, 5109295486, 5244445072, 5378992682, 5512938350, 5646282116,
  5779024024, 5911164122, 6042702464, 6173639106, 6303974110, 6433707542, 6562839471, 6691369970, 6819299117, 6946626991,
  7073353677, 7199479262, 7325003836, 7449927494, 7574250331, 7697972447, 7821093942, 7943614924, 8065535499, 8186855776,
  8307575866, 8427695881, 8547215936, 8666136148, 8784456635, 8902177516, 9019298912, 9135820944, 9251743736, 9367067411,
  9481792094, 9595917910, 9709444984, 9822373443, 9934703412, 10046435018, 10157568388, 10268103647, 10378040921, 10487380334,
  10596122012, 10704266078, 10811812656, 10918761867, 11025113832, 11130868671, 11236026502, 11340587441, 11444551602, 11547919099,
  11650690042, 11752864543, 11854442717, 11955424675, 12055810527, 12155600379, 12254794332, 12353392486, 12451394936, 12548801773,
  12645613087, 12741828964, 12837449485, 12932474727, 13026904761, 13120739654, 13213979468, 13306624259, 13398674077, 13490128968,
  13580988971, 13671254120, 13760924442, 13849999957, 13938480680, 14026366619, 14113657776, 14200354147, 14286455719, 14371962473,
  14456874381, 14541191406, 14624913504, 14708040622, 14790572698, 14872509661, 14953851429, 15034597913, 15114749011, 15194304614,
  15273264599, 15351628835, 15429397180, 15506569479, 15583145566, 15659125262, 15734508376, 15809294703, 15883484026, 15957076113,
  16030070719, 16102467584, 16174266433, 16245466974, 16316068902, 16386071892, 16455475605, 16524279682, 16592483747, 16660087404,
  16727090238, 16793491814, 16859291676, 16924489347, 16989084327, 17053076091, 17116464091, 17179247753, 17241426477, 17302999633,
  17363966564, 17424326582, 17484078967, 17543222966, 17601757791, 17659682616, 17716996576, 17773698764, 17829788231, 17885263978,
  17940124958, 17994370069, 18047998152, 18101007983, 18153398270, 18205167646, 18256314658, 18306837760, 18356735295, 18406005476,
  18454649712, 18502669393, 18550066254, 18596842180, 18642998488, 18688536478, 18733457407, 18777762537, 18821453113, 18864530361,
  18906995489, 18948849661, 18990094049, 19030729805, 19070758063, 19110179939, 19148996505, 19187208786, 19224817842, 19261824771,
  19298230542, 19334036077, 19369242391, 19403850453, 19437861240, 19471275852, 19504095171, 19536320032, 19567951281, 19598989801,
  19629436399, 19659291862, 19688556959, 19717232440, 19745319035, 19772817485, 19799728511, 19826052785, 19851790960, 19876943699,
  19901511646, 19925495487, 19948895826, 19971713152, 19993947998, 20015600876, 20036672828, 20057163867, 20077074475, 20096405116,
  20115156232, 20133328245, 20150921555, 20167936541, 20184373562, 20200232920, 20215514930, 20230219886, 20244348061, 20257899704,
  20270875043, 20283274247, 20295097499, 20306344960, 20317016767, 20327113034, 20336633814, 20345579175, 20353949160, 20361743789,
  20368963058, 20375606937, 20381675372, 20387168284, 20392085528, 20396426974, 20400192467, 20403381824, 20405994837, 20408031269,
  20409491375, 20410375808, 20410684152, 20410416050, 20409571026, 20408148577, 20406148258, 20403569505, 20400411721, 20396674838,
  20392358192, 20387461088, 20381982797, 20375922557, 20369279571, 20362053009, 20354242105, 20345845955, 20336863620, 20327294122,
  20317136551, 20306389852, 20295052930, 20283124759, 20270604160, 20257490252, 20243781882, 20229477739, 20214576464, 20199076654,
  20182976857, 20166275696, 20148971619, 20131063022, 20112548250, 20093425593, 20073693417, 20053349898, 20032393153, 20010821238,
  19988632348, 19965824518, 19942395408, 19918342932, 19893664860, 19868358756, 19842422351, 19815853034, 19788648420, 19760805698,
  19732322199, 19703195101, 19673421474, 19642998313, 19611922487, 19580190734, 19547799699, 19514745908, 19481025763, 19446635547,
  19411571374, 19375829359, 19339405311, 19302294879, 19264493538, 19225996579, 19186799097, 19146895980, 19106281889, 19064951250,
  19022898230, 18980116786, 18936600487, 18892342575, 18847335937, 18801573067, 18755046029, 18707746411, 18659665268, 18610793086,
  18561119632, 18510633900, 18459323991, 18407176956, 18354178603, 18300313214, 18245563191, 18189908523, 18133325131, 18076353938,
  18018993204, 17961302768, 17903309875, 17844920105, 17786131655, 17726938436, 17667342874, 17607343109, 17546937260, 17486123428,
  17424895304, 17363255340, 17301201576, 17238732029, 17175844698, 17112533038, 17048790418, 16984623882, 16920040556, 16855019828,
  16789554840, 16723662140, 16657334835, 16590575465, 16523405720, 16455789824, 16387720633, 16319200638, 16250237268, 16180818317,
  16110941355, 16040603913, 15969803514, 15898537639, 15826808841, 15754614572, 15681947078, 15608803703, 15535187035, 15461094385,
  15386533674, 15311491519, 15235948934, 15159913857, 15083383405, 15006448270, 14928934149, 14850921325, 14772406784, 14693387469,
  14613860283, 14533822084, 14453269687, 14372199863, 14290603433, 14208482981, 14125835136, 14042656477, 13958943534, 13874692783,
  13789894459, 13704551130, 13618659111, 13532214673, 13445214004, 13357646777, 13269515548, 13180816348, 13091545118, 13001697745,
  12911270049, 12820257783, 12728656626, 12636455258, 12543656148, 12450254753, 12356246449, 12261626531, 12166390213, 12070620395,
  11974385450, 11877504033, 11779985751, 11681810320, 11582972233, 11483481271, 11383316340, 11282471640, 11181036281, 11078909064,
  10976083801, 10872554209, 10768313843, 10663356140, 10557674414, 10451278956, 10344145594, 10236267199, 10127636446, 10018263881,
  9908123814, 9797208447, 9685528477, 9573056957, 9459843070, 9345839945, 9231019317, 9115372168, 8998889209, 8881560932,
  8763398434, 8644370790, 8524467706, 8403678628, 8281992660, 8159421099, 8035929915, 7911507236, 7786140857, 7659852502,
  7532613002, 7404356956, 7275124892, 7144890316, 7013616093, 6881328058, 6747966028, 6613565402, 6478051758, 6341446270,
  6203720117, 6064852446, 5924827315, 5783620416, 5641206236, 5497565839, 5352675550, 5206510826, 5059047897, 4910254402,
  4760126252, 4608608059, 4455667933, 4301272250, 4145385204, 3987968523, 3828982342, 3668383013, 3506125008, 3342158875,
  3176443042, 3008905506, 2839484309, 2668112245, 2494715586, 2319213408, 2141517008, 1961527501, 1779138935, 1594219739,
  1406628350, 1216201898, 1022749775, 826048027, 625822846, 421738871, 213368474, 0]

private def c172_m0 : List Nat :=
[0, 154374696, 308156808, 461346190, 613942685, 765946146, 917356435, 1068173422, 1218396986, 1368027016,
  1517063411, 1665506079, 1813354936, 1960609904, 2107270914, 2253337903, 2398810816, 2543689604, 2687974225, 2831664644,
  2974760832, 3117262766, 3259170431, 3400483816, 3541202916, 3681327733, 3820858274, 3959794551, 4098136582, 4235884390,
  4373038002, 4509597451, 4645562777, 4780934022, 4915711235, 5049894467, 5183483775, 5316479219, 5448880863, 5580688776,
  5711903030, 5842523700, 5972550864, 6101984605, 6230825008, 6359072162, 6486726157, 6613787088, 6740255053, 6866130151,
  6991412485, 7116102158, 7240199277, 7363703953, 7486616297, 7608936421, 7730664440, 7851800469, 7972344626, 8092297029,
  8211657798, 8330427054, 8448604920, 8566191517, 8683186970, 8799591402, 8915404938, 9030627703, 9145259821, 9259301418,
  9372752618, 9485613547, 9597884329, 9709565087, 9820655945, 9931157026, 10041068451, 10150390342, 10259122818, 10367265997,
  10474819997, 10581784933, 10688160919, 10793948067, 10899146487, 11003756287, 11107777572, 11211210450, 11314055030, 11416311418,
  11517979717, 11619060027, 11719552445, 11819457063, 11918773969, 12017503249, 12115644986, 12213199259, 12310166143, 12406545707,
  12502338016, 12597543130, 12692161102, 12786191982, 12879635813, 12972492634, 13064762475, 13156445364, 13247541319, 13338050354,
  13427972476, 13517307685, 13606055975, 13694217335, 13781791745, 13868779177, 13955179595, 14040992956, 14126219207, 14210858288,
  14294910130, 14378374653, 14461251769, 14543541380, 14625243379, 14706357648, 14786884057, 14866822469, 14946172734, 15024934690,
  15103108164, 15180692971, 15257688913, 15334095779, 15409913346, 15485141376, 15559779617, 15633827804, 15707285656, 15780152877,
  15852429155, 15924114162, 15995207553, 16065708965, 16135618017, 16204934311, 16273657427, 16341786927, 16409322353, 16476263224,
  16542609038, 16608359269, 16673513367, 16738070757, 16802030837, 16865392979, 16928156526, 16990320790, 17051885053, 17112848564,
  17173210537, 17232970150, 17292126543, 17350678813, 17408626016, 17465967161, 17522701208, 17578827064, 17634343578, 17689249539,
  17743543666, 17797224606, 17850290923, 17902741086, 17954573460, 18005786279, 18056380911, 18106358706, 18155720995, 18204469092,
  18252604651, 18300129474, 18347044805, 18393351870, 18439051852, 18484145941, 18528635310, 18572521113, 18615804488, 18658486529,
  18700568337, 18742050996, 18782935572, 18823223114, 18862914625, 18902011066, 18940513431, 18978422751, 19015739931, 19052465831,
  19088601402, 19124147549, 19159105187, 19193475352, 19227258865, 19260456502, 19293069048, 19325097327, 19356542087, 19387404057,
  19417683949, 19447382456, 19476500251, 19505038019, 19532996426, 19560376090, 19587177608, 19613401590, 19639048626, 19664119349,
  19688614311, 19712533950, 19735878748, 19758649166, 19780846191, 19802469791, 19823520400, 19843998432, 19863904282, 19883238323,
  19902000909, 19920192373, 19937813027, 19954863128, 19971342947, 19987252733, 20002592714, 20017363096, 20031564064, 20045195746,
  20058258282, 20070751791, 20082676370, 20094032093, 20104818973, 20115037038, 20124686294, 20133766721, 20142278277, 20150220895,
  20157594485, 20164398931, 20170634052, 20176299683, 20181395634, 20185921688, 20189877602, 20193263108, 20196078420, 20198324149,
  20199999848, 20201105128, 20201639485, 20201602386, 20200993357, 20199811805, 20198057107, 20195729161, 20192827277, 20189350734,
  20185298778, 20180670621, 20175465444, 20169682391, 20163320673, 20156379364, 20148857502, 20140754088, 20132068190, 20122798733,
  20112944602, 20102504751, 20091477983, 20079863394, 20067659814, 20054865914, 20041480320, 20027501613, 20012928327, 19997759069,
  19981992274, 19965626326, 19948659557, 19931090246, 19912916747, 19894137227, 19874749793, 19854752493, 19834143512, 19812920877,
  19791082245, 19768625523, 19745548476, 19721848666, 19697523820, 19672571328, 19646988800, 19620773428, 19593922543, 19566433325,
  19538302849, 19509528113, 19480105992, 19450033231, 19419306484, 19387922286, 19355877050, 19323167071, 19289788478, 19255737399,
  19221009663, 19185600936, 19149506715, 19112722314, 19075242854, 19037063250, 18998178194, 18958582144, 18918269302, 18877233664,
  18835468840, 18792968118, 18749724435, 18705730339, 18660977952, 18615458925, 18569164383, 18522084888, 18474210290, 18425529675,
  18376031247, 18325702169, 18274528378, 18222494300, 18169582501, 18115773164, 18061042448, 18005927367, 17950426217, 17894537266,
  17838258774, 17781650580, 17724739930, 17667432402, 17609726194, 17551615217, 17493101897, 17434184374, 17374860767, 17315129177,
  17254983295, 17194425573, 17133454051, 17072066746, 17010261657, 16948032239, 16885371861, 16822287567, 16758786483, 16694847997,
  16630465251, 16565654793, 16500409731, 16434732603, 16368645100, 16302111446, 16235124497, 16167686745, 16099805617, 16031468908,
  15962674188, 15893418989, 15823700833, 15753517200, 15682870644, 15611758617, 15540173365, 15468112232, 15395577806, 15322567398,
  15249088929, 15175129016, 15100668673, 15025715838, 14950267628, 14874414735, 14797982856, 14721052275, 14643619976, 14565682903,
  14487237959, 14408282002, 14328811847, 14248824265, 14168310077, 14087271867, 14005706264, 13923609848, 13840979147, 13757810638,
  13674094556, 13589833469, 13505023692, 13419661496, 13333743069, 13247258084, 13160209097, 13072592140, 12984403152, 12895638021,
  12806292567, 12716362543, 12625843628, 12534724502, 12443007634, 12350688481, 12257762420, 12164224745, 12070070669, 11975383093,
  11880230390, 11784431215, 11687995176, 11590901987, 11493146142, 11394737422, 11295654733, 11195892275, 11095539158, 10994494183,
  10892751162, 10790303812, 10687145688, 10583270227, 10478670743, 10373357527, 10267306407, 10160510254, 10052961743, 9944671420,
  9835613596, 9725780471, 9615182743, 9503793465, 9391661820, 9278740937, 9165002551, 9050437644, 8935036927, 8818790892,
  8701710636, 8583765234, 8464944392, 8345237556, 8224633830, 8103144511, 7980735569, 7857395132, 7733110995, 7607904882,
  7481747624, 7354573820, 7226423998, 7097271665, 6967079684, 6835873892, 6703594104, 6570275720, 6435844318, 6300321072,
  6163677162, 6025891733, 5886948844, 5746824187, 5605492249, 5462934094, 5319126047, 5174043565, 5027662878, 4879951625,
  4730905717, 4580469766, 4428611882, 4275298441, 4120493637, 3964159198, 3806255259, 3646738172, 3485562409, 3322678518,
  3158044927, 2991589633, 2823250678, 2652960856, 2480646439, 2306226503, 2129612346, 1950705081, 1769398757, 1585561803,
  1399052656, 1209708446, 1017338565, 821719059, 622576120, 419574387, 212286232, 0]

private def c172_out : List Nat :=
[0, 154373803, 308155026, 461343522, 613939136, 765941720, 917351136, 1068167255, 1218389954, 1368019123,
  1517054662, 1665496478, 1813344487, 1960598612, 2107258783, 2253324937, 2398797019, 2543674980, 2687958779, 2831648380,
  2974743754, 3117244879, 3259151739, 3400464323, 3541182627, 3681306652, 3820836406, 3959771901, 4098113154, 4235860188,
  4373013030, 4509571714, 4645536279, 4780906768, 4915683229, 5049865714, 5183454279, 5316448985, 5448849896, 5580657080,
  5711870609, 5842490559, 5972517008, 6101950038, 6230789735, 6359036187, 6486689485, 6613749724, 6740217001, 6866091416,
  6991373071, 7116062070, 7240158520, 7363662532, 7486574216, 7608893685, 7730621053, 7851756436, 7972299952, 8092251718,
  8211611855, 8330380484, 8448557727, 8566143707, 8683138547, 8799542371, 8915355303, 9030577469, 9145208993, 9259250000,
  9372700616, 9485560965, 9597831171, 9709511359, 9820601651, 9931102171, 10041013040, 10150334379, 10259066308, 10367208945,
  10474762407, 10581726810, 10688102267, 10793888891, 10899086792, 11003696077, 11107716853, 11211149226, 11313993306, 11416249199,
  11517917008, 11618996833, 11719488770, 11819392911, 11918709346, 12017438159, 12115579434, 12213133250, 12310099681, 12406478797,
  12502270663, 12597475338, 12692092876, 12786123327, 12879566734, 12972423135, 13064692561, 13156375039, 13247470588, 13337979222,
  13427900947, 13517235764, 13605983667, 13694144644, 13781718676, 13868705734, 13955105784, 14040918781, 14126144673, 14210783400,
  14294834892, 14378299070, 14461175845, 14543465120, 14625166787, 14706280728, 14786806815, 14866744909, 14946094861, 15024856508,
  15103029678, 15180614186, 15257609833, 15334016409, 15409833690, 15485061438, 15559699402, 15633747317, 15707204901, 15780071859,
  15852347878, 15924032631, 15995125772, 16065626938, 16135535749, 16204851806, 16273574690, 16341703963, 16409239166, 16476179818,
  16542525418, 16608275439, 16673429332, 16737986521, 16801946405, 16865308355, 16928071714, 16990235794, 17051799878, 17112763214,
  17173125017, 17232884464, 17292040695, 17350592808, 17408539858, 17465880854, 17522614756, 17578740471, 17634256849, 17689162678,
  17743456678, 17797137495, 17850203693, 17902653742, 17954486006, 18005698719, 18056293250, 18106270947, 18155633143, 18204381151,
  18252516625, 18300041367, 18346956621, 18393263613, 18438963526, 18484057550, 18528546858, 18572432604, 18615715926, 18658397917,
  18700479680, 18741962298, 18782846837, 18823134345, 18862825826, 18901922241, 18940424584, 18978333885, 19015651050, 19052376939,
  19088512502, 19124058645, 19159016283, 19193386451, 19227169971, 19260367618, 19292980177, 19325008473, 19356453253, 19387315248,
  19417595168, 19447293706, 19476411536, 19504949342, 19532907791, 19560287499, 19587089065, 19613313098, 19638960189, 19664030970,
  19688525993, 19712445697, 19735790562, 19758561051, 19780758150, 19802381827, 19823432516, 19843910632, 19863816568, 19883150699,
  19901913378, 19920104938, 19937725691, 19954775894, 19971255818, 19987165711, 20002505802, 20017276298, 20031477383, 20045109184,
  20058171842, 20070665477, 20082590185, 20093946039, 20104733053, 20114951255, 20124600650, 20133681219, 20142192920, 20150135686,
  20157509426, 20164314025, 20170549302, 20176215092, 20181311204, 20185837422, 20189793503, 20193179178, 20195994662, 20198240565,
  20199916441, 20201021901, 20201556440, 20201519526, 20200910684, 20199729322, 20197974816, 20195647065, 20192745378, 20189269034,
  20185217280, 20180589328, 20175384357, 20169601513, 20163240006, 20156298911, 20148777265, 20140674070, 20131988393, 20122719159,
  20112865254, 20102425631, 20091399093, 20079784737, 20067581391, 20054787727, 20041402372, 20027423907, 20012850865, 19997681853,
  19981915305, 19965549607, 19948583090, 19931014033, 19912840791, 19894061529, 19874674355, 19854677317, 19834068601, 19812846232,
  19791007869, 19768551418, 19745474644, 19721775109, 19697450540, 19672498326, 19646916078, 19620700989, 19593850389, 19566361458,
  19538231270, 19509456824, 19480034995, 19449962528, 19419236077, 19387852177, 19355807240, 19323097563, 19289719274, 19255668501,
  19220941072, 19185532654, 19149438744, 19112654656, 19075175510, 19036996222, 18998111483, 18958515752, 18918203232, 18877167917,
  18835403418, 18792903023, 18749659668, 18705665902, 18660913846, 18615395152, 18569100945, 18522021786, 18474147526, 18425467251,
  18375969164, 18325640429, 18274466983, 18222433251, 18169521800, 18115712812, 18060982447, 18005867717, 17950366918, 17894478318,
  17838200177, 17781592334, 17724682034, 17667374857, 17609669000, 17551558374, 17493045405, 17434128233, 17374804977, 17315073737,
  17254928206, 17194370835, 17133399664, 17072012710, 17010207972, 16947978905, 16885318878, 16822234935, 16758734202, 16694796067,
  16630413672, 16565603565, 16500358853, 16434682076, 16368594924, 16302061621, 16235075023, 16167637621, 16099756844, 16031420486,
  15962626117, 15893371268, 15823653462, 15753470180, 15682823975, 15611712299, 15540127398, 15468066616, 15395532541, 15322522484,
  15249044366, 15175084804, 15100624812, 15025672328, 14950224469, 14874371927, 14797940399, 14721010168, 14643578220, 14565641498,
  14487196905, 14408241299, 14328771495, 14248784263, 14168270426, 14087232567, 14005667315, 13923571249, 13840940899, 13757772741,
  13674057010, 13589796274, 13504986848, 13419625003, 13333706927, 13247222293, 13160173657, 13072557050, 12984368413, 12895603633,
  12806258530, 12716328857, 12625810293, 12534691518, 12442975001, 12350656199, 12257730488, 12164193163, 12070039438, 11975352213,
  11880199861, 11784401037, 11687965348, 11590872510, 11493117016, 11394708647, 11295626309, 11195864202, 11095511436, 10994466812,
  10892724142, 10790277143, 10687119370, 10583244260, 10478645127, 10373332262, 10267281493, 10160485691, 10052937531, 9944647559,
  9835590085, 9725757310, 9615159933, 9503771006, 9391639712, 9278719180, 9164981145, 9050416589, 8935016223, 8818770539,
  8701690634, 8583745583, 8464925092, 8345218607, 8224615232, 8103126264, 7980717673, 7857377587, 7733093801, 7607888039,
  7481731132, 7354557679, 7226408208, 7097256225, 6967064595, 6835859153, 6703579716, 6570261683, 6435830632, 6300307737,
  6163664177, 6025879099, 5886936561, 5746812255, 5605480668, 5462922864, 5319115168, 5174033037, 5027652701, 4879941799,
  4730896242, 4580460642, 4428603109, 4275290019, 4120485566, 3964151478, 3806247890, 3646731154, 3485555742, 3322672202,
  3158038962, 2991584019, 2823245415, 2652955943, 2480641877, 2306222292, 2129608485, 1950701571, 1769395598, 1585558995,
  1399050199, 1209706340, 1017336810, 821717655, 622575067, 419573685, 212285881, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 517 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 387 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 93883620 94611400 1000000 tailC_130_1024 387 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 247652674149 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    247652674149 * 727780 ^ 80 ≤ 3 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 3 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 517, (runPrimalTours 517 130 1024 80 (gsInitList180 517)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 517) (b := 130) (epsP := 1024) (s_sub_b := 387) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 93883620) (bp := 94611400) (p := 727780) (q := 1000000)
    (D := 1000000000) (A := 247652674149) (B := 3) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 517 170 44000 8 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 347) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 517 172 44000 14 c170_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 345) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 517 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 345) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 517 172 44000 23 c170_out = c172_out := by
  have ha0 : runPrimalTours 517 172 44000 14 c170_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 517 172 44000 23 c170_out = c172_out :=
    (congrArg (fun t => runPrimalTours 517 172 44000 t c170_out) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 517 172 44000 14 9 c170_out).trans
        ((congrArg (runPrimalTours 517 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 517 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 517 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 154373798 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 517 W14_D_FIN W14_EPS_172 (runCone 517 w14OuterCone c172_out) = 154373798 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 154373798 D24 (995538 * 995538) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 517 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 517 517 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 517 517 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 517, (gsSchedUQ24_180 517 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 517 w14OuterStages = (runPrimalTours 517 172 W14_EPS_172 23 (runPrimalTours 517 170 W14_EPS_172 8 (runPrimalTours 517 130 W14_EPS_PRE 80 (gsInitList180 517)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 517 w14OuterStages = (runPrimalTours 517 172 44000 23 (runPrimalTours 517 170 44000 8 (runPrimalTours 517 130 1024 80 (gsInitList180 517)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 517, (runPrimalTours 517 170 44000 8 (runPrimalTours 517 130 1024 80 (gsInitList180 517))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 8 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 517 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 517) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 517) (le_refl 517)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 517) (le_refl 517)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 154373798 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 517 W14_D_FIN W14_EPS_172
            (runCone 517 w14OuterCone (gsSchedUQ24_180 517 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 517 W14_D_FIN W14_EPS_172 (runCone 517 w14OuterCone c172_out) := hmono_n
      _ = 154373798 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((154373798 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((995538 * 995538 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
