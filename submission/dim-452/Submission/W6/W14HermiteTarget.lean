import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 452` Hermite Multiplier (`gamma = 563559 / 10000 = 56.355900`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x23` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `135280942` (`gamma_exact = 56.355861 <= 56.355900`).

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
def W14_GAMMA_NUM : Nat := 563559
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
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
[0, 1139175488, 2273299200, 3402371136, 4526391296, 5645359680, 6759276288, 7868141120, 8971954176, 10070715456,
  11164424960, 12253082688, 13336688640, 14415242816, 15488745216, 16557195840, 17620594688, 18678941760, 19732237056, 20780480576,
  21823672320, 22861812288, 23894900480, 24922936896, 25945921536, 26963854400, 27976735488, 28984564800, 29987342336, 30985068096,
  31977742080, 32965364288, 33947934720, 34925453376, 35897920256, 36865335360, 37827698688, 38785010240, 39737270016, 40684478016,
  41626634240, 42563738688, 43495791360, 44422792256, 45344741376, 46261638720, 47173484288, 48080278080, 48982020096, 49878710336,
  50770348800, 51656935488, 52538470400, 53414953536, 54286384896, 55152764480, 56014092288, 56870368320, 57721592576, 58567765056,
  59408885760, 60244954688, 61075971840, 61901937216, 62722850816, 63538712640, 64349522688, 65155280960, 65955987456, 66751642176,
  67542245120, 68327796288, 69108295680, 69883743296, 70654139136, 71419483200, 72179775488, 72935016000, 73685204736, 74430341696,
  75170426880, 75905460288, 76635441920, 77360371776, 78080249856, 78795076160, 79504850688, 80209573440, 80909244416, 81603863616,
  82293431040, 82977946688, 83657410560, 84331822656, 85001182976, 85665491520, 86324748288, 86978953280, 87628106496, 88272207936,
  88911257600, 89545255488, 90174201600, 90798095936, 91416938496, 92030729280, 92639468288, 93243155520, 93841790976, 94435374656,
  95023906560, 95607386688, 96185815040, 96759191616, 97327516416, 97890789440, 98449010688, 99002180160, 99550297856, 100093363776,
  100631377920, 101164340288, 101692250880, 102215109696, 102732916736, 103245672000, 103753375488, 104256027200, 104753627136, 105246175296,
  105733671680, 106216116288, 106693509120, 107165850176, 107633139456, 108095376960, 108552562688, 109004696640, 109451778816, 109893809216,
  110330787840, 110762714688, 111189589760, 111611413056, 112028184576, 112439904320, 112846572288, 113248188480, 113644752896, 114036265536,
  114422726400, 114804135488, 115180492800, 115551798336, 115918052096, 116279254080, 116635404288, 116986502720, 117332549376, 117673544256,
  118009487360, 118340378688, 118666218240, 118987006016, 119302742016, 119613426240, 119919058688, 120219639360, 120515168256, 120805645376,
  121091070720, 121371444288, 121646766080, 121917036096, 122182254336, 122442420800, 122697535488, 122947598400, 123192609536, 123432568896,
  123667476480, 123897332288, 124122136320, 124341888576, 124556589056, 124766237760, 124970834688, 125170379840, 125364873216, 125554314816,
  125738704640, 125918042688, 126092328960, 126261563456, 126425746176, 126584877120, 126738956288, 126887983680, 127031959296, 127170883136,
  127304755200, 127433575488, 127557344000, 127676060736, 127789725696, 127898338880, 128001900288, 128100409920, 128193867776, 128282273856,
  128365628160, 128443930688, 128517181440, 128585380416, 128648527616, 128706623040, 128759666688, 128807658560, 128850598656, 128888486976,
  128921323520, 128949108288, 128971841280, 128989522496, 129002151936, 129009729600, 129012255488, 129009729600, 129002151936, 128989522496,
  128971841280, 128949108288, 128921323520, 128888486976, 128850598656, 128807658560, 128759666688, 128706623040, 128648527616, 128585380416,
  128517181440, 128443930688, 128365628160, 128282273856, 128193867776, 128100409920, 128001900288, 127898338880, 127789725696, 127676060736,
  127557344000, 127433575488, 127304755200, 127170883136, 127031959296, 126887983680, 126738956288, 126584877120, 126425746176, 126261563456,
  126092328960, 125918042688, 125738704640, 125554314816, 125364873216, 125170379840, 124970834688, 124766237760, 124556589056, 124341888576,
  124122136320, 123897332288, 123667476480, 123432568896, 123192609536, 122947598400, 122697535488, 122442420800, 122182254336, 121917036096,
  121646766080, 121371444288, 121091070720, 120805645376, 120515168256, 120219639360, 119919058688, 119613426240, 119302742016, 118987006016,
  118666218240, 118340378688, 118009487360, 117673544256, 117332549376, 116986502720, 116635404288, 116279254080, 115918052096, 115551798336,
  115180492800, 114804135488, 114422726400, 114036265536, 113644752896, 113248188480, 112846572288, 112439904320, 112028184576, 111611413056,
  111189589760, 110762714688, 110330787840, 109893809216, 109451778816, 109004696640, 108552562688, 108095376960, 107633139456, 107165850176,
  106693509120, 106216116288, 105733671680, 105246175296, 104753627136, 104256027200, 103753375488, 103245672000, 102732916736, 102215109696,
  101692250880, 101164340288, 100631377920, 100093363776, 99550297856, 99002180160, 98449010688, 97890789440, 97327516416, 96759191616,
  96185815040, 95607386688, 95023906560, 94435374656, 93841790976, 93243155520, 92639468288, 92030729280, 91416938496, 90798095936,
  90174201600, 89545255488, 88911257600, 88272207936, 87628106496, 86978953280, 86324748288, 85665491520, 85001182976, 84331822656,
  83657410560, 82977946688, 82293431040, 81603863616, 80909244416, 80209573440, 79504850688, 78795076160, 78080249856, 77360371776,
  76635441920, 75905460288, 75170426880, 74430341696, 73685204736, 72935016000, 72179775488, 71419483200, 70654139136, 69883743296,
  69108295680, 68327796288, 67542245120, 66751642176, 65955987456, 65155280960, 64349522688, 63538712640, 62722850816, 61901937216,
  61075971840, 60244954688, 59408885760, 58567765056, 57721592576, 56870368320, 56014092288, 55152764480, 54286384896, 53414953536,
  52538470400, 51656935488, 50770348800, 49878710336, 48982020096, 48080278080, 47173484288, 46261638720, 45344741376, 44422792256,
  43495791360, 42563738688, 41626634240, 40684478016, 39737270016, 38785010240, 37827698688, 36865335360, 35897920256, 34925453376,
  33947934720, 32965364288, 31977742080, 30985068096, 29987342336, 28984564800, 27976735488, 26963854400, 25945921536, 24922936896,
  23894900480, 22861812288, 21823672320, 20780480576, 19732237056, 18678941760, 17620594688, 16557195840, 15488745216, 14415242816,
  13336688640, 12253082688, 11164424960, 10070715456, 8971954176, 7868141120, 6759276288, 5645359680, 4526391296, 3402371136,
  2273299200, 1139175488, 0]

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
[0, 163499705, 326279982, 488340867, 649682398, 810304611, 970207545, 1129391239, 1287855731, 1445601061,
  1602627268, 1758934393, 1914522475, 2069391554, 2223541670, 2376972863, 2529685172, 2681678635, 2832953292, 2983509180,
  3133346336, 3282464796, 3430864596, 3578545769, 3725508349, 3871752367, 4017277853, 4162084836, 4306173342, 4449543395,
  4592195018, 4734128231, 4875343052, 5015839496, 5155617575, 5294677298, 5433018671, 5570641697, 5707546375, 5843732700,
  5979200663, 6113950250, 6247981444, 6381294222, 6513888556, 6645764414, 6776921756, 6907360538, 7037080708, 7166082209,
  7294364976, 7421928937, 7548774012, 7674900112, 7800307141, 7924994992, 8048963550, 8172212688, 8294742268, 8416552142,
  8537642149, 8658012114, 8777661848, 8896591147, 9014799791, 9132287542, 9249054179, 9365099500, 9480423321, 9595025473,
  9708905804, 9822064177, 9934500477, 10046214598, 10157206449, 10267475954, 10377023050, 10485847690, 10593949838, 10701329471,
  10807986580, 10913921167, 11019133246, 11123622841, 11227389989, 11330434736, 11432757139, 11534357265, 11635235189, 11735390996,
  11834824780, 11933536643, 12031526695, 12128795054, 12225341844, 12321167197, 12416271251, 12510654151, 12604316047, 12697257096,
  12789477458, 12880977299, 12971756789, 13061816102, 13151155416, 13239774913, 13327674783, 13414855227, 13501316449, 13587058653,
  13672082046, 13756386832, 13839973219, 13922841412, 14004991616, 14086424041, 14167138895, 14247136384, 14326416712, 14404980079,
  14482826683, 14559956718, 14636370376, 14712067844, 14787049306, 14861314939, 14934864917, 15007699407, 15079818572, 15151222569,
  15221911547, 15291885652, 15361145023, 15429689791, 15497520079, 15564636000, 15631037659, 15696725150, 15761698559, 15825957960,
  15889503416, 15952334978, 16014452686, 16075856568, 16136546638, 16196522897, 16255785333, 16314333920, 16372168616, 16429289362,
  16485696085, 16541388693, 16596367077, 16650631110, 16704180646, 16757015519, 16809135544, 16860540513, 16911230197, 16961204344,
  17010462679, 17059004902, 17106830687, 17153939682, 17200331508, 17246005756, 17290961989, 17335199738, 17378718504, 17421517752,
  17463596913, 17504955381, 17545592511, 17585507619, 17624699977, 17663168815, 17700913315, 17737932612, 17774225790, 17809791877,
  17844629844, 17878738603, 17912117000, 17944763812, 17976677743, 18007857419, 18038301381, 18068008077, 18096975857, 18125202959,
  18152687502, 18179427468, 18205420689, 18230664820, 18255157306, 18278900270, 18301895881, 18324146186, 18345653071, 18366418469,
  18386444276, 18405733071, 18424286073, 18442105108, 18459191965, 18475548396, 18491176116, 18506076802, 18520252094, 18533703595,
  18546432825, 18558441312, 18569730546, 18580301979, 18590157026, 18599297064, 18607723384, 18615437286, 18622440034, 18628732851,
  18634316923, 18639193347, 18643363231, 18646827644, 18649587616, 18651644137, 18652998158, 18653650590, 18653602302, 18652854072,
  18651406689, 18649260901, 18646417417, 18642876902, 18638639979, 18633707906, 18628082456, 18621763993, 18614752954, 18607049614,
  18598654206, 18589567035, 18579788242, 18569317922, 18558156855, 18546305037, 18533762416, 18520528893, 18506604318, 18491988494,
  18476681174, 18460682190, 18443991192, 18426607777, 18408531488, 18389761953, 18370298607, 18350140827, 18329288078, 18307739623,
  18285495108, 18262553821, 18238914839, 18214577177, 18189539785, 18163801549, 18137361448, 18110218233, 18082370583, 18053817108,
  18024556345, 17994586928, 17963907241, 17932515588, 17900410194, 17867589463, 17834051588, 17799794274, 17764815553, 17729113271,
  17692685004, 17655528546, 17617641244, 17579020739, 17539664118, 17499568653, 17458731415, 17417149338, 17374819258, 17331737847,
  17287901608, 17243306925, 17197950028, 17151826987, 17104933720, 17057265929, 17008819316, 16959589193, 16909570661, 16858758601,
  16807147659, 16754732228, 16701506439, 16647464132, 16592598845, 16536903787, 16480371900, 16422995628, 16364766996, 16305677577,
  16245718442, 16184880110, 16123152493, 16060524823, 15996985602, 15932522412, 15867121846, 15800769355, 15733449041, 15665143418,
  15595833045, 15525496078, 15454107606, 15381637933, 15308692611, 15235279563, 15161385410, 15086991168, 15012104778, 14936723359,
  14860937607, 14784573221, 14707710488, 14630346395, 14552477890, 14474101878, 14395215220, 14315814735, 14235897196, 14155453428,
  14074486019, 13992991601, 13910966756, 13828408017, 13745311865, 13661668537, 13577480606, 13492744391, 13407456166, 13321612123,
  13235201939, 13148228175, 13060686866, 12972573956, 12883885337, 12794616834, 12704764203, 12614323129, 12523282297, 12431644180,
  12339404240, 12246557858, 12153100335, 12059026888, 11964420424, 11869349321, 11773632241, 11677278796, 11580268707, 11482596474,
  11384271884, 11285273849, 11185596575, 11085329179, 10984370469, 10882714264, 10780354288, 10677284104, 10573497155, 10468986765,
  10363763231, 10257802390, 10151097121, 10043640108, 9935441906, 9826476835, 9716737104, 9606233422, 9494938851, 9382902584,
  9270077762, 9156436129, 9041968680, 8926666137, 8810519004, 8693538391, 8575693387, 8456973711, 8337368821, 8216867838,
  8095482072, 7973177510, 7849942296, 7725764241, 7600665086, 7474615682, 7347550646, 7219510527, 7090468851, 6960388504,
  6829295345, 6697129214, 6563925535, 6429609913, 6294203549, 6157677651, 6020011396, 5881188875, 5741185814, 5599976735,
  5457542742, 5313860200, 5168904609, 5022652245, 4875070797, 4726156229, 4575853210, 4424129911, 4270952774, 4116286065,
  3960091589, 3802329566, 3642956442, 3481926790, 3319191273, 3154708443, 2988406438, 2820223458, 2650092475, 2477939968,
  2303685247, 2127239886, 1948505324, 1767376001, 1583720822, 1397398823, 1208247900, 1016078468, 820668007, 621744855,
  418977235, 211944680, 0]

private def eVec130 : List Nat :=
[0, 10754980, 21462746, 32122947, 42735237, 53299272, 63814714, 74281228, 84698485, 95066157,
  105383921, 115651459, 125868456, 136034602, 146149588, 156213112, 166224874, 176184580, 186091938, 195946659,
  205748462, 215497064, 225192191, 234833569, 244420931, 253954010, 263432547, 272856284, 282224966, 291538345,
  300796174, 309998210, 319144214, 328233951, 337267189, 346243701, 355163262, 364025650, 372830649, 381578044,
  390267626, 398899188, 407472526, 415987440, 424443734, 432841216, 441179695, 449458986, 457678906, 465839275,
  473939918, 481980661, 489961336, 497881775, 505741818, 513541303, 521280075, 528957980, 536574868, 544130593,
  551625012, 559057983, 566429369, 573739036, 580986854, 588172693, 595296432, 602357953, 609357145, 616293902,
  623168124, 629979714, 636728583, 643414646, 650037821, 656598035, 663095216, 669529299, 675900223, 682207933,
  688452376, 694633505, 700751279, 706805658, 712796609, 718724103, 724588114, 730388621, 736125607, 741799059,
  747408968, 752955328, 758438138, 763857401, 769213122, 774505312, 779733984, 784899154, 790000844, 795039077,
  800013880, 804925285, 809773324, 814558036, 819279460, 823937640, 828532622, 833064456, 837533194, 841938892,
  846281609, 850561405, 854778344, 858932493, 863023922, 867052701, 871018907, 874922616, 878763908, 882542865,
  886259572, 889914115, 893506585, 897037072, 900505671, 903912477, 907257589, 910541108, 913763136, 916923777,
  920023138, 923061329, 926038459, 928954641, 931809990, 934604621, 937338653, 940012205, 942625400, 945178360,
  947671211, 950104078, 952477091, 954790379, 957044073, 959238306, 961373213, 963448929, 965465592, 967423339,
  969322312, 971162651, 972944499, 974668000, 976333298, 977940541, 979489876, 980981451, 982415416, 983791922,
  985111122, 986373168, 987578215, 988726417, 989817931, 990852914, 991831524, 992753919, 993620260, 994430708,
  995185423, 995884569, 996528308, 997116804, 997650222, 998128728, 998552487, 998921667, 999236435, 999496958,
  999703407, 999855950, 999954758, 1000000000, 999991848, 999930474, 999816050, 999648749, 999428743, 999156207,
  998831314, 998454239, 998025157, 997544243, 997011674, 996427845, 995793152, 995107986, 994372735, 993587784,
  992753516, 991870310, 990938543, 989958588, 988930815, 987855593, 986733286, 985564257, 984348865, 983087467,
  981780417, 980428066, 979030761, 977588850, 976102675, 974572577, 972998893, 971381960, 969722108, 968019670,
  966274972, 964488339, 962660094, 960790557, 958880045, 956928875, 954937358, 952905805, 950834524, 948723820,
  946573998, 944385357, 942158196, 939892812, 937589498, 935248547, 932870248, 930454888, 928002752, 925514123,
  922989283, 920428508, 917832077, 915200263, 912533338, 909831572, 907095234, 904324590, 901519902, 898681434,
  895809444, 892904192, 889965932, 886994918, 883991404, 880955637, 877887868, 874788341, 871657301, 868494991,
  865301651, 862077520, 858822834, 855537829, 852222738, 848877792, 845503221, 842099253, 838666113, 835204028,
  831713218, 828193905, 824646308, 821070645, 817467132, 813835983, 810177410, 806491625, 802778837, 799039253,
  795273080, 791480521, 787661781, 783817061, 779946560, 776050476, 772129007, 768182348, 764210692, 760214232,
  756193159, 752147661, 748077928, 743984144, 739866496, 735725167, 731560338, 727372192, 723160906, 718926660,
  714669629, 710389989, 706087914, 701763577, 697417148, 693048798, 688658696, 684247008, 679813900, 675359538,
  670884085, 666387703, 661870553, 657332796, 652774588, 648196088, 643597452, 638978835, 634340390, 629682271,
  625004627, 620307610, 615591368, 610856050, 606120732, 601385414, 596650096, 591914778, 587179460, 582444142,
  577708824, 572973506, 568238188, 563502870, 558767552, 554032234, 549296916, 544561598, 539826280, 535090962,
  530355644, 525620326, 520885008, 516149690, 511414372, 506679054, 501943736, 497208418, 492473100, 487737782,
  483002464, 478267146, 473531828, 468796510, 464061192, 459325874, 454590556, 449855238, 445119920, 440384602,
  435649284, 430913966, 426178648, 421443330, 416708012, 411972694, 407237376, 402502058, 397766740, 393031422,
  388296104, 383560786, 378825468, 374090150, 369354832, 364619514, 359884196, 355148878, 350413560, 345678242,
  340942924, 336207606, 331472288, 326736970, 322001652, 317266334, 312531016, 307795698, 303060380, 298325062,
  293589744, 288854426, 284119108, 279383790, 274648472, 269913154, 265177836, 260442518, 255707200, 250971882,
  246236564, 241501246, 236765928, 232030610, 227295292, 222559974, 217824656, 213089338, 208354020, 203618702,
  198883384, 194148066, 189412748, 184677430, 179942112, 175206794, 170471476, 165736158, 161000840, 156265522,
  151530204, 146794886, 142059568, 137324250, 132588932, 127853613, 123118294, 118382975, 113647656, 108912337,
  104177018, 99441699, 94706380, 89971061, 85235742, 80500423, 75765104, 71029785, 66294466, 61559147,
  56823828, 52088509, 47353190, 42617871, 37882552, 33147233, 28411914, 23676595, 18941276, 14205957,
  9470638, 4735319, 0]

private def u130 : List Nat :=
[0, 163499706, 326279983, 488340868, 649682399, 810304612, 970207546, 1129391240, 1287855732, 1445601062,
  1602627269, 1758934394, 1914522476, 2069391555, 2223541671, 2376972864, 2529685173, 2681678636, 2832953293, 2983509181,
  3133346337, 3282464797, 3430864597, 3578545770, 3725508350, 3871752368, 4017277854, 4162084837, 4306173343, 4449543396,
  4592195019, 4734128232, 4875343053, 5015839497, 5155617577, 5294677300, 5433018673, 5570641699, 5707546377, 5843732702,
  5979200665, 6113950252, 6247981446, 6381294224, 6513888558, 6645764416, 6776921758, 6907360540, 7037080710, 7166082211,
  7294364978, 7421928939, 7548774014, 7674900114, 7800307143, 7924994994, 8048963552, 8172212690, 8294742270, 8416552144,
  8537642151, 8658012116, 8777661850, 8896591149, 9014799793, 9132287544, 9249054181, 9365099502, 9480423323, 9595025475,
  9708905806, 9822064179, 9934500479, 10046214600, 10157206451, 10267475956, 10377023052, 10485847693, 10593949841, 10701329474,
  10807986583, 10913921170, 11019133249, 11123622844, 11227389992, 11330434739, 11432757142, 11534357268, 11635235192, 11735390999,
  11834824783, 11933536646, 12031526698, 12128795057, 12225341847, 12321167200, 12416271254, 12510654154, 12604316050, 12697257099,
  12789477461, 12880977302, 12971756792, 13061816105, 13151155419, 13239774916, 13327674786, 13414855230, 13501316452, 13587058656,
  13672082049, 13756386835, 13839973222, 13922841415, 14004991619, 14086424044, 14167138898, 14247136387, 14326416715, 14404980082,
  14482826686, 14559956721, 14636370379, 14712067847, 14787049309, 14861314942, 14934864920, 15007699410, 15079818575, 15151222572,
  15221911550, 15291885655, 15361145026, 15429689794, 15497520082, 15564636003, 15631037662, 15696725153, 15761698562, 15825957963,
  15889503419, 15952334981, 16014452689, 16075856571, 16136546641, 16196522900, 16255785336, 16314333923, 16372168619, 16429289365,
  16485696088, 16541388696, 16596367080, 16650631113, 16704180649, 16757015522, 16809135547, 16860540516, 16911230200, 16961204347,
  17010462682, 17059004905, 17106830690, 17153939685, 17200331511, 17246005759, 17290961992, 17335199741, 17378718507, 17421517755,
  17463596916, 17504955384, 17545592514, 17585507622, 17624699980, 17663168818, 17700913318, 17737932615, 17774225793, 17809791880,
  17844629847, 17878738606, 17912117003, 17944763815, 17976677746, 18007857422, 18038301384, 18068008080, 18096975860, 18125202962,
  18152687505, 18179427471, 18205420692, 18230664823, 18255157309, 18278900273, 18301895884, 18324146189, 18345653074, 18366418472,
  18386444279, 18405733074, 18424286076, 18442105111, 18459191968, 18475548399, 18491176119, 18506076805, 18520252097, 18533703598,
  18546432828, 18558441315, 18569730549, 18580301982, 18590157029, 18599297067, 18607723387, 18615437289, 18622440037, 18628732854,
  18634316926, 18639193350, 18643363234, 18646827647, 18649587619, 18651644140, 18652998161, 18653650593, 18653602305, 18652854075,
  18651406692, 18649260904, 18646417420, 18642876905, 18638639982, 18633707909, 18628082459, 18621763996, 18614752957, 18607049617,
  18598654209, 18589567038, 18579788245, 18569317925, 18558156858, 18546305040, 18533762419, 18520528896, 18506604321, 18491988497,
  18476681177, 18460682193, 18443991195, 18426607780, 18408531491, 18389761956, 18370298610, 18350140830, 18329288081, 18307739626,
  18285495111, 18262553824, 18238914842, 18214577180, 18189539788, 18163801552, 18137361451, 18110218236, 18082370586, 18053817111,
  18024556348, 17994586931, 17963907244, 17932515591, 17900410197, 17867589466, 17834051591, 17799794277, 17764815556, 17729113274,
  17692685007, 17655528549, 17617641247, 17579020742, 17539664121, 17499568656, 17458731418, 17417149341, 17374819261, 17331737850,
  17287901611, 17243306928, 17197950031, 17151826990, 17104933723, 17057265932, 17008819319, 16959589196, 16909570664, 16858758604,
  16807147662, 16754732231, 16701506442, 16647464135, 16592598848, 16536903790, 16480371903, 16422995631, 16364766999, 16305677580,
  16245718445, 16184880112, 16123152495, 16060524825, 15996985604, 15932522414, 15867121848, 15800769357, 15733449043, 15665143420,
  15595833047, 15525496080, 15454107608, 15381637935, 15308692613, 15235279565, 15161385412, 15086991170, 15012104780, 14936723361,
  14860937609, 14784573223, 14707710490, 14630346397, 14552477892, 14474101880, 14395215222, 14315814737, 14235897198, 14155453430,
  14074486021, 13992991603, 13910966758, 13828408019, 13745311867, 13661668539, 13577480608, 13492744393, 13407456168, 13321612125,
  13235201941, 13148228177, 13060686868, 12972573958, 12883885339, 12794616836, 12704764205, 12614323131, 12523282299, 12431644182,
  12339404242, 12246557860, 12153100337, 12059026890, 11964420426, 11869349323, 11773632243, 11677278798, 11580268709, 11482596476,
  11384271886, 11285273851, 11185596577, 11085329181, 10984370471, 10882714266, 10780354290, 10677284106, 10573497157, 10468986767,
  10363763233, 10257802392, 10151097122, 10043640109, 9935441907, 9826476836, 9716737105, 9606233423, 9494938852, 9382902585,
  9270077763, 9156436130, 9041968681, 8926666138, 8810519005, 8693538392, 8575693388, 8456973712, 8337368822, 8216867839,
  8095482073, 7973177511, 7849942297, 7725764242, 7600665087, 7474615683, 7347550647, 7219510528, 7090468852, 6960388505,
  6829295346, 6697129215, 6563925536, 6429609914, 6294203550, 6157677652, 6020011397, 5881188876, 5741185815, 5599976736,
  5457542743, 5313860201, 5168904610, 5022652246, 4875070798, 4726156230, 4575853211, 4424129912, 4270952775, 4116286066,
  3960091590, 3802329567, 3642956443, 3481926791, 3319191274, 3154708444, 2988406439, 2820223459, 2650092476, 2477939969,
  2303685248, 2127239887, 1948505325, 1767376002, 1583720823, 1397398824, 1208247901, 1016078469, 820668008, 621744856,
  418977236, 211944681, 0]

private def c172_m0 : List Nat :=
[0, 135282325, 269973875, 404074776, 537585152, 670505128, 802834829, 934574379, 1065723902, 1196283521,
  1326253359, 1455633538, 1584424179, 1712625401, 1840237323, 1967260062, 2093693733, 2219538450, 2344794325, 2469461468,
  2593539988, 2717029990, 2839931580, 2962244868, 3083969960, 3205106960, 3325655967, 3445617078, 3564990385, 3683775977,
  3801973938, 3919584352, 4036607299, 4153042852, 4268891082, 4384152052, 4498825823, 4612912448, 4726411977, 4839324454,
  4951649916, 5063388395, 5174539916, 5285104500, 5395082160, 5504472903, 5613276728, 5721493631, 5829123599, 5936166613,
  6042622645, 6148491659, 6253773611, 6358468450, 6462576115, 6566096536, 6669029634, 6771375321, 6873133499, 6974304060,
  7074886887, 7174881850, 7274288811, 7373107621, 7471338118, 7568980129, 7666033469, 7762497939, 7858373330, 7953659416,
  8048355961, 8142462714, 8235979408, 8328905763, 8421241482, 8512986254, 8604139751, 8694701627, 8784671520, 8874049049,
  8962833815, 9051025400, 9138623364, 9225627250, 9312036577, 9397850842, 9483069520, 9567692061, 9651717889, 9735146403,
  9817976975, 9900208947, 9981841632, 10062874312, 10143306235, 10223136616, 10302364633, 10380989425, 10459010091, 10536425685,
  10613235217, 10689437646, 10765031880, 10840016768, 10914391098, 10988153591, 11061302892, 11133837565, 11205756080, 11277056802,
  11347737965, 11417800937, 11487247067, 11556077687, 11624294111, 11691897992, 11758891134, 11825274780, 11891050155, 11956218443,
  12020780834, 12084738501, 12148092599, 12210844264, 12272994591, 12334544681, 12395495619, 12455848470, 12515604283, 12574764061,
  12633328765, 12691299389, 12748676965, 12805462397, 12861656545, 12917260360, 12972274748, 13026700623, 13080539021, 13133790764,
  13186456627, 13238537395, 13290033893, 13340946868, 13391277050, 13441025151, 13490191863, 13538777860, 13586783826, 13634210428,
  13681058283, 13727327989, 13773020155, 13818135372, 13862674273, 13906637410, 13950025221, 13992838187, 14035076770, 14076741957,
  14117833715, 14158352479, 14198298663, 14237672662, 14276474849, 14314705578, 14352365182, 14389453973, 14425972208, 14461920157,
  14497298070, 14532106175, 14566344679, 14600013766, 14633113563, 14665644212, 14697605831, 14728998517, 14759822344, 14790077325,
  14819763489, 14848880840, 14877429360, 14905409006, 14932819711, 14959661385, 14985933912, 15011637112, 15036770819, 15061334843,
  15085328967, 15108752949, 15131606520, 15153889895, 15175603684, 15196747440, 15217320775, 15237323184, 15256754135, 15275613154,
  15293899647, 15311612991, 15328753085, 15345319238, 15361310730, 15376726806, 15391566679, 15405829529, 15419514501, 15432620805,
  15445147516, 15457093672, 15468458273, 15479240388, 15489438942, 15499052819, 15508080974, 15516522210, 15524375623, 15531640042,
  15538314139, 15544396540, 15549885826, 15554780531, 15559079261, 15562780452, 15565882487, 15568383700, 15570282368, 15571576847,
  15572265302, 15572345841, 15571816512, 15570675500, 15568920831, 15566550164, 15563561405, 15559952319, 15555720468, 15550863579,
  15545379041, 15539264465, 15532517043, 15525134107, 15517112836, 15508450304, 15499143511, 15489189331, 15478584509, 15467325699,
  15455409436, 15442832133, 15429590085, 15415679422, 15401096271, 15385836460, 15369895657, 15353269358, 15335952878, 15317941336,
  15299229648, 15279812507, 15259684370, 15238839440, 15217271711, 15194974795, 15171941980, 15148166201, 15123640008, 15098355522,
  15072304394, 15045477750, 15017866151, 14989459447, 14960246725, 14930216188, 14899355000, 14867649097, 14835082905, 14801638991,
  14767297537, 14732034702, 14696387503, 14660354234, 14623933164, 14587122553, 14549982240, 14512539471, 14474699825, 14436461499,
  14397818404, 14358772965, 14319323323, 14279467598, 14239203889, 14198525889, 14157436049, 14115932408, 14074012985, 14031675778,
  13988914241, 13945721745, 13902105332, 13858072129, 13813601525, 13768686661, 13723344084, 13677566903, 13631357657, 13584738036,
  13537672263, 13490153195, 13442183324, 13393770077, 13344901249, 13295574411, 13245787093, 13195536818, 13144821066, 13093642392,
  13041998246, 12989880875, 12937287624, 12884221079, 12830678553, 12776667965, 12722175934, 12667183472, 12611698519, 12555718190,
  12499333179, 12442369182, 12384906482, 12326942064, 12268472873, 12209495810, 12150007734, 12090005461, 12029485760, 11968439454,
  11906869126, 11844771405, 11782142870, 11718980051, 11655279424, 11591031224, 11526238019, 11460896124, 11395001810, 11328551264,
  11261534161, 11193953056, 11125803980, 11057082874, 10987785625, 10917908053, 10847445910, 10776394876, 10704743632, 10632494646,
  10559643375, 10486185195, 10412115401, 10337429206, 10262209512, 10186524690, 10110193397, 10033225239, 9955599932, 9877311969,
  9798371131, 9718756324, 9638461748, 9557576513, 9475999419, 9393724279, 9310744810, 9227054567, 9142646987, 9057515385,
  8971670050, 8885086812, 8797758541, 8709677912, 8620855470, 8531265527, 8440900283, 8349770437, 8257849041, 8165185277,
  8071732276, 7977461771, 7882364746, 7786431911, 7689653757, 7592041382, 7493563862, 7394210902, 7293971947, 7192836103,
  7090814666, 6987873606, 6884001051, 6779184795, 6673446563, 6566757187, 6459051264, 6350369324, 6240684872, 6129960772,
  6018222861, 5905410955, 5791560453, 5676596933, 5560541569, 5443365540, 5325047993, 5205572986, 5084916211, 4963052154,
  4839961881, 4715621716, 4590007116, 4463094310, 4334850939, 4205272913, 4074304844, 3941914842, 3808069283, 3672732361,
  3535865804, 3397429747, 3257380542, 3115672660, 2972256651, 2827090942, 2680103529, 2531232456, 2380410515, 2227563980,
  2072611925, 1915465649, 1756026266, 1594187824, 1429818751, 1262777486, 1092901158, 919999158, 743847534, 564172476,
  380638624, 192818350, 0]

private def c172_out : List Nat :=
[0, 135280944, 269971121, 404070656, 537579675, 670498302, 802826662, 934564880, 1065713079, 1196271383,
  1326239914, 1455618794, 1584408144, 1712608084, 1840218732, 1967240206, 2093672620, 2219516089, 2344770725, 2469436637,
  2593513934, 2717002722, 2839903107, 2962215199, 3083939103, 3205074923, 3325622759, 3445582707, 3564954860, 3683739307,
  3801936132, 3919545419, 4036567247, 4153001690, 4268848818, 4384108696, 4498781383, 4612866933, 4726365396, 4839276815,
  4951601228, 5063338666, 5174489156, 5285052718, 5395029364, 5504419102, 5613221931, 5721437846, 5829066836, 5936108880,
  6042563951, 6148432013, 6253713022, 6358406926, 6462513665, 6566033169, 6668965359, 6771310147, 6873067434, 6974237114,
  7074819068, 7174813167, 7274219273, 7373037237, 7471266897, 7568908080, 7665960600, 7762424259, 7858298847, 7953584140,
  8048279901, 8142385878, 8235901805, 8328827402, 8421162372, 8512906404, 8604059169, 8694620323, 8784589502, 8873966326,
  8962750396, 9050941293, 9138538579, 9225541795, 9311950460, 9397764073, 9482982107, 9567604013, 9651629215, 9735057112,
  9817887075, 9900118447, 9981750540, 10062782637, 10143213986, 10223043802, 10302271262, 10380895506, 10458915632, 10536330695,
  10613139705, 10689341621, 10764935350, 10839919742, 10914293584, 10988055597, 11061204428, 11133738639, 11205656701, 11276956978,
  11347637705, 11417700249, 11487145960, 11555976169, 11624192190, 11691795677, 11758788433, 11825171701, 11890946707, 11956114633,
  12020676671, 12084633992, 12147987752, 12210739088, 12272889093, 12334438869, 12395389500, 12455742052, 12515497574, 12574657069,
  12633221497, 12691191853, 12748569168, 12805354347, 12861548249, 12917151826, 12972165983, 13026591634, 13080429816, 13133681349,
  13186347010, 13238427583, 13289923893, 13340836687, 13391166695, 13440914629, 13490081181, 13538667024, 13586672844, 13634099307,
  13680947029, 13727216609, 13772908656, 13818023761, 13862562556, 13906525593, 13949913311, 13992726190, 14034964693, 14076629806,
  14117721497, 14158240200, 14198186330, 14237560280, 14276362425, 14314593118, 14352252692, 14389341459, 14425859676, 14461807614,
  14497185522, 14531993627, 14566232137, 14599901236, 14633001051, 14665531724, 14697493373, 14728886095, 14759709963, 14789964991,
  14819651207, 14848768616, 14877317200, 14905296915, 14932707695, 14959549450, 14985822063, 15011525354, 15036659158, 15061223284,
  15085217516, 15108641611, 15131495300, 15153778798, 15175492716, 15196636606, 15217210080, 15237212634, 15256643734, 15275502907,
  15293789560, 15311503069, 15328643332, 15345209660, 15361201331, 15376617591, 15391457653, 15405720697, 15419405868, 15432512376,
  15445039295, 15456985664, 15468350483, 15479132821, 15489331602, 15498945711, 15507974102, 15516415579, 15524269237, 15531533906,
  15538208257, 15544290917, 15549780466, 15554675438, 15558974440, 15562675907, 15565778223, 15568279721, 15570178679, 15571473451,
  15572162204, 15572243045, 15571714022, 15570573320, 15568818966, 15566448617, 15563460181, 15559851422, 15555619902, 15550763348,
  15545279149, 15539164916, 15532417841, 15525035256, 15517014340, 15508352167, 15499045736, 15489091922, 15478487470, 15467229034,
  15455313148, 15442736226, 15429494564, 15415584290, 15401001532, 15385742118, 15369801715, 15353175819, 15335859746, 15317848615,
  15299137342, 15279720618, 15259592902, 15238748396, 15217181096, 15194884612, 15171852232, 15148076892, 15123551141, 15098267100,
  15072216421, 15045390229, 15017779085, 14989372840, 14960160580, 14930130508, 14899269788, 14867564357, 14834998640, 14801555204,
  14767214231, 14731951881, 14696305166, 14660272382, 14623851797, 14587041671, 14549901843, 14512459558, 14474620396, 14436382554,
  14397739943, 14358694989, 14319245832, 14279390591, 14239127367, 14198449851, 14157360495, 14115857339, 14073938400, 14031601677,
  13988840625, 13945648613, 13902032685, 13857999967, 13813529847, 13768615467, 13723273375, 13677496678, 13631287916, 13584668779,
  13537603491, 13490084908, 13442115521, 13393702759, 13344834416, 13295508062, 13245721228, 13195471437, 13144756170, 13093577980,
  13041934319, 12989817433, 12937224666, 12884158606, 12830616564, 12776606461, 12722114914, 12667122937, 12611638468, 12555658624,
  12499274097, 12442310584, 12384848368, 12326884435, 12268415728, 12209439150, 12149951559, 12089949770, 12029430553, 11968384731,
  11906814887, 11844717650, 11782089599, 11718927264, 11655227121, 11590979405, 11526186684, 11460845273, 11394951443, 11328501382,
  11261484763, 11193904142, 11125755550, 11057034928, 10987738163, 10917861075, 10847399417, 10776348868, 10704698108, 10632449606,
  10559598819, 10486141123, 10412071813, 10337386103, 10262166893, 10186482556, 10110151747, 10033184073, 9955559250, 9877271771,
  9798331417, 9718717094, 9638423002, 9557538251, 9475961642, 9393686987, 9310708003, 9227018245, 9142611150, 9057480032,
  8971635182, 8885052428, 8797724641, 8709644496, 8620822539, 8531233080, 8440868320, 8349738958, 8257818046, 8165154767,
  8071702250, 7977432230, 7882335689, 7786403338, 7689625669, 7592013779, 7493536743, 7394184267, 7293945797, 7192810437,
  7090789484, 6987848908, 6883976837, 6779161066, 6673423319, 6566734427, 6459028989, 6350347533, 6240663565, 6129939950,
  6018202523, 5905391101, 5791541083, 5676578047, 5560523167, 5443347622, 5325030559, 5205556036, 5084899745, 4963036173,
  4839946384, 4715606703, 4589992587, 4463080266, 4334837379, 4205259837, 4074292252, 3941902734, 3808057659, 3672721221,
  3535855148, 3397419575, 3257370854, 3115663457, 2972247932, 2827082707, 2680095779, 2531225190, 2380403733, 2227557682,
  2072606112, 1915460320, 1756021421, 1594183463, 1429814875, 1262774094, 1092898250, 919996735, 743845595, 564171022,
  380637655, 192817866, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 452 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 322 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 84889224 85547280 1000000 tailC_130_1024 322 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 195811688294 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    195811688294 * 658056 ^ 60 ≤ 3 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 3 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 452, (runPrimalTours 452 130 1024 60 (gsInitList180 452)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 452) (b := 130) (epsP := 1024) (s_sub_b := 322) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 84889224) (bp := 85547280) (p := 658056) (q := 1000000)
    (D := 1000000000) (A := 195811688294) (B := 3) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 452 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 280) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 452 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 280) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 452 172 44000 23 u130 = c172_out := by
  have ha0 : runPrimalTours 452 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 452 172 44000 23 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 452 172 44000 t u130) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 452 172 44000 14 9 u130).trans
        ((congrArg (runPrimalTours 452 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 452 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 452 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 135280942 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 452 W14_D_FIN W14_EPS_172 (runCone 452 w14OuterCone c172_out) = 135280942 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 135280942 D24 (563559 * 563559) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 452 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 452 452 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 452 452 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 452, (gsSchedUQ24_180 452 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 452 w14OuterStages = (runPrimalTours 452 172 W14_EPS_172 23 (runPrimalTours 452 130 W14_EPS_PRE 60 (gsInitList180 452))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 452 w14OuterStages = (runPrimalTours 452 172 44000 23 (runPrimalTours 452 130 1024 60 (gsInitList180 452))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 452 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 452) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 452) (le_refl 452)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 452) (le_refl 452)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 135280942 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 452 W14_D_FIN W14_EPS_172
            (runCone 452 w14OuterCone (gsSchedUQ24_180 452 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 452 W14_D_FIN W14_EPS_172 (runCone 452 w14OuterCone c172_out) := hmono_n
      _ = 135280942 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((135280942 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((563559 * 563559 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
