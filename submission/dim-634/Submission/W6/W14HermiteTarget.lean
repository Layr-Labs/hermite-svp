import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 634` Hermite Multiplier (`gamma = 2764680 / 10000 = 276.468000`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 169x1 -> 170x9 -> 171x2 -> 172x17` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `188646203` (`gamma_exact = 276.467966 <= 276.468000`).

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
def W14_GAMMA_NUM : Nat := 2764680
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 169 1 W14_EPS_172
  , .primal 170 9 W14_EPS_172
  , .primal 171 2 W14_EPS_172
  , .primal 172 17 W14_EPS_172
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
[0, 1598887104, 3192722432, 4781505984, 6365237760, 7943917760, 9517545984, 11086122432, 12649647104, 14208120000,
  15761541120, 17309910464, 18853228032, 20391493824, 21924707840, 23452870080, 24975980544, 26494039232, 28007046144, 29515001280,
  31017904640, 32515756224, 34008556032, 35496304064, 36979000320, 38456644800, 39929237504, 41396778432, 42859267584, 44316704960,
  45769090560, 47216424384, 48658706432, 50095936704, 51528115200, 52955241920, 54377316864, 55794340032, 57206311424, 58613231040,
  60015098880, 61411914944, 62803679232, 64190391744, 65572052480, 66948661440, 68320218624, 69686724032, 71048177664, 72404579520,
  73755929600, 75102227904, 76443474432, 77779669184, 79110812160, 80436903360, 81757942784, 83073930432, 84384866304, 85690750400,
  86991582720, 88287363264, 89578092032, 90863769024, 92144394240, 93419967680, 94690489344, 95955959232, 97216377344, 98471743680,
  99722058240, 100967321024, 102207532032, 103442691264, 104672798720, 105897854400, 107117858304, 108332810432, 109542710784, 110747559360,
  111947356160, 113142101184, 114331794432, 115516435904, 116696025600, 117870563520, 119040049664, 120204484032, 121363866624, 122518197440,
  123667476480, 124811703744, 125950879232, 127085002944, 128214074880, 129338095040, 130457063424, 131570980032, 132679844864, 133783657920,
  134882419200, 135976128704, 137064786432, 138148392384, 139226946560, 140300448960, 141368899584, 142432298432, 143490645504, 144543940800,
  145592184320, 146635376064, 147673516032, 148706604224, 149734640640, 150757625280, 151775558144, 152788439232, 153796268544, 154799046080,
  155796771840, 156789445824, 157777068032, 158759638464, 159737157120, 160709624000, 161677039104, 162639402432, 163596713984, 164548973760,
  165496181760, 166438337984, 167375442432, 168307495104, 169234496000, 170156445120, 171073342464, 171985188032, 172891981824, 173793723840,
  174690414080, 175582052544, 176468639232, 177350174144, 178226657280, 179098088640, 179964468224, 180825796032, 181682072064, 182533296320,
  183379468800, 184220589504, 185056658432, 185887675584, 186713640960, 187534554560, 188350416384, 189161226432, 189966984704, 190767691200,
  191563345920, 192353948864, 193139500032, 193919999424, 194695447040, 195465842880, 196231186944, 196991479232, 197746719744, 198496908480,
  199242045440, 199982130624, 200717164032, 201447145664, 202172075520, 202891953600, 203606779904, 204316554432, 205021277184, 205720948160,
  206415567360, 207105134784, 207789650432, 208469114304, 209143526400, 209812886720, 210477195264, 211136452032, 211790657024, 212439810240,
  213083911680, 213722961344, 214356959232, 214985905344, 215609799680, 216228642240, 216842433024, 217451172032, 218054859264, 218653494720,
  219247078400, 219835610304, 220419090432, 220997518784, 221570895360, 222139220160, 222702493184, 223260714432, 223813883904, 224362001600,
  224905067520, 225443081664, 225976044032, 226503954624, 227026813440, 227544620480, 228057375744, 228565079232, 229067730944, 229565330880,
  230057879040, 230545375424, 231027820032, 231505212864, 231977553920, 232444843200, 232907080704, 233364266432, 233816400384, 234263482560,
  234705512960, 235142491584, 235574418432, 236001293504, 236423116800, 236839888320, 237251608064, 237658276032, 238059892224, 238456456640,
  238847969280, 239234430144, 239615839232, 239992196544, 240363502080, 240729755840, 241090957824, 241447108032, 241798206464, 242144253120,
  242485248000, 242821191104, 243152082432, 243477921984, 243798709760, 244114445760, 244425129984, 244730762432, 245031343104, 245326872000,
  245617349120, 245902774464, 246183148032, 246458469824, 246728739840, 246993958080, 247254124544, 247509239232, 247759302144, 248004313280,
  248244272640, 248479180224, 248709036032, 248933840064, 249153592320, 249368292800, 249577941504, 249782538432, 249982083584, 250176576960,
  250366018560, 250550408384, 250729746432, 250904032704, 251073267200, 251237449920, 251396580864, 251550660032, 251699687424, 251843663040,
  251982586880, 252116458944, 252245279232, 252369047744, 252487764480, 252601429440, 252710042624, 252813604032, 252912113664, 253005571520,
  253093977600, 253177331904, 253255634432, 253328885184, 253397084160, 253460231360, 253518326784, 253571370432, 253619362304, 253662302400,
  253700190720, 253733027264, 253760812032, 253783545024, 253801226240, 253813855680, 253821433344, 253823959232, 253821433344, 253813855680,
  253801226240, 253783545024, 253760812032, 253733027264, 253700190720, 253662302400, 253619362304, 253571370432, 253518326784, 253460231360,
  253397084160, 253328885184, 253255634432, 253177331904, 253093977600, 253005571520, 252912113664, 252813604032, 252710042624, 252601429440,
  252487764480, 252369047744, 252245279232, 252116458944, 251982586880, 251843663040, 251699687424, 251550660032, 251396580864, 251237449920,
  251073267200, 250904032704, 250729746432, 250550408384, 250366018560, 250176576960, 249982083584, 249782538432, 249577941504, 249368292800,
  249153592320, 248933840064, 248709036032, 248479180224, 248244272640, 248004313280, 247759302144, 247509239232, 247254124544, 246993958080,
  246728739840, 246458469824, 246183148032, 245902774464, 245617349120, 245326872000, 245031343104, 244730762432, 244425129984, 244114445760,
  243798709760, 243477921984, 243152082432, 242821191104, 242485248000, 242144253120, 241798206464, 241447108032, 241090957824, 240729755840,
  240363502080, 239992196544, 239615839232, 239234430144, 238847969280, 238456456640, 238059892224, 237658276032, 237251608064, 236839888320,
  236423116800, 236001293504, 235574418432, 235142491584, 234705512960, 234263482560, 233816400384, 233364266432, 232907080704, 232444843200,
  231977553920, 231505212864, 231027820032, 230545375424, 230057879040, 229565330880, 229067730944, 228565079232, 228057375744, 227544620480,
  227026813440, 226503954624, 225976044032, 225443081664, 224905067520, 224362001600, 223813883904, 223260714432, 222702493184, 222139220160,
  221570895360, 220997518784, 220419090432, 219835610304, 219247078400, 218653494720, 218054859264, 217451172032, 216842433024, 216228642240,
  215609799680, 214985905344, 214356959232, 213722961344, 213083911680, 212439810240, 211790657024, 211136452032, 210477195264, 209812886720,
  209143526400, 208469114304, 207789650432, 207105134784, 206415567360, 205720948160, 205021277184, 204316554432, 203606779904, 202891953600,
  202172075520, 201447145664, 200717164032, 199982130624, 199242045440, 198496908480, 197746719744, 196991479232, 196231186944, 195465842880,
  194695447040, 193919999424, 193139500032, 192353948864, 191563345920, 190767691200, 189966984704, 189161226432, 188350416384, 187534554560,
  186713640960, 185887675584, 185056658432, 184220589504, 183379468800, 182533296320, 181682072064, 180825796032, 179964468224, 179098088640,
  178226657280, 177350174144, 176468639232, 175582052544, 174690414080, 173793723840, 172891981824, 171985188032, 171073342464, 170156445120,
  169234496000, 168307495104, 167375442432, 166438337984, 165496181760, 164548973760, 163596713984, 162639402432, 161677039104, 160709624000,
  159737157120, 158759638464, 157777068032, 156789445824, 155796771840, 154799046080, 153796268544, 152788439232, 151775558144, 150757625280,
  149734640640, 148706604224, 147673516032, 146635376064, 145592184320, 144543940800, 143490645504, 142432298432, 141368899584, 140300448960,
  139226946560, 138148392384, 137064786432, 135976128704, 134882419200, 133783657920, 132679844864, 131570980032, 130457063424, 129338095040,
  128214074880, 127085002944, 125950879232, 124811703744, 123667476480, 122518197440, 121363866624, 120204484032, 119040049664, 117870563520,
  116696025600, 115516435904, 114331794432, 113142101184, 111947356160, 110747559360, 109542710784, 108332810432, 107117858304, 105897854400,
  104672798720, 103442691264, 102207532032, 100967321024, 99722058240, 98471743680, 97216377344, 95955959232, 94690489344, 93419967680,
  92144394240, 90863769024, 89578092032, 88287363264, 86991582720, 85690750400, 84384866304, 83073930432, 81757942784, 80436903360,
  79110812160, 77779669184, 76443474432, 75102227904, 73755929600, 72404579520, 71048177664, 69686724032, 68320218624, 66948661440,
  65572052480, 64190391744, 62803679232, 61411914944, 60015098880, 58613231040, 57206311424, 55794340032, 54377316864, 52955241920,
  51528115200, 50095936704, 48658706432, 47216424384, 45769090560, 44316704960, 42859267584, 41396778432, 39929237504, 38456644800,
  36979000320, 35496304064, 34008556032, 32515756224, 31017904640, 29515001280, 28007046144, 26494039232, 24975980544, 23452870080,
  21924707840, 20391493824, 18853228032, 17309910464, 15761541120, 14208120000, 12649647104, 11086122432, 9517545984, 7943917760,
  6365237760, 4781505984, 3192722432, 1598887104, 0]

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

private def tailC_169_44000 : List Nat :=
[50326588, 50236610, 50207726, 50207726, 50115138, 50022038, 49924153, 49829983, 49735283, 49640045,
  49544263, 49443543, 49346630, 49249154, 49151108, 49052487, 48948762, 48839834, 48739360, 48647499,
  48536591, 48420281, 48321958, 48218326, 48118801, 48042584, 47932395, 47816652, 47704974, 47602348,
  47489230, 47375344, 47260670, 47145218, 47028965, 46917005, 46804293, 46685646, 46566144, 46451052,
  46335156, 46229088, 46111653, 45977188, 45852514, 45726917, 45693998, 45489553, 45366797, 45243136,
  45118557, 44993046, 44866589, 44739172, 44610781, 44475498, 44345065, 44213610, 44081117, 43947570,
  43812951, 43671053, 43534189, 43396199, 43257077, 43116779, 42968831, 42826092, 42682142, 42536933,
  42390456, 42242689, 42093610, 41943194, 41784491, 41631265, 41476628, 41320552, 41163010, 41003976,
  40931195, 40931195, 40755197, 40592230, 40412636, 40231083, 40062920, 39877523, 39690069, 39595536,
  39404887, 39212032, 39016950, 38819557, 38619814, 38417681, 38230218, 38023290, 37813796, 37601635,
  37404774, 37187343, 36967077, 36762582, 36536610, 36365127, 36153114, 35918725, 35681036, 35439910,
  35195268, 34967862, 34716188, 34460680, 34201243, 33937710, 33692451, 33420760, 33144574, 32863765,
  32612478, 32340760, 32012315, 31732217, 31434866, 31109647, 30819316, 30479114, 30183911, 29825491,
  29498403, 29154012, 28800440, 28442992, 28073881, 27692302, 27305246, 26908643, 26502229, 26087431,
  25656432, 25238078, 24782779, 24314030, 23831034, 23332631, 22817458, 22285115, 21733163, 21161145,
  20566762, 19959660, 19312054, 18635397, 17926889, 17182787, 16399020, 15571384, 14693857, 13764184,
  12762907, 11686078, 10520455, 9248193, 7848207, 6286825, 4523640, 2499038]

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
[0, 228623797, 456528123, 683712976, 910178356, 1135924260, 1360950688, 1585257637, 1808845106, 2031713092,
  2253861594, 2475290609, 2696000135, 2915990169, 3135260708, 3353811750, 3571643292, 3788755331, 4005147864, 4220820887,
  4435774398, 4650008394, 4863522871, 5076317826, 5288393255, 5499749156, 5710385525, 5920302359, 6129499654, 6337977408,
  6545735617, 6752774278, 6959093388, 7164692944, 7369572943, 7573733382, 7777174259, 7979895571, 8181897316, 8383179491,
  8583742095, 8783585125, 8982708579, 9181112456, 9378796755, 9575761474, 9772006613, 9967532170, 10162338145, 10356424538,
  10549791348, 10742438576, 10934366222, 11125574287, 11316062771, 11505831676, 11694881003, 11883210754, 12070820931, 12257711536,
  12443882572, 12629334042, 12814065948, 12998078295, 13181371085, 13363944323, 13545798013, 13726932159, 13907346767, 14087041841,
  14266017386, 14444273408, 14621809913, 14798626907, 14974724396, 15150102387, 15324760887, 15498699902, 15671919439, 15844419506,
  16016200110, 16187261259, 16357602960, 16527225221, 16696128051, 16864311457, 17031775447, 17198520029, 17364545212, 17529851003,
  17694437411, 17858304443, 18021452107, 18183880412, 18345589364, 18506578971, 18666849240, 18826400178, 18985231792, 19143344088,
  19300737071, 19457410748, 19613365123, 19768600200, 19923115983, 20076912475, 20229989679, 20382347596, 20533986227, 20684905573,
  20835105632, 20984586402, 21133347879, 21281390060, 21428712939, 21575316508, 21721200759, 21866365681, 22010811263, 22154537491,
  22297544350, 22439831823, 22581399893, 22722248541, 22862377748, 23001787493, 23140477756, 23278448515, 23415699748, 23552231433,
  23688043548, 23823136070, 23957508977, 24091162247, 24224095857, 24356309785, 24487804010, 24618578511, 24748633267, 24877968258,
  25006583464, 25134478868, 25261654451, 25388110196, 25513846088, 25638862111, 25763158251, 25886734496, 26009590833, 26131727252,
  26253143743, 26373840298, 26493816910, 26613073573, 26731610283, 26849427037, 26966523833, 27082900671, 27198557551, 27313494477,
  27427711452, 27541208482, 27653985574, 27766042737, 27877379981, 27987997318, 28097894761, 28207072324, 28315530024, 28423267879,
  28530285907, 28636584129, 28742162567, 28847021244, 28951160184, 29054579414, 29157278960, 29259258851, 29360519116, 29461059786,
  29560880893, 29659982469, 29758364547, 29856027162, 29952970349, 30049194145, 30144698586, 30239483710, 30333549555, 30426896159,
  30519523562, 30611431802, 30702620920, 30793090955, 30882841947, 30971873936, 31060186962, 31147781065, 31234656284, 31320812658,
  31406250225, 31490969023, 31574969089, 31658250459, 31740813169, 31822657253, 31903782743, 31984189672, 32063878069, 32142847962,
  32221099378, 32298632342, 32375446876, 32451543000, 32526920731, 32601580085, 32675521074, 32748743707, 32821247991, 32893033927,
  32964101515, 33034450750, 33104081623, 33172994120, 33241188224, 33308663912, 33375421157, 33441459925, 33506780177, 33571381869,
  33635264950, 33698429362, 33760875040, 33822601911, 33883609896, 33943898907, 34003468846, 34062319608, 34120451076, 34177863124,
  34234555615, 34290528400, 34345781317, 34400314192, 34454126836, 34507219046, 34559590601, 34611241262, 34662170809, 34712379041,
  34761865773, 34810630836, 34858674078, 34905995362, 34952594572, 34998471603, 35043626364, 35088058779, 35131768786, 35174756336,
  35217021394, 35258563938, 35299383958, 35339481455, 35378856444, 35417508949, 35455439007, 35492646664, 35529131977, 35564895013,
  35599935847, 35634254564, 35667851258, 35700726032, 35732878994, 35764310263, 35795019963, 35825008226, 35854275190, 35882821000,
  35910645807, 35937749766, 35964133038, 35989795789, 36014738189, 36038960412, 36062462637, 36085245045, 36107307825, 36128651180,
  36149275312, 36169180427, 36188366730, 36206834427, 36224583724, 36241614827, 36257927942, 36273523278, 36288401043, 36302561442,
  36316004680, 36328730957, 36340740471, 36352033416, 36362609984, 36372470363, 36381614735, 36390043278, 36397756166, 36404753567,
  36411035643, 36416602550, 36421454438, 36425591453, 36429013734, 36431721413, 36433714611, 36434993443, 36435558012, 36435408414,
  36434544733, 36432967044, 36430675410, 36427669882, 36423950500, 36419517292, 36414370272, 36408509441, 36401934787, 36394646284,
  36386643890, 36377927547, 36368497180, 36358352698, 36347493992, 36335920935, 36323633382, 36310631166, 36296914101, 36282481980,
  36267334574, 36251471632, 36234892878, 36217598011, 36199586707, 36180858613, 36161413349, 36141250508, 36120369651, 36098770311,
  36076451987, 36053414145, 36029656216, 36005177594, 35979977634, 35954055652, 35927410921, 35900042669, 35871950080, 35843132288,
  35813588376, 35783317373, 35752318251, 35720589920, 35688131227, 35654940949, 35621017791, 35586360378, 35550967250, 35514836857,
  35477967547, 35440357559, 35402005012, 35362907889, 35323064020, 35282471061, 35241126457, 35199032332, 35156190853, 35112604068,
  35068273863, 35023202172, 34977390890, 34930842596, 34883558508, 34835540453, 34786790220, 34737309561, 34687100191, 34636163787,
  34584501990, 34532116402, 34479008542, 34425179939, 34370632083, 34315366426, 34259384383, 34202687331, 34145276561, 34087153374,
  34028319032, 33968774759, 33908521741, 33847561075, 33785893869, 33723521192, 33660444075, 33596663507, 33532180439, 33466995781,
  33401110404, 33334525084, 33267240611, 33199257734, 33130577160, 33061199555, 32991125543, 32920356380, 32848893840, 32776738288,
  32703890159, 32630349730, 32556117232, 32481192971, 32405577088, 32329269678, 32252271522, 32174582614, 32096202904, 32017132291,
  31937370627, 31856917714, 31775773304, 31693937231, 31611409143, 31528188638, 31444275259, 31359668635, 31274368199, 31188373329,
  31101683491, 31014297946, 30926216341, 30837437965, 30747961894, 30657787142, 30566912660, 30475337334, 30383060144, 30290079839,
  30196395100, 30102004536, 30006906683, 29911100176, 29814583399, 29717354656, 29619412172, 29520754351, 29421379387, 29321284983,
  29220469173, 29118929801, 29016664444, 28913670896, 28809946504, 28705488909, 28600295198, 28494362643, 28387688315, 28280269149,
  28172101979, 28063183479, 27953510150, 27843078377, 27731884390, 27619924259, 27507193903, 27393689022, 27279405320, 27164338107,
  27048482485, 26931833335, 26814385303, 26696132783, 26577069904, 26457190507, 26336488131, 26214955984, 26092587008, 25969373646,
  25845307925, 25720381416, 25594585191, 25467909770, 25340345064, 25211880304, 25082503993, 24952203713, 24820966058, 24688776477,
  24555619073, 24421476360, 24286328897, 24150154840, 24012929278, 23874622515, 23735840103, 23596589966, 23456858723, 23316627391,
  23175903911, 23034685403, 22893062561, 22750861086, 22608161263, 22464960081, 22321254486, 22177041384, 22032317636, 21887080061,
  21741325432, 21595044575, 21448240076, 21300908568, 21153046633, 21004650805, 20855717563, 20706237146, 20556212125, 20405638820,
  20254513505, 20102832372, 19950585099, 19797774245, 19644395846, 19490445846, 19335920137, 19180814544, 19025124823, 18868846659,
  18711968737, 18554493530, 18396416500, 18237733029, 18078438416, 17918527880, 17758084327, 17597176135, 17435621965, 17273431430,
  17110584251, 16947074928, 16782913248, 16618078123, 16452563759, 16286459273, 16119663473, 15952170178, 15783973112, 15615065838,
  15445441800, 15275094320, 15104033696, 14932235766, 14759693408, 14586399306, 14412364014, 14237561853, 14061985032, 13885644260,
  13708512599, 13530639242, 13351977330, 13172498607, 12992194068, 12811054436, 12629070214, 12446252512, 12262570418, 12078013652,
  11892571672, 11706233599, 11519010743, 11330869091, 11141796787, 10951781642, 10760845398, 10568958904, 10376056778, 10182179569,
  9987300803, 9791383366, 9594453118, 9396449898, 9197409130, 8997256418, 8796012964, 8593649976, 8390146631, 8185487020,
  7979646869, 7772600700, 7564329617, 7354809985, 7144017304, 6931927850, 6718509313, 6503757655, 6287617546, 6070057157,
  5851042930, 5630539131, 5408507565, 5184908452, 4959698238, 4732831497, 4504258890, 4273938970, 4041799875, 3807779805,
  3571811732, 3333822135, 3093730324, 2851447873, 2606876221, 2359909808, 2110417539, 1858258450, 1603270437, 1345263916,
  1084016365, 819256124, 550651414, 277781770, 0]

private def eVec130 : List Nat :=
[0, 6804695, 13594473, 20369193, 27128712, 33872893, 40601594, 47314678, 54012006, 60693442,
  67358849, 74008090, 80641031, 87257537, 93857476, 100440712, 107007115, 113556553, 120088894, 126604010,
  133101769, 139582045, 146044708, 152489631, 158916688, 165325754, 171716702, 178089410, 184443752, 190779607,
  197096853, 203395367, 209675030, 215935722, 222177323, 228399716, 234602781, 240786404, 246950468, 253094856,
  259219456, 265324153, 271408833, 277473386, 283517698, 289541660, 295545162, 301528094, 307490347, 313431815,
  319352391, 325251967, 331130439, 336987703, 342823654, 348638189, 354431207, 360202605, 365952284, 371680142,
  377386082, 383070004, 388731812, 394371408, 399988696, 405583582, 411155970, 416705768, 422232882, 427737220,
  433218691, 438677204, 444112670, 449525000, 454914106, 460279900, 465622296, 470941208, 476236551, 481508241,
  486756194, 491980328, 497180561, 502356812, 507509001, 512637048, 517740875, 522820403, 527875556, 532906256,
  537912430, 542894001, 547850897, 552783043, 557690367, 562572798, 567430264, 572262697, 577070025, 581852182,
  586609099, 591340709, 596046946, 600727744, 605383040, 610012768, 614616867, 619195273, 623747925, 628274762,
  632775725, 637250754, 641699790, 646122776, 650519655, 654890370, 659234867, 663553090, 667844986, 672110501,
  676349582, 680562180, 684748241, 688907717, 693040558, 697146715, 701226142, 705278789, 709304613, 713303567,
  717275606, 721220687, 725138767, 729029803, 732893755, 736730581, 740540242, 744322699, 748077913, 751805848,
  755506466, 759179733, 762825612, 766444070, 770035073, 773598589, 777134587, 780643035, 784123902, 787577161,
  791002782, 794400737, 797771000, 801113545, 804428345, 807715378, 810974619, 814206044, 817409633, 820585363,
  823733215, 826853168, 829945203, 833009303, 836045450, 839053627, 842033818, 844986009, 847910185, 850806333,
  853674440, 856514494, 859326483, 862110398, 864866229, 867593966, 870293603, 872965130, 875608542, 878223832,
  880810996, 883370029, 885900927, 888403688, 890878308, 893324787, 895743124, 898133318, 900495371, 902829283,
  905135057, 907412695, 909662201, 911883579, 914076833, 916241970, 918378996, 920487916, 922568740, 924621474,
  926646129, 928642713, 930611237, 932551711, 934464148, 936348558, 938204956, 940033355, 941833768, 943606210,
  945350697, 947067245, 948755869, 950416588, 952049419, 953654381, 955231492, 956780772, 958302242, 959795921,
  961261832, 962699996, 964110436, 965493175, 966848236, 968175644, 969475424, 970747600, 971992198, 973209246,
  974398769, 975560796, 976695353, 977802471, 978882177, 979934502, 980959475, 981957126, 982927488, 983870591,
  984786468, 985675150, 986536672, 987371066, 988178366, 988958608, 989711825, 990438053, 991137329, 991809689,
  992455173, 993073820, 993665670, 994230765, 994769147, 995280860, 995765946, 996224453, 996656425, 997061910,
  997440955, 997793608, 998119920, 998419939, 998693718, 998941308, 999162761, 999358131, 999527471, 999670836,
  999788282, 999879864, 999945639, 999985665, 1000000000, 999988702, 999951830, 999889445, 999801606, 999688376,
  999549814, 999385985, 999196950, 998982772, 998743515, 998479245, 998190024, 997875919, 997536995, 997173319,
  996784956, 996371975, 995934442, 995472426, 994985995, 994475217, 993940162, 993380899, 992797498, 992190029,
  991558562, 990903170, 990223922, 989520890, 988794147, 988043764, 987269814, 986472370, 985651504, 984807289,
  983939801, 983049111, 982135294, 981198425, 980238578, 979255827, 978250248, 977221916, 976170905, 975097292,
  974001153, 972882562, 971741596, 970578331, 969392844, 968185210, 966955508, 965703812, 964430201, 963134751,
  961817539, 960478643, 959118140, 957736107, 956332621, 954907761, 953461604, 951994227, 950505708, 948996126,
  947465558, 945914083, 944341777, 942748719, 941134988, 939500660, 937845815, 936170531, 934474885, 932758955,
  931022821, 929266559, 927490249, 925693968, 923877794, 922041806, 920186081, 918310698, 916415734, 914501268,
  912567377, 910614139, 908641633, 906649936, 904639125, 902609278, 900560474, 898492788, 896406300, 894301086,
  892177224, 890034790, 887873862, 885694517, 883496833, 881280885, 879046750, 876794569, 874524481, 872236622,
  869931130, 867608141, 865267789, 862910207, 860535528, 858143884, 855735404, 853310220, 850868459, 848410248,
  845935714, 843444983, 840938179, 838415427, 835876848, 833322564, 830752696, 828167365, 825566688, 822950785,
  820319772, 817673765, 815012880, 812337231, 809646931, 806942095, 804222832, 801489255, 798741473, 795979596,
  793203731, 790413988, 787610472, 784793289, 781962544, 779118343, 776260787, 773389981, 770506026, 767609023,
  764699072, 761776273, 758840725, 755892527, 752931774, 749958564, 746972993, 743975156, 740965147, 737943060,
  734908987, 731863021, 728805254, 725735776, 722654676, 719562046, 716457973, 713342545, 710215849, 707077973,
  703929003, 700769023, 697598118, 694416373, 691223871, 688020694, 684806925, 681582645, 678347935, 675102875,
  671847545, 668582024, 665306390, 662020722, 658725095, 655419587, 652104274, 648779231, 645444533, 642100255,
  638746470, 635383251, 632010670, 628628801, 625237713, 621837479, 618428168, 615009851, 611582596, 608146472,
  604701548, 601247892, 597785569, 594314648, 590835194, 587347273, 583850950, 580346289, 576833356, 573312212,
  569782922, 566245549, 562700154, 559146799, 555585545, 552016453, 548439584, 544854997, 541262751, 537662906,
  534055520, 530440651, 526818357, 523188694, 519551719, 515907489, 512256060, 508597486, 504931822, 501259124,
  497579446, 493892840, 490199361, 486499061, 482791993, 479078209, 475364425, 471650641, 467936857, 464223073,
  460509289, 456795505, 453081721, 449367937, 445654153, 441940369, 438226585, 434512801, 430799017, 427085233,
  423371449, 419657665, 415943881, 412230097, 408516313, 404802529, 401088745, 397374961, 393661177, 389947393,
  386233609, 382519825, 378806041, 375092257, 371378473, 367664689, 363950905, 360237121, 356523337, 352809553,
  349095769, 345381985, 341668201, 337954417, 334240633, 330526849, 326813065, 323099281, 319385497, 315671713,
  311957929, 308244145, 304530361, 300816577, 297102793, 293389009, 289675225, 285961441, 282247657, 278533873,
  274820089, 271106305, 267392520, 263678735, 259964950, 256251165, 252537380, 248823595, 245109810, 241396025,
  237682240, 233968455, 230254670, 226540885, 222827100, 219113315, 215399530, 211685745, 207971960, 204258175,
  200544390, 196830605, 193116820, 189403035, 185689250, 181975465, 178261680, 174547895, 170834110, 167120325,
  163406540, 159692755, 155978970, 152265185, 148551400, 144837615, 141123830, 137410045, 133696260, 129982475,
  126268690, 122554905, 118841120, 115127335, 111413550, 107699765, 103985980, 100272195, 96558410, 92844625,
  89130840, 85417055, 81703270, 77989485, 74275700, 70561915, 66848130, 63134345, 59420560, 55706775,
  51992990, 48279205, 44565420, 40851635, 37137850, 33424065, 29710280, 25996495, 22282710, 18568925,
  14855140, 11141355, 7427570, 3713785, 0]

private def u130 : List Nat :=
[0, 228623798, 456528124, 683712977, 910178357, 1135924261, 1360950689, 1585257638, 1808845107, 2031713093,
  2253861595, 2475290610, 2696000136, 2915990170, 3135260709, 3353811751, 3571643293, 3788755332, 4005147865, 4220820888,
  4435774399, 4650008395, 4863522872, 5076317827, 5288393256, 5499749157, 5710385526, 5920302360, 6129499655, 6337977409,
  6545735618, 6752774280, 6959093390, 7164692946, 7369572945, 7573733384, 7777174261, 7979895573, 8181897318, 8383179493,
  8583742097, 8783585127, 8982708581, 9181112458, 9378796757, 9575761476, 9772006615, 9967532172, 10162338147, 10356424540,
  10549791350, 10742438578, 10934366224, 11125574289, 11316062773, 11505831678, 11694881005, 11883210756, 12070820933, 12257711538,
  12443882574, 12629334044, 12814065950, 12998078297, 13181371087, 13363944326, 13545798016, 13726932162, 13907346770, 14087041844,
  14266017389, 14444273411, 14621809916, 14798626910, 14974724399, 15150102390, 15324760890, 15498699905, 15671919442, 15844419509,
  16016200113, 16187261262, 16357602963, 16527225224, 16696128054, 16864311460, 17031775450, 17198520032, 17364545215, 17529851006,
  17694437414, 17858304446, 18021452110, 18183880415, 18345589367, 18506578974, 18666849243, 18826400181, 18985231795, 19143344091,
  19300737074, 19457410751, 19613365126, 19768600204, 19923115987, 20076912479, 20229989683, 20382347600, 20533986231, 20684905577,
  20835105636, 20984586406, 21133347883, 21281390064, 21428712943, 21575316512, 21721200763, 21866365685, 22010811267, 22154537495,
  22297544354, 22439831827, 22581399897, 22722248545, 22862377752, 23001787497, 23140477760, 23278448519, 23415699752, 23552231437,
  23688043552, 23823136074, 23957508981, 24091162251, 24224095861, 24356309789, 24487804014, 24618578515, 24748633271, 24877968262,
  25006583468, 25134478872, 25261654455, 25388110200, 25513846092, 25638862115, 25763158255, 25886734500, 26009590837, 26131727256,
  26253143747, 26373840302, 26493816914, 26613073578, 26731610288, 26849427042, 26966523838, 27082900676, 27198557556, 27313494482,
  27427711457, 27541208487, 27653985579, 27766042742, 27877379986, 27987997323, 28097894766, 28207072329, 28315530029, 28423267884,
  28530285912, 28636584134, 28742162572, 28847021249, 28951160189, 29054579419, 29157278965, 29259258856, 29360519121, 29461059791,
  29560880898, 29659982474, 29758364552, 29856027167, 29952970354, 30049194150, 30144698591, 30239483715, 30333549560, 30426896164,
  30519523567, 30611431807, 30702620925, 30793090960, 30882841952, 30971873941, 31060186967, 31147781070, 31234656289, 31320812663,
  31406250230, 31490969028, 31574969094, 31658250464, 31740813174, 31822657258, 31903782748, 31984189677, 32063878074, 32142847967,
  32221099383, 32298632347, 32375446881, 32451543005, 32526920736, 32601580090, 32675521079, 32748743712, 32821247996, 32893033932,
  32964101520, 33034450755, 33104081628, 33172994125, 33241188229, 33308663917, 33375421162, 33441459930, 33506780182, 33571381874,
  33635264955, 33698429367, 33760875045, 33822601916, 33883609901, 33943898912, 34003468851, 34062319613, 34120451081, 34177863129,
  34234555620, 34290528405, 34345781322, 34400314197, 34454126841, 34507219051, 34559590606, 34611241267, 34662170814, 34712379046,
  34761865778, 34810630841, 34858674083, 34905995367, 34952594577, 34998471608, 35043626369, 35088058784, 35131768791, 35174756341,
  35217021399, 35258563943, 35299383963, 35339481460, 35378856449, 35417508954, 35455439012, 35492646669, 35529131982, 35564895018,
  35599935852, 35634254569, 35667851263, 35700726037, 35732878999, 35764310268, 35795019968, 35825008231, 35854275195, 35882821005,
  35910645812, 35937749771, 35964133043, 35989795794, 36014738194, 36038960417, 36062462642, 36085245050, 36107307830, 36128651185,
  36149275317, 36169180432, 36188366735, 36206834432, 36224583729, 36241614832, 36257927947, 36273523283, 36288401048, 36302561447,
  36316004685, 36328730962, 36340740476, 36352033421, 36362609989, 36372470368, 36381614740, 36390043283, 36397756171, 36404753572,
  36411035648, 36416602555, 36421454443, 36425591458, 36429013739, 36431721418, 36433714616, 36434993448, 36435558017, 36435408419,
  36434544738, 36432967049, 36430675415, 36427669887, 36423950505, 36419517297, 36414370277, 36408509446, 36401934792, 36394646289,
  36386643895, 36377927552, 36368497185, 36358352703, 36347493997, 36335920940, 36323633387, 36310631171, 36296914106, 36282481985,
  36267334579, 36251471637, 36234892883, 36217598016, 36199586712, 36180858618, 36161413354, 36141250513, 36120369656, 36098770316,
  36076451992, 36053414150, 36029656221, 36005177599, 35979977639, 35954055657, 35927410926, 35900042674, 35871950085, 35843132293,
  35813588381, 35783317378, 35752318256, 35720589925, 35688131232, 35654940954, 35621017796, 35586360383, 35550967255, 35514836862,
  35477967552, 35440357564, 35402005017, 35362907894, 35323064025, 35282471066, 35241126462, 35199032337, 35156190858, 35112604073,
  35068273868, 35023202177, 34977390895, 34930842601, 34883558513, 34835540458, 34786790225, 34737309566, 34687100196, 34636163792,
  34584501995, 34532116407, 34479008547, 34425179944, 34370632088, 34315366431, 34259384388, 34202687336, 34145276566, 34087153379,
  34028319037, 33968774764, 33908521746, 33847561080, 33785893874, 33723521197, 33660444080, 33596663512, 33532180443, 33466995785,
  33401110408, 33334525088, 33267240615, 33199257738, 33130577164, 33061199559, 32991125547, 32920356384, 32848893844, 32776738292,
  32703890163, 32630349734, 32556117236, 32481192975, 32405577092, 32329269682, 32252271526, 32174582618, 32096202908, 32017132295,
  31937370631, 31856917718, 31775773308, 31693937235, 31611409147, 31528188642, 31444275263, 31359668639, 31274368203, 31188373333,
  31101683495, 31014297950, 30926216345, 30837437969, 30747961898, 30657787146, 30566912664, 30475337338, 30383060148, 30290079843,
  30196395104, 30102004540, 30006906687, 29911100180, 29814583403, 29717354660, 29619412176, 29520754355, 29421379391, 29321284987,
  29220469177, 29118929805, 29016664448, 28913670900, 28809946508, 28705488913, 28600295202, 28494362647, 28387688319, 28280269153,
  28172101983, 28063183483, 27953510153, 27843078380, 27731884393, 27619924262, 27507193906, 27393689025, 27279405323, 27164338110,
  27048482488, 26931833338, 26814385306, 26696132786, 26577069907, 26457190510, 26336488134, 26214955987, 26092587011, 25969373649,
  25845307928, 25720381419, 25594585194, 25467909773, 25340345067, 25211880307, 25082503996, 24952203716, 24820966061, 24688776480,
  24555619076, 24421476363, 24286328900, 24150154843, 24012929281, 23874622518, 23735840106, 23596589969, 23456858726, 23316627394,
  23175903914, 23034685406, 22893062564, 22750861089, 22608161266, 22464960084, 22321254489, 22177041387, 22032317639, 21887080064,
  21741325435, 21595044578, 21448240079, 21300908571, 21153046636, 21004650808, 20855717566, 20706237148, 20556212127, 20405638822,
  20254513507, 20102832374, 19950585101, 19797774247, 19644395848, 19490445848, 19335920139, 19180814546, 19025124825, 18868846661,
  18711968739, 18554493532, 18396416502, 18237733031, 18078438418, 17918527882, 17758084329, 17597176137, 17435621967, 17273431432,
  17110584253, 16947074930, 16782913250, 16618078125, 16452563761, 16286459275, 16119663475, 15952170180, 15783973114, 15615065840,
  15445441802, 15275094322, 15104033698, 14932235768, 14759693410, 14586399308, 14412364016, 14237561855, 14061985034, 13885644262,
  13708512601, 13530639244, 13351977332, 13172498609, 12992194070, 12811054438, 12629070216, 12446252514, 12262570420, 12078013654,
  11892571674, 11706233600, 11519010744, 11330869092, 11141796788, 10951781643, 10760845399, 10568958905, 10376056779, 10182179570,
  9987300804, 9791383367, 9594453119, 9396449899, 9197409131, 8997256419, 8796012965, 8593649977, 8390146632, 8185487021,
  7979646870, 7772600701, 7564329618, 7354809986, 7144017305, 6931927851, 6718509314, 6503757656, 6287617547, 6070057158,
  5851042931, 5630539132, 5408507566, 5184908453, 4959698239, 4732831498, 4504258891, 4273938971, 4041799876, 3807779806,
  3571811733, 3333822136, 3093730325, 2851447874, 2606876222, 2359909809, 2110417540, 1858258451, 1603270438, 1345263917,
  1084016366, 819256125, 550651415, 277781771, 0]

private def c169_out : List Nat :=
[0, 218511606, 436363486, 653555285, 870086650, 1085957230, 1301166676, 1515714642, 1729600783, 1942824757,
  2155386223, 2367284844, 2578520285, 2789092212, 2999000294, 3208244201, 3416823607, 3624738187, 3831987618, 4038571580,
  4244489754, 4449741824, 4654327476, 4858246398, 5061498280, 5264082813, 5465999692, 5667248613, 5867829275, 6067741377,
  6266984622, 6465558714, 6663463359, 6860698265, 7057263142, 7253157703, 7448381661, 7642934732, 7836816634, 8030027087,
  8222565812, 8414432532, 8605626972, 8796148859, 8985997921, 9175173889, 9363676494, 9551505471, 9738660554, 9925141481,
  10110947990, 10296079821, 10480536715, 10664318416, 10847424668, 11029855218, 11211609812, 11392688200, 11573090131, 11752815357,
  11931863631, 12110234706, 12287928337, 12464944281, 12641282294, 12816942135, 12991923562, 13166226336, 13339850217, 13512794968,
  13685060350, 13856646127, 14027552062, 14197777919, 14367323463, 14536188458, 14704372670, 14871875864, 15038697806, 15204838261,
  15370296995, 15535073773, 15699168362, 15862580527, 16025310036, 16187356656, 16348720155, 16509400302, 16669396867, 16828709621,
  16987338335, 17145282782, 17302542735, 17459117970, 17615008263, 17770213391, 17924733134, 18078567272, 18231715587, 18384177862,
  18535953883, 18687043437, 18837446312, 18987162298, 19136191188, 19284532776, 19432186857, 19579153229, 19725431692, 19871022047,
  20015924098, 20160137650, 20303662512, 20446498493, 20588645404, 20730103060, 20870871277, 21010949872, 21150338666, 21289037482,
  21427046144, 21564364478, 21700992314, 21836929483, 21972175819, 22106731157, 22240595335, 22373768193, 22506249573, 22638039320,
  22769137280, 22899543301, 23029257235, 23158278934, 23286608254, 23414245051, 23541189184, 23667440513, 23792998902, 23917864215,
  24042036318, 24165515080, 24288300370, 24410392060, 24531790024, 24652494136, 24772504272, 24891820311, 25010442132, 25128369616,
  25245602645, 25362141102, 25477984872, 25593133840, 25707587893, 25821346919, 25934410807, 26046779446, 26158452726, 26269430538,
  26379712773, 26489299323, 26598190081, 26706384939, 26813883789, 26920686525, 27026793039, 27132203225, 27236916974, 27340934179,
  27444254732, 27546878523, 27648805443, 27750035382, 27850568228, 27950403868, 28049542189, 28147983076, 28245726412, 28342772078,
  28439119954, 28534769917, 28629721843, 28723975605, 28817531073, 28910388114, 29002546593, 29094006371, 29184767306, 29274829252,
  29364192058, 29452855571, 29540819632, 29628084077, 29714648738, 29800513440, 29885678004, 29970142243, 30053905965, 30136968970,
  30219331051, 30300991993, 30381951573, 30462209558, 30541765705, 30620619762, 30698771464, 30776220535, 30852966685, 30929009638,
  31004349133, 31078984922, 31152916771, 31226144457, 31298667770, 31370486517, 31441600514, 31512009587, 31581713576, 31650712330,
  31719005711, 31786593590, 31853475850, 31919652383, 31985123091, 32049887886, 32113946689, 32177299430, 32239946048, 32301886490,
  32363120712, 32423648677, 32483470356, 32542585728, 32600994778, 32658697498, 32715693888, 32771983952, 32827567701, 32882445152,
  32936616328, 32990081256, 33042839970, 33094892506, 33146238906, 33196879215, 33246813484, 33296041765, 33344564116, 33392380600,
  33439491291, 33485896264, 33531595597, 33576589370, 33620877662, 33664460554, 33707338128, 33749510465, 33790977651, 33831739772,
  33871796912, 33911149154, 33949796580, 33987739270, 34024977303, 34061510755, 34097339701, 34132464212, 34166884357, 34200600202,
  34233611808, 34265919234, 34297522534, 34328421758, 34358616954, 34388108164, 34416895425, 34444978769, 34472358221, 34499033798,
  34525005513, 34550273370, 34574837365, 34598697487, 34621853716, 34644306023, 34666054371, 34687098713, 34707438991, 34727075138,
  34746007077, 34764234718, 34781757960, 34798576690, 34814690780, 34830100091, 34844804469, 34858803747, 34872097741, 34884686252,
  34896569066, 34907745951, 34918216658, 34927980920, 34937038451, 34945388944, 34953032074, 34959967492, 34966194829, 34971713691,
  34976523662, 34980624300, 34984015138, 34986695680, 34988665402, 34989923750, 34990470138, 34990303948, 34989424526, 34987831182,
  34985523190, 34982499781, 34978760146, 34974303428, 34969128725, 34963235083, 34956621494, 34949286892, 34941230150, 34932450073,
  34922945395, 34912714771, 34901756770, 34890069865, 34877652424, 34864502695, 34850618790, 34835998655, 34820643832, 34804555901,
  34787736352, 34770186556, 34751907922, 34732901833, 34713170201, 34692713895, 34671534255, 34649632594, 34627010200, 34603668334,
  34579608232, 34554831104, 34529338132, 34503130439, 34476209156, 34448575386, 34420230207, 34391174669, 34361409795, 34330936545,
  34299755888, 34267868766, 34235276093, 34201978754, 34167977569, 34133273369, 34097866954, 34061759098, 34024950545, 33987442009,
  33949234176, 33910327702, 33870723172, 33830421183, 33789422300, 33747727059, 33705335963, 33662249486, 33618468588, 33573994629,
  33528827888, 33482968699, 33436417273, 33389173788, 33341238480, 33292611457, 33243292793, 33193283088, 33142582342, 33091190515,
  33039107533, 32986333283, 32932867614, 32878710337, 32823861324, 32768320306, 32712086972, 32655160971, 32597542015, 32539229668,
  32480223448, 32420522941, 32360127575, 32299037073, 32237250882, 32174768285, 32111588517, 32047710762, 31983134152, 31917857891,
  31851881003, 31785202459, 31717821173, 31649736001, 31580945872, 31511449521, 31441245620, 31370332777, 31298709736, 31226375077,
  31153327001, 31079563960, 31005084258, 30929885989, 30853967413, 30777326442, 30699961212, 30621869429, 30543048938, 30463497426,
  30383212471, 30302191572, 30220432097, 30137931281, 30054686262, 29970694056, 29885951551, 29800455514, 29714202539, 29627189217,
  29539411831, 29450866498, 29361549160, 29271455571, 29180581284, 29088921643, 28996471762, 28903226515, 28809180514, 28714328158,
  28618663455, 28522180081, 28424871354, 28326730196, 28227749093, 28127920053, 28027234548, 27925683475, 27823257011, 27719944555,
  27615734610, 27510614626, 27404570811, 27297587845, 27189648537, 27080733310, 26970818873, 26860514895, 26749881215, 26638945079,
  26527612066, 26415880372, 26303743910, 26191205104, 26078262095, 25964913002, 25851155926, 25736984559, 25622401352, 25507404344,
  25391991554, 25276160979, 25159906075, 25043220212, 24926110432, 24808583862, 24690619891, 24572211660, 24453375716, 24334105168,
  24214402555, 24094289566, 23973730426, 23852717991, 23731254753, 23609348139, 23486985944, 23364165738, 23240885053, 23117141411,
  22992932292, 22868260251, 22743122738, 22617512000, 22491425381, 22364865469, 22237829575, 22110325620, 21982340221, 21853854392,
  21724876071, 21595402375, 21465523996, 21335066631, 21204110564, 21072652779, 20940690221, 20808219791, 20675238348, 20541742707,
  20407729639, 20273189965, 20138126270, 20002535182, 19866413280, 19729757093, 19592563099, 19454821531, 19316534959, 19177699697,
  19038312015, 18898368102, 18757857632, 18616783159, 18475140716, 18332926242, 18190135625, 18046764686, 17902809176, 17758264775,
  17613120164, 17467377811, 17321033173, 17174081626, 17026518465, 16878338903, 16729625841, 16580447652, 16430622991, 16280161466,
  16129042791, 15977261460, 15824827254, 15671719079, 15517931135, 15363552532, 15208482071, 15052713564, 14896240728, 14739057118,
  14581156171, 14422531202, 14263192500, 14103115895, 13942294256, 13780720259, 13618404450, 13455321140, 13291462529, 13126839316,
  12961424552, 12795267421, 12628321053, 12460557181, 12291966788, 12122540585, 11952269064, 11781163322, 11609192435, 11436346108,
  11262613786, 11087984575, 10912469770, 10736035343, 10558669421, 10380359798, 10201128199, 10020945455, 9839746165, 9657570857,
  9474393038, 9290175571, 9104944293, 8918639020, 8731295151, 8542838264, 8353289533, 8162620137, 7970809222, 7777840847,
  7583690704, 7388333280, 7191749639, 6993916106, 6794808139, 6594401966, 6392665227, 6189593833, 5985132396, 5779249027,
  5571910100, 5363079811, 5152719886, 4940790461, 4727247888, 4512046639, 4295137263, 4076478187, 3855997407, 3633632967,
  3409317659, 3182977757, 2954532335, 2723892692, 2490959941, 2255628131, 2017765691, 1777231058, 1533861362, 1287465995,
  1037821003, 784652578, 527625359, 266311718, 0]

private def c170_out : List Nat :=
[0, 191573690, 382546319, 572917857, 762688276, 951857549, 1140425649, 1328392550, 1515758227, 1702522656,
  1888685814, 2074247679, 2259208229, 2443567444, 2627325304, 2810481791, 2993036886, 3174990573, 3356342836, 3537093660,
  3717243030, 3896790934, 4075737358, 4254082292, 4431825724, 4608967645, 4785508046, 4961446918, 5136784255, 5311520050,
  5485654297, 5659186992, 5832118131, 6004447710, 6176175728, 6347302182, 6517827072, 6687750398, 6857072160, 7025792360,
  7193911000, 7361428082, 7528343610, 7694657588, 7860370021, 8025480915, 8189990275, 8353898108, 8517204421, 8679909222,
  8842012519, 9003514321, 9164414637, 9324713476, 9484410848, 9643506764, 9802001234, 9959894269, 10117185880, 10273876078,
  10429964875, 10585452282, 10740338311, 10894622974, 11048306282, 11201388248, 11353868882, 11505748197, 11657026203, 11807702912,
  11957778335, 12107252483, 12256125365, 12404396992, 12552067373, 12699136516, 12845604430, 12991471123, 13136736602, 13281400873,
  13425463941, 13568925812, 13711786488, 13854045973, 13995704268, 14136761373, 14277217288, 14417072010, 14556325537, 14694977863,
  14833028982, 14970478886, 15107327566, 15243575010, 15379221204, 15514266134, 15648709782, 15782552129, 15915793153, 16048432831,
  16180471135, 16311908037, 16442743505, 16572977504, 16702609997, 16831640943, 16960070298, 17087898015, 17215124043, 17341748328,
  17467770812, 17593191432, 17718010122, 17842226811, 17965841424, 18088853880, 18211264094, 18333071976, 18454277429, 18574880351,
  18694880634, 18814278164, 18933072819, 19051264470, 19168852981, 19285838207, 19402219995, 19517998181, 19633172612, 19747743144,
  19861709643, 19975071988, 20087830066, 20199983773, 20311533013, 20422477698, 20532817748, 20642553091, 20751683662, 20860209404,
  20968130267, 21075446208, 21182157192, 21288263190, 21393764180, 21498660146, 21602951079, 21706636976, 21809717840, 21912193679,
  22014064509, 22115330349, 22215991226, 22316047172, 22415498225, 22514344427, 22612585825, 22710222472, 22807254425, 22903681744,
  22999504496, 23094722750, 23189336579, 23283346062, 23376751280, 23469552318, 23561749264, 23653342211, 23744331254, 23834716493,
  23924498029, 24013675966, 24102250412, 24190221477, 24277589275, 24364353921, 24450515532, 24536074227, 24621030128, 24705383357,
  24789134038, 24872282298, 24954828265, 25036772067, 25118113835, 25198853699, 25278991792, 25358528246, 25437463195, 25515796772,
  25593529112, 25670660349, 25747190617, 25823120051, 25898448785, 25973176952, 26047304686, 26120832120, 26193759385, 26266086613,
  26337813934, 26408941477, 26479469369, 26549397736, 26618726703, 26687456393, 26755586926, 26823118421, 26890050998, 26956384780,
  27022119887, 27087256436, 27151794541, 27215734312, 27279075856, 27341819276, 27403964671, 27465512139, 27526461774, 27586813665,
  27646567897, 27705724549, 27764283696, 27822245407, 27879609746, 27936376773, 27992546540, 28048119094, 28103094477, 28157472723,
  28211253862, 28264437915, 28317024898, 28369014821, 28420407688, 28471203494, 28521402227, 28571003867, 28620008385, 28668415744,
  28716225900, 28763438797, 28810054372, 28856072552, 28901493254, 28946316385, 28990541843, 29034169513, 29077199271, 29119630983,
  29161464502, 29202699668, 29243336311, 29283374246, 29322813277, 29361653194, 29399893773, 29437534775, 29474575948, 29511017025,
  29546857722, 29582097739, 29616736761, 29650774455, 29684210469, 29717044435, 29749275964, 29780904649, 29811930062, 29842351755,
  29872169257, 29901382075, 29929989692, 29957991567, 29985387134, 30012175798, 30038356938, 30063929904, 30088894014, 30113248557,
  30136992786, 30160125919, 30182647138, 30204555586, 30225850363, 30246530525, 30266595082, 30286042993, 30304873163, 30323084440,
  30340675607, 30357645379, 30373992396, 30389715212, 30404812287, 30419281971, 30433122484, 30446335246, 30458921658, 30470883465,
  30482222562, 30492940278, 30503037922, 30512516761, 30521378069, 30529623100, 30537253090, 30544269258, 30550672777, 30556464829,
  30561646576, 30566219163, 30570183715, 30573541313, 30576292992, 30578439823, 30579982912, 30580923237, 30581261731, 30580999418,
  30580137275, 30578676290, 30576617571, 30573962010, 30570710451, 30566863749, 30562422796, 30557388407, 30551761380, 30545542492,
  30538732501, 30531332146, 30523342176, 30514763322, 30505596265, 30495841665, 30485500194, 30474572504, 30463059291, 30450961166,
  30438278627, 30425012214, 30411162448, 30396730380, 30381716029, 30366119887, 30349942425, 30333184094, 30315845322, 30297926519,
  30279428071, 30260350344, 30240693649, 30220458308, 30199644623, 30178252873, 30156283316, 30133736188, 30110611665, 30086909937,
  30062631172, 30037775515, 30012343087, 29986333949, 29959748175, 29932585816, 29904846899, 29876531427, 29847639377, 29818170702,
  29788125330, 29757503123, 29726303958, 29694527686, 29662174131, 29629243092, 29595734339, 29561648133, 29526985135, 29491744934,
  29455927180, 29419531404, 29382557109, 29345003857, 29306871089, 29268158216, 29228865175, 29188991310, 29148535931, 29107498315,
  29065877707, 29023673316, 28980884317, 28937509951, 28893549320, 28849001491, 28803865491, 28758140418, 28711825221, 28664918811,
  28617420169, 28569328122, 28520641793, 28471360036, 28421481545, 28371004968, 28319928906, 28268251913, 28215972617, 28163089472,
  28109600881, 28055505193, 28000800703, 27945485784, 27889558616, 27833017321, 27775859961, 27718084737, 27659689688, 27600672480,
  27541031032, 27480763118, 27419866308, 27358338338, 27296176603, 27233378722, 27169941889, 27105863441, 27041140559, 26975770320,
  26909749723, 26843075642, 26775744819, 26707753904, 26639099428, 26569777798, 26499785302, 26429118059, 26357772187, 26285743501,
  26213027654, 26139620126, 26065516212, 25990711011, 25915199417, 25838976095, 25762035475, 25684371728, 25605978816, 25526850312,
  25446979463, 25366359160, 25284981902, 25202839756, 25119924315, 25036226638, 24951737215, 24866445817, 24780341442, 24693412196,
  24605645133, 24517026066, 24427539281, 24337167183, 24245889766, 24153682955, 24061088343, 23968104190, 23874790335, 23781174023,
  23687160834, 23592748965, 23497932327, 23402713346, 23307090162, 23211060894, 23114623642, 23017772099, 22920508716, 22822831533,
  22724738567, 22626227817, 22527292738, 22427926699, 22328136744, 22227929999, 22127285852, 22026197445, 21924681326, 21822730602,
  21720347813, 21617554649, 21514315334, 21410622724, 21306479310, 21201892521, 21096850151, 20991349770, 20885388909, 20778965091,
  20672075797, 20564723580, 20456905892, 20348614979, 20239848185, 20130608098, 20020892029, 19910707899, 19800042325, 19688876320,
  19577217824, 19465063953, 19352505399, 19239367859, 19125731616, 19011593656, 18896950922, 18781800317, 18666138699, 18549962883,
  18433269639, 18316049790, 18198305919, 18080034655, 17961232577, 17841896215, 17722022045, 17601600302, 17480633554, 17359118116,
  17237050259, 17114426171, 16991235525, 16867480877, 16743158258, 16618263609, 16492792817, 16366741702, 16240106017, 16112881440,
  15985056653, 15856634124, 15727609310, 15597977587, 15467734250, 15336874513, 15205481276, 15073622912, 14941118076, 14807976375,
  14674177525, 14539716019, 14404601638, 14268813288, 14132345169, 13995286391, 13857535755, 13719087073, 13579934062, 13440070277,
  13299489154, 13158184009, 13016165131, 12873408350, 12729906536, 12585652364, 12440656380, 12294892894, 12148354107, 12001050718,
  11852955779, 11704118472, 11554491928, 11404047880, 11252777312, 11100670934, 10947719238, 10793933321, 10639282258, 10483755755,
  10327343257, 10170033870, 10011838890, 9852724287, 9692678189, 9531688391, 9369776617, 9206913698, 9043034233, 8878178750,
  8712320755, 8545423113, 8377511659, 8208526210, 8038502165, 7867365102, 7695136195, 7521786623, 7347295533, 7171646983,
  6994816665, 6816779066, 6637515250, 6457001542, 6275213399, 6092127051, 5907710137, 5721958568, 5534816956, 5346253411,
  5156234309, 4964723844, 4771683744, 4577074144, 4380851396, 4182969972, 3983380420, 3782041168, 3578880213, 3373835597,
  3166840113, 2957820035, 2746694437, 2533374618, 2317761692, 2099749707, 1879207091, 1655992283, 1429942412, 1200866870,
  968541703, 732693103, 492985709, 248991893, 0]

private def c171_out : List Nat :=
[0, 190505666, 380413916, 569724729, 758438084, 946553961, 1134072341, 1320993207, 1507316541, 1693042326,
  1878170547, 2062701188, 2246634236, 2429969677, 2612707499, 2794847690, 2976390239, 3157335137, 3337682374, 3517431941,
  3696583831, 3875138037, 4053094553, 4230453374, 4407214495, 4583377913, 4758943625, 4933911628, 5108281921, 5282054504,
  5455229376, 5627806539, 5799785993, 5971167741, 6141951786, 6312138131, 6481726780, 6650717738, 6819111011, 6986906604,
  7154104525, 7320704780, 7486707377, 7652112325, 7816919633, 7981129310, 8144741366, 8307755811, 8470172656, 8631991913,
  8793213592, 8953837706, 9113864267, 9273293288, 9432124781, 9590358759, 9747995235, 9905034222, 10061475734, 10217319784,
  10372566385, 10527215551, 10681267295, 10834721631, 10987578571, 11139838129, 11291500317, 11442565147, 11593032632, 11742902784,
  11892175614, 12040851132, 12188929350, 12336410276, 12483293921, 12629580292, 12775269397, 12920361244, 13064855838, 13208753185,
  13352053288, 13494756151, 13636861776, 13778370164, 13919281314, 14059595225, 14199311893, 14338431314, 14476953482, 14614878389,
  14752206025, 14888936379, 15025069437, 15160605185, 15295543605, 15429884677, 15563628380, 15696774689, 15829323578, 15961275017,
  16092628974, 16223385415, 16353544302, 16483105593, 16612069245, 16740435209, 16868203435, 16995373868, 17121946449, 17247921116,
  17373297801, 17498076433, 17622256937, 17745839231, 17868823230, 17991208843, 18112995973, 18234184518, 18354774369, 18474765411,
  18594157522, 18712950573, 18831144427, 18948738939, 19065733955, 19182129313, 19297924858, 19413120445, 19527715939, 19641711219,
  19755106170, 19867900686, 19980094670, 20091688031, 20202680687, 20313072564, 20422863595, 20532053719, 20640642884, 20748631044,
  20856018160, 20962804200, 21068989138, 21174572954, 21279555635, 21383937174, 21487717570, 21590896827, 21693474955, 21795451969,
  21896827891, 21997602748, 22097776573, 22197349403, 22296321279, 22394692249, 22492462363, 22589631677, 22686200251, 22782168148,
  22877535435, 22972302184, 23066468471, 23160034374, 23252999975, 23345365359, 23437130615, 23528295835, 23618861114, 23708826550,
  23798192243, 23886958295, 23975124814, 24062691907, 24149659683, 24236028254, 24321797734, 24406968238, 24491539883, 24575512787,
  24658887070, 24741662853, 24823840258, 24905419408, 24986400427, 25066783439, 25146568570, 25225755946, 25304345692, 25382337934,
  25459732799, 25536530412, 25612730900, 25688334387, 25763340999, 25837750859, 25911564092, 25984780819, 26057401163, 26129425244,
  26200853181, 26271685091, 26341921090, 26411561292, 26480605810, 26549054754, 26616908234, 26684166366, 26750829260, 26816897025,
  26882369766, 26947247584, 27011530578, 27075218842, 27138312467, 27200811542, 27262716153, 27324026380, 27384742300, 27444863983,
  27504391495, 27563324898, 27621664247, 27679409593, 27736560980, 27793118448, 27849082029, 27904451751, 27959227634, 28013409692,
  28066997933, 28119992359, 28172392966, 28224199742, 28275412666, 28326031711, 28376056841, 28425488011, 28474325169, 28522568253,
  28570217193, 28617271907, 28663732306, 28709598291, 28754869751, 28799546566, 28843628605, 28887115727, 28930007778, 28972304594,
  29014005997, 29055111796, 29095621790, 29135535762, 29174853483, 29213574709, 29251699183, 29289226631, 29326156765, 29362489280,
  29398223856, 29433360156, 29467897824, 29501836486, 29535175751, 29567915207, 29600054423, 29631592946, 29662530304, 29692866000,
  29722599515, 29751730305, 29780257801, 29808181408, 29835500502, 29862214432, 29888322515, 29913824039, 29938718257, 29963004387,
  29986681612, 30009749074, 30032205875, 30054051074, 30075283681, 30095902659, 30115906917, 30135295306, 30154066614, 30172219561,
  30189752792, 30206664869, 30222954260, 30238619325, 30253658294, 30268072570, 30281863539, 30295032568, 30307581365, 30319511790,
  30330825137, 30341522684, 30351605665, 30361075320, 30369932873, 30378179529, 30385816474, 30392844851, 30399265810, 30405080484,
  30410289987, 30414895414, 30418897817, 30422298202, 30425097610, 30427297119, 30428897679, 30429900194, 30430305661, 30430115029,
  30429329258, 30427949429, 30425976406, 30423411007, 30420254061, 30416506433, 30412168914, 30407242275, 30401727269, 30395624628,
  30388935067, 30381659312, 30373798068, 30365351992, 30356321721, 30346707903, 30336511168, 30325732187, 30314371549, 30302429730,
  30289907248, 30276804602, 30263122819, 30248861899, 30234022312, 30218604509, 30202608919, 30186035951, 30168885993, 30151159412,
  30132856554, 30113977710, 30094523184, 30074493258, 30053888193, 30032708227, 30010953578, 29988624404, 29965720878, 29942243150,
  29918191347, 29893565574, 29868365874, 29842592305, 29816244902, 29789323675, 29761828610, 29733759670, 29705116792, 29675899888,
  29646108806, 29615743408, 29584803530, 29553288982, 29521199549, 29488534987, 29455295540, 29421481850, 29387093495, 29352130111,
  29316591217, 29280476304, 29243784923, 29206516503, 29168670444, 29130246669, 29091244511, 29051663270, 29011502214, 28970760577,
  28929437559, 28887532326, 28845044109, 28801972002, 28758315062, 28714072310, 28669242834, 28623825576, 28577819440, 28531223398,
  28484036271, 28436257174, 28387884954, 28338918298, 28289355850, 28239196205, 28188437913, 28137079596, 28085119704, 28032556635,
  27979388735, 27925614296, 27871231686, 27816239084, 27760634610, 27704416323, 27647582422, 27590130944, 27532059556, 27473366175,
  27414048576, 27354104330, 27293531172, 27232326500, 27170487933, 27108012669, 27044898047, 26981141252, 26916739364, 26851689386,
  26785988198, 26719632548, 26652619092, 26584944367, 26516604788, 26447596651, 26377916085, 26307559217, 26236521873, 26164799717,
  26092388242, 26019282757, 25945478376, 25870970007, 25795752334, 25719819805, 25643166611, 25565786735, 25487673773, 25408820996,
  25329221322, 25248867279, 25167750966, 25085864009, 25003197505, 24919741982, 24835487256, 24750422374, 24664535494, 24577813729,
  24490242958, 24401807541, 24312489968, 24222270332, 24131124679, 24039592956, 23947673432, 23855364367, 23762725600, 23669784377,
  23576446277, 23482709497, 23388567948, 23294024055, 23199075959, 23103721780, 23007959617, 22911783163, 22815194869, 22718192774,
  22620774897, 22522939236, 22424679245, 22325988295, 22226873428, 22127341771, 22027372713, 21926959395, 21826118364, 21724842729,
  21623135029, 21521016954, 21418452727, 21315435205, 21211966880, 21108055179, 21003687897, 20898862605, 20793576833, 20687828104,
  20581613898, 20474936770, 20367794170, 20260178346, 20152086641, 20043521642, 19934480662, 19824971620, 19714981135, 19604490219,
  19493506812, 19382028029, 19270144564, 19157682113, 19044720959, 18931258088, 18817290443, 18702814926, 18587828396, 18472327669,
  18356309514, 18239764754, 18122695972, 18005099797, 17886972808, 17768311535, 17649112454, 17529365800, 17409074141, 17288233792,
  17166841024, 17044892024, 16922376467, 16799296908, 16675649378, 16551429818, 16426634115, 16301258089, 16175297492, 16048748004,
  15921598306, 15793850866, 15665501141, 15536544507, 15406976259, 15276791610, 15146073462, 15014890186, 14883060439, 14750593827,
  14617470066, 14483683649, 14349244357, 14214131096, 14078338066, 13941954377, 13804878829, 13667105235, 13528627312, 13389438615,
  13249532581, 13108902525, 12967558736, 12825477044, 12682650319, 12539071236, 12394750340, 12249661943, 12103798245, 11957169945,
  11809750095, 11661587877, 11512636422, 11362867463, 11212271984, 11060840695, 10908564087, 10755453258, 10601477284, 10446625870,
  10290888461, 10134254163, 9976734272, 9818294758, 9658923749, 9498609040, 9337372354, 9175184524, 9011980147, 8847799753,
  8682616847, 8516394293, 8349157928, 8180847568, 8011498612, 7841036638, 7669482820, 7496808337, 7322992336, 7148018875,
  6971863646, 6794501135, 6615912408, 6436073789, 6254960735, 6072549475, 5888807650, 5703731170, 5517264647, 5329376191,
  5140032178, 4949196802, 4756831791, 4562897280, 4367349621, 4170143285, 3971228822, 3770564659, 3568078792, 3363709265,
  3157388870, 2949043881, 2738593372, 2525948642, 2311010805, 2093673909, 1873806382, 1651266663, 1425891881, 1197491428,
  965841350, 730667838, 491635532, 248316804, 0]

private def c172_m0 : List Nat :=
[0, 188656958, 376721765, 564194422, 751074930, 937363291, 1123059508, 1308163583, 1492675521, 1676595327,
  1859923006, 2042658564, 2224802007, 2406353343, 2587312580, 2767679727, 2947454794, 3126637790, 3305228727, 3483227615,
  3660634467, 3837449296, 4013672115, 4189302938, 4364341780, 4538788655, 4712643580, 4885906571, 5058577645, 5230656820,
  5402144114, 5573039545, 5743343132, 5913054895, 6082174854, 6250703030, 6418639444, 6585984117, 6752737071, 6918898329,
  7084467914, 7249445849, 7413832157, 7577626862, 7740829988, 7903441560, 8065461602, 8226890139, 8387727196, 8547972798,
  8707626971, 8866689739, 9025161129, 9183041165, 9340329873, 9497027278, 9653133405, 9808648280, 9963571927, 10117904370,
  10271645635, 10424795745, 10577354724, 10729322595, 10880699381, 11031485105, 11181679788, 11331283452, 11480296117, 11628717804,
  11776548531, 11923788317, 12070437180, 12216495136, 12361962201, 12506838389, 12651123714, 12794818189, 12937921825, 13080434631,
  13222356617, 13363687789, 13504428153, 13644577713, 13784136471, 13923104428, 14061481583, 14199267933, 14336463473, 14473068196,
  14609082092, 14744505150, 14879337356, 15013578693, 15147229142, 15280288682, 15412757289, 15544634935, 15675921589, 15806617218,
  15936721786, 16066235251, 16195157570, 16323488696, 16451228577, 16578377157, 16704934376, 16830900171, 16956274472, 17081057205,
  17205248292, 17328847649, 17451855186, 17574270807, 17696094411, 17817325890, 17937965128, 18058012004, 18177466388, 18296328142,
  18414597120, 18532273165, 18649356131, 18765845879, 18881742279, 18997045209, 19111754559, 19225870228, 19339392124, 19452320163,
  19564654268, 19676394368, 19787540401, 19898092312, 20008050052, 20117413579, 20226182857, 20334357858, 20441938560, 20548924946,
  20655317007, 20761114737, 20866318138, 20970927217, 21074941986, 21178362463, 21281188670, 21383420636, 21485058393, 21586101981,
  21686551442, 21786406825, 21885668181, 21984335567, 22082409044, 22179888676, 22276774531, 22373066681, 22468765201, 22563870170,
  22658381670, 22752299787, 22845624609, 22938356227, 23030494736, 23122040233, 23212992818, 23303352593, 23393119662, 23482294132,
  23570876114, 23658865719, 23746263059, 23833068248, 23919281403, 24004902640, 24089932079, 24174369839, 24258216042, 24341470809,
  24424134263, 24506206528, 24587687728, 24668577987, 24748877430, 24828586183, 24907704370, 24986232116, 25064169546, 25141516785,
  25218273957, 25294441185, 25370018592, 25445006299, 25519404427, 25593213097, 25666432427, 25739062534, 25811103533, 25882555539,
  25953418663, 26023693016, 26093378705, 26162475837, 26230984519, 26298904859, 26366236964, 26432980938, 26499136880, 26564704887,
  26629685051, 26694077462, 26757882204, 26821099360, 26883729010, 26945771229, 27007226086, 27068093645, 27128373967, 27188067105,
  27247173109, 27305692023, 27363623885, 27420968726, 27477726572, 27533897444, 27589481354, 27644478310, 27698888312, 27752711354,
  27805947424, 27858596503, 27910658564, 27962133570, 28013021478, 28063322236, 28113035784, 28162162052, 28210700961, 28258652422,
  28306016339, 28352792603, 28398981097, 28444581692, 28489594249, 28534018620, 28577854643, 28621102144, 28663760939, 28705830829,
  28747311604, 28788203040, 28828504901, 28868216934, 28907338874, 28945870440, 28983811337, 29021161252, 29057919858, 29094086809,
  29129661743, 29164644279, 29199034018, 29232830542, 29266033412, 29298642170, 29330656335, 29362075405, 29392898855, 29423126135,
  29452756669, 29481789856, 29510225068, 29538061647, 29565298907, 29591936129, 29617972562, 29643407421, 29668239883, 29692469088,
  29716094135, 29739114078, 29761527927, 29783334642, 29804533129, 29825122239, 29845100760, 29864467412, 29883220841, 29901359611,
  29918882192, 29935786949, 29952072116, 29967739061, 29982789134, 29997223666, 30011043972, 30024251705, 30036848669, 30048836107,
  30060215245, 30070987267, 30081153363, 30090714706, 30099672450, 30108027734, 30115781651, 30122935303, 30129489774, 30135446130,
  30140805420, 30145568648, 30149736774, 30153310793, 30156291737, 30158680510, 30160477972, 30161685074, 30162302722, 30162331831,
  30161773437, 30160628362, 30158897381, 30156581280, 30153680882, 30150196936, 30146130172, 30141481301, 30136251016, 30130439991,
  30124048911, 30117078442, 30109529202, 30101401788, 30092696811, 30083414861, 30073556571, 30063122493, 30052113065, 30040528768,
  30028370065, 30015637943, 30002332369, 29988453778, 29974002584, 29958979182, 29943383946, 29927217229, 29910479365, 29893170666,
  29875291389, 29856841804, 29837822161, 29818232689, 29798073594, 29777345061, 29756047217, 29734180203, 29711744138, 29688739119,
  29665165221, 29641022456, 29616310853, 29591030417, 29565181129, 29538762947, 29511775805, 29484219611, 29456094251, 29427399544,
  29398135324, 29368301402, 29337897561, 29306923558, 29275379125, 29243264476, 29210580223, 29177325918, 29143501173, 29109105484,
  29074138318, 29038599201, 29002487541, 28965802714, 28928544618, 28890712564, 28852305830, 28813323663, 28773765275, 28733629846,
  28692916522, 28651624513, 28609752893, 28567300701, 28524266938, 28480650672, 28436450827, 28391666289, 28346296012, 28300338799,
  28253793747, 28206659685, 28158935284, 28110619171, 28061709927, 28012206086, 27962106254, 27911408867, 27860112309, 27808214913,
  27755714957, 27702610796, 27648900596, 27594582465, 27539654450, 27484114737, 27427961353, 27371191955, 27313804450, 27255796604,
  27197165978, 27137910299, 27078026957, 27017513563, 26956367309, 26894585526, 26832165394, 26769103987, 26705398305, 26641045222,
  26576041483, 26510383742, 26444068535, 26377092274, 26309451255, 26241141607, 26172159458, 26102500636, 26032160808, 25961135471,
  25889419940, 25817009335, 25743898571, 25670082340, 25595555101, 25520311056, 25444344200, 25367648144, 25290216176, 25212041233,
  25133115863, 25053432188, 24972981859, 24891756002, 24809745177, 24726939236, 24643327265, 24558897467, 24473637006, 24387531819,
  24300566331, 24212723110, 24123982337, 24034320172, 23944273643, 23853841044, 23763020644, 23671810703, 23580271060, 23488428961,
  23396189985, 23303552328, 23210509903, 23117065134, 23023216162, 22928961106, 22834298067, 22739220737, 22643731567, 22547828596,
  22451509843, 22354773306, 22257612439, 22160020613, 22062004870, 21963572337, 21864702403, 21765388209, 21665646302, 21565469791,
  21464861215, 21363842263, 21262377160, 21160458762, 21058089561, 20955276984, 20852008826, 20748282657, 20644096009, 20539446404,
  20434331322, 20328753318, 20222709842, 20116193141, 20009200559, 19901734684, 19793792827, 19685382909, 19576491547, 19467099755,
  19357215471, 19246835812, 19136051471, 19024688144, 18912826114, 18800462366, 18687593845, 18574217452, 18460330046, 18345928442,
  18231009411, 18115563774, 17999594116, 17883097065, 17766069200, 17648507050, 17530407093, 17411759562, 17292567027, 17172825802,
  17052532158, 16931682282, 16810265849, 16688285414, 16565737008, 16442616571, 16318919991, 16194643089, 16069781616, 15944331252,
  15818280678, 15691632362, 15564381761, 15436524251, 15308055127, 15178969602, 15049350577, 14919266425, 14788535802, 14657168314,
  14525143676, 14392456382, 14259116214, 14125102076, 13990408169, 13855123603, 13719147179, 13582472709, 13445093910, 13307004337,
  13168197427, 13028666495, 12888421830, 12747439262, 12605711660, 12463231700, 12320009928, 12176020655, 12031256081, 11885726905,
  11739406178, 11592343084, 11444490753, 11295820918, 11146324562, 10995992396, 10844814912, 10692803207, 10539926357, 10386174067,
  10231535782, 10076000608, 9919579840, 9762239450, 9603967565, 9444751979, 9284614417, 9123525710, 8961420457, 8798339186,
  8634255404, 8469131974, 8302994733, 8135783497, 7967533665, 7798170815, 7627716121, 7456140762, 7283423885, 7109549547,
  6934493441, 6758230054, 6580740450, 6402000954, 6221987024, 6040674888, 5858032186, 5674054829, 5488687430, 5301898098,
  5113653209, 4923916957, 4732651070, 4539815682, 4345367146, 4149259934, 3951444595, 3751879556, 3550492813, 3347222410,
  3142001139, 2934755274, 2725403889, 2513858283, 2300019569, 2083781797, 1865013394, 1643572798, 1419297139, 1191995809,
  961444855, 727370467, 489437285, 247217681, 0]

private def c172_out : List Nat :=
[0, 188648857, 376705587, 564170191, 751042670, 937323026, 1123011262, 1308107382, 1492611389, 1676523288,
  1859843085, 2042570786, 2224706398, 2406249928, 2587201385, 2767560778, 2947328116, 3126503409, 3305086668, 3483077905,
  3660477132, 3837284362, 4013499609, 4189122887, 4364154210, 4538593594, 4712441054, 4885696608, 5058360272, 5230432064,
  5401912002, 5572800105, 5743096392, 5912800882, 6081913596, 6250434555, 6418363780, 6585701292, 6752447114, 6918601268,
  7084163777, 7249134665, 7413513954, 7577301669, 7740497834, 7903102474, 8065115613, 8226537277, 8387367490, 8547606278,
  8707253665, 8866309678, 9024774342, 9182647682, 9339929724, 9496620493, 9652720014, 9808228312, 9963145413, 10117471341,
  10271206120, 10424349775, 10576902329, 10728863806, 10880234229, 11031013620, 11181202001, 11330799394, 11479805819, 11628221297,
  11776045846, 11923279485, 12069922232, 12215974104, 12361435116, 12506305283, 12650584619, 12794273136, 12937370845, 13079877757,
  13221793880, 13363119221, 13503853786, 13643997579, 13783550602, 13922512856, 14060884340, 14198665052, 14335854986, 14472454135,
  14608462489, 14743880037, 14878706766, 15012942659, 15146587697, 15279641858, 15412105118, 15543977450, 15675258824, 15805949205,
  15936048558, 16065556841, 16194474011, 16322800021, 16450534819, 16577678349, 16704230551, 16830191362, 16955560712, 17080338528,
  17204524731, 17328119237, 17451121956, 17573532793, 17695351646, 17816578407, 17937212962, 18057255188, 18176704955, 18295562126,
  18413826554, 18531498084, 18648576568, 18765061867, 18880953852, 18996252401, 19110957404, 19225068760, 19338586377, 19451510170,
  19563840062, 19675575984, 19786717873, 19897265673, 20007219336, 20116578820, 20225344090, 20333515116, 20441091877, 20548074356,
  20654462543, 20760256434, 20865456029, 20970061336, 21074072367, 21177489140, 21280311677, 21382540007, 21484174162, 21585214181,
  21685660108, 21785511990, 21884769880, 21983433834, 22081503912, 22178980179, 22275862703, 22372151555, 22467846811, 22562948550,
  22657456854, 22751371808, 22844693501, 22937422024, 23029557471, 23121099940, 23212049530, 23302406344, 23392170486, 23481342062,
  23569921184, 23657907962, 23745302509, 23832104939, 23918315367, 24003933911, 24088960690, 24173395824, 24257239434, 24340491641,
  24423152569, 24505222340, 24586701079, 24667588911, 24747885960, 24827592351, 24906708210, 24985233661, 25063168829, 25140513839,
  25217268814, 25293433878, 25369009153, 25443994762, 25518390825, 25592197461, 25665414790, 25738042928, 25810081991, 25881532093,
  25952393346, 26022665860, 26092349743, 26161445101, 26229952041, 26297870672, 26365201100, 26431943428, 26498097757, 26563664182,
  26628642796, 26693033688, 26756836943, 26820052645, 26882680872, 26944721699, 27006175196, 27067041427, 27127320452, 27187012325,
  27246117095, 27304634806, 27362565496, 27419909196, 27476665933, 27532835726, 27588418589, 27643414528, 27697823544, 27751645631,
  27804880777, 27857528962, 27909590159, 27961064333, 28011951439, 28062251426, 28111964232, 28161089789, 28209628017, 28257578828,
  28304942124, 28351717798, 28397905731, 28443505795, 28488517852, 28532941752, 28576777333, 28620024422, 28662682835, 28704752373,
  28746232825, 28787123968, 28827425564, 28867137362, 28906259096, 28944790485, 28982731234, 29020081030, 29056839546, 29093006436,
  29128581337, 29163563869, 29197953633, 29231750210, 29264953162, 29297562030, 29329576334, 29360995572, 29391819217, 29422046720,
  29451677506, 29480710973, 29509146493, 29536983408, 29564221031, 29590858644, 29616895496, 29642330801, 29667163737, 29691393443,
  29715019018, 29738039517, 29760453949, 29782261274, 29803460399, 29824050173, 29844029385, 29863396755, 29882150929, 29900290471,
  29917813851, 29934719433, 29951005452, 29966673275, 29981724252, 29996159714, 30009980976, 30023189691, 30035787663, 30047776134,
  30059156331, 30069929436, 30080096640, 30089659116, 30098618018, 30106974484, 30114729608, 30121884491, 30128440217, 30134397853,
  30139758446, 30144523001, 30148692478, 30152267872, 30155250213, 30157640407, 30159439313, 30160647882, 30161267020, 30161297641,
  30160740782, 30159597264, 30157867862, 30155553362, 30152654588, 30149172288, 30145107191, 30140460009, 30135231434, 30129422141,
  30123032814, 30116064119, 30108516674, 30100391076, 30091687935, 30082407842, 30072551429, 30062119249, 30051111739, 30039529381,
  30027372637, 30014642493, 30001338917, 29987462344, 29973013188, 29957991843, 29942398683, 29926234062, 29909498313, 29892191747,
  29874314622, 29855867209, 29836849757, 29817262493, 29797105625, 29776379337, 29755083756, 29733219024, 29710785259, 29687782558,
  29664210995, 29640070584, 29615361352, 29590083305, 29564236423, 29537820665, 29510835963, 29483282227, 29455159342, 29426467126,
  29397205415, 29367374018, 29336972719, 29306001275, 29274459417, 29242347360, 29209665714, 29176414033, 29142591928, 29108198895,
  29073234401, 29037697972, 29001589015, 28964906906, 28927651544, 28889822239, 28851418270, 28812438883, 28772883291, 28732750673,
  28692040175, 28650751006, 28608882241, 28566432919, 28523402040, 28479788673, 28435591742, 28390810132, 28345442797, 28299488541,
  28252946459, 28205815381, 28158093978, 28109780877, 28060874659, 28011373858, 27961277080, 27910582760, 27859289283, 27807394981,
  27754898132, 27701797091, 27648090025, 27593775040, 27538850185, 27483313645, 27427163447, 27370397248, 27313012955, 27255008333,
  27196380944, 27137128514, 27077248434, 27016738314, 26955595346, 26893816861, 26831400039, 26768341955, 26704639607, 26640289870,
  26575289489, 26509635118, 26443323292, 26376350425, 26308712811, 26240406580, 26171427859, 26101772477, 26031436100, 25960414225,
  25888702167, 25816295046, 25743187777, 25669375053, 25594851331, 25519610814, 25443647497, 25366954991, 25289526584, 25211355212,
  25132433424, 25052753341, 24972306615, 24891084371, 24809077169, 24726274861, 24642666533, 24558240389, 24472983592, 24386882078,
  24299920274, 24212080746, 24123343676, 24033685224, 23943642408, 23853213522, 23762396835, 23671190607, 23579654677, 23487816291,
  23395581028, 23302947085, 23209908373, 23116467317, 23022622058, 22928370716, 22833711390, 22738637773, 22643152316, 22547253058,
  22450938018, 22354205194, 22257048040, 22159459927, 22061447897, 21963019077, 21864152856, 21764842375, 21665104181, 21564931383,
  21464326520, 21363311281, 21261849891, 21159935206, 21057569718, 20954760854, 20851496409, 20747773953, 20643591018, 20538945126,
  20433833757, 20328259466, 20222219703, 20115706715, 20008717846, 19901255684, 19793317541, 19684911336, 19576023688, 19466635609,
  19356755039, 19246379093, 19135598465, 19024238851, 18912380534, 18800020499, 18687155691, 18573783011, 18459899318, 18345501427,
  18230586109, 18115144185, 17999178240, 17882684902, 17765660750, 17648102314, 17530006070, 17411362252, 17292173430, 17172435918,
  17052145987, 16931299824, 16809887104, 16687910382, 16565365689, 16442248966, 16318556100, 16194282911, 16069425151, 15943978500,
  15817931639, 15691287036, 15564040148, 15436186351, 15307720940, 15178639128, 15049023816, 14918943377, 14788216467, 14656852692,
  14524831767, 14392148187, 14258811732, 14124801308, 13990111114, 13854830262, 13718857551, 13582186794, 13444811708, 13306725848,
  13167922651, 13028395432, 12888154480, 12747175625, 12605451737, 12462975491, 12319757432, 12175771872, 12031011011, 11885485548,
  11739168535, 11592109154, 11444260536, 11295594414, 11146101772, 10995773320, 10844599549, 10692591557, 10539718420, 10385969843,
  10231335271, 10075803810, 9919386756, 9762050079, 9603781907, 9444570034, 9284436185, 9123351192, 8961249652, 8798172094,
  8634092025, 8468972308, 8302838780, 8135631257, 7967385138, 7798026001, 7627575020, 7456003374, 7283290210, 7109419586,
  6934367194, 6758107520, 6580621630, 6401885848, 6221875631, 6040567208, 5857928220, 5673954576, 5488590890, 5301805271,
  5113564095, 4923831556, 4732569382, 4539737707, 4345292884, 4149189385, 3951377759, 3751816433, 3550433403, 3347166713,
  3141949155, 2934707003, 2725359331, 2513817438, 2299982437, 2083748378, 1864983688, 1643546805, 1419274860, 1191977243,
  961430002, 727359327, 489429858, 247213967, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 634 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 504 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 104601327 105412190 1000000 tailC_130_1024 504 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 355730160470 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    355730160470 * 810863 ^ 120 ≤ 5 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 5 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 634, (runPrimalTours 634 130 1024 120 (gsInitList180 634)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 634) (b := 130) (epsP := 1024) (s_sub_b := 504) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 104601327) (bp := 105412190) (p := 810863) (q := 1000000)
    (D := 1000000000) (A := 355730160470) (B := 5) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 634 169 44000 1 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 465) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 634 170 44000 9 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 464) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 634 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 463) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 634 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 462) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 634 172 44000 3 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 462) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 634 172 44000 17 c171_out = c172_out := by
  have ha0 : runPrimalTours 634 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 634 172 44000 17 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 634 172 44000 t c171_out) (show (17 : Nat) = 14 + 3 from rfl)).trans
      ((runPrimalTours_add 634 172 44000 14 3 c171_out).trans
        ((congrArg (runPrimalTours 634 172 44000 3) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 634 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 634 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 188646203 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 634 W14_D_FIN W14_EPS_172 (runCone 634 w14OuterCone c172_out) = 188646203 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 188646203 D24 (2764680 * 2764680) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 634 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 634 634 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 634 634 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 634, (gsSchedUQ24_180 634 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 634 w14OuterStages = (runPrimalTours 634 172 W14_EPS_172 17 (runPrimalTours 634 171 W14_EPS_172 2 (runPrimalTours 634 170 W14_EPS_172 9 (runPrimalTours 634 169 W14_EPS_172 1 (runPrimalTours 634 130 W14_EPS_PRE 120 (gsInitList180 634)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 634 w14OuterStages = (runPrimalTours 634 172 44000 17 (runPrimalTours 634 171 44000 2 (runPrimalTours 634 170 44000 9 (runPrimalTours 634 169 44000 1 (runPrimalTours 634 130 1024 120 (gsInitList180 634)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 634, (runPrimalTours 634 169 44000 1 (runPrimalTours 634 130 1024 120 (gsInitList180 634))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h_stage0_le r hr
  have h2 : ∀ r ≤ 634, (runPrimalTours 634 170 44000 9 (runPrimalTours 634 169 44000 1 (runPrimalTours 634 130 1024 120 (gsInitList180 634)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 9 h1 r hr
  have h3 : ∀ r ≤ 634, (runPrimalTours 634 171 44000 2 (runPrimalTours 634 170 44000 9 (runPrimalTours 634 169 44000 1 (runPrimalTours 634 130 1024 120 (gsInitList180 634))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 17 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 634 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 634) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 634) (le_refl 634)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 634) (le_refl 634)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 188646203 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 634 W14_D_FIN W14_EPS_172
            (runCone 634 w14OuterCone (gsSchedUQ24_180 634 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 634 W14_D_FIN W14_EPS_172 (runCone 634 w14OuterCone c172_out) := hmono_n
      _ = 188646203 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((188646203 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2764680 * 2764680 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
