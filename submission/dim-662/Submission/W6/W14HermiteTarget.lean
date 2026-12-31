import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 662` Hermite Multiplier (`gamma = 3534053 / 10000 = 353.405300`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 170x9 -> 171x4 -> 172x15` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `196884331` (`gamma_exact = 353.403444 <= 353.405300`).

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
def W14_GAMMA_NUM : Nat := 3534053
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 170 9 W14_EPS_172
  , .primal 171 4 W14_EPS_172
  , .primal 172 15 W14_EPS_172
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
[0, 1669611968, 3334172160, 4993680576, 6648137216, 8297542080, 9941895168, 11581196480, 13215446016, 14844643776,
  16468789760, 18087883968, 19701926400, 21310917056, 22914855936, 24513743040, 26107578368, 27696361920, 29280093696, 30858773696,
  32432401920, 34000978368, 35564503040, 37122975936, 38676397056, 40224766400, 41768083968, 43306349760, 44839563776, 46367726016,
  47890836480, 49408895168, 50921902080, 52429857216, 53932760576, 55430612160, 56923411968, 58411160000, 59893856256, 61371500736,
  62844093440, 64311634368, 65774123520, 67231560896, 68683946496, 70131280320, 71573562368, 73010792640, 74442971136, 75870097856,
  77292172800, 78709195968, 80121167360, 81528086976, 82929954816, 84326770880, 85718535168, 87105247680, 88486908416, 89863517376,
  91235074560, 92601579968, 93963033600, 95319435456, 96670785536, 98017083840, 99358330368, 100694525120, 102025668096, 103351759296,
  104672798720, 105988786368, 107299722240, 108605606336, 109906438656, 111202219200, 112492947968, 113778624960, 115059250176, 116334823616,
  117605345280, 118870815168, 120131233280, 121386599616, 122636914176, 123882176960, 125122387968, 126357547200, 127587654656, 128812710336,
  130032714240, 131247666368, 132457566720, 133662415296, 134862212096, 136056957120, 137246650368, 138431291840, 139610881536, 140785419456,
  141954905600, 143119339968, 144278722560, 145433053376, 146582332416, 147726559680, 148865735168, 149999858880, 151128930816, 152252950976,
  153371919360, 154485835968, 155594700800, 156698513856, 157797275136, 158890984640, 159979642368, 161063248320, 162141802496, 163215304896,
  164283755520, 165347154368, 166405501440, 167458796736, 168507040256, 169550232000, 170588371968, 171621460160, 172649496576, 173672481216,
  174690414080, 175703295168, 176711124480, 177713902016, 178711627776, 179704301760, 180691923968, 181674494400, 182652013056, 183624479936,
  184591895040, 185554258368, 186511569920, 187463829696, 188411037696, 189353193920, 190290298368, 191222351040, 192149351936, 193071301056,
  193988198400, 194900043968, 195806837760, 196708579776, 197605270016, 198496908480, 199383495168, 200265030080, 201141513216, 202012944576,
  202879324160, 203740651968, 204596928000, 205448152256, 206294324736, 207135445440, 207971514368, 208802531520, 209628496896, 210449410496,
  211265272320, 212076082368, 212881840640, 213682547136, 214478201856, 215268804800, 216054355968, 216834855360, 217610302976, 218380698816,
  219146042880, 219906335168, 220661575680, 221411764416, 222156901376, 222896986560, 223632019968, 224362001600, 225086931456, 225806809536,
  226521635840, 227231410368, 227936133120, 228635804096, 229330423296, 230019990720, 230704506368, 231383970240, 232058382336, 232727742656,
  233392051200, 234051307968, 234705512960, 235354666176, 235998767616, 236637817280, 237271815168, 237900761280, 238524655616, 239143498176,
  239757288960, 240366027968, 240969715200, 241568350656, 242161934336, 242750466240, 243333946368, 243912374720, 244485751296, 245054076096,
  245617349120, 246175570368, 246728739840, 247276857536, 247819923456, 248357937600, 248890899968, 249418810560, 249941669376, 250459476416,
  250972231680, 251479935168, 251982586880, 252480186816, 252972734976, 253460231360, 253942675968, 254420068800, 254892409856, 255359699136,
  255821936640, 256279122368, 256731256320, 257178338496, 257620368896, 258057347520, 258489274368, 258916149440, 259337972736, 259754744256,
  260166464000, 260573131968, 260974748160, 261371312576, 261762825216, 262149286080, 262530695168, 262907052480, 263278358016, 263644611776,
  264005813760, 264361963968, 264713062400, 265059109056, 265400103936, 265736047040, 266066938368, 266392777920, 266713565696, 267029301696,
  267339985920, 267645618368, 267946199040, 268241727936, 268532205056, 268817630400, 269098003968, 269373325760, 269643595776, 269908814016,
  270168980480, 270424095168, 270674158080, 270919169216, 271159128576, 271394036160, 271623891968, 271848696000, 272068448256, 272283148736,
  272492797440, 272697394368, 272896939520, 273091432896, 273280874496, 273465264320, 273644602368, 273818888640, 273988123136, 274152305856,
  274311436800, 274465515968, 274614543360, 274758518976, 274897442816, 275031314880, 275160135168, 275283903680, 275402620416, 275516285376,
  275624898560, 275728459968, 275826969600, 275920427456, 276008833536, 276092187840, 276170490368, 276243741120, 276311940096, 276375087296,
  276433182720, 276486226368, 276534218240, 276577158336, 276615046656, 276647883200, 276675667968, 276698400960, 276716082176, 276728711616,
  276736289280, 276738815168, 276736289280, 276728711616, 276716082176, 276698400960, 276675667968, 276647883200, 276615046656, 276577158336,
  276534218240, 276486226368, 276433182720, 276375087296, 276311940096, 276243741120, 276170490368, 276092187840, 276008833536, 275920427456,
  275826969600, 275728459968, 275624898560, 275516285376, 275402620416, 275283903680, 275160135168, 275031314880, 274897442816, 274758518976,
  274614543360, 274465515968, 274311436800, 274152305856, 273988123136, 273818888640, 273644602368, 273465264320, 273280874496, 273091432896,
  272896939520, 272697394368, 272492797440, 272283148736, 272068448256, 271848696000, 271623891968, 271394036160, 271159128576, 270919169216,
  270674158080, 270424095168, 270168980480, 269908814016, 269643595776, 269373325760, 269098003968, 268817630400, 268532205056, 268241727936,
  267946199040, 267645618368, 267339985920, 267029301696, 266713565696, 266392777920, 266066938368, 265736047040, 265400103936, 265059109056,
  264713062400, 264361963968, 264005813760, 263644611776, 263278358016, 262907052480, 262530695168, 262149286080, 261762825216, 261371312576,
  260974748160, 260573131968, 260166464000, 259754744256, 259337972736, 258916149440, 258489274368, 258057347520, 257620368896, 257178338496,
  256731256320, 256279122368, 255821936640, 255359699136, 254892409856, 254420068800, 253942675968, 253460231360, 252972734976, 252480186816,
  251982586880, 251479935168, 250972231680, 250459476416, 249941669376, 249418810560, 248890899968, 248357937600, 247819923456, 247276857536,
  246728739840, 246175570368, 245617349120, 245054076096, 244485751296, 243912374720, 243333946368, 242750466240, 242161934336, 241568350656,
  240969715200, 240366027968, 239757288960, 239143498176, 238524655616, 237900761280, 237271815168, 236637817280, 235998767616, 235354666176,
  234705512960, 234051307968, 233392051200, 232727742656, 232058382336, 231383970240, 230704506368, 230019990720, 229330423296, 228635804096,
  227936133120, 227231410368, 226521635840, 225806809536, 225086931456, 224362001600, 223632019968, 222896986560, 222156901376, 221411764416,
  220661575680, 219906335168, 219146042880, 218380698816, 217610302976, 216834855360, 216054355968, 215268804800, 214478201856, 213682547136,
  212881840640, 212076082368, 211265272320, 210449410496, 209628496896, 208802531520, 207971514368, 207135445440, 206294324736, 205448152256,
  204596928000, 203740651968, 202879324160, 202012944576, 201141513216, 200265030080, 199383495168, 198496908480, 197605270016, 196708579776,
  195806837760, 194900043968, 193988198400, 193071301056, 192149351936, 191222351040, 190290298368, 189353193920, 188411037696, 187463829696,
  186511569920, 185554258368, 184591895040, 183624479936, 182652013056, 181674494400, 180691923968, 179704301760, 178711627776, 177713902016,
  176711124480, 175703295168, 174690414080, 173672481216, 172649496576, 171621460160, 170588371968, 169550232000, 168507040256, 167458796736,
  166405501440, 165347154368, 164283755520, 163215304896, 162141802496, 161063248320, 159979642368, 158890984640, 157797275136, 156698513856,
  155594700800, 154485835968, 153371919360, 152252950976, 151128930816, 149999858880, 148865735168, 147726559680, 146582332416, 145433053376,
  144278722560, 143119339968, 141954905600, 140785419456, 139610881536, 138431291840, 137246650368, 136056957120, 134862212096, 133662415296,
  132457566720, 131247666368, 130032714240, 128812710336, 127587654656, 126357547200, 125122387968, 123882176960, 122636914176, 121386599616,
  120131233280, 118870815168, 117605345280, 116334823616, 115059250176, 113778624960, 112492947968, 111202219200, 109906438656, 108605606336,
  107299722240, 105988786368, 104672798720, 103351759296, 102025668096, 100694525120, 99358330368, 98017083840, 96670785536, 95319435456,
  93963033600, 92601579968, 91235074560, 89863517376, 88486908416, 87105247680, 85718535168, 84326770880, 82929954816, 81528086976,
  80121167360, 78709195968, 77292172800, 75870097856, 74442971136, 73010792640, 71573562368, 70131280320, 68683946496, 67231560896,
  65774123520, 64311634368, 62844093440, 61371500736, 59893856256, 58411160000, 56923411968, 55430612160, 53932760576, 52429857216,
  50921902080, 49408895168, 47890836480, 46367726016, 44839563776, 43306349760, 41768083968, 40224766400, 38676397056, 37122975936,
  35564503040, 34000978368, 32432401920, 30858773696, 29280093696, 27696361920, 26107578368, 24513743040, 22914855936, 21310917056,
  19701926400, 18087883968, 16468789760, 14844643776, 13215446016, 11581196480, 9941895168, 8297542080, 6648137216, 4993680576,
  3334172160, 1669611968, 0]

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
[0, 238657996, 476596499, 713815511, 950315034, 1186095068, 1421155616, 1655496679, 1889118258, 2122020355,
  2354202972, 2585666110, 2816409770, 3046433954, 3275738663, 3504323898, 3732189661, 3959335952, 4185762772, 4411470122,
  4636458003, 4860726415, 5084275358, 5307104833, 5529214840, 5750605379, 5971276449, 6191228050, 6410460181, 6628972842,
  6846766032, 7063839749, 7280193993, 7495828761, 7710744053, 7924939866, 8138416199, 8351173049, 8563210415, 8774528294,
  8985126684, 9195005582, 9404164985, 9612604891, 9820325297, 10027326200, 10233607597, 10439169484, 10644011859, 10848134719,
  11051538060, 11254221879, 11456186172, 11657430937, 11857956170, 12057761868, 12256848027, 12455214645, 12652861718, 12849789243,
  13045997217, 13241485637, 13436254500, 13630303803, 13823633544, 14016243720, 14208134329, 14399305368, 14589756836, 14779488730,
  14968501048, 15156793789, 15344366952, 15531220535, 15717354538, 15902768959, 16087463798, 16271439055, 16454694729, 16637230821,
  16819047331, 17000144260, 17180521608, 17360179377, 17539117568, 17717336183, 17894835224, 18071614693, 18247674593, 18423014927,
  18597635697, 18771536908, 18944718562, 19117180664, 19288923218, 19459946228, 19630249700, 19799833638, 19968698047, 20136842933,
  20304268302, 20470974160, 20636960513, 20802227368, 20966774732, 21130602611, 21293711012, 21456099943, 21617769411, 21778719424,
  21938949989, 22098461114, 22257252808, 22415325078, 22572677932, 22729311378, 22885225425, 23040420080, 23194895352, 23348651248,
  23501687776, 23654004945, 23805602761, 23956481232, 24106640365, 24256080167, 24404800645, 24552801805, 24700083653, 24846646194,
  24992489433, 25137613374, 25282018021, 25425703377, 25568669445, 25710916226, 25852443721, 25993251931, 26133340854, 26272710488,
  26411360829, 26549291874, 26686503617, 26822996050, 26958769165, 27093822951, 27228157397, 27361772489, 27494668212, 27626844549,
  27758301483, 27889038995, 28019057066, 28148355675, 28276934802, 28404794425, 28531934522, 28658355071, 28784056050, 28909037436,
  29033299207, 29156841341, 29279663815, 29401766607, 29523149696, 29643813061, 29763756681, 29882980536, 30001484606, 30119268874,
  30236333321, 30352677930, 30468302686, 30583207573, 30697392577, 30810857686, 30923602887, 31035628170, 31146933525, 31257518944,
  31367384420, 31476529947, 31584955521, 31692661139, 31799646799, 31905912501, 32011458245, 32116284035, 32220389874, 32323775768,
  32426441724, 32528387751, 32629613859, 32730120060, 32829906367, 32928972795, 33027319359, 33124946078, 33221852970, 33318040056,
  33413507358, 33508254899, 33602282703, 33695590797, 33788179207, 33880047962, 33971197091, 34061626625, 34151336596, 34240327036,
  34328597978, 34416149457, 34502981508, 34589094168, 34674487473, 34759161461, 34843116170, 34926351638, 35008867905, 35090665009,
  35171742991, 35252101890, 35331741746, 35410662599, 35488864489, 35566347456, 35643111539, 35719156777, 35794483208, 35869090870,
  35942979800, 36016150035, 36088601609, 36160334557, 36231348911, 36301644704, 36371221965, 36440080722, 36508221002, 36575642830,
  36642346228, 36708331216, 36773597811, 36838146029, 36901975882, 36965087379, 37027480527, 37089155327, 37150111779, 37210349878,
  37269869615, 37328670976, 37386753944, 37444118496, 37500764605, 37556692237, 37611901353, 37666391909, 37720163854, 37773217130,
  37825551672, 37877167407, 37928064256, 37978242131, 38027700934, 38076440560, 38124460892, 38171761804, 38218343159, 38264204808,
  38309346589, 38353768328, 38397469836, 38440450910, 38482711329, 38524250854, 38565069265, 38605166361, 38644541957, 38683195884,
  38721127990, 38758338138, 38794826212, 38830592107, 38865635732, 38899957011, 38933555882, 38966432296, 38998586218, 39030017626,
  39060726510, 39090712871, 39119976724, 39148518094, 39176337016, 39203433537, 39229807714, 39255459614, 39280389312, 39304596893,
  39328082451, 39350846089, 39372887915, 39394208048, 39414806612, 39434683739, 39453839567, 39472274241, 39489987912, 39506980735,
  39523252871, 39538804486, 39553635750, 39567746837, 39581137926, 39593809198, 39605760842, 39616993061, 39627506057, 39637300036,
  39646375203, 39654731764, 39662369925, 39669289892, 39675491871, 39680976071, 39685742700, 39689791964, 39693124066, 39695739207,
  39697637585, 39698819394, 39699284826, 39699034069, 39698067305, 39696384712, 39693986464, 39690872729, 39687043669, 39682499440,
  39677240192, 39671266071, 39664577216, 39657173759, 39649055822, 39640223518, 39630676951, 39620416217, 39609441400, 39597752575,
  39585349805, 39572233141, 39558402623, 39543858279, 39528600123, 39512628156, 39495942366, 39478542728, 39460429198, 39441601719,
  39422060216, 39401804598, 39380834756, 39359150563, 39336751874, 39313638522, 39289810321, 39265267064, 39240008522, 39214034444,
  39187344554, 39159938552, 39131816112, 39102976882, 39073420482, 39043146505, 39012154512, 38980444036, 38948014576, 38914865598,
  38880996533, 38846406775, 38811095680, 38775062562, 38738306695, 38700827307, 38662623582, 38623694654, 38584039606, 38543657467,
  38502547209, 38460707742, 38418137913, 38374836499, 38330802205, 38286033656, 38240529392, 38194287863, 38147307417, 38099586293,
  38051122610, 38001914351, 37951959346, 37901255251, 37849799511, 37797594250, 37744641635, 37690943714, 37636502373, 37581319546,
  37525397128, 37468737698, 37411342474, 37353213283, 37294351914, 37234760119, 37174439613, 37113392073, 37051619140, 36989122416,
  36925903420, 36861963681, 36797304689, 36731927896, 36665834717, 36599026529, 36531504623, 36463270300, 36394324822, 36324669413,
  36254305259, 36183233457, 36111455115, 36038971303, 35965783050, 35891891346, 35817297142, 35742001348, 35666004835, 35589308379,
  35511912770, 35433818757, 35355027047, 35275538306, 35195353158, 35114472860, 35032899184, 34950632496, 34867673231, 34784021666,
  34699678032, 34614642635, 34528915616, 34442497070, 34355387778, 34267587735, 34179096889, 34089915140, 34000042340, 33909478291,
  33818222745, 33726275536, 33633636313, 33540304672, 33446280157, 33351562397, 33256150825, 33160044819, 33063243845, 32965747164,
  32867554423, 32768664911, 32669077704, 32568791816, 32467806198, 32366119736, 32263731410, 32160639969, 32056844094, 31952342394,
  31847133405, 31741215762, 31634587849, 31527247971, 31419194351, 31310425394, 31200939294, 31090733754, 30979806808, 30868156301,
  30755779809, 30642675125, 30528839597, 30414270867, 30298966020, 30182922329, 30066136866, 29948606564, 29830328258, 29711298622,
  29591514158, 29470971249, 29349666126, 29227594859, 29104753367, 28981137350, 28856742512, 28731564163, 28605597405, 28478837119,
  28351277951, 28222914295, 28093740280, 27963749747, 27832936235, 27701292952, 27568812840, 27435488342, 27301311485, 27166273841,
  27030366480, 26893579923, 26755904081, 26617328185, 26477840738, 26337429322, 26196080531, 26053779814, 25910511274, 25766257426,
  25620998827, 25474713634, 25327376937, 25178959038, 25030065491, 24880704218, 24730861840, 24580519372, 24429684757, 24278355113,
  24126621136, 23974308525, 23821497566, 23668185248, 23514368517, 23360044279, 23205209395, 23049860684, 22893994919, 22737602926,
  22580687291, 22423244647, 22265271576, 22106764612, 21947720234, 21788128681, 21627992525, 21467308084, 21306071633, 21144279364,
  20981920955, 20818998965, 20655509430, 20491448294, 20326811449, 20161594720, 19995793864, 19829404564, 19662415506, 19494829163,
  19326640998, 19157846391, 18988440642, 18818418970, 18647864281, 18476844953, 18305179647, 18132877976, 17959919661, 17786299202,
  17612026386, 17437080125, 17261454625, 17085239004, 16908332068, 16730727637, 16552419435, 16373401025, 16193665851, 16013207235,
  15832035475, 15650126409, 15467472915, 15284067677, 15099921249, 14915007952, 14729319995, 14542868087, 14355625290, 14167640797,
  13978867749, 13789277891, 13598862217, 13407611449, 13215516091, 13022587253, 12828794023, 12634126121, 12438573005, 12242123796,
  12044789805, 11846537017, 11647353577, 11447227296, 11246179916, 11044182287, 10841169026, 10637180681, 10432190780, 10226162207,
  10019120823, 9811006467, 9601854563, 9391590715, 9180236125, 8967762001, 8754147520, 8539376773, 8323425486, 8106268182,
  7887885963, 7668255195, 7447351379, 7225150789, 7001621116, 6776758322, 6550507077, 6322835553, 6093710190, 5863095255,
  5630952553, 5397242305, 5161920955, 4924943078, 4686259335, 4445828280, 4203578049, 3959446843, 3713367635, 3465266902,
  3215063955, 2962670368, 2707987581, 2450910032, 2191306627, 1929036402, 1663937253, 1395819596, 1124460909, 849589532,
  570873686, 287892906, 0]

private def eVec130 : List Nat :=
[0, 6433905, 12854895, 19262845, 25657631, 32039131, 38407220, 44761778, 51102682, 57429811,
  63743044, 70042262, 76327344, 82598173, 88854629, 95096595, 101323954, 107536589, 113734384, 119917223,
  126084992, 132237577, 138374863, 144496737, 150603087, 156693801, 162768767, 168827874, 174871013, 180898073,
  186908946, 192903523, 198881695, 204843357, 210788401, 216716720, 222628210, 228522766, 234400282, 240260657,
  246103786, 251929566, 257737897, 263528677, 269301804, 275057180, 280794705, 286514279, 292215805, 297899185,
  303564321, 309211119, 314839482, 320449314, 326040522, 331613011, 337166689, 342701462, 348217239, 353713928,
  359191439, 364649682, 370088566, 375508004, 380907907, 386288188, 391648759, 396989535, 402310429, 407611357,
  412892235, 418152978, 423393504, 428613730, 433813575, 438992957, 444151796, 449290012, 454407525, 459504258,
  464580132, 469635070, 474668996, 479681833, 484673506, 489643941, 494593064, 499520800, 504427078, 509311826,
  514174972, 519016444, 523836174, 528634092, 533410129, 538164216, 542896287, 547606274, 552294112, 556959734,
  561603076, 566224074, 570822664, 575398783, 579952369, 584483360, 588991695, 593477315, 597940158, 602380167,
  606797283, 611191448, 615562605, 619910698, 624235670, 628537468, 632816035, 637071320, 641303267, 645511825,
  649696942, 653858567, 657996649, 662111137, 666201984, 670269139, 674312555, 678332185, 682327981, 686299898,
  690247891, 694171913, 698071922, 701947873, 705799723, 709627430, 713430953, 717210251, 720965282, 724696007,
  728402387, 732084383, 735741958, 739375074, 742983694, 746567782, 750127303, 753662221, 757172503, 760658116,
  764119025, 767555199, 770966606, 774353214, 777714995, 781051916, 784363951, 787651069, 790913243, 794150446,
  797362652, 800549833, 803711966, 806849026, 809960988, 813047829, 816109526, 819146059, 822157404, 825143542,
  828104452, 831040116, 833950514, 836835628, 839695441, 842529936, 845339097, 848122909, 850881356, 853614425,
  856322103, 859004375, 861661230, 864292657, 866898645, 869479183, 872034262, 874563872, 877068006, 879546655,
  881999813, 884427474, 886829631, 889206279, 891557414, 893883032, 896183129, 898457703, 900706753, 902930276,
  905128271, 907300740, 909447681, 911569096, 913664987, 915735356, 917780206, 919799540, 921793362, 923761678,
  925704492, 927621810, 929513638, 931379984, 933220855, 935036259, 936826206, 938590703, 940329762, 942043392,
  943731605, 945394412, 947031825, 948643858, 950230522, 951791832, 953327802, 954838447, 956323783, 957783824,
  959218589, 960628093, 962012354, 963371390, 964705219, 966013861, 967297335, 968555661, 969788860, 970996952,
  972179960, 973337904, 974470808, 975578694, 976661586, 977719509, 978752485, 979760540, 980743700, 981701990,
  982635436, 983544065, 984427904, 985286981, 986121324, 986930960, 987715920, 988476232, 989211926, 989923032,
  990609580, 991271603, 991909130, 992522194, 993110828, 993675063, 994214932, 994730470, 995221709, 995688684,
  996131430, 996549980, 996944372, 997314640, 997660819, 997982948, 998281062, 998555201, 998805402, 999031706,
  999234153, 999412784, 999567642, 999698769, 999806210, 999890008, 999950208, 999986857, 1000000000, 999989685,
  999955960, 999898873, 999818474, 999714811, 999587936, 999437899, 999264752, 999068546, 998849336, 998607173,
  998342112, 998054207, 997743512, 997410084, 997053978, 996675250, 996273957, 995850156, 995403906, 994935263,
  994444287, 993931037, 993395573, 992837953, 992258239, 991656490, 991032769, 990387135, 989719652, 989030381,
  988319384, 987586724, 986832464, 986056668, 985259398, 984440720, 983600698, 982739395, 981856877, 980953208,
  980028455, 979082682, 978115956, 977128341, 976119906, 975090716, 974040837, 972970337, 971879283, 970767741,
  969635780, 968483468, 967310871, 966118057, 964905096, 963672054, 962419002, 961146006, 959853136, 958540460,
  957208048, 955855968, 954484289, 953093082, 951682414, 950252355, 948802976, 947334345, 945846532, 944339607,
  942813640, 941268700, 939704857, 938122181, 936520743, 934900611, 933261857, 931604550, 929928761, 928234559,
  926522014, 924791198, 923042179, 921275028, 919489815, 917686611, 915865485, 914026508, 912169749, 910295279,
  908403168, 906493485, 904566301, 902621686, 900659710, 898680442, 896683952, 894670310, 892639586, 890591849,
  888527170, 886445617, 884347259, 882232168, 880100410, 877952057, 875787177, 873605839, 871408112, 869194065,
  866963767, 864717287, 862454693, 860176053, 857881437, 855570967, 853244765, 850902951, 848545647, 846172972,
  843785042, 841381977, 838963892, 836530903, 834083124, 831620670, 829143652, 826652184, 824146376, 821626339,
  819092181, 816544013, 813981941, 811406072, 808816513, 806213369, 803596744, 800966742, 798323466, 795667018,
  792997500, 790315012, 787619653, 784911523, 782190720, 779457341, 776711483, 773953243, 771182715, 768399994,
  765605174, 762798347, 759979607, 757149044, 754306750, 751452815, 748587329, 745710380, 742822056, 739922446,
  737011635, 734089711, 731156758, 728212861, 725258105, 722292573, 719316348, 716329512, 713332147, 710324334,
  707306153, 704277684, 701239006, 698190198, 695131337, 692062501, 688983766, 685895210, 682796907, 679688932,
  676571359, 673444263, 670307717, 667161794, 664006565, 660842102, 657668476, 654485758, 651294018, 648093324,
  644883747, 641665354, 638438212, 635202391, 631957955, 628704971, 625443506, 622173624, 618895391, 615608869,
  612314124, 609011218, 605700214, 602381175, 599054162, 595719236, 592376459, 589025891, 585667591, 582301620,
  578928036, 575546898, 572158264, 568762191, 565358737, 561947959, 558529913, 555104654, 551672239, 548232722,
  544786159, 541332602, 537872106, 534404725, 530930511, 527449517, 523961795, 520467397, 516966374, 513458777,
  509944657, 506424064, 502897047, 499363657, 495823941, 492277950, 488725730, 485167330, 481602798, 478032180,
  474455524, 470872876, 467284282, 463689788, 460095294, 456500800, 452906306, 449311812, 445717318, 442122824,
  438528330, 434933836, 431339342, 427744848, 424150354, 420555860, 416961366, 413366872, 409772378, 406177884,
  402583390, 398988896, 395394402, 391799908, 388205414, 384610920, 381016426, 377421932, 373827438, 370232944,
  366638450, 363043956, 359449462, 355854968, 352260474, 348665980, 345071486, 341476992, 337882498, 334288004,
  330693510, 327099016, 323504522, 319910028, 316315534, 312721040, 309126546, 305532052, 301937558, 298343064,
  294748570, 291154076, 287559582, 283965088, 280370594, 276776100, 273181606, 269587112, 265992618, 262398124,
  258803630, 255209136, 251614642, 248020148, 244425654, 240831160, 237236666, 233642172, 230047678, 226453184,
  222858690, 219264195, 215669700, 212075205, 208480710, 204886215, 201291720, 197697225, 194102730, 190508235,
  186913740, 183319245, 179724750, 176130255, 172535760, 168941265, 165346770, 161752275, 158157780, 154563285,
  150968790, 147374295, 143779800, 140185305, 136590810, 132996315, 129401820, 125807325, 122212830, 118618335,
  115023840, 111429345, 107834850, 104240355, 100645860, 97051365, 93456870, 89862375, 86267880, 82673385,
  79078890, 75484395, 71889900, 68295405, 64700910, 61106415, 57511920, 53917425, 50322930, 46728435,
  43133940, 39539445, 35944950, 32350455, 28755960, 25161465, 21566970, 17972475, 14377980, 10783485,
  7188990, 3594495, 0]

private def u130 : List Nat :=
[0, 238657997, 476596500, 713815512, 950315035, 1186095070, 1421155618, 1655496681, 1889118260, 2122020358,
  2354202975, 2585666113, 2816409773, 3046433958, 3275738667, 3504323902, 3732189665, 3959335957, 4185762777, 4411470127,
  4636458008, 4860726421, 5084275364, 5307104839, 5529214846, 5750605385, 5971276456, 6191228057, 6410460188, 6628972849,
  6846766040, 7063839757, 7280194001, 7495828769, 7710744062, 7924939875, 8138416208, 8351173058, 8563210424, 8774528304,
  8985126694, 9195005592, 9404164995, 9612604902, 9820325308, 10027326211, 10233607608, 10439169495, 10644011871, 10848134731,
  11051538072, 11254221891, 11456186184, 11657430950, 11857956183, 12057761881, 12256848040, 12455214659, 12652861732, 12849789257,
  13045997231, 13241485651, 13436254515, 13630303818, 13823633559, 14016243735, 14208134344, 14399305384, 14589756852, 14779488746,
  14968501064, 15156793805, 15344366969, 15531220552, 15717354555, 15902768976, 16087463815, 16271439073, 16454694747, 16637230839,
  16819047349, 17000144278, 17180521627, 17360179396, 17539117587, 17717336202, 17894835243, 18071614712, 18247674613, 18423014947,
  18597635717, 18771536928, 18944718582, 19117180685, 19288923239, 19459946249, 19630249721, 19799833659, 19968698068, 20136842955,
  20304268324, 20470974182, 20636960535, 20802227390, 20966774755, 21130602634, 21293711035, 21456099966, 21617769434, 21778719447,
  21938950013, 22098461138, 22257252832, 22415325102, 22572677956, 22729311402, 22885225450, 23040420105, 23194895377, 23348651273,
  23501687801, 23654004970, 23805602787, 23956481258, 24106640391, 24256080193, 24404800671, 24552801831, 24700083679, 24846646221,
  24992489460, 25137613401, 25282018048, 25425703404, 25568669472, 25710916253, 25852443749, 25993251959, 26133340882, 26272710516,
  26411360857, 26549291902, 26686503645, 26822996079, 26958769194, 27093822980, 27228157426, 27361772518, 27494668241, 27626844578,
  27758301513, 27889039025, 28019057096, 28148355705, 28276934832, 28404794455, 28531934552, 28658355101, 28784056081, 28909037467,
  29033299238, 29156841372, 29279663846, 29401766638, 29523149727, 29643813092, 29763756713, 29882980568, 30001484638, 30119268906,
  30236333353, 30352677962, 30468302718, 30583207605, 30697392609, 30810857719, 30923602920, 31035628203, 31146933558, 31257518977,
  31367384453, 31476529980, 31584955554, 31692661172, 31799646832, 31905912535, 32011458279, 32116284069, 32220389908, 32323775802,
  32426441758, 32528387785, 32629613893, 32730120094, 32829906401, 32928972829, 33027319394, 33124946113, 33221853005, 33318040091,
  33413507393, 33508254934, 33602282738, 33695590832, 33788179242, 33880047997, 33971197126, 34061626660, 34151336632, 34240327072,
  34328598014, 34416149493, 34502981544, 34589094204, 34674487509, 34759161497, 34843116206, 34926351674, 35008867941, 35090665045,
  35171743027, 35252101926, 35331741782, 35410662636, 35488864526, 35566347493, 35643111576, 35719156814, 35794483245, 35869090907,
  35942979837, 36016150072, 36088601646, 36160334594, 36231348948, 36301644741, 36371222002, 36440080759, 36508221039, 36575642867,
  36642346265, 36708331253, 36773597849, 36838146067, 36901975920, 36965087417, 37027480565, 37089155365, 37150111817, 37210349916,
  37269869653, 37328671014, 37386753982, 37444118534, 37500764643, 37556692275, 37611901391, 37666391947, 37720163892, 37773217168,
  37825551710, 37877167445, 37928064294, 37978242169, 38027700972, 38076440598, 38124460930, 38171761842, 38218343197, 38264204846,
  38309346627, 38353768366, 38397469874, 38440450948, 38482711367, 38524250892, 38565069303, 38605166399, 38644541995, 38683195922,
  38721128028, 38758338176, 38794826250, 38830592145, 38865635770, 38899957049, 38933555920, 38966432334, 38998586256, 39030017664,
  39060726548, 39090712909, 39119976762, 39148518132, 39176337054, 39203433575, 39229807752, 39255459652, 39280389350, 39304596931,
  39328082489, 39350846127, 39372887953, 39394208086, 39414806650, 39434683777, 39453839605, 39472274279, 39489987950, 39506980773,
  39523252909, 39538804524, 39553635788, 39567746875, 39581137964, 39593809236, 39605760880, 39616993099, 39627506095, 39637300074,
  39646375241, 39654731802, 39662369963, 39669289930, 39675491909, 39680976109, 39685742738, 39689792002, 39693124104, 39695739245,
  39697637623, 39698819432, 39699284864, 39699034107, 39698067343, 39696384750, 39693986502, 39690872766, 39687043706, 39682499477,
  39677240229, 39671266108, 39664577253, 39657173796, 39649055859, 39640223555, 39630676988, 39620416254, 39609441437, 39597752612,
  39585349842, 39572233178, 39558402660, 39543858316, 39528600160, 39512628193, 39495942403, 39478542764, 39460429234, 39441601755,
  39422060252, 39401804634, 39380834792, 39359150599, 39336751910, 39313638558, 39289810357, 39265267100, 39240008558, 39214034480,
  39187344590, 39159938588, 39131816148, 39102976918, 39073420517, 39043146540, 39012154547, 38980444071, 38948014611, 38914865633,
  38880996568, 38846406810, 38811095715, 38775062597, 38738306730, 38700827342, 38662623617, 38623694688, 38584039640, 38543657501,
  38502547243, 38460707776, 38418137947, 38374836533, 38330802239, 38286033690, 38240529426, 38194287897, 38147307451, 38099586327,
  38051122643, 38001914384, 37951959379, 37901255284, 37849799544, 37797594283, 37744641668, 37690943747, 37636502406, 37581319579,
  37525397161, 37468737730, 37411342506, 37353213315, 37294351946, 37234760151, 37174439645, 37113392105, 37051619172, 36989122448,
  36925903452, 36861963713, 36797304720, 36731927927, 36665834748, 36599026560, 36531504654, 36463270331, 36394324853, 36324669444,
  36254305290, 36183233488, 36111455145, 36038971333, 35965783080, 35891891376, 35817297172, 35742001378, 35666004865, 35589308409,
  35511912800, 35433818786, 35355027076, 35275538335, 35195353187, 35114472889, 35032899213, 34950632525, 34867673260, 34784021695,
  34699678061, 34614642663, 34528915644, 34442497098, 34355387806, 34267587763, 34179096917, 34089915168, 34000042368, 33909478318,
  33818222772, 33726275563, 33633636340, 33540304699, 33446280184, 33351562424, 33256150852, 33160044846, 33063243871, 32965747190,
  32867554449, 32768664937, 32669077730, 32568791842, 32467806224, 32366119762, 32263731435, 32160639994, 32056844119, 31952342419,
  31847133430, 31741215787, 31634587874, 31527247996, 31419194376, 31310425418, 31200939318, 31090733778, 30979806832, 30868156325,
  30755779833, 30642675149, 30528839621, 30414270890, 30298966043, 30182922352, 30066136889, 29948606587, 29830328281, 29711298645,
  29591514180, 29470971271, 29349666148, 29227594881, 29104753389, 28981137372, 28856742534, 28731564185, 28605597426, 28478837140,
  28351277972, 28222914316, 28093740301, 27963749768, 27832936256, 27701292973, 27568812860, 27435488362, 27301311505, 27166273861,
  27030366500, 26893579943, 26755904101, 26617328204, 26477840757, 26337429341, 26196080550, 26053779833, 25910511293, 25766257445,
  25620998846, 25474713652, 25327376955, 25178959056, 25030065509, 24880704236, 24730861858, 24580519390, 24429684774, 24278355130,
  24126621153, 23974308542, 23821497583, 23668185265, 23514368534, 23360044295, 23205209411, 23049860700, 22893994935, 22737602942,
  22580687307, 22423244663, 22265271592, 22106764627, 21947720249, 21788128696, 21627992540, 21467308099, 21306071648, 21144279379,
  20981920969, 20818998979, 20655509444, 20491448308, 20326811463, 20161594734, 19995793878, 19829404577, 19662415519, 19494829176,
  19326641011, 19157846404, 18988440655, 18818418983, 18647864294, 18476844965, 18305179659, 18132877988, 17959919673, 17786299214,
  17612026398, 17437080137, 17261454636, 17085239015, 16908332079, 16730727648, 16552419446, 16373401036, 16193665862, 16013207245,
  15832035485, 15650126419, 15467472925, 15284067687, 15099921259, 14915007962, 14729320005, 14542868096, 14355625299, 14167640806,
  13978867758, 13789277900, 13598862226, 13407611458, 13215516099, 13022587261, 12828794031, 12634126129, 12438573013, 12242123804,
  12044789813, 11846537024, 11647353584, 11447227303, 11246179923, 11044182294, 10841169033, 10637180688, 10432190787, 10226162213,
  10019120829, 9811006473, 9601854569, 9391590721, 9180236131, 8967762007, 8754147525, 8539376778, 8323425491, 8106268187,
  7887885968, 7668255200, 7447351384, 7225150793, 7001621120, 6776758326, 6550507081, 6322835557, 6093710194, 5863095259,
  5630952557, 5397242308, 5161920958, 4924943081, 4686259338, 4445828283, 4203578052, 3959446846, 3713367637, 3465266904,
  3215063957, 2962670370, 2707987583, 2450910034, 2191306629, 1929036403, 1663937254, 1395819597, 1124460910, 849589533,
  570873687, 287892907, 0]

private def c170_out : List Nat :=
[0, 201147854, 401691931, 601632170, 800968512, 999700897, 1197829266, 1395353561, 1592273723, 1788589695,
  1984301419, 2179408839, 2373911898, 2567810540, 2761104711, 2953794357, 3145879423, 3337359857, 3528235606, 3718506619,
  3908172846, 4097234236, 4285690740, 4473542310, 4660788898, 4847430457, 5033466942, 5218898308, 5403724511, 5587945508,
  5771561257, 5954571716, 6136976846, 6318776607, 6499970960, 6680559869, 6860543297, 7039921209, 7218693570, 7396860347,
  7574421508, 7751377021, 7927726857, 8103470986, 8278609379, 8453142010, 8627068852, 8800389880, 8973105070, 9145214398,
  9316717843, 9487615383, 9657906998, 9827592669, 9996672377, 10165146106, 10333013839, 10500275561, 10666931258, 10832980916,
  10998424522, 11163262065, 11327493535, 11491118921, 11654138215, 11816551408, 11978358493, 12139559464, 12300154315, 12460143042,
  12619525641, 12778302108, 12936472441, 13094036639, 13250994701, 13407346626, 13563092415, 13718232069, 13872765589, 14026692978,
  14180014239, 14332729375, 14484838390, 14636341289, 14787238076, 14937528756, 15087213334, 15236291817, 15384764210, 15532630520,
  15679890753, 15826544916, 15972593016, 16118035060, 16262871054, 16407101005, 16550724920, 16693742806, 16836154670, 16977960518,
  17119160355, 17259754188, 17399742022, 17539123863, 17677899715, 17816069582, 17953633467, 18090591373, 18226943303, 18362689258,
  18497829238, 18632363243, 18766291272, 18899613322, 19032329390, 19164439471, 19295943559, 19426841647, 19557133726, 19686819786,
  19815899815, 19944373800, 20072241726, 20199503575, 20326159329, 20452208966, 20577652463, 20702489795, 20826720933, 20950345848,
  21073364506, 21195776871, 21317582905, 21438782566, 21559375810, 21679362589, 21798742851, 21917516541, 22035683600, 22153243966,
  22270197572, 22386544346, 22502284213, 22617417093, 22731942900, 22845861544, 22959172929, 23071876953, 23183973508, 23295462480,
  23406343748, 23516617184, 23626282651, 23735340006, 23843789097, 23951629761, 24058861845, 24165485206, 24271499712, 24376905243,
  24481701689, 24585888947, 24689466922, 24792435529, 24894794690, 24996544335, 25097684402, 25198214837, 25298135592, 25397446628,
  25496147911, 25594239417, 25691721126, 25788593027, 25884855113, 25980507385, 26075549850, 26169982520, 26263805414, 26357018557,
  26449621979, 26541615717, 26632999813, 26723774314, 26813939272, 26903494744, 26992440792, 27080777482, 27168504884, 27255623074,
  27342132131, 27428032137, 27513323180, 27598005351, 27682078744, 27765543457, 27848399591, 27930647251, 28012286546, 28093317586,
  28173740484, 28253555357, 28332762326, 28411361512, 28489353038, 28566737031, 28643513618, 28719682929, 28795245096, 28870200252,
  28944548532, 29018290071, 29091425007, 29163953479, 29235875625, 29307191586, 29377901503, 29448005517, 29517503770, 29586396405,
  29654683563, 29722365387, 29789442018, 29855913599, 29921780270, 29987042173, 30051699448, 30115752234, 30179200669, 30242044891,
  30304285036, 30365921238, 30426953631, 30487382345, 30547207510, 30606429254, 30665047705, 30723062994, 30780475251, 30837284601,
  30893491167, 30949095068, 31004096420, 31058495336, 31112291923, 31165486289, 31218078537, 31270068765, 31321457067, 31372243531,
  31422428242, 31472011278, 31520992713, 31569372615, 31617151047, 31664328065, 31710903720, 31756878057, 31802251114, 31847022923,
  31891193509, 31934762891, 31977731083, 32020098091, 32061863912, 32103028535, 32143591942, 32183554106, 32222914992, 32261674555,
  32299832741, 32337389487, 32374344720, 32410698358, 32446450307, 32481600464, 32516148714, 32550094934, 32583438986, 32616180721,
  32648319978, 32679856584, 32710790352, 32741121082, 32770848561, 32799972560, 32828492837, 32856409135, 32883721181, 32910428685,
  32936531342, 32962028829, 32986920806, 33011206914, 33034886775, 33057959992, 33080426147, 33102284802, 33123535497, 33144177750,
  33164211054, 33183634879, 33202448668, 33220651837, 33238243776, 33255223845, 33271591373, 33287345658, 33302485964, 33317011521,
  33330921520, 33344215115, 33356891416, 33368949490, 33380388357, 33391206987, 33401404295, 33410979139, 33419930314, 33428256545,
  33435956481, 33443028688, 33449471636, 33455283686, 33460463068, 33465011222, 33468929570, 33472219878, 33474884060, 33476923465,
  33478339424, 33479133222, 33479306153, 33478859490, 33477794490, 33476112391, 33473814385, 33470901673, 33467375436, 33463236838,
  33458487023, 33453127091, 33447158095, 33440581125, 33433397305, 33425607632, 33417213056, 33408214620, 33398613319, 33388410158,
  33377606264, 33366202546, 33354199865, 33341599094, 33328401142, 33314606842, 33300217008, 33285232435, 33269653897, 33253482151,
  33236717963, 33219362079, 33201415197, 33182877994, 33163751158, 33144035358, 33123731304, 33102839626, 33081360836, 33059295490,
  33036644125, 33013407808, 32989586574, 32965180930, 32940191362, 32914618336, 32888462297, 32861723668, 32834402852, 32806500229,
  32778016124, 32748950875, 32719304798, 32689078188, 32658271316, 32626884433, 32594917729, 32562371409, 32529245654, 32495540624,
  32461256454, 32426393219, 32390951007, 32354929882, 32318329885, 32281151032, 32243393315, 32205056700, 32166141128, 32126646474,
  32086572629, 32045919456, 32004686794, 31962874453, 31920482217, 31877510359, 31833959553, 31789829402, 31745119567, 31699829592,
  31653958993, 31607507344, 31560474098, 31512858678, 31464661034, 31415880522, 31366516463, 31316568148, 31266034832, 31214915736,
  31163210048, 31110917019, 31058035764, 31004565360, 30950504848, 30895853335, 30840609783, 30784773113, 30728342317, 30671316234,
  30613693999, 30555474475, 30496656368, 30437238336, 30377218992, 30316596901, 30255370701, 30193538856, 30131099780, 30068051833,
  30004393320, 29940122624, 29875237936, 29809737388, 29743619053, 29676881140, 29609521700, 29541538408, 29472929193, 29403691840,
  29333823929, 29263323204, 29192187071, 29120413158, 29047998669, 28974940950, 28901237193, 28826884483, 28751879828, 28676220112,
  28599902087, 28522922412, 28445277627, 28366964148, 28287978271, 28208316125, 28127973837, 28046947231, 27965231969, 27882823539,
  27799717246, 27715908197, 27631391293, 27546161210, 27460212385, 27373538999, 27286135022, 27197994035, 27109109293, 27019473695,
  26929079749, 26837919531, 26745984640, 26653266145, 26559754543, 26465439613, 26370310362, 26274354903, 26177560299, 26079912370,
  25981395409, 25881991830, 25781681633, 25680440752, 25578812070, 25476793847, 25374445922, 25271795541, 25168748282, 25065302343,
  24961451635, 24857198584, 24752541330, 24647477992, 24542006671, 24436121058, 24329823605, 24223112352, 24115985316, 24008440496,
  23900471347, 23792071238, 23683247213, 23574006398, 23464328181, 23354205705, 23243655516, 23132670723, 23021253864, 22909426630,
  22797153245, 22684426565, 22571249082, 22457628223, 22343551783, 22229017332, 22114022402, 21998564515, 21882641151, 21766254864,
  21649403106, 21532078123, 21414277259, 21296003102, 21177252963, 21058034763, 20938335119, 20818135045, 20697442479, 20576254538,
  20454661914, 20332490304, 20209819992, 20086647962, 19962971158, 19838786483, 19714090795, 19588880909, 19463153596, 19336899677,
  19210121737, 19082816403, 18954980256, 18826609824, 18697701584, 18568245771, 18438244953, 18307695445, 18176593518, 18044935360,
  17912710644, 17779921926, 17646565238, 17512636519, 17378131657, 17243046472, 17107376717, 16971118071, 16834259214, 16696802616,
  16558743732, 16420077940, 16280800534, 16140906727, 16000479420, 15859586986, 15718048080, 15575872310, 15433039390, 15289543814,
  15145395363, 15000572943, 14855070754, 14708977906, 14562193200, 14414710448, 14266523367, 14117625512, 13968010320, 13817671105,
  13666618158, 13514827307, 13362291423, 13209003181, 13054973127, 12900175572, 12744602716, 12588265257, 12431136248, 12273264872,
  12114604258, 11955126141, 11794821503, 11633681055, 11471695289, 11308875302, 11145190169, 10980629596, 10815183029, 10648839572,
  10481610522, 10313461849, 10144381681, 9974357813, 9803411969, 9631514980, 9458601445, 9284711892, 9109819828, 8933888116,
  8756942593, 8578923074, 8399864959, 8219693827, 8038430850, 7856047209, 7672522049, 7487839429, 7301975041, 7114903372,
  6926605486, 6737057708, 6546235495, 6354115077, 6160664093, 5965878454, 5769702772, 5572105157, 5373051985, 5172507450,
  4970433280, 4766789610, 4561532792, 4354617298, 4145993676, 3935620354, 3723425329, 3509346643, 3293317090, 3075262942,
  2855103275, 2632749387, 2408102391, 2181056336, 1951479651, 1719230773, 1484146832, 1246037220, 1004677983, 759795313,
  511053849, 258025963, 0]

private def c171_out : List Nat :=
[0, 198641331, 396685860, 594133555, 790984386, 987238323, 1182895336, 1377955395, 1572418470, 1766284532,
  1959553553, 2152225504, 2344300358, 2535778087, 2726658665, 2916942065, 3106628262, 3295717230, 3484208945, 3672103383,
  3859400521, 4046100336, 4232202807, 4417707911, 4602615629, 4786925940, 4970638825, 5153754266, 5336272245, 5518192745,
  5699515750, 5880241244, 6060369213, 6239899643, 6418832520, 6597167833, 6774905569, 6952045719, 7128588272, 7304533219,
  7479880552, 7654630263, 7828782346, 8002336795, 8175293605, 8347652771, 8519414290, 8690578160, 8861144378, 9031112944,
  9200483857, 9369257117, 9537432726, 9705010686, 9871990999, 10038373669, 10204158701, 10369346099, 10533935868, 10697928015,
  10861322547, 11024119472, 11186318798, 11347920533, 11508924688, 11669331272, 11829140297, 11988351773, 12146965713, 12304982129,
  12462401035, 12619222443, 12775446368, 12931072825, 13086101828, 13240533393, 13394367536, 13547604273, 13700243620, 13852285594,
  14003730212, 14154577491, 14304827449, 14454480103, 14603535471, 14751993570, 14899854419, 15047118035, 15193784436, 15339853640,
  15485325664, 15630200526, 15774478243, 15918158832, 16061242310, 16203728693, 16345617998, 16486910240, 16627605434, 16767703594,
  16907204735, 17046108870, 17184416012, 17322126172, 17459239362, 17595755592, 17731674871, 17866997208, 18001722610, 18135851083,
  18269382631, 18402317259, 18534654969, 18666395761, 18797539635, 18928086589, 19058036619, 19187389719, 19316145882, 19444305099,
  19571867358, 19698832646, 19825200948, 19950972245, 20076146517, 20200723742, 20324703894, 20448086944, 20570872862, 20693061614,
  20814653163, 20935647468, 21056044486, 21175844169, 21295046466, 21413651323, 21531658680, 21649068475, 21765880640, 21882095103,
  21997711787, 22112730611, 22227151487, 22340974322, 22454199018, 22566825470, 22678853567, 22790283191, 22901114217, 23011346512,
  23120979935, 23230014336, 23338449556, 23446285444, 23553521860, 23660158672, 23766195757, 23871633006, 23976470318, 24080707598,
  24184344761, 24287381729, 24389818431, 24491654804, 24592890793, 24693526348, 24793561429, 24892996000, 24991830033, 25090063507,
  25187696406, 25284728721, 25381160450, 25476991595, 25572222165, 25666852174, 25760881642, 25854310594, 25947139061, 26039367079,
  26130994690, 26222021941, 26312448882, 26402275569, 26491502061, 26580128423, 26668154723, 26755581032, 26842407427, 26928633986,
  27014260793, 27099287935, 27183715501, 27267543584, 27350772281, 27433401691, 27515431916, 27596863061, 27677695233, 27757928541,
  27837563100, 27916599024, 27995036429, 28072875434, 28150116158, 28226758722, 28302803250, 28378249866, 28453098696, 28527349867,
  28601003507, 28674059745, 28746518710, 28818380533, 28889645344, 28960313274, 29030384454, 29099859015, 29168737089, 29237018806,
  29304704298, 29371793694, 29438287124, 29504184717, 29569486601, 29634192903, 29698303749, 29761819263, 29824739569, 29887064789,
  29948795042, 30009930447, 30070471119, 30130417173, 30189768724, 30248525889, 30306688783, 30364257519, 30421232204, 30477612944,
  30533399840, 30588592991, 30643192489, 30697198428, 30750610895, 30803429975, 30855655746, 30907288282, 30958327651, 31008773918,
  31058627141, 31107887373, 31156554661, 31204629047, 31252110566, 31298999247, 31345295113, 31390998180, 31436108459, 31480625953,
  31524550660, 31567882570, 31610621664, 31652767917, 31694321294, 31735281753, 31775649243, 31815423704, 31854605066, 31893193250,
  31931188168, 31968589722, 32005397803, 32041612292, 32077233060, 32112259966, 32146692858, 32180531572, 32213775931, 32246425747,
  32278480818, 32309940928, 32340805850, 32371075340, 32400749141, 32429826981, 32458308572, 32486193610, 32513481775, 32540172731,
  32566266122, 32591761575, 32616658699, 32640957083, 32664656295, 32687755884, 32710255377, 32732154278, 32753452067, 32774148201,
  32794242111, 32813733201, 32832620849, 32850904402, 32868583179, 32885656466, 32902123516, 32917983548, 32933235744, 32947879246,
  32961913156, 32975336532, 32988148385, 33000347677, 33011933316, 33022904152, 33033258973, 33042996499, 33052115375, 33060614162,
  33068491327, 33075745229, 33082374098, 33088379331, 33093762307, 33098524388, 33102667276, 33106192823, 33109102319, 33111397034,
  33113078197, 33114147043, 33114604790, 33114452636, 33113691761, 33112323303, 33110348407, 33107768199, 33104583787, 33100796262,
  33096406669, 33091416009, 33085825318, 33079635667, 33072848001, 33065463219, 33057482312, 33048906225, 33039735911, 33029972446,
  33019616689, 33008669453, 32997131561, 32985003874, 32972287177, 32958982235, 32945089797, 32930610590, 32915545324, 32899894719,
  32883659475, 32866840245, 32849437660, 32831452364, 32812884982, 32793736180, 32774006543, 32753696541, 32732806687, 32711337476,
  32689289930, 32666664044, 32643460285, 32619679097, 32595320906, 32570386115, 32544875109, 32518788250, 32492125880, 32464888284,
  32437075762, 32408688592, 32379727031, 32350191313, 32320081650, 32289398197, 32258141122, 32226310571, 32193906667, 32160929510,
  32127379140, 32093255610, 32058558950, 32023289167, 31987446244, 31951030138, 31914040783, 31876478087, 31838341893, 31799632059,
  31760348418, 31720490776, 31680058914, 31639052584, 31597472027, 31555317880, 31512589717, 31469287170, 31425409756, 31380956961,
  31335928332, 31290323295, 31244141245, 31197382103, 31150045197, 31102129825, 31053635250, 31004560702, 30954905379, 30904668443,
  30853849121, 30802446503, 30750459644, 30697887561, 30644729338, 30590983914, 30536650189, 30481727133, 30426213562, 30370108589,
  30313411057, 30256119650, 30198233008, 30139749724, 30080668344, 30020987487, 29960705599, 29899821076, 29838332260, 29776237440,
  29713534982, 29650223061, 29586299793, 29521763235, 29456611582, 29390842869, 29324454759, 29257445167, 29189811865, 29121552421,
  29052664567, 28983145697, 28912993428, 28842204956, 28770777615, 28698708589, 28625994954, 28552633711, 28478621736, 28403955775,
  28328632481, 28252648389, 28175999910, 28098683338, 28020694799, 27942030417, 27862686016, 27782657257, 27701939631, 27620528444,
  27538418807, 27455605626, 27372083582, 27287847120, 27202890429, 27117207489, 27030791893, 26943636911, 26855735458, 26767080059,
  26677662811, 26587475337, 26496508732, 26404753522, 26312199520, 26218835770, 26124650428, 26029630605, 25933762178, 25837029504,
  25739415071, 25640898969, 25541457242, 25441629445, 25341413847, 25240808708, 25139873867, 25038636570, 24937002396, 24834969542,
  24732531919, 24629691952, 24526447782, 24422797529, 24318739292, 24214266764, 24109382396, 24004084227, 23898370276, 23792238541,
  23685682476, 23578695452, 23471284511, 23363456780, 23255191648, 23146482256, 23037345152, 22927773443, 22817769669, 22707355520,
  22596495220, 22485181624, 22373417225, 22261209450, 22148546095, 22035424729, 21921842883, 21807798080, 21693287800, 21578314598,
  21462875925, 21346964027, 21230576248, 21113715176, 20996378122, 20878573006, 20760286447, 20641499457, 20522219976, 20402445119,
  20282265580, 20161507055, 20040249827, 19918490882, 19796227163, 19673455573, 19550172970, 19426376169, 19302061940, 19177221106,
  19051856250, 18925964001, 18799540938, 18672583591, 18545088436, 18417045708, 18288457975, 18159321552, 18029632710, 17899387637,
  17768576006, 17637200373, 17505256769, 17372741135, 17239649358, 17105977258, 16971720587, 16836875025, 16701429253, 16565385739,
  16428739940, 16291487232, 16153622910, 16015142187, 15876127965, 15736648615, 15596522794, 15455760108, 15314340273, 15172257782,
  15029522416, 14886113081, 14742023977, 14597344214, 14451972592, 14305902925, 14159128928, 14011644157, 13863442049, 13714515919,
  13564876056, 13414498290, 13263375491, 13111500334, 12958883365, 12805498894, 12651339122, 12496414748, 12340698824, 12184240532,
  12026993003, 11868927970, 11710036417, 11550309054, 11389736372, 11228329469, 11066057421, 10902909933, 10738876450, 10573946078,
  10408130113, 10241394525, 10073727442, 9905116659, 9735583900, 9565099996, 9393599546, 9221123078, 9047644098, 8873125471,
  8697593032, 8520986598, 8343341568, 8164583520, 7984733628, 7803763071, 7621650996, 7438381461, 7253930158, 7068271573,
  6881386772, 6693252079, 6503842951, 6313135617, 6121097718, 5927725164, 5732962567, 5536778037, 5339137950, 5140006500,
  4939345415, 4737114830, 4533271097, 4327768688, 4120558151, 3911597914, 3700815974, 3488150373, 3273533904, 3056892841,
  2838146258, 2617205454, 2393971543, 2168338573, 1940174972, 1709339179, 1475668323, 1238971796, 999025644, 755556058,
  508227679, 256612878, 0]

private def c172_m0 : List Nat :=
[0, 196897157, 393202366, 588915614, 784036887, 978566172, 1172503456, 1365848727, 1558601972, 1750763179,
  1942332336, 2133309433, 2323694459, 2513487404, 2702688258, 2891297012, 3079313657, 3266738185, 3453570588, 3639810860,
  3825458993, 4010514982, 4194978822, 4378850508, 4562130036, 4744817402, 4926912603, 5108415638, 5289326505, 5469645203,
  5649371732, 5828506092, 6007048285, 6184998313, 6362356178, 6539121883, 6715295433, 6890876832, 7065866085, 7240263198,
  7414068178, 7587281033, 7759901770, 7931930399, 8103366928, 8274211368, 8444463730, 8614124025, 8783192265, 8951668463,
  9119552632, 9286844787, 9453544942, 9619653112, 9785169313, 9950093561, 10114425873, 10278166267, 10441314761, 10603871373,
  10765836123, 10927209030, 11087990114, 11248179396, 11407776897, 11566782638, 11725196642, 11883018930, 12040249526, 12196888453,
  12352935734, 12508391393, 12663255454, 12817527942, 12971208881, 13124298296, 13276796212, 13428702654, 13580017648, 13730741219,
  13880873392, 14030414192, 14179363645, 14327721776, 14475488610, 14622664173, 14769248489, 14915241582, 15060643477, 15205454199,
  15349673770, 15493302215, 15636339556, 15778785815, 15920641015, 16061905176, 16202578319, 16342660465, 16482151632, 16621051839,
  16759361104, 16897079443, 17034206871, 17170743404, 17306689055, 17442043837, 17576807760, 17710980835, 17844563070, 17977554472,
  18109955047, 18241764799, 18372983731, 18503611843, 18633649134, 18763095600, 18891951237, 19020216038, 19147889993, 19274973091,
  19401465318, 19527366657, 19652677090, 19777396595, 19901525147, 20025062719, 20148009281, 20270364799, 20392129236, 20513302552,
  20633884703, 20753875642, 20873275317, 20992083672, 21110300648, 21227926180, 21344960199, 21461402632, 21577253400, 21692512419,
  21807179599, 21921254844, 22034738053, 22147629118, 22259927924, 22371634349, 22482748264, 22593269530, 22703198001, 22812533521,
  22921275943, 23029425128, 23136980946, 23243943276, 23350312007, 23456087039, 23561268280, 23665855645, 23769849057, 23873248446,
  23976053749, 24078264911, 24179881884, 24280904625, 24381333100, 24481167279, 24580407140, 24679052667, 24777103850, 24874560684,
  24971423171, 25067691318, 25163365137, 25258444645, 25352929865, 25446820826, 25540117560, 25632820106, 25724928508, 25816442813,
  25907363074, 25997689347, 26087421692, 26176560174, 26265104861, 26353055825, 26440413141, 26527176888, 26613347149, 26698924009,
  26783907556, 26868297881, 26952095079, 27035299248, 27117910487, 27199928899, 27281354587, 27362187658, 27442428224, 27522076395,
  27601132284, 27679596005, 27757467674, 27834747408, 27911435326, 27987531548, 28063036195, 28137949390, 28212271254, 28286001912,
  28359141488, 28431690106, 28503647891, 28575014968, 28645791463, 28715977500, 28785573204, 28854578700, 28922994112, 28990819563,
  29058055176, 29124701073, 29190757374, 29256224200, 29321101669, 29385389898, 29449089003, 29512199098, 29574720295, 29636652704,
  29697996434, 29758751590, 29818918279, 29878496610, 29937486690, 29995888622, 30053702507, 30110928440, 30167566514, 30223616818,
  30279079437, 30333954455, 30388241951, 30441941999, 30495054670, 30547580027, 30599518131, 30650869036, 30701632791, 30751809440,
  30801399021, 30850401565, 30898817099, 30946645643, 30993887210, 31040541807, 31086609434, 31132090086, 31176983751, 31221290410,
  31265010035, 31308142590, 31350688032, 31392646309, 31434017360, 31474801116, 31514997498, 31554606418, 31593627778, 31632061471,
  31669907378, 31707165371, 31743835312, 31779917052, 31815410429, 31850315270, 31884631390, 31918358590, 31951496661, 31984045378,
  32016004505, 32047373790, 32078152968, 32108341758, 32137939863, 32166946973, 32195362759, 32223186876, 32250418962, 32277058636,
  32303105499, 32328559132, 32353419098, 32377684937, 32401356170, 32424432294, 32446912784, 32468797090, 32490084636, 32510774822,
  32530867019, 32550360570, 32569254787, 32587548953, 32605242317, 32622334093, 32638823459, 32654709554, 32669991477, 32684668284,
  32698738983, 32712202535, 32725057846, 32737303767, 32748939085, 32759962521, 32770372722, 32780168250, 32789347577, 32797909066,
  32805850953, 32813174605, 32819881372, 32825972586, 32831449560, 32836313950, 32840567558, 32844211628, 32847247386, 32849676015,
  32851498705, 32852716630, 32853330945, 32853342787, 32852753250, 32851563437, 32849774431, 32847387299, 32844403089, 32840822806,
  32836647409, 32831877894, 32826515292, 32820560508, 32814014402, 32806877925, 32799151983, 32790837491, 32781935485, 32772446786,
  32762372171, 32751712425, 32740468372, 32728640760, 32716230319, 32703237761, 32689663778, 32675509045, 32660774247, 32645460049,
  32629567070, 32613095907, 32596047170, 32578421450, 32560219380, 32541441512, 32522088284, 32502160178, 32481657657, 32460581706,
  32438932294, 32416709855, 32393914804, 32370547536, 32346608424, 32322097822, 32297016063, 32271363460, 32245140270, 32218346763,
  32190983189, 32163049776, 32134546731, 32105474239, 32075832428, 32045621438, 32014841389, 31983492377, 31951574477, 31919087701,
  31886032079, 31852407615, 31818214291, 31783452065, 31748120870, 31712220615, 31675751185, 31638712400, 31601104094, 31562926078,
  31524178134, 31484860021, 31444971470, 31404512695, 31363484308, 31321885861, 31279716967, 31236977121, 31193665790, 31149782500,
  31105326659, 31060297644, 31014695352, 30968519095, 30921768150, 30874441765, 30826539152, 30778059491, 30729001927, 30679365671,
  30629149797, 30578353343, 30526975311, 30475014769, 30422470642, 30369341814, 30315627240, 30261325724, 30206436362, 30150957982,
  30094889257, 30038228813, 29980975232, 29923127047, 29864682865, 29805641121, 29746000199, 29685758432, 29624914099, 29563465554,
  29501410964, 29438748436, 29375476019, 29311591897, 29247094098, 29181980279, 29116248347, 29049896067, 28982921002, 28915320878,
  28847093084, 28778235232, 28708744514, 28638618262, 28567853654, 28496447766, 28424397596, 28351700020, 28278351782, 28204349537,
  28129689819, 28054369042, 27978383502, 27901729327, 27824402645, 27746399285, 27667714914, 27588345028, 27508284943, 27427529777,
  27346074448, 27263913647, 27181041832, 27097453206, 27013141763, 26928101115, 26842324550, 26755805005, 26668535028, 26580506740,
  26491711794, 26402141314, 26311785862, 26220635288, 26128678679, 26035904239, 25942299131, 25847849292, 25752539147, 25656351264,
  25559265824, 25461258988, 25362867787, 25264090517, 25164925446, 25065370834, 24965486520, 24865299749, 24764716101, 24663733773,
  24562346676, 24460557236, 24358363593, 24255763866, 24152756155, 24049334153, 23945500311, 23841252669, 23736589244, 23631508035,
  23526002497, 23420065999, 23313705585, 23206928381, 23099713775, 22992054909, 22883968331, 22775447148, 22666493900, 22557130277,
  22447320503, 22337057434, 22226343561, 22115186313, 22003573484, 21891502644, 21778971324, 21665977047, 21552517294, 21438594618,
  21324206471, 21209345099, 21094007846, 20978197300, 20861910772, 20745156183, 20627920150, 20510183687, 20391954732, 20273230402,
  20154101389, 20034393390, 19914186688, 19793478269, 19672265076, 19550544012, 19428311935, 19305565660, 19182301957, 19058511649,
  18934197319, 18809355596, 18683983059, 18558076238, 18431631609, 18304639407, 18177102200, 18049016303, 17920377987, 17791183440,
  17661422335, 17531097228, 17400204150, 17268739042, 17136697791, 17004076217, 16870870073, 16737075038, 16602679792, 16467686804,
  16332091531, 16195889349, 16059075553, 15921645357, 15783681661, 15645252838, 15506177543, 15366465383, 15226096074, 15085064109,
  14943379269, 14801020460, 14657981882, 14514352645, 14370031550, 14225012409, 14079288939, 13932854695, 13785703114, 13637827510,
  13489238174, 13339910934, 13189838661, 13039014030, 12887447587, 12735113642, 12582004396, 12428130548, 12273465150, 12118057385,
  11961860382, 11804845876, 11647004849, 11488328012, 11328805857, 11168449481, 11007227959, 10845130997, 10682148041, 10518268195,
  10353502756, 10187817694, 10021201137, 9853640880, 9685158647, 9515725269, 9345275345, 9173849403, 9001420949, 8827952848,
  8653470935, 8477915027, 8301320523, 8123613001, 7944813635, 7764893604, 7583832055, 7401613046, 7218212269, 7033604211,
  6847769936, 6660685769, 6472327167, 6282670360, 6091682987, 5899360959, 5705648888, 5510514884, 5313925323, 5115844399,
  4916233840, 4715053781, 4512260574, 4307808691, 4101648680, 3893738969, 3684007555, 3472392480, 3258826537, 3043236000,
  2825539944, 2605649666, 2383466281, 2158883837, 1931770763, 1701985496, 1469365166, 1233719165, 994823539, 752404480,
  506126627, 255562352, 0]

private def c172_out : List Nat :=
[0, 196892181, 393192428, 588900727, 784017065, 978541428, 1172473804, 1365814180, 1558562544, 1750718884,
  1942283189, 2133255448, 2323635650, 2513423785, 2702619843, 2891223816, 3079235694, 3266655470, 3453483136, 3639718685,
  3825362111, 4010413407, 4194872569, 4378739592, 4562014472, 4744697205, 4926787789, 5108286222, 5289192502, 5469506629,
  5649228602, 5828358422, 6006896091, 6184841610, 6362194982, 6538956210, 6715125298, 6890702251, 7065687075, 7240079775,
  7413880358, 7587088832, 7759705205, 7931729486, 8103161684, 8274001809, 8444249872, 8613905885, 8782969860, 8951441809,
  9119321747, 9286609687, 9453305643, 9619409632, 9784921668, 9949841769, 10114169951, 10277906232, 10441050630, 10603603164,
  10765563853, 10926932716, 11087709774, 11247895047, 11407488556, 11566490323, 11724900370, 11882718720, 12039945395, 12196580418,
  12352623814, 12508075605, 12662935817, 12817204473, 12970881598, 13123967217, 13276461355, 13428364038, 13579675290, 13730395137,
  13880523605, 14030060718, 14179006502, 14327360983, 14475124185, 14622296134, 14768876855, 14914866372, 15060264709, 15205071891,
  15349287942, 15492912884, 15635946741, 15778389535, 15920241288, 16061502022, 16202171757, 16342250513, 16481738309, 16620635164,
  16758941095, 16896656120, 17033780253, 17170313510, 17306255904, 17441607448, 17576368152, 17710538027, 17844117081, 17977105322,
  18109502755, 18241309384, 18372525212, 18503150239, 18633184464, 18762627884, 18891480494, 19019742287, 19147413254, 19274493383,
  19400982661, 19526881071, 19652188593, 19776905207, 19901030888, 20024565608, 20147509338, 20269862043, 20391623687, 20512794230,
  20633373627, 20753361831, 20872758791, 20991564451, 21109778751, 21227401627, 21344433010, 21460872827, 21576720998, 21691977440,
  21806642063, 21920714771, 22034195463, 22147084031, 22259380359, 22371084326, 22482195802, 22592714650, 22702640722, 22811973863,
  22920713925, 23028860771, 23136414270, 23243374301, 23349740752, 23455513524, 23560692525, 23665277670, 23769268881, 23872666089,
  23975469232, 24077678254, 24179293106, 24280313746, 24380740140, 24480572258, 24579810078, 24678453584, 24776502766, 24873957619,
  24970818144, 25067084348, 25162756244, 25257833850, 25352317188, 25446206286, 25539501177, 25632201900, 25724308498, 25815821019,
  25906739516, 25997064044, 26086794664, 26175931441, 26264474443, 26352423741, 26439779411, 26526541532, 26612710186, 26698285459,
  26783267438, 26867656215, 26951451885, 27034654545, 27117264295, 27199281237, 27280705475, 27361537116, 27441776271, 27521423050,
  27600477566, 27678939934, 27756810269, 27834088688, 27910775311, 27986870257, 28062373648, 28137285605, 28211606251, 28285335710,
  28358474106, 28431021563, 28502978206, 28574344161, 28645119552, 28715304505, 28784899144, 28853903594, 28922317978, 28990142420,
  29057377043, 29124021969, 29190077318, 29255543211, 29320419766, 29384707100, 29448405328, 29511514565, 29574034923, 29635966511,
  29697309438, 29758063810, 29818229734, 29877807319, 29936796671, 29995197894, 30053011087, 30110236347, 30166873766, 30222923434,
  30278385435, 30333259853, 30387546767, 30441246252, 30494358377, 30546883207, 30598820802, 30650171216, 30700934498, 30751110692,
  30800699835, 30849701960, 30898117093, 30945945253, 30993186454, 31039840703, 31085908000, 31131388339, 31176281709, 31220588090,
  31264307455, 31307439768, 31349984985, 31391943054, 31433313915, 31474097498, 31514293724, 31553902505, 31592923744, 31631357332,
  31669203152, 31706461076, 31743130964, 31779212668, 31814706026, 31849610865, 31883927000, 31917654233, 31950792353, 31983341136,
  32015300346, 32046669731, 32077449025, 32107637947, 32137236202, 32166243478, 32194659446, 32222483762, 32249716063, 32276355969,
  32302403080, 32327856978, 32352717224, 32376983360, 32400654906, 32423731360, 32446212195, 32468096862, 32489384786, 32510075365,
  32530167971, 32549661947, 32568556605, 32586851228, 32604545065, 32621637329, 32638127199, 32654013814, 32669296273, 32683973631,
  32698044897, 32711509031, 32724364939, 32736611472, 32748247418, 32759271498, 32769682357, 32779478559, 32788658575, 32797220768,
  32805163374, 32812487760, 32819195276, 32825287254, 32830765007, 32835630190, 32839884606, 32843529498, 32846566093, 32848995573,
  32850819129, 32852037934, 32852653143, 32852665893, 32852077278, 32850888400, 32849100343, 32846714174, 32843730941, 32840151648,
  32835977255, 32831208757, 32825847185, 32819893444, 32813348394, 32806212987, 32798488127, 32790174730, 32781273832, 32771786254,
  32761712772, 32751054172, 32739811277, 32727984836, 32715575579, 32702584217, 32689011443, 32674857930, 32660124364, 32644811411,
  32628919688, 32612449794, 32595402338, 32577777910, 32559577144, 32540800592, 32521448691, 32501521924, 32481020752, 32459946163,
  32438298124, 32416077069, 32393283413, 32369917551, 32345979856, 32321470682, 32296390362, 32270739208, 32244517478, 32217725442,
  32190363350, 32162431430, 32133929888, 32104858910, 32075218622, 32045009166, 32014230661, 31982883204, 31950966868, 31918481667,
  31885427630, 31851804761, 31817613042, 31782852430, 31747522859, 31711624238, 31675156452, 31638119320, 31600512677, 31562336333,
  31523590071, 31484273649, 31444386798, 31403929733, 31362903065, 31321306347, 31279139190, 31236401090, 31193091515, 31149209990,
  31104755923, 31059728690, 31014128190, 30967953733, 30921204597, 30873880029, 30825979242, 30777501416, 30728445696, 30678811292,
  30628597278, 30577802693, 30526426538, 30474467881, 30421925647, 30368798721, 30315086057, 30260786459, 30205899023, 30150422577,
  30094355794, 30037697300, 29980445676, 29922599456, 29864157247, 29805117484, 29745478551, 29685238781, 29624396452, 29562949919,
  29500897348, 29438236847, 29374966463, 29311084383, 29246588632, 29181476869, 29115747000, 29049396790, 28982423802, 28914825762,
  28846600060, 28777744307, 28708255695, 28638131555, 28567369067, 28495965305, 28423917269, 28351221833, 28277875742, 28203875650,
  28129218093, 28053899483, 27977916116, 27901264121, 27823939626, 27745938459, 27667256287, 27587888607, 27507830734, 27427077787,
  27345624682, 27263466112, 27180596534, 27097010151, 27012700958, 26927662566, 26841888263, 26755370986, 26668103283, 26580077275,
  26491284614, 26401716426, 26311363271, 26220215001, 26128260702, 26035488577, 25941885790, 25847438277, 25752130464, 25655944918,
  25558861822, 25460857335, 25362468483, 25263693561, 25164530838, 25064978574, 24965096608, 24864912186, 24764330887, 24663350908,
  24561966160, 24460179068, 24357987773, 24255390395, 24152385033, 24048965380, 23945133887, 23840888594, 23736227518, 23631148658,
  23525645468, 23419711319, 23313353254, 23206578398, 23099366141, 22991709624, 22883625395, 22775106561, 22666155662, 22556794388,
  22446986963, 22336726243, 22226014719, 22114859820, 22003249340, 21891180849, 21778651878, 21665659950, 21552202545, 21438282218,
  21323896420, 21209037397, 21093702493, 20977894296, 20861610117, 20744857876, 20627624192, 20509890077, 20391663471, 20272941490,
  20153814826, 20034109176, 19913904823, 19793198753, 19671987909, 19550269194, 19428039466, 19305295540, 19182034186, 19058246227,
  18933934246, 18809094872, 18683724684, 18557820212, 18431377932, 18304388079, 18176853221, 18048769673, 17920133706, 17790941508,
  17661182752, 17530859994, 17399969265, 17268506506, 17136467604, 17003848379, 16870644584, 16736851897, 16602459000, 16467468361,
  16331875437, 16195675604, 16058864157, 15921436310, 15783474963, 15645048488, 15505975542, 15366265731, 15225898771, 15084869155,
  14943186664, 14800830204, 14657793975, 14514167087, 14369848340, 14224831548, 14079110426, 13932678531, 13785529298, 13637656043,
  13489069055, 13339744164, 13189674240, 13038851958, 12887287864, 12734956268, 12581849371, 12427977872, 12273314823, 12117909406,
  11961714752, 11804702594, 11646863916, 11488189428, 11328669621, 11168315593, 11007096420, 10845001807, 10682021199, 10518143702,
  10353380612, 10187697899, 10021083691, 9853525783, 9685045899, 9515614870, 9345167295, 9173743702, 9001317597, 8827851845,
  8653372281, 8477818722, 8301226567, 8123521394, 7944724377, 7764806695, 7583747495, 7401530835, 7218132407, 7033526698,
  6847694772, 6660612954, 6472256701, 6282602242, 6091617218, 5899297539, 5705587817, 5510456162, 5313868950, 5115790375,
  4916182165, 4715004455, 4512213597, 4307764063, 4101606401, 3893699039, 3683969974, 3472357248, 3258793654, 3043205466,
  2825511758, 2605623829, 2383442793, 2158862698, 1931751972, 1701969054, 1469351073, 1233707421, 994814144, 752397433,
  506121929, 255560003, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 662 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 532 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 106460862 107286140 1000000 tailC_130_1024 532 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 384398660174 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    384398660174 * 825278 ^ 120 ≤ 38 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 38 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 662, (runPrimalTours 662 130 1024 120 (gsInitList180 662)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 662) (b := 130) (epsP := 1024) (s_sub_b := 532) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 106460862) (bp := 107286140) (p := 825278) (q := 1000000)
    (D := 1000000000) (A := 384398660174) (B := 38) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 662 170 44000 9 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 492) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 662 171 44000 4 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 491) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 662 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 490) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 662 172 44000 1 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 490) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 662 172 44000 15 c171_out = c172_out := by
  have ha0 : runPrimalTours 662 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 662 172 44000 15 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 662 172 44000 t c171_out) (show (15 : Nat) = 14 + 1 from rfl)).trans
      ((runPrimalTours_add 662 172 44000 14 1 c171_out).trans
        ((congrArg (runPrimalTours 662 172 44000 1) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 662 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 662 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 196884331 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 662 W14_D_FIN W14_EPS_172 (runCone 662 w14OuterCone c172_out) = 196884331 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 196884331 D24 (3534053 * 3534053) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 662 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 662 662 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 662 662 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 662, (gsSchedUQ24_180 662 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 662 w14OuterStages = (runPrimalTours 662 172 W14_EPS_172 15 (runPrimalTours 662 171 W14_EPS_172 4 (runPrimalTours 662 170 W14_EPS_172 9 (runPrimalTours 662 130 W14_EPS_PRE 120 (gsInitList180 662))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 662 w14OuterStages = (runPrimalTours 662 172 44000 15 (runPrimalTours 662 171 44000 4 (runPrimalTours 662 170 44000 9 (runPrimalTours 662 130 1024 120 (gsInitList180 662))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 662, (runPrimalTours 662 170 44000 9 (runPrimalTours 662 130 1024 120 (gsInitList180 662))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 9 h_stage0_le r hr
  have h2 : ∀ r ≤ 662, (runPrimalTours 662 171 44000 4 (runPrimalTours 662 170 44000 9 (runPrimalTours 662 130 1024 120 (gsInitList180 662)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 15 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 662 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 662) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 662) (le_refl 662)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 662) (le_refl 662)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 196884331 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 662 W14_D_FIN W14_EPS_172
            (runCone 662 w14OuterCone (gsSchedUQ24_180 662 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 662 W14_D_FIN W14_EPS_172 (runCone 662 w14OuterCone c172_out) := hmono_n
      _ = 196884331 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((196884331 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((3534053 * 3534053 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
