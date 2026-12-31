import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 538` Hermite Multiplier (`gamma = 1195526 / 10000 = 119.552600`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 170x4 -> 171x4 -> 172x23` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `160516190` (`gamma_exact = 119.552457 <= 119.552600`).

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
def W14_GAMMA_NUM : Nat := 1195526
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 170 4 W14_EPS_172
  , .primal 171 4 W14_EPS_172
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
[0, 1356401856, 2707751936, 4054050240, 5395296768, 6731491520, 8062634496, 9388725696, 10709765120, 12025752768,
  13336688640, 14642572736, 15943405056, 17239185600, 18529914368, 19815591360, 21096216576, 22371790016, 23642311680, 24907781568,
  26168199680, 27423566016, 28673880576, 29919143360, 31159354368, 32394513600, 33624621056, 34849676736, 36069680640, 37284632768,
  38494533120, 39699381696, 40899178496, 42093923520, 43283616768, 44468258240, 45647847936, 46822385856, 47991872000, 49156306368,
  50315688960, 51470019776, 52619298816, 53763526080, 54902701568, 56036825280, 57165897216, 58289917376, 59408885760, 60522802368,
  61631667200, 62735480256, 63834241536, 64927951040, 66016608768, 67100214720, 68178768896, 69252271296, 70320721920, 71384120768,
  72442467840, 73495763136, 74544006656, 75587198400, 76625338368, 77658426560, 78686462976, 79709447616, 80727380480, 81740261568,
  82748090880, 83750868416, 84748594176, 85741268160, 86728890368, 87711460800, 88688979456, 89661446336, 90628861440, 91591224768,
  92548536320, 93500796096, 94448004096, 95390160320, 96327264768, 97259317440, 98186318336, 99108267456, 100025164800, 100937010368,
  101843804160, 102745546176, 103642236416, 104533874880, 105420461568, 106301996480, 107178479616, 108049910976, 108916290560, 109777618368,
  110633894400, 111485118656, 112331291136, 113172411840, 114008480768, 114839497920, 115665463296, 116486376896, 117302238720, 118113048768,
  118918807040, 119719513536, 120515168256, 121305771200, 122091322368, 122871821760, 123647269376, 124417665216, 125183009280, 125943301568,
  126698542080, 127448730816, 128193867776, 128933952960, 129668986368, 130398968000, 131123897856, 131843775936, 132558602240, 133268376768,
  133973099520, 134672770496, 135367389696, 136056957120, 136741472768, 137420936640, 138095348736, 138764709056, 139429017600, 140088274368,
  140742479360, 141391632576, 142035734016, 142674783680, 143308781568, 143937727680, 144561622016, 145180464576, 145794255360, 146402994368,
  147006681600, 147605317056, 148198900736, 148787432640, 149370912768, 149949341120, 150522717696, 151091042496, 151654315520, 152212536768,
  152765706240, 153313823936, 153856889856, 154394904000, 154927866368, 155455776960, 155978635776, 156496442816, 157009198080, 157516901568,
  158019553280, 158517153216, 159009701376, 159497197760, 159979642368, 160457035200, 160929376256, 161396665536, 161858903040, 162316088768,
  162768222720, 163215304896, 163657335296, 164094313920, 164526240768, 164953115840, 165374939136, 165791710656, 166203430400, 166610098368,
  167011714560, 167408278976, 167799791616, 168186252480, 168567661568, 168944018880, 169315324416, 169681578176, 170042780160, 170398930368,
  170750028800, 171096075456, 171437070336, 171773013440, 172103904768, 172429744320, 172750532096, 173066268096, 173376952320, 173682584768,
  173983165440, 174278694336, 174569171456, 174854596800, 175134970368, 175410292160, 175680562176, 175945780416, 176205946880, 176461061568,
  176711124480, 176956135616, 177196094976, 177431002560, 177660858368, 177885662400, 178105414656, 178320115136, 178529763840, 178734360768,
  178933905920, 179128399296, 179317840896, 179502230720, 179681568768, 179855855040, 180025089536, 180189272256, 180348403200, 180502482368,
  180651509760, 180795485376, 180934409216, 181068281280, 181197101568, 181320870080, 181439586816, 181553251776, 181661864960, 181765426368,
  181863936000, 181957393856, 182045799936, 182129154240, 182207456768, 182280707520, 182348906496, 182412053696, 182470149120, 182523192768,
  182571184640, 182614124736, 182652013056, 182684849600, 182712634368, 182735367360, 182753048576, 182765678016, 182773255680, 182775781568,
  182773255680, 182765678016, 182753048576, 182735367360, 182712634368, 182684849600, 182652013056, 182614124736, 182571184640, 182523192768,
  182470149120, 182412053696, 182348906496, 182280707520, 182207456768, 182129154240, 182045799936, 181957393856, 181863936000, 181765426368,
  181661864960, 181553251776, 181439586816, 181320870080, 181197101568, 181068281280, 180934409216, 180795485376, 180651509760, 180502482368,
  180348403200, 180189272256, 180025089536, 179855855040, 179681568768, 179502230720, 179317840896, 179128399296, 178933905920, 178734360768,
  178529763840, 178320115136, 178105414656, 177885662400, 177660858368, 177431002560, 177196094976, 176956135616, 176711124480, 176461061568,
  176205946880, 175945780416, 175680562176, 175410292160, 175134970368, 174854596800, 174569171456, 174278694336, 173983165440, 173682584768,
  173376952320, 173066268096, 172750532096, 172429744320, 172103904768, 171773013440, 171437070336, 171096075456, 170750028800, 170398930368,
  170042780160, 169681578176, 169315324416, 168944018880, 168567661568, 168186252480, 167799791616, 167408278976, 167011714560, 166610098368,
  166203430400, 165791710656, 165374939136, 164953115840, 164526240768, 164094313920, 163657335296, 163215304896, 162768222720, 162316088768,
  161858903040, 161396665536, 160929376256, 160457035200, 159979642368, 159497197760, 159009701376, 158517153216, 158019553280, 157516901568,
  157009198080, 156496442816, 155978635776, 155455776960, 154927866368, 154394904000, 153856889856, 153313823936, 152765706240, 152212536768,
  151654315520, 151091042496, 150522717696, 149949341120, 149370912768, 148787432640, 148198900736, 147605317056, 147006681600, 146402994368,
  145794255360, 145180464576, 144561622016, 143937727680, 143308781568, 142674783680, 142035734016, 141391632576, 140742479360, 140088274368,
  139429017600, 138764709056, 138095348736, 137420936640, 136741472768, 136056957120, 135367389696, 134672770496, 133973099520, 133268376768,
  132558602240, 131843775936, 131123897856, 130398968000, 129668986368, 128933952960, 128193867776, 127448730816, 126698542080, 125943301568,
  125183009280, 124417665216, 123647269376, 122871821760, 122091322368, 121305771200, 120515168256, 119719513536, 118918807040, 118113048768,
  117302238720, 116486376896, 115665463296, 114839497920, 114008480768, 113172411840, 112331291136, 111485118656, 110633894400, 109777618368,
  108916290560, 108049910976, 107178479616, 106301996480, 105420461568, 104533874880, 103642236416, 102745546176, 101843804160, 100937010368,
  100025164800, 99108267456, 98186318336, 97259317440, 96327264768, 95390160320, 94448004096, 93500796096, 92548536320, 91591224768,
  90628861440, 89661446336, 88688979456, 87711460800, 86728890368, 85741268160, 84748594176, 83750868416, 82748090880, 81740261568,
  80727380480, 79709447616, 78686462976, 77658426560, 76625338368, 75587198400, 74544006656, 73495763136, 72442467840, 71384120768,
  70320721920, 69252271296, 68178768896, 67100214720, 66016608768, 64927951040, 63834241536, 62735480256, 61631667200, 60522802368,
  59408885760, 58289917376, 57165897216, 56036825280, 54902701568, 53763526080, 52619298816, 51470019776, 50315688960, 49156306368,
  47991872000, 46822385856, 45647847936, 44468258240, 43283616768, 42093923520, 40899178496, 39699381696, 38494533120, 37284632768,
  36069680640, 34849676736, 33624621056, 32394513600, 31159354368, 29919143360, 28673880576, 27423566016, 26168199680, 24907781568,
  23642311680, 22371790016, 21096216576, 19815591360, 18529914368, 17239185600, 15943405056, 14642572736, 13336688640, 12025752768,
  10709765120, 9388725696, 8062634496, 6731491520, 5395296768, 4054050240, 2707751936, 1356401856, 0]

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
[0, 194247684, 387776044, 580585086, 772674815, 964045237, 1154696357, 1344628180, 1533840709, 1722333947,
  1910107897, 2097162560, 2283497937, 2469114028, 2654010832, 2838188347, 3021646570, 3204385497, 3386405121, 3567705436,
  3748286433, 3928148101, 4107290429, 4285713403, 4463417007, 4640401226, 4816666042, 4992211436, 5167037389, 5341143880,
  5514530889, 5687198394, 5859146373, 6030374804, 6200883665, 6370672933, 6539742586, 6708092601, 6875722957, 7042633631,
  7208824602, 7374295848, 7539047349, 7703079085, 7866391037, 8028983186, 8190855515, 8352008006, 8512440643, 8672153412,
  8831146298, 8989419288, 9146972371, 9303805535, 9459918772, 9615312073, 9769985431, 9923938840, 10077172296, 10229685795,
  10381479337, 10532552920, 10682906546, 10832540218, 10981453939, 11129647715, 11277121553, 11423875462, 11569909452, 11715223535,
  11859817724, 12003692033, 12146846479, 12289281079, 12430995853, 12571990821, 12712266004, 12851821427, 12990657113, 13128773089,
  13266169381, 13402846018, 13538803029, 13674040445, 13808558297, 13942356618, 14075435442, 14207794803, 14339434736, 14470355278,
  14600556465, 14730038335, 14858800925, 14986844275, 15114168423, 15240773409, 15366659273, 15491826054, 15616273792, 15740002527,
  15863012299, 15985303148, 16106875113, 16227728232, 16347862545, 16467278089, 16585974901, 16703953017, 16821212473, 16937753303,
  17053575539, 17168679213, 17283064355, 17396730994, 17509679156, 17621908865, 17733420144, 17844213013, 17954287490, 18063643590,
  18172281325, 18280200704, 18387401733, 18493884415, 18599648749, 18704694730, 18809022349, 18912631592, 19015522442, 19117694876,
  19219148866, 19319884380, 19419901378, 19519199816, 19617779642, 19715640799, 19812783222, 19909206839, 20004911570, 20099897327,
  20194164012, 20287711519, 20380539733, 20472648527, 20564037764, 20654707294, 20744656957, 20833886578, 20922395968, 21010184923,
  21097253223, 21183600630, 21269226923, 21354131900, 21438315377, 21521777186, 21604517173, 21686535203, 21767831159, 21848404936,
  21928256443, 22007385604, 22085792356, 22163476652, 22240438456, 22316677745, 22392194510, 22466988753, 22541060488, 22614409739,
  22687036543, 22758940946, 22830123005, 22900582787, 22970320367, 23039335830, 23107629270, 23175200789, 23242050497, 23308178512,
  23373584958, 23438269967, 23502233677, 23565476233, 23627997785, 23689798490, 23750878508, 23811238005, 23870877151, 23929796120,
  23987995091, 24045474244, 24102233770, 24158273870, 24213594748, 24268196609, 24322079658, 24375244101, 24427690144, 24479417993,
  24530427854, 24580719936, 24630294446, 24679151591, 24727291575, 24774714598, 24821420858, 24867410549, 24912683863, 24957240987,
  25001082105, 25044207394, 25086617028, 25128311175, 25169289996, 25209553649, 25249102283, 25287936044, 25326055071, 25363459495,
  25400149439, 25436125016, 25471386331, 25505933478, 25539766543, 25572885600, 25605290712, 25636981930, 25667959294, 25698222832,
  25727772558, 25756608473, 25784730565, 25812138808, 25838833160, 25864813562, 25890079941, 25914632205, 25938470245, 25961593934,
  25984003126, 26005697656, 26026677337, 26046941962, 26066491302, 26085325105, 26103443096, 26120844975, 26137530416, 26153499068,
  26168750550, 26183284454, 26197100343, 26210197748, 26222576170, 26234235074, 26245173891, 26255392015, 26264888801, 26273663565,
  26281715579, 26289044073, 26295648229, 26301527182, 26306680016, 26311105759, 26314803383, 26317771798, 26320009851, 26321516319,
  26322289907, 26322329240, 26321632858, 26320199211, 26318026647, 26315113405, 26311457604, 26307057226, 26301910103, 26296013890,
  26289366032, 26281968653, 26273823920, 26264933881, 26255300422, 26244925476, 26233810940, 26221959392, 26209372050, 26196050741,
  26181997254, 26167213341, 26151700717, 26135461059, 26118496007, 26100807164, 26082396050, 26063264193, 26043413083, 26022844172,
  26001558875, 25979558569, 25956844545, 25933418103, 25909280507, 25884432980, 25858876708, 25832612788, 25805642328, 25777966397,
  25749586025, 25720502203, 25690715880, 25660227968, 25629039337, 25597150763, 25564563036, 25531276905, 25497293077, 25462612218,
  25427234951, 25391162534, 25354396740, 25316937933, 25278786550, 25239942866, 25200407114, 25160179599, 25119260462, 25077649798,
  25035348387, 24992356225, 24948673260, 24904299393, 24859234474, 24813478306, 24767030642, 24719891314, 24672059972, 24623536213,
  24574319580, 24524409701, 24473806011, 24422507887, 24370514794, 24317825995, 24264441136, 24210359505, 24155580179, 24100102173,
  24043924437, 23987045857, 23929465412, 23871181853, 23812193860, 23752500042, 23692098935, 23630989174, 23569169143, 23506637146,
  23443391408, 23379430333, 23314752114, 23249354456, 23183235392, 23116392766, 23048824155, 22980527353, 22911499707, 22841738858,
  22771241893, 22700006084, 22628028502, 22555306082, 22481835658, 22407613904, 22332637321, 22256902294, 22180405053, 22103141668,
  22025108057, 21946299922, 21866712966, 21786342499, 21705183623, 21623231219, 21540479933, 21456924158, 21372558025, 21287375374,
  21201369743, 21114534341, 21026862110, 20938345494, 20848976519, 20758746756, 20667647277, 20575668601, 20482800641, 20389032627,
  20294353062, 20198749528, 20102208619, 20004715784, 19906255126, 19806809159, 19706358442, 19604881131, 19502352315, 19398742298,
  19294656632, 19190103241, 19085068744, 18979534158, 18873507424, 18766985661, 18660059565, 18552554836, 18444551759, 18336047322,
  18227038473, 18117522117, 18007495115, 17896954286, 17785896403, 17674312291, 17562204538, 17449569776, 17336404587, 17222705504,
  17108469008, 16993685336, 16878357061, 16762480502, 16646051933, 16529067546, 16411517019, 16293402911, 16174721258, 16055468004,
  15935639041, 15815230194, 15694237219, 15572655801, 15450474625, 15327696164, 15204315880, 15080329154, 14955731287, 14830517496,
  14704770688, 14578559242, 14451701818, 14324208029, 14196057596, 14067245019, 13937780085, 13807641706, 13676824088, 13545416348,
  13413317294, 13280520745, 13147020425, 13012809897, 12877882605, 12742231871, 12605867993, 12468766809, 12330921197, 12192323840,
  12052985294, 11912879879, 11771999804, 11630355778, 11487920863, 11344744252, 11200779086, 11055997109, 10910389316, 10763946430,
  10616658953, 10468537996, 10319552648, 10169692628, 10018947394, 9867306067, 9714779957, 9561335051, 9406959493, 9251641094,
  9095401596, 8938211848, 8780006468, 8620826005, 8460643985, 8299423294, 8137189791, 7973883316, 7809539294, 7644083328,
  7477536620, 7309870378, 7141063779, 6971100914, 6799957509, 6627608086, 6454033749, 6279210863, 6103114928, 5925722220,
  5747000428, 5566945516, 5385502153, 5202638510, 5018321029, 4832513976, 4645179156, 4456276789, 4265763321, 4073593325,
  3879717464, 3684094290, 3486651941, 3287328617, 3086057290, 2882764439, 2677369374, 2469783669, 2259908763, 2047639096,
  1832843573, 1615381230, 1395089963, 1171780187, 945229382, 715165887, 481257923, 243085024, 0]

private def eVec130 : List Nat :=
[0, 8460079, 16894215, 25302183, 33683760, 42038723, 50366851, 58667926, 66941731, 75188048,
  83406665, 91597368, 99759947, 107894192, 115999895, 124076851, 132124853, 140143701, 148133191, 156093125,
  164023304, 171923532, 179793613, 187633355, 195442565, 203221053, 210968631, 218685112, 226370312, 234024045,
  241646132, 249236391, 256794644, 264320714, 271814428, 279275610, 286704090, 294099697, 301462265, 308791625,
  316087615, 323350070, 330578831, 337773736, 344934630, 352061355, 359153759, 366211688, 373234992, 380223523,
  387177133, 394095677, 400979012, 407826996, 414639490, 421416354, 428157453, 434862653, 441531820, 448164823,
  454761533, 461321824, 467845568, 474332643, 480782925, 487196295, 493572635, 499911826, 506213754, 512478306,
  518705370, 524894837, 531046597, 537160545, 543236577, 549274589, 555274479, 561236150, 567159502, 573044440,
  578890870, 584698699, 590467836, 596198192, 601889679, 607542212, 613155706, 618730079, 624265251, 629761141,
  635217673, 640634771, 646012360, 651350368, 656648724, 661907359, 667126205, 672305195, 677444266, 682543354,
  687602399, 692621340, 697600119, 702538680, 707436967, 712294928, 717112510, 721889662, 726626337, 731322486,
  735978063, 740593025, 745167329, 749700932, 754193796, 758645881, 763057151, 767427570, 771757105, 776045722,
  780293390, 784500080, 788665763, 792790413, 796874003, 800916509, 804917909, 808878181, 812797305, 816675263,
  820512036, 824307609, 828061968, 831775098, 835446987, 839077625, 842667003, 846215111, 849721943, 853187493,
  856611756, 859994730, 863336413, 866636803, 869895901, 873113708, 876290228, 879425464, 882519422, 885572108,
  888583530, 891553695, 894482616, 897370305, 900216778, 903022053, 905786149, 908509088, 911190895, 913831596,
  916431218, 918989792, 921507351, 923983928, 926419558, 928814281, 931168136, 933481164, 935753408, 937984915,
  940175729, 942325900, 944435478, 946504515, 948533063, 950521179, 952468918, 954376338, 956243499, 958070462,
  959857289, 961604045, 963310793, 964977602, 966604538, 968191672, 969739073, 971246813, 972714966, 974143606,
  975532808, 976882649, 978193207, 979464560, 980696790, 981889976, 983044201, 984159548, 985236103, 986273949,
  987273173, 988233863, 989156107, 990039993, 990885612, 991693054, 992462412, 993193778, 993887245, 994542908,
  995160861, 995741201, 996284024, 996789427, 997257509, 997688368, 998082103, 998438815, 998758605, 999041573,
  999287822, 999497454, 999670573, 999807282, 999907687, 999971891, 1000000000, 999992120, 999948358, 999868821,
  999753615, 999602850, 999416633, 999195073, 998938279, 998646361, 998319429, 997957593, 997560965, 997129655,
  996663775, 996163436, 995628751, 995059832, 994456793, 993819745, 993148803, 992444080, 991705690, 990933747,
  990128365, 989289659, 988417745, 987512735, 986574747, 985603895, 984600295, 983564063, 982495314, 981394164,
  980260731, 979095129, 977897476, 976667888, 975406481, 974113373, 972788680, 971432519, 970045006, 968626260,
  967176397, 965695535, 964183790, 962641279, 961068120, 959464431, 957830328, 956165928, 954471349, 952746709,
  950992123, 949207824, 947394038, 945550994, 943678916, 941778027, 939848550, 937890703, 935904706, 933890774,
  931849123, 929779966, 927683515, 925559978, 923409566, 921232484, 919028938, 916799131, 914543265, 912261541,
  909954158, 907621312, 905263200, 902880017, 900471954, 898039204, 895581957, 893100400, 890594721, 888065105,
  885511737, 882934798, 880334472, 877710936, 875064371, 872394953, 869702857, 866988259, 864251331, 861492246,
  858711173, 855908281, 853083740, 850237714, 847370370, 844481871, 841572380, 838642059, 835691068, 832719565,
  829727709, 826715656, 823683562, 820631580, 817559864, 814468566, 811357835, 808227823, 805078676, 801910542,
  798723567, 795517896, 792293673, 789051041, 785790141, 782511114, 779214099, 775899234, 772566657, 769216504,
  765848911, 762464011, 759061937, 755642823, 752206798, 748753992, 745284536, 741798557, 738296182, 734777537,
  731242747, 727691937, 724125230, 720542747, 716944612, 713330943, 709701860, 706057483, 702397927, 698723312,
  695033751, 691329360, 687610254, 683876545, 680128345, 676365767, 672588921, 668797916, 664992862, 661173866,
  657341036, 653494478, 649634298, 645760600, 641873489, 637973068, 634059439, 630132703, 626192962, 622240316,
  618274863, 614296703, 610305933, 606302650, 602286951, 598258930, 594218683, 590166303, 586101885, 582025520,
  577937301, 573837318, 569725663, 565602425, 561467692, 557321555, 553164099, 548995413, 544815583, 540624694,
  536433805, 532242916, 528052027, 523861138, 519670249, 515479360, 511288471, 507097582, 502906693, 498715804,
  494524915, 490334026, 486143137, 481952248, 477761359, 473570470, 469379581, 465188692, 460997803, 456806914,
  452616025, 448425136, 444234247, 440043358, 435852469, 431661580, 427470691, 423279802, 419088913, 414898024,
  410707135, 406516246, 402325357, 398134468, 393943579, 389752690, 385561801, 381370912, 377180023, 372989134,
  368798245, 364607356, 360416467, 356225578, 352034689, 347843800, 343652911, 339462022, 335271133, 331080244,
  326889355, 322698466, 318507577, 314316688, 310125799, 305934910, 301744021, 297553132, 293362243, 289171354,
  284980465, 280789576, 276598687, 272407798, 268216909, 264026020, 259835131, 255644242, 251453353, 247262464,
  243071575, 238880686, 234689797, 230498908, 226308019, 222117130, 217926241, 213735352, 209544463, 205353574,
  201162685, 196971796, 192780907, 188590018, 184399129, 180208240, 176017351, 171826462, 167635573, 163444684,
  159253795, 155062906, 150872017, 146681128, 142490239, 138299350, 134108461, 129917572, 125726683, 121535794,
  117344905, 113154016, 108963127, 104772238, 100581349, 96390460, 92199571, 88008682, 83817793, 79626904,
  75436015, 71245126, 67054237, 62863348, 58672459, 54481570, 50290680, 46099790, 41908900, 37718010,
  33527120, 29336230, 25145340, 20954450, 16763560, 12572670, 8381780, 4190890, 0]

private def u130 : List Nat :=
[0, 194247685, 387776045, 580585087, 772674816, 964045238, 1154696358, 1344628182, 1533840711, 1722333949,
  1910107899, 2097162562, 2283497939, 2469114030, 2654010835, 2838188350, 3021646573, 3204385500, 3386405124, 3567705439,
  3748286436, 3928148105, 4107290433, 4285713407, 4463417011, 4640401230, 4816666046, 4992211440, 5167037394, 5341143885,
  5514530894, 5687198399, 5859146378, 6030374809, 6200883670, 6370672939, 6539742592, 6708092607, 6875722963, 7042633637,
  7208824608, 7374295854, 7539047355, 7703079092, 7866391044, 8028983193, 8190855522, 8352008013, 8512440650, 8672153419,
  8831146305, 8989419296, 9146972379, 9303805543, 9459918780, 9615312081, 9769985439, 9923938848, 10077172304, 10229685804,
  10381479346, 10532552929, 10682906555, 10832540227, 10981453948, 11129647724, 11277121562, 11423875471, 11569909462, 11715223545,
  11859817734, 12003692043, 12146846489, 12289281089, 12430995863, 12571990831, 12712266014, 12851821438, 12990657124, 13128773100,
  13266169392, 13402846029, 13538803040, 13674040456, 13808558308, 13942356629, 14075435454, 14207794815, 14339434748, 14470355290,
  14600556477, 14730038347, 14858800937, 14986844287, 15114168435, 15240773421, 15366659286, 15491826067, 15616273805, 15740002540,
  15863012312, 15985303161, 16106875126, 16227728245, 16347862558, 16467278102, 16585974914, 16703953030, 16821212487, 16937753317,
  17053575553, 17168679227, 17283064369, 17396731008, 17509679170, 17621908879, 17733420158, 17844213027, 17954287504, 18063643604,
  18172281340, 18280200719, 18387401748, 18493884430, 18599648764, 18704694745, 18809022364, 18912631607, 19015522457, 19117694891,
  19219148881, 19319884395, 19419901393, 19519199831, 19617779658, 19715640815, 19812783238, 19909206855, 20004911586, 20099897343,
  20194164028, 20287711535, 20380539749, 20472648543, 20564037780, 20654707310, 20744656973, 20833886594, 20922395984, 21010184939,
  21097253239, 21183600647, 21269226940, 21354131917, 21438315394, 21521777203, 21604517190, 21686535220, 21767831176, 21848404953,
  21928256460, 22007385621, 22085792373, 22163476669, 22240438473, 22316677762, 22392194527, 22466988770, 22541060505, 22614409756,
  22687036560, 22758940963, 22830123022, 22900582805, 22970320385, 23039335848, 23107629288, 23175200807, 23242050515, 23308178530,
  23373584976, 23438269985, 23502233695, 23565476251, 23627997803, 23689798508, 23750878526, 23811238023, 23870877169, 23929796138,
  23987995109, 24045474262, 24102233788, 24158273888, 24213594766, 24268196627, 24322079676, 24375244119, 24427690162, 24479418011,
  24530427872, 24580719954, 24630294464, 24679151609, 24727291593, 24774714616, 24821420876, 24867410567, 24912683881, 24957241005,
  25001082123, 25044207412, 25086617046, 25128311193, 25169290014, 25209553667, 25249102301, 25287936062, 25326055089, 25363459513,
  25400149457, 25436125034, 25471386349, 25505933496, 25539766561, 25572885618, 25605290730, 25636981948, 25667959312, 25698222850,
  25727772576, 25756608491, 25784730583, 25812138826, 25838833178, 25864813580, 25890079959, 25914632223, 25938470263, 25961593952,
  25984003144, 26005697674, 26026677355, 26046941980, 26066491320, 26085325123, 26103443114, 26120844993, 26137530434, 26153499086,
  26168750568, 26183284472, 26197100361, 26210197766, 26222576188, 26234235092, 26245173909, 26255392033, 26264888819, 26273663583,
  26281715597, 26289044091, 26295648247, 26301527200, 26306680034, 26311105777, 26314803401, 26317771816, 26320009869, 26321516337,
  26322289925, 26322329258, 26321632876, 26320199229, 26318026665, 26315113423, 26311457622, 26307057244, 26301910121, 26296013908,
  26289366050, 26281968671, 26273823938, 26264933899, 26255300439, 26244925493, 26233810957, 26221959409, 26209372067, 26196050758,
  26181997271, 26167213358, 26151700734, 26135461076, 26118496024, 26100807181, 26082396067, 26063264210, 26043413100, 26022844189,
  26001558892, 25979558586, 25956844562, 25933418120, 25909280524, 25884432997, 25858876725, 25832612805, 25805642345, 25777966413,
  25749586041, 25720502219, 25690715896, 25660227984, 25629039353, 25597150779, 25564563052, 25531276921, 25497293093, 25462612234,
  25427234967, 25391162550, 25354396756, 25316937949, 25278786566, 25239942882, 25200407130, 25160179615, 25119260478, 25077649813,
  25035348402, 24992356240, 24948673275, 24904299408, 24859234489, 24813478321, 24767030657, 24719891329, 24672059987, 24623536228,
  24574319595, 24524409716, 24473806026, 24422507902, 24370514809, 24317826010, 24264441151, 24210359519, 24155580193, 24100102187,
  24043924451, 23987045871, 23929465426, 23871181867, 23812193874, 23752500056, 23692098949, 23630989188, 23569169157, 23506637160,
  23443391422, 23379430347, 23314752128, 23249354469, 23183235405, 23116392779, 23048824168, 22980527366, 22911499720, 22841738871,
  22771241906, 22700006097, 22628028515, 22555306095, 22481835671, 22407613917, 22332637334, 22256902307, 22180405065, 22103141680,
  22025108069, 21946299934, 21866712978, 21786342511, 21705183635, 21623231231, 21540479945, 21456924170, 21372558037, 21287375386,
  21201369755, 21114534353, 21026862121, 20938345505, 20848976530, 20758746767, 20667647288, 20575668612, 20482800652, 20389032638,
  20294353073, 20198749539, 20102208630, 20004715795, 19906255137, 19806809170, 19706358452, 19604881141, 19502352325, 19398742308,
  19294656642, 19190103251, 19085068754, 18979534168, 18873507434, 18766985671, 18660059575, 18552554846, 18444551769, 18336047331,
  18227038482, 18117522126, 18007495124, 17896954295, 17785896412, 17674312300, 17562204547, 17449569785, 17336404596, 17222705513,
  17108469017, 16993685345, 16878357069, 16762480510, 16646051941, 16529067554, 16411517027, 16293402919, 16174721266, 16055468012,
  15935639049, 15815230202, 15694237227, 15572655809, 15450474633, 15327696172, 15204315887, 15080329161, 14955731294, 14830517503,
  14704770695, 14578559249, 14451701825, 14324208036, 14196057603, 14067245026, 13937780092, 13807641713, 13676824095, 13545416354,
  13413317300, 13280520751, 13147020431, 13012809903, 12877882611, 12742231877, 12605867999, 12468766815, 12330921203, 12192323846,
  12052985300, 11912879885, 11771999809, 11630355783, 11487920868, 11344744257, 11200779091, 11055997114, 10910389321, 10763946435,
  10616658958, 10468538001, 10319552653, 10169692633, 10018947399, 9867306071, 9714779961, 9561335055, 9406959497, 9251641098,
  9095401600, 8938211852, 8780006472, 8620826009, 8460643989, 8299423298, 8137189795, 7973883320, 7809539298, 7644083331,
  7477536623, 7309870381, 7141063782, 6971100917, 6799957512, 6627608089, 6454033752, 6279210866, 6103114931, 5925722223,
  5747000431, 5566945519, 5385502155, 5202638512, 5018321031, 4832513978, 4645179158, 4456276791, 4265763323, 4073593327,
  3879717466, 3684094292, 3486651943, 3287328619, 3086057292, 2882764440, 2677369375, 2469783670, 2259908764, 2047639097,
  1832843574, 1615381231, 1395089964, 1171780188, 945229383, 715165888, 481257924, 243085025, 0]

private def c170_out : List Nat :=
[0, 168138850, 335656596, 502553084, 668828157, 834481657, 999513424, 1163923297, 1327711113, 1490876708,
  1653419914, 1815340562, 1976638480, 2137313494, 2297365427, 2456794100, 2615599329, 2773780928, 2931338707, 3088272473,
  3244582029, 3400267172, 3555327697, 3709763393, 3863574045, 4016759430, 4169319322, 4321253488, 4472561688, 4623243674,
  4773299192, 4922727979, 5071529783, 5219704363, 5367251491, 5514170954, 5660462549, 5806126082, 5951161371, 6095568243,
  6239346534, 6382496091, 6525016770, 6666908436, 6808170963, 6948804235, 7088808143, 7228182587, 7366927476, 7505042726,
  7642528263, 7779384019, 7915609935, 8051205958, 8186172043, 8320508153, 8454214257, 8587290333, 8719736365, 8851552344,
  8982738267, 9113294137, 9243219963, 9372515761, 9501181552, 9629217362, 9756623223, 9883399172, 10009545251, 10135061508,
  10259947996, 10384204771, 10507831895, 10630829434, 10753197459, 10874936045, 10996045270, 11116525216, 11236375972, 11355597627,
  11474190275, 11592154012, 11709488937, 11826195153, 11942272765, 12057721882, 12172542614, 12286735074, 12400299377, 12513235641,
  12625543985, 12737224530, 12848277399, 12958702716, 13068500607, 13177671198, 13286214618, 13394130995, 13501420459, 13608083140,
  13714119169, 13819528676, 13924311793, 14028468651, 14131999382, 14234904116, 14337182983, 14438836113, 14539863636, 14640265679,
  14740042369, 14839193833, 14937720198, 15035621595, 15132898154, 15229550003, 15325577266, 15420980066, 15515758522, 15609912750,
  15703442864, 15796348977, 15888631198, 15980289633, 16071324383, 16161735545, 16251523213, 16340687475, 16429228415, 16517146112,
  16604440640, 16691112068, 16777160460, 16862585874, 16947388362, 17031567971, 17115124741, 17198058708, 17280369901, 17362058342,
  17443124047, 17523567023, 17603387269, 17682584779, 17761159536, 17839111516, 17916440685, 17993147001, 18069230413, 18144690861,
  18219528274, 18293742571, 18367333662, 18440301446, 18512645811, 18584366632, 18655463774, 18725937089, 18795786416, 18865011582,
  18933612401, 19001588672, 19068940180, 19135666697, 19201767977, 19267243761, 19332093773, 19396317719, 19459915289, 19522886155,
  19585229970, 19646946368, 19708034963, 19768495349, 19828327098, 19887529760, 19946102862, 20004045906, 20061358369, 20118039702,
  20174089329, 20229506643, 20284291009, 20338441760, 20391958196, 20444839582, 20497085146, 20548694076, 20599665521, 20649998583,
  20699692320, 20748745739, 20797157794, 20844927380, 20892053329, 20938534405, 20984369296, 21029556607, 21074094846, 21117982414,
  21161217581, 21203801903, 21245736917, 21287024503, 21327666690, 21367664940, 21407020696, 21445735356, 21483810325, 21521246988,
  21558046711, 21594210841, 21629740679, 21664637534, 21698902696, 21732537434, 21765542999, 21797920596, 21829671384, 21860796557,
  21891297343, 21921174842, 21950430107, 21979064282, 22007078464, 22034473759, 22061251393, 22087412375, 22112957666, 22137888236,
  22162205093, 22185909167, 22209001368, 22231482587, 22253353695, 22274615542, 22295268990, 22315314879, 22334753999, 22353587120,
  22371815023, 22389438468, 22406458257, 22422875110, 22438689629, 22453902460, 22468514229, 22482526091, 22495938169, 22508751058,
  22520965330, 22532581538, 22543600213, 22554021863, 22563846976, 22573076017, 22581709395, 22589747531, 22597190824, 22604039651,
  22610294366, 22615955300, 22621022724, 22625496925, 22629378164, 22632666679, 22635362686, 22637466336, 22638977797, 22639897211,
  22640224696, 22639960345, 22639104225, 22637656379, 22635616824, 22632985509, 22629762400, 22625947434, 22621540523, 22616541552,
  22610950377, 22604767343, 22597993196, 22590627611, 22582670320, 22574120938, 22564979050, 22555244301, 22544916214, 22533994280,
  22522478519, 22510368353, 22497663173, 22484362336, 22470465165, 22455970948, 22440878938, 22425188453, 22408898672, 22392008739,
  22374517758, 22356424901, 22337729194, 22318429623, 22298525242, 22278014952, 22256897951, 22235173165, 22212839361, 22189895259,
  22166339533, 22142170807, 22117387781, 22091988979, 22065972874, 22039337885, 22012082376, 21984204789, 21955703373, 21926576318,
  21896821754, 21866437948, 21835423007, 21803774663, 21771490902, 21738569564, 21705008283, 21670804861, 21635956757, 21600461654,
  21564316811, 21527519627, 21490067347, 21451957110, 21413185978, 21373750887, 21333648640, 21292875950, 21251429407, 21209305479,
  21166500514, 21123010691, 21078832188, 21033960879, 20988392475, 20942122515, 20895146353, 20847459145, 20799055841, 20749931165,
  20700079602, 20649495381, 20598172520, 20546104647, 20493285065, 20439706719, 20385362164, 20330243521, 20274342436, 20217650024,
  20160156827, 20101852669, 20042726602, 19982766784, 19921960321, 19860293078, 19797749393, 19734311722, 19669960109, 19604670531,
  19538993152, 19472926232, 19406529610, 19339830532, 19272734576, 19205239940, 19137340536, 19069038788, 19000332837, 18931220802,
  18861700784, 18791766474, 18721420324, 18650660374, 18579484641, 18507891124, 18435873278, 18363424473, 18290551751, 18217262239,
  18143535326, 18069364153, 17994765267, 17919731777, 17844266221, 17768390290, 17692068208, 17615292831, 17538066651, 17460397095,
  17382271958, 17303688810, 17224645183, 17145138599, 17065166538, 16984731554, 16903831099, 16822457419, 16740607858, 16658285004,
  16575486168, 16492219271, 16408470930, 16324222159, 16239480896, 16154244258, 16068602937, 15982382630, 15895663621, 15808442894,
  15720717394, 15632484022, 15543739637, 15454481054, 15364705044, 15274402428, 15183575791, 15092221761, 15000336917, 14907917788,
  14814960852, 14721456342, 14627406827, 14532808622, 14437657998, 14341951143, 14245677730, 14148840315, 14051434930, 13953457514,
  13854903955, 13755770074, 13656051622, 13555744279, 13454836725, 13353331430, 13251223850, 13148509361, 13045183258, 12941240754,
  12836764750, 12731823619, 12626236016, 12520011549, 12413129932, 12305585659, 12197388511, 12088517394, 11978966508, 11868824963,
  11757991560, 11646460111, 11534224333, 11421277781, 11307613892, 11193225980, 11078124336, 10962284788, 10845700207, 10728363268,
  10610284517, 10491438265, 10371816712, 10251430556, 10130252850, 10008332777, 9885623466, 9762096652, 9637743317, 9512554172,
  9386519709, 9259651025, 9131917196, 9003307927, 8873812663, 8743420509, 8612142762, 8479945392, 8346816527, 8212743962,
  8077749421, 7941803735, 7804841503, 7666903253, 7527962492, 7387982083, 7246987863, 7104919647, 6961812835, 6817593006,
  6672281332, 6525848994, 6378275137, 6229543820, 6079630735, 5928510369, 5776163786, 5622567311, 5467696401, 5311527286,
  5154027605, 4995193269, 4834968890, 4673322579, 4510220710, 4345627479, 4179504612, 4011812245, 3842506730, 3671542539,
  3498870220, 3324448202, 3148204480, 2970077097, 2789998847, 2607896003, 2423687639, 2237285054, 2048589361, 1857494609,
  1663869227, 1467571652, 1268439014, 1066280705, 860872771, 651941404, 439151243, 222074660, 0]

private def c171_out : List Nat :=
[0, 162091588, 323586052, 484483347, 644783427, 804486242, 963591739, 1122099862, 1280010552, 1437323747,
  1594039380, 1750157381, 1905677677, 2060600189, 2214924835, 2368651529, 2521780179, 2674310688, 2826242955, 2977576873,
  3128312330, 3278449206, 3427987377, 3576926710, 3725267067, 3873008301, 4020150257, 4166692772, 4312635674, 4457978799,
  4602721994, 4746865113, 4890408022, 5033350598, 5175692728, 5317434305, 5458575232, 5599115419, 5739054783, 5878393250,
  6017130753, 6155267232, 6292802634, 6429736913, 6566070030, 6701801954, 6836932658, 6971462123, 7105390336, 7238717289,
  7371442982, 7503567418, 7635090608, 7766012568, 7896333318, 8026052887, 8155171307, 8283688615, 8411604853, 8538920067,
  8665634309, 8791747635, 8917260104, 9042171780, 9166482731, 9290193028, 9413302746, 9535811964, 9657720765, 9779029234,
  9899737459, 10019845533, 10139353551, 10258261611, 10376569813, 10494278259, 10611387057, 10727896315, 10843806142, 10959116650,
  11073827952, 11187940164, 11301453403, 11414367787, 11526683437, 11638400474, 11749519019, 11860039196, 11969961129, 12079284943,
  12188010764, 12296138717, 12403668928, 12510601523, 12616936629, 12722674372, 12827814878, 12932358272, 13036304679, 13139654224,
  13242407030, 13344563221, 13446122918, 13547086241, 13647453310, 13747224242, 13846399154, 13944978160, 14042961372, 14140348901,
  14237140858, 14333337357, 14428938510, 14523944426, 14618355210, 14712170963, 14805391784, 14898017768, 14990049006, 15081485587,
  15172327597, 15262575116, 15352228221, 15441286984, 15529751470, 15617621741, 15704897852, 15791579855, 15877667794, 15963161709,
  16048061633, 16132367593, 16216079610, 16299197698, 16381721865, 16463652114, 16544988440, 16625730832, 16705879269, 16785433725,
  16864394163, 16942760539, 17020532801, 17097710888, 17174294729, 17250284243, 17325679341, 17400479924, 17474685882, 17548297094,
  17621313430, 17693734750, 17765560900, 17836791714, 17907427016, 17977466616, 18046910312, 18115757888, 18184009115, 18251663749,
  18318721533, 18385182194, 18451045444, 18516310978, 18580978477, 18645047603, 18708518001, 18771389298, 18833661101, 18895333000,
  18956404564, 19016875340, 19076744856, 19136012616, 19194678101, 19252740767, 19310200046, 19367055342, 19423306032, 19478951465,
  19533990958, 19588423799, 19642249242, 19695466506, 19748074773, 19800073186, 19851460847, 19902236814, 19952400100, 20001949666,
  20050884422, 20099203219, 20146904845, 20193988021, 20240451392, 20286293520, 20331512873, 20376107812, 20420076567, 20463420542,
  20506141122, 20548239676, 20589717912, 20630577690, 20670820305, 20710447036, 20749459116, 20787857787, 20825644273, 20862819779,
  20899385492, 20935342556, 20970692121, 21005435320, 21039573267, 21073107059, 21106037748, 21138366340, 21170093877, 21201221437,
  21231749970, 21261680382, 21291013669, 21319750781, 21347892679, 21375440443, 21402394938, 21428756983, 21454527407, 21479707076,
  21504296781, 21528297293, 21551709366, 21574533733, 21596771108, 21618422218, 21639487769, 21659968417, 21679864800, 21699177568,
  21717907349, 21736054816, 21753620559, 21770605053, 21787008817, 21802832350, 21818076679, 21832741805, 21846828199, 21860336311,
  21873266571, 21885619388, 21897395151, 21908594227, 21919216963, 21929263650, 21938734592, 21947630072, 21955950351, 21963695668,
  21970866240, 21977462227, 21983483801, 21988931113, 21993804290, 21998103437, 22001828598, 22004979832, 22007557173, 22009560632,
  22010990196, 22011845827, 22012127463, 22011835017, 22010968336, 22009527282, 22007511693, 22004921379, 22001756124, 21998015686,
  21993700308, 21988810633, 21983346239, 21977306762, 21970691723, 21963500612, 21955732980, 21947388257, 21938465842, 21928965660,
  21918887044, 21908229294, 21896991678, 21885173430, 21872773751, 21859791807, 21846226830, 21832077913, 21817344115, 21802024456,
  21786118024, 21769623762, 21752540574, 21734867433, 21716603159, 21697746869, 21678297409, 21658253467, 21637613686, 21616376662,
  21594540945, 21572105158, 21549067751, 21525427122, 21501181617, 21476329529, 21450869226, 21424798888, 21398116634, 21370820524,
  21342908756, 21314379368, 21285230027, 21255458652, 21225063017, 21194040692, 21162389414, 21130106581, 21097189812, 21063636305,
  21029443399, 20994608280, 20959128028, 20922999646, 20886220014, 20848785880, 20810693901, 20771940615, 20732522436, 20692435660,
  20651676417, 20610240834, 20568124737, 20525323790, 20481833487, 20437649137, 20392765854, 20347178546, 20300881898, 20253870357,
  20206138115, 20157679155, 20108487073, 20058555141, 20007876277, 19956443009, 19904247436, 19851281184, 19797535350, 19743000464,
  19687666341, 19631522028, 19574555683, 19516754420, 19458104117, 19398589135, 19338191965, 19276892698, 19214667382, 19152055996,
  19089056809, 19025668081, 18961949651, 18897928765, 18833511002, 18768694559, 18703473347, 18637849791, 18571822032, 18505388190,
  18438546364, 18371290247, 18303622290, 18235540532, 18167042992, 18098127668, 18028788014, 17959017401, 17888822871, 17818211551,
  17747162830, 17675669849, 17603749155, 17531393857, 17458606494, 17385408756, 17311764866, 17237667681, 17163119693, 17088128329,
  17012681384, 16936776429, 16860410994, 16783582602, 16706288733, 16628531942, 16550309680, 16471614193, 16392442825, 16312798163,
  16232677520, 16152088815, 16071018667, 15989448088, 15907385018, 15824826572, 15741863444, 15658321330, 15574280513, 15489737979,
  15404690671, 15319135491, 15233069299, 15146488909, 15059391091, 14971766668, 14883618223, 14794942385, 14705735733, 14615994797,
  14525716053, 14434889736, 14343518414, 14251598402, 14159125971, 14066097308, 13972502088, 13878342866, 13783615673, 13688316450,
  13592441084, 13495985395, 13398945135, 13301315984, 13203086623, 13104259520, 13004830132, 12904793835, 12804145924, 12702881612,
  12601083801, 12498820862, 12395911452, 12292365177, 12188161753, 12083295673, 11977776718, 11871583794, 11764711101, 11657247749,
  11549092538, 11440239282, 11330681696, 11220413336, 11109427639, 10997717920, 10885294468, 10772133113, 10658226725, 10543567979,
  10428167420, 10311999360, 10195055999, 10077348036, 9958848523, 9839606642, 9719575524, 9598726902, 9477051760, 9354540808,
  9231184537, 9106994045, 8981938408, 8856007331, 8729190259, 8601476298, 8472876744, 8343357567, 8212906895, 8081512523,
  7949196174, 7815928681, 7681644642, 7546384585, 7410122016, 7272819799, 7134503771, 6995113748, 6854685129, 6713143492,
  6570510011, 6426755865, 6281860201, 6135807077, 5988572185, 5840130011, 5690461621, 5539543339, 5387350622, 5233859699,
  5079038211, 4922882068, 4765335882, 4606367763, 4445944087, 4284029048, 4120584374, 3955570200, 3788942878, 3620656880,
  3450662754, 3278918928, 3105353398, 2929904208, 2752504150, 2573079498, 2391549326, 2207824933, 2021807433, 1833390874,
  1642443684, 1448824302, 1252369857, 1052889741, 850160000, 643906825, 433794857, 219396467, 0]

private def c172_m0 : List Nat :=
[0, 160517473, 320443998, 479779542, 638524067, 796677534, 954239898, 1111211112, 1267591125, 1423379881,
  1578577320, 1733183378, 1887197986, 2040621070, 2193452552, 2345692348, 2497340367, 2648396515, 2798860690, 2948732783,
  3098012680, 3246700259, 3394795390, 3542297935, 3689207748, 3835524673, 3981248562, 4126379278, 4270916690, 4414860677,
  4558211127, 4700967941, 4843131027, 4984700299, 5125675681, 5266057103, 5405844502, 5545037823, 5683637017, 5821642043,
  5959052865, 6095869454, 6232091788, 6367719851, 6502753632, 6637193127, 6771038337, 6904289269, 7036945935, 7169008353,
  7300476546, 7431350541, 7561630372, 7691316077, 7820407700, 7948905289, 8076808895, 8204118575, 8330834390, 8456956404,
  8582484685, 8707419305, 8831760339, 8955507865, 9078661966, 9201222728, 9323190238, 9444564588, 9565345873, 9685534189,
  9805129637, 9924132319, 10042542339, 10160359803, 10277584822, 10394217507, 10510257971, 10625706327, 10740562692, 10854827183,
  10968499918, 11081581018, 11194070603, 11305968796, 11417275719, 11527991495, 11638116249, 11747650105, 11856593188, 11964945623,
  12072707535, 12179879049, 12286460289, 12392451380, 12497852446, 12602663611, 12706884996, 12810516724, 12913558916, 13016011691,
  13117875168, 13219149464, 13319834694, 13419930972, 13519438410, 13618357119, 13716687206, 13814428777, 13911581939, 14008146801,
  14104123469, 14199512047, 14294312635, 14388525328, 14482150220, 14575187399, 14667636950, 14759498956, 14850773497, 14941460647,
  15031560475, 15121073046, 15209998420, 15298336651, 15386087788, 15473251875, 15559828950, 15645819044, 15731222183, 15816038387,
  15900267670, 15983910038, 16066965491, 16149434024, 16231315625, 16312610274, 16393317944, 16473438599, 16552972194, 16631918678,
  16710277991, 16788050063, 16865234814, 16941832157, 17017841993, 17093264215, 17168098705, 17242345335, 17316003966, 17389074448,
  17461556620, 17533450308, 17604755328, 17675471481, 17745598557, 17815136332, 17884084568, 17952443014, 18020211404, 18087389458,
  18153976879, 18219973356, 18285378560, 18350192146, 18414413752, 18478042997, 18541079482, 18603522788, 18665372476, 18726628088,
  18787289144, 18847355142, 18906825555, 18965699834, 19023977403, 19081657661, 19138739979, 19195223700, 19251108137, 19306392572,
  19361076253, 19415158395, 19468638176, 19521514735, 19573787170, 19625454536, 19676515843, 19726970050, 19776816064, 19826052736,
  19874678853, 19922693135, 19970094229, 20016880697, 20063051011, 20108603534, 20153536501, 20197851280, 20241549220, 20284631653,
  20327099892, 20368955592, 20410200555, 20450836025, 20490863227, 20530283344, 20569097567, 20607307069, 20644913004, 20681916509,
  20718318679, 20754120615, 20789323401, 20823928103, 20857935769, 20891347403, 20924163965, 20956386450, 20988015889, 21019053187,
  21049499204, 21079354890, 21108621151, 21137298902, 21165389179, 21192892803, 21219810549, 21246143203, 21271891589, 21297056455,
  21321638530, 21345638526, 21369057135, 21391895032, 21414152901, 21435831408, 21456931170, 21477452785, 21497396863, 21516763994,
  21535554811, 21553769866, 21571409597, 21588474485, 21604964993, 21620882107, 21636225794, 21650996489, 21665194607, 21678820541,
  21691874666, 21704357335, 21716268880, 21727609615, 21738379796, 21748579693, 21758209556, 21767269613, 21775760070, 21783681113,
  21791032868, 21797815477, 21804029058, 21809673708, 21814749501, 21819256450, 21823194583, 21826563906, 21829364399, 21831596020,
  21833258703, 21834352356, 21834876864, 21834832047, 21834217739, 21833033749, 21831279862, 21828955834, 21826061397, 21822596765,
  21818562549, 21813958302, 21808783636, 21803038046, 21796720999, 21789832022, 21782370521, 21774335873, 21765727976, 21756546140,
  21746789644, 21736457734, 21725549623, 21714064490, 21702001481, 21689359806, 21676138539, 21662336718, 21647953345, 21632987487,
  21617438069, 21601303977, 21584584164, 21567277433, 21549382881, 21530899336, 21511825470, 21492159910, 21471901237, 21451047984,
  21429598758, 21407551994, 21384906076, 21361659337, 21337810055, 21313356585, 21288297093, 21262629686, 21236352412, 21209463457,
  21181960847, 21153842239, 21125105541, 21095748517, 21065768730, 21035163906, 21003931435, 20972068927, 20939573575, 20906442710,
  20872673511, 20838263053, 20803208334, 20767506230, 20731153485, 20694146753, 20656482569, 20618157347, 20579167382, 20539508802,
  20499177736, 20458170011, 20416481295, 20374107084, 20331042693, 20287283242, 20242823646, 20197658598, 20151782555, 20105189720,
  20057874088, 20009829270, 19961048554, 19911524876, 19861250784, 19810218400, 19758419376, 19705844837, 19652485344, 19598330747,
  19543370133, 19487591705, 19430982627, 19373528836, 19315214757, 19256022957, 19195933618, 19134922899, 19073527816, 19011746663,
  18949577709, 18887019214, 18824131017, 18760940364, 18697352834, 18633366624, 18568975645, 18504182322, 18438984796, 18373381187,
  18307369594, 18240943710, 18174105986, 18106854461, 18039187154, 17971102063, 17902592642, 17833652262, 17764287965, 17694506878,
  17624288390, 17553625642, 17482535181, 17411010116, 17339052986, 17266685480, 17193871823, 17120604871, 17046887116, 16972725985,
  16898109273, 16823034550, 16747499348, 16671501189, 16595037553, 16518110995, 16440718965, 16362853710, 16284512574, 16205698145,
  16126407734, 16046649262, 15966409347, 15885669001, 15804436163, 15722707950, 15640575055, 15557863174, 15474652590, 15390940288,
  15306723213, 15221998266, 15136762306, 15051012148, 14964744563, 14877950372, 14790632160, 14702786555, 14614410136, 14525499433,
  14436050922, 14346054837, 14255513748, 14164423969, 14072781771, 13980583341, 13887818354, 13794489365, 13700592405, 13606123414,
  13511078280, 13415452824, 13319242797, 13222443879, 13125044751, 13027047881, 12928448726, 12829242662, 12729424984, 12628990905,
  12528023326, 12426590620, 12324511443, 12221795401, 12118422209, 12014386361, 11909697639, 11804334947, 11698292486, 11591659366,
  11484334388, 11376311364, 11267584011, 11158145884, 11047990420, 10937110934, 10825517715, 10713186593, 10600110437, 10486281923,
  10371711597, 10256373770, 10140260642, 10023382912, 9905713632, 9787301984, 9668101099, 9548082710, 9427237800, 9305557080,
  9183031042, 9059670783, 8935445379, 8810344535, 8684357696, 8557473968, 8429704647, 8301015703, 8171395264, 8040831124,
  7909345008, 7776907747, 7643453940, 7509024115, 7373591779, 7237119795, 7099634000, 6961074210, 6821475824, 6680764420,
  6538961172, 6396037259, 6251971828, 6106748936, 5960344276, 5812732335, 5663894177, 5513806127, 5362443643, 5209782953,
  5055791697, 4900465786, 4743749833, 4585611947, 4426018504, 4264933698, 4102319257, 3938135315, 3772338225, 3604882459,
  3435718566, 3264804973, 3092069676, 2917450719, 2740880894, 2562286475, 2381586536, 2198692376, 2013505108, 1825918782,
  1635801825, 1443012675, 1247388463, 1048738579, 846839071, 641416129, 432134393, 218566235, 0]

private def c172_out : List Nat :=
[0, 160516200, 320441457, 479775738, 638519006, 796671221, 954232339, 1111202312, 1267581089, 1423368615,
  1578564829, 1733169668, 1887183062, 2040604938, 2193435217, 2345673815, 2497320643, 2648375605, 2798838599, 2948709518,
  3097988246, 3246674662, 3394768636, 3542270030, 3689178697, 3835494482, 3981217237, 4126346824, 4270883113, 4414825983,
  4558175323, 4700931032, 4843093019, 4984661198, 5125635493, 5266015834, 5405802158, 5544994410, 5683592541, 5821596510,
  5959006281, 6095821825, 6232043120, 6367670150, 6502702904, 6637141378, 6770985573, 6904235497, 7036891162, 7168952585,
  7300419788, 7431292800, 7561571654, 7691256389, 7820347048, 7948843679, 8076746333, 8204055068, 8330769943, 8456891024,
  8582418378, 8707352077, 8831692196, 8955438814, 9078592014, 9201151880, 9323118501, 9444491969, 9565272377, 9685459823,
  9805054407, 9924056231, 10042465400, 10160282019, 10277506200, 10394138054, 10510177692, 10625625229, 10740480781, 10854744466,
  10968416401, 11081496707, 11193985505, 11305882917, 11417189066, 11527904074, 11638028066, 11747561167, 11856503501, 11964855194,
  12072616370, 12179787154, 12286367671, 12392358046, 12497758402, 12602568863, 12706789551, 12810420588, 12913462095, 13015914192,
  13117776997, 13219050627, 13319735198, 13419830824, 13519337616, 13618255685, 13716585139, 13814326083, 13911478624, 14008042872,
  14104018933, 14199406910, 14294206903, 14388419008, 14482043317, 14575079920, 14667528901, 14759390344, 14850664328, 14941350927,
  15031450211, 15120962245, 15209887088, 15298224794, 15385975412, 15473138986, 15559715554, 15645705148, 15731107794, 15815923511,
  15900152312, 15983794205, 16066849189, 16149317260, 16231198405, 16312492604, 16393199830, 16473320047, 16552853211, 16631799270,
  16710158164, 16787929823, 16865114168, 16941711110, 17017720552, 17093142386, 17167976494, 17242222748, 17315881009, 17388951128,
  17461432942, 17533326279, 17604630954, 17675346768, 17745473511, 17815010958, 17883958873, 17952317004, 18020085085, 18087262836,
  18153849960, 18219846146, 18285251065, 18350064372, 18414285705, 18477914683, 18540950907, 18603393958, 18665243397, 18726498766,
  18787159585, 18847225351, 18906695539, 18965569598, 19023846953, 19081527003, 19138609119, 19195092644, 19250976891, 19306261141,
  19360944643, 19415026612, 19468506225, 19521382622, 19573654901, 19625322117, 19676383279, 19726837347, 19776683228, 19825919772,
  19874545767, 19922559933, 19969960916, 20016747280, 20062917495, 20108469924, 20153402803, 20197717499, 20241415362, 20284497723,
  20326965896, 20368821535, 20410066443, 20450701863, 20490729021, 20530149099, 20568963289, 20607172762, 20644778674, 20681782161,
  20718184318, 20753986246, 20789189029, 20823793733, 20857801406, 20891213053, 20924029633, 20956252141, 20987881608, 21018918938,
  21049364992, 21079220720, 21108487028, 21137164831, 21165255164, 21192758849, 21219676661, 21246009385, 21271757846, 21296922791,
  21321504951, 21345505036, 21368923739, 21391761733, 21414019704, 21435698317, 21456798190, 21477319921, 21497264119, 21516631374,
  21535422320, 21553637508, 21571277376, 21588342406, 21604833060, 21620750324, 21636094166, 21650865020, 21665063300, 21678689401,
  21691743696, 21704226539, 21716138263, 21727479180, 21738249547, 21748449635, 21758079693, 21767139949, 21775630609, 21783551858,
  21790903823, 21797686646, 21803900445, 21809545317, 21814621335, 21819128513, 21823066879, 21826436438, 21829237172, 21831469037,
  21833131967, 21834225871, 21834750634, 21834706075, 21834092029, 21832908305, 21831154687, 21828830932, 21825936771, 21822472419,
  21818438486, 21813834526, 21808660150, 21802914853, 21796598102, 21789709424, 21782248226, 21774213884, 21765606296, 21756424773,
  21746668593, 21736337002, 21725429214, 21713944407, 21701881727, 21689240384, 21676019452, 21662217970, 21647834938, 21632869425,
  21617320355, 21601186613, 21584467153, 21567160779, 21549266586, 21530783404, 21511709904, 21492044713, 21471786411, 21450933532,
  21429484683, 21407438299, 21384792764, 21361546411, 21337697518, 21313244439, 21288185341, 21262518331, 21236241457, 21209352904,
  21181850699, 21153732499, 21124996211, 21095639600, 21065660229, 21035055823, 21003823773, 20971961689, 20939466763, 20906336326,
  20872567558, 20838157534, 20803103252, 20767401587, 20731049284, 20694042996, 20656379259, 20618054486, 20579064972, 20539406846,
  20499076236, 20458068970, 20416380715, 20374006968, 20330943043, 20287184060, 20242724935, 20197560360, 20151684792, 20105092435,
  20057777283, 20009732947, 19960952715, 19911429523, 19861155920, 19810124027, 19758325496, 19705751452, 19652392456, 19598238359,
  19543278247, 19487500323, 19430891751, 19373438468, 19315124899, 19255933611, 19195844786, 19134834584, 19073440017, 19011659381,
  18949490944, 18886932966, 18824045286, 18760855149, 18697268135, 18633282441, 18568891978, 18504099172, 18438902163, 18373299070,
  18307287993, 18240862625, 18174025417, 18106774409, 18039107618, 17971023043, 17902514139, 17833574275, 17764210495, 17694429925,
  17624211953, 17553549721, 17482459777, 17410935228, 17338978614, 17266611625, 17193798485, 17120532050, 17046814811, 16972654197,
  16898038002, 16822963796, 16747429110, 16671431467, 16594968348, 16518042306, 16440650793, 16362786055, 16284445436, 16205631524,
  16126341630, 16046583675, 15966344276, 15885604446, 15804372125, 15722644429, 15640512050, 15557800685, 15474590617, 15390878832,
  15306662273, 15221937843, 15136702400, 15050952759, 14964685690, 14877892016, 14790574320, 14702729231, 14614353328, 14525443141,
  14435995146, 14345999578, 14255459005, 14164369742, 14072728060, 13980530147, 13887765676, 13794437203, 13700540759, 13606072285,
  13511027668, 13415402728, 13319193218, 13222394816, 13124996204, 13026999850, 12928401211, 12829195663, 12729378501, 12628944939,
  12527977877, 12426545688, 12324467027, 12221751501, 12118378826, 12014343495, 11909655289, 11804293114, 11698251170, 11591618567,
  11484294106, 11376271599, 11267544762, 11158107152, 11047952204, 10937073234, 10825480531, 10713149925, 10600074286, 10486246289,
  10371676480, 10256339169, 10140226557, 10023349343, 9905680579, 9787269447, 9668069078, 9548051205, 9427206812, 9305526609,
  9183001088, 9059641346, 8935416458, 8810316130, 8684329807, 8557446595, 8429677790, 8300989362, 8171369439, 8040805816,
  7909320217, 7776883473, 7643430183, 7509000875, 7373569055, 7237097588, 7099612309, 6961053035, 6821455165, 6680744277,
  6538941545, 6396018148, 6251953233, 6106730858, 5960326715, 5812715291, 5663877650, 5513790117, 5362428149, 5209767976,
  5055777237, 4900451843, 4743736406, 4585599036, 4426006109, 4264921819, 4102307894, 3938124469, 3772327896, 3604872647,
  3435709270, 3264796193, 3092061413, 2917442972, 2740873663, 2562279760, 2381580337, 2198686693, 2013499942, 1825914132,
  1635797691, 1443009058, 1247385362, 1048735995, 846837003, 641414578, 432133359, 218565718, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 538 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 408 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 96243546 96989620 1000000 tailC_130_1024 408 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 265651647264 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    265651647264 * 746074 ^ 80 ≤ 18 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 18 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 538, (runPrimalTours 538 130 1024 80 (gsInitList180 538)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 538) (b := 130) (epsP := 1024) (s_sub_b := 408) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 96243546) (bp := 96989620) (p := 746074) (q := 1000000)
    (D := 1000000000) (A := 265651647264) (B := 18) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 538 170 44000 4 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 368) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 538 171 44000 4 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 367) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 538 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 366) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 538 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 366) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 538 172 44000 23 c171_out = c172_out := by
  have ha0 : runPrimalTours 538 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 538 172 44000 23 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 538 172 44000 t c171_out) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 538 172 44000 14 9 c171_out).trans
        ((congrArg (runPrimalTours 538 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 538 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 538 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 160516190 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 538 W14_D_FIN W14_EPS_172 (runCone 538 w14OuterCone c172_out) = 160516190 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 160516190 D24 (1195526 * 1195526) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 538 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 538 538 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 538 538 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 538, (gsSchedUQ24_180 538 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 538 w14OuterStages = (runPrimalTours 538 172 W14_EPS_172 23 (runPrimalTours 538 171 W14_EPS_172 4 (runPrimalTours 538 170 W14_EPS_172 4 (runPrimalTours 538 130 W14_EPS_PRE 80 (gsInitList180 538))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 538 w14OuterStages = (runPrimalTours 538 172 44000 23 (runPrimalTours 538 171 44000 4 (runPrimalTours 538 170 44000 4 (runPrimalTours 538 130 1024 80 (gsInitList180 538))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 538, (runPrimalTours 538 170 44000 4 (runPrimalTours 538 130 1024 80 (gsInitList180 538))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h_stage0_le r hr
  have h2 : ∀ r ≤ 538, (runPrimalTours 538 171 44000 4 (runPrimalTours 538 170 44000 4 (runPrimalTours 538 130 1024 80 (gsInitList180 538)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 538 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 538) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 538) (le_refl 538)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 538) (le_refl 538)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 160516190 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 538 W14_D_FIN W14_EPS_172
            (runCone 538 w14OuterCone (gsSchedUQ24_180 538 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 538 W14_D_FIN W14_EPS_172 (runCone 538 w14OuterCone c172_out) := hmono_n
      _ = 160516190 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((160516190 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1195526 * 1195526 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
