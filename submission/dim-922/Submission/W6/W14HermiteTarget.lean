import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 922` Hermite Multiplier (`gamma = 35470487 / 10000 = 3547.048700`)

Certifies the complete Wave-16 outer schedule (`130x250 -> 169x3 -> 170x15 -> 171x6 -> 172x2` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `274269603` (`gamma_exact = 3547.048505 <= 3547.048700`).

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
def W14_GAMMA_NUM : Nat := 35470487
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 250 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 15 W14_EPS_172
  , .primal 171 6 W14_EPS_172
  , .primal 172 2 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨685, 172, W14_EPS_172⟩
  , ⟨514, 172, W14_EPS_172⟩
  , ⟨343, 172, W14_EPS_172⟩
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
[0, 2326342848, 4647633920, 6963873216, 9275060736, 11581196480, 13882280448, 16178312640, 18469293056, 20755221696,
  23036098560, 25311923648, 27582696960, 29848418496, 32109088256, 34364706240, 36615272448, 38860786880, 41101249536, 43336660416,
  45567019520, 47792326848, 50012582400, 52227786176, 54437938176, 56643038400, 58843086848, 61038083520, 63228028416, 65412921536,
  67592762880, 69767552448, 71937290240, 74101976256, 76261610496, 78416192960, 80565723648, 82710202560, 84849629696, 86984005056,
  89113328640, 91237600448, 93356820480, 95470988736, 97580105216, 99684169920, 101783182848, 103877144000, 105966053376, 108049910976,
  110128716800, 112202470848, 114271173120, 116334823616, 118393422336, 120446969280, 122495464448, 124538907840, 126577299456, 128610639296,
  130638927360, 132662163648, 134680348160, 136693480896, 138701561856, 140704591040, 142702568448, 144695494080, 146683367936, 148666190016,
  150643960320, 152616678848, 154584345600, 156546960576, 158504523776, 160457035200, 162404494848, 164346902720, 166284258816, 168216563136,
  170143815680, 172066016448, 173983165440, 175895262656, 177802308096, 179704301760, 181601243648, 183493133760, 185379972096, 187261758656,
  189138493440, 191010176448, 192876807680, 194738387136, 196594914816, 198446390720, 200292814848, 202134187200, 203970507776, 205801776576,
  207627993600, 209449158848, 211265272320, 213076334016, 214882343936, 216683302080, 218479208448, 220270063040, 222055865856, 223836616896,
  225612316160, 227382963648, 229148559360, 230909103296, 232664595456, 234415035840, 236160424448, 237900761280, 239636046336, 241366279616,
  243091461120, 244811590848, 246526668800, 248236694976, 249941669376, 251641592000, 253336462848, 255026281920, 256711049216, 258390764736,
  260065428480, 261735040448, 263399600640, 265059109056, 266713565696, 268362970560, 270007323648, 271646624960, 273280874496, 274910072256,
  276534218240, 278153312448, 279767354880, 281376345536, 282980284416, 284579171520, 286173006848, 287761790400, 289345522176, 290924202176,
  292497830400, 294066406848, 295629931520, 297188404416, 298741825536, 300290194880, 301833512448, 303371778240, 304904992256, 306433154496,
  307956264960, 309474323648, 310987330560, 312495285696, 313998189056, 315496040640, 316988840448, 318476588480, 319959284736, 321436929216,
  322909521920, 324377062848, 325839552000, 327296989376, 328749374976, 330196708800, 331638990848, 333076221120, 334508399616, 335935526336,
  337357601280, 338774624448, 340186595840, 341593515456, 342995383296, 344392199360, 345783963648, 347170676160, 348552336896, 349928945856,
  351300503040, 352667008448, 354028462080, 355384863936, 356736214016, 358082512320, 359423758848, 360759953600, 362091096576, 363417187776,
  364738227200, 366054214848, 367365150720, 368671034816, 369971867136, 371267647680, 372558376448, 373844053440, 375124678656, 376400252096,
  377670773760, 378936243648, 380196661760, 381452028096, 382702342656, 383947605440, 385187816448, 386422975680, 387653083136, 388878138816,
  390098142720, 391313094848, 392522995200, 393727843776, 394927640576, 396122385600, 397312078848, 398496720320, 399676310016, 400850847936,
  402020334080, 403184768448, 404344151040, 405498481856, 406647760896, 407791988160, 408931163648, 410065287360, 411194359296, 412318379456,
  413437347840, 414551264448, 415660129280, 416763942336, 417862703616, 418956413120, 420045070848, 421128676800, 422207230976, 423280733376,
  424349184000, 425412582848, 426470929920, 427524225216, 428572468736, 429615660480, 430653800448, 431686888640, 432714925056, 433737909696,
  434755842560, 435768723648, 436776552960, 437779330496, 438777056256, 439769730240, 440757352448, 441739922880, 442717441536, 443689908416,
  444657323520, 445619686848, 446576998400, 447529258176, 448476466176, 449418622400, 450355726848, 451287779520, 452214780416, 453136729536,
  454053626880, 454965472448, 455872266240, 456774008256, 457670698496, 458562336960, 459448923648, 460330458560, 461206941696, 462078373056,
  462944752640, 463806080448, 464662356480, 465513580736, 466359753216, 467200873920, 468036942848, 468867960000, 469693925376, 470514838976,
  471330700800, 472141510848, 472947269120, 473747975616, 474543630336, 475334233280, 476119784448, 476900283840, 477675731456, 478446127296,
  479211471360, 479971763648, 480727004160, 481477192896, 482222329856, 482962415040, 483697448448, 484427430080, 485152359936, 485872238016,
  486587064320, 487296838848, 488001561600, 488701232576, 489395851776, 490085419200, 490769934848, 491449398720, 492123810816, 492793171136,
  493457479680, 494116736448, 494770941440, 495420094656, 496064196096, 496703245760, 497337243648, 497966189760, 498590084096, 499208926656,
  499822717440, 500431456448, 501035143680, 501633779136, 502227362816, 502815894720, 503399374848, 503977803200, 504551179776, 505119504576,
  505682777600, 506240998848, 506794168320, 507342286016, 507885351936, 508423366080, 508956328448, 509484239040, 510007097856, 510524904896,
  511037660160, 511545363648, 512048015360, 512545615296, 513038163456, 513525659840, 514008104448, 514485497280, 514957838336, 515425127616,
  515887365120, 516344550848, 516796684800, 517243766976, 517685797376, 518122776000, 518554702848, 518981577920, 519403401216, 519820172736,
  520231892480, 520638560448, 521040176640, 521436741056, 521828253696, 522214714560, 522596123648, 522972480960, 523343786496, 523710040256,
  524071242240, 524427392448, 524778490880, 525124537536, 525465532416, 525801475520, 526132366848, 526458206400, 526778994176, 527094730176,
  527405414400, 527711046848, 528011627520, 528307156416, 528597633536, 528883058880, 529163432448, 529438754240, 529709024256, 529974242496,
  530234408960, 530489523648, 530739586560, 530984597696, 531224557056, 531459464640, 531689320448, 531914124480, 532133876736, 532348577216,
  532558225920, 532762822848, 532962368000, 533156861376, 533346302976, 533530692800, 533710030848, 533884317120, 534053551616, 534217734336,
  534376865280, 534530944448, 534679971840, 534823947456, 534962871296, 535096743360, 535225563648, 535349332160, 535468048896, 535581713856,
  535690327040, 535793888448, 535892398080, 535985855936, 536074262016, 536157616320, 536235918848, 536309169600, 536377368576, 536440515776,
  536498611200, 536551654848, 536599646720, 536642586816, 536680475136, 536713311680, 536741096448, 536763829440, 536781510656, 536794140096,
  536801717760, 536804243648, 536801717760, 536794140096, 536781510656, 536763829440, 536741096448, 536713311680, 536680475136, 536642586816,
  536599646720, 536551654848, 536498611200, 536440515776, 536377368576, 536309169600, 536235918848, 536157616320, 536074262016, 535985855936,
  535892398080, 535793888448, 535690327040, 535581713856, 535468048896, 535349332160, 535225563648, 535096743360, 534962871296, 534823947456,
  534679971840, 534530944448, 534376865280, 534217734336, 534053551616, 533884317120, 533710030848, 533530692800, 533346302976, 533156861376,
  532962368000, 532762822848, 532558225920, 532348577216, 532133876736, 531914124480, 531689320448, 531459464640, 531224557056, 530984597696,
  530739586560, 530489523648, 530234408960, 529974242496, 529709024256, 529438754240, 529163432448, 528883058880, 528597633536, 528307156416,
  528011627520, 527711046848, 527405414400, 527094730176, 526778994176, 526458206400, 526132366848, 525801475520, 525465532416, 525124537536,
  524778490880, 524427392448, 524071242240, 523710040256, 523343786496, 522972480960, 522596123648, 522214714560, 521828253696, 521436741056,
  521040176640, 520638560448, 520231892480, 519820172736, 519403401216, 518981577920, 518554702848, 518122776000, 517685797376, 517243766976,
  516796684800, 516344550848, 515887365120, 515425127616, 514957838336, 514485497280, 514008104448, 513525659840, 513038163456, 512545615296,
  512048015360, 511545363648, 511037660160, 510524904896, 510007097856, 509484239040, 508956328448, 508423366080, 507885351936, 507342286016,
  506794168320, 506240998848, 505682777600, 505119504576, 504551179776, 503977803200, 503399374848, 502815894720, 502227362816, 501633779136,
  501035143680, 500431456448, 499822717440, 499208926656, 498590084096, 497966189760, 497337243648, 496703245760, 496064196096, 495420094656,
  494770941440, 494116736448, 493457479680, 492793171136, 492123810816, 491449398720, 490769934848, 490085419200, 489395851776, 488701232576,
  488001561600, 487296838848, 486587064320, 485872238016, 485152359936, 484427430080, 483697448448, 482962415040, 482222329856, 481477192896,
  480727004160, 479971763648, 479211471360, 478446127296, 477675731456, 476900283840, 476119784448, 475334233280, 474543630336, 473747975616,
  472947269120, 472141510848, 471330700800, 470514838976, 469693925376, 468867960000, 468036942848, 467200873920, 466359753216, 465513580736,
  464662356480, 463806080448, 462944752640, 462078373056, 461206941696, 460330458560, 459448923648, 458562336960, 457670698496, 456774008256,
  455872266240, 454965472448, 454053626880, 453136729536, 452214780416, 451287779520, 450355726848, 449418622400, 448476466176, 447529258176,
  446576998400, 445619686848, 444657323520, 443689908416, 442717441536, 441739922880, 440757352448, 439769730240, 438777056256, 437779330496,
  436776552960, 435768723648, 434755842560, 433737909696, 432714925056, 431686888640, 430653800448, 429615660480, 428572468736, 427524225216,
  426470929920, 425412582848, 424349184000, 423280733376, 422207230976, 421128676800, 420045070848, 418956413120, 417862703616, 416763942336,
  415660129280, 414551264448, 413437347840, 412318379456, 411194359296, 410065287360, 408931163648, 407791988160, 406647760896, 405498481856,
  404344151040, 403184768448, 402020334080, 400850847936, 399676310016, 398496720320, 397312078848, 396122385600, 394927640576, 393727843776,
  392522995200, 391313094848, 390098142720, 388878138816, 387653083136, 386422975680, 385187816448, 383947605440, 382702342656, 381452028096,
  380196661760, 378936243648, 377670773760, 376400252096, 375124678656, 373844053440, 372558376448, 371267647680, 369971867136, 368671034816,
  367365150720, 366054214848, 364738227200, 363417187776, 362091096576, 360759953600, 359423758848, 358082512320, 356736214016, 355384863936,
  354028462080, 352667008448, 351300503040, 349928945856, 348552336896, 347170676160, 345783963648, 344392199360, 342995383296, 341593515456,
  340186595840, 338774624448, 337357601280, 335935526336, 334508399616, 333076221120, 331638990848, 330196708800, 328749374976, 327296989376,
  325839552000, 324377062848, 322909521920, 321436929216, 319959284736, 318476588480, 316988840448, 315496040640, 313998189056, 312495285696,
  310987330560, 309474323648, 307956264960, 306433154496, 304904992256, 303371778240, 301833512448, 300290194880, 298741825536, 297188404416,
  295629931520, 294066406848, 292497830400, 290924202176, 289345522176, 287761790400, 286173006848, 284579171520, 282980284416, 281376345536,
  279767354880, 278153312448, 276534218240, 274910072256, 273280874496, 271646624960, 270007323648, 268362970560, 266713565696, 265059109056,
  263399600640, 261735040448, 260065428480, 258390764736, 256711049216, 255026281920, 253336462848, 251641592000, 249941669376, 248236694976,
  246526668800, 244811590848, 243091461120, 241366279616, 239636046336, 237900761280, 236160424448, 234415035840, 232664595456, 230909103296,
  229148559360, 227382963648, 225612316160, 223836616896, 222055865856, 220270063040, 218479208448, 216683302080, 214882343936, 213076334016,
  211265272320, 209449158848, 207627993600, 205801776576, 203970507776, 202134187200, 200292814848, 198446390720, 196594914816, 194738387136,
  192876807680, 191010176448, 189138493440, 187261758656, 185379972096, 183493133760, 181601243648, 179704301760, 177802308096, 175895262656,
  173983165440, 172066016448, 170143815680, 168216563136, 166284258816, 164346902720, 162404494848, 160457035200, 158504523776, 156546960576,
  154584345600, 152616678848, 150643960320, 148666190016, 146683367936, 144695494080, 142702568448, 140704591040, 138701561856, 136693480896,
  134680348160, 132662163648, 130638927360, 128610639296, 126577299456, 124538907840, 122495464448, 120446969280, 118393422336, 116334823616,
  114271173120, 112202470848, 110128716800, 108049910976, 105966053376, 103877144000, 101783182848, 99684169920, 97580105216, 95470988736,
  93356820480, 91237600448, 89113328640, 86984005056, 84849629696, 82710202560, 80565723648, 78416192960, 76261610496, 74101976256,
  71937290240, 69767552448, 67592762880, 65412921536, 63228028416, 61038083520, 58843086848, 56643038400, 54437938176, 52227786176,
  50012582400, 47792326848, 45567019520, 43336660416, 41101249536, 38860786880, 36615272448, 34364706240, 32109088256, 29848418496,
  27582696960, 25311923648, 23036098560, 20755221696, 18469293056, 16178312640, 13882280448, 11581196480, 9275060736, 6963873216,
  4647633920, 2326342848, 0]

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
[0, 331950918, 663182330, 993694237, 1323486638, 1652559534, 1980912924, 2308546809, 2635461188, 2961656062,
  3287131430, 3611887293, 3935923650, 4259240502, 4581837848, 4903715689, 5224874024, 5545312854, 5865032178, 6184031997,
  6502312311, 6819873119, 7136714422, 7452836219, 7768238511, 8082921298, 8396884579, 8710128355, 9022652626, 9334457391,
  9645542651, 9955908406, 10265554656, 10574481401, 10882688641, 11190176376, 11496944606, 11802993331, 12108322551, 12412932266,
  12716822476, 13019993181, 13322444381, 13624176077, 13925188268, 14225480954, 14525054136, 14823907813, 15122041986, 15419456654,
  15716151818, 16012127478, 16307383633, 16601920284, 16895737431, 17188835073, 17481213211, 17772871845, 18063810975, 18354030601,
  18643530723, 18932311341, 19220372454, 19507714063, 19794336168, 20080238769, 20365421866, 20649885459, 20933629548, 21216654133,
  21498959214, 21780544791, 22061410864, 22341557432, 22620984496, 22899692056, 23177680112, 23454948663, 23731497710, 24007327253,
  24282437291, 24556827825, 24830498854, 25103450378, 25375682398, 25647194913, 25917987923, 26188061428, 26457415428, 26726049923,
  26993964913, 27261160397, 27527636376, 27793392849, 28058429817, 28322747279, 28586345235, 28849223686, 29111382631, 29372822070,
  29633542002, 29893542428, 30152823348, 30411384761, 30669226668, 30926349068, 31182751961, 31438435348, 31693399228, 31947643601,
  32201168467, 32453973826, 32706059677, 32957426021, 33208072858, 33458000187, 33707208009, 33955696324, 34203465131, 34450514431,
  34696844223, 34942454508, 35187345285, 35431516554, 35674968316, 35917700571, 36159713318, 36401006558, 36641580290, 36881434515,
  37120569233, 37358984444, 37596680148, 37833656345, 38069913035, 38305450218, 38540267895, 38774366066, 39007744730, 39240403888,
  39472343541, 39703563688, 39934064330, 40163845466, 40392907097, 40621249224, 40848871846, 41075774964, 41301958578, 41527422688,
  41752167295, 41976192398, 42199497998, 42422084096, 42643950691, 42865097784, 43085525375, 43305233464, 43524222052, 43742491139,
  43960040725, 44176870810, 44392981395, 44608372479, 44823044063, 45036996147, 45250228732, 45462741817, 45674535403, 45885609489,
  46095964076, 46305599164, 46514514753, 46722710843, 46930187434, 47136944525, 47342982117, 47548300210, 47752898804, 47956777899,
  48159937494, 48362377590, 48564098186, 48765099282, 48965380878, 49164942973, 49363785567, 49561908660, 49759312252, 49955996342,
  50151960930, 50347206016, 50541731599, 50735537679, 50928624255, 51120991327, 51312638895, 51503566958, 51693775515, 51883264566,
  52072034111, 52260084148, 52447414678, 52634025700, 52819917213, 53005089217, 53189541711, 53373274694, 53556288167, 53738582128,
  53920156577, 54101011513, 54281146936, 54460562846, 54639259242, 54817236123, 54994493489, 55171031339, 55346849673, 55521948491,
  55696327792, 55869987576, 56042927843, 56215148592, 56386649823, 56557431536, 56727493730, 56896836406, 57065459563, 57233363201,
  57400547320, 57567011920, 57732757002, 57897782565, 58062088609, 58225675135, 58388542143, 58550689633, 58712117606, 58872826062,
  59032815002, 59192084426, 59350634334, 59508464728, 59665575608, 59821966975, 59977638829, 60132591172, 60286824004, 60440337326,
  60593131140, 60745205446, 60896560246, 61047195540, 61197111330, 61346307618, 61494784404, 61642541690, 61789579478, 61935897768,
  62081496563, 62226375864, 62370535672, 62513975989, 62656696816, 62798698155, 62939980007, 63080542374, 63220385258, 63359508660,
  63497912581, 63635597023, 63772561988, 63908807476, 64044333489, 64179140028, 64313227095, 64446594690, 64579242814, 64711171468,
  64842380653, 64972870369, 65102640617, 65231691397, 65360022708, 65487634551, 65614526925, 65740699830, 65866153266, 65990887231,
  66114901725, 66238196747, 66360772295, 66482628368, 66603764964, 66724182081, 66843879718, 66962857873, 67081116543, 67198655726,
  67315475420, 67431575622, 67546956330, 67661617540, 67775559250, 67888781457, 68001284158, 68113067350, 68224131029, 68334475193,
  68444099838, 68553004961, 68661190559, 68768656628, 68875403165, 68981430167, 69086737631, 69191325553, 69295193930, 69398342759,
  69500772037, 69602481761, 69703471928, 69803742536, 69903293581, 70002125061, 70100236974, 70197629318, 70294302090, 70390255288,
  70485488911, 70580002957, 70673797424, 70766872312, 70859227619, 70950863344, 71041779487, 71131976048, 71221453026, 71310210422,
  71398248236, 71485566469, 71572165122, 71658044195, 71743203691, 71827643611, 71911363956, 71994364730, 72076645934, 72158207572,
  72239049647, 72319172162, 72398575121, 72477258527, 72555222385, 72632466700, 72708991476, 72784796718, 72859882432, 72934248623,
  73007895297, 73080822459, 73153030117, 73224518276, 73295286944, 73365336127, 73434665833, 73503276068, 73571166840, 73638338157,
  73704790026, 73770522456, 73835535454, 73899829028, 73963403186, 74026257937, 74088393288, 74149809247, 74210505823, 74270483023,
  74329740856, 74388279329, 74446098449, 74503198224, 74559578662, 74615239769, 74670181551, 74724404015, 74777907167, 74830691012,
  74882755555, 74934100800, 74984726751, 75034633412, 75083820784, 75132288870, 75180037670, 75227067184, 75273377411, 75318968349,
  75363839995, 75407992344, 75451425391, 75494139128, 75536133547, 75577408638, 75617964388, 75657800784, 75696917811, 75735315452,
  75772993690, 75809952506, 75846191881, 75881711795, 75916512226, 75950593153, 75983954555, 76016596409, 76048518692, 76079721383,
  76110204459, 76139967897, 76169011675, 76197335771, 76224940164, 76251824833, 76277989757, 76303434916, 76328160291, 76352165863,
  76375451614, 76398017528, 76419863588, 76440989779, 76461396087, 76481082500, 76500049005, 76518295592, 76535822251, 76552628974,
  76568715754, 76584082585, 76598729463, 76612656385, 76625863349, 76638350355, 76650117404, 76661164498, 76671491642, 76681098841,
  76689986102, 76698153434, 76705600847, 76712328352, 76718335963, 76723623695, 76728191563, 76732039586, 76735167782, 76737576172,
  76739264778, 76740233623, 76740482732, 76740012130, 76738821845, 76736911904, 76734282338, 76730933176, 76726864451, 76722076195,
  76716568441, 76710341224, 76703394580, 76695728544, 76687343153, 76678238445, 76668414458, 76657871230, 76646608801, 76634627210,
  76621926496, 76608506699, 76594367860, 76579510018, 76563933213, 76547637484, 76530622871, 76512889413, 76494437148, 76475266114,
  76455376348, 76434767887, 76413440765, 76391395017, 76368630676, 76345147773, 76320946338, 76296026399, 76270387983, 76244031115,
  76216955817, 76189162109, 76160650009, 76131419532, 76101470690, 76070803492, 76039417944, 76007314049, 75974491805, 75940951208,
  75906692249, 75871714915, 75836019188, 75799605045, 75762472458, 75724621394, 75686051815, 75646763675, 75606756924, 75566031504,
  75524587350, 75482424390, 75439542544, 75395941723, 75351621831, 75306582761, 75260824397, 75214346613, 75167149272, 75119232225,
  75070595310, 75021238353, 74971161166, 74920363544, 74868845267, 74816606096, 74763645812, 74709964212, 74655561112, 74600436343,
  74544589753, 74488021205, 74430730583, 74372717782, 74313982711, 74254525294, 74194345469, 74133443187, 74071818413, 74009471125,
  73946401313, 73882608979, 73818094136, 73752856810, 73686897036, 73620214862, 73552810344, 73484683548, 73415834550, 73346263436,
  73275970299, 73204955241, 73133218372, 73060759809, 72987579677, 72913678108, 72839055241, 72763711220, 72687646195, 72610860322,
  72533353763, 72455126682, 72376179250, 72296511642, 72216124035, 72135016611, 72053189559, 71970643082, 71887377383, 71803392666,
  71718689137, 71633267002, 71547126467, 71460267739, 71372691022, 71284396526, 71195384459, 71105655027, 71015208433, 70924044878,
  70832164560, 70739567674, 70646254411, 70552224958, 70457479498, 70362018209, 70265841265, 70168948834, 70071341078, 69973018153,
  69873980210, 69774227394, 69673759844, 69572577691, 69470681058, 69368070058, 69264744795, 69160705365, 69055951853, 68950484332,
  68844302866, 68737407506, 68629798293, 68521475253, 68412438402, 68302687739, 68192223253, 68081044919, 67969152693, 67856546518,
  67743226320, 67629192006, 67514443469, 67398980580, 67282803195, 67165911147, 67048304250, 66929982298, 66810945061, 66691192287,
  66570723701, 66449539003, 66327637867, 66205019941, 66081684846, 65957632173, 65832861484, 65707372312, 65581164156, 65454236483,
  65326588723, 65198220270, 65069130479, 64939318665, 64808784102, 64677526019, 64545543598, 64412835974, 64279402230, 64145241395,
  64010352441, 63874734279, 63738385755, 63601305646, 63463492656, 63324945411, 63185662452, 63045642227, 62904883085, 62763383266,
  62621140887, 62478153932, 62334420231, 62189937440, 62044703005, 61898719048, 61751987737, 61604511120, 61456291084, 61307329561,
  61157628447, 61007190321, 60856016401, 60704108514, 60551468449, 60398097959, 60243998757, 60089172522, 59933620893, 59777345473,
  59620347782, 59462629347, 59304191659, 59145036171, 58985164297, 58824577414, 58663276812, 58501263793, 58338539619, 58175105515,
  58010962666, 57846112169, 57680555132, 57514292624, 57347325675, 57179655275, 57011282375, 56842207885, 56672432676, 56501957524,
  56330783220, 56158910511, 55986340105, 55813072668, 55639108824, 55464449830, 55289097459, 55113052075, 54936314114, 54758883853,
  54580761524, 54401947432, 54222441718, 54042244477, 53861356489, 53679777750, 53497508208, 53314547763, 53130896267, 52946553522,
  52761519280, 52575793375, 52389375456, 52202265119, 52014461909, 51825965453, 51636775185, 51446890483, 51256310813, 51065035437,
  50873064001, 50680395793, 50487029890, 50292965307, 50098200994, 49902735837, 49706568815, 49509698678, 49312124107, 49113843711,
  48914856027, 48715159689, 48514753080, 48313634506, 48111802190, 47909254538, 47705989742, 47502005506, 47297299864, 47091870661,
  46885715473, 46678832093, 46471217870, 46262870444, 46053786902, 45843964515, 45633400356, 45422091358, 45210034357, 44997226025,
  44783662865, 44569341261, 44354257442, 44138407480, 43921787292, 43704392580, 43486219046, 43267262001, 43047516547, 42826977566,
  42605639703, 42383497351, 42160544641, 41936775413, 41712183205, 41486761226, 41260502418, 41033399224, 40805443671, 40576627331,
  40346941275, 40116376022, 39884921484, 39652566893, 39419300750, 39185110639, 38949983152, 38713903739, 38476856504, 38238823960,
  37999786666, 37759722777, 37518607384, 37276410789, 37033738546, 36790598577, 36546977503, 36302856339, 36058243028, 35813134688,
  35567622015, 35321530708, 35074941054, 34827850040, 34580254614, 34332151680, 34083538101, 33834410694, 33584766234, 33334595545,
  33083901215, 32832679875, 32580928109, 32328642449, 32075819375, 31822449126, 31568534274, 31314071137, 31059055991, 30803485026,
  30547347921, 30290647235, 30033379004, 29775539172, 29517123632, 29258128207, 28998548655, 28738380659, 28477612905, 28216247867,
  27954281006, 27691707703, 27428523258, 27164722890, 26900389505, 26635591481, 26370147480, 26104067114, 25837330104, 25569930949,
  25301879437, 25033154480, 24763750285, 24493755968, 24223070337, 23951687211, 23679600314, 23406803208, 23133289338, 22859052026,
  22584101570, 22308413808, 22031981618, 21754797684, 21476872561, 21198180568, 20918713916, 20638483313, 20357461821, 20075698633,
  19793146889, 19509778335, 19225583965, 18940554501, 18654680447, 18367972913, 18080400988, 17791954390, 17502622579, 17212394674,
  16921281987, 16629250503, 16336288367, 16042383390, 15747557314, 15451780989, 15154989032, 14857221991, 14558453394, 14258646126,
  13957826046, 13655932994, 13353002394, 13048959851, 12743826565, 12437573745, 12130180569, 11821631126, 11511901143, 11200965143,
  10888804228, 10575394764, 10260712252, 9944732967, 9627424598, 9308783109, 8988753169, 8667302949, 8344398890, 8020005259,
  7694083862, 7366594918, 7037494872, 6706738299, 6374275860, 6040066109, 5704037182, 5366127281, 5026269377, 4684389948,
  4340408305, 3994236022, 3645774539, 3294918294, 2941536194, 2585487273, 2226609429, 1864713076, 1499575693, 1130925620,
  758431078, 381671602, 0]

private def eVec130 : List Nat :=
[0, 4252336, 8500313, 12743883, 16983003, 21217625, 25447705, 29673196, 33894054, 38110233,
  42321688, 46528374, 50730246, 54927259, 59119369, 63306529, 67488697, 71665827, 75837876, 80004798,
  84166550, 88323088, 92474368, 96620346, 100760978, 104896220, 109026030, 113150363, 117269177, 121382428,
  125490073, 129592069, 133688374, 137778944, 141863738, 145942711, 150015823, 154083031, 158144292, 162199565,
  166248807, 170291977, 174329033, 178359933, 182384636, 186403101, 190415286, 194421150, 198420652, 202413751,
  206400406, 210380578, 214354224, 218321305, 222281780, 226235609, 230182753, 234123170, 238056822, 241983668,
  245903669, 249816786, 253722978, 257622208, 261514435, 265399620, 269277726, 273148712, 277012541, 280869174,
  284718573, 288560699, 292395514, 296222980, 300043059, 303855714, 307660907, 311458600, 315248756, 319031338,
  322806309, 326573631, 330333269, 334085184, 337829341, 341565702, 345294233, 349014896, 352727655, 356432474,
  360129318, 363818151, 367498938, 371171642, 374836228, 378492662, 382140909, 385780932, 389412699, 393036173,
  396651321, 400258108, 403856500, 407446463, 411027963, 414600965, 418165437, 421721345, 425268655, 428807334,
  432337349, 435858666, 439371254, 442875078, 446370107, 449856309, 453333650, 456802098, 460261622, 463712190,
  467153769, 470586329, 474009837, 477424262, 480829574, 484225740, 487612730, 490990514, 494359060, 497718338,
  501068317, 504408968, 507740261, 511062164, 514374649, 517677685, 520971244, 524255296, 527529811, 530794761,
  534050116, 537295848, 540531928, 543758327, 546975018, 550181971, 553379159, 556566553, 559744127, 562911851,
  566069700, 569217645, 572355659, 575483714, 578601785, 581709844, 584807865, 587895821, 590973685, 594041432,
  597099035, 600146469, 603183707, 606210725, 609227496, 612233995, 615230197, 618216077, 621191610, 624156772,
  627111537, 630055882, 632989782, 635913212, 638826149, 641728569, 644620448, 647501763, 650372491, 653232607,
  656082089, 658920914, 661749058, 664566501, 667373218, 670169188, 672954387, 675728796, 678492390, 681245149,
  683987051, 686718074, 689438197, 692147399, 694845659, 697532956, 700209270, 702874579, 705528864, 708172103,
  710804278, 713425367, 716035352, 718634212, 721221929, 723798482, 726363852, 728918021, 731460970, 733992679,
  736513130, 739022305, 741520186, 744006754, 746481991, 748945880, 751398402, 753839541, 756269279, 758687598,
  761094483, 763489914, 765873877, 768246354, 770607329, 772956786, 775294708, 777621080, 779935885, 782239108,
  784530733, 786810746, 789079130, 791335871, 793580953, 795814363, 798036085, 800246105, 802444409, 804630982,
  806805810, 808968880, 811120178, 813259691, 815387404, 817503306, 819607381, 821699619, 823780006, 825848529,
  827905176, 829949934, 831982792, 834003738, 836012758, 838009843, 839994980, 841968159, 843929366, 845878593,
  847815827, 849741058, 851654275, 853555468, 855444627, 857321741, 859186800, 861039794, 862880715, 864709551,
  866526294, 868330935, 870123464, 871903873, 873672152, 875428293, 877172288, 878904128, 880623805, 882331311,
  884026638, 885709778, 887380724, 889039468, 890686004, 892320323, 893942419, 895552285, 897149915, 898735301,
  900308438, 901869319, 903417938, 904954290, 906478368, 907990167, 909489681, 910976905, 912451834, 913914463,
  915364787, 916802802, 918228501, 919641883, 921042941, 922431672, 923808071, 925172136, 926523862, 927863247,
  929190285, 930504975, 931807313, 933097296, 934374922, 935640188, 936893091, 938133629, 939361800, 940577602,
  941781033, 942972091, 944150775, 945317084, 946471015, 947612568, 948741742, 949858536, 950962949, 952054981,
  953134632, 954201901, 955256788, 956299293, 957329417, 958347159, 959352521, 960345502, 961326105, 962294328,
  963250175, 964193646, 965124742, 966043465, 966949816, 967843798, 968725412, 969594661, 970451547, 971296071,
  972128238, 972948049, 973755507, 974550615, 975333377, 976103795, 976861874, 977607616, 978341026, 979062107,
  979770863, 980467298, 981151417, 981823224, 982482724, 983129921, 983764820, 984387427, 984997745, 985595781,
  986181540, 986755028, 987316250, 987865211, 988401919, 988926379, 989438597, 989938580, 990426333, 990901865,
  991365181, 991816289, 992255195, 992681907, 993096432, 993498778, 993888952, 994266961, 994632815, 994986520,
  995328084, 995657517, 995974826, 996280021, 996573108, 996854099, 997123000, 997379822, 997624573, 997857263,
  998077901, 998286496, 998483059, 998667600, 998840127, 999000651, 999149183, 999285732, 999410309, 999522925,
  999623589, 999712314, 999789110, 999853987, 999906958, 999948033, 999977224, 999994542, 1000000000, 999993609,
  999975380, 999945327, 999903461, 999849794, 999784340, 999707111, 999618119, 999517377, 999404899, 999280698,
  999144786, 998997178, 998837887, 998666926, 998484310, 998290052, 998084167, 997866669, 997637571, 997396889,
  997144637, 996880830, 996605483, 996318610, 996020228, 995710351, 995388994, 995056173, 994711904, 994356203,
  993989085, 993610566, 993220663, 992819392, 992406769, 991982811, 991547535, 991100956, 990643093, 990173962,
  989693581, 989201966, 988699135, 988185105, 987659894, 987123521, 986576002, 986017355, 985447600, 984866753,
  984274833, 983671859, 983057850, 982432823, 981796798, 981149793, 980491828, 979822921, 979143092, 978452360,
  977750744, 977038265, 976314941, 975580792, 974835838, 974080099, 973313596, 972536347, 971748374, 970949696,
  970140335, 969320310, 968489642, 967648352, 966796461, 965933989, 965060958, 964177388, 963283301, 962378717,
  961463659, 960538148, 959602204, 958655851, 957699108, 956731999, 955754544, 954766766, 953768687, 952760329,
  951741714, 950712864, 949673801, 948624548, 947565127, 946495560, 945415871, 944326082, 943226215, 942116294,
  940996341, 939866379, 938726431, 937576520, 936416669, 935246902, 934067241, 932877710, 931678332, 930469130,
  929250129, 928021351, 926782820, 925534560, 924276595, 923008947, 921731641, 920444702, 919148153, 917842019,
  916526325, 915201095, 913866356, 912522131, 911168446, 909805328, 908432802, 907050893, 905659628, 904259033,
  902849135, 901429960, 900001535, 898563886, 897117041, 895661027, 894195870, 892721599, 891238240, 889745822,
  888244371, 886733916, 885214485, 883686106, 882148806, 880602615, 879047560, 877483669, 875910972, 874329497,
  872739271, 871140326, 869532688, 867916386, 866291451, 864657911, 863015794, 861365130, 859705949, 858038279,
  856362150, 854677591, 852984631, 851283301, 849573629, 847855645, 846129379, 844394860, 842652118, 840901182,
  839142083, 837374850, 835599513, 833816101, 832024645, 830225174, 828417718, 826602307, 824778971, 822947740,
  821108643, 819261711, 817406973, 815544460, 813674201, 811796226, 809910565, 808017249, 806116306, 804207767,
  802291662, 800368020, 798436872, 796498247, 794552175, 792598686, 790637810, 788669576, 786694015, 784711155,
  782721028, 780723662, 778719087, 776707332, 774688428, 772662405, 770629290, 768589114, 766541907, 764487698,
  762426516, 760358391, 758283352, 756201428, 754112648, 752017042, 749914639, 747805469, 745689559, 743566939,
  741437638, 739301685, 737159109, 735009939, 732854203, 730691931, 728523150, 726347889, 724166178, 721978044,
  719783516, 717582623, 715375392, 713161852, 710942031, 708715957, 706483659, 704245164, 702000501, 699749697,
  697492779, 695229777, 692960718, 690685628, 688404537, 686117489, 683824531, 681525708, 679221066, 676910649,
  674594501, 672272667, 669945190, 667612114, 665273482, 662929337, 660579720, 658224674, 655864242, 653498463,
  651127380, 648751034, 646369463, 643982710, 641590814, 639193813, 636791749, 634384659, 631972582, 629555556,
  627133620, 624706812, 622275168, 619838727, 617397524, 614951597, 612500982, 610045715, 607585831, 605121367,
  602652358, 600178838, 597700842, 595218404, 592731560, 590240342, 587744784, 585244920, 582740783, 580232406,
  577719821, 575203060, 572682157, 570157142, 567628047, 565094904, 562557744, 560016597, 557471495, 554922468,
  552369545, 549812758, 547252135, 544687707, 542119502, 539547549, 536971878, 534392517, 531809494, 529222838,
  526632576, 524038736, 521441346, 518840433, 516236024, 513628147, 511016826, 508402090, 505783965, 503162476,
  500537649, 497909511, 495278086, 492643399, 490005477, 487364344, 484720024, 482072542, 479421922, 476768189,
  474111366, 471451478, 468788547, 466122598, 463453652, 460781735, 458106867, 455429073, 452748374, 450064793,
  447378352, 444689073, 441996978, 439302088, 436604426, 433904011, 431200867, 428495013, 425786470, 423075259,
  420361401, 417644915, 414925823, 412204144, 409479898, 406753105, 404023784, 401291956, 398557638, 395820851,
  393081613, 390339943, 387595860, 384849382, 382100529, 379349317, 376595766, 373839893, 371081716, 368321252,
  365558521, 362793538, 360026321, 357256888, 354487455, 351718022, 348948589, 346179156, 343409723, 340640290,
  337870857, 335101424, 332331991, 329562558, 326793125, 324023692, 321254259, 318484826, 315715393, 312945960,
  310176527, 307407094, 304637661, 301868228, 299098795, 296329362, 293559929, 290790496, 288021063, 285251630,
  282482197, 279712764, 276943331, 274173898, 271404465, 268635032, 265865599, 263096166, 260326733, 257557300,
  254787867, 252018434, 249249001, 246479568, 243710135, 240940702, 238171269, 235401836, 232632403, 229862970,
  227093537, 224324104, 221554671, 218785238, 216015805, 213246372, 210476939, 207707506, 204938073, 202168640,
  199399207, 196629774, 193860341, 191090908, 188321475, 185552042, 182782609, 180013176, 177243743, 174474310,
  171704877, 168935444, 166166011, 163396578, 160627145, 157857712, 155088279, 152318846, 149549413, 146779980,
  144010547, 141241114, 138471681, 135702248, 132932815, 130163382, 127393949, 124624516, 121855083, 119085650,
  116316217, 113546784, 110777351, 108007918, 105238485, 102469052, 99699619, 96930186, 94160753, 91391320,
  88621887, 85852454, 83083020, 80313586, 77544152, 74774718, 72005284, 69235850, 66466416, 63696982,
  60927548, 58158114, 55388680, 52619246, 49849812, 47080378, 44310944, 41541510, 38772076, 36002642,
  33233208, 30463774, 27694340, 24924906, 22155472, 19386038, 16616604, 13847170, 11077736, 8308302,
  5538868, 2769434, 0]

private def u130 : List Nat :=
[0, 331950919, 663182331, 993694238, 1323486639, 1652559535, 1980912925, 2308546810, 2635461189, 2961656063,
  3287131431, 3611887294, 3935923651, 4259240503, 4581837849, 4903715691, 5224874026, 5545312856, 5865032180, 6184031999,
  6502312313, 6819873121, 7136714424, 7452836221, 7768238513, 8082921300, 8396884581, 8710128357, 9022652628, 9334457393,
  9645542654, 9955908409, 10265554659, 10574481404, 10882688644, 11190176379, 11496944609, 11802993334, 12108322554, 12412932269,
  12716822479, 13019993184, 13322444384, 13624176080, 13925188271, 14225480957, 14525054140, 14823907817, 15122041990, 15419456658,
  15716151822, 16012127482, 16307383637, 16601920288, 16895737435, 17188835077, 17481213215, 17772871849, 18063810979, 18354030605,
  18643530727, 18932311345, 19220372459, 19507714068, 19794336173, 20080238774, 20365421871, 20649885464, 20933629553, 21216654138,
  21498959219, 21780544796, 22061410869, 22341557437, 22620984501, 22899692061, 23177680117, 23454948668, 23731497716, 24007327259,
  24282437297, 24556827831, 24830498860, 25103450384, 25375682404, 25647194919, 25917987929, 26188061434, 26457415434, 26726049929,
  26993964919, 27261160403, 27527636382, 27793392855, 28058429823, 28322747286, 28586345242, 28849223693, 29111382638, 29372822077,
  29633542009, 29893542435, 30152823355, 30411384768, 30669226675, 30926349075, 31182751968, 31438435355, 31693399235, 31947643608,
  32201168474, 32453973833, 32706059685, 32957426029, 33208072866, 33458000195, 33707208017, 33955696332, 34203465139, 34450514439,
  34696844231, 34942454516, 35187345293, 35431516562, 35674968324, 35917700579, 36159713326, 36401006566, 36641580298, 36881434523,
  37120569242, 37358984453, 37596680157, 37833656354, 38069913044, 38305450227, 38540267904, 38774366075, 39007744739, 39240403897,
  39472343550, 39703563697, 39934064339, 40163845475, 40392907106, 40621249233, 40848871855, 41075774973, 41301958587, 41527422698,
  41752167305, 41976192408, 42199498008, 42422084106, 42643950701, 42865097794, 43085525385, 43305233474, 43524222062, 43742491149,
  43960040735, 44176870820, 44392981405, 44608372489, 44823044073, 45036996157, 45250228742, 45462741827, 45674535413, 45885609499,
  46095964087, 46305599175, 46514514764, 46722710854, 46930187445, 47136944536, 47342982128, 47548300221, 47752898815, 47956777910,
  48159937505, 48362377601, 48564098197, 48765099293, 48965380889, 49164942984, 49363785578, 49561908671, 49759312263, 49955996353,
  50151960941, 50347206027, 50541731611, 50735537691, 50928624267, 51120991339, 51312638907, 51503566970, 51693775527, 51883264578,
  52072034123, 52260084160, 52447414690, 52634025712, 52819917225, 53005089229, 53189541723, 53373274706, 53556288179, 53738582140,
  53920156589, 54101011525, 54281146948, 54460562858, 54639259254, 54817236135, 54994493502, 55171031352, 55346849686, 55521948504,
  55696327805, 55869987589, 56042927856, 56215148605, 56386649836, 56557431549, 56727493743, 56896836419, 57065459576, 57233363214,
  57400547333, 57567011933, 57732757015, 57897782578, 58062088622, 58225675148, 58388542156, 58550689646, 58712117619, 58872826075,
  59032815015, 59192084439, 59350634347, 59508464742, 59665575622, 59821966989, 59977638843, 60132591186, 60286824018, 60440337340,
  60593131154, 60745205460, 60896560260, 61047195554, 61197111344, 61346307632, 61494784418, 61642541704, 61789579492, 61935897782,
  62081496577, 62226375878, 62370535686, 62513976003, 62656696830, 62798698169, 62939980021, 63080542388, 63220385272, 63359508674,
  63497912595, 63635597037, 63772562002, 63908807490, 64044333503, 64179140043, 64313227110, 64446594705, 64579242829, 64711171483,
  64842380668, 64972870384, 65102640632, 65231691412, 65360022723, 65487634566, 65614526940, 65740699845, 65866153281, 65990887246,
  66114901740, 66238196762, 66360772310, 66482628383, 66603764979, 66724182096, 66843879733, 66962857888, 67081116558, 67198655741,
  67315475435, 67431575637, 67546956345, 67661617555, 67775559265, 67888781472, 68001284173, 68113067365, 68224131044, 68334475208,
  68444099853, 68553004976, 68661190574, 68768656643, 68875403180, 68981430182, 69086737646, 69191325569, 69295193946, 69398342775,
  69500772053, 69602481777, 69703471944, 69803742552, 69903293597, 70002125077, 70100236990, 70197629334, 70294302106, 70390255304,
  70485488927, 70580002973, 70673797440, 70766872328, 70859227635, 70950863360, 71041779503, 71131976064, 71221453042, 71310210438,
  71398248252, 71485566485, 71572165138, 71658044211, 71743203707, 71827643627, 71911363972, 71994364746, 72076645950, 72158207588,
  72239049663, 72319172178, 72398575137, 72477258543, 72555222401, 72632466716, 72708991492, 72784796734, 72859882448, 72934248639,
  73007895313, 73080822475, 73153030133, 73224518292, 73295286960, 73365336143, 73434665849, 73503276084, 73571166856, 73638338173,
  73704790042, 73770522472, 73835535470, 73899829044, 73963403202, 74026257953, 74088393304, 74149809263, 74210505839, 74270483039,
  74329740872, 74388279345, 74446098465, 74503198240, 74559578678, 74615239785, 74670181567, 74724404031, 74777907183, 74830691028,
  74882755571, 74934100816, 74984726767, 75034633428, 75083820800, 75132288886, 75180037686, 75227067200, 75273377427, 75318968365,
  75363840011, 75407992360, 75451425407, 75494139144, 75536133563, 75577408654, 75617964404, 75657800800, 75696917827, 75735315468,
  75772993706, 75809952522, 75846191897, 75881711811, 75916512242, 75950593169, 75983954571, 76016596425, 76048518708, 76079721399,
  76110204475, 76139967913, 76169011691, 76197335787, 76224940180, 76251824849, 76277989773, 76303434932, 76328160307, 76352165879,
  76375451630, 76398017544, 76419863604, 76440989795, 76461396103, 76481082516, 76500049021, 76518295608, 76535822267, 76552628990,
  76568715770, 76584082601, 76598729479, 76612656401, 76625863365, 76638350371, 76650117420, 76661164514, 76671491658, 76681098857,
  76689986118, 76698153450, 76705600863, 76712328368, 76718335979, 76723623711, 76728191579, 76732039602, 76735167798, 76737576188,
  76739264794, 76740233639, 76740482748, 76740012146, 76738821861, 76736911920, 76734282354, 76730933192, 76726864467, 76722076211,
  76716568457, 76710341240, 76703394596, 76695728560, 76687343169, 76678238461, 76668414474, 76657871246, 76646608817, 76634627226,
  76621926512, 76608506715, 76594367876, 76579510034, 76563933229, 76547637500, 76530622887, 76512889429, 76494437164, 76475266130,
  76455376364, 76434767903, 76413440781, 76391395033, 76368630692, 76345147789, 76320946354, 76296026415, 76270387999, 76244031131,
  76216955833, 76189162125, 76160650025, 76131419548, 76101470706, 76070803508, 76039417960, 76007314065, 75974491821, 75940951224,
  75906692265, 75871714931, 75836019204, 75799605061, 75762472474, 75724621410, 75686051831, 75646763691, 75606756940, 75566031520,
  75524587366, 75482424406, 75439542560, 75395941739, 75351621846, 75306582776, 75260824412, 75214346628, 75167149287, 75119232240,
  75070595325, 75021238368, 74971161181, 74920363559, 74868845282, 74816606111, 74763645827, 74709964227, 74655561127, 74600436358,
  74544589768, 74488021220, 74430730598, 74372717797, 74313982726, 74254525309, 74194345484, 74133443202, 74071818428, 74009471140,
  73946401328, 73882608994, 73818094151, 73752856825, 73686897051, 73620214877, 73552810359, 73484683563, 73415834565, 73346263451,
  73275970314, 73204955256, 73133218387, 73060759824, 72987579692, 72913678123, 72839055256, 72763711235, 72687646210, 72610860336,
  72533353777, 72455126696, 72376179264, 72296511656, 72216124049, 72135016625, 72053189573, 71970643096, 71887377397, 71803392680,
  71718689151, 71633267016, 71547126481, 71460267753, 71372691036, 71284396540, 71195384473, 71105655041, 71015208447, 70924044892,
  70832164574, 70739567688, 70646254425, 70552224972, 70457479512, 70362018223, 70265841279, 70168948848, 70071341092, 69973018167,
  69873980224, 69774227408, 69673759858, 69572577705, 69470681072, 69368070071, 69264744808, 69160705378, 69055951866, 68950484345,
  68844302879, 68737407519, 68629798306, 68521475266, 68412438415, 68302687752, 68192223266, 68081044932, 67969152706, 67856546531,
  67743226333, 67629192019, 67514443482, 67398980593, 67282803208, 67165911160, 67048304263, 66929982311, 66810945074, 66691192300,
  66570723714, 66449539016, 66327637880, 66205019954, 66081684859, 65957632186, 65832861496, 65707372324, 65581164168, 65454236495,
  65326588735, 65198220282, 65069130491, 64939318677, 64808784114, 64677526031, 64545543610, 64412835986, 64279402242, 64145241407,
  64010352453, 63874734291, 63738385767, 63601305658, 63463492668, 63324945423, 63185662464, 63045642239, 62904883097, 62763383278,
  62621140899, 62478153944, 62334420243, 62189937452, 62044703017, 61898719059, 61751987748, 61604511131, 61456291095, 61307329572,
  61157628458, 61007190332, 60856016412, 60704108525, 60551468460, 60398097970, 60243998768, 60089172533, 59933620904, 59777345484,
  59620347793, 59462629358, 59304191670, 59145036182, 58985164308, 58824577425, 58663276823, 58501263804, 58338539630, 58175105526,
  58010962677, 57846112179, 57680555142, 57514292634, 57347325685, 57179655285, 57011282385, 56842207895, 56672432686, 56501957534,
  56330783230, 56158910521, 55986340115, 55813072678, 55639108834, 55464449840, 55289097469, 55113052085, 54936314124, 54758883863,
  54580761534, 54401947442, 54222441728, 54042244487, 53861356499, 53679777760, 53497508218, 53314547772, 53130896276, 52946553531,
  52761519289, 52575793384, 52389375465, 52202265128, 52014461918, 51825965462, 51636775194, 51446890492, 51256310822, 51065035446,
  50873064010, 50680395802, 50487029899, 50292965316, 50098201003, 49902735846, 49706568824, 49509698687, 49312124116, 49113843720,
  48914856036, 48715159697, 48514753088, 48313634514, 48111802198, 47909254546, 47705989750, 47502005514, 47297299872, 47091870669,
  46885715481, 46678832101, 46471217878, 46262870452, 46053786910, 45843964523, 45633400364, 45422091366, 45210034365, 44997226033,
  44783662873, 44569341269, 44354257450, 44138407488, 43921787299, 43704392587, 43486219053, 43267262008, 43047516554, 42826977573,
  42605639710, 42383497358, 42160544648, 41936775420, 41712183212, 41486761233, 41260502425, 41033399231, 40805443678, 40576627338,
  40346941282, 40116376029, 39884921491, 39652566900, 39419300757, 39185110646, 38949983159, 38713903745, 38476856510, 38238823966,
  37999786672, 37759722783, 37518607390, 37276410795, 37033738552, 36790598583, 36546977509, 36302856345, 36058243034, 35813134694,
  35567622021, 35321530714, 35074941060, 34827850046, 34580254620, 34332151686, 34083538107, 33834410700, 33584766240, 33334595551,
  33083901220, 32832679880, 32580928114, 32328642454, 32075819380, 31822449131, 31568534279, 31314071142, 31059055996, 30803485031,
  30547347926, 30290647240, 30033379009, 29775539177, 29517123637, 29258128212, 28998548660, 28738380664, 28477612910, 28216247872,
  27954281011, 27691707708, 27428523262, 27164722894, 26900389509, 26635591485, 26370147484, 26104067118, 25837330108, 25569930953,
  25301879441, 25033154484, 24763750289, 24493755972, 24223070341, 23951687215, 23679600318, 23406803212, 23133289342, 22859052030,
  22584101574, 22308413812, 22031981622, 21754797688, 21476872565, 21198180571, 20918713919, 20638483316, 20357461824, 20075698636,
  19793146892, 19509778338, 19225583968, 18940554504, 18654680450, 18367972916, 18080400991, 17791954393, 17502622582, 17212394677,
  16921281990, 16629250506, 16336288370, 16042383393, 15747557317, 15451780992, 15154989035, 14857221993, 14558453396, 14258646128,
  13957826048, 13655932996, 13353002396, 13048959853, 12743826567, 12437573747, 12130180571, 11821631128, 11511901145, 11200965145,
  10888804230, 10575394766, 10260712254, 9944732969, 9627424600, 9308783111, 8988753171, 8667302951, 8344398892, 8020005261,
  7694083863, 7366594919, 7037494873, 6706738300, 6374275861, 6040066110, 5704037183, 5366127282, 5026269378, 4684389949,
  4340408306, 3994236023, 3645774540, 3294918295, 2941536195, 2585487274, 2226609430, 1864713077, 1499575694, 1130925621,
  758431079, 381671603, 0]

private def c169_out : List Nat :=
[0, 310401688, 620167440, 929296973, 1237790006, 1545646259, 1852865451, 2159447303, 2465391536, 2770697873,
  3075366036, 3379395748, 3682786734, 3985538719, 4287651428, 4589124587, 4889957924, 5190151166, 5489704041, 5788616278,
  6086887607, 6384517759, 6681506464, 6977853455, 7273558464, 7568621224, 7863041469, 8156818934, 8449953354, 8742444465,
  9034292004, 9325495708, 9616055316, 9905970566, 10195241197, 10483866950, 10771847565, 11059182784, 11345872350, 11631916005,
  11917313493, 12202064558, 12486168945, 12769626399, 13052436667, 13334599496, 13616114634, 13896981829, 14177200830, 14456771386,
  14735693248, 15013966167, 15291589895, 15568564184, 15844888788, 16120563460, 16395587954, 16669962026, 16943685431, 17216757925,
  17489179266, 17760949212, 18032067520, 18302533950, 18572348262, 18841510216, 19110019573, 19377876094, 19645079542, 19911629680,
  20177526272, 20442769082, 20707357875, 20971292416, 21234572472, 21497197810, 21759168197, 22020483402, 22281143194, 22541147342,
  22800495616, 23059187787, 23317223627, 23574602908, 23831325402, 24087390883, 24342799125, 24597549903, 24851642993, 25105078170,
  25357855211, 25609973894, 25861433996, 26112235296, 26362377574, 26611860609, 26860684183, 27108848076, 27356352070, 27603195948,
  27849379493, 28094902489, 28339764720, 28583965972, 28827506030, 29070384681, 29312601712, 29554156911, 29795050066, 30035280966,
  30274849401, 30513755161, 30751998038, 30989577823, 31226494308, 31462747286, 31698336551, 31933261897, 32167523120, 32401120014,
  32634052376, 32866320003, 33097922692, 33328860241, 33559132449, 33788739116, 34017680042, 34245955027, 34473563873, 34700506381,
  34926782355, 35152391597, 35377333912, 35601609104, 35825216979, 36048157342, 36270429999, 36492034758, 36712971426, 36933239812,
  37152839725, 37371770974, 37590033369, 37807626722, 38024550843, 38240805545, 38456390640, 38671305942, 38885551265, 39099126422,
  39312031229, 39524265502, 39735829056, 39946721709, 40156943278, 40366493580, 40575372435, 40783579661, 40991115077, 41197978504,
  41404169763, 41609688674, 41814535060, 42018708742, 42222209544, 42425037288, 42627191799, 42828672900, 43029480416, 43229614173,
  43429073996, 43627859711, 43825971145, 44023408125, 44220170479, 44416258035, 44611670622, 44806408068, 45000470204, 45193856859,
  45386567864, 45578603049, 45769962247, 45960645289, 46150652008, 46339982237, 46528635809, 46716612558, 46903912319, 47090534927,
  47276480217, 47461748025, 47646338188, 47830250542, 48013484925, 48196041175, 48377919131, 48559118632, 48739639517, 48919481627,
  49098644802, 49277128884, 49454933714, 49632059134, 49808504988, 49984271119, 50159357370, 50333763587, 50507489614, 50680535297,
  50852900483, 51024585018, 51195588750, 51365911527, 51535553197, 51704513610, 51872792615, 52040390063, 52207305805, 52373539692,
  52539091577, 52703961312, 52868148751, 53031653748, 53194476158, 53356615836, 53518072638, 53678846420, 53838937040, 53998344355,
  54157068224, 54315108506, 54472465060, 54629137747, 54785126428, 54940430964, 55095051217, 55248987050, 55402238327, 55554804911,
  55706686667, 55857883461, 56008395158, 56158221625, 56307362728, 56455818335, 56603588315, 56750672536, 56897070868, 57042783180,
  57187809343, 57332149228, 57475802707, 57618769652, 57761049936, 57902643431, 58043550012, 58183769553, 58323301928, 58462147013,
  58600304683, 58737774814, 58874557283, 59010651967, 59146058743, 59280777489, 59414808083, 59548150404, 59680804330, 59812769741,
  59944046516, 60074634535, 60204533677, 60333743823, 60462264854, 60590096650, 60717239092, 60843692060, 60969455436, 61094529100,
  61218912934, 61342606818, 61465610634, 61587924262, 61709547583, 61830480478, 61950722827, 62070274510, 62189135406, 62307305395,
  62424784356, 62541572167, 62657668707, 62773073854, 62887787486, 63001809482, 63115139719, 63227778076, 63339724431, 63450978662,
  63561540649, 63671410270, 63780587404, 63889071931, 63996863731, 64103962685, 64210368673, 64316081577, 64421101279, 64525427661,
  64629060606, 64731999998, 64834245722, 64935797663, 65036655707, 65136819741, 65236289652, 65335065328, 65433146659, 65530533534,
  65627225845, 65723223483, 65818526341, 65913134313, 66007047293, 66100265177, 66192787862, 66284615245, 66375747224, 66466183700,
  66555924572, 66644969743, 66733319115, 66820972592, 66907930079, 66994191483, 67079756710, 67164625668, 67248798267, 67332274417,
  67415054029, 67497137016, 67578523291, 67659212769, 67739205366, 67818500998, 67897099582, 67975001038, 68052205285, 68128712243,
  68204521834, 68279633980, 68354048604, 68427765630, 68500784983, 68573106589, 68644730375, 68715656267, 68785884194, 68855414084,
  68924245867, 68992379473, 69059814832, 69126551875, 69192590534, 69257930741, 69322572428, 69386515529, 69449759976, 69512305703,
  69574152644, 69635300733, 69695749903, 69755500089, 69814551225, 69872903245, 69930556083, 69987509673, 70043763948, 70099318842,
  70154174287, 70208330216, 70261786561, 70314543254, 70366600224, 70417957402, 70468614717, 70518572097, 70567829468, 70616386757,
  70664243888, 70711400784, 70757857368, 70803613559, 70848669276, 70893024436, 70936678954, 70979632742, 71021885710, 71063437767,
  71104288819, 71144438768, 71183887514, 71222634954, 71260680982, 71298025488, 71334668359, 71370609477, 71405848721, 71440385965,
  71474221078, 71507353925, 71539784365, 71571512251, 71602537430, 71632859743, 71662479024, 71691395098, 71719607783, 71747116909,
  71773922322, 71800023884, 71825421468, 71850114960, 71874104258, 71897389272, 71919969923, 71941846144, 71963017878, 71983485081,
  72003247717, 72022305762, 72040659203, 72058308037, 72075252269, 72091491916, 72107027003, 72121857566, 72135983649, 72149405305,
  72162122595, 72174135591, 72185444372, 72196049026, 72205949650, 72215146348, 72223639233, 72231428424, 72238514048, 72244896239,
  72250575139, 72255550895, 72259823661, 72263393599, 72266260875, 72268425664, 72269888144, 72270648501, 72270706926, 72270063615,
  72268718771, 72266672601, 72263925317, 72260477135, 72256328279, 72251478976, 72245929455, 72239679952, 72232730705, 72225081956,
  72216733952, 72207686942, 72197941180, 72187496922, 72176354428, 72164513960, 72151975783, 72138740164, 72124807374, 72110177685,
  72094851371, 72078828708, 72062109974, 72044695449, 72026585413, 72007780149, 71988279940, 71968085070, 71947195824, 71925612487,
  71903335346, 71880364687, 71856700797, 71832343961, 71807294466, 71781552597, 71755118640, 71727992879, 71700175600, 71671667094,
  71642467651, 71612577559, 71581997103, 71550726566, 71518766229, 71486116371, 71452777267, 71418749192, 71384032419, 71348627217,
  71312533850, 71275752580, 71238283663, 71200127352, 71161283896, 71121753539, 71081536520, 71040633072, 70999043426, 70956767804,
  70913806425, 70870159502, 70825827241, 70780809843, 70735107505, 70688720416, 70641648758, 70593892705, 70545452423, 70496328072,
  70446519803, 70396027759, 70344852074, 70292992873, 70240450273, 70187224380, 70133315290, 70078723091, 70023447859, 69967489662,
  69910848553, 69853524576, 69795517763, 69736828133, 69677455693, 69617400436, 69556662343, 69495241380, 69433137500, 69370350639,
  69306880720, 69242727649, 69177891317, 69112371596, 69046168342, 68979281392, 68911710565, 68843455660, 68774516455, 68704892710,
  68634584162, 68563590525, 68491911489, 68419546721, 68346495861, 68272758523, 68198334292, 68123222726, 68047423351, 67970935661,
  67893759117, 67815893145, 67737337133, 67658090429, 67578152340, 67497522128, 67416199009, 67334182146, 67251470650, 67168063572,
  67083959899, 66999158550, 66913658365, 66827458101, 66740556418, 66652951867, 66564642865, 66475631275, 66385919303, 66295509305,
  66204403062, 66112602335, 66020108838, 65926924289, 65833050386, 65738488806, 65643241203, 65547309185, 65450694365, 65353398334,
  65255422663, 65156768902, 65057438552, 64957433067, 64856753933, 64755402670, 64653380667, 64550689264, 64447329891, 64343303929,
  64238612765, 64133257908, 64027240645, 63920562213, 63813223857, 63705226858, 63596572418, 63487261717, 63377295913, 63266676143,
  63155403523, 63043479176, 62930904205, 62817679659, 62703806566, 62589285963, 62474118865, 62358306328, 62241849322, 62124748699,
  62007005354, 61888620159, 61769594517, 61649928791, 61529623818, 61408680412, 61287099364, 61164881442, 61042027390, 60918537930,
  60794413760, 60669655520, 60544263861, 60418239410, 60291582771, 60164294523, 60036375221, 59907825359, 59778645443, 59648835955,
  59518397351, 59387330063, 59255634458, 59123310917, 58990359794, 58856781418, 58722576092, 58587744092, 58452285666, 58316201037,
  58179490359, 58042153799, 57904191496, 57765603563, 57626390082, 57486551107, 57346087182, 57204999254, 57063287189, 56920950912,
  56777990228, 56634404911, 56490194793, 56345359584, 56199898960, 56053813127, 55907101691, 55759764222, 55611800258, 55463209300,
  55313990813, 55164144226, 55013669033, 54862564587, 54710830203, 54558465156, 54405468789, 54251840295, 54097578828, 53942683609,
  53787153704, 53630988476, 53474187014, 53316748246, 53158671052, 52999954264, 52840596665, 52680597110, 52519954279, 52358666798,
  52196733238, 52034152116, 51870922023, 51707041358, 51542508459, 51377321601, 51211479198, 51044979500, 50877820382, 50709999971,
  50541516248, 50372366986, 50202550124, 50032063257, 49860904205, 49689070359, 49516559251, 49343368257, 49169494646, 48994935608,
  48819688206, 48643749370, 48467115935, 48289784616, 48111752001, 47933014558, 47753568585, 47573410376, 47392535921, 47210941044,
  47028621395, 46845572439, 46661789439, 46477267452, 46292001306, 46105985589, 45919214629, 45731682542, 45543383052, 45354309554,
  45164455085, 44973812286, 44782373363, 44590130043, 44397073517, 44203194401, 44008482589, 43812927196, 43616516438, 43419237473,
  43221076209, 43022017019, 42822042383, 42621132354, 42419262893, 42217003891, 42014415187, 41811524027, 41608235990, 41404549272,
  41200457786, 40995963956, 40791065923, 40585761806, 40380049706, 40173923315, 39967385084, 39760433052, 39553065238, 39345279640,
  39137069712, 38928428825, 38719364021, 38509882427, 38299963432, 38089600177, 37878809209, 37667583637, 37455926000, 37243857987,
  37031343823, 36818376364, 36604958102, 36391096464, 36176779245, 35962004015, 35746768306, 35531069640, 35314905497, 35098278432,
  34881185895, 34663620133, 34445578490, 34227063554, 34008072636, 33788613657, 33568673234, 33348232381, 33127299036, 32905870316,
  32684036914, 32461624526, 32238713435, 32015300626, 31791383044, 31566957590, 31342021123, 31116570458, 30890602366, 30664107668,
  30437088949, 30209542837, 29981465911, 29752854700, 29523705682, 29294009090, 29063767494, 28832977208, 28601634503, 28369735566,
  28137270072, 27904240576, 27670643109, 27436473611, 27201727970, 26966402007, 26730491473, 26493992048, 26256892413, 26019195036,
  25780895374, 25541988803, 25302470618, 25062336032, 24821667946, 24580534733, 24338755049, 24096338500, 23853264801, 23609528446,
  23365139217, 23120076018, 22874333050, 22627999423, 22380973938, 22133250407, 21884822547, 21635683913, 21385827942, 21135247949,
  20883954223, 20631922594, 20379145931, 20125616910, 19871346077, 19616307743, 19360494108, 19103915871, 18846546083, 18588433928,
  18329532536, 18069813640, 17809268223, 17547886996, 17285660451, 17022599685, 16758673774, 16493872423, 16228185077, 15961600842,
  15694131013, 15425741562, 15156420616, 14886155969, 14614969346, 14342831578, 14069677264, 13795546932, 13520414089, 13244241598,
  12967055296, 12688794999, 12409496106, 12129084195, 11847580440, 11564956020, 11281190082, 10996266683, 10710161516, 10422849068,
  10134310403, 9844521846, 9553458855, 9261097658, 8967405895, 8672379477, 8375963017, 8078124624, 7778830674, 7478045361,
  7175730412, 6871845963, 6566348366, 6259192093, 5950327693, 5639713593, 5327277789, 5012958325, 4696687993, 4378393067,
  4057992621, 3735397954, 3410510179, 3083223346, 2753405882, 2420916225, 2085591505, 1747241114, 1405641099, 1060517650,
  711535407, 358266742, 0]

private def c170_m0 : List Nat :=
[0, 279344354, 558087114, 836228241, 1113767698, 1390705448, 1667041453, 1942775676, 2217908080, 2492438629,
  2766367285, 3039694012, 3312418774, 3584541534, 3856062256, 4126980903, 4397297440, 4667011831, 4936124041, 5204634033,
  5472541773, 5739847225, 6006550354, 6272651125, 6538149503, 6803045453, 7067338941, 7331029932, 7594118393, 7856604289,
  8118487586, 8379768250, 8640446247, 8900521544, 9159994108, 9418863905, 9677130902, 9934795066, 10191856365, 10448314765,
  10704170234, 10959422740, 11214072251, 11468118734, 11721562158, 11974402491, 12226639701, 12478273756, 12729304626, 12979732279,
  13229556684, 13478777810, 13727395626, 13975410102, 14222821207, 14469628911, 14715833183, 14961433994, 15206431313, 15450825111,
  15694615358, 15937802024, 16180385080, 16422364497, 16663740245, 16904512296, 17144680620, 17384245189, 17623205974, 17861562946,
  18099316077, 18336465338, 18573010701, 18808952138, 19044289620, 19279023120, 19513152610, 19746678062, 19979599448, 20211916740,
  20443629910, 20674738931, 20905243776, 21135144417, 21364440826, 21593132976, 21821220840, 22048704390, 22275583599, 22501858440,
  22727528886, 22952594910, 23177056484, 23400913582, 23624166177, 23846814241, 24068857748, 24290296671, 24511130983, 24731360658,
  24950985669, 25170005989, 25388421591, 25606232450, 25823438538, 26040039830, 26256036299, 26471427918, 26686214662, 26900396504,
  27113973419, 27326945380, 27539312362, 27751074339, 27962231285, 28172783175, 28382729983, 28592071683, 28800808251, 29008939661,
  29216465889, 29423386909, 29629702696, 29835413226, 30040518474, 30245018416, 30448913028, 30652202285, 30854886163, 31056964639,
  31258437689, 31459305289, 31659567416, 31859224047, 32058275158, 32256720727, 32454560731, 32651795148, 32848423955, 33044447130,
  33239864651, 33434676496, 33628882644, 33822483074, 34015477764, 34207866694, 34399649843, 34590827190, 34781398715, 34971364398,
  35160724219, 35349478159, 35537626198, 35725168318, 35912104499, 36098434723, 36284158971, 36469277226, 36653789469, 36837695683,
  37020995851, 37203689955, 37385777979, 37567259906, 37748135720, 37928405405, 38108068945, 38287126325, 38465577530, 38643422544,
  38820661353, 38997293943, 39173320299, 39348740408, 39523554256, 39697761829, 39871363115, 40044358101, 40216746775, 40388529124,
  40559705137, 40730274802, 40900238107, 41069595042, 41238345595, 41406489756, 41574027515, 41740958862, 41907283787, 42073002280,
  42238114332, 42402619934, 42566519078, 42729811754, 42892497955, 43054577672, 43216050897, 43376917623, 43537177842, 43696831547,
  43855878731, 44014319387, 44172153509, 44329381090, 44486002123, 44642016603, 44797424523, 44952225878, 45106420661, 45260008867,
  45412990491, 45565365527, 45717133970, 45868295814, 46018851055, 46168799687, 46318141705, 46466877104, 46615005879, 46762528025,
  46909443537, 47055752410, 47201454638, 47346550216, 47491039139, 47634921402, 47778196999, 47920865924, 48062928172, 48204383736,
  48345232610, 48485474788, 48625110262, 48764139026, 48902561072, 49040376393, 49177584981, 49314186827, 49450181922, 49585570257,
  49720351822, 49854526606, 49988094599, 50121055789, 50253410163, 50385157709, 50516298413, 50646832260, 50776759235, 50906079323,
  51034792507, 51162898771, 51290398097, 51417290468, 51543575867, 51669254275, 51794325674, 51918790046, 52042647372, 52165897634,
  52288540813, 52410576891, 52532005849, 52652827669, 52773042332, 52892649821, 53011650117, 53130043203, 53247829061, 53365007674,
  53481579026, 53597543100, 53712899879, 53827649349, 53941791494, 54055326299, 54168253750, 54280573834, 54392286537, 54503391847,
  54613889752, 54723780240, 54833063301, 54941738924, 55049807101, 55157267822, 55264121080, 55370366867, 55476005177, 55581036003,
  55685459341, 55789275187, 55892483536, 55995084386, 56097077736, 56198463584, 56299241929, 56399412772, 56498976115, 56597931959,
  56696280308, 56794021165, 56891154535, 56987680423, 57083598836, 57178909781, 57273613265, 57367709298, 57461197889, 57554079049,
  57646352789, 57738019121, 57829078058, 57919529614, 58009373804, 58098610643, 58187240147, 58275262333, 58362677218, 58449484821,
  58535685162, 58621278260, 58706264136, 58790642811, 58874414307, 58957578648, 59040135856, 59122085955, 59203428971, 59284164928,
  59364293853, 59443815772, 59522730713, 59601038703, 59678739771, 59755833945, 59832321255, 59908201730, 59983475401, 60058142298,
  60132202452, 60205655895, 60278502659, 60350742775, 60422376276, 60493403194, 60563823561, 60633637410, 60702844775, 60771445688,
  60839440182, 60906828290, 60973610044, 61039785478, 61105354624, 61170317515, 61234674183, 61298424660, 61361568977, 61424107166,
  61486039258, 61547365283, 61608085271, 61668199251, 61727707252, 61786609302, 61844905428, 61902595657, 61959680014, 62016158524,
  62072031211, 62127298097, 62181959203, 62236014550, 62289464156, 62342308039, 62394546216, 62446178701, 62497205507, 62547626646,
  62597442127, 62646651959, 62695256147, 62743254695, 62790647605, 62837434876, 62883616506, 62929192489, 62974162818, 63018527483,
  63062286470, 63105439764, 63147987345, 63189929192, 63231265279, 63271995577, 63312120054, 63351638673, 63390551395, 63428858175,
  63466558965, 63503653712, 63540142358, 63576024842, 63611301095, 63645971045, 63680034613, 63713491715, 63746342260, 63778586152,
  63810223286, 63841253550, 63871676826, 63901492986, 63930701894, 63959303403, 63987297378, 64014683690, 64041462224, 64067632875,
  64093195547, 64118150152, 64142496611, 64166234853, 64189364814, 64211886438, 64233799677, 64255104490, 64275800844, 64295888712,
  64315368074, 64334238918, 64352501238, 64370155033, 64387200310, 64403637082, 64419465368, 64434685192, 64449296585, 64463299582,
  64476694224, 64489480560, 64501658642, 64513228529, 64524190282, 64534543969, 64544289662, 64553427437, 64561957375, 64569879560,
  64577194081, 64583901030, 64590000503, 64595492601, 64600377426, 64604655085, 64608325687, 64611389347, 64613846180, 64615696306,
  64616939845, 64617576921, 64617607664, 64617032202, 64615850666, 64614063189, 64611669906, 64608670954, 64605066471, 64600856597,
  64596041473, 64590621242, 64584596047, 64577966032, 64570731344, 64562892128, 64554448531, 64545400699, 64535748780, 64525492922,
  64514633272, 64503169978, 64491103186, 64478433043, 64465159695, 64451283288, 64436803967, 64421721875, 64406037155, 64389749949,
  64372860396, 64355368635, 64337274803, 64318579035, 64299281464, 64279382222, 64258881440, 64237779253, 64216075794, 64193771191,
  64170865570, 64147359053, 64123251759, 64098543804, 64073235297, 64047326349, 64020817066, 63993707548, 63965997891, 63937688186,
  63908778520, 63879268973, 63849159620, 63818450532, 63787141773, 63755233402, 63722725471, 63689618026, 63655911107, 63621604747,
  63586698972, 63551193804, 63515089257, 63478385337, 63441082043, 63403179366, 63364677287, 63325575781, 63285874813, 63245574339,
  63204674306, 63163174651, 63121075302, 63078376177, 63035077182, 62991178214, 62946679160, 62901579895, 62855880282, 62809580172,
  62762679404, 62715177804, 62667075186, 62618371348, 62569066078, 62519159147, 62468650312, 62417539315, 62365825883, 62313509725,
  62260590536, 62207067992, 62152941752, 62098211456, 62042876725, 61986937162, 61930392347, 61873241842, 61815485185, 61757121893,
  61698151458, 61638573349, 61578387007, 61517591848, 61456187259, 61394172599, 61331547196, 61268310346, 61204461313, 61139999323,
  61074923567, 61009233196, 60942927319, 60876005002, 60808465262, 60740307067, 60671529332, 60602130912, 60532110599, 60461467117,
  60390199113, 60318305150, 60245783696, 60172633111, 60098851622, 60024440659, 59949401634, 59873736301, 59797446566, 59720533767,
  59642999224, 59564844213, 59486070017, 59406677901, 59326669111, 59246044875, 59164806376, 59082954804, 59000491332, 58917417113,
  58833733283, 58749440931, 58664541102, 58579034876, 58492923368, 58406207565, 58318888409, 58230966933, 58142444124, 58053320977,
  57963598610, 57873277923, 57782359769, 57690845011, 57598734551, 57506029212, 57412729800, 57318837100, 57224351879, 57129274885,
  57033606875, 56937348588, 56840500713, 56743063918, 56645038883, 56546426269, 56447226779, 56347441033, 56247069536, 56146112836,
  56044571462, 55942446473, 55839737896, 55736446230, 55632571954, 55528115526, 55423077382, 55317457939, 55211257591, 55104476712,
  54997115619, 54889174642, 54780654091, 54671554252, 54561875389, 54451617746, 54340781505, 54229366865, 54117374000, 54004803062,
  53891654179, 53777927419, 53663622863, 53548740568, 53433280569, 53317242874, 53200627469, 53083434312, 52965663339, 52847314417,
  52728387430, 52608882236, 52488798666, 52368136524, 52246895588, 52125076124, 52002678799, 51879703210, 51756149012, 51632015743,
  51507302911, 51382010085, 51256136712, 51129682209, 51002646519, 50875028992, 50746828944, 50618045658, 50488678384, 50358726338,
  50228188701, 50097064719, 49965353500, 49833054116, 49700165602, 49566687059, 49432617443, 49297955671, 49162700728, 49026851447,
  48890406957, 48753366117, 48615727627, 48477490140, 48338652262, 48199212554, 48059169648, 47918522003, 47777268027, 47635406075,
  47492934447, 47349851520, 47206155481, 47061844457, 46916916514, 46771369858, 46625202533, 46478412210, 46330996813, 46182954122,
  46034281711, 45884977321, 45735038352, 45584462427, 45433246746, 45281388649, 45128885323, 44975733849, 44821931231, 44667474347,
  44512359945, 44356584679, 44200145084, 44043037572, 43885258435, 43726803797, 43567669780, 43407852204, 43247346726, 43086148830,
  42924253816, 42761656787, 42598352641, 42434336048, 42269601441, 42104142997, 41937954681, 41771030070, 41603362416, 41434944613,
  41265769165, 41095828143, 40925113143, 40753615229, 40581324895, 40408231915, 40234325293, 40059593137, 39884022506, 39707599216,
  39530307557, 39352129938, 39173046357, 38993032742, 38812631326, 38631840369, 38450719710, 38269296595, 38087476603, 37905257931,
  37722634490, 37539608705, 37356178717, 37172342646, 36988098591, 36803440245, 36618370059, 36432886072, 36246986303, 36060668750,
  35873926867, 35686754025, 35499157266, 35311143717, 35122692767, 34933797557, 34744474634, 34554717107, 34364527515, 34173927547,
  33982881428, 33791382014, 33599431797, 33407038204, 33214189030, 33020881845, 32827114181, 32632883560, 32438187462, 32243028442,
  32047403950, 31851306233, 31654732635, 31457685744, 31260162871, 31062171937, 30863699559, 30664726751, 30465261451, 30265300776,
  30064935419, 29863991076, 29662548030, 29460603266, 29258153729, 29055196320, 28851727898, 28647745278, 28443245231, 28238218578,
  28032667904, 27826589837, 27619980956, 27412837791, 27205156818, 26996928271, 26788154720, 26578832479, 26368957819, 26158526927,
  25947529478, 25735968027, 25523838605, 25311137152, 25097859556, 24884001638, 24669559149, 24454527769, 24238896179, 24022666847,
  23805835230, 23588396704, 23370346564, 23151680023, 22932479982, 22712814814, 22492503175, 22271554671, 22049949017, 21827680707,
  21604759523, 21381164369, 21156889446, 20932023864, 20706466424, 20480210938, 20253251123, 20025580534, 19797192608, 19568080660,
  19338254979, 19107691395, 18876382777, 18644321801, 18411519013, 18177948724, 17943603134, 17708492942, 17472591200, 17235947090,
  16998513743, 16760262892, 16521185520, 16281272338, 16040513838, 15798921117, 15556463251, 15313129945, 15068910644, 14823794454,
  14577792671, 14330871265, 14083018364, 13834221762, 13584503184, 13333833461, 13082147192, 12829484905, 12575820107, 12321115661,
  12065397404, 11808605152, 11550774304, 11291830438, 11031794728, 10770638353, 10508340460, 10244885106, 9980247984, 9714403581,
  9447332961, 9179012449, 8909417503, 8638524351, 8366300633, 8092742260, 7817793845, 7541423497, 7263597592, 6984280324,
  6703433421, 6421017017, 6136987465, 5851299237, 5563902882, 5274756827, 4983789068, 4690937649, 4396135362, 4099308481,
  3800376080, 3499249458, 3195829728, 2890010940, 2581661521, 2270639909, 1956783235, 1639900889, 1319768919, 996113515,
  668599317, 336798697, 0]

private def c170_out : List Nat :=
[0, 278772901, 556944977, 834516195, 1111486525, 1387855934, 1663624391, 1938791865, 2213358324, 2487323737,
  2760688073, 3033451302, 3305613392, 3577174313, 3848134034, 4118492524, 4388249754, 4657405693, 4925960311, 5193913577,
  5461265462, 5728015937, 5994164971, 6259712535, 6524658600, 6789003136, 7052746115, 7315887507, 7578427283, 7840365415,
  8101701874, 8362436631, 8622569658, 8882100927, 9141030409, 9399358077, 9657083903, 9914207858, 10170729916, 10426650049,
  10681968229, 10936684429, 11190798623, 11444310783, 11697220882, 11949528894, 12201234792, 12452338549, 12702840139, 12952739536,
  13202036714, 13450731647, 13698824309, 13946314675, 14193202718, 14439488414, 14685171736, 14930252660, 15174731160, 15418607212,
  15661880790, 15904551870, 16146620427, 16388086437, 16628949875, 16869210716, 17108868937, 17347924513, 17586377420, 17824227634,
  18061475131, 18298119887, 18534161878, 18769601081, 19004437472, 19238671028, 19472301725, 19705329540, 19937754449, 20169576429,
  20400795457, 20631411509, 20861424562, 21090834593, 21319641579, 21547845497, 21775446324, 22002444037, 22228838612, 22454630027,
  22679818259, 22904403285, 23128385082, 23351763627, 23574538897, 23796710869, 24018279521, 24239244829, 24459606771, 24679365325,
  24898520467, 25117072175, 25335020426, 25552365198, 25769106468, 25985244214, 26200778413, 26415709043, 26630036082, 26843759507,
  27056879296, 27269395427, 27481307878, 27692616626, 27903321650, 28113422928, 28322920438, 28531814158, 28740104067, 28947790143,
  29154872365, 29361350711, 29567225160, 29772495691, 29977162282, 30181224913, 30384683563, 30587538211, 30789788837, 30991435420,
  31192477940, 31392916376, 31592750709, 31791980919, 31990606986, 32188628890, 32386046612, 32582860132, 32779069432, 32974674492,
  33169675294, 33364071819, 33557864049, 33751051966, 33943635551, 34135614787, 34326989656, 34517760140, 34707926222, 34897487886,
  35086445114, 35274797890, 35462546197, 35649690019, 35836229340, 36022164145, 36207494417, 36392220142, 36576341305, 36759857890,
  36942769883, 37125077270, 37306780037, 37487878169, 37668371653, 37848260476, 38027544625, 38206224086, 38384298848, 38561768897,
  38738634222, 38914894810, 39090550651, 39265601732, 39440048043, 39613889573, 39787126311, 39959758247, 40131785370, 40303207671,
  40474025141, 40644237770, 40813845548, 40982848467, 41151246519, 41319039695, 41486227987, 41652811387, 41818789888, 41984163482,
  42148932161, 42313095919, 42476654749, 42639608645, 42801957600, 42963701609, 43124840665, 43285374763, 43445303897, 43604628061,
  43763347251, 43921461461, 44078970687, 44235874924, 44392174168, 44547868414, 44702957658, 44857441895, 45011321122, 45164595335,
  45317264530, 45469328703, 45620787850, 45771641968, 45921891054, 46071535103, 46220574112, 46369008078, 46516836997, 46664060865,
  46810679679, 46956693436, 47102102131, 47246905761, 47391104321, 47534697808, 47677686217, 47820069544, 47961847785, 48103020935,
  48243588988, 48383551940, 48522909785, 48661662517, 48799810130, 48937352617, 49074289971, 49210622185, 49346349252, 49481471163,
  49615987909, 49749899481, 49883205869, 50015907062, 50148003049, 50279493818, 50410379356, 50540659649, 50670334683, 50799404444,
  50927868916, 51055728083, 51182981929, 51309630438, 51435673592, 51561111375, 51685943768, 51810170755, 51933792317, 52056808437,
  52179219096, 52301024277, 52422223962, 52542818133, 52662806772, 52782189862, 52900967386, 53019139326, 53136705665, 53253666387,
  53370021475, 53485770914, 53600914687, 53715452780, 53829385177, 53942711865, 54055432829, 54167548056, 54279057534, 54389961250,
  54500259192, 54609951349, 54719037711, 54827518268, 54935393010, 55042661929, 55149325017, 55255382267, 55360833672, 55465679227,
  55569918926, 55673552766, 55776580742, 55879002852, 55980819094, 56082029467, 56182633970, 56282632604, 56382025370, 56480812270,
  56578993306, 56676568482, 56773537803, 56869901274, 56965658901, 57060810691, 57155356651, 57249296790, 57342631118, 57435359644,
  57527482380, 57618999337, 57709910528, 57800215966, 57889915665, 57979009641, 58067497908, 58155380484, 58242657385, 58329328630,
  58415394237, 58500854225, 58585708615, 58669957427, 58753600682, 58836638403, 58919070613, 59000897334, 59082118591, 59162734409,
  59242744813, 59322149828, 59400949481, 59479143799, 59556732810, 59633716541, 59710095021, 59785868279, 59861036344, 59935599246,
  60009557015, 60082909682, 60155657277, 60227799831, 60299337375, 60370269941, 60440597560, 60510320264, 60579438085, 60647951055,
  60715859205, 60783162567, 60849861173, 60915955055, 60981444244, 61046328771, 61110608668, 61174283965, 61237354692, 61299820880,
  61361682558, 61422939755, 61483592500, 61543640821, 61603084746, 61661924300, 61720159510, 61777790401, 61834816997, 61891239321,
  61947057396, 62002271242, 62056880880, 62110886328, 62164287603, 62217084722, 62269277700, 62320866550, 62371851283, 62422231909,
  62472008436, 62521180871, 62569749218, 62617713479, 62665073654, 62711829742, 62757981737, 62803529634, 62848473422, 62892813090,
  62936548623, 62979680003, 63022207210, 63064130219, 63105449004, 63146163534, 63186273774, 63225779687, 63264681231, 63302978360,
  63340671023, 63377759166, 63414242730, 63450121650, 63485395857, 63520065276, 63554129827, 63587589423, 63620443972, 63652693375,
  63684337525, 63715376310, 63745809608, 63775637290, 63804859217, 63833475242, 63861485226, 63888889039, 63915686563, 63941877691,
  63967462326, 63992440377, 64016811763, 64040576410, 64063734253, 64086285233, 64108229300, 64129566411, 64150296530, 64170419628,
  64189935683, 64208844680, 64227146610, 64244841471, 64261929266, 64278410007, 64294283709, 64309550394, 64324210090, 64338262830,
  64351708653, 64364547605, 64376779735, 64388405099, 64399423756, 64409835771, 64419641214, 64428840158, 64437432680, 64445418862,
  64452798790, 64459572554, 64465740247, 64471301966, 64476257812, 64480607888, 64484352301, 64487491162, 64490024584, 64491952683,
  64493275577, 64493993387, 64494106239, 64493614259, 64492517575, 64490816317, 64488510617, 64485600609, 64482086427, 64477968209,
  64473246093, 64467920219, 64461990726, 64455457756, 64448321452, 64440581956, 64432239412, 64423293964, 64413745756, 64403594933,
  64392841639, 64381486018, 64369528213, 64356968369, 64343806628, 64330043132, 64315678024, 64300711443, 64285143529, 64268974421,
  64252204255, 64234833167, 64216861290, 64198288756, 64179115695, 64159342234, 64138968503, 64117994633, 64096420753, 64074246989,
  64051473463, 64028100294, 64004127598, 63979555486, 63954384066, 63928613444, 63902243723, 63875275000, 63847707367, 63819540913,
  63790775720, 63761411866, 63731449423, 63700888458, 63669729031, 63637971198, 63605615008, 63572660504, 63539107722, 63504956692,
  63470207437, 63434859974, 63398914315, 63362370463, 63325228413, 63287488152, 63249149659, 63210212905, 63170677852, 63130544452,
  63089812649, 63048482376, 63006553558, 62964026109, 62920899933, 62877174924, 62832850964, 62787927925, 62742405667, 62696284037,
  62649562872, 62602241993, 62554321211, 62505800323, 62456679111, 62406957343, 62356634773, 62305711140, 62254186167, 62202059560,
  62149331011, 62096000192, 62042066758, 61987530347, 61932390577, 61876647046, 61820299332, 61763346992, 61705789563, 61647626557,
  61588857463, 61529481746, 61469498845, 61408908172, 61347709111, 61285901018, 61223483217, 61160455001, 61096815630, 61032564328,
  60967700282, 60902222639, 60836130506, 60769422944, 60702098968, 60634157543, 60565597579, 60496417929, 60426617382, 60356194658,
  60285148401, 60213477171, 60141179433, 60068253543, 59994697725, 59920513404, 59845701985, 59770265218, 59694205001, 59617522668,
  59540219533, 59462296867, 59383755947, 59304598033, 59224824365, 59144436165, 59063434611, 58981820889, 58899596165, 58816761588,
  58733318288, 58649267349, 58564609811, 58479346748, 58393479270, 58307008360, 58219934954, 58132260080, 58043984720, 57955109865,
  57865636627, 57775565901, 57684898536, 57593635389, 57501777357, 57409325260, 57316279898, 57222642052, 57128412483, 57033591935,
  56938181160, 56842180893, 56745591817, 56648414597, 56550649909, 56452298408, 56353360792, 56253837678, 56153729566, 56053037000,
  55951760503, 55849901131, 55747458906, 55644434323, 55540827857, 55436639961, 55331871068, 55226521589, 55120591915, 55014082416,
  54906993404, 54799325206, 54691078126, 54582252447, 54472848430, 54362866314, 54252306277, 54141168514, 54029453195, 53917160468,
  53804290458, 53690843228, 53576818855, 53462217394, 53347038874, 53231283300, 53114950654, 52998040891, 52880553942, 52762489672,
  52643847960, 52524628660, 52404831600, 52284456581, 52163503377, 52041972250, 51919863864, 51797177812, 51673913745, 51550071198,
  51425649676, 51300648745, 51175067848, 51048906397, 50922164334, 50794841004, 50666935720, 50538447762, 50409376377, 50279720777,
  50149480140, 50018653709, 49887240588, 49755239847, 49622650516, 49489471694, 49355702334, 49221341349, 49086387722, 48950840283,
  48814698157, 48677960201, 48540625110, 48402691535, 48264158080, 48125023301, 47985285828, 47844944118, 47703996575, 47562441551,
  47420277343, 47277502326, 47134114683, 46990112539, 46845493957, 46700257140, 46554400129, 46407920593, 46260816453, 46113085485,
  45964725261, 45815733520, 45666107658, 45515845296, 45364943631, 45213400001, 45061211590, 44908375476, 44754888661, 44600748021,
  44445950300, 44290492150, 44134370104, 43977580570, 43820119838, 43661984030, 43503169266, 43343671362, 43183485973, 43022608581,
  42861034484, 42698758783, 42535776372, 42372081919, 42207669855, 42042534354, 41876669379, 41710068505, 41542724981, 41374631700,
  41205781162, 41036165437, 40865776118, 40694604268, 40522640377, 40349874218, 40176294792, 40001890205, 39826647514, 39650552533,
  39473589549, 39295740970, 39116986791, 38937302938, 38757231284, 38576770089, 38395979192, 38214885839, 38033395609, 37851506699,
  37669213020, 37486516997, 37303416771, 37119910462, 36935996169, 36751667585, 36566927161, 36381772936, 36196202929, 36010215138,
  35823803017, 35636959937, 35449692940, 35262009153, 35073887965, 34885322517, 34696329356, 34506901591, 34317041761, 34126771555,
  33936055198, 33744885546, 33553265091, 33361201260, 33168681848, 32975704425, 32782266523, 32588365664, 32393999328, 32199170070,
  32003875340, 31808107385, 31611863549, 31415146420, 31217953310, 31020292138, 30822149523, 30623506477, 30424370940, 30224740027,
  30024704432, 29824089851, 29622976567, 29421361565, 29219241790, 29016614143, 28813475483, 28609822625, 28405652340, 28200955450,
  27995734538, 27789986233, 27583707114, 27376893711, 27169542500, 26961643716, 26753199927, 26544207448, 26334662550, 26124561420,
  25913893733, 25702662044, 25490862384, 25278490694, 25065542861, 24852014705, 24637901978, 24423200360, 24207898532, 23991998962,
  23775497107, 23558388343, 23340667965, 23122331186, 22903460907, 22684125501, 22464143624, 22243524882, 22022248990, 21800310443,
  21577719021, 21354453630, 21130508469, 20905972650, 20680744972, 20454819248, 20228189195, 20000848368, 19772790204, 19544008018,
  19314512099, 19084278277, 18853299422, 18621568209, 18389095183, 18155854656, 17921838828, 17687058398, 17451486418, 17215172070,
  16978068485, 16740147396, 16501399787, 16261816368, 16021387630, 15780124671, 15537996567, 15294993023, 15051103484, 14806317056,
  14560645035, 14314053391, 14066530252, 13818063412, 13568674596, 13318334636, 13066978129, 12814645605, 12561310569, 12306935885,
  12051547390, 11795084900, 11537583814, 11278969710, 11019263762, 10758437149, 10496469018, 10233343427, 9969036068, 9703521427,
  9436780570, 9168789821, 8899524637, 8628961247, 8357067292, 8083838681, 7809220028, 7533179442, 7255683299, 6976695793,
  6696178652, 6414092011, 6130392222, 5845033756, 5557967163, 5269150870, 4978512873, 4685991216, 4391518691, 4095021572,
  3796418933, 3495622073, 3192532106, 2887043080, 2579023423, 2268331574, 1954804662, 1638252078, 1318449870, 995124228,
  667939792, 336468934, 0]

private def c171_out : List Nat :=
[0, 276101028, 551605828, 826514384, 1100826680, 1374542701, 1647662431, 1920185854, 2192112955, 2463443719,
  2734178130, 3004316173, 3273857833, 3542803095, 3811151943, 4078904363, 4346060340, 4612619858, 4878582903, 5143949461,
  5408719516, 5672893054, 5936470060, 6199450520, 6461834420, 6723621745, 6984812481, 7245406614, 7505404129, 7764805013,
  8023609252, 8281816832, 8539427738, 8796441958, 9052859477, 9308680282, 9563904359, 9818531695, 10072562277, 10325996091,
  10578833124, 10831073363, 11082716795, 11333763406, 11584213184, 11834066116, 12083322189, 12331981390, 12580043706, 12827509125,
  13074377634, 13320649221, 13566323873, 13811401578, 14055882324, 14299766098, 14543052888, 14785742682, 15027835467, 15269331232,
  15510229964, 15750531652, 15990236283, 16229343846, 16467854328, 16705767718, 16943084004, 17179803174, 17415925216, 17651450118,
  17886377869, 18120708457, 18354441870, 18587578096, 18820117123, 19052058940, 19283403535, 19514150896, 19744301011, 19973853868,
  20202809455, 20431167760, 20658928772, 20886092478, 21112658866, 21338627924, 21563999640, 21788774002, 22012950998, 22236530616,
  22459512843, 22681897667, 22903685076, 23124875058, 23345467600, 23565462690, 23784860315, 24003660463, 24221863122, 24439468279,
  24656475921, 24872886037, 25088698613, 25303913638, 25518531098, 25732550982, 25945973276, 26158797969, 26371025047, 26582654499,
  26793686312, 27004120473, 27213956970, 27423195791, 27631836923, 27839880354, 28047326071, 28254174063, 28460424317, 28666076821,
  28871131563, 29075588531, 29279447712, 29482709095, 29685372668, 29887438420, 30088906338, 30289776411, 30490048627, 30689722975,
  30888799444, 31087278022, 31285158698, 31482441461, 31679126300, 31875213204, 32070702162, 32265593164, 32459886199, 32653581257,
  32846678328, 33039177401, 33231078467, 33422381515, 33613086536, 33803193521, 33992702460, 34181613344, 34369926163, 34557640909,
  34744757573, 34931276147, 35117196622, 35302518989, 35487243241, 35671369370, 35854897368, 36037827227, 36220158940, 36401892500,
  36583027900, 36763565133, 36943504192, 37122845071, 37301587763, 37479732263, 37657278565, 37834226663, 38010576551, 38186328224,
  38361481677, 38536036905, 38709993904, 38883352668, 39056113194, 39228275477, 39399839514, 39570805300, 39741172833, 39910942108,
  40080113123, 40248685874, 40416660359, 40584036575, 40750814519, 40916994189, 41082575583, 41247558699, 41411943535, 41575730089,
  41738918360, 41901508347, 42063500048, 42224893462, 42385688588, 42545885425, 42705483973, 42864484231, 43022886198, 43180689874,
  43337895259, 43494502352, 43650511153, 43805921662, 43960733879, 44114947803, 44268563435, 44421580775, 44573999823, 44725820579,
  44877043042, 45027667213, 45177693092, 45327120678, 45475949972, 45624180973, 45771813681, 45918848095, 46065284215, 46211122040,
  46356361569, 46501002801, 46645045735, 46788490369, 46931336702, 47073584731, 47215234454, 47356285869, 47496738973, 47636593762,
  47775850233, 47914508382, 48052568204, 48190029694, 48326892847, 48463157657, 48598824117, 48733892221, 48868361960, 49002233326,
  49135506309, 49268180900, 49400257087, 49531734859, 49662614204, 49792895109, 49922577560, 50051661544, 50180147045, 50308034049,
  50435322540, 50562012503, 50688103922, 50813596780, 50938491061, 51062786749, 51186483827, 51309582279, 51432082087, 51553983235,
  51675285707, 51795989485, 51916094554, 52035600897, 52154508498, 52272817341, 52390527410, 52507638690, 52624151166, 52740064824,
  52855379649, 52970095627, 53084212744, 53197730987, 53310650344, 53422970803, 53534692352, 53645814979, 53756338675, 53866263429,
  53975589232, 54084316075, 54192443949, 54299972847, 54406902763, 54513233689, 54618965621, 54724098553, 54828632481, 54932567401,
  55035903311, 55138640208, 55240778091, 55342316959, 55443256813, 55543597653, 55643339481, 55742482299, 55841026110, 55938970918,
  56036316727, 56133063543, 56229211372, 56324760220, 56419710095, 56514061006, 56607812962, 56700965972, 56793520047, 56885475199,
  56976831439, 57067588780, 57157747236, 57247306820, 57336267548, 57424629435, 57512392497, 57599556751, 57686122215, 57772088907,
  57857456845, 57942226049, 58026396539, 58109968336, 58192941460, 58275315934, 58357091779, 58438269019, 58518847677, 58598827776,
  58678209341, 58756992397, 58835176969, 58912763083, 58989750764, 59066140039, 59141930935, 59217123479, 59291717698, 59365713620,
  59439111272, 59511910682, 59584111879, 59655714890, 59726719744, 59797126468, 59866935091, 59936145642, 60004758148, 60072772637,
  60140189137, 60207007676, 60273228281, 60338850979, 60403875797, 60468302761, 60532131897, 60595363231, 60657996787, 60720032590,
  60781470663, 60842311030, 60902553712, 60962198731, 61021246108, 61079695862, 61137548012, 61194802576, 61251459569, 61307519008,
  61362980906, 61417845276, 61472112129, 61525781476, 61578853324, 61631327680, 61683204550, 61734483936, 61785165840, 61835250261,
  61884737196, 61933626641, 61981918589, 62029613030, 62076709952, 62123209341, 62169111180, 62214415448, 62259122123, 62303231180,
  62346742589, 62389656318, 62431972331, 62473690589, 62514811049, 62555333664, 62595258383, 62634585151, 62673313908, 62711444590,
  62748977127, 62785911445, 62822247465, 62857985101, 62893124262, 62927664850, 62961606762, 62994949888, 63027694109, 63059839300,
  63091385326, 63122332045, 63152679305, 63182426963, 63211574885, 63240122945, 63268071029, 63295419033, 63322166862, 63348314430,
  63373861657, 63398808471, 63423154808, 63446900611, 63470045831, 63492590425, 63514534358, 63535877601, 63556620132, 63576761935,
  63596303001, 63615243326, 63633582913, 63651321771, 63668459915, 63684997364, 63700934143, 63716270282, 63731005818, 63745140793,
  63758675253, 63771609251, 63783942842, 63795676086, 63806809049, 63817341799, 63827274410, 63836606958, 63845339523, 63853472190,
  63861005047, 63867938185, 63874271699, 63880005685, 63885140245, 63889675483, 63893611505, 63896948420, 63899686340, 63901825378,
  63903365652, 63904307281, 63904650386, 63904395088, 63903541511, 63902089781, 63900040025, 63897392371, 63894146949, 63890303889,
  63885863323, 63880825384, 63875190204, 63868957918, 63862128660, 63854702564, 63846679764, 63838060396, 63828844594, 63819032492,
  63808624224, 63797619924, 63786019724, 63773823757, 63761032153, 63747645043, 63733662556, 63719084820, 63703911961, 63688144103,
  63671781369, 63654823880, 63637271755, 63619125111, 63600384066, 63581048740, 63561119251, 63540595713, 63519478238, 63497766932,
  63475461901, 63452563244, 63429071058, 63404985437, 63380306473, 63355034251, 63329168852, 63302710353, 63275658825, 63248014334,
  63219776940, 63190946699, 63161523660, 63131507866, 63100899356, 63069698160, 63037904303, 63005517804, 62972538674, 62938966920,
  62904802541, 62870045529, 62834695867, 62798753532, 62762218491, 62725090703, 62687370119, 62649056680, 62610150319, 62570650959,
  62530558513, 62489872884, 62448593965, 62406721639, 62364255778, 62321196243, 62277542883, 62233295536, 62188454027, 62143018168,
  62096987759, 62050362586, 62003142423, 61955327027, 61906916143, 61857909499, 61808306809, 61758107771, 61707312066, 61655919358,
  61603929294, 61551341501, 61498155590, 61444371150, 61389987751, 61335004942, 61279422252, 61223239186, 61166455225, 61109069827,
  61051082424, 60992492421, 60933299196, 60873502099, 60813100448, 60752093530, 60690480600, 60628260878, 60565433545, 60501997746,
  60437952583, 60373297114, 60308030351, 60242151257, 60175658741, 60108551654, 60040828785, 59972488854, 59903530506, 59833952303,
  59763752713, 59692930096, 59621482682, 59549411867, 59476719029, 59403405527, 59329473063, 59254923488, 59179758090, 59103978138,
  59027584860, 58950579489, 58872963241, 58794737313, 58715902885, 58636461093, 58556413080, 58475759972, 58394502875, 58312642879,
  58230181027, 58147118319, 58063455790, 57979194510, 57894335423, 57808879427, 57722827511, 57636180619, 57548939703, 57461105837,
  57372679880, 57283662643, 57194054948, 57103857655, 57013071547, 56921697390, 56829735930, 56737187893, 56644053988, 56550334934,
  56456031431, 56361144130, 56265673661, 56169620667, 56072985771, 55975769639, 55877972854, 55779595885, 55680639246, 55581103429,
  55480989454, 55380297317, 55279027483, 55177180396, 55074756479, 54971756136, 54868179750, 54764027682, 54659300273, 54553997807,
  54448120584, 54341668880, 54234642950, 54127043029, 54018869327, 53910121998, 53800801210, 53690907107, 53580439812, 53469399423,
  53357785979, 53245599533, 53132840114, 53019507728, 52905602356, 52791123955, 52676072458, 52560447772, 52444249740, 52327478219,
  52210133040, 52092214009, 51973720905, 51854653480, 51735011974, 51614797023, 51494008200, 51372645137, 51250707349, 51128194322,
  51005105602, 50881440614, 50757198753, 50632379938, 50506983498, 50381008728, 50254454891, 50127321217, 49999606902, 49871311108,
  49742433061, 49612971850, 49482926530, 49352296116, 49221079692, 49089276196, 48956884528, 48823903656, 48690332397, 48556169861,
  48421414892, 48286066173, 48150122342, 48013581993, 47876443670, 47738705992, 47600367404, 47461426301, 47321881025, 47181729864,
  47040971183, 46899603156, 46757623900, 46615031470, 46471824060, 46327999705, 46183556067, 46038491061, 45892802458, 45746487824,
  45599544892, 45451971055, 45303763930, 45154920710, 45005438731, 44855315174, 44704547116, 44553131557, 44401065373, 44248345308,
  44094968016, 43940930030, 43786227762, 43630857504, 43474815381, 43318097518, 43160699737, 43002617699, 42843846894, 42684382628,
  42524220011, 42363353949, 42201779121, 42039489973, 41876480693, 41712745260, 41548277268, 41383069984, 41217116324, 41050408813,
  40882939546, 40714700146, 40545681707, 40375874755, 40205269102, 40033853792, 39861616981, 39688545779, 39514626061, 39339842185,
  39164176638, 38987609510, 38810116844, 38632238109, 38453971573, 38275315496, 38096329717, 37917041481, 37737356368, 37557272575,
  37376784013, 37195893108, 37014598000, 36832896808, 36650787632, 36468264165, 36285328858, 36101979751, 35918214861, 35734032187,
  35549425184, 35364387221, 35178925342, 34993046673, 34806730602, 34619970271, 34432782228, 34245159580, 34057104867, 33868639779,
  33679728540, 33490364006, 33300548668, 33110289955, 32919575661, 32728403356, 32536770571, 32344674829, 32152113611, 31959089470,
  31765599858, 31571637021, 31377198303, 31182286292, 30986898299, 30791042245, 30594704747, 30397866818, 30200536398, 30002710603,
  29804480125, 29605670661, 29406362494, 29206552610, 29006237952, 28805415423, 28604081881, 28402234141, 28199868973, 27996977200,
  27793561405, 27589618217, 27385144215, 27180135929, 26974589835, 26768496168, 26561857496, 26354670134, 26146930353, 25938634341,
  25729771771, 25520345199, 25310350656, 25099784083, 24888641367, 24676918328, 24464610719, 24251714219, 24038217508, 23824123055,
  23609426317, 23394122670, 23178207409, 22961675748, 22744610587, 22527080299, 22308903539, 22090089914, 21870619140, 21650485710,
  21429699405, 21208239131, 20986099088, 20763368386, 20539945826, 20315825220, 20091000285, 19865464576, 19639211529, 19412234460,
  19184543658, 18956114953, 18726941215, 18497015119, 18266347211, 18034911801, 17802701090, 17569725777, 17335958914, 17101449683,
  16866151215, 16630035243, 16393092751, 16155314449, 15916690829, 15677232988, 15436910001, 15195711574, 14953627153, 14710645842,
  14466778938, 14221992411, 13976274389, 13729612667, 13482028969, 13233494126, 12983942737, 12733415330, 12481885411, 12229315845,
  11975732467, 11721075094, 11465379125, 11208570138, 10950669307, 10691647811, 10431484797, 10170164323, 9907662081, 9643952558,
  9379016818, 9112831186, 8845371119, 8576612847, 8306524009, 8035100516, 7762286980, 7488051511, 7212360485, 6935178096,
  6656466072, 6376184548, 6094289876, 5810736528, 5525475052, 5238463876, 4949630997, 4658914457, 4366247049, 4071555047,
  3774757525, 3475765782, 3174480932, 2870797023, 2564582483, 2255695751, 1943973956, 1629226490, 1311229399, 989708875,
  664329557, 334663817, 0]

private def c172_out : List Nat :=
[0, 275313939, 550033736, 824159373, 1097690833, 1370628098, 1642971151, 1914719975, 2185874552, 2456434865,
  2726400897, 2995772631, 3264550049, 3532733135, 3800321872, 4067316244, 4333716233, 4599521823, 4864732998, 5129349741,
  5393372035, 5656799865, 5919633214, 6181872066, 6443516405, 6704566215, 6965021481, 7224882186, 7484148315, 7742819852,
  8000896782, 8258379089, 8515266758, 8771559773, 9027258119, 9282361781, 9536870745, 9790784995, 10044104516, 10296829293,
  10548959312, 10800494558, 11051435017, 11301780674, 11551531514, 11800687523, 12049248687, 12297214992, 12544586424, 12791362968,
  13037544611, 13283131338, 13528123136, 13772519991, 14016321889, 14259528817, 14502140760, 14744157706, 14985579640, 15226406550,
  15466638421, 15706275241, 15945316996, 16183763673, 16421615258, 16658871739, 16895533102, 17131599333, 17367070420, 17601946349,
  17836227108, 18069912683, 18303003061, 18535498229, 18767398173, 18998702880, 19229412338, 19459526533, 19689045451, 19917969080,
  20146297406, 20374030416, 20601168096, 20827710434, 21053657415, 21279009027, 21503765256, 21727926088, 21951491510, 22174461509,
  22396836071, 22618615182, 22839798829, 23060386998, 23280379676, 23499776849, 23718578504, 23936784626, 24154395202, 24371410219,
  24587829663, 24803653520, 25018881776, 25233514418, 25447551432, 25660992804, 25873838521, 26086088569, 26297742935, 26508801605,
  26719264565, 26929131802, 27138403302, 27347079052, 27555159039, 27762643249, 27969531668, 28175824284, 28381521083, 28586622052,
  28791127178, 28995036447, 29198349847, 29401067365, 29603188988, 29804714704, 30005644499, 30205978361, 30405716278, 30604858237,
  30803404226, 31001354233, 31198708245, 31395466251, 31591628239, 31787194197, 31982164113, 32176537976, 32370315775, 32563497498,
  32756083134, 32948072673, 33139466103, 33330263414, 33520464596, 33710069638, 33899078529, 34087491260, 34275307821, 34462528202,
  34649152394, 34835180387, 35020612172, 35205447740, 35389687082, 35573330189, 35756377053, 35938827666, 36120682019, 36301940104,
  36482601914, 36662667441, 36842136677, 37021009616, 37199286250, 37376966573, 37554050577, 37730538257, 37906429606, 38081724618,
  38256423287, 38430525607, 38604031573, 38776941179, 38949254421, 39120971293, 39292091791, 39462615910, 39632543645, 39801874993,
  39970609949, 40138748509, 40306290670, 40473236428, 40639585780, 40805338723, 40970495253, 41135055368, 41299019064, 41462386340,
  41625157192, 41787331619, 41948909618, 42109891187, 42270276324, 42430065027, 42589257294, 42747853123, 42905852513, 43063255463,
  43220061970, 43376272034, 43531885653, 43686902826, 43841323551, 43995147827, 44148375653, 44301007027, 44453041949, 44604480416,
  44755322428, 44905567983, 45055217080, 45204269717, 45352725892, 45500585604, 45647848850, 45794515629, 45940585938, 46086059775,
  46230937137, 46375218022, 46518902426, 46661990346, 46804481779, 46946376720, 47087675166, 47228377111, 47368482551, 47507991481,
  47646903894, 47785219784, 47922939145, 48060061969, 48196588248, 48332517974, 48467851137, 48602587728, 48736727736, 48870271150,
  49003217958, 49135568147, 49267321703, 49398478612, 49529038859, 49659002429, 49788369306, 49917139473, 50045312914, 50172889612,
  50299869550, 50426252710, 50552039075, 50677228627, 50801821348, 50925817220, 51049216224, 51172018343, 51294223559, 51415831854,
  51536843210, 51657257609, 51777075034, 51896295468, 52014918893, 52132945293, 52250374652, 52367206953, 52483442180, 52599080318,
  52714121352, 52828565267, 52942412050, 53055661686, 53168314162, 53280369466, 53391827586, 53502688510, 53612952227, 53722618726,
  53831687998, 53940160033, 54048034823, 54155312360, 54261992636, 54368075645, 54473561381, 54578449838, 54682741012, 54786434900,
  54889531497, 54992030802, 55093932812, 55195237527, 55295944946, 55396055070, 55495567900, 55594483438, 55692801687, 55790522649,
  55887646329, 55984172732, 56080101864, 56175433731, 56270168340, 56364305698, 56457845815, 56550788699, 56643134361, 56734882811,
  56826034060, 56916588121, 57006545006, 57095904728, 57184667302, 57272832742, 57360401064, 57447372284, 57533746418, 57619523483,
  57704703497, 57789286478, 57873272446, 57956661419, 58039453418, 58121648463, 58203246575, 58284247776, 58364652087, 58444459532,
  58523670132, 58602283912, 58680300895, 58757721104, 58834544565, 58910771301, 58986401338, 59061434701, 59135871415, 59209711505,
  59282954997, 59355601917, 59427652290, 59499106142, 59569963499, 59640224386, 59709888829, 59778956854, 59847428486, 59915303750,
  59982582671, 60049265273, 60115351581, 60180841618, 60245735408, 60310032974, 60373734338, 60436839522, 60499348547, 60561261433,
  60622578200, 60683298867, 60743423453, 60802951974, 60861884447, 60920220886, 60977961306, 61035105719, 61091654137, 61147606571,
  61202963029, 61257723519, 61311888046, 61365456615, 61418429228, 61470805887, 61522586590, 61573771334, 61624360115, 61674352925,
  61723749754, 61772550592, 61820755424, 61868364233, 61915377000, 61961793703, 62007614317, 62052838814, 62097467163, 62141499330,
  62184935277, 62227774962, 62270018341, 62311665365, 62352715981, 62393170131, 62433027755, 62472288786, 62510953153, 62549020780,
  62586491586, 62623365484, 62659642382, 62695322180, 62730404774, 62764890052, 62798777894, 62832068174, 62864760756, 62896855497,
  62928352244, 62959250853, 62989551189, 63019253125, 63048356544, 63076861342, 63104767422, 63132074695, 63158783080, 63184892503,
  63210402898, 63235314206, 63259626375, 63283339361, 63306453124, 63328967634, 63350882866, 63372198801, 63392915427, 63413032737,
  63432550731, 63451469415, 63469788800, 63487508902, 63504629743, 63521151350, 63537073755, 63552396997, 63567121119, 63581246169,
  63594772199, 63607699266, 63620027430, 63631756757, 63642887316, 63653419179, 63663352423, 63672687127, 63681423376, 63689561256,
  63697100857, 63704042273, 63710385600, 63716130937, 63721278387, 63725828054, 63729780045, 63733134469, 63735891440, 63738051072,
  63739613481, 63740578783, 63740947099, 63740718549, 63739893255, 63738471341, 63736452932, 63733838154, 63730627134, 63726819999,
  63722416879, 63717417902, 63711823197, 63705632895, 63698847125, 63691466017, 63683489701, 63674918306, 63665751962, 63655990797,
  63645634940, 63634684518, 63623139658, 63611000485, 63598267123, 63584939696, 63571018325, 63556503130, 63541394229, 63525691739,
  63509395775, 63492506449, 63475023874, 63456948166, 63438279438, 63419017801, 63399163361, 63378716221, 63357676482, 63336044239,
  63313819584, 63291002609, 63267593400, 63243592039, 63218998603, 63193813164, 63168035790, 63141666542, 63114705478, 63087152649,
  63059008101, 63030271874, 63000944003, 62971024515, 62940513431, 62909410767, 62877716532, 62845430728, 62812553352, 62779084393,
  62745023831, 62710371640, 62675127785, 62639292223, 62602864901, 62565845759, 62528234727, 62490031726, 62451236667, 62411849451,
  62371869970, 62331298104, 62290133724, 62248376690, 62206026849, 62163084038, 62119548081, 62075418789, 62030695961, 61985379383,
  61939468827, 61892964051, 61845864799, 61798170801, 61749881769, 61700997402, 61651517381, 61601441371, 61550769020, 61499499956,
  61447633790, 61395170114, 61342108499, 61288448497, 61234189637, 61179331427, 61123873352, 61067814871, 61011155420, 60953894407,
  60896031214, 60837565194, 60778495670, 60718821934, 60658543245, 60597658828, 60536167871, 60474069524, 60411362895, 60348047050,
  60284121009, 60219583742, 60154434166, 60088671142, 60022293468, 59955299875, 59887689020, 59819459477, 59750609726, 59681138142,
  59611042971, 59540325604, 59468987413, 59397029753, 59324453961, 59251261714, 59177454838, 59103034598, 59028002243, 58952358978,
  58876106016, 58799244551, 58721775761, 58643700804, 58565020796, 58485736860, 58405850101, 58325361607, 58244272448, 58162583649,
  58080296190, 57997411087, 57913929392, 57829852031, 57745179883, 57659913920, 57574055068, 57487604261, 57400562556, 57312930794,
  57224709770, 57135900289, 57046503194, 56956519253, 56865949215, 56774793811, 56683053752, 56590729731, 56497822452, 56404332600,
  56310260810, 56215607699, 56120373895, 56024560007, 55928166686, 55831194502, 55733643911, 55635515412, 55536809485, 55437527135,
  55337668346, 55237233571, 55136223241, 55034637768, 54932477543, 54829742937, 54726434299, 54622551959, 54518096190, 54413067280,
  54307465495, 54201291079, 54094544255, 53987225224, 53879334130, 53770871129, 53661836357, 53552229926, 53442051926, 53331302387,
  53219981351, 53108088840, 52995624850, 52882589354, 52768982301, 52654803615, 52540053196, 52424730878, 52308836511, 52192369920,
  52075330902, 51957719230, 51839534649, 51720777389, 51601448075, 51481546274, 51361071612, 51240023599, 51118401715, 50996205502,
  50873434380, 50750087739, 50626165491, 50501666961, 50376591440, 50250938188, 50124706432, 49997895365, 49870504145, 49742531995,
  49613978003, 49484841220, 49355120660, 49224815405, 49093924392, 48962446518, 48830380750, 48697725905, 48564481091, 48430645149,
  48296216763, 48161194573, 48025577171, 47889363103, 47752550988, 47615139274, 47477126356, 47338510579, 47199290233, 47059463685,
  46919029112, 46777984633, 46636328308, 46494058334, 46351172749, 46207669221, 46063545669, 45918799869, 45773429394, 45627431982,
  45480805034, 45333546171, 45185652597, 45037121653, 44887950530, 44738136313, 44587676011, 44436566510, 44284804566, 44132386842,
  43979309884, 43825570116, 43671163843, 43516087205, 43360336339, 43203907084, 43046795117, 42888995944, 42730504890, 42571317085,
  42411427454, 42250830699, 42089521288, 41927493433, 41764741138, 41601258024, 41437037389, 41272072178, 41106354949, 40939877833,
  40772632491, 40604610057, 40435801101, 40266195483, 40095782299, 39924549761, 39752485041, 39579574085, 39405801327, 39231149343,
  39055598324, 38879124438, 38702266188, 38525021868, 38347389747, 38169368085, 37991016721, 37812362901, 37633312204, 37453862827,
  37274008681, 37093752191, 36913091498, 36732024722, 36550549962, 36368660911, 36186360020, 36003645328, 35820514854, 35636966596,
  35452994008, 35268590461, 35083762997, 34898518743, 34712837088, 34526711173, 34340157545, 34153169313, 33965749016, 33777918343,
  33589641519, 33400911400, 33211730478, 33022106180, 32832026301, 32641488411, 32450490042, 32259028716, 32067101913, 31874712188,
  31681856991, 31488528569, 31294724266, 31100446670, 30905693093, 30710471454, 30514768372, 30318564859, 30121868855, 29924677475,
  29727081413, 29528906365, 29330232614, 29131057145, 28931376903, 28731188789, 28530489662, 28329276337, 28127545585, 27925288227,
  27722506848, 27519198076, 27315358490, 27110984620, 26906072942, 26700613690, 26494609434, 26288056488, 26080951123, 25873289526,
  25665061372, 25456269216, 25246909089, 25036976932, 24826468632, 24615380009, 24403706815, 24191444730, 23978582435, 23765122398,
  23551060076, 23336390845, 23121110000, 22905212754, 22688782008, 22471886135, 22254343791, 22036164582, 21817328223, 21597829209,
  21377677320, 21156851462, 20935345834, 20713249548, 20490461403, 20266975212, 20042784692, 19817883398, 19592264767, 19365922114,
  19138865728, 18911071439, 18682532117, 18453240437, 18223206944, 17992405950, 17760829655, 17528488758, 17295356311, 17061481496,
  16826817444, 16591335888, 16355027812, 16117883926, 15879894721, 15641071295, 15401382724, 15160818713, 14919368707, 14677021812,
  14433789324, 14189637213, 13944553607, 13698526300, 13451577017, 13203676590, 12954759616, 12704866624, 12453971121, 12202035970,
  11949087008, 11695064051, 11440002498, 11183827927, 10926561512, 10668174432, 10408645834, 10147959776, 9886091950, 9623016842,
  9358715518, 9093164302, 8826338651, 8558214794, 8288760372, 8017971294, 7745792174, 7472191121, 7197134511, 6920586538,
  6642508930, 6362861821, 6081601564, 5798682631, 5514055571, 5227678811, 4939480347, 4649398223, 4357365231, 4063307645,
  3767144539, 3468787212, 3168136777, 2865087284, 2559507160, 2251254843, 1940167464, 1626054413, 1308691738, 987805629,
  663060726, 334029401, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 922 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 792 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 116930502 117836940 1000000 tailC_130_1024 792 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 702190861382 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    702190861382 * 906438 ^ 250 ≤ 16 * 1000000 ^ 250 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 16 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 922, (runPrimalTours 922 130 1024 250 (gsInitList180 922)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 922) (b := 130) (epsP := 1024) (s_sub_b := 792) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 116930502) (bp := 117836940) (p := 906438) (q := 1000000)
    (D := 1000000000) (A := 702190861382) (B := 16) (t := 250)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 922 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 753) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 922 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 752) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 922 170 44000 1 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 752) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 922 170 44000 15 c169_out = c170_out := by
  have ha0 : runPrimalTours 922 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 922 170 44000 15 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 922 170 44000 t c169_out) (show (15 : Nat) = 14 + 1 from rfl)).trans
      ((runPrimalTours_add 922 170 44000 14 1 c169_out).trans
        ((congrArg (runPrimalTours 922 170 44000 1) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 922 171 44000 6 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 751) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_all : runPrimalTours 922 172 44000 2 c171_out = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 750) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 922 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 922 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) = 274269603 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 922 W14_D_FIN W14_EPS_172 (runCone 922 w14OuterCone c172_out) = 274269603 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 274269603 D24 (35470487 * 35470487) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 922 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 922 922 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 922 922 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 922, (gsSchedUQ24_180 922 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 922 w14OuterStages = (runPrimalTours 922 172 W14_EPS_172 2 (runPrimalTours 922 171 W14_EPS_172 6 (runPrimalTours 922 170 W14_EPS_172 15 (runPrimalTours 922 169 W14_EPS_172 3 (runPrimalTours 922 130 W14_EPS_PRE 250 (gsInitList180 922)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 922 w14OuterStages = (runPrimalTours 922 172 44000 2 (runPrimalTours 922 171 44000 6 (runPrimalTours 922 170 44000 15 (runPrimalTours 922 169 44000 3 (runPrimalTours 922 130 1024 250 (gsInitList180 922)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 922, (runPrimalTours 922 169 44000 3 (runPrimalTours 922 130 1024 250 (gsInitList180 922))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 922, (runPrimalTours 922 170 44000 15 (runPrimalTours 922 169 44000 3 (runPrimalTours 922 130 1024 250 (gsInitList180 922)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 15 h1 r hr
  have h3 : ∀ r ≤ 922, (runPrimalTours 922 171 44000 6 (runPrimalTours 922 170 44000 15 (runPrimalTours 922 169 44000 3 (runPrimalTours 922 130 1024 250 (gsInitList180 922))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 922 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 922) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 922) (le_refl 922)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 922) (le_refl 922)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 274269603 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 922 W14_D_FIN W14_EPS_172
            (runCone 922 w14OuterCone (gsSchedUQ24_180 922 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 922 W14_D_FIN W14_EPS_172 (runCone 922 w14OuterCone c172_out) := hmono_n
      _ = 274269603 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((274269603 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((35470487 * 35470487 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
