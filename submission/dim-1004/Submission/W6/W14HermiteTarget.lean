import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 1004` Hermite Multiplier (`gamma = 74745830 / 10000 = 7474.583000`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 170x23 -> 171x4` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `299280453` (`gamma_exact = 7474.500286 <= 7474.583000`).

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
def W14_GAMMA_NUM : Nat := 74745830
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 170 23 W14_EPS_172
  , .primal 171 4 W14_EPS_172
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
[0, 2533465664, 5061879552, 7585241664, 10103552000, 12616810560, 15125017344, 17628172352, 20126275584, 22619327040,
  25107326720, 27590274624, 30068170752, 32541015104, 35008807680, 37471548480, 39929237504, 42381874752, 44829460224, 47271993920,
  49709475840, 52141905984, 54569284352, 56991610944, 59408885760, 61821108800, 64228280064, 66630399552, 69027467264, 71419483200,
  73806447360, 76188359744, 78565220352, 80937029184, 83303786240, 85665491520, 88022145024, 90373746752, 92720296704, 95061794880,
  97398241280, 99729635904, 102055978752, 104377269824, 106693509120, 109004696640, 111310832384, 113611916352, 115907948544, 118198928960,
  120484857600, 122765734464, 125041559552, 127312332864, 129578054400, 131838724160, 134094342144, 136344908352, 138590422784, 140830885440,
  143066296320, 145296655424, 147521962752, 149742218304, 151957422080, 154167574080, 156372674304, 158572722752, 160767719424, 162957664320,
  165142557440, 167322398784, 169497188352, 171666926144, 173831612160, 175991246400, 178145828864, 180295359552, 182439838464, 184579265600,
  186713640960, 188842964544, 190967236352, 193086456384, 195200624640, 197309741120, 199413805824, 201512818752, 203606779904, 205695689280,
  207779546880, 209858352704, 211932106752, 214000809024, 216064459520, 218123058240, 220176605184, 222225100352, 224268543744, 226306935360,
  228340275200, 230368563264, 232391799552, 234409984064, 236423116800, 238431197760, 240434226944, 242432204352, 244425129984, 246413003840,
  248395825920, 250373596224, 252346314752, 254313981504, 256276596480, 258234159680, 260186671104, 262134130752, 264076538624, 266013894720,
  267946199040, 269873451584, 271795652352, 273712801344, 275624898560, 277531944000, 279433937664, 281330879552, 283222769664, 285109608000,
  286991394560, 288868129344, 290739812352, 292606443584, 294468023040, 296324550720, 298176026624, 300022450752, 301863823104, 303700143680,
  305531412480, 307357629504, 309178794752, 310994908224, 312805969920, 314611979840, 316412937984, 318208844352, 319999698944, 321785501760,
  323566252800, 325341952064, 327112599552, 328878195264, 330638739200, 332394231360, 334144671744, 335890060352, 337630397184, 339365682240,
  341095915520, 342821097024, 344541226752, 346256304704, 347966330880, 349671305280, 351371227904, 353066098752, 354755917824, 356440685120,
  358120400640, 359795064384, 361464676352, 363129236544, 364788744960, 366443201600, 368092606464, 369736959552, 371376260864, 373010510400,
  374639708160, 376263854144, 377882948352, 379496990784, 381105981440, 382709920320, 384308807424, 385902642752, 387491426304, 389075158080,
  390653838080, 392227466304, 393796042752, 395359567424, 396918040320, 398471461440, 400019830784, 401563148352, 403101414144, 404634628160,
  406162790400, 407685900864, 409203959552, 410716966464, 412224921600, 413727824960, 415225676544, 416718476352, 418206224384, 419688920640,
  421166565120, 422639157824, 424106698752, 425569187904, 427026625280, 428479010880, 429926344704, 431368626752, 432805857024, 434238035520,
  435665162240, 437087237184, 438504260352, 439916231744, 441323151360, 442725019200, 444121835264, 445513599552, 446900312064, 448281972800,
  449658581760, 451030138944, 452396644352, 453758097984, 455114499840, 456465849920, 457812148224, 459153394752, 460489589504, 461820732480,
  463146823680, 464467863104, 465783850752, 467094786624, 468400670720, 469701503040, 470997283584, 472288012352, 473573689344, 474854314560,
  476129888000, 477400409664, 478665879552, 479926297664, 481181664000, 482431978560, 483677241344, 484917452352, 486152611584, 487382719040,
  488607774720, 489827778624, 491042730752, 492252631104, 493457479680, 494657276480, 495852021504, 497041714752, 498226356224, 499405945920,
  500580483840, 501749969984, 502914404352, 504073786944, 505228117760, 506377396800, 507521624064, 508660799552, 509794923264, 510923995200,
  512048015360, 513166983744, 514280900352, 515389765184, 516493578240, 517592339520, 518686049024, 519774706752, 520858312704, 521936866880,
  523010369280, 524078819904, 525142218752, 526200565824, 527253861120, 528302104640, 529345296384, 530383436352, 531416524544, 532444560960,
  533467545600, 534485478464, 535498359552, 536506188864, 537508966400, 538506692160, 539499366144, 540486988352, 541469558784, 542447077440,
  543419544320, 544386959424, 545349322752, 546306634304, 547258894080, 548206102080, 549148258304, 550085362752, 551017415424, 551944416320,
  552866365440, 553783262784, 554695108352, 555601902144, 556503644160, 557400334400, 558291972864, 559178559552, 560060094464, 560936577600,
  561808008960, 562674388544, 563535716352, 564391992384, 565243216640, 566089389120, 566930509824, 567766578752, 568597595904, 569423561280,
  570244474880, 571060336704, 571871146752, 572676905024, 573477611520, 574273266240, 575063869184, 575849420352, 576629919744, 577405367360,
  578175763200, 578941107264, 579701399552, 580456640064, 581206828800, 581951965760, 582692050944, 583427084352, 584157065984, 584881995840,
  585601873920, 586316700224, 587026474752, 587731197504, 588430868480, 589125487680, 589815055104, 590499570752, 591179034624, 591853446720,
  592522807040, 593187115584, 593846372352, 594500577344, 595149730560, 595793832000, 596432881664, 597066879552, 597695825664, 598319720000,
  598938562560, 599552353344, 600161092352, 600764779584, 601363415040, 601956998720, 602545530624, 603129010752, 603707439104, 604280815680,
  604849140480, 605412413504, 605970634752, 606523804224, 607071921920, 607614987840, 608153001984, 608685964352, 609213874944, 609736733760,
  610254540800, 610767296064, 611274999552, 611777651264, 612275251200, 612767799360, 613255295744, 613737740352, 614215133184, 614687474240,
  615154763520, 615617001024, 616074186752, 616526320704, 616973402880, 617415433280, 617852411904, 618284338752, 618711213824, 619133037120,
  619549808640, 619961528384, 620368196352, 620769812544, 621166376960, 621557889600, 621944350464, 622325759552, 622702116864, 623073422400,
  623439676160, 623800878144, 624157028352, 624508126784, 624854173440, 625195168320, 625531111424, 625862002752, 626187842304, 626508630080,
  626824366080, 627135050304, 627440682752, 627741263424, 628036792320, 628327269440, 628612694784, 628893068352, 629168390144, 629438660160,
  629703878400, 629964044864, 630219159552, 630469222464, 630714233600, 630954192960, 631189100544, 631418956352, 631643760384, 631863512640,
  632078213120, 632287861824, 632492458752, 632692003904, 632886497280, 633075938880, 633260328704, 633439666752, 633613953024, 633783187520,
  633947370240, 634106501184, 634260580352, 634409607744, 634553583360, 634692507200, 634826379264, 634955199552, 635078968064, 635197684800,
  635311349760, 635419962944, 635523524352, 635622033984, 635715491840, 635803897920, 635887252224, 635965554752, 636038805504, 636107004480,
  636170151680, 636228247104, 636281290752, 636329282624, 636372222720, 636410111040, 636442947584, 636470732352, 636493465344, 636511146560,
  636523776000, 636531353664, 636533879552, 636531353664, 636523776000, 636511146560, 636493465344, 636470732352, 636442947584, 636410111040,
  636372222720, 636329282624, 636281290752, 636228247104, 636170151680, 636107004480, 636038805504, 635965554752, 635887252224, 635803897920,
  635715491840, 635622033984, 635523524352, 635419962944, 635311349760, 635197684800, 635078968064, 634955199552, 634826379264, 634692507200,
  634553583360, 634409607744, 634260580352, 634106501184, 633947370240, 633783187520, 633613953024, 633439666752, 633260328704, 633075938880,
  632886497280, 632692003904, 632492458752, 632287861824, 632078213120, 631863512640, 631643760384, 631418956352, 631189100544, 630954192960,
  630714233600, 630469222464, 630219159552, 629964044864, 629703878400, 629438660160, 629168390144, 628893068352, 628612694784, 628327269440,
  628036792320, 627741263424, 627440682752, 627135050304, 626824366080, 626508630080, 626187842304, 625862002752, 625531111424, 625195168320,
  624854173440, 624508126784, 624157028352, 623800878144, 623439676160, 623073422400, 622702116864, 622325759552, 621944350464, 621557889600,
  621166376960, 620769812544, 620368196352, 619961528384, 619549808640, 619133037120, 618711213824, 618284338752, 617852411904, 617415433280,
  616973402880, 616526320704, 616074186752, 615617001024, 615154763520, 614687474240, 614215133184, 613737740352, 613255295744, 612767799360,
  612275251200, 611777651264, 611274999552, 610767296064, 610254540800, 609736733760, 609213874944, 608685964352, 608153001984, 607614987840,
  607071921920, 606523804224, 605970634752, 605412413504, 604849140480, 604280815680, 603707439104, 603129010752, 602545530624, 601956998720,
  601363415040, 600764779584, 600161092352, 599552353344, 598938562560, 598319720000, 597695825664, 597066879552, 596432881664, 595793832000,
  595149730560, 594500577344, 593846372352, 593187115584, 592522807040, 591853446720, 591179034624, 590499570752, 589815055104, 589125487680,
  588430868480, 587731197504, 587026474752, 586316700224, 585601873920, 584881995840, 584157065984, 583427084352, 582692050944, 581951965760,
  581206828800, 580456640064, 579701399552, 578941107264, 578175763200, 577405367360, 576629919744, 575849420352, 575063869184, 574273266240,
  573477611520, 572676905024, 571871146752, 571060336704, 570244474880, 569423561280, 568597595904, 567766578752, 566930509824, 566089389120,
  565243216640, 564391992384, 563535716352, 562674388544, 561808008960, 560936577600, 560060094464, 559178559552, 558291972864, 557400334400,
  556503644160, 555601902144, 554695108352, 553783262784, 552866365440, 551944416320, 551017415424, 550085362752, 549148258304, 548206102080,
  547258894080, 546306634304, 545349322752, 544386959424, 543419544320, 542447077440, 541469558784, 540486988352, 539499366144, 538506692160,
  537508966400, 536506188864, 535498359552, 534485478464, 533467545600, 532444560960, 531416524544, 530383436352, 529345296384, 528302104640,
  527253861120, 526200565824, 525142218752, 524078819904, 523010369280, 521936866880, 520858312704, 519774706752, 518686049024, 517592339520,
  516493578240, 515389765184, 514280900352, 513166983744, 512048015360, 510923995200, 509794923264, 508660799552, 507521624064, 506377396800,
  505228117760, 504073786944, 502914404352, 501749969984, 500580483840, 499405945920, 498226356224, 497041714752, 495852021504, 494657276480,
  493457479680, 492252631104, 491042730752, 489827778624, 488607774720, 487382719040, 486152611584, 484917452352, 483677241344, 482431978560,
  481181664000, 479926297664, 478665879552, 477400409664, 476129888000, 474854314560, 473573689344, 472288012352, 470997283584, 469701503040,
  468400670720, 467094786624, 465783850752, 464467863104, 463146823680, 461820732480, 460489589504, 459153394752, 457812148224, 456465849920,
  455114499840, 453758097984, 452396644352, 451030138944, 449658581760, 448281972800, 446900312064, 445513599552, 444121835264, 442725019200,
  441323151360, 439916231744, 438504260352, 437087237184, 435665162240, 434238035520, 432805857024, 431368626752, 429926344704, 428479010880,
  427026625280, 425569187904, 424106698752, 422639157824, 421166565120, 419688920640, 418206224384, 416718476352, 415225676544, 413727824960,
  412224921600, 410716966464, 409203959552, 407685900864, 406162790400, 404634628160, 403101414144, 401563148352, 400019830784, 398471461440,
  396918040320, 395359567424, 393796042752, 392227466304, 390653838080, 389075158080, 387491426304, 385902642752, 384308807424, 382709920320,
  381105981440, 379496990784, 377882948352, 376263854144, 374639708160, 373010510400, 371376260864, 369736959552, 368092606464, 366443201600,
  364788744960, 363129236544, 361464676352, 359795064384, 358120400640, 356440685120, 354755917824, 353066098752, 351371227904, 349671305280,
  347966330880, 346256304704, 344541226752, 342821097024, 341095915520, 339365682240, 337630397184, 335890060352, 334144671744, 332394231360,
  330638739200, 328878195264, 327112599552, 325341952064, 323566252800, 321785501760, 319999698944, 318208844352, 316412937984, 314611979840,
  312805969920, 310994908224, 309178794752, 307357629504, 305531412480, 303700143680, 301863823104, 300022450752, 298176026624, 296324550720,
  294468023040, 292606443584, 290739812352, 288868129344, 286991394560, 285109608000, 283222769664, 281330879552, 279433937664, 277531944000,
  275624898560, 273712801344, 271795652352, 269873451584, 267946199040, 266013894720, 264076538624, 262134130752, 260186671104, 258234159680,
  256276596480, 254313981504, 252346314752, 250373596224, 248395825920, 246413003840, 244425129984, 242432204352, 240434226944, 238431197760,
  236423116800, 234409984064, 232391799552, 230368563264, 228340275200, 226306935360, 224268543744, 222225100352, 220176605184, 218123058240,
  216064459520, 214000809024, 211932106752, 209858352704, 207779546880, 205695689280, 203606779904, 201512818752, 199413805824, 197309741120,
  195200624640, 193086456384, 190967236352, 188842964544, 186713640960, 184579265600, 182439838464, 180295359552, 178145828864, 175991246400,
  173831612160, 171666926144, 169497188352, 167322398784, 165142557440, 162957664320, 160767719424, 158572722752, 156372674304, 154167574080,
  151957422080, 149742218304, 147521962752, 145296655424, 143066296320, 140830885440, 138590422784, 136344908352, 134094342144, 131838724160,
  129578054400, 127312332864, 125041559552, 122765734464, 120484857600, 118198928960, 115907948544, 113611916352, 111310832384, 109004696640,
  106693509120, 104377269824, 102055978752, 99729635904, 97398241280, 95061794880, 92720296704, 90373746752, 88022145024, 85665491520,
  83303786240, 80937029184, 78565220352, 76188359744, 73806447360, 71419483200, 69027467264, 66630399552, 64228280064, 61821108800,
  59408885760, 56991610944, 54569284352, 52141905984, 49709475840, 47271993920, 44829460224, 42381874752, 39929237504, 37471548480,
  35008807680, 32541015104, 30068170752, 27590274624, 25107326720, 22619327040, 20126275584, 17628172352, 15125017344, 12616810560,
  10103552000, 7585241664, 5061879552, 2533465664, 0]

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

private def sStar130 : List Nat :=
[0, 361400082, 722080659, 1082041731, 1441283298, 1799805359, 2157607915, 2514690966, 2871054512, 3226698553,
  3581623089, 3935828120, 4289313646, 4642079667, 4994126183, 5345453194, 5696060700, 6045948701, 6395117197, 6743566188,
  7091295674, 7438305655, 7784596131, 8130167102, 8475018568, 8819150529, 9162562985, 9505255936, 9847229382, 10188483323,
  10529017759, 10868832691, 11207928118, 11546304040, 11883960457, 12220897369, 12557114776, 12892612678, 13227391075, 13561449967,
  13894789354, 14227409236, 14559309614, 14890490487, 15220951855, 15550693718, 15879716076, 16208018929, 16535602277, 16862466120,
  17188610458, 17514035291, 17838740619, 18162726442, 18485992760, 18808539573, 19130366881, 19451474684, 19771862982, 20091531775,
  20410481063, 20728710846, 21046221124, 21363011897, 21679083165, 21994434928, 22309067186, 22622979938, 22936173185, 23248646927,
  23560401164, 23871435896, 24181751122, 24491346843, 24800223059, 25108379769, 25415816974, 25722534674, 26028532868, 26333811557,
  26638370741, 26942210419, 27245330592, 27547731259, 27849412421, 28150374078, 28450616229, 28750138875, 29048942015, 29347025650,
  29644389779, 29941034403, 30236959521, 30532165134, 30826651241, 31120417843, 31413464939, 31705792530, 31997400615, 32288289195,
  32578458269, 32867907838, 33156637901, 33444648459, 33731939511, 34018511058, 34304363100, 34589495636, 34873908667, 35157602193,
  35440576213, 35722830728, 36004365738, 36285181243, 36565277243, 36844653737, 37123310726, 37401248210, 37678466189, 37954964663,
  38230743632, 38505803097, 38780143057, 39053763512, 39326664462, 39598845908, 39870307849, 40141050285, 40411073217, 40680376644,
  40948960567, 41216824985, 41483969899, 41750395308, 42016101213, 42281087614, 42545354510, 42808901902, 43071729790, 43333838174,
  43595227054, 43855896430, 44115846301, 44375076668, 44633587531, 44891378890, 45148450745, 45404803096, 45660435943, 45915349286,
  46169543125, 46423017460, 46675772291, 46927807617, 47179123439, 47429719757, 47679596571, 47928753881, 48177191686, 48424909987,
  48671908784, 48918188076, 49163747864, 49408588147, 49652708926, 49896110200, 50138791969, 50380754234, 50621996994, 50862520249,
  51102323999, 51341408244, 51579772983, 51817418217, 52054343946, 52290550169, 52526036887, 52760804099, 52994851805, 53228180005,
  53460788699, 53692677887, 53923847569, 54154297745, 54384028415, 54613039578, 54841331235, 55068903385, 55295756028, 55521889164,
  55747302794, 55971996917, 56195971532, 56419226640, 56641762241, 56863578335, 57084674922, 57305052001, 57524709573, 57743647637,
  57961866194, 58179365243, 58396144785, 58612204819, 58827545346, 59042166365, 59256067877, 59469249881, 59681712378, 59893455368,
  60104478850, 60314782825, 60524367293, 60733232254, 60941377708, 61148803655, 61355510095, 61561497028, 61766764455, 61971312376,
  62175140790, 62378249698, 62580639101, 62782308998, 62983259389, 63183490275, 63383001656, 63581793533, 63779865905, 63977218773,
  64173852137, 64369765997, 64564960353, 64759435206, 64953190556, 65146226403, 65338542748, 65530139591, 65721016932, 65911174771,
  66100613109, 66289331946, 66477331282, 66664611117, 66851171452, 67037012286, 67222133620, 67406535454, 67590217789, 67773180624,
  67955423959, 68136947795, 68317752132, 68497836970, 68677202309, 68855848148, 69033774488, 69210981329, 69387468671, 69563236514,
  69738284858, 69912613702, 70086223047, 70259112892, 70431283238, 70602734084, 70773465429, 70943477274, 71112769618, 71281342461,
  71449195803, 71616329643, 71782743981, 71948438817, 72113414150, 72277669980, 72441206306, 72604023128, 72766120446, 72927498259,
  73088156566, 73248095367, 73407314661, 73565814448, 73723594728, 73880655500, 74036996763, 74192618517, 74347520761, 74501703494,
  74655166716, 74807910427, 74959934626, 75111239312, 75261824485, 75411690145, 75560836290, 75709262921, 75856970037, 76003957637,
  76150225721, 76295774289, 76440603340, 76584712874, 76728102890, 76870773389, 77012724370, 77153955832, 77294467776, 77434260201,
  77573333108, 77711686496, 77849320365, 77986234715, 78122429547, 78257904860, 78392660654, 78526696930, 78660013688, 78792610928,
  78924488651, 79055646857, 79186085547, 79315804721, 79444804379, 79573084523, 79700645153, 79827486269, 79953607873, 80079009965,
  80203692547, 80327655619, 80450899183, 80573423239, 80695227789, 80816312833, 80936678373, 81056324411, 81175250947, 81293457983,
  81410945521, 81527713561, 81643762106, 81759091156, 81873700714, 81987590780, 82100761357, 82213212446, 82324944048, 82435956165,
  82546248799, 82655821951, 82764675622, 82872809814, 82980224528, 83086919766, 83192895529, 83298151818, 83402688635, 83506505980,
  83609603854, 83711982258, 83813641193, 83914580659, 84014800657, 84114301186, 84213082247, 84311143840, 84408485964, 84505108619,
  84601011805, 84696195520, 84790659764, 84884404535, 84977429833, 85069735656, 85161322002, 85252188869, 85342336256, 85431764161,
  85520472581, 85608461514, 85695730958, 85782280910, 85868111367, 85953222327, 86037613787, 86121285744, 86204238195, 86286471137,
  86367984566, 86448778480, 86528852875, 86608207748, 86686843096, 86764758915, 86841955202, 86918431954, 86994189167, 87069226839,
  87143544966, 87217143545, 87290022573, 87362182047, 87433621964, 87504342322, 87574343117, 87643624347, 87712186010, 87780028103,
  87847150625, 87913553573, 87979236946, 88044200742, 88108444959, 88171969596, 88234774653, 88296860128, 88358226021, 88418872332,
  88478799060, 88538006206, 88596493770, 88654261753, 88711310155, 88767638978, 88823248223, 88878137892, 88932307987, 88985758511,
  89038489465, 89090500853, 89141792678, 89192364943, 89242217651, 89291350807, 89339764415, 89387458480, 89434433006, 89480687998,
  89526223462, 89571039403, 89615135827, 89658512739, 89701170147, 89743108056, 89784326474, 89824825407, 89864604862, 89903664847,
  89942005369, 89979626436, 90016528055, 90052710235, 90088172983, 90122916307, 90156940215, 90190244716, 90222829817, 90254695526,
  90285841852, 90316268802, 90345976385, 90374964608, 90403233478, 90430783003, 90457613191, 90483724048, 90509115580, 90533787794,
  90557740696, 90580974291, 90603488584, 90625283579, 90646359280, 90666715690, 90686352812, 90705270647, 90723469197, 90740948461,
  90757708438, 90773749126, 90789070522, 90803672621, 90817555418, 90830718905, 90843163074, 90854887915, 90865893415, 90876179561,
  90885746338, 90894593729, 90902721717, 90910130283, 90916819408, 90922789072, 90928039253, 90932569930, 90936381082, 90939472686,
  90941844719, 90943497160, 90944429985, 90944643173, 90944136701, 90942910547, 90940964690, 90938299109, 90934913783, 90930808692,
  90925983817, 90920439139, 90914174640, 90907190303, 90899486113, 90891062054, 90881918112, 90872054275, 90861470530, 90850166867,
  90838143276, 90825399749, 90811936279, 90797752860, 90782849488, 90767226160, 90750882874, 90733819630, 90716036429, 90697533273,
  90678310166, 90658367115, 90637704126, 90616321208, 90594218371, 90571395626, 90547852987, 90523590469, 90498608087, 90472905860,
  90446483806, 90419341946, 90391480302, 90362898897, 90333597756, 90303576904, 90272836369, 90241376178, 90209196362, 90176296950,
  90142677975, 90108339469, 90073281465, 90037503998, 90001007104, 89963790818, 89925855177, 89887200219, 89847825982, 89807732504,
  89766919825, 89725387984, 89683137020, 89640166973, 89596477884, 89552069792, 89506942737, 89461096758, 89414531895, 89367248187,
  89319245672, 89270524388, 89221084372, 89170925661, 89120048289, 89068452291, 89016137700, 88963104547, 88909352862, 88854882673,
  88799694007, 88743786889, 88687161341, 88629817383, 88571755033, 88512974305, 88453475212, 88393257764, 88332321966, 88270667821,
  88208295327, 88145204480, 88081395271, 88016867687, 87951621709, 87885657316, 87818974479, 87751573165, 87683453336, 87614614946,
  87545057945, 87474782275, 87403787871, 87332074661, 87259642564, 87186491493, 87112621351, 87038032031, 86962723417, 86886695383,
  86809947792, 86732480495, 86654293330, 86575386123, 86495758686, 86415410814, 86334342287, 86252552866, 86170042332, 86086810482,
  86002857132, 85918182113, 85832785273, 85746666475, 85659825603, 85572262552, 85483977231, 85394969564, 85305239489, 85214786957,
  85123611933, 85031714395, 84939094333, 84845751749, 84751686656, 84656899080, 84561389056, 84465156632, 84368201864, 84270524818,
  84172125570, 84073004206, 83973160819, 83872595511, 83771308392, 83669299579, 83566569197, 83463117378, 83358944261, 83254049989,
  83148434714, 83042098591, 82935041782, 82827264451, 82718766769, 82609548911, 82499611054, 82388953380, 82277576078, 82165479351,
  82052663401, 81939128434, 81824874655, 81709902270, 81594211485, 81477802507, 81360675540, 81242830794, 81124268477, 81004988795,
  80884991951, 80764278146, 80642847578, 80520700442, 80397836929, 80274257226, 80149961516, 80024949977, 79899222783, 79772780102,
  79645622096, 79517748921, 79389160728, 79259857661, 79129839861, 78999107458, 78867660575, 78735499325, 78602623812, 78469034132,
  78334730369, 78199712598, 78063980882, 77927535272, 77790375809, 77652502519, 77513915418, 77374614505, 77234599769, 77093871185,
  76952428709, 76810272284, 76667401836, 76523817272, 76379518485, 76234505346, 76088777711, 75942335413, 75795178266, 75647306063,
  75498718575, 75349415551, 75199396715, 75048661767, 74897210381, 74745042205, 74592156860, 74438553937, 74284232998, 74129193576,
  73973435170, 73816957247, 73659759237, 73501840533, 73343200492, 73183838428, 73023753615, 72862945282, 72701412611, 72539154737,
  72376170743, 72212459658, 72048020454, 71882852042, 71716953267, 71550322908, 71382959668, 71214862173, 71046028964, 70876458489,
  70706149097, 70535099028, 70363306399, 70190769194, 70017485243, 69843452202, 69668667517, 69493133310, 69316851749, 69139824882,
  68962054596, 68783542823, 68604291459, 68424303083, 68243578913, 68062120776, 67879930461, 67697009720, 67513360268, 67328983783,
  67143881904, 66958056234, 66771508293, 66584239608, 66396251670, 66207545932, 66018123808, 65827986675, 65637135823, 65445572554,
  65253298130, 65060313776, 64866620677, 64672219929, 64477112642, 64281299884, 64084782685, 63887562035, 63689638885, 63491014145,
  63291688686, 63091663284, 62890938729, 62689515770, 62487395114, 62284577427, 62081063333, 61876854089, 61671951468, 61466355834,
  61260067623, 61053087112, 60845414532, 60637050190, 60427994226, 60218246735, 60007808497, 59796679508, 59584859716, 59372349021,
  59159147275, 58945254280, 58730669788, 58515393633, 58299425464, 58082764877, 57865411416, 57647364710, 57428624192, 57209189240,
  56989059320, 56768233694, 56546712008, 56324493550, 56101577397, 55877962563, 55653648000, 55428632592, 55202915320, 54976494933,
  54749370112, 54521539466, 54293001532, 54063754944, 53833798085, 53603129261, 53371746695, 53139648793, 52906833747, 52673299261,
  52439043369, 52204063916, 51968358478, 51731924848, 51494760375, 51256862699, 51018228907, 50778856270, 50538741861, 50297882613,
  50056275362, 49813916780, 49570803370, 49326931516, 49082297447, 48836897235, 48590726797, 48343781835, 48096058051, 47847550756,
  47598255052, 47348165821, 47097277708, 46845585106, 46593082146, 46339762668, 46085620210, 45830647981, 45574838923, 45318185479,
  45060679676, 44802313086, 44543076780, 44282961277, 44021956489, 43760051648, 43497235255, 43233494894, 42968817157, 42703187494,
  42436590009, 42169007215, 41900419671, 41630805532, 41360139889, 41088393044, 40816170551, 40543480332, 40270309008, 39996637594,
  39722474033, 39447815443, 39172752520, 38897110963, 38620971059, 38344329795, 38067184119, 37789530935, 37511367106, 37232689449,
  36953494739, 36673773800, 36393529220, 36112757630, 35831455614, 35549619704, 35267246380, 34984325881, 34700860779, 34416847392,
  34132281996, 33847160781, 33561473426, 33275222490, 32988404009, 32701013927, 32413048136, 32124502461, 31835372659, 31545654413,
  31255336409, 30964421121, 30672904010, 30380780457, 30088045762, 29794695144, 29500811509, 29206463235, 28911468984, 28615838368,
  28319551108, 28022601703, 27724999941, 27426724734, 27127770289, 26828225722, 26527989841, 26227056465, 25925419318, 25623071962,
  25320007842, 25016220280, 24711719574, 24406481562, 24100499122, 23793764938, 23486289564, 23178047321, 22869030419, 22559249566,
  22248677824, 21937364385, 21625262391, 21312343587, 20998598967, 20684019253, 20368594949, 20052337165, 19735214990, 19417218142,
  19098336081, 18778557926, 18457894989, 18136313255, 17813800869, 17490345642, 17165969316, 16840642741, 16514300534, 16186983243,
  15858664396, 15529306878, 15198936548, 14867493246, 14535012396, 14201419603, 13866736067, 13530932997, 13193989571, 12855889878,
  12516609645, 12176123395, 11834412230, 11491452516, 11147219754, 10801690219, 10454831600, 10106639861, 9757059671, 9406059201,
  9053604892, 8699661011, 8344189364, 7987150170, 7628499874, 7268193051, 6906180362, 6542420361, 6176841184, 5809381032,
  5439972878, 5068543199, 4695011306, 4319288773, 3941277040, 3560870545, 3177938195, 2792339024, 2403910929, 2012464326,
  1617776693, 1219576370, 817531578, 411221852, 0]

private def eVec130 : List Nat :=
[0, 3837358, 7671404, 11502102, 15329417, 19153313, 22973756, 26790711, 30604142, 34414015,
  38220294, 42022945, 45821933, 49617223, 53408781, 57196572, 60980562, 64760715, 68536999, 72309378,
  76077818, 79842286, 83602746, 87359166, 91111510, 94859746, 98603839, 102343756, 106079462, 109810925,
  113538111, 117260986, 120979517, 124693671, 128403414, 132108713, 135809535, 139505848, 143197617, 146884811,
  150567396, 154245340, 157918610, 161587173, 165250998, 168910051, 172564300, 176213712, 179858257, 183497901,
  187132613, 190762360, 194387110, 198006832, 201621495, 205231065, 208835513, 212434805, 216028912, 219617801,
  223201440, 226779800, 230352849, 233920555, 237482889, 241039818, 244591312, 248137341, 251677873, 255212879,
  258742327, 262266188, 265784430, 269297024, 272803940, 276305148, 279800617, 283290317, 286774220, 290252294,
  293724511, 297190841, 300651254, 304105721, 307554212, 310996699, 314433152, 317863542, 321287841, 324706019,
  328118047, 331523897, 334923540, 338316947, 341704091, 345084942, 348459473, 351827655, 355189460, 358544860,
  361893828, 365236334, 368572352, 371901854, 375224812, 378541198, 381850986, 385154148, 388450657, 391740485,
  395023606, 398299992, 401569618, 404832455, 408088477, 411337658, 414579971, 417815389, 421043887, 424265438,
  427480016, 430687595, 433888149, 437081652, 440268078, 443447402, 446619598, 449784640, 452942504, 456093163,
  459236593, 462372768, 465501663, 468623254, 471737516, 474844423, 477943952, 481036077, 484120774, 487198020,
  490267788, 493330056, 496384799, 499431994, 502471615, 505503641, 508528046, 511544807, 514553901, 517555304,
  520548993, 523534945, 526513136, 529483544, 532446146, 535400918, 538347839, 541286885, 544218033, 547141262,
  550056550, 552963873, 555863209, 558754538, 561637836, 564513081, 567380253, 570239329, 573090288, 575933109,
  578767769, 581594248, 584412525, 587222578, 590024387, 592817930, 595603187, 598380138, 601148761, 603909037,
  606660944, 609404463, 612139574, 614866256, 617584489, 620294254, 622995531, 625688300, 628372541, 631048236,
  633715364, 636373908, 639023846, 641665161, 644297834, 646921845, 649537175, 652143808, 654741723, 657330902,
  659911327, 662482980, 665045842, 667599896, 670145124, 672681508, 675209029, 677727672, 680237417, 682738248,
  685230148, 687713098, 690187083, 692652085, 695108087, 697555073, 699993025, 702421928, 704841764, 707252518,
  709654173, 712046713, 714430121, 716804383, 719169483, 721525403, 723872130, 726209646, 728537938, 730856989,
  733166785, 735467310, 737758549, 740040488, 742313111, 744576404, 746830353, 749074943, 751310159, 753535987,
  755752413, 757959424, 760157005, 762345142, 764523822, 766693030, 768852754, 771002980, 773143695, 775274886,
  777396539, 779508641, 781611180, 783704142, 785787516, 787861289, 789925447, 791979979, 794024873, 796060116,
  798085697, 800101603, 802107822, 804104344, 806091156, 808068246, 810035604, 811993218, 813941077, 815879170,
  817807486, 819726014, 821634743, 823533663, 825422763, 827302032, 829171461, 831031039, 832880756, 834720602,
  836550567, 838370641, 840180815, 841981079, 843771424, 845551840, 847322318, 849082848, 850833423, 852574032,
  854304667, 856025320, 857735981, 859436642, 861127295, 862807932, 864478543, 866139122, 867789660, 869430150,
  871060583, 872680952, 874291249, 875891467, 877481599, 879061637, 880631575, 882191405, 883741120, 885280713,
  886810179, 888329509, 889838699, 891337741, 892826629, 894305357, 895773919, 897232309, 898680521, 900118550,
  901546389, 902964034, 904371478, 905768717, 907155746, 908532558, 909899150, 911255516, 912601652, 913937553,
  915263215, 916578632, 917883801, 919178717, 920463376, 921737775, 923001909, 924255774, 925499367, 926732684,
  927955721, 929168476, 930370945, 931563124, 932745011, 933916602, 935077896, 936228888, 937369577, 938499959,
  939620033, 940729796, 941829245, 942918379, 943997195, 945065692, 946123868, 947171721, 948209249, 949236451,
  950253326, 951259872, 952256087, 953241972, 954217524, 955182743, 956137629, 957082180, 958016395, 958940275,
  959853819, 960757027, 961649898, 962532433, 963404631, 964266493, 965118018, 965959208, 966790062, 967610581,
  968420766, 969220617, 970010136, 970789323, 971558179, 972316706, 973064904, 973802776, 974530322, 975247544,
  975954443, 976651022, 977337282, 978013226, 978678855, 979334171, 979979177, 980613876, 981238268, 981852358,
  982456148, 983049640, 983632838, 984205744, 984768361, 985320694, 985862744, 986394515, 986916011, 987427236,
  987928192, 988418884, 988899316, 989369492, 989829415, 990279090, 990718521, 991147713, 991566669, 991975395,
  992373896, 992762175, 993140238, 993508090, 993865736, 994213181, 994550430, 994877489, 995194363, 995501058,
  995797578, 996083931, 996360122, 996626157, 996882042, 997127782, 997363385, 997588857, 997804203, 998009431,
  998204547, 998389558, 998564471, 998729293, 998884029, 999028689, 999163279, 999287805, 999402276, 999506699,
  999601082, 999685432, 999759757, 999824064, 999878363, 999922660, 999956964, 999981283, 999995626, 1000000000,
  999994415, 999978878, 999953399, 999917986, 999872649, 999817395, 999752235, 999677176, 999592229, 999497403,
  999392707, 999278150, 999153743, 999019494, 998875413, 998721511, 998557797, 998384281, 998200973, 998007884,
  997805023, 997592401, 997370028, 997137915, 996896073, 996644511, 996383241, 996112274, 995831620, 995541291,
  995241297, 994931650, 994612361, 994283441, 993944901, 993596754, 993239010, 992871682, 992494780, 992108318,
  991712306, 991306757, 990891683, 990467096, 990033008, 989589432, 989136380, 988673865, 988201899, 987720495,
  987229666, 986729424, 986219783, 985700756, 985172356, 984634595, 984087488, 983531048, 982965288, 982390222,
  981805863, 981212226, 980609324, 979997171, 979375781, 978745168, 978105347, 977456331, 976798136, 976130775,
  975454262, 974768614, 974073844, 973369967, 972656998, 971934952, 971203844, 970463689, 969714502, 968956299,
  968189095, 967412906, 966627746, 965833632, 965030578, 964218602, 963397719, 962567944, 961729294, 960881785,
  960025433, 959160253, 958286263, 957403479, 956511917, 955611594, 954702526, 953784730, 952858223, 951923021,
  950979142, 950026601, 949065417, 948095607, 947117187, 946130174, 945134587, 944130441, 943117756, 942096548,
  941066834, 940028633, 938981961, 937926838, 936863279, 935791304, 934710930, 933622175, 932525058, 931419595,
  930305806, 929183708, 928053320, 926914661, 925767747, 924612598, 923449232, 922277669, 921097925, 919910020,
  918713973, 917509802, 916297525, 915077163, 913848733, 912612254, 911367746, 910115228, 908854717, 907586235,
  906309798, 905025428, 903733142, 902432960, 901124902, 899808986, 898485232, 897153660, 895814289, 894467137,
  893112226, 891749573, 890379200, 889001125, 887615368, 886221948, 884820886, 883412201, 881995913, 880572041,
  879140607, 877701630, 876255131, 874801130, 873339648, 871870706, 870394325, 868910525, 867419329, 865920756,
  864414829, 862901569, 861380998, 859853138, 858318009, 856775635, 855226037, 853669237, 852105257, 850534120,
  848955848, 847370463, 845777988, 844178445, 842571858, 840958248, 839337639, 837710053, 836075513, 834434043,
  832785665, 831130402, 829468278, 827799315, 826123538, 824440968, 822751630, 821055547, 819352743, 817643240,
  815927062, 814204233, 812474776, 810738716, 808996074, 807246876, 805491145, 803728904, 801960178, 800184989,
  798403362, 796615321, 794820889, 793020090, 791212948, 789399487, 787579730, 785753701, 783921425, 782082925,
  780238225, 778387348, 776530319, 774667162, 772797900, 770922557, 769041157, 767153724, 765260281, 763360853,
  761455464, 759544136, 757626894, 755703762, 753774763, 751839922, 749899261, 747952804, 746000576, 744042599,
  742078898, 740109496, 738134416, 736153683, 734167320, 732175349, 730177796, 728174682, 726166032, 724151869,
  722132216, 720107097, 718076535, 716040552, 713999173, 711952421, 709900318, 707842888, 705780154, 703712139,
  701638865, 699560357, 697476636, 695387725, 693293648, 691194427, 689090085, 686980644, 684866128, 682746558,
  680621957, 678492348, 676357754, 674218196, 672073697, 669924279, 667769965, 665610776, 663446736, 661277865,
  659104186, 656925721, 654742492, 652554521, 650361829, 648164439, 645962372, 643755664, 641544350, 639328467,
  637108049, 634883131, 632653748, 630419934, 628181724, 625939150, 623692247, 621441048, 619185586, 616925894,
  614662004, 612393948, 610121760, 607845469, 605565109, 603280710, 600992303, 598699920, 596403590, 594103344,
  591799213, 589491226, 587179412, 584863802, 582544424, 580221308, 577894482, 575563974, 573229814, 570892029,
  568550646, 566205695, 563857201, 561505193, 559149698, 556790741, 554428351, 552062553, 549693373, 547320838,
  544944973, 542565804, 540183356, 537797655, 535408726, 533016593, 530621281, 528222815, 525821218, 523416516,
  521008731, 518597887, 516184009, 513767119, 511347240, 508924396, 506498609, 504069902, 501638298, 499203818,
  496766486, 494326321, 491883348, 489437586, 486989059, 484537786, 482083789, 479627089, 477167707, 474705663,
  472240978, 469773672, 467303766, 464831278, 462356230, 459878641, 457398531, 454915918, 452430822, 449943263,
  447453258, 444960828, 442465990, 439968763, 437469166, 434967216, 432462932, 429956332, 427447434, 424936255,
  422422813, 419907124, 417389208, 414869080, 412346758, 409822258, 407295597, 404766793, 402235861, 399702817,
  397167679, 394630462, 392091181, 389549854, 387006496, 384461122, 381913747, 379364388, 376813060, 374259777,
  371704555, 369147408, 366588352, 364027401, 361464570, 358899872, 356333324, 353764938, 351194729, 348622710,
  346048897, 343473302, 340895940, 338316823, 335735966, 333153382, 330570798, 327988214, 325405630, 322823046,
  320240462, 317657878, 315075294, 312492710, 309910126, 307327542, 304744958, 302162374, 299579790, 296997206,
  294414622, 291832038, 289249454, 286666870, 284084286, 281501702, 278919118, 276336534, 273753950, 271171366,
  268588782, 266006198, 263423614, 260841030, 258258446, 255675862, 253093278, 250510694, 247928110, 245345526,
  242762942, 240180358, 237597774, 235015190, 232432606, 229850022, 227267438, 224684854, 222102270, 219519686,
  216937102, 214354518, 211771934, 209189350, 206606766, 204024182, 201441598, 198859014, 196276430, 193693846,
  191111262, 188528678, 185946094, 183363510, 180780926, 178198342, 175615758, 173033174, 170450590, 167868006,
  165285422, 162702838, 160120254, 157537670, 154955086, 152372502, 149789918, 147207334, 144624750, 142042166,
  139459582, 136876998, 134294414, 131711830, 129129246, 126546662, 123964078, 121381494, 118798910, 116216325,
  113633740, 111051155, 108468570, 105885985, 103303400, 100720815, 98138230, 95555645, 92973060, 90390475,
  87807890, 85225305, 82642720, 80060135, 77477550, 74894965, 72312380, 69729795, 67147210, 64564625,
  61982040, 59399455, 56816870, 54234285, 51651700, 49069115, 46486530, 43903945, 41321360, 38738775,
  36156190, 33573605, 30991020, 28408435, 25825850, 23243265, 20660680, 18078095, 15495510, 12912925,
  10330340, 7747755, 5165170, 2582585, 0]

private def u130 : List Nat :=
[0, 361400083, 722080660, 1082041732, 1441283299, 1799805360, 2157607916, 2514690967, 2871054513, 3226698554,
  3581623090, 3935828121, 4289313647, 4642079668, 4994126184, 5345453195, 5696060701, 6045948702, 6395117198, 6743566190,
  7091295676, 7438305657, 7784596133, 8130167104, 8475018570, 8819150531, 9162562987, 9505255938, 9847229384, 10188483325,
  10529017761, 10868832693, 11207928120, 11546304042, 11883960459, 12220897371, 12557114778, 12892612680, 13227391078, 13561449970,
  13894789357, 14227409239, 14559309617, 14890490490, 15220951858, 15550693721, 15879716079, 16208018932, 16535602280, 16862466123,
  17188610461, 17514035294, 17838740622, 18162726445, 18485992763, 18808539576, 19130366884, 19451474687, 19771862986, 20091531779,
  20410481067, 20728710850, 21046221128, 21363011901, 21679083169, 21994434932, 22309067190, 22622979942, 22936173189, 23248646931,
  23560401168, 23871435900, 24181751126, 24491346847, 24800223063, 25108379773, 25415816978, 25722534678, 26028532873, 26333811562,
  26638370746, 26942210424, 27245330597, 27547731264, 27849412426, 28150374083, 28450616234, 28750138880, 29048942020, 29347025655,
  29644389784, 29941034408, 30236959526, 30532165139, 30826651246, 31120417848, 31413464944, 31705792535, 31997400620, 32288289201,
  32578458275, 32867907844, 33156637907, 33444648465, 33731939517, 34018511064, 34304363106, 34589495642, 34873908673, 35157602199,
  35440576219, 35722830734, 36004365744, 36285181249, 36565277249, 36844653743, 37123310732, 37401248216, 37678466195, 37954964669,
  38230743638, 38505803104, 38780143064, 39053763519, 39326664469, 39598845915, 39870307856, 40141050292, 40411073224, 40680376651,
  40948960574, 41216824992, 41483969906, 41750395315, 42016101220, 42281087621, 42545354517, 42808901909, 43071729797, 43333838181,
  43595227061, 43855896437, 44115846308, 44375076675, 44633587539, 44891378898, 45148450753, 45404803104, 45660435951, 45915349294,
  46169543133, 46423017468, 46675772299, 46927807625, 47179123447, 47429719765, 47679596579, 47928753889, 48177191694, 48424909995,
  48671908792, 48918188084, 49163747872, 49408588155, 49652708934, 49896110208, 50138791977, 50380754242, 50621997003, 50862520258,
  51102324008, 51341408253, 51579772992, 51817418226, 52054343955, 52290550178, 52526036896, 52760804108, 52994851814, 53228180014,
  53460788708, 53692677896, 53923847578, 54154297754, 54384028424, 54613039587, 54841331244, 55068903394, 55295756037, 55521889173,
  55747302803, 55971996926, 56195971541, 56419226649, 56641762251, 56863578345, 57084674932, 57305052011, 57524709583, 57743647647,
  57961866204, 58179365253, 58396144795, 58612204829, 58827545356, 59042166375, 59256067887, 59469249891, 59681712388, 59893455378,
  60104478860, 60314782835, 60524367303, 60733232264, 60941377718, 61148803665, 61355510105, 61561497038, 61766764465, 61971312386,
  62175140800, 62378249708, 62580639112, 62782309009, 62983259400, 63183490286, 63383001667, 63581793544, 63779865916, 63977218784,
  64173852148, 64369766008, 64564960364, 64759435217, 64953190567, 65146226414, 65338542759, 65530139602, 65721016943, 65911174782,
  66100613120, 66289331957, 66477331293, 66664611128, 66851171463, 67037012297, 67222133631, 67406535465, 67590217800, 67773180635,
  67955423970, 68136947806, 68317752143, 68497836981, 68677202321, 68855848160, 69033774500, 69210981341, 69387468683, 69563236526,
  69738284870, 69912613714, 70086223059, 70259112904, 70431283250, 70602734096, 70773465441, 70943477286, 71112769630, 71281342473,
  71449195815, 71616329655, 71782743993, 71948438829, 72113414162, 72277669992, 72441206318, 72604023140, 72766120458, 72927498271,
  73088156578, 73248095379, 73407314673, 73565814460, 73723594740, 73880655512, 74036996775, 74192618529, 74347520773, 74501703506,
  74655166728, 74807910439, 74959934639, 75111239325, 75261824498, 75411690158, 75560836303, 75709262934, 75856970050, 76003957650,
  76150225734, 76295774302, 76440603353, 76584712887, 76728102903, 76870773402, 77012724383, 77153955845, 77294467789, 77434260214,
  77573333121, 77711686509, 77849320378, 77986234728, 78122429560, 78257904873, 78392660667, 78526696943, 78660013701, 78792610941,
  78924488664, 79055646870, 79186085560, 79315804734, 79444804392, 79573084536, 79700645166, 79827486282, 79953607886, 80079009978,
  80203692560, 80327655632, 80450899196, 80573423252, 80695227802, 80816312846, 80936678386, 81056324424, 81175250960, 81293457996,
  81410945534, 81527713575, 81643762120, 81759091170, 81873700728, 81987590794, 82100761371, 82213212460, 82324944062, 82435956179,
  82546248813, 82655821965, 82764675636, 82872809828, 82980224542, 83086919780, 83192895543, 83298151832, 83402688649, 83506505994,
  83609603868, 83711982272, 83813641207, 83914580673, 84014800671, 84114301200, 84213082261, 84311143854, 84408485978, 84505108633,
  84601011819, 84696195534, 84790659778, 84884404549, 84977429847, 85069735670, 85161322016, 85252188883, 85342336270, 85431764175,
  85520472595, 85608461528, 85695730972, 85782280924, 85868111381, 85953222341, 86037613801, 86121285758, 86204238209, 86286471151,
  86367984580, 86448778494, 86528852889, 86608207762, 86686843110, 86764758929, 86841955216, 86918431968, 86994189181, 87069226853,
  87143544980, 87217143559, 87290022587, 87362182061, 87433621978, 87504342336, 87574343131, 87643624361, 87712186024, 87780028117,
  87847150639, 87913553587, 87979236960, 88044200756, 88108444973, 88171969610, 88234774667, 88296860142, 88358226035, 88418872346,
  88478799074, 88538006220, 88596493784, 88654261767, 88711310169, 88767638992, 88823248237, 88878137906, 88932308001, 88985758525,
  89038489479, 89090500867, 89141792692, 89192364957, 89242217665, 89291350821, 89339764429, 89387458494, 89434433020, 89480688012,
  89526223476, 89571039417, 89615135841, 89658512753, 89701170161, 89743108070, 89784326488, 89824825421, 89864604876, 89903664861,
  89942005383, 89979626450, 90016528069, 90052710249, 90088172997, 90122916321, 90156940229, 90190244730, 90222829831, 90254695540,
  90285841866, 90316268816, 90345976399, 90374964622, 90403233492, 90430783017, 90457613205, 90483724062, 90509115594, 90533787808,
  90557740710, 90580974305, 90603488598, 90625283593, 90646359294, 90666715704, 90686352826, 90705270661, 90723469211, 90740948475,
  90757708452, 90773749140, 90789070536, 90803672635, 90817555432, 90830718919, 90843163088, 90854887929, 90865893429, 90876179575,
  90885746352, 90894593743, 90902721731, 90910130297, 90916819422, 90922789086, 90928039267, 90932569944, 90936381096, 90939472700,
  90941844733, 90943497174, 90944429999, 90944643187, 90944136715, 90942910561, 90940964704, 90938299123, 90934913797, 90930808706,
  90925983831, 90920439153, 90914174654, 90907190317, 90899486127, 90891062068, 90881918126, 90872054289, 90861470544, 90850166881,
  90838143290, 90825399763, 90811936293, 90797752874, 90782849502, 90767226174, 90750882888, 90733819644, 90716036443, 90697533287,
  90678310180, 90658367129, 90637704140, 90616321222, 90594218385, 90571395640, 90547853001, 90523590483, 90498608101, 90472905874,
  90446483820, 90419341960, 90391480316, 90362898911, 90333597770, 90303576918, 90272836383, 90241376192, 90209196376, 90176296964,
  90142677989, 90108339483, 90073281479, 90037504012, 90001007118, 89963790832, 89925855191, 89887200233, 89847825996, 89807732518,
  89766919839, 89725387998, 89683137034, 89640166987, 89596477898, 89552069806, 89506942751, 89461096772, 89414531909, 89367248201,
  89319245686, 89270524402, 89221084386, 89170925675, 89120048303, 89068452305, 89016137714, 88963104561, 88909352876, 88854882687,
  88799694021, 88743786903, 88687161354, 88629817396, 88571755046, 88512974318, 88453475225, 88393257777, 88332321979, 88270667834,
  88208295340, 88145204493, 88081395284, 88016867700, 87951621722, 87885657329, 87818974492, 87751573178, 87683453349, 87614614959,
  87545057958, 87474782288, 87403787884, 87332074674, 87259642577, 87186491506, 87112621364, 87038032044, 86962723430, 86886695396,
  86809947805, 86732480508, 86654293343, 86575386136, 86495758699, 86415410827, 86334342300, 86252552879, 86170042345, 86086810495,
  86002857145, 85918182126, 85832785286, 85746666488, 85659825616, 85572262565, 85483977244, 85394969577, 85305239502, 85214786970,
  85123611946, 85031714408, 84939094346, 84845751762, 84751686669, 84656899092, 84561389068, 84465156644, 84368201876, 84270524830,
  84172125582, 84073004218, 83973160831, 83872595523, 83771308404, 83669299591, 83566569209, 83463117390, 83358944273, 83254050001,
  83148434726, 83042098603, 82935041794, 82827264463, 82718766781, 82609548923, 82499611066, 82388953392, 82277576090, 82165479363,
  82052663413, 81939128446, 81824874667, 81709902282, 81594211497, 81477802519, 81360675552, 81242830806, 81124268489, 81004988807,
  80884991963, 80764278158, 80642847590, 80520700454, 80397836941, 80274257238, 80149961528, 80024949989, 79899222794, 79772780113,
  79645622107, 79517748932, 79389160739, 79259857672, 79129839872, 78999107469, 78867660586, 78735499336, 78602623823, 78469034143,
  78334730380, 78199712609, 78063980893, 77927535283, 77790375820, 77652502530, 77513915429, 77374614516, 77234599780, 77093871196,
  76952428720, 76810272295, 76667401847, 76523817283, 76379518496, 76234505357, 76088777722, 75942335424, 75795178277, 75647306074,
  75498718586, 75349415562, 75199396726, 75048661778, 74897210391, 74745042215, 74592156870, 74438553947, 74284233008, 74129193586,
  73973435180, 73816957257, 73659759247, 73501840543, 73343200502, 73183838438, 73023753625, 72862945292, 72701412621, 72539154747,
  72376170753, 72212459668, 72048020464, 71882852052, 71716953277, 71550322918, 71382959678, 71214862183, 71046028974, 70876458499,
  70706149107, 70535099038, 70363306409, 70190769204, 70017485253, 69843452212, 69668667527, 69493133320, 69316851758, 69139824891,
  68962054605, 68783542832, 68604291468, 68424303092, 68243578922, 68062120785, 67879930470, 67697009729, 67513360277, 67328983792,
  67143881913, 66958056243, 66771508302, 66584239617, 66396251679, 66207545941, 66018123817, 65827986684, 65637135832, 65445572563,
  65253298139, 65060313785, 64866620686, 64672219938, 64477112651, 64281299893, 64084782694, 63887562044, 63689638894, 63491014153,
  63291688694, 63091663292, 62890938737, 62689515778, 62487395122, 62284577435, 62081063341, 61876854097, 61671951476, 61466355842,
  61260067631, 61053087120, 60845414540, 60637050198, 60427994234, 60218246743, 60007808505, 59796679516, 59584859724, 59372349029,
  59159147283, 58945254288, 58730669796, 58515393641, 58299425472, 58082764885, 57865411424, 57647364718, 57428624200, 57209189247,
  56989059327, 56768233701, 56546712015, 56324493557, 56101577404, 55877962570, 55653648007, 55428632599, 55202915327, 54976494940,
  54749370119, 54521539473, 54293001539, 54063754951, 53833798092, 53603129268, 53371746702, 53139648800, 52906833754, 52673299268,
  52439043376, 52204063923, 51968358485, 51731924855, 51494760382, 51256862706, 51018228914, 50778856277, 50538741867, 50297882619,
  50056275368, 49813916786, 49570803376, 49326931522, 49082297453, 48836897241, 48590726803, 48343781841, 48096058057, 47847550762,
  47598255058, 47348165827, 47097277714, 46845585112, 46593082152, 46339762674, 46085620216, 45830647987, 45574838929, 45318185485,
  45060679682, 44802313092, 44543076786, 44282961283, 44021956495, 43760051654, 43497235260, 43233494899, 42968817162, 42703187499,
  42436590014, 42169007220, 41900419676, 41630805537, 41360139894, 41088393049, 40816170556, 40543480337, 40270309013, 39996637599,
  39722474038, 39447815448, 39172752525, 38897110968, 38620971064, 38344329800, 38067184124, 37789530940, 37511367111, 37232689454,
  36953494744, 36673773805, 36393529225, 36112757635, 35831455618, 35549619708, 35267246384, 34984325885, 34700860783, 34416847396,
  34132282000, 33847160785, 33561473430, 33275222494, 32988404013, 32701013931, 32413048140, 32124502465, 31835372663, 31545654417,
  31255336413, 30964421125, 30672904014, 30380780461, 30088045766, 29794695148, 29500811513, 29206463239, 28911468988, 28615838372,
  28319551112, 28022601707, 27724999944, 27426724737, 27127770292, 26828225725, 26527989844, 26227056468, 25925419321, 25623071965,
  25320007845, 25016220283, 24711719577, 24406481565, 24100499125, 23793764941, 23486289567, 23178047324, 22869030422, 22559249569,
  22248677827, 21937364388, 21625262394, 21312343590, 20998598970, 20684019256, 20368594952, 20052337168, 19735214993, 19417218144,
  19098336083, 18778557928, 18457894991, 18136313257, 17813800871, 17490345644, 17165969318, 16840642743, 16514300536, 16186983245,
  15858664398, 15529306880, 15198936550, 14867493248, 14535012398, 14201419605, 13866736069, 13530932999, 13193989573, 12855889880,
  12516609647, 12176123397, 11834412232, 11491452518, 11147219756, 10801690221, 10454831602, 10106639862, 9757059672, 9406059202,
  9053604893, 8699661012, 8344189365, 7987150171, 7628499875, 7268193052, 6906180363, 6542420362, 6176841185, 5809381033,
  5439972879, 5068543200, 4695011307, 4319288774, 3941277041, 3560870546, 3177938196, 2792339025, 2403910930, 2012464327,
  1617776694, 1219576371, 817531579, 411221853, 0]

private def c170_m0 : List Nat :=
[0, 309264147, 617921270, 925971288, 1233414121, 1540249689, 1846477911, 2152098708, 2457112001, 2761517710,
  3065315756, 3368506059, 3671088541, 3973063124, 4274429729, 4575188277, 4875338691, 5174880892, 5473814803, 5772140347,
  6069857446, 6366966023, 6663466002, 6959357305, 7254639856, 7549313579, 7843378398, 8136834236, 8429681018, 8721918668,
  9013547111, 9304566272, 9594976076, 9884776448, 10173967314, 10462548599, 10750520229, 11037882130, 11324634229, 11610776452,
  11896308725, 12181230975, 12465543130, 12749245116, 13032336861, 13314818293, 13596689339, 13877949928, 14158599988, 14438639447,
  14718068234, 14996886278, 15275093508, 15552689854, 15829675245, 16106049610, 16381812880, 16656964985, 16931505855, 17205435421,
  17478753614, 17751460364, 18023555603, 18295039263, 18565911275, 18836171571, 19105820083, 19374856744, 19643281486, 19911094242,
  20178294945, 20444883529, 20710859927, 20976224073, 21240975900, 21505115343, 21768642337, 22031556816, 22293858715, 22555547969,
  22816624514, 23077088285, 23336939219, 23596177251, 23854802318, 24112814356, 24370213302, 24626999094, 24883171668, 25138730963,
  25393676916, 25648009466, 25901728550, 26154834108, 26407326078, 26659204400, 26910469012, 27161119855, 27411156869, 27660579993,
  27909389168, 28157584335, 28405165435, 28652132409, 28898485199, 29144223746, 29389347992, 29633857880, 29877753352, 30121034351,
  30363700821, 30605752704, 30847189944, 31088012486, 31328220273, 31567813250, 31806791361, 32045154552, 32282902768, 32520035954,
  32756554057, 32992457022, 33227744796, 33462417325, 33696474557, 33929916438, 34162742916, 34394953939, 34626549455, 34857529412,
  35087893759, 35317642444, 35546775417, 35775292627, 36003194023, 36230479556, 36457149176, 36683202833, 36908640478, 37133462061,
  37357667534, 37581256849, 37804229957, 38026586810, 38248327361, 38469451562, 38689959366, 38909850726, 39129125595, 39347783926,
  39565825673, 39783250790, 40000059232, 40216250953, 40431825907, 40646784049, 40861125335, 41074849719, 41287957158, 41500447606,
  41712321020, 41923577356, 42134216570, 42344238619, 42553643459, 42762431048, 42970601342, 43178154298, 43385089874, 43591408027,
  43797108715, 44002191896, 44206657528, 44410505570, 44613735980, 44816348716, 45018343737, 45219721002, 45420480470, 45620622101,
  45820145853, 46019051687, 46217339562, 46415009439, 46612061277, 46808495037, 47004310680, 47199508166, 47394087456, 47588048511,
  47781391293, 47974115763, 48166221883, 48357709615, 48548578921, 48738829763, 48928462105, 49117475908, 49305871136, 49493647752,
  49680805720, 49867345003, 50053265566, 50238567372, 50423250386, 50607314573, 50790759898, 50973586326, 51155793822, 51337382352,
  51518351883, 51698702380, 51878433810, 52057546141, 52236039339, 52413913371, 52591168206, 52767803811, 52943820155, 53119217207,
  53293994935, 53468153309, 53641692299, 53814611874, 53986912005, 54158592662, 54329653817, 54500095440, 54669917503, 54839119978,
  55007702838, 55175666055, 55343009602, 55509733453, 55675837581, 55841321961, 56006186567, 56170431374, 56334056357, 56497061491,
  56659446753, 56821212119, 56982357566, 57142883071, 57302788611, 57462074165, 57620739710, 57778785226, 57936210691, 58093016085,
  58249201388, 58404766580, 58559711642, 58714036555, 58867741301, 59020825861, 59173290218, 59325134354, 59476358252, 59626961896,
  59776945270, 59926308358, 60075051145, 60223173615, 60370675755, 60517557550, 60663818986, 60809460050, 60954480729, 61098881011,
  61242660883, 61385820333, 61528359350, 61670277923, 61811576041, 61952253693, 62092310870, 62231747562, 62370563759, 62508759453,
  62646334635, 62783289296, 62919623429, 63055337025, 63190430078, 63324902580, 63458754524, 63591985904, 63724596713, 63856586946,
  63987956596, 64118705659, 64248834128, 64378341999, 64507229267, 64635495927, 64763141975, 64890167406, 65016572216, 65142356401,
  65267519957, 65392062880, 65515985167, 65639286814, 65761967817, 65884028173, 66005467879, 66126286931, 66246485325, 66366063058,
  66485020126, 66603356526, 66721072254, 66838167306, 66954641678, 67070495366, 67185728365, 67300340671, 67414332279, 67527703184,
  67640453380, 67752582862, 67864091623, 67974979657, 68085246956, 68194893513, 68303919319, 68412324366, 68520108644, 68627272143,
  68733814853, 68839736763, 68945037861, 69049718135, 69153777573, 69257216162, 69360033891, 69462230746, 69563806715, 69664761785,
  69765095943, 69864809176, 69963901471, 70062372816, 70160223199, 70257452607, 70354061028, 70450048451, 70545414864, 70640160256,
  70734284617, 70827787936, 70920670204, 71012931411, 71104571548, 71195590607, 71285988581, 71375765462, 71464921244, 71553455921,
  71641369487, 71728661939, 71815333272, 71901383484, 71986812572, 72071620534, 72155807370, 72239373079, 72322317663, 72404641123,
  72486343462, 72567424683, 72647884790, 72727723788, 72806941683, 72885538483, 72963514195, 73040868827, 73117602390, 73193714894,
  73269206350, 73344076771, 73418326170, 73491954562, 73564961962, 73637348386, 73709113851, 73780258376, 73850781979, 73920684681,
  73989966502, 74058627465, 74126667592, 74194086907, 74260885435, 74327063201, 74392620232, 74457556555, 74521872199, 74585567193,
  74648641567, 74711095352, 74772928580, 74834141283, 74894733495, 74954705250, 75014056583, 75072787530, 75130898128, 75188388414,
  75245258426, 75301508203, 75357137784, 75412147210, 75466536523, 75520305763, 75573454973, 75625984196, 75677893476, 75729182856,
  75779852381, 75829902097, 75879332049, 75928142283, 75976332845, 76023903782, 76070855142, 76117186972, 76162899319, 76207992232,
  76252465759, 76296319948, 76339554847, 76382170505, 76424166971, 76465544293, 76506302520, 76546441700, 76585961881, 76624863112,
  76663145440, 76700808913, 76737853578, 76774279482, 76810086671, 76845275192, 76879845089, 76913796408, 76947129192, 76979843485,
  77011939330, 77043416768, 77074275840, 77104516586, 77134139045, 77163143254, 77191529250, 77219297067, 77246446740, 77272978301,
  77298891781, 77324187209, 77348864613, 77372924019, 77396365451, 77419188931, 77441394479, 77462982112, 77483951847, 77504303696,
  77524037670, 77543153778, 77561652025, 77579532414, 77596794945, 77613439614, 77629466415, 77644875337, 77659666368, 77673839490,
  77687394682, 77700331920, 77712651174, 77724352410, 77735435591, 77745900673, 77755747609, 77764976345, 77773586822, 77781578975,
  77788952734, 77795708021, 77801844752, 77807362835, 77812262171, 77816542653, 77820204164, 77823246579, 77825669781, 77827473663,
  77828658129, 77829223096, 77829168488, 77828494239, 77827200291, 77825286594, 77822753105, 77819599791, 77815826625, 77811433588,
  77806420668, 77800787862, 77794535172, 77787662607, 77780170185, 77772057928, 77763325865, 77753974032, 77744002471, 77733411230,
  77722200362, 77710369926, 77697919988, 77684850619, 77671161895, 77656853899, 77641926716, 77626380439, 77610215163, 77593430989,
  77576028021, 77558006369, 77539366146, 77520107469, 77500230458, 77479735239, 77458621939, 77436890690, 77414541627, 77391574888,
  77367990616, 77343788954, 77318970048, 77293534048, 77267481109, 77240811385, 77213525032, 77185622209, 77157103077, 77127967799,
  77098216538, 77067849461, 77036866734, 77005268526, 76973055007, 76940226348, 76906782720, 76872724295, 76838051247, 76802763748,
  76766861973, 76730346095, 76693216289, 76655472728, 76617115586, 76578145036, 76538561251, 76498364403, 76457554663, 76416132202,
  76374097190, 76331449795, 76288190184, 76244318522, 76199834972, 76154739697, 76109032857, 76062714610, 76015785115, 75968244533,
  75920093024, 75871330744, 75821957846, 75771974479, 75721380789, 75670176918, 75618363004, 75565939183, 75512905589, 75459262349,
  75405009587, 75350147421, 75294675964, 75238595323, 75181905602, 75124606898, 75066699303, 75008182901, 74949057773, 74889323992,
  74828981624, 74768030730, 74706471364, 74644303574, 74581527401, 74518142879, 74454150034, 74389548883, 74324339436, 74258521694,
  74192095649, 74125061284, 74057418573, 73989167480, 73920307960, 73850839958, 73780763408, 73710078233, 73638784347, 73566881652,
  73494370038, 73421249383, 73347519553, 73273180400, 73198231765, 73122673475, 73046505342, 72969727165, 72892338728, 72814339800,
  72735730133, 72656509465, 72576677516, 72496233989, 72415178570, 72333510925, 72251230702, 72168337529, 72084831015, 72000710747,
  71915976290, 71830627187, 71744662956, 71658083092, 71570887063, 71483074311, 71394644250, 71305596265, 71215929709, 71125643906,
  71034738144, 70943211676, 70851063719, 70758293450, 70664900004, 70570882472, 70476239898, 70380971276, 70285075546, 70188551589,
  70091398222, 69993614195, 69895198181, 69796148769, 69696464452, 69596143615, 69495184511, 69393588614, 69291357377, 69188492599,
  69084996227, 68980869642, 68876114206, 68770731237, 68664722059, 68558087979, 68450830284, 68342950242, 68234449077, 68125328020,
  68015588283, 67905231060, 67794257526, 67682668809, 67570465994, 67457650199, 67344222579, 67230184159, 67115535919, 67000278930,
  66884414217, 66767942813, 66650865872, 66533184332, 66414899084, 66296011026, 66176521097, 66056430157, 65935739047, 65814448589,
  65692559586, 65570072820, 65446989084, 65323309151, 65199033746, 65074163571, 64948699341, 64822641751, 64695991538, 64568749355,
  64440915742, 64312491280, 64183476531, 64053872586, 63923679506, 63792897822, 63661528046, 63529570668, 63397026157, 63263894960,
  63130177504, 62995874194, 62860985378, 62725511419, 62589452655, 62452809405, 62315581963, 62177770603, 62039375538, 61900396996,
  61760835182, 61620690277, 61479962439, 61338651764, 61196758363, 61054282323, 60911223707, 60767582552, 60623358871, 60478552652,
  60333163858, 60187192385, 60040638145, 59893501023, 59745780877, 59597477539, 59448590814, 59299120995, 59149068777, 58998433782,
  58847215692, 58695414072, 58543028456, 58390058439, 58236503494, 58082363063, 57927637116, 57772325027, 57616426138, 57459939758,
  57302865161, 57145201588, 56986948244, 56828104401, 56668669191, 56508641710, 56348021017, 56186806237, 56024996351, 55862590298,
  55699587088, 55535985577, 55371784918, 55206983992, 55041581522, 54875576184, 54708966608, 54541751376, 54373929143, 54205498391,
  54036457550, 53866804997, 53696539054, 53525658120, 53354160403, 53182044052, 53009307155, 52835947939, 52661964469, 52487354438,
  52312115790, 52136246326, 51959743641, 51782605496, 51604829311, 51426412730, 51247352973, 51067647401, 50887293221, 50706287533,
  50524627361, 50342309604, 50159331027, 49975688305, 49791377993, 49606396521, 49420740200, 49234405173, 49047387581, 48859683263,
  48671287894, 48482196978, 48292405832, 48101909578, 47910703132, 47718781181, 47526138178, 47332768316, 47138665579, 46943823562,
  46748235533, 46551894405, 46354792698, 46156922501, 45958275428, 45758842559, 45558614404, 45357580756, 45155730634, 44953052164,
  44749532420, 44545157236, 44339910918, 44133775891, 43926732169, 43718755696, 43510391422, 43301637607, 43092554090, 42883168117,
  42673385267, 42463203737, 42252617438, 42041628795, 41830235949, 41618437020, 41406230107, 41193608903, 40980575859, 40767129014,
  40553266387, 40338985976, 40124281235, 39909145535, 39693585918, 39477609511, 39261195703, 39044337635, 38827051854, 38609331469,
  38391179019, 38172616194, 37953607218, 37734144946, 37514231871, 37293875420, 37073063388, 36851793346, 36630062824, 36407869345,
  36185210389, 35962088511, 35738501162, 35514440588, 35289904133, 35064894384, 34839408654, 34613454862, 34387019627, 34160083961,
  33932655804, 33704732271, 33476404056, 33247496855, 33018090951, 32788183330, 32557770935, 32326850668, 32095419389, 31863473912,
  31631011007, 31398021497, 31164507965, 30930467040, 30695895301, 30460789278, 30225145447, 29988954043, 29752217634, 29514932535,
  29277095017, 29038701267, 28799740960, 28560216651, 28320124371, 28079460061, 27838219608, 27596398832, 27353993485, 27110999247,
  26867404799, 26623212609, 26378418134, 26133016750, 25887003752, 25640374353, 25393211455, 25145583429, 24897308932, 24648397570,
  24398829059, 24148597892, 23897713850, 23646155839, 23393918059, 23141089620, 22887569322, 22633350979, 22378428306, 22122794859,
  21866444075, 21609369269, 21351580730, 21093054288, 20833782813, 20573758980, 20312993334, 20051460187, 19789151739, 19526078689,
  19262214089, 18997607121, 18732210916, 18465997207, 18198956978, 17931080939, 17662359581, 17392804002, 17122383278, 16851087114,
  16578904955, 16305825907, 16031861266, 15756977002, 15481161243, 15204401784, 14926720349, 14648087769, 14368438643, 14087813499,
  13806185843, 13523518540, 13239837425, 12955082315, 12669288609, 12382381885, 12094383317, 11805264084, 11515003333, 11223585122,
  10930985143, 10637177882, 10342144405, 10045861036, 9748303232, 9449447222, 9149260647, 8847739417, 8544828144, 8240494938,
  7934706175, 7627426049, 7318616288, 7008237027, 6696244618, 6382593533, 6067234320, 5750125407, 5431194790, 5110380513,
  4787615368, 4462825629, 4135930370, 3806840890, 3475458303, 3141676657, 2805364380, 2466379911, 2124560379, 1779715176,
  1431620348, 1080002086, 724525031, 364761554, 0]

private def c170_out : List Nat :=
[0, 302617667, 604635799, 906054374, 1206873369, 1507092762, 1806712531, 2105732654, 2404153109, 2701973874,
  2999194927, 3295816246, 3591837810, 3887259596, 4182081583, 4476303749, 4769926072, 5062948531, 5355371104, 5647193770,
  5938416507, 6229039294, 6519062110, 6808484933, 7097307742, 7385530516, 7673153233, 7960175873, 8246598414, 8532420835,
  8817643116, 9102265235, 9386287172, 9669708905, 9952530414, 10234751678, 10516372677, 10797393390, 11077813796, 11357633875,
  11636853606, 11915472968, 12193491942, 12470910507, 12747728642, 13023946328, 13299563544, 13574580270, 13848996486, 14122812171,
  14396027306, 14668641871, 14940655846, 15212069211, 15482881947, 15753094033, 16022705450, 16291716178, 16560126198, 16827935490,
  17095144035, 17361751814, 17627758807, 17893164995, 18157970358, 18422174878, 18685778535, 18948781310, 19211183185, 19472984140,
  19734184157, 19994783217, 20254781301, 20514178391, 20772974468, 21031169513, 21288763508, 21545756435, 21802148276, 22057939012,
  22313128625, 22567717097, 22821704410, 23075090546, 23327875488, 23580059217, 23831641716, 24082622968, 24333002955, 24582781659,
  24831959063, 25080535150, 25328509903, 25575883304, 25822655337, 26068825984, 26314395229, 26559363055, 26803729445, 27047494383,
  27290657852, 27533219836, 27775180319, 28016539284, 28257296716, 28497452598, 28737006914, 28975959649, 29214310786, 29452060310,
  29689208206, 29925754458, 30161699051, 30397041969, 30631783197, 30865922721, 31099460525, 31332396594, 31564730914, 31796463469,
  32027594246, 32258123229, 32488050405, 32717375759, 32946099277, 33174220945, 33401740748, 33628658673, 33854974706, 34080688833,
  34305801041, 34530311316, 34754219645, 34977526014, 35200230410, 35422332820, 35643833230, 35864731628, 36085028001, 36304722335,
  36523814619, 36742304839, 36960192983, 37177479038, 37394162992, 37610244832, 37825724546, 38040602122, 38254877548, 38468550811,
  38681621899, 38894090801, 39105957504, 39317221997, 39527884267, 39737944303, 39947402093, 40156257625, 40364510887, 40572161868,
  40779210556, 40985656939, 41191501006, 41396742744, 41601382143, 41805419190, 42008853874, 42211686183, 42413916105, 42615543629,
  42816568743, 43016991435, 43216811693, 43416029506, 43614644862, 43812657749, 44010068155, 44206876069, 44403081479, 44598684373,
  44793684739, 44988082565, 45181877839, 45375070550, 45567660685, 45759648233, 45951033182, 46141815521, 46331995237, 46521572318,
  46710546753, 46898918530, 47086687637, 47273854062, 47460417794, 47646378821, 47831737131, 48016492713, 48200645555, 48384195645,
  48567142972, 48749487525, 48931229292, 49112368262, 49292904423, 49472837764, 49652168274, 49830895942, 50009020757, 50186542708,
  50363461784, 50539777974, 50715491268, 50890601655, 51065109125, 51239013667, 51412315271, 51585013926, 51757109623, 51928602352,
  52099492103, 52269778866, 52439462632, 52608543392, 52777021136, 52944895855, 53112167540, 53278836182, 53444901773, 53610364304,
  53775223767, 53939480153, 54103133455, 54266183664, 54428630773, 54590474775, 54751715662, 54912353427, 55072388063, 55231819563,
  55390647921, 55548873130, 55706495184, 55863514078, 56019929805, 56175742360, 56330951737, 56485557931, 56639560937, 56792960750,
  56945757366, 57097950781, 57249540990, 57400527989, 57550911775, 57700692344, 57849869692, 57998443817, 58146414716, 58293782386,
  58440546824, 58586708029, 58732265998, 58877220729, 59021572221, 59165320473, 59308465483, 59451007250, 59592945773, 59734281052,
  59875013086, 60015141875, 60154667419, 60293589718, 60431908772, 60569624581, 60706737147, 60843246470, 60979152551, 61114455391,
  61249154991, 61383251353, 61516744478, 61649634368, 61781921024, 61913604449, 62044684644, 62175161612, 62305035354, 62434305873,
  62562973171, 62691037251, 62818498115, 62945355765, 63071610204, 63197261434, 63322309458, 63446754278, 63570595897, 63693834317,
  63816469540, 63938501569, 64059930406, 64180756053, 64300978512, 64420597785, 64539613873, 64658026778, 64775836502, 64893043045,
  65009646409, 65125646594, 65241043600, 65355837428, 65470028077, 65583615547, 65696599837, 65808980945, 65920758870, 66031933609,
  66142505160, 66252473519, 66361838682, 66470600645, 66578759403, 66686314951, 66793267281, 66899616387, 67005362260, 67110504891,
  67215044271, 67318980390, 67422313236, 67525042799, 67627169066, 67728692026, 67829611666, 67929927972, 68029640932, 68128750533,
  68227256761, 68325159602, 68422459042, 68519155068, 68615247665, 68710736820, 68805622519, 68899904749, 68993583496, 69086658746,
  69179130487, 69270998705, 69362263388, 69452924523, 69542982099, 69632436103, 69721286525, 69809533353, 69897176577, 69984216187,
  70070652174, 70156484528, 70241713241, 70326338305, 70410359713, 70493777458, 70576591534, 70658801935, 70740408657, 70821411695,
  70901811045, 70981606705, 71060798672, 71139386945, 71217371522, 71294752404, 71371529592, 71447703086, 71523272889, 71598239004,
  71672601434, 71746360184, 71819515259, 71892066665, 71964014408, 72035358496, 72106098937, 72176235741, 72245768917, 72314698475,
  72383024427, 72450746785, 72517865562, 72584380772, 72650292429, 72715600548, 72780305145, 72844406237, 72907903841, 72970797975,
  73033088658, 73094775909, 73155859749, 73216340198, 73276217278, 73335491011, 73394161419, 73452228526, 73509692357, 73566552935,
  73622810286, 73678464436, 73733515411, 73787963238, 73841807944, 73895049558, 73947688107, 73999723621, 74051156129, 74101985661,
  74152212247, 74201835917, 74250856702, 74299274633, 74347089742, 74394302060, 74440911619, 74486918451, 74532322588, 74577124061,
  74621322904, 74664919148, 74707912825, 74750303968, 74792092609, 74833278779, 74873862510, 74913843834, 74953222781, 74991999383,
  75030173670, 75067745672, 75104715418, 75141082938, 75176848260, 75212011412, 75246572421, 75280531314, 75313888116, 75346642852,
  75378795545, 75410346219, 75441294895, 75471641595, 75501386337, 75530529140, 75559070021, 75587008996, 75614346078, 75641081281,
  75667214615, 75692746089, 75717675711, 75742003486, 75765729418, 75788853508, 75811375756, 75833296158, 75854614710, 75875331403,
  75895446228, 75914959171, 75933870217, 75952179346, 75969886537, 75986991765, 76003495002, 76019396216, 76034695371, 76049392429,
  76063487346, 76076980075, 76089870564, 76102158757, 76113844594, 76124928009, 76135408931, 76145287283, 76154562984, 76163235947,
  76171306077, 76178773273, 76185637428, 76191898427, 76197556147, 76202610457, 76207061217, 76210908277, 76214151497, 76216790745,
  76218825901, 76220256857, 76221083513, 76221305776, 76220923563, 76219936799, 76218345415, 76216149351, 76213348554, 76209942979,
  76205932587, 76201317347, 76196097235, 76190272233, 76183842329, 76176807519, 76169167804, 76160923192, 76152073696, 76142619335,
  76132560134, 76121896123, 76110627338, 76098753822, 76086275622, 76073192790, 76059505382, 76045213461, 76030317092, 76014816345,
  75998711296, 75982002022, 75964688606, 75946771134, 75928249697, 75909124388, 75889395304, 75869062545, 75848126214, 75826586419,
  75804443270, 75781696878, 75758347359, 75734394830, 75709839413, 75684681230, 75658920405, 75632557065, 75605591338, 75578023353,
  75549853243, 75521081140, 75491707178, 75461731493, 75431154222, 75399975501, 75368195470, 75335814267, 75302832032, 75269248904,
  75235065024, 75200280532, 75164895568, 75128910272, 75092324784, 75055139243, 75017353788, 74978968557, 74939983687, 74900399314,
  74860215574, 74819432601, 74778050527, 74736069484, 74693489600, 74650311003, 74606533819, 74562158171, 74517184183, 74471611982,
  74425441693, 74378673438, 74331307334, 74283343495, 74234782033, 74185623055, 74135866664, 74085512962, 74034562046, 73983014010,
  73930868941, 73878126923, 73824788034, 73770852346, 73716319928, 73661190842, 73605465143, 73549142883, 73492224105, 73434708848,
  73376597144, 73317889018, 73258584488, 73198683567, 73138186261, 73077092569, 73015402482, 72953115982, 72890233043, 72826753631,
  72762677703, 72698005207, 72632736081, 72566870255, 72500407648, 72433348170, 72365691720, 72297438186, 72228587447, 72159139370,
  72089093809, 72018450607, 71947209596, 71875370593, 71802933403, 71729897818, 71656263616, 71582030560, 71507198400, 71431766869,
  71355735685, 71279104551, 71201873152, 71124041156, 71045608214, 70966573958, 70886938001, 70806699937, 70725859339, 70644415760,
  70562368730, 70479717758, 70396462328, 70312601900, 70228135907, 70143063757, 70057384830, 69971098476, 69884204014, 69796700733,
  69708587888, 69619864698, 69530530345, 69440583972, 69350024680, 69258851527, 69167063522, 69074659625, 68981638742, 68887999720,
  68793741344, 68698862329, 68603361314, 68507236855, 68410487411, 68313111334, 68215106843, 68116475354, 68017218263, 67917337311,
  67816834389, 67715710821, 67613967912, 67511606925, 67408629128, 67305035772, 67200828090, 67096007295, 66990574557, 66884531053,
  66777877941, 66670616362, 66562747437, 66454272243, 66345191811, 66235507208, 66125219535, 66014329768, 65902838835, 65790747756,
  65678057505, 65564769065, 65450883540, 65336401819, 65221324742, 65105653160, 64989387961, 64872529958, 64755079943, 64637038690,
  64518406954, 64399185470, 64279374984, 64158976222, 64037989862, 63916416560, 63794256985, 63671511786, 63548181655, 63424267200,
  63299768915, 63174687337, 63049022983, 62922776900, 62795949105, 62668540086, 62540550311, 62411980227, 62282830260, 62153100815,
  62022792276, 61891905006, 61760439311, 61628395512, 61495773906, 61362574770, 61228798359, 61094444905, 60959514581, 60824007574,
  60687924049, 60551264148, 60414027990, 60276215631, 60137827143, 59998862575, 59859321950, 59719205267, 59578512502, 59437243604,
  59295398499, 59152977045, 59009979116, 58866404561, 58722253201, 58577524832, 58432219222, 58286336628, 58139877708, 57992842050,
  57845229300, 57697038987, 57548270611, 57398923731, 57248997786, 57098492183, 56947406858, 56795741151, 56643494370, 56490665790,
  56337254653, 56183260165, 56028681499, 55873517893, 55717768447, 55561432225, 55404508252, 55246995623, 55088893285, 54930200147,
  54770915186, 54611037228, 54450565393, 54289498533, 54127835339, 53965574457, 53802714486, 53639253978, 53475191558, 53310525678,
  53145254738, 52979377085, 52812891012, 52645794889, 52478086895, 52309765150, 52140827713, 51971272782, 51801098395, 51630302215,
  51458882159, 51286836000, 51114161305, 50940855808, 50766916902, 50592342203, 50417128905, 50241274341, 50064775691, 49887630029,
  49709834352, 49531385532, 49352280310, 49172515334, 48992087133, 48810992111, 48629226554, 48446786579, 48263668303, 48079867539,
  47895379938, 47710200977, 47524325951, 47337749956, 47150467884, 46962474398, 46773763927, 46584330640, 46394168497, 46203271069,
  46011631601, 45819242982, 45626097710, 45432187850, 45237504993, 45042040196, 44845783948, 44648726017, 44450855401, 44252160204,
  44052627478, 43852243034, 43650991156, 43448854248, 43245812301, 43041841239, 42837482376, 42632733972, 42427655866, 42222275304,
  42016497865, 41810321746, 41603740858, 41396757626, 41189370191, 40981576673, 40773375171, 40564759378, 40355731745, 40146290311,
  39936433095, 39726158095, 39515458765, 39304328476, 39092774270, 38880803274, 38668394877, 38455542220, 38242261850, 38028546876,
  37814399837, 37599842423, 37384838857, 37169381996, 36953474332, 36737123292, 36520316671, 36303052040, 36085326929, 35867138861,
  35648485316, 35429368849, 35209786911, 34989731748, 34769200704, 34548196366, 34326716047, 34104767666, 33882337842, 33659407587,
  33435984841, 33212066719, 32987743915, 32762842125, 32537441632, 32311539422, 32085132438, 31858217582, 31630791714, 31402851648,
  31174394154, 30945410055, 30715901934, 30485866420, 30255300092, 30024199480, 29792561060, 29560375067, 29327644069, 29094364381,
  28860532274, 28626143935, 28391189039, 28155670141, 27919583272, 27682924373, 27445689331, 27207873966, 26969474030, 26730485203,
  26490896166, 26250709387, 26009920323, 25768524350, 25526516763, 25283892775, 25040735288, 24797112673, 24552843587, 24307937636,
  24062374536, 23816148780, 23569270149, 23321717549, 23073485180, 22824662152, 22575147265, 22324934333, 22074017071, 21822389035,
  21570043662, 21316974267, 21063191139, 20808670108, 20553404044, 20297385622, 20040625387, 19783097651, 19524794614, 19265726975,
  19005867786, 18745266229, 18483875435, 18221667137, 17958632319, 17694761691, 17430045744, 17164495576, 16898080263, 16630789510,
  16362612762, 16093539125, 15823579895, 15552701042, 15280890694, 15008136646, 14734460622, 14459833453, 14184189738, 13907570005,
  13629947760, 13351285867, 13071610163, 12790860464, 12509072169, 12226170856, 11942177699, 11657063877, 11370808537, 11083395737,
  10794801169, 10504999319, 10213971253, 9921693295, 9628140902, 9333290303, 9037109139, 8739593320, 8440687458, 8140359663,
  7838576311, 7535301596, 7230497246, 6924123396, 6616136398, 6306490724, 5995136922, 5682033420, 5367108214, 5050299348,
  4731539614, 4410755286, 4087865438, 3762781369, 3435404193, 3105627958, 2773321092, 2438342034, 2100527913, 1759688121,
  1415598704, 1067985853, 716514209, 360756143, 0]

private def c171_out : List Nat :=
[0, 300964713, 601332959, 901104721, 1200279981, 1498858722, 1796840926, 2094226575, 2391015652, 2687208140,
  2982804021, 3277803279, 3572205895, 3866011853, 4159221135, 4451833724, 4743849603, 5035268755, 5326091163, 5616316809,
  5905945677, 6194977750, 6483413010, 6771251441, 7058493026, 7345137748, 7631185590, 7916636535, 8201490566, 8485747667,
  8769407821, 9052471011, 9334937221, 9616806434, 9898078634, 10178753803, 10458831926, 10738312986, 11017196966, 11295483850,
  11573173621, 11850266264, 12126761761, 12402660097, 12677961255, 12952665219, 13226771973, 13500281501, 13773193786, 14045508813,
  14317226565, 14588347027, 14858870182, 15128796014, 15398124508, 15666855648, 15934989418, 16202525802, 16469464784, 16735806349,
  17001550481, 17266697165, 17531246384, 17795198124, 18058552369, 18321309103, 18583468311, 18845029978, 19105994089, 19366360628,
  19626129580, 19885300930, 20143874663, 20401850764, 20659229217, 20916010008, 21172193122, 21427778545, 21682766261, 21937156256,
  22190948515, 22444143024, 22696739768, 22948738732, 23200139903, 23450943265, 23701148805, 23950756508, 24199766360, 24448178348,
  24695992457, 24943208673, 25189826982, 25435847370, 25681269824, 25926094330, 26170320874, 26413949443, 26656980023, 26899412601,
  27141247164, 27382483698, 27623122190, 27863162627, 28102604996, 28341449284, 28579695478, 28817343566, 29054393534, 29290845370,
  29526699062, 29761954596, 29996611961, 30230671144, 30464132132, 30696994914, 30929259477, 31160925809, 31391993898, 31622463733,
  31852335301, 32081608591, 32310283591, 32538360290, 32765838675, 32992718736, 33219000461, 33444683839, 33669768858, 33894255507,
  34118143775, 34341433651, 34564125124, 34786218183, 35007712818, 35228609017, 35448906770, 35668606066, 35887706894, 36106209244,
  36324113105, 36541418467, 36758125320, 36974233653, 37189743455, 37404654716, 37618967427, 37832681576, 38045797154, 38258314150,
  38470232555, 38681552358, 38892273549, 39102396118, 39311920055, 39520845349, 39729171991, 39936899970, 40144029277, 40350559901,
  40556491832, 40761825060, 40966559574, 41170695364, 41374232421, 41577170733, 41779510291, 41981251084, 42182393102, 42382936334,
  42582880770, 42782226400, 42980973212, 43179121197, 43376670344, 43573620642, 43769972080, 43965724648, 44160878336, 44355433132,
  44549389026, 44742746007, 44935504064, 45127663187, 45319223365, 45510184586, 45700546840, 45890310117, 46079474405, 46268039694,
  46456005972, 46643373229, 46830141454, 47016310637, 47201880766, 47386851831, 47571223821, 47754996725, 47938170533, 48120745234,
  48302720817, 48484097272, 48664874588, 48845052755, 49024631762, 49203611599, 49381992256, 49559773722, 49736955987, 49913539041,
  50089522874, 50264907476, 50439692837, 50613878948, 50787465799, 50960453380, 51132841681, 51304630693, 51475820407, 51646410814,
  51816401905, 51985793671, 52154586102, 52322779191, 52490372928, 52657367306, 52823762315, 52989557948, 53154754197, 53319351054,
  53483348511, 53646746560, 53809545194, 53971744406, 54133344189, 54294344535, 54454745438, 54614546892, 54773748889, 54932351424,
  55090354490, 55247758082, 55404562193, 55560766818, 55716371952, 55871377589, 56025783725, 56179590354, 56332797472, 56485405074,
  56637413156, 56788821714, 56939630744, 57089840242, 57239450204, 57388460627, 57536871508, 57684682844, 57831894632, 57978506870,
  58124519554, 58269932683, 58414746254, 58558960266, 58702574717, 58845589605, 58988004928, 59129820685, 59271036876, 59411653499,
  59551670553, 59691088038, 59829905953, 59968124298, 60105743072, 60242762275, 60379181908, 60515001970, 60650222462, 60784843384,
  60918864736, 61052286519, 61185108733, 61317331379, 61448954458, 61579977970, 61710401916, 61840226297, 61969451114, 62098076368,
  62226102060, 62353528190, 62480354760, 62606581770, 62732209221, 62857237114, 62981665449, 63105494227, 63228723449, 63351353115,
  63473383225, 63594813779, 63715644777, 63835876219, 63955508104, 64074540431, 64192973200, 64310806409, 64428040057, 64544674142,
  64660708662, 64776143614, 64890978995, 65005214802, 65118851032, 65231887680, 65344324741, 65456162210, 65567400081, 65678038348,
  65788077003, 65897516039, 66006355448, 66114595219, 66222235343, 66329275809, 66435716605, 66541557719, 66646799139, 66751440850,
  66855482839, 66958925092, 67061767593, 67164010328, 67265653282, 67366696439, 67467139783, 67566983299, 67666226970, 67764870781,
  67862914715, 67960358757, 68057202890, 68153447099, 68249091368, 68344135681, 68438580022, 68532424377, 68625668730, 68718313067,
  68810357373, 68901801635, 68992645838, 69082889970, 69172534017, 69261577967, 69350021809, 69437865530, 69525109120, 69611752568,
  69697795864, 69783238999, 69868081965, 69952324753, 70035967355, 70119009765, 70201451976, 70283293983, 70364535781, 70445177366,
  70525218734, 70604659882, 70683500808, 70761741511, 70839381990, 70916422245, 70992862277, 71068702087, 71143941678, 71218581053,
  71292620215, 71366059169, 71438897921, 71511136476, 71582774842, 71653813026, 71724251036, 71794088882, 71863326573, 71931964120,
  72000001535, 72067438829, 72134276015, 72200513107, 72266150120, 72331187068, 72395623967, 72459460833, 72522697683, 72585334536,
  72647371409, 72708808322, 72769645294, 72829882345, 72889519496, 72948556769, 73006994186, 73064831769, 73122069542, 73178707528,
  73234745752, 73290184238, 73345023012, 73399262100, 73452901527, 73505941320, 73558381507, 73610222114, 73661463170, 73712104702,
  73762146739, 73811589309, 73860432441, 73908676163, 73956320505, 74003365496, 74049811166, 74095657543, 74140904657, 74185552537,
  74229601212, 74273050711, 74315901063, 74358152297, 74399804441, 74440857524, 74481311573, 74521166616, 74560422679, 74599079790,
  74637137974, 74674597257, 74711457663, 74747719217, 74783381942, 74818445861, 74852910995, 74886777365, 74920044991, 74952713892,
  74984784085, 75016255587, 75047128414, 75077402579, 75107078095, 75136154973, 75164633222, 75192512850, 75219793864, 75246476268,
  75272560065, 75298045255, 75322931837, 75347219807, 75370909160, 75393999887, 75416491978, 75438385420, 75459680197, 75480376290,
  75500473678, 75519972337, 75538872239, 75557173353, 75574875644, 75591979075, 75608483604, 75624389185, 75639695769, 75654403302,
  75668511725, 75682020976, 75694930987, 75707241684, 75718952990, 75730064821, 75740577087, 75750489692, 75759802534, 75768515503,
  75776628483, 75784141350, 75791053972, 75797366207, 75803077905, 75808188924, 75812699131, 75816608402, 75819916625, 75822623697,
  75824729525, 75826234024, 75827137116, 75827438731, 75827138806, 75826237287, 75824734125, 75822629280, 75819922718, 75816614412,
  75812704341, 75808192492, 75803078857, 75797363435, 75791046230, 75784127252, 75776606518, 75768484049, 75759759873, 75750434021,
  75740506532, 75729977450, 75718846823, 75707114705, 75694781154, 75681846232, 75668310007, 75654172549, 75639433933, 75624094238,
  75608153546, 75591611944, 75574469522, 75556726373, 75538382593, 75519438282, 75499893542, 75479748480, 75459003205, 75437657827,
  75415712460, 75393167220, 75370022228, 75346277604, 75321933470, 75296989951, 75271447172, 75245305262, 75218564349, 75191224565,
  75163286041, 75134748910, 75105613305, 75075879362, 75045547216, 75014617003, 74983088859, 74950962921, 74918239326, 74884918211,
  74850999712, 74816483967, 74781371111, 74745661281, 74709354611, 74672451235, 74634951288, 74596854901, 74558162206, 74518873333,
  74478988411, 74438507566, 74397430924, 74355758608, 74313490739, 74270627437, 74227168821, 74183115015, 74138466138, 74093222307,
  74047383636, 74000950235, 73953922210, 73906299664, 73858082695, 73809271401, 73759865875, 73709866205, 73659272475, 73608084763,
  73556303143, 73503927684, 73450958448, 73397395493, 73343238871, 73288488628, 73233144803, 73177207431, 73120676539, 73063552147,
  73005834270, 72947522916, 72888618087, 72829119777, 72769027973, 72708342652, 72647063785, 72585191333, 72522725250, 72459665479,
  72396011956, 72331764605, 72266923342, 72201488073, 72135458694, 72068835088, 72001617131, 71933804687, 71865397607, 71796395731,
  71726798886, 71656606887, 71585819537, 71514436624, 71442457923, 71369883195, 71296712187, 71222944630, 71148580240, 71073618717,
  70998059745, 70921902990, 70845148101, 70767794709, 70689842425, 70611290842, 70532139532, 70452388047, 70372035918, 70291082652,
  70209527733, 70127370621, 70044610750, 69961247529, 69877280337, 69792708526, 69707531417, 69621748300, 69535358432, 69448361034,
  69360755291, 69272540350, 69183715315, 69094279247, 69004231160, 68913570019, 68822294735, 68730404162, 68637897092, 68544772246,
  68451028273, 68356663736, 68261677106, 68166066745, 68069830885, 67972970927, 67875488252, 67777384224, 67678660549, 67579319081,
  67479361113, 67378787918, 67277600727, 67175800777, 67073389288, 66970367462, 66866736482, 66762497488, 66657651627, 66552200028,
  66446143802, 66339484041, 66232221793, 66124358062, 66015893886, 65906830339, 65797168368, 65686908874, 65576052851, 65464601246,
  65352555014, 65239915234, 65126682767, 65012858429, 64898443044, 64783437476, 64667842512, 64551658921, 64434887451, 64317528834,
  64199583781, 64081053014, 63961937236, 63842237101, 63721953244, 63601086310, 63479636926, 63357605760, 63234993400, 63111800317,
  62988027028, 62863674028, 62738742342, 62613231967, 62487143371, 62360477002, 62233233286, 62105412630, 61977015419, 61848042018,
  61718492771, 61588367965, 61457667902, 61326392862, 61194543103, 61062118862, 60929120353, 60795547732, 60661401170, 60526680814,
  60391386789, 60255519197, 60119078079, 59982063490, 59844475463, 59706314006, 59567579104, 59428270716, 59288388777, 59147933197,
  59006903821, 58865300509, 58723123096, 58580371389, 58437045170, 58293144195, 58148668704, 58003619337, 57857995670, 57711797337,
  57565023855, 57417674713, 57269749459, 57121247521, 56972168296, 56822511706, 56672277081, 56521463719, 56370070886, 56218097815,
  56065543703, 55912407714, 55758689077, 55604386885, 55449500193, 55294028019, 55137969449, 54981323424, 54824088845, 54666264683,
  54507849757, 54348843181, 54189243798, 54029050295, 53868261313, 53706875446, 53544891242, 53382307321, 53219122130, 53055334067,
  52890941476, 52725942647, 52560335946, 52394119551, 52227291579, 52059850088, 51891793275, 51723119175, 51553825454, 51383910027,
  51213370668, 51042204945, 50870410593, 50697985007, 50524925805, 50351230183, 50176895478, 50001918874, 49826297449, 49650028205,
  49473108020, 49295533640, 49117301720, 48938408796, 48758851281, 48578625469, 48397727488, 48216153463, 48033899219, 47850960418,
  47667332552, 47483010929, 47297990660, 47112266653, 46925833590, 46738685917, 46550817824, 46362223293, 46172895918, 45982828969,
  45792015362, 45600447624, 45408117853, 45215017673, 45021138179, 44826469899, 44631002647, 44434725469, 44237626521, 44039692915,
  43840910529, 43641263721, 43440734981, 43239304399, 43036948020, 42834205572, 42631075323, 42427555533, 42223706041, 42019554093,
  41815005267, 41610057761, 41404705487, 41198950869, 40992792048, 40786227143, 40579254255, 40371867075, 40164068055, 39955855235,
  39747226632, 39538180245, 39328709529, 39118807853, 38908482261, 38697739879, 38486560095, 38274936052, 38062884296, 37850397936,
  37637479510, 37424150709, 37210375757, 36996147510, 36781468460, 36566346034, 36350768027, 36134732009, 35918235512, 35701276058,
  35483851127, 35265963273, 35047609948, 34828783398, 34609480967, 34389705243, 34169453537, 33948733770, 33727532559, 33505830918,
  33283636785, 33060947277, 32837853086, 32614179909, 32390008030, 32165334433, 31940156062, 31714469820, 31488272565, 31261561112,
  31034332232, 30806576746, 30578297239, 30349490338, 30120152624, 29890280625, 29659870818, 29428913438, 29197411053, 28965359978,
  28732756484, 28499596759, 28265870476, 28031580191, 27796721936, 27561291650, 27325285221, 27088698469, 26851527147, 26613766934,
  26375406510, 26136448345, 25896887895, 25656720536, 25415941563, 25174546189, 24932617315, 24690223314, 24447182841, 24203505504,
  23959171017, 23714173874, 23468523856, 23222199869, 22975196113, 22727601698, 22479315425, 22230331106, 21980642458, 21730243036,
  21479126277, 21227285495, 20974730981, 20721438563, 20467401112, 20212611303, 19957079682, 19700780560, 19443706137, 19185867111,
  18927236535, 18667863592, 18407701411, 18146721727, 17884915522, 17622273507, 17358786174, 17094464620, 16829277920, 16563215780,
  16296267646, 16028422622, 15759692005, 15490041765, 15219460030, 14947934595, 14675487184, 14402088628, 14127673526, 13852282406,
  13575888775, 13298455496, 13020008406, 12740487320, 12459927638, 12178254939, 11895490395, 11611605187, 11326578460, 11040394273,
  10753028318, 10464455082, 10174655629, 9883606284, 9591282504, 9297660519, 9002707968, 8706420762, 8408743513, 8109644331,
  7809089592, 7507043490, 7203467753, 6898322516, 6591564131, 6283147070, 5973021881, 5661146993, 5347450401, 5031870148,
  4714339028, 4394783313, 4073122079, 3749266624, 3423118061, 3094570439, 2763492187, 2429741742, 2093156234, 1753545055,
  1410684251, 1064300014, 714056983, 359527530, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 1004 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 874 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118757916 119678520 1000000 tailC_130_1024 874 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 821751776612 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    821751776612 * 920604 ^ 300 ≤ 14 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 14 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 1004, (runPrimalTours 1004 130 1024 300 (gsInitList180 1004)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 1004) (b := 130) (epsP := 1024) (s_sub_b := 874) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118757916) (bp := 119678520) (p := 920604) (q := 1000000)
    (D := 1000000000) (A := 821751776612) (B := 14) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 1004 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 834) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 1004 170 44000 9 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 834) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 1004 170 44000 23 u130 = c170_out := by
  have ha0 : runPrimalTours 1004 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 1004 170 44000 23 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 1004 170 44000 t u130) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 1004 170 44000 14 9 u130).trans
        ((congrArg (runPrimalTours 1004 170 44000 9) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 1004 171 44000 4 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 833) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 1004 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 1004 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 299280453 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 1004 W14_D_FIN W14_EPS_172 (runCone 1004 w14OuterCone c171_out) = 299280453 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 299280453 D24 (74745830 * 74745830) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 1004 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 1004 1004 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 1004 1004 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 1004, (gsSchedUQ24_180 1004 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 1004 w14OuterStages = (runPrimalTours 1004 171 W14_EPS_172 4 (runPrimalTours 1004 170 W14_EPS_172 23 (runPrimalTours 1004 130 W14_EPS_PRE 300 (gsInitList180 1004)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 1004 w14OuterStages = (runPrimalTours 1004 171 44000 4 (runPrimalTours 1004 170 44000 23 (runPrimalTours 1004 130 1024 300 (gsInitList180 1004)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 1004, (runPrimalTours 1004 170 44000 23 (runPrimalTours 1004 130 1024 300 (gsInitList180 1004))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 1004 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 1004) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 1004) (le_refl 1004)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 1004) (le_refl 1004)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 299280453 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 1004 W14_D_FIN W14_EPS_172
            (runCone 1004 w14OuterCone (gsSchedUQ24_180 1004 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 1004 W14_D_FIN W14_EPS_172 (runCone 1004 w14OuterCone c171_out) := hmono_n
      _ = 299280453 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((299280453 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((74745830 * 74745830 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
