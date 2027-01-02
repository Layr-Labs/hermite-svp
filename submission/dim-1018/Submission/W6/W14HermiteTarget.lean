import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 1018` Hermite Multiplier (`gamma = 85024780 / 10000 = 8502.478000`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x1 -> 170x23 -> 171x3` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `303604290` (`gamma_exact = 8502.477995 <= 8502.478000`).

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
def W14_GAMMA_NUM : Nat := 85024780
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 169 1 W14_EPS_172
  , .primal 170 23 W14_EPS_172
  , .primal 171 3 W14_EPS_172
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
[0, 2568828096, 5132604416, 7691328960, 10245001728, 12793622720, 15337191936, 17875709376, 20409175040, 22937588928,
  25460951040, 27979261376, 30492519936, 33000726720, 35503881728, 38001984960, 40495036416, 42983036096, 45465984000, 47943880128,
  50416724480, 52884517056, 55347257856, 57804946880, 60257584128, 62705169600, 65147703296, 67585185216, 70017615360, 72444993728,
  74867320320, 77284595136, 79696818176, 82103989440, 84506108928, 86903176640, 89295192576, 91682156736, 94064069120, 96440929728,
  98812738560, 101179495616, 103541200896, 105897854400, 108249456128, 110596006080, 112937504256, 115273950656, 117605345280, 119931688128,
  122252979200, 124569218496, 126880406016, 129186541760, 131487625728, 133783657920, 136074638336, 138360566976, 140641443840, 142917268928,
  145188042240, 147453763776, 149714433536, 151970051520, 154220617728, 156466132160, 158706594816, 160942005696, 163172364800, 165397672128,
  167617927680, 169833131456, 172043283456, 174248383680, 176448432128, 178643428800, 180833373696, 183018266816, 185198108160, 187372897728,
  189542635520, 191707321536, 193866955776, 196021538240, 198171068928, 200315547840, 202454974976, 204589350336, 206718673920, 208842945728,
  210962165760, 213076334016, 215185450496, 217289515200, 219388528128, 221482489280, 223571398656, 225655256256, 227734062080, 229807816128,
  231876518400, 233940168896, 235998767616, 238052314560, 240100809728, 242144253120, 244182644736, 246215984576, 248244272640, 250267508928,
  252285693440, 254298826176, 256306907136, 258309936320, 260307913728, 262300839360, 264288713216, 266271535296, 268249305600, 270222024128,
  272189690880, 274152305856, 276109869056, 278062380480, 280009840128, 281952248000, 283889604096, 285821908416, 287749160960, 289671361728,
  291588510720, 293500607936, 295407653376, 297309647040, 299206588928, 301098479040, 302985317376, 304867103936, 306743838720, 308615521728,
  310482152960, 312343732416, 314200260096, 316051736000, 317898160128, 319739532480, 321575853056, 323407121856, 325233338880, 327054504128,
  328870617600, 330681679296, 332487689216, 334288647360, 336084553728, 337875408320, 339661211136, 341441962176, 343217661440, 344988308928,
  346753904640, 348514448576, 350269940736, 352020381120, 353765769728, 355506106560, 357241391616, 358971624896, 360696806400, 362416936128,
  364132014080, 365842040256, 367547014656, 369246937280, 370941808128, 372631627200, 374316394496, 375996110016, 377670773760, 379340385728,
  381004945920, 382664454336, 384318910976, 385968315840, 387612668928, 389251970240, 390886219776, 392515417536, 394139563520, 395758657728,
  397372700160, 398981690816, 400585629696, 402184516800, 403778352128, 405367135680, 406950867456, 408529547456, 410103175680, 411671752128,
  413235276800, 414793749696, 416347170816, 417895540160, 419438857728, 420977123520, 422510337536, 424038499776, 425561610240, 427079668928,
  428592675840, 430100630976, 431603534336, 433101385920, 434594185728, 436081933760, 437564630016, 439042274496, 440514867200, 441982408128,
  443444897280, 444902334656, 446354720256, 447802054080, 449244336128, 450681566400, 452113744896, 453540871616, 454962946560, 456379969728,
  457791941120, 459198860736, 460600728576, 461997544640, 463389308928, 464776021440, 466157682176, 467534291136, 468905848320, 470272353728,
  471633807360, 472990209216, 474341559296, 475687857600, 477029104128, 478365298880, 479696441856, 481022533056, 482343572480, 483659560128,
  484970496000, 486276380096, 487577212416, 488872992960, 490163721728, 491449398720, 492730023936, 494005597376, 495276119040, 496541588928,
  497802007040, 499057373376, 500307687936, 501552950720, 502793161728, 504028320960, 505258428416, 506483484096, 507703488000, 508918440128,
  510128340480, 511333189056, 512532985856, 513727730880, 514917424128, 516102065600, 517281655296, 518456193216, 519625679360, 520790113728,
  521949496320, 523103827136, 524253106176, 525397333440, 526536508928, 527670632640, 528799704576, 529923724736, 531042693120, 532156609728,
  533265474560, 534369287616, 535468048896, 536561758400, 537650416128, 538734022080, 539812576256, 540886078656, 541954529280, 543017928128,
  544076275200, 545129570496, 546177814016, 547221005760, 548259145728, 549292233920, 550320270336, 551343254976, 552361187840, 553374068928,
  554381898240, 555384675776, 556382401536, 557375075520, 558362697728, 559345268160, 560322786816, 561295253696, 562262668800, 563225032128,
  564182343680, 565134603456, 566081811456, 567023967680, 567961072128, 568893124800, 569820125696, 570742074816, 571658972160, 572570817728,
  573477611520, 574379353536, 575276043776, 576167682240, 577054268928, 577935803840, 578812286976, 579683718336, 580550097920, 581411425728,
  582267701760, 583118926016, 583965098496, 584806219200, 585642288128, 586473305280, 587299270656, 588120184256, 588936046080, 589746856128,
  590552614400, 591353320896, 592148975616, 592939578560, 593725129728, 594505629120, 595281076736, 596051472576, 596816816640, 597577108928,
  598332349440, 599082538176, 599827675136, 600567760320, 601302793728, 602032775360, 602757705216, 603477583296, 604192409600, 604902184128,
  605606906880, 606306577856, 607001197056, 607690764480, 608375280128, 609054744000, 609729156096, 610398516416, 611062824960, 611722081728,
  612376286720, 613025439936, 613669541376, 614308591040, 614942588928, 615571535040, 616195429376, 616814271936, 617428062720, 618036801728,
  618640488960, 619239124416, 619832708096, 620421240000, 621004720128, 621583148480, 622156525056, 622724849856, 623288122880, 623846344128,
  624399513600, 624947631296, 625490697216, 626028711360, 626561673728, 627089584320, 627612443136, 628130250176, 628643005440, 629150708928,
  629653360640, 630150960576, 630643508736, 631131005120, 631613449728, 632090842560, 632563183616, 633030472896, 633492710400, 633949896128,
  634402030080, 634849112256, 635291142656, 635728121280, 636160048128, 636586923200, 637008746496, 637425518016, 637837237760, 638243905728,
  638645521920, 639042086336, 639433598976, 639820059840, 640201468928, 640577826240, 640949131776, 641315385536, 641676587520, 642032737728,
  642383836160, 642729882816, 643070877696, 643406820800, 643737712128, 644063551680, 644384339456, 644700075456, 645010759680, 645316392128,
  645616972800, 645912501696, 646202978816, 646488404160, 646768777728, 647044099520, 647314369536, 647579587776, 647839754240, 648094868928,
  648344931840, 648589942976, 648829902336, 649064809920, 649294665728, 649519469760, 649739222016, 649953922496, 650163571200, 650368168128,
  650567713280, 650762206656, 650951648256, 651136038080, 651315376128, 651489662400, 651658896896, 651823079616, 651982210560, 652136289728,
  652285317120, 652429292736, 652568216576, 652702088640, 652830908928, 652954677440, 653073394176, 653187059136, 653295672320, 653399233728,
  653497743360, 653591201216, 653679607296, 653762961600, 653841264128, 653914514880, 653982713856, 654045861056, 654103956480, 654157000128,
  654204992000, 654247932096, 654285820416, 654318656960, 654346441728, 654369174720, 654386855936, 654399485376, 654407063040, 654409588928,
  654407063040, 654399485376, 654386855936, 654369174720, 654346441728, 654318656960, 654285820416, 654247932096, 654204992000, 654157000128,
  654103956480, 654045861056, 653982713856, 653914514880, 653841264128, 653762961600, 653679607296, 653591201216, 653497743360, 653399233728,
  653295672320, 653187059136, 653073394176, 652954677440, 652830908928, 652702088640, 652568216576, 652429292736, 652285317120, 652136289728,
  651982210560, 651823079616, 651658896896, 651489662400, 651315376128, 651136038080, 650951648256, 650762206656, 650567713280, 650368168128,
  650163571200, 649953922496, 649739222016, 649519469760, 649294665728, 649064809920, 648829902336, 648589942976, 648344931840, 648094868928,
  647839754240, 647579587776, 647314369536, 647044099520, 646768777728, 646488404160, 646202978816, 645912501696, 645616972800, 645316392128,
  645010759680, 644700075456, 644384339456, 644063551680, 643737712128, 643406820800, 643070877696, 642729882816, 642383836160, 642032737728,
  641676587520, 641315385536, 640949131776, 640577826240, 640201468928, 639820059840, 639433598976, 639042086336, 638645521920, 638243905728,
  637837237760, 637425518016, 637008746496, 636586923200, 636160048128, 635728121280, 635291142656, 634849112256, 634402030080, 633949896128,
  633492710400, 633030472896, 632563183616, 632090842560, 631613449728, 631131005120, 630643508736, 630150960576, 629653360640, 629150708928,
  628643005440, 628130250176, 627612443136, 627089584320, 626561673728, 626028711360, 625490697216, 624947631296, 624399513600, 623846344128,
  623288122880, 622724849856, 622156525056, 621583148480, 621004720128, 620421240000, 619832708096, 619239124416, 618640488960, 618036801728,
  617428062720, 616814271936, 616195429376, 615571535040, 614942588928, 614308591040, 613669541376, 613025439936, 612376286720, 611722081728,
  611062824960, 610398516416, 609729156096, 609054744000, 608375280128, 607690764480, 607001197056, 606306577856, 605606906880, 604902184128,
  604192409600, 603477583296, 602757705216, 602032775360, 601302793728, 600567760320, 599827675136, 599082538176, 598332349440, 597577108928,
  596816816640, 596051472576, 595281076736, 594505629120, 593725129728, 592939578560, 592148975616, 591353320896, 590552614400, 589746856128,
  588936046080, 588120184256, 587299270656, 586473305280, 585642288128, 584806219200, 583965098496, 583118926016, 582267701760, 581411425728,
  580550097920, 579683718336, 578812286976, 577935803840, 577054268928, 576167682240, 575276043776, 574379353536, 573477611520, 572570817728,
  571658972160, 570742074816, 569820125696, 568893124800, 567961072128, 567023967680, 566081811456, 565134603456, 564182343680, 563225032128,
  562262668800, 561295253696, 560322786816, 559345268160, 558362697728, 557375075520, 556382401536, 555384675776, 554381898240, 553374068928,
  552361187840, 551343254976, 550320270336, 549292233920, 548259145728, 547221005760, 546177814016, 545129570496, 544076275200, 543017928128,
  541954529280, 540886078656, 539812576256, 538734022080, 537650416128, 536561758400, 535468048896, 534369287616, 533265474560, 532156609728,
  531042693120, 529923724736, 528799704576, 527670632640, 526536508928, 525397333440, 524253106176, 523103827136, 521949496320, 520790113728,
  519625679360, 518456193216, 517281655296, 516102065600, 514917424128, 513727730880, 512532985856, 511333189056, 510128340480, 508918440128,
  507703488000, 506483484096, 505258428416, 504028320960, 502793161728, 501552950720, 500307687936, 499057373376, 497802007040, 496541588928,
  495276119040, 494005597376, 492730023936, 491449398720, 490163721728, 488872992960, 487577212416, 486276380096, 484970496000, 483659560128,
  482343572480, 481022533056, 479696441856, 478365298880, 477029104128, 475687857600, 474341559296, 472990209216, 471633807360, 470272353728,
  468905848320, 467534291136, 466157682176, 464776021440, 463389308928, 461997544640, 460600728576, 459198860736, 457791941120, 456379969728,
  454962946560, 453540871616, 452113744896, 450681566400, 449244336128, 447802054080, 446354720256, 444902334656, 443444897280, 441982408128,
  440514867200, 439042274496, 437564630016, 436081933760, 434594185728, 433101385920, 431603534336, 430100630976, 428592675840, 427079668928,
  425561610240, 424038499776, 422510337536, 420977123520, 419438857728, 417895540160, 416347170816, 414793749696, 413235276800, 411671752128,
  410103175680, 408529547456, 406950867456, 405367135680, 403778352128, 402184516800, 400585629696, 398981690816, 397372700160, 395758657728,
  394139563520, 392515417536, 390886219776, 389251970240, 387612668928, 385968315840, 384318910976, 382664454336, 381004945920, 379340385728,
  377670773760, 375996110016, 374316394496, 372631627200, 370941808128, 369246937280, 367547014656, 365842040256, 364132014080, 362416936128,
  360696806400, 358971624896, 357241391616, 355506106560, 353765769728, 352020381120, 350269940736, 348514448576, 346753904640, 344988308928,
  343217661440, 341441962176, 339661211136, 337875408320, 336084553728, 334288647360, 332487689216, 330681679296, 328870617600, 327054504128,
  325233338880, 323407121856, 321575853056, 319739532480, 317898160128, 316051736000, 314200260096, 312343732416, 310482152960, 308615521728,
  306743838720, 304867103936, 302985317376, 301098479040, 299206588928, 297309647040, 295407653376, 293500607936, 291588510720, 289671361728,
  287749160960, 285821908416, 283889604096, 281952248000, 280009840128, 278062380480, 276109869056, 274152305856, 272189690880, 270222024128,
  268249305600, 266271535296, 264288713216, 262300839360, 260307913728, 258309936320, 256306907136, 254298826176, 252285693440, 250267508928,
  248244272640, 246215984576, 244182644736, 242144253120, 240100809728, 238052314560, 235998767616, 233940168896, 231876518400, 229807816128,
  227734062080, 225655256256, 223571398656, 221482489280, 219388528128, 217289515200, 215185450496, 213076334016, 210962165760, 208842945728,
  206718673920, 204589350336, 202454974976, 200315547840, 198171068928, 196021538240, 193866955776, 191707321536, 189542635520, 187372897728,
  185198108160, 183018266816, 180833373696, 178643428800, 176448432128, 174248383680, 172043283456, 169833131456, 167617927680, 165397672128,
  163172364800, 160942005696, 158706594816, 156466132160, 154220617728, 151970051520, 149714433536, 147453763776, 145188042240, 142917268928,
  140641443840, 138360566976, 136074638336, 133783657920, 131487625728, 129186541760, 126880406016, 124569218496, 122252979200, 119931688128,
  117605345280, 115273950656, 112937504256, 110596006080, 108249456128, 105897854400, 103541200896, 101179495616, 98812738560, 96440929728,
  94064069120, 91682156736, 89295192576, 86903176640, 84506108928, 82103989440, 79696818176, 77284595136, 74867320320, 72444993728,
  70017615360, 67585185216, 65147703296, 62705169600, 60257584128, 57804946880, 55347257856, 52884517056, 50416724480, 47943880128,
  45465984000, 42983036096, 40495036416, 38001984960, 35503881728, 33000726720, 30492519936, 27979261376, 25460951040, 22937588928,
  20409175040, 17875709376, 15337191936, 12793622720, 10245001728, 7691328960, 5132604416, 2568828096, 0]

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

private def sStar130 : List Nat :=
[0, 366428803, 732138101, 1097127894, 1461398182, 1824948964, 2187780241, 2549892013, 2911284280, 3271957042,
  3631910299, 3991144051, 4349658297, 4707453038, 5064528274, 5420884005, 5776520231, 6131436952, 6485634168, 6839111879,
  7191870085, 7543908786, 7895227981, 8245827671, 8595707856, 8944868536, 9293309711, 9641031381, 9988033546, 10334316206,
  10679879361, 11024723011, 11368847156, 11712251796, 12054936931, 12396902561, 12738148686, 13078675306, 13418482421, 13757570031,
  14095938136, 14433586737, 14770515833, 15106725424, 15442215510, 15776986091, 16111037167, 16444368738, 16776980804, 17108873365,
  17440046421, 17770499972, 18100234018, 18429248560, 18757543597, 19085119129, 19411975156, 19738111678, 20063528695, 20388226207,
  20712204214, 21035462716, 21358001713, 21679821205, 22000921192, 22321301674, 22640962652, 22959904125, 23278126093, 23595628556,
  23912411514, 24228474967, 24543818915, 24858443357, 25172348294, 25485533726, 25797999653, 26109746075, 26420772992, 26731080404,
  27040668311, 27349536713, 27657685609, 27965115000, 28271824886, 28577815267, 28883086143, 29187637513, 29491469378, 29794581738,
  30096974592, 30398647941, 30699601785, 30999836123, 31299350956, 31598146284, 31896222106, 32193578423, 32490215234, 32786132540,
  33081330340, 33375808635, 33669567424, 33962606708, 34254926486, 34546526759, 34837407526, 35127568788, 35417010544, 35705732795,
  35993735540, 36281018780, 36567582514, 36853426743, 37138551467, 37422956685, 37706642398, 37989608605, 38271855307, 38553382503,
  38834190194, 39114278380, 39393647060, 39672296235, 39950225905, 40227436069, 40503926728, 40779697882, 41054749531, 41329081675,
  41602694314, 41875587448, 42147761077, 42419215201, 42689949820, 42959964934, 43229260543, 43497836647, 43765693246, 44032830341,
  44299247931, 44564946016, 44829924597, 45094183673, 45357723245, 45620543312, 45882643875, 46144024934, 46404686488, 46664628538,
  46923851084, 47182354125, 47440137662, 47697201695, 47953546224, 48209171249, 48464076770, 48718262787, 48971729299, 49224476307,
  49476503811, 49727811811, 49978400307, 50228269299, 50477418787, 50725848771, 50973559251, 51220550227, 51466821699, 51712373666,
  51957206129, 52201319088, 52444712543, 52687386493, 52929340939, 53170575881, 53411091318, 53650887251, 53889963679, 54128320602,
  54365958021, 54602875935, 54839074344, 55074553248, 55309312647, 55543352541, 55776672930, 56009273813, 56241155191, 56472317063,
  56702759430, 56932482291, 57161485646, 57389769496, 57617333840, 57844178678, 58070304009, 58295709834, 58520396153, 58744362965,
  58967610271, 59190138070, 59411946362, 59633035148, 59853404427, 60073054199, 60291984464, 60510195222, 60727686472, 60944458215,
  61160510451, 61375843179, 61590456400, 61804350114, 62017524320, 62229979019, 62441714210, 62652729894, 62863026070, 63072602739,
  63281459900, 63489597554, 63697015700, 63903714339, 64109693470, 64314953094, 64519493211, 64723313821, 64926414924, 65128796520,
  65330458609, 65531401192, 65731624268, 65931127838, 66129911901, 66327976458, 66525321510, 66721947056, 66917853097, 67113039632,
  67307506662, 67501254188, 67694282209, 67886590726, 68078179739, 68269049248, 68459199254, 68648629756, 68837340755, 69025332252,
  69212604246, 69399156738, 69584989728, 69770103216, 69954497203, 70138171689, 70321126674, 70503362158, 70684878142, 70865674625,
  71045751608, 71225109091, 71403747075, 71581665559, 71758864544, 71935344029, 72111104015, 72286144502, 72460465490, 72634066979,
  72806948969, 72979111459, 73150554450, 73321277942, 73491281935, 73660566429, 73829131423, 73996976918, 74164102913, 74330509408,
  74496196403, 74661163897, 74825411890, 74988940382, 75151749373, 75313838862, 75475208849, 75635859334, 75795790316, 75955001795,
  76113493770, 76271266241, 76428319208, 76584652670, 76740266626, 76895161076, 77049336020, 77202791456, 77355527385, 77507543806,
  77658840718, 77809418121, 77959276014, 78108414396, 78256833268, 78404532628, 78551512476, 78697772811, 78843313633, 78988134942,
  79132236737, 79275619017, 79418281782, 79560225031, 79701448764, 79841952981, 79981737681, 80120802864, 80259148530, 80396774678,
  80533681308, 80669868420, 80805336013, 80940084088, 81074112644, 81207421681, 81340011199, 81471881198, 81603031679, 81733462641,
  81863174085, 81992166010, 82120438417, 82247991306, 82374824678, 82500938533, 82626332872, 82751007695, 82874963002, 82998198795,
  83120715074, 83242511840, 83363589093, 83483946835, 83603585066, 83722503787, 83840703000, 83958182705, 84074942904, 84190983597,
  84306304786, 84420906473, 84534788658, 84647951343, 84760394530, 84872118219, 84983122413, 85093407113, 85202972320, 85311818036,
  85419944262, 85527351000, 85634038251, 85740006017, 85845254300, 85949783101, 86053592421, 86156682262, 86259052626, 86360703513,
  86461634925, 86561846863, 86661339329, 86760112323, 86858165846, 86955499899, 87052114483, 87148009598, 87243185245, 87337641424,
  87431378134, 87524395376, 87616693149, 87708271453, 87799130288, 87889269652, 87978689545, 88067389966, 88155370913, 88242632385,
  88329174380, 88414996896, 88500099932, 88584483486, 88668147555, 88751092137, 88833317230, 88914822831, 88995608938, 89075675547,
  89155022656, 89233650262, 89311558362, 89388746953, 89465216031, 89540965594, 89615995638, 89690306160, 89763897157, 89836768625,
  89908920561, 89980352962, 90051065825, 90121059146, 90190332922, 90258887150, 90326721827, 90393836950, 90460232516, 90525908523,
  90590864967, 90655101846, 90718619158, 90781416901, 90843495072, 90904853669, 90965492691, 91025412136, 91084612002, 91143092289,
  91200852995, 91257894119, 91314215661, 91369817621, 91424699998, 91478862793, 91532306006, 91585029638, 91637033690, 91688318162,
  91738883057, 91788728376, 91837854120, 91886260293, 91933946896, 91980913933, 92027161407, 92072689321, 92117497679, 92161586484,
  92204955741, 92247605455, 92289535630, 92330746271, 92371237384, 92411008974, 92450061047, 92488393609, 92526006666, 92562900224,
  92599074291, 92634528873, 92669263978, 92703279612, 92736575783, 92769152499, 92801009767, 92832147596, 92862565993, 92892264966,
  92921244523, 92949504673, 92977045423, 93003866781, 93029968756, 93055351355, 93080014587, 93103958459, 93127182978, 93149688152,
  93171473989, 93192540495, 93212887676, 93232515539, 93251424090, 93269613334, 93287083276, 93303833920, 93319865270, 93335177330,
  93349770101, 93363643586, 93376797785, 93389232698, 93400948324, 93411944661, 93422221706, 93431779454, 93440617900, 93448737036,
  93456136854, 93462817344, 93468778493, 93474020288, 93478542714, 93482345754, 93485429391, 93487793606, 93489438380, 93490363693,
  93490569523, 93490055849, 93488822650, 93486869903, 93484197585, 93480805675, 93476694150, 93471862987, 93466312164, 93460041659,
  93453051451, 93445341519, 93436911842, 93427762400, 93417893174, 93407304145, 93395995295, 93383966608, 93371218067, 93357749657,
  93343561365, 93328653177, 93313025081, 93296677067, 93279609125, 93261821247, 93243313426, 93224085656, 93204137933, 93183470254,
  93162082617, 93139975022, 93117147470, 93093599963, 93069332506, 93044345104, 93018637764, 92992210495, 92965063307, 92937196211,
  92908609221, 92879302352, 92849275620, 92818529042, 92787062637, 92754876426, 92721970431, 92688344675, 92653999183, 92618933980,
  92583149094, 92546644552, 92509420385, 92471476622, 92432813296, 92393430439, 92353328084, 92312506266, 92270965021, 92228704384,
  92185724392, 92142025083, 92097606495, 92052468666, 92006611636, 91960035444, 91912740129, 91864725731, 91815992291, 91766539848,
  91716368442, 91665478112, 91613868898, 91561540839, 91508493973, 91454728338, 91400243971, 91345040909, 91289119186, 91232478837,
  91175119895, 91117042391, 91058246355, 90998731815, 90938498798, 90877547329, 90815877430, 90753489121, 90690382420, 90626557342,
  90562013899, 90496752100, 90430771951, 90364073455, 90296656610, 90228521412, 90159667852, 90090095917, 90019805589, 89948796845,
  89877069657, 89804623992, 89731459812, 89657577071, 89582975719, 89507655698, 89431616943, 89354859382, 89277382935, 89199187513,
  89120273020, 89040639349, 88960286384, 88879213999, 88797422057, 88714910409, 88631678894, 88547727336, 88463055548, 88377663325,
  88291550447, 88204716675, 88117161790, 88028885589, 87939887888, 87850168518, 87759727327, 87668564178, 87576678955, 87484071553,
  87390741881, 87296689863, 87201915437, 87106418554, 87010199179, 86913257290, 86815592877, 86717205942, 86618096498, 86518264571,
  86417710196, 86316433421, 86214434302, 86111712905, 86008269306, 85904103591, 85799215853, 85693606194, 85587274724, 85480221560,
  85372446827, 85263950657, 85154733189, 85044794567, 84934134941, 84822754467, 84710653307, 84597831625, 84484289592, 84370027383,
  84255045175, 84139343150, 84022921497, 83905780419, 83787920119, 83669340801, 83550042671, 83430025935, 83309290799, 83187837470,
  83065666152, 82942777055, 82819170387, 82694846354, 82569805159, 82444047003, 82317572084, 82190380597, 82062472733, 81933848679,
  81804508618, 81674452728, 81543681183, 81412194151, 81279991794, 81147074268, 81013441724, 80879094307, 80744032156, 80608255402,
  80471764168, 80334558567, 80196638703, 80058004672, 79918656559, 79778594437, 79637818370, 79496328409, 79354124595, 79211206954,
  79067575502, 78923230238, 78778171151, 78632398216, 78485911389, 78338710613, 78190795814, 78042166899, 77892823761, 77742766271,
  77591994285, 77440507636, 77288306138, 77135389585, 76981757747, 76827410372, 76672347185, 76516567886, 76360072149, 76202859622,
  76044929926, 75886282652, 75726917362, 75566833589, 75406030832, 75244508558, 75082266197, 74919303143, 74755618751, 74591212336,
  74426083172, 74260230488, 74093653466, 73926351241, 73758322896, 73589567461, 73420083906, 73249871143, 73078928018, 72907253308,
  72734845717, 72561703871, 72387826311, 72213211485, 72037857742, 71861763322, 71684926342, 71507344786, 71329016484, 71149939092,
  70970110056, 70789531498, 70608205586, 70426134368, 70243319731, 70059763607, 69875467892, 69690435165, 69504666644, 69318164156,
  69130929490, 68942964399, 68754270596, 68564849760, 68374703530, 68183833509, 67992241217, 67799928181, 67606895892, 67413145803,
  67218679328, 67023497844, 66827602641, 66630995021, 66433676246, 66235647541, 66036910091, 65837464993, 65637313355, 65436456246,
  65234894696, 65032629695, 64829662194, 64625993103, 64421623293, 64216553541, 64010784636, 63804317326, 63597152319, 63389290281,
  63180731836, 62971478241, 62761531269, 62550891284, 62339558722, 62127533860, 61914816930, 61701408237, 61487307922, 61272516080,
  61057033491, 60840860151, 60623996008, 60406440962, 60188194865, 59969257519, 59749628676, 59529308170, 59308295650, 59086590712,
  58864192901, 58641101844, 58417316975, 58192837673, 57967663402, 57741793425, 57515227388, 57287964579, 57060004075, 56831344891,
  56601985977, 56371926219, 56141164596, 55909699858, 55677530686, 55444655689, 55211073404, 54976782465, 54741781255, 54506068080,
  54269641163, 54032498910, 53794639513, 53556060676, 53316760433, 53076736629, 52835986840, 52594508859, 52352300035, 52109358008,
  51865679865, 51621262877, 51376104117, 51130200518, 50883548916, 50636145983, 50387988222, 50139072017, 49889393597, 49638949034,
  49387734245, 49135744932, 48882976797, 48629425151, 48375085096, 48119951514, 47864019050, 47607282097, 47349734786, 47091370957,
  46832184148, 46572167568, 46311314159, 46049616364, 45787066210, 45523655269, 45259374612, 44994214758, 44728165619, 44461216427,
  44193355684, 43924570972, 43654848884, 43384174870, 43112533034, 42839905889, 42566273994, 42291615504, 42015905510, 41739114314,
  41461847470, 41184112900, 40905897225, 40627181461, 40347973549, 40068270608, 39788163334, 39507477426, 39226293171, 38944607556,
  38662417529, 38379719994, 38096511814, 37812789806, 37528550745, 37243785455, 36958496524, 36672680583, 36386334216, 36099453955,
  35812036281, 35524071431, 35235561978, 34946504240, 34656894493, 34366728927, 34075997221, 33784701934, 33492839102, 33200404669,
  32907394528, 32613804502, 32319630349, 32024867752, 31729505397, 31433545758, 31136984296, 30839816392, 30542037346, 30243642377,
  29944714391, 29645321766, 29345283164, 29044608197, 28743276586, 28441282830, 28138636717, 27835317159, 27531318363, 27226729445,
  26921449213, 26615471486, 26308789988, 26001398281, 25693289810, 25384457897, 25074912841, 24764630478, 24453603687, 24141825152,
  23829305428, 23516018834, 23201957581, 22887132377, 22571516284, 22255158495, 21938012150, 21620048995, 21301260024, 20981635959,
  20661167304, 20339865169, 20017698643, 19694657444, 19370731032, 19045908526, 18720201238, 18393575154, 18066018417, 17737518839,
  17408098162, 17077727236, 16746340678, 16413979036, 16080615838, 15746213969, 15410799288, 15074311635, 14736786434, 14398149290,
  14058421403, 13717573982, 13375586205, 13032442161, 12688117577, 12342586976, 11995831460, 11647827395, 11298550282, 10947976396,
  10596073426, 10242837336, 9888212795, 9532167974, 9174669314, 8815681082, 8455165084, 8093081539, 7729386892, 7364035718,
  6996978678, 6628174326, 6257550798, 5885046296, 5510593791, 5134119761, 4755543517, 4374776633, 3991720549, 3606269703,
  3218293002, 2827649480, 2434177035, 2037686081, 1637954097, 1234709423, 827620280, 416266203, 0]

private def eVec130 : List Nat :=
[0, 3774336, 7545504, 11313469, 15078199, 18839658, 22597815, 26352634, 30104083, 33852128,
  37596735, 41337871, 45075503, 48809597, 52540120, 56267039, 59990322, 63709934, 67425843, 71138016,
  74846421, 78551024, 82251792, 85948694, 89641696, 93330767, 97015872, 100696981, 104374061, 108047080,
  111716005, 115380804, 119041445, 122697897, 126350127, 129998104, 133641795, 137281169, 140916195, 144546840,
  148173074, 151794864, 155412180, 159024990, 162633262, 166236967, 169836072, 173430547, 177020360, 180605482,
  184185880, 187761524, 191332384, 194898429, 198459628, 202015952, 205567369, 209113849, 212655362, 216191878,
  219723367, 223249799, 226771143, 230287371, 233798451, 237304356, 240805054, 244300516, 247790713, 251275615,
  254755193, 258229419, 261698261, 265161692, 268619683, 272072203, 275519226, 278960721, 282396660, 285827015,
  289251756, 292670856, 296084285, 299492016, 302894021, 306290270, 309680736, 313065392, 316444208, 319817158,
  323184213, 326545345, 329900528, 333249733, 336592934, 339930102, 343261210, 346586231, 349905139, 353217905,
  356524504, 359824907, 363119089, 366407022, 369688681, 372964037, 376233066, 379495740, 382752033, 386001919,
  389245372, 392482366, 395712874, 398936872, 402154332, 405365230, 408569539, 411767235, 414958291, 418142682,
  421320384, 424491370, 427655616, 430813097, 433963787, 437107663, 440244698, 443374868, 446498150, 449614517,
  452723947, 455826414, 458921894, 462010363, 465091797, 468166171, 471233463, 474293649, 477346703, 480392604,
  483431327, 486462849, 489487146, 492504195, 495513974, 498516458, 501511626, 504499453, 507479917, 510452996,
  513418667, 516376907, 519327693, 522271004, 525206817, 528135110, 531055860, 533969046, 536874647, 539772639,
  542663001, 545545712, 548420749, 551288093, 554147720, 556999611, 559843743, 562680096, 565508648, 568329379,
  571142268, 573947295, 576744437, 579533676, 582314990, 585088360, 587853764, 590611184, 593360598, 596101986,
  598835330, 601560609, 604277803, 606986893, 609687859, 612380682, 615065343, 617741822, 620410100, 623070159,
  625721978, 628365541, 631000827, 633627818, 636246495, 638856841, 641458836, 644052463, 646637703, 649214539,
  651782951, 654342923, 656894437, 659437474, 661972018, 664498051, 667015555, 669524513, 672024908, 674516724,
  676999942, 679474545, 681940519, 684397844, 686846505, 689286486, 691717770, 694140340, 696554180, 698959275,
  701355608, 703743163, 706121925, 708491877, 710853005, 713205292, 715548723, 717883283, 720208956, 722525728,
  724833583, 727132507, 729422484, 731703500, 733975540, 736238590, 738492635, 740737661, 742973654, 745200599,
  747418482, 749627290, 751827009, 754017624, 756199123, 758371491, 760534715, 762688782, 764833679, 766969392,
  769095909, 771213216, 773321301, 775420150, 777509752, 779590093, 781661162, 783722945, 785775431, 787818607,
  789852462, 791876983, 793892158, 795897976, 797894426, 799881495, 801859172, 803827446, 805786305, 807735739,
  809675736, 811606286, 813527377, 815438998, 817341140, 819233792, 821116942, 822990582, 824854700, 826709286,
  828554330, 830389823, 832215755, 834032115, 835838895, 837636084, 839423673, 841201653, 842970015, 844728749,
  846477847, 848217299, 849947097, 851667231, 853377694, 855078477, 856769570, 858450967, 860122659, 861784637,
  863436894, 865079421, 866712211, 868335256, 869948549, 871552082, 873145847, 874729837, 876304045, 877868464,
  879423087, 880967907, 882502917, 884028110, 885543479, 887049019, 888544723, 890030584, 891506597, 892972754,
  894429051, 895875481, 897312038, 898738717, 900155512, 901562418, 902959428, 904346539, 905723744, 907091038,
  908448417, 909795876, 911133409, 912461013, 913778681, 915086411, 916384198, 917672036, 918949923, 920217853,
  921475823, 922723830, 923961868, 925189935, 926408027, 927616140, 928814271, 930002417, 931180574, 932348740,
  933506910, 934655083, 935793256, 936921426, 938039589, 939147745, 940245890, 941334021, 942412138, 943480237,
  944538317, 945586375, 946624411, 947652421, 948670405, 949678361, 950676288, 951664184, 952642048, 953609878,
  954567675, 955515436, 956453161, 957380850, 958298501, 959206114, 960103689, 960991225, 961868722, 962736179,
  963593598, 964440977, 965278317, 966105618, 966922881, 967730105, 968527292, 969314442, 970091555, 970858633,
  971615676, 972362685, 973099662, 973826607, 974543522, 975250408, 975947267, 976634100, 977310909, 977977696,
  978634462, 979281210, 979917941, 980544657, 981161362, 981768056, 982364743, 982951426, 983528105, 984094786,
  984651469, 985198159, 985734858, 986261568, 986778295, 987285039, 987781806, 988268598, 988745420, 989212274,
  989669164, 990116094, 990553069, 990980092, 991397167, 991804299, 992201492, 992588749, 992966077, 993333479,
  993690960, 994038525, 994376178, 994703925, 995021771, 995329720, 995627779, 995915952, 996194245, 996462663,
  996721213, 996969898, 997208727, 997437703, 997656834, 997866126, 998065584, 998255214, 998435024, 998605020,
  998765207, 998915593, 999056185, 999186989, 999308011, 999419260, 999520742, 999612465, 999694434, 999766659,
  999829146, 999881902, 999924936, 999958255, 999981867, 999995779, 1000000000, 999994537, 999979400, 999954595,
  999920131, 999876017, 999822261, 999758871, 999685857, 999603227, 999510989, 999409153, 999297727, 999176721,
  999046144, 998906005, 998756313, 998597078, 998428309, 998250015, 998062207, 997864893, 997658085, 997441791,
  997216022, 996980787, 996736097, 996481962, 996218392, 995945397, 995662989, 995371177, 995069972, 994759385,
  994439426, 994110106, 993771436, 993423428, 993066091, 992699438, 992323479, 991938226, 991543690, 991139882,
  990726814, 990304498, 989872945, 989432168, 988982177, 988522984, 988054603, 987577044, 987090320, 986594444,
  986089427, 985575282, 985052021, 984519658, 983978204, 983427673, 982868077, 982299429, 981721742, 981135029,
  980539304, 979934580, 979320869, 978698185, 978066543, 977425955, 976776434, 976117996, 975450653, 974774419,
  974089309, 973395336, 972692514, 971980859, 971260383, 970531102, 969793030, 969046181, 968290570, 967526211,
  966753120, 965971311, 965180800, 964381600, 963573728, 962757198, 961932025, 961098225, 960255813, 959404805,
  958545216, 957677062, 956800358, 955915120, 955021363, 954119105, 953208360, 952289144, 951361474, 950425366,
  949480836, 948527900, 947566575, 946596877, 945618822, 944632427, 943637709, 942634683, 941623368, 940603780,
  939575935, 938539850, 937495543, 936443031, 935382330, 934313457, 933236431, 932151268, 931057985, 929956599,
  928847130, 927729592, 926604005, 925470386, 924328752, 923179122, 922021512, 920855941, 919682426, 918500986,
  917311638, 916114401, 914909292, 913696329, 912475530, 911246915, 910010500, 908766305, 907514347, 906254644,
  904987216, 903712081, 902429257, 901138762, 899840615, 898534835, 897221441, 895900450, 894571882, 893235756,
  891892089, 890540902, 889182212, 887816039, 886442401, 885061318, 883672808, 882276891, 880873585, 879462909,
  878044884, 876619526, 875186857, 873746894, 872299659, 870845170, 869383447, 867914510, 866438379, 864955074,
  863464616, 861967025, 860462321, 858950525, 857431657, 855905739, 854372791, 852832834, 851285890, 849731979,
  848171123, 846603342, 845028660, 843447096, 841858673, 840263412, 838661336, 837052464, 835436821, 833814427,
  832185305, 830549476, 828906963, 827257788, 825601973, 823939540, 822270513, 820594912, 818912761, 817224081,
  815528897, 813827229, 812119101, 810404535, 808683554, 806956181, 805222438, 803482349, 801735935, 799983219,
  798224225, 796458976, 794687494, 792909801, 791125922, 789335879, 787539694, 785737391, 783928993, 782114523,
  780294003, 778467457, 776634908, 774796378, 772951890, 771101468, 769245135, 767382913, 765514826, 763640896,
  761761147, 759875601, 757984281, 756087211, 754184412, 752275909, 750361724, 748441880, 746516399, 744585305,
  742648621, 740706369, 738758572, 736805253, 734846434, 732882139, 730912390, 728937209, 726956620, 724970645,
  722979306, 720982627, 718980629, 716973335, 714960769, 712942951, 710919905, 708891653, 706858217, 704819619,
  702775883, 700727029, 698673081, 696614060, 694549989, 692480889, 690406783, 688327693, 686243640, 684154647,
  682060735, 679961927, 677858243, 675749706, 673636338, 671518159, 669395192, 667267459, 665134980, 662997777,
  660855872, 658709285, 656558039, 654402154, 652241652, 650076553, 647906880, 645732652, 643553891, 641370618,
  639182854, 636990633, 634793989, 632592957, 630387570, 628177863, 625963867, 623745616, 621523143, 619296480,
  617065660, 614830714, 612591674, 610348572, 608101439, 605850306, 603595204, 601336163, 599073213, 596806385,
  594535708, 592261213, 589982928, 587700882, 585415105, 583125625, 580832471, 578535670, 576235252, 573931244,
  571623673, 569312566, 566997952, 564679857, 562358308, 560033331, 557704953, 555373199, 553038097, 550699671,
  548357947, 546012951, 543664708, 541313242, 538958579, 536600743, 534239758, 531875649, 529508440, 527138155,
  524764817, 522388449, 520009076, 517626719, 515241403, 512853150, 510461982, 508067922, 505670992, 503271215,
  500868611, 498463204, 496055013, 493644062, 491230371, 488813961, 486394853, 483973067, 481548626, 479121548,
  476691854, 474259564, 471824699, 469387278, 466947320, 464504845, 462059874, 459612423, 457162514, 454710165,
  452255394, 449798220, 447338662, 444876737, 442412465, 439945863, 437476950, 435005742, 432532258, 430056515,
  427578530, 425098321, 422615905, 420131299, 417644519, 415155583, 412664507, 410171307, 407676000, 405178602,
  402679129, 400177597, 397674022, 395168419, 392660805, 390151194, 387639602, 385126044, 382610536, 380093092,
  377573728, 375052457, 372529295, 370004256, 367477355, 364948606, 362418023, 359885621, 357351413, 354815413,
  352277635, 349738092, 347196799, 344653769, 342109015, 339562550, 337014387, 334464540, 331913022, 329359845,
  326806668, 324253491, 321700314, 319147137, 316593960, 314040783, 311487606, 308934429, 306381252, 303828075,
  301274898, 298721721, 296168544, 293615367, 291062190, 288509013, 285955836, 283402659, 280849482, 278296305,
  275743128, 273189951, 270636774, 268083597, 265530420, 262977243, 260424066, 257870889, 255317712, 252764535,
  250211358, 247658181, 245105004, 242551827, 239998650, 237445473, 234892296, 232339119, 229785942, 227232765,
  224679588, 222126411, 219573234, 217020057, 214466880, 211913703, 209360526, 206807349, 204254172, 201700995,
  199147818, 196594641, 194041464, 191488287, 188935110, 186381933, 183828756, 181275579, 178722402, 176169225,
  173616048, 171062871, 168509694, 165956517, 163403340, 160850163, 158296986, 155743809, 153190632, 150637455,
  148084278, 145531101, 142977924, 140424747, 137871570, 135318393, 132765216, 130212039, 127658862, 125105685,
  122552508, 119999331, 117446154, 114892977, 112339800, 109786623, 107233446, 104680269, 102127092, 99573915,
  97020738, 94467561, 91914384, 89361207, 86808030, 84254853, 81701676, 79148499, 76595322, 74042145,
  71488968, 68935791, 66382614, 63829437, 61276260, 58723083, 56169906, 53616729, 51063552, 48510375,
  45957198, 43404021, 40850844, 38297667, 35744490, 33191313, 30638136, 28084958, 25531780, 22978602,
  20425424, 17872246, 15319068, 12765890, 10212712, 7659534, 5106356, 2553178, 0]

private def u130 : List Nat :=
[0, 366428804, 732138102, 1097127895, 1461398183, 1824948965, 2187780242, 2549892014, 2911284281, 3271957043,
  3631910301, 3991144053, 4349658299, 4707453040, 5064528276, 5420884007, 5776520233, 6131436954, 6485634170, 6839111881,
  7191870088, 7543908789, 7895227984, 8245827674, 8595707859, 8944868539, 9293309714, 9641031384, 9988033549, 10334316210,
  10679879365, 11024723015, 11368847160, 11712251800, 12054936935, 12396902565, 12738148690, 13078675310, 13418482425, 13757570036,
  14095938141, 14433586742, 14770515838, 15106725429, 15442215515, 15776986096, 16111037172, 16444368743, 16776980809, 17108873371,
  17440046427, 17770499978, 18100234024, 18429248566, 18757543603, 19085119135, 19411975162, 19738111684, 20063528701, 20388226214,
  20712204221, 21035462723, 21358001720, 21679821212, 22000921199, 22321301681, 22640962659, 22959904132, 23278126100, 23595628564,
  23912411522, 24228474975, 24543818923, 24858443365, 25172348302, 25485533734, 25797999661, 26109746083, 26420773000, 26731080413,
  27040668320, 27349536722, 27657685618, 27965115009, 28271824895, 28577815276, 28883086152, 29187637522, 29491469387, 29794581747,
  30096974602, 30398647951, 30699601795, 30999836133, 31299350966, 31598146294, 31896222116, 32193578433, 32490215244, 32786132550,
  33081330350, 33375808646, 33669567435, 33962606719, 34254926497, 34546526770, 34837407537, 35127568799, 35417010555, 35705732806,
  35993735551, 36281018791, 36567582526, 36853426755, 37138551479, 37422956697, 37706642410, 37989608617, 38271855319, 38553382515,
  38834190206, 39114278392, 39393647072, 39672296248, 39950225918, 40227436082, 40503926741, 40779697895, 41054749544, 41329081688,
  41602694327, 41875587461, 42147761090, 42419215214, 42689949834, 42959964948, 43229260557, 43497836661, 43765693260, 44032830355,
  44299247945, 44564946030, 44829924611, 45094183687, 45357723259, 45620543326, 45882643890, 46144024949, 46404686503, 46664628553,
  46923851099, 47182354140, 47440137677, 47697201710, 47953546239, 48209171264, 48464076785, 48718262802, 48971729315, 49224476323,
  49476503827, 49727811827, 49978400323, 50228269315, 50477418803, 50725848787, 50973559267, 51220550243, 51466821715, 51712373682,
  51957206145, 52201319105, 52444712560, 52687386510, 52929340956, 53170575898, 53411091335, 53650887268, 53889963696, 54128320619,
  54365958038, 54602875952, 54839074361, 55074553265, 55309312665, 55543352559, 55776672948, 56009273831, 56241155209, 56472317081,
  56702759448, 56932482309, 57161485664, 57389769514, 57617333858, 57844178696, 58070304027, 58295709853, 58520396172, 58744362984,
  58967610290, 59190138089, 59411946381, 59633035167, 59853404446, 60073054218, 60291984483, 60510195241, 60727686491, 60944458234,
  61160510470, 61375843199, 61590456420, 61804350134, 62017524340, 62229979039, 62441714230, 62652729914, 62863026090, 63072602759,
  63281459920, 63489597574, 63697015720, 63903714359, 64109693490, 64314953114, 64519493232, 64723313842, 64926414945, 65128796541,
  65330458630, 65531401213, 65731624289, 65931127859, 66129911922, 66327976479, 66525321531, 66721947077, 66917853118, 67113039653,
  67307506683, 67501254209, 67694282231, 67886590748, 68078179761, 68269049270, 68459199276, 68648629778, 68837340777, 69025332274,
  69212604268, 69399156760, 69584989750, 69770103238, 69954497225, 70138171711, 70321126696, 70503362180, 70684878165, 70865674648,
  71045751631, 71225109114, 71403747098, 71581665582, 71758864567, 71935344052, 72111104038, 72286144525, 72460465513, 72634067002,
  72806948992, 72979111482, 73150554473, 73321277965, 73491281958, 73660566452, 73829131446, 73996976942, 74164102937, 74330509432,
  74496196427, 74661163921, 74825411914, 74988940406, 75151749397, 75313838886, 75475208873, 75635859358, 75795790340, 75955001819,
  76113493794, 76271266265, 76428319232, 76584652694, 76740266650, 76895161100, 77049336044, 77202791481, 77355527410, 77507543831,
  77658840743, 77809418146, 77959276039, 78108414421, 78256833293, 78404532653, 78551512501, 78697772836, 78843313658, 78988134967,
  79132236762, 79275619042, 79418281807, 79560225056, 79701448789, 79841953006, 79981737706, 80120802889, 80259148555, 80396774704,
  80533681334, 80669868446, 80805336039, 80940084114, 81074112670, 81207421707, 81340011225, 81471881224, 81603031705, 81733462667,
  81863174111, 81992166036, 82120438443, 82247991332, 82374824704, 82500938559, 82626332898, 82751007721, 82874963028, 82998198821,
  83120715100, 83242511866, 83363589119, 83483946861, 83603585092, 83722503813, 83840703027, 83958182732, 84074942931, 84190983624,
  84306304813, 84420906500, 84534788685, 84647951370, 84760394557, 84872118246, 84983122440, 85093407140, 85202972347, 85311818063,
  85419944289, 85527351027, 85634038278, 85740006044, 85845254327, 85949783128, 86053592448, 86156682289, 86259052653, 86360703540,
  86461634952, 86561846890, 86661339356, 86760112350, 86858165873, 86955499926, 87052114510, 87148009625, 87243185272, 87337641451,
  87431378161, 87524395404, 87616693177, 87708271481, 87799130316, 87889269680, 87978689573, 88067389994, 88155370941, 88242632413,
  88329174408, 88414996924, 88500099960, 88584483514, 88668147583, 88751092165, 88833317258, 88914822859, 88995608966, 89075675575,
  89155022684, 89233650290, 89311558390, 89388746981, 89465216059, 89540965622, 89615995666, 89690306188, 89763897185, 89836768653,
  89908920589, 89980352990, 90051065853, 90121059174, 90190332950, 90258887178, 90326721855, 90393836978, 90460232544, 90525908551,
  90590864995, 90655101874, 90718619186, 90781416929, 90843495100, 90904853697, 90965492719, 91025412164, 91084612030, 91143092317,
  91200853023, 91257894147, 91314215689, 91369817649, 91424700026, 91478862821, 91532306034, 91585029666, 91637033718, 91688318190,
  91738883085, 91788728404, 91837854148, 91886260321, 91933946924, 91980913961, 92027161435, 92072689349, 92117497707, 92161586512,
  92204955769, 92247605483, 92289535658, 92330746299, 92371237412, 92411009002, 92450061075, 92488393637, 92526006694, 92562900252,
  92599074319, 92634528901, 92669264006, 92703279640, 92736575811, 92769152527, 92801009795, 92832147624, 92862566021, 92892264994,
  92921244551, 92949504701, 92977045451, 93003866809, 93029968784, 93055351383, 93080014615, 93103958487, 93127183006, 93149688180,
  93171474017, 93192540523, 93212887704, 93232515567, 93251424118, 93269613362, 93287083304, 93303833948, 93319865298, 93335177358,
  93349770129, 93363643614, 93376797813, 93389232726, 93400948352, 93411944689, 93422221734, 93431779482, 93440617928, 93448737064,
  93456136882, 93462817372, 93468778521, 93474020316, 93478542742, 93482345782, 93485429419, 93487793634, 93489438408, 93490363721,
  93490569551, 93490055877, 93488822678, 93486869931, 93484197613, 93480805703, 93476694178, 93471863015, 93466312192, 93460041687,
  93453051479, 93445341547, 93436911870, 93427762428, 93417893202, 93407304173, 93395995323, 93383966636, 93371218095, 93357749685,
  93343561393, 93328653205, 93313025109, 93296677095, 93279609153, 93261821275, 93243313454, 93224085684, 93204137961, 93183470282,
  93162082645, 93139975050, 93117147498, 93093599991, 93069332534, 93044345132, 93018637792, 92992210523, 92965063335, 92937196239,
  92908609249, 92879302380, 92849275648, 92818529070, 92787062664, 92754876453, 92721970458, 92688344702, 92653999210, 92618934007,
  92583149121, 92546644579, 92509420412, 92471476649, 92432813323, 92393430466, 92353328111, 92312506293, 92270965048, 92228704411,
  92185724419, 92142025110, 92097606522, 92052468693, 92006611663, 91960035471, 91912740156, 91864725758, 91815992318, 91766539875,
  91716368469, 91665478139, 91613868925, 91561540866, 91508494000, 91454728365, 91400243998, 91345040936, 91289119213, 91232478864,
  91175119922, 91117042417, 91058246381, 90998731841, 90938498824, 90877547355, 90815877456, 90753489147, 90690382446, 90626557368,
  90562013925, 90496752126, 90430771977, 90364073481, 90296656636, 90228521438, 90159667878, 90090095943, 90019805615, 89948796871,
  89877069683, 89804624018, 89731459838, 89657577097, 89582975745, 89507655724, 89431616969, 89354859408, 89277382961, 89199187539,
  89120273045, 89040639374, 88960286409, 88879214024, 88797422082, 88714910434, 88631678919, 88547727361, 88463055573, 88377663350,
  88291550472, 88204716700, 88117161815, 88028885614, 87939887913, 87850168543, 87759727352, 87668564203, 87576678980, 87484071578,
  87390741906, 87296689888, 87201915462, 87106418579, 87010199204, 86913257314, 86815592901, 86717205966, 86618096522, 86518264595,
  86417710220, 86316433445, 86214434326, 86111712929, 86008269330, 85904103615, 85799215877, 85693606218, 85587274748, 85480221584,
  85372446851, 85263950681, 85154733213, 85044794591, 84934134965, 84822754491, 84710653331, 84597831648, 84484289615, 84370027406,
  84255045198, 84139343173, 84022921520, 83905780442, 83787920142, 83669340824, 83550042694, 83430025958, 83309290822, 83187837493,
  83065666175, 82942777078, 82819170410, 82694846377, 82569805182, 82444047026, 82317572107, 82190380620, 82062472755, 81933848701,
  81804508640, 81674452750, 81543681205, 81412194173, 81279991816, 81147074290, 81013441746, 80879094329, 80744032178, 80608255424,
  80471764190, 80334558589, 80196638725, 80058004694, 79918656581, 79778594459, 79637818392, 79496328430, 79354124616, 79211206975,
  79067575523, 78923230259, 78778171172, 78632398237, 78485911410, 78338710634, 78190795835, 78042166920, 77892823782, 77742766292,
  77591994306, 77440507657, 77288306159, 77135389606, 76981757768, 76827410392, 76672347205, 76516567906, 76360072169, 76202859642,
  76044929946, 75886282672, 75726917382, 75566833609, 75406030852, 75244508578, 75082266217, 74919303163, 74755618771, 74591212356,
  74426083192, 74260230508, 74093653485, 73926351260, 73758322915, 73589567480, 73420083925, 73249871162, 73078928037, 72907253327,
  72734845736, 72561703890, 72387826330, 72213211504, 72037857761, 71861763341, 71684926361, 71507344805, 71329016503, 71149939110,
  70970110074, 70789531516, 70608205604, 70426134386, 70243319749, 70059763625, 69875467910, 69690435183, 69504666662, 69318164174,
  69130929508, 68942964417, 68754270614, 68564849778, 68374703548, 68183833526, 67992241234, 67799928198, 67606895909, 67413145820,
  67218679345, 67023497861, 66827602658, 66630995038, 66433676263, 66235647558, 66036910108, 65837465010, 65637313372, 65436456263,
  65234894713, 65032629711, 64829662210, 64625993119, 64421623309, 64216553557, 64010784652, 63804317342, 63597152335, 63389290297,
  63180731852, 62971478257, 62761531285, 62550891300, 62339558738, 62127533876, 61914816945, 61701408252, 61487307937, 61272516095,
  61057033506, 60840860166, 60623996023, 60406440977, 60188194880, 59969257534, 59749628691, 59529308185, 59308295665, 59086590727,
  58864192916, 58641101858, 58417316989, 58192837687, 57967663416, 57741793439, 57515227402, 57287964593, 57060004089, 56831344905,
  56601985991, 56371926233, 56141164610, 55909699872, 55677530700, 55444655703, 55211073417, 54976782478, 54741781268, 54506068093,
  54269641176, 54032498923, 53794639526, 53556060689, 53316760446, 53076736642, 52835986853, 52594508872, 52352300048, 52109358021,
  51865679877, 51621262889, 51376104129, 51130200530, 50883548928, 50636145995, 50387988234, 50139072029, 49889393609, 49638949046,
  49387734257, 49135744944, 48882976809, 48629425163, 48375085107, 48119951525, 47864019061, 47607282108, 47349734797, 47091370968,
  46832184159, 46572167579, 46311314170, 46049616375, 45787066221, 45523655280, 45259374623, 44994214769, 44728165630, 44461216437,
  44193355694, 43924570982, 43654848894, 43384174880, 43112533044, 42839905899, 42566274004, 42291615514, 42015905520, 41739114324,
  41461847480, 41184112910, 40905897235, 40627181470, 40347973558, 40068270617, 39788163343, 39507477435, 39226293180, 38944607565,
  38662417538, 38379720003, 38096511823, 37812789815, 37528550754, 37243785464, 36958496533, 36672680591, 36386334224, 36099453963,
  35812036289, 35524071439, 35235561986, 34946504248, 34656894501, 34366728935, 34075997229, 33784701942, 33492839110, 33200404677,
  32907394536, 32613804509, 32319630356, 32024867759, 31729505404, 31433545765, 31136984303, 30839816399, 30542037353, 30243642384,
  29944714398, 29645321773, 29345283171, 29044608204, 28743276593, 28441282836, 28138636723, 27835317165, 27531318369, 27226729451,
  26921449219, 26615471492, 26308789994, 26001398287, 25693289816, 25384457903, 25074912847, 24764630484, 24453603693, 24141825157,
  23829305433, 23516018839, 23201957586, 22887132382, 22571516289, 22255158500, 21938012155, 21620049000, 21301260029, 20981635964,
  20661167309, 20339865174, 20017698648, 19694657448, 19370731036, 19045908530, 18720201242, 18393575158, 18066018421, 17737518843,
  17408098166, 17077727240, 16746340682, 16413979040, 16080615842, 15746213973, 15410799292, 15074311638, 14736786437, 14398149293,
  14058421406, 13717573985, 13375586208, 13032442164, 12688117580, 12342586979, 11995831463, 11647827398, 11298550285, 10947976399,
  10596073429, 10242837338, 9888212797, 9532167976, 9174669316, 8815681084, 8455165086, 8093081541, 7729386894, 7364035720,
  6996978680, 6628174328, 6257550800, 5885046298, 5510593793, 5134119762, 4755543518, 4374776634, 3991720550, 3606269704,
  3218293003, 2827649481, 2434177036, 2037686082, 1637954098, 1234709424, 827620281, 416266204, 0]

private def c169_out : List Nat :=
[0, 356316965, 711974259, 1066971527, 1421308417, 1774984580, 2127999668, 2480353335, 2832045237, 3183075033,
  3533442383, 3883146949, 4232188396, 4580566390, 4928280600, 5275330695, 5621716348, 5967437234, 6312493028, 6656883408,
  7000608054, 7343666649, 7686058875, 8027784419, 8368842968, 8709234211, 9048957839, 9388013545, 9726401024, 10064119972,
  10401170088, 10737551072, 11073262626, 11408304454, 11742676261, 12076377754, 12409408642, 12741768636, 13073457448, 13404474793,
  13734820386, 14064493944, 14393495186, 14721823834, 15049479609, 15376462236, 15702771440, 16028406949, 16353368492, 16677655799,
  17001268602, 17324206635, 17646469633, 17968057334, 18288969475, 18609205797, 18928766040, 19247649948, 19565857266, 19883387740,
  20200241117, 20516417146, 20831915578, 21146736164, 21460878659, 21774342817, 22087128394, 22399235149, 22710662840, 23021411229,
  23331480077, 23640869148, 23949578207, 24257607020, 24564955355, 24871622981, 25177609669, 25482915190, 25787539317, 26091481825,
  26394742490, 26697321089, 26999217400, 27300431204, 27600962281, 27900810414, 28199975386, 28498456982, 28796254989, 29093369194,
  29389799386, 29685545355, 29980606892, 30274983790, 30568675842, 30861682843, 31154004590, 31445640879, 31736591510, 32026856282,
  32316434996, 32605327454, 32893533460, 33181052818, 33467885333, 33754030813, 34039489065, 34324259898, 34608343123, 34891738551,
  35174445994, 35456465266, 35737796181, 36018438555, 36298392205, 36577656949, 36856232605, 37134118994, 37411315937, 37687823256,
  37963640774, 38238768315, 38513205705, 38786952770, 39060009338, 39332375236, 39604050294, 39875034343, 40145327214, 40414928739,
  40683838752, 40952057087, 41219583579, 41486418064, 41752560380, 42018010365, 42282767858, 42546832700, 42810204731, 43072883793,
  43334869730, 43596162385, 43856761603, 44116667230, 44375879112, 44634397097, 44892221033, 45149350769, 45405786156, 45661527045,
  45916573287, 46170924736, 46424581245, 46677542669, 46929808863, 47181379684, 47432254988, 47682434634, 47931918480, 48180706387,
  48428798214, 48676193823, 48922893076, 49168895836, 49414201967, 49658811333, 49902723799, 50145939232, 50388457499, 50630278468,
  50871402007, 51111827985, 51351556272, 51590586740, 51828919260, 52066553704, 52303489946, 52539727859, 52775267318, 53010108199,
  53244250378, 53477693731, 53710438137, 53942483473, 54173829619, 54404476455, 54634423861, 54863671718, 55092219908, 55320068314,
  55547216820, 55773665309, 55999413667, 56224461778, 56448809529, 56672456807, 56895403499, 57117649494, 57339194680, 57560038947,
  57780182185, 57999624284, 58218365137, 58436404635, 58653742672, 58870379140, 59086313934, 59301546948, 59516078078, 59729907220,
  59943034270, 60155459126, 60367181685, 60578201846, 60788519507, 60998134569, 61207046931, 61415256494, 61622763160, 61829566830,
  62035667407, 62241064794, 62445758895, 62649749614, 62853036855, 63055620524, 63257500527, 63458676770, 63659149160, 63858917605,
  64057982012, 64256342290, 64453998348, 64650950096, 64847197444, 65042740302, 65237578581, 65431712193, 65625141051, 65817865066,
  66009884152, 66201198223, 66391807192, 66581710975, 66770909486, 66959402641, 67147190356, 67334272547, 67520649131, 67706320026,
  67891285150, 68075544421, 68259097758, 68441945081, 68624086309, 68805521363, 68986250163, 69166272630, 69345588686, 69524198254,
  69702101255, 69879297613, 70055787251, 70231570093, 70406646064, 70581015088, 70754677090, 70927631996, 71099879733, 71271420226,
  71442253403, 71612379191, 71781797519, 71950508314, 72118511505, 72285807021, 72452394792, 72618274748, 72783446820, 72947910938,
  73111667034, 73274715040, 73437054887, 73598686509, 73759609838, 73919824808, 74079331353, 74238129407, 74396218905, 74553599782,
  74710271974, 74866235416, 75021490045, 75176035798, 75329872613, 75483000427, 75635419178, 75787128804, 75938129245, 76088420439,
  76238002327, 76386874848, 76535037944, 76682491555, 76829235622, 76975270087, 77120594893, 77265209981, 77409115295, 77552310778,
  77694796374, 77836572026, 77977637680, 78117993279, 78257638769, 78396574096, 78534799205, 78672314043, 78809118556, 78945212691,
  79080596396, 79215269617, 79349232303, 79482484402, 79615025863, 79746856634, 79877976665, 80008385905, 80138084303, 80267071810,
  80395348376, 80522913951, 80649768486, 80775911932, 80901344240, 81026065361, 81150075248, 81273373851, 81395961123, 81517837016,
  81639001483, 81759454475, 81879195946, 81998225848, 82116544134, 82234150757, 82351045670, 82467228827, 82582700181, 82697459686,
  82811507295, 82924842963, 83037466643, 83149378290, 83260577858, 83371065302, 83480840576, 83589903635, 83698254435, 83805892930,
  83912819076, 84019032828, 84124534142, 84229322973, 84333399278, 84436763013, 84539414135, 84641352600, 84742578365, 84843091387,
  84942891624, 85041979033, 85140353572, 85238015199, 85334963872, 85431199550, 85526722192, 85621531756, 85715628203, 85809011492,
  85901681583, 85993638436, 86084882012, 86175412271, 86265229175, 86354332686, 86442722765, 86530399375, 86617362479, 86703612039,
  86789148019, 86873970383, 86958079094, 87041474117, 87124155417, 87206122960, 87287376710, 87367916634, 87447742699, 87526854871,
  87605253117, 87682937405, 87759907704, 87836163981, 87911706206, 87986534348, 88060648376, 88134048261, 88206733973, 88278705483,
  88349962763, 88420505784, 88490334519, 88559448940, 88627849020, 88695534732, 88762506050, 88828762948, 88894305401, 88959133383,
  89023246870, 89086645837, 89149330260, 89211300116, 89272555381, 89333096031, 89392922044, 89452033398, 89510430070, 89568112038,
  89625079280, 89681331774, 89736869499, 89791692434, 89845800558, 89899193850, 89951872289, 90003835855, 90055084526, 90105618283,
  90155437104, 90204540969, 90252929858, 90300603749, 90347562622, 90393806456, 90439335230, 90484148922, 90528247511, 90571630975,
  90614299291, 90656252437, 90697490390, 90738013126, 90777820621, 90816912851, 90855289790, 90892951412, 90929897690, 90966128596,
  91001644102, 91036444177, 91070528791, 91103897912, 91136551506, 91168489539, 91199711976, 91230218781, 91260009917, 91289085347,
  91317445034, 91345088939, 91372017024, 91398229251, 91423725580, 91448505973, 91472570391, 91495918796, 91518551148, 91540467410,
  91561667544, 91582151511, 91601919275, 91620970799, 91639306047, 91656924984, 91673827575, 91690013785, 91705483581, 91720236931,
  91734273802, 91747594164, 91760197987, 91772085242, 91783255901, 91793709937, 91803447324, 91812468038, 91820772054, 91828359350,
  91835229905, 91841383698, 91846820710, 91851540923, 91855544320, 91858830886, 91861400606, 91863253468, 91864389460, 91864808572,
  91864510795, 91863496121, 91861764544, 91859316059, 91856150661, 91852268348, 91847669119, 91842352973, 91836319911, 91829569936,
  91822103050, 91813919258, 91805018565, 91795400977, 91785066502, 91774015148, 91762246924, 91749761840, 91736559907, 91722641137,
  91708005542, 91692653136, 91676583932, 91659797945, 91642295189, 91624075680, 91605139434, 91585486466, 91565116794, 91544030434,
  91522227402, 91499707716, 91476471392, 91452518447, 91427848898, 91402462761, 91376360052, 91349540786, 91322004978, 91293752643,
  91264783794, 91235098445, 91204696607, 91173578290, 91141743505, 91109192260, 91075924562, 91041940416, 91007239826, 90971822794,
  90935689320, 90898839402, 90861273035, 90822990213, 90783990927, 90744275165, 90703842911, 90662694148, 90620828855, 90578247007,
  90534948576, 90490933530, 90446201832, 90400753442, 90354588315, 90307706400, 90260107642, 90211791981, 90162759350, 90113009677,
  90062542883, 90011358882, 89959457582, 89906838882, 89853502674, 89799448841, 89744677257, 89689187787, 89632980284, 89576054592,
  89518410541, 89460047949, 89400966621, 89341166375, 89280647042, 89219408467, 89157450507, 89094773031, 89031375921, 88967259073,
  88902422393, 88836865797, 88770589212, 88703592577, 88635875840, 88567438961, 88498281908, 88428404660, 88357807205, 88286489539,
  88214451668, 88141693607, 88068215377, 87994017010, 87919098543, 87843460022, 87767101499, 87690023035, 87612224695, 87533706552,
  87454468684, 87374511175, 87293834116, 87212437602, 87130321733, 87047486614, 86963932355, 86879659069, 86794666874, 86708955891,
  86622526245, 86535378065, 86447511481, 86358926630, 86269623660, 86179602720, 86088863959, 85997407529, 85905233581, 85812342268,
  85718733742, 85624408155, 85529365663, 85433606420, 85337130580, 85239938295, 85142029715, 85043404989, 84944064262, 84844007678,
  84743235379, 84641747502, 84539544182, 84436625550, 84332991733, 84228642854, 84123579032, 84017800380, 83911307010, 83804099028,
  83696176534, 83587539622, 83478188378, 83368122883, 83257343210, 83145849424, 83033641582, 82920719733, 82807083917, 82692734166,
  82577670501, 82461892933, 82345401464, 82228196085, 82110276777, 81991643507, 81872296231, 81752234893, 81631459422, 81509969735,
  81387765734, 81264847306, 81141214324, 81016866644, 80891804105, 80766026530, 80639533724, 80512325474, 80384401546, 80255761688,
  80126405625, 79996333062, 79865543681, 79734037141, 79601813077, 79468871098, 79335210787, 79200831699, 79065733361, 78929915268,
  78793376883, 78656117638, 78518136928, 78379434112, 78240008511, 78099859406, 77958986035, 77817387589, 77675063213, 77532012000,
  77388232989, 77243725160, 77098487432, 76952518657, 76805817614, 76658383003, 76510213438, 76361307438, 76211663414, 76061279660,
  75910154331, 75758285416, 75605674502, 75452323211, 75298233078, 75143405515, 74987841974, 74831543880, 74674513187, 74516750807,
  74358258120, 74199036480, 74039087217, 73878411633, 73717011004, 73554886580, 73392039584, 73228471178, 73064182532, 72899174789,
  72733449066, 72567006453, 72399848011, 72231974738, 72063387642, 71894087702, 71724075869, 71553353067, 71381920153, 71209777995,
  71036927430, 70863369268, 70689104290, 70514133247, 70338456860, 70162075821, 69984990750, 69807202279, 69628711010, 69449517512,
  69269622324, 69089025954, 68907729397, 68725734047, 68543040216, 68359648272, 68175558460, 67990770992, 67805286135, 67619104031,
  67432224787, 67244649036, 67056376809, 66867408100, 66677742865, 66487381024, 66296322457, 66104567007, 65912114577, 65718964928,
  65525117781, 65330572816, 65135329775, 64939388251, 64742747794, 64545408019, 64347368384, 64148628642, 63949188269, 63749046578,
  63548202832, 63346656244, 63144405975, 62941451257, 62737791144, 62533424634, 62328350669, 62122568132, 61916075982, 61708872980,
  61500957826, 61292329154, 61082985737, 60872926181, 60662148713, 60450651812, 60238433809, 60025492825, 59811827144, 59597434706,
  59382313672, 59166461773, 58949876880, 58732556706, 58514498854, 58295700847, 58076160079, 57855873809, 57634839200, 57413053293,
  57190513000, 56967215112, 56743156247, 56518333019, 56292741736, 56066378539, 55839239392, 55611320073, 55382616159, 55153123016,
  54922835781, 54691749351, 54459858362, 54227157234, 53993639997, 53759300351, 53524131634, 53288126791, 53051278331, 52813578282,
  52575018138, 52335588819, 52095280521, 51854082665, 51611983776, 51368971325, 51125031539, 50880149121, 50634306900, 50387485319,
  50139661107, 49891447354, 49642903899, 49394057988, 49144815199, 48895173730, 48645127493, 48394678912, 48143826128, 47892567260,
  47640900409, 47388819266, 47136326283, 46883419500, 46630096934, 46376356584, 46122191905, 45867596266, 45612576711, 45357140366,
  45101266619, 44844948613, 44588202894, 44331022571, 44073410182, 43815387418, 43556918503, 43297996293, 43038623280, 42778806891,
  42518534921, 42257804940, 41996614480, 41734961063, 41472842169, 41210260352, 40947213064, 40683692551, 40419696157, 40155226470,
  39890280801, 39624867071, 39358971897, 39092576293, 38825688197, 38558304726, 38290516572, 38022149432, 37753283590, 37483916030,
  37214043696, 36943663491, 36672772273, 36401366857, 36129444014, 35856994565, 35584021095, 35310520231, 35036488554, 34761922592,
  34486818822, 34211167479, 33934971131, 33658226093, 33380928636, 33103074948, 32824654702, 32545670454, 32266118236, 31985993987,
  31705293595, 31424012880, 31142147595, 30859693419, 30576639032, 30292986904, 30008732491, 29723871169, 29438398233, 29152308896,
  28865686059, 28578598095, 28290863659, 28002492359, 27713463909, 27423772803, 27133428822, 26842410872, 26550713153, 26258424775,
  25965444539, 25671766257, 25377383646, 25082290261, 24786479539, 24489944794, 24192696317, 23894709936, 23595978522, 23296494750,
  22996269166, 22695276081, 22393507695, 22090974706, 21787650167, 21483583261, 21178727117, 20873053470, 20566553302, 20259217324,
  19951036028, 19642020511, 19332139848, 19021383745, 18709741648, 18397202661, 18083778081, 17769433878, 17454158180, 17137938782,
  16820797408, 16502704889, 16183595824, 15863510741, 15542423147, 15220295905, 14897154852, 14572939803, 14247686158, 13921319496,
  13593860989, 13265281818, 12935561128, 12604682978, 12272623060, 11939355861, 11604862445, 11269119137, 10932101394, 10593785446,
  10254138932, 9913157763, 9570786551, 9226993406, 8881744704, 8535004639, 8186734939, 7836895739, 7485443391, 7132332367,
  6777513215, 6420944364, 6062553809, 5702279593, 5340054510, 4975804832, 4609449635, 4240900217, 3870057691, 3496816106,
  3121043891, 2742599483, 2361320012, 1977014870, 1589460103, 1198381903, 803444909, 404221493, 0]

private def c170_m0 : List Nat :=
[0, 312813516, 625020958, 936622253, 1247617328, 1558006110, 1867788526, 2176964503, 2485533969, 2793496852,
  3100853079, 3407602579, 3713745279, 4019281108, 4324209995, 4628531868, 4932246656, 5235354289, 5537854695, 5839747804,
  6141033546, 6441711851, 6741782648, 7041245868, 7340101441, 7638349297, 7935989367, 8233021582, 8529445873, 8825262171,
  9120470408, 9415070515, 9709062423, 10002446065, 10295221373, 10587388279, 10878946716, 11169896616, 11460237912, 11749970536,
  12039094422, 12327609504, 12615515715, 12902812988, 13189501258, 13475580458, 13761050523, 14045911387, 14330162984, 14613805250,
  14896838119, 15179261527, 15461075408, 15742279699, 16022874335, 16302859252, 16582234385, 16860999672, 17139155048, 17416700450,
  17693635815, 17969961080, 18245676182, 18520781058, 18795275646, 19069159884, 19342433710, 19615097062, 19887149878, 20158592096,
  20429423656, 20699644496, 20969254555, 21238253773, 21506642089, 21774419442, 22041585773, 22308141022, 22574085129, 22839418035,
  23104139680, 23368250005, 23631748951, 23894636460, 24156912473, 24418576932, 24679629779, 24940070956, 25199900405, 25459118069,
  25717723891, 25975717814, 26233099781, 26489869736, 26746027622, 27001573383, 27256506963, 27510828307, 27764537359, 28017634064,
  28270118366, 28521990212, 28773249546, 29023896315, 29273930464, 29523351939, 29772160687, 30020356654, 30267939788, 30514910035,
  30761267343, 31007011659, 31252142931, 31496661107, 31740566135, 31983857964, 32226536543, 32468601821, 32710053747, 32950892270,
  33191117340, 33430728907, 33669726921, 33908111333, 34145882094, 34383039154, 34619582465, 34855511978, 35090827645, 35325529418,
  35559617249, 35793091090, 36025950894, 36258196614, 36489828203, 36720845615, 36951248804, 37181037723, 37410212327, 37638772570,
  37866718406, 38094049791, 38320766680, 38546869028, 38772356791, 38997229925, 39221488387, 39445132132, 39668161117, 39890575300,
  40112374637, 40333559086, 40554128604, 40774083149, 40993422679, 41212147153, 41430256529, 41647750767, 41864629825, 42080893662,
  42296542238, 42511575512, 42725993445, 42939795997, 43152983128, 43365554798, 43577510969, 43788851601, 43999576655, 44209686093,
  44419179877, 44628057968, 44836320328, 45043966919, 45250997704, 45457412645, 45663211705, 45868394846, 46072962032, 46276913225,
  46480248389, 46682967487, 46885070483, 47086557340, 47287428022, 47487682494, 47687320719, 47886342662, 48084748287, 48282537559,
  48479710442, 48676266902, 48872206903, 49067530411, 49262237391, 49456327808, 49649801628, 49842658817, 50034899341, 50226523166,
  50417530258, 50607920583, 50797694109, 50986850802, 51175390629, 51363313557, 51550619553, 51737308585, 51923380620, 52108835626,
  52293673572, 52477894425, 52661498154, 52844484728, 53026854115, 53208606285, 53389741206, 53570258849, 53750159182, 53929442176,
  54108107801, 54286156028, 54463586827, 54640400168, 54816596023, 54992174363, 55167135160, 55341478386, 55515204013, 55688312013,
  55860802359, 56032675024, 56203929981, 56374567203, 56544586664, 56713988339, 56882772201, 57050938226, 57218486388, 57385416663,
  57551729026, 57717423453, 57882499920, 58046958404, 58210798881, 58374021329, 58536625725, 58698612047, 58859980273, 59020730382,
  59180862352, 59340376163, 59499271794, 59657549225, 59815208436, 59972249408, 60128672121, 60284476557, 60439662698, 60594230526,
  60748180023, 60901511171, 61054223954, 61206318355, 61357794359, 61508651949, 61658891110, 61808511827, 61957514085, 62105897870,
  62253663167, 62400809964, 62547338247, 62693248003, 62838539220, 62983211886, 63127265989, 63270701518, 63413518461, 63555716808,
  63697296549, 63838257674, 63978600173, 64118324038, 64257429259, 64395915828, 64533783736, 64671032976, 64807663541, 64943675423,
  65079068615, 65213843111, 65347998905, 65481535991, 65614454363, 65746754016, 65878434945, 66009497145, 66139940612, 66269765341,
  66398971329, 66527558572, 66655527066, 66782876809, 66909607797, 67035720028, 67161213499, 67286088208, 67410344152, 67533981330,
  67656999740, 67779399380, 67901180248, 68022342343, 68142885663, 68262810208, 68382115976, 68500802965, 68618871175, 68736320605,
  68853151253, 68969363118, 69084956200, 69199930497, 69314286007, 69428022729, 69541140662, 69653639804, 69765520153, 69876781707,
  69987424464, 70097448421, 70206853575, 70315639924, 70423807463, 70531356189, 70638286098, 70744597184, 70850289443, 70955362869,
  71059817455, 71163653194, 71266870079, 71369468101, 71471447252, 71572807522, 71673548901, 71773671379, 71873174946, 71972059590,
  72070325301, 72167972068, 72264999879, 72361408723, 72457198589, 72552369465, 72646921340, 72740854203, 72834168043, 72926862848,
  73018938608, 73110395313, 73201232953, 73291451517, 73381050996, 73470031382, 73558392665, 73646134837, 73733257891, 73819761819,
  73905646614, 73990912271, 74075558784, 74159586147, 74242994357, 74325783410, 74407953303, 74489504034, 74570435601, 74650748003,
  74730441241, 74809515315, 74887970226, 74965805977, 75043022571, 75119620012, 75195598304, 75270957454, 75345697467, 75419818351,
  75493320115, 75566202767, 75638466318, 75710110778, 75781136160, 75851542476, 75921329740, 75990497966, 76059047170, 76126977368,
  76194288578, 76260980818, 76327054107, 76392508465, 76457343913, 76521560473, 76585158168, 76648137022, 76710497060, 76772238307,
  76833360789, 76893864534, 76953749570, 77013015926, 77071663632, 77129692718, 77187103217, 77243895160, 77300068581, 77355623513,
  77410559992, 77464878052, 77518577730, 77571659063, 77624122089, 77675966846, 77727193373, 77777801710, 77827791897, 77877163976,
  77925917988, 77974053975, 78021571981, 78068472048, 78114754221, 78160418544, 78205465062, 78249893820, 78293704864, 78336898240,
  78379473994, 78421432172, 78462772822, 78503495991, 78543601725, 78583090073, 78621961081, 78660214797, 78697851269, 78734870544,
  78771272669, 78807057692, 78842225660, 78876776620, 78910710619, 78944027703, 78976727918, 79008811309, 79040277922, 79071127802,
  79101360992, 79130977536, 79159977477, 79188360856, 79216127715, 79243278094, 79269812033, 79295729570, 79321030742, 79345715585,
  79369784134, 79393236423, 79416072484, 79438292348, 79459896045, 79480883601, 79501255043, 79521010396, 79540149681, 79558672919,
  79576580128, 79593871324, 79610546521, 79626605731, 79642048962, 79656876221, 79671087512, 79684682836, 79697662190, 79710025570,
  79721772966, 79732904367, 79743419758, 79753319120, 79762602429, 79771269659, 79779320779, 79786755753, 79793574540, 79799777096,
  79805363371, 79810333309, 79814686849, 79818423924, 79821544462, 79824048383, 79825935600, 79827206020, 79827859541, 79827896053,
  79827315438, 79826117568, 79824302324, 79821869597, 79818819289, 79815151313, 79810865592, 79805962058, 79800440649, 79794301313,
  79787544005, 79780168689, 79772175335, 79763563922, 79754334435, 79744486868, 79734021221, 79722937500, 79711235719, 79698915898,
  79685978064, 79672422250, 79658248494, 79643456841, 79628047342, 79612020053, 79595375036, 79578112359, 79560232096, 79541734325,
  79522619130, 79502886599, 79482536825, 79461569906, 79439985943, 79417785041, 79394967311, 79371532866, 79347481824, 79322814306,
  79297530437, 79271630345, 79245114162, 79217982023, 79190234065, 79161870430, 79132891261, 79103296703, 79073086907, 79042262025,
  79010822209, 78978767614, 78946098398, 78912814719, 78878916738, 78844404617, 78809278520, 78773538612, 78737185059, 78700218027,
  78662637685, 78624444201, 78585637745, 78546218486, 78506186594, 78465542239, 78424285591, 78382416820, 78339936097, 78296843590,
  78253139469, 78208823902, 78163897056, 78118359098, 78072210194, 78025450509, 77978080205, 77930099443, 77881508384, 77832307185,
  77782496003, 77732074992, 77681044306, 77629404104, 77577154541, 77524295769, 77470827937, 77416751190, 77362065670, 77306771515,
  77250868859, 77194357835, 77137238571, 77079511192, 77021175817, 76962232559, 76902681528, 76842522828, 76781756557, 76720382809,
  76658401671, 76595813225, 76532617546, 76468814703, 76404404759, 76339387771, 76273763788, 76207532854, 76140695006, 76073250274,
  76005198680, 75936540237, 75867274950, 75797402816, 75726923824, 75655837952, 75584145171, 75511845440, 75438938710, 75365424922,
  75291304006, 75216575881, 75141240456, 75065297630, 74988747288, 74911589304, 74833823540, 74755449845, 74676468055, 74596877992,
  74516679465, 74435872269, 74354456183, 74272430972, 74189796385, 74106552154, 74022697997, 73938233612, 73853158680, 73767472864,
  73681175808, 73594267135, 73506746450, 73418613336, 73329867355, 73240508044, 73150534919, 73059947470, 72968745161, 72876927430,
  72784493686, 72691443310, 72597775653, 72503490032, 72408585733, 72313062005, 72216918060, 72120153071, 72022766169, 71924756441,
  71826122928, 71726864618, 71626980448, 71526469295, 71425329972, 71323561225, 71221161723, 71118130051, 71014464698, 70910164044,
  70805226339, 70699653049, 70593445622, 70486605848, 70379135667, 70271036454, 70162309563, 70052956306, 69942978000, 69832375945,
  69721151420, 69609305688, 69496839966, 69383755478, 69270053430, 69155735008, 69040801381, 68925253672, 68809092958, 68692320351,
  68574936999, 68456943921, 68338342091, 68219132574, 68099316388, 67978894560, 67857868238, 67736238354, 67614005792, 67491171446,
  67367736247, 67243701049, 67119066688, 66993833980, 66868003721, 66741576688, 66614553669, 66486935431, 66358722691, 66229916148,
  66100516510, 65970524467, 65839940749, 65708766005, 65577000768, 65444645615, 65311701102, 65178168315, 65044047308, 64909338608,
  64774042721, 64638160132, 64501691304, 64364636680, 64226996682, 64088771708, 63949962102, 63810568221, 63670590399, 63530028949,
  63388884161, 63247156303, 63104845584, 62961952226, 62818476429, 62674418370, 62529778202, 62384556016, 62238751918, 62092365990,
  61945398290, 61797848851, 61649717681, 61501004764, 61351710058, 61201833454, 61051374859, 60900334153, 60748711191, 60596505800,
  60443717781, 60290347422, 60136395413, 59981861372, 59826744977, 59671045788, 59514763335, 59357897209, 59200446878, 59042411780,
  58883791881, 58724586551, 58564795128, 58404416916, 58243451185, 58081897172, 57919754079, 57757021172, 57593697580, 57429782396,
  57265274673, 57100173534, 56934477954, 56768186870, 56601299287, 56433814057, 56265730330, 56097046983, 55927762734, 55757876257,
  55587386177, 55416291073, 55244589596, 55072280224, 54899361383, 54725831447, 54551688735, 54376931642, 54201558372, 54025567070,
  53848955821, 53671722848, 53493866213, 53315383606, 53136272967, 52956532093, 52776158576, 52595150174, 52413504304, 52231218606,
  52048290297, 51864716734, 51680495121, 51495622555, 51310096056, 51123912520, 50937068710, 50749561296, 50561386830, 50372541740,
  50183022333, 49992824749, 49801945127, 49610379302, 49418122946, 49225171559, 49031520456, 48837164756, 48642099371, 48446318987,
  48249818052, 48052590757, 47854631083, 47655932622, 47456488639, 47256292044, 47055335355, 46853610657, 46651109561, 46447823145,
  46243741917, 46038855666, 45833153408, 45626623267, 45419252315, 45211026382, 45001929771, 44791944905, 44581051795, 44369226383,
  44157013170, 43944410416, 43731477960, 43518243048, 43304611259, 43090580790, 42876145552, 42661307970, 42446066185, 42230418317,
  42014362465, 41797892322, 41581010339, 41363714555, 41146002989, 40927873639, 40709319959, 40490335320, 40270926764, 40051101418,
  39830838671, 39610131664, 39388996945, 39167427621, 38945426232, 38723014468, 38500156553, 38276845342, 38053083328, 37828877938,
  37604216968, 37379097987, 37153518526, 36927476108, 36700968213, 36473997396, 36246561108, 36018651595, 35790266201, 35561407513,
  35332072844, 35102270113, 34871985939, 34641201334, 34409924238, 34178151766, 33945974612, 33713218472, 33479963629, 33246207069,
  33011945735, 32777176530, 32541896312, 32306101896, 32069790052, 31832951603, 31595589132, 31357699268, 31119278590, 30880323628,
  30640830858, 30400790515, 30160205167, 29919071129, 29677384672, 29435141983, 29192332737, 28948959489, 28705018270, 28460505021,
  28215415629, 27969745914, 27723491628, 27476648451, 27229205064, 26981163935, 26732520521, 26483270198, 26233408261, 25982929923,
  25731918086, 25480441121, 25228317685, 24975557384, 24722139934, 24468059828, 24213326847, 23957919897, 23701833178, 23445155800,
  23187786563, 22929719281, 22670947669, 22411465283, 22151265560, 21890341815, 21628704337, 21366328956, 21103208542, 20839335770,
  20574721186, 20309339100, 20043181713, 19776259724, 19508546185, 19240090278, 18970845134, 18700782486, 18429893318, 18158168340,
  17885598043, 17612193525, 17337923862, 17062778759, 16786747661, 16509819674, 16232006094, 15953272891, 15673608193, 15392999795,
  15111469421, 14828987902, 14545489837, 14261015754, 13975539159, 13689022917, 13401492863, 13112888814, 12823246169, 12532490506,
  12240642999, 11947674827, 11653565137, 11358297987, 11061849069, 10764192869, 10465310453, 10165178145, 9863771402, 9561066453,
  9257030939, 8951660770, 8644900558, 8336718413, 8027080711, 7715951646, 7403292946, 7089064746, 6773223398, 6455723374,
  6136515222, 5815557370, 5492777814, 5168114598, 4841500514, 4512861836, 4182117638, 3849179219, 3513947693, 3176317108,
  2836155892, 2493322484, 2147654013, 1798959871, 1447016104, 1091548903, 732222909, 368610493, 0]

private def c170_out : List Nat :=
[0, 306696747, 612794131, 918292132, 1223190728, 1527489899, 1831189623, 2134289880, 2436790649, 2738691909,
  3039993640, 3340695821, 3640798431, 3940301450, 4239204858, 4537508634, 4835212758, 5132317209, 5428821967, 5724727012,
  6020032324, 6314737883, 6608843668, 6902349660, 7195255839, 7487562185, 7779268677, 8070375296, 8360882023, 8650788837,
  8940095719, 9228802649, 9516909608, 9804416576, 10091323534, 10377630462, 10663337340, 10948444149, 11232950870, 11516857484,
  11800163971, 12082870313, 12364976490, 12646482483, 12927388273, 13207693840, 13487399166, 13766504232, 14045009019, 14322913508,
  14600217681, 14876921518, 15153025001, 15428528112, 15703430831, 15977733140, 16251435021, 16524536455, 16797037423, 17068937908,
  17340237891, 17610937353, 17881036276, 18150534643, 18419432434, 18687729632, 18955426219, 19222522177, 19489017488, 19754912134,
  20020206097, 20284899359, 20548991903, 20812483711, 21075374765, 21337665047, 21599354541, 21860443228, 22120931092, 22380818114,
  22640104278, 22898789566, 23156873962, 23414357448, 23671240007, 23927521622, 24183202276, 24438281952, 24692760634, 24946638304,
  25199914946, 25452590544, 25704665081, 25956138540, 26207010905, 26457282160, 26706952288, 26956021274, 27204489101, 27452355753,
  27699621214, 27946285469, 28192348501, 28437810295, 28682670835, 28926930106, 29170588092, 29413644777, 29656100147, 29897954186,
  30139206879, 30379858210, 30619908165, 30859356729, 31098203887, 31336449624, 31574093926, 31811136778, 32047578166, 32283418075,
  32518656491, 32753293400, 32987328787, 33220762639, 33453594941, 33685825680, 33917454842, 34148482413, 34378908380, 34608732729,
  34837955447, 35066576521, 35294595937, 35522013682, 35748829744, 35975044109, 36200656764, 36425667697, 36650076895, 36873884345,
  37097090035, 37319693953, 37541696086, 37763096422, 37983894949, 38204091655, 38423686528, 38642679556, 38861070727, 39078860030,
  39296047453, 39512632984, 39728616612, 39943998326, 40158778114, 40372955966, 40586531869, 40799505813, 41011877787, 41223647780,
  41434815781, 41645381779, 41855345764, 42064707725, 42273467651, 42481625531, 42689181355, 42896135112, 43102486792, 43308236385,
  43513383880, 43717929267, 43921872535, 44125213674, 44327952673, 44530089523, 44731624212, 44932556731, 45132887069, 45332615216,
  45531741162, 45730264896, 45928186408, 46125505687, 46322222723, 46518337506, 46713850025, 46908760270, 47103068230, 47296773895,
  47489877254, 47682378297, 47874277013, 48065573392, 48256267423, 48446359096, 48635848400, 48824735324, 49013019858, 49200701991,
  49387781713, 49574259013, 49760133880, 49945406304, 50130076274, 50314143780, 50497608811, 50680471357, 50862731407, 51044388950,
  51225443976, 51405896475, 51585746436, 51764993849, 51943638703, 52121680988, 52299120694, 52475957811, 52652192328, 52827824235,
  53002853523, 53177280181, 53351104200, 53524325569, 53696944279, 53868960321, 54040373684, 54211184360, 54381392338, 54550997610,
  54720000166, 54888399998, 55056197096, 55223391451, 55389983055, 55555971899, 55721357975, 55886141274, 56050321788, 56213899509,
  56376874429, 56539246541, 56701015836, 56862182307, 57022745947, 57182706748, 57342064704, 57500819808, 57658972053, 57816521432,
  57973467939, 58129811568, 58285552313, 58440690168, 58595225128, 58749157187, 58902486340, 59055212581, 59207335906, 59358856310,
  59509773789, 59660088338, 59809799954, 59958908632, 60107414369, 60255317161, 60402617005, 60549313898, 60695407837, 60840898820,
  60985786844, 61130071906, 61273754005, 61416833139, 61559309306, 61701182505, 61842452734, 61983119993, 62123184281, 62262645597,
  62401503941, 62539759312, 62677411710, 62814461136, 62950907590, 63086751072, 63221991584, 63356629126, 63490663699, 63624095304,
  63756923942, 63889149616, 64020772326, 64151792075, 64282208865, 64412022697, 64541233574, 64669841499, 64797846473, 64925248500,
  65052047582, 65178243721, 65303836921, 65428827184, 65553214514, 65676998913, 65800180385, 65922758932, 66044734558, 66166107266,
  66286877059, 66407043940, 66526607912, 66645568978, 66763927142, 66881682406, 66998834772, 67115384244, 67231330824, 67346674515,
  67461415319, 67575553238, 67689088273, 67802020427, 67914349701, 68026076096, 68137199614, 68247720255, 68357638019, 68466952906,
  68575664916, 68683774047, 68791280299, 68898183670, 69004484158, 69110181759, 69215276471, 69319768289, 69423657209, 69526943226,
  69629626334, 69731706525, 69833183793, 69934058128, 70034329522, 70133997965, 70233063446, 70331525955, 70429385480, 70526642009,
  70623295531, 70719346033, 70814793502, 70909637925, 71003879289, 71097517581, 71190552787, 71282984894, 71374813888, 71466039756,
  71556662485, 71646682061, 71736098471, 71824911702, 71913121742, 72000728577, 72087732196, 72174132586, 72259929736, 72345123634,
  72429714269, 72513701631, 72597085709, 72679866494, 72762043977, 72843618149, 72924589002, 73004956528, 73084720720, 73163881571,
  73242439076, 73320393229, 73397744026, 73474491463, 73550635536, 73626176242, 73701113580, 73775447548, 73849178145, 73922305372,
  73994829230, 74066749720, 74138066844, 74208780606, 74278891009, 74348398058, 74417301758, 74485602115, 74553299136, 74620392829,
  74686883202, 74752770264, 74818054025, 74882734496, 74946811689, 75010285616, 75073156289, 75135423723, 75197087932, 75258148931,
  75318606736, 75378461364, 75437712832, 75496361159, 75554406363, 75611848464, 75668687482, 75724923439, 75780556355, 75835586253,
  75890013156, 75943837087, 75997058070, 76049676129, 76101691290, 76153103579, 76203913022, 76254119646, 76303723479, 76352724548,
  76401122882, 76448918510, 76496111461, 76542701765, 76588689452, 76634074552, 76678857096, 76723037116, 76766614642, 76809589706,
  76851962340, 76893732576, 76934900445, 76975465980, 77015429213, 77054790176, 77093548901, 77131705420, 77169259765, 77206211967,
  77242562058, 77278310070, 77313456034, 77347999980, 77381941939, 77415281940, 77448020013, 77480156187, 77511690491, 77542622952,
  77572953597, 77602682452, 77631809543, 77660334894, 77688258530, 77715580472, 77742300743, 77768419363, 77793936351, 77818851726,
  77843165504, 77866877701, 77889988331, 77912497406, 77934404936, 77955710931, 77976415398, 77996518342, 78016019767, 78034919674,
  78053218062, 78070914928, 78088010266, 78104504068, 78120396324, 78135687021, 78150376142, 78164463669, 78177949579, 78190833847,
  78203116445, 78214797341, 78225876499, 78236353879, 78246229438, 78255503129, 78264174900, 78272244694, 78279712450, 78286578103,
  78292841581, 78298502808, 78303561701, 78308018173, 78311872129, 78315123468, 78317772083, 78319817858, 78321260669, 78322100386,
  78322336868, 78321969965, 78320999537, 78319425451, 78317247587, 78314465836, 78311080098, 78307090281, 78302496300, 78297298080,
  78291495552, 78285088655, 78278077336, 78270461549, 78262241255, 78253416423, 78243987028, 78233953051, 78223314482, 78212071314,
  78200223549, 78187771193, 78174714260, 78161052768, 78146786742, 78131916211, 78116441211, 78100361784, 78083677977, 78066389841,
  78048497432, 78030000812, 78010900046, 77991195204, 77970886360, 77949973591, 77928456980, 77906336613, 77883612579, 77860284971,
  77836353885, 77811819421, 77786681682, 77760940775, 77734596809, 77707649896, 77680100149, 77651947686, 77623192628, 77593835097,
  77563875216, 77533313111, 77502148910, 77470382742, 77438014738, 77405045030, 77371473752, 77337301039, 77302527026, 77267151851,
  77231175651, 77194598565, 77157420731, 77119642289, 77081263378, 77042284138, 77002704709, 76962525230, 76921745840, 76880366677,
  76838387880, 76795809586, 76752631932, 76708855053, 76664479085, 76619504160, 76573930411, 76527757967, 76480986957, 76433617508,
  76385649745, 76337083791, 76287919770, 76238157808, 76187798028, 76136840552, 76085285496, 76033132975, 75980383099, 75927035974,
  75873091703, 75818550387, 75763412123, 75707677003, 75651345115, 75594416541, 75536891359, 75478769640, 75420051452, 75360736857,
  75300825909, 75240318659, 75179215150, 75117515420, 75055219500, 74992327415, 74928839182, 74864754813, 74800074315, 74734797684,
  74668924911, 74602455978, 74535390857, 74467729514, 74399471906, 74330617980, 74261167673, 74191120914, 74120477622, 74049237706,
  73977401064, 73904967584, 73831937143, 73758309609, 73684084834, 73609262662, 73533842922, 73457825432, 73381209996, 73303996405,
  73226184436, 73147773852, 73068764401, 72989155817, 72908947816, 72828140101, 72746732356, 72664724249, 72582115430, 72498905530,
  72415094161, 72330680917, 72245665369, 72160047071, 72073825552, 71987000319, 71899570856, 71811536623, 71722897052, 71633651550,
  71543799496, 71453340240, 71362273100, 71270597365, 71178312288, 71085417088, 70991910946, 70897793005, 70803062365, 70707718082,
  70611759166, 70515184576, 70417993217, 70320183936, 70221755516, 70122706672, 70023036043, 69922742183, 69821823552, 69720278500,
  69618105245, 69515305202, 69411879767, 69307830679, 69203159827, 69097868534, 68991958105, 68885429801, 68778284889, 68670524619,
  68562150222, 68453162910, 68343563852, 68233354224, 68122535183, 68011107869, 67899073401, 67786432856, 67673187263, 67559337688,
  67444885232, 67329830868, 67214175524, 67097920219, 66981065925, 66863613625, 66745564422, 66626919203, 66507678808, 66387844086,
  66267415924, 66146395134, 66024782508, 65902578818, 65779784818, 65656401242, 65532428835, 65407868323, 65282720381, 65156985666,
  65030664845, 64903758566, 64776267520, 64648192314, 64519533441, 64390291437, 64260466819, 64130060633, 63999072894, 63867504090,
  63735354687, 63602625132, 63469315849, 63335427243, 63200959697, 63065913573, 62930289176, 62794086826, 62657306820, 62519949433,
  62382014919, 62243503510, 62104415377, 61964750708, 61824509666, 61683692392, 61542299004, 61400329558, 61257784125, 61114662752,
  60970965462, 60826692254, 60681843101, 60536417954, 60390416736, 60243839305, 60096685534, 59948955271, 59800648337, 59651764527,
  59502303608, 59352265836, 59201651869, 59050461293, 58898693754, 58746348781, 58593425871, 58439924584, 58285844358, 58131184600,
  57975945244, 57820125630, 57663725065, 57506742823, 57349178145, 57191030237, 57032298271, 56872981485, 56713078977, 56552589811,
  56391513012, 56229847673, 56067592742, 55904747125, 55741309800, 55577279592, 55412655621, 55247436737, 55081621631, 54915208948,
  54748197287, 54580585198, 54412371307, 54243554064, 54074131869, 53904103069, 53733465956, 53562218899, 53390360076, 53217887607,
  53044799550, 52871094103, 52696769302, 52521822812, 52346252547, 52170056280, 51993231578, 51815776174, 51637687460, 51458963053,
  51279600144, 51099596067, 50918948001, 50737653020, 50555708120, 50373110173, 50189855918, 50005942004, 49821364958, 49636121184,
  49450206968, 49263618427, 49076351676, 48888402528, 48699766633, 48510439469, 48320416329, 48129692309, 47938262299, 47746120964,
  47553262731, 47359681769, 47165372037, 46970327106, 46774540220, 46578004268, 46380711747, 46182654722, 45983824783, 45784212988,
  45583809823, 45382605058, 45180587689, 44977745819, 44774066501, 44569535545, 44364137234, 44157853972, 43950665750, 43742548492,
  43534043433, 43325148833, 43115924531, 42906397772, 42696474136, 42486151820, 42275424735, 42064295307, 41852761676, 41640821961,
  41428474262, 41215712272, 41002538442, 40788950812, 40574947399, 40360526202, 40145680676, 39930404190, 39714703788, 39498586596,
  39282032002, 39065033148, 38847606582, 38629745411, 38411452175, 38192748564, 37973598802, 37753995745, 37533941884, 37313444648,
  37092491831, 36871081003, 36649209695, 36426875430, 36204075689, 35980813025, 35757084890, 35532883530, 35308206289, 35083055755,
  34857429239, 34631334662, 34404758641, 34177682189, 33950113246, 33722048928, 33493579927, 33264531940, 33034985250, 32804936843,
  32574383662, 32343322610, 32111750545, 31879664282, 31647060591, 31413930295, 31180275977, 30946094266, 30711381741, 30476134932,
  30240350315, 30004018125, 29767140930, 29529715045, 29291736741, 29053202206, 28814101113, 28574436018, 28334202952, 28093397856,
  27852016617, 27610055055, 27367508923, 27124373900, 26880638666, 26636305690, 26391370429, 26145828259, 25899674475, 25652904291,
  25405600607, 25157831796, 24909416513, 24660364365, 24410655068, 24160283115, 23909258287, 23657559490, 23405180924, 23152211699,
  22898550616, 22644191487, 22389128029, 22133353797, 21876862228, 21619646636, 21361717312, 21103050084, 20843637823, 20583473204,
  20322566773, 20060892840, 19798443606, 19535229770, 19271224384, 19006476630, 18740939639, 18474585145, 18207404130, 17939387305,
  17670525162, 17400828798, 17130267288, 16858830338, 16586507394, 16313287560, 16039182133, 15764157083, 15488200538, 15211300293,
  14933478072, 14654704706, 14374914794, 14094148864, 13812380422, 13529572333, 13245750432, 12960854536, 12674920044, 12387872534,
  12099733180, 11810473161, 11520071624, 11228512627, 10935771862, 10641823816, 10346649553, 10050225398, 9752526808, 9453530013,
  9153202652, 8851540636, 8548488577, 8244014585, 7938085036, 7630664124, 7321713577, 7011193530, 6699060335, 6385268464,
  6069768465, 5752518766, 5433447364, 5112492301, 4789586370, 4464655845, 4137619800, 3808389534, 3476866161, 3142943729,
  2806490667, 2467365412, 2125405094, 1780419105, 1432183491, 1080424444, 724806603, 364902340, 0]

private def c171_out : List Nat :=
[0, 305404316, 610211904, 914422745, 1218036820, 1521054109, 1823474594, 2125298254, 2426525071, 2727155026,
  3027188099, 3326624271, 3625463524, 3923705838, 4221351195, 4518399575, 4814850960, 5110705331, 5405962670, 5700622957,
  5994686174, 6288152302, 6581021323, 6873293218, 7164967969, 7456045557, 7746525964, 8036409172, 8325695162, 8614383916,
  8902475416, 9189969643, 9476866580, 9763166208, 10048868509, 10333973465, 10618481058, 10902391270, 11185704084, 11468419481,
  11750537443, 12032057953, 12312980993, 12593306545, 12873034592, 13152165115, 13430698098, 13708633522, 13985971370, 14262711625,
  14538854269, 14814399285, 15089346655, 15363696362, 15637448389, 15910602718, 16183159333, 16455118216, 16726479350, 16997242717,
  17267408301, 17536976085, 17805946052, 18074318185, 18342092467, 18609268881, 18875847410, 19141828038, 19407210748, 19671995523,
  19936182347, 20199771203, 20462762074, 20725154944, 20986949797, 21248146616, 21508745385, 21768746088, 22028148708, 22286953230,
  22545159637, 22802767913, 23059778042, 23316190009, 23572003797, 23827219391, 24081836774, 24335855931, 24589276847, 24842099506,
  25094323892, 25345949990, 25596977784, 25847407259, 26097238400, 26346471191, 26595105618, 26843141665, 27090579317, 27337418559,
  27583659377, 27829301755, 28074345679, 28318791134, 28562638106, 28805886580, 29048536541, 29290587976, 29532040869, 29772895207,
  30013150975, 30252808160, 30491866747, 30730326722, 30968188072, 31205450783, 31442114841, 31678180232, 31913646943, 32148514960,
  32382784270, 32616454860, 32849526717, 33081999827, 33313874177, 33545149755, 33775826547, 34005904541, 34235383724, 34464264083,
  34692545606, 34920228280, 35147312093, 35373797032, 35599683085, 35824970241, 36049658487, 36273747811, 36497238201, 36720129645,
  36942422131, 37164115648, 37385210184, 37605705728, 37825602268, 38044899793, 38263598291, 38481697752, 38699198164, 38916099516,
  39132401797, 39348104996, 39563209102, 39777714104, 39991619992, 40204926754, 40417634380, 40629742860, 40841252183, 41052162338,
  41262473315, 41472185103, 41681297692, 41889811072, 42097725232, 42305040162, 42511755852, 42717872291, 42923389470, 43128307378,
  43332626005, 43536345340, 43739465373, 43941986095, 44143907494, 44345229561, 44545952285, 44746075656, 44945599664, 45144524298,
  45342849548, 45540575404, 45737701855, 45934228891, 46130156501, 46325484675, 46520213402, 46714342672, 46907872474, 47100802798,
  47293133633, 47484864968, 47675996793, 47866529097, 48056461869, 48245795099, 48434528776, 48622662889, 48810197427, 48997132379,
  49183467735, 49369203484, 49554339615, 49738876117, 49922812980, 50106150193, 50288887745, 50471025625, 50652563822, 50833502326,
  51013841126, 51193580212, 51372719572, 51551259197, 51729199075, 51906539196, 52083279550, 52259420126, 52434960914, 52609901903,
  52784243084, 52957984446, 53131125979, 53303667673, 53475609517, 53646951502, 53817693619, 53987835857, 54157378207, 54326320659,
  54494663204, 54662405833, 54829548536, 54996091305, 55162034130, 55327377002, 55492119913, 55656262854, 55819805817, 55982748793,
  56145091774, 56306834752, 56467977719, 56628520667, 56788463589, 56947806477, 57106549323, 57264692121, 57422234863, 57579177543,
  57735520154, 57891262689, 58046405143, 58200947508, 58354889779, 58508231950, 58660974016, 58813115971, 58964657810, 59115599527,
  59265941118, 59415682578, 59564823902, 59713365086, 59861306126, 60008647018, 60155387758, 60301528342, 60447068767, 60592009030,
  60736349128, 60880089058, 61023228818, 61165768404, 61307707815, 61449047049, 61589786103, 61729924976, 61869463666, 62008402172,
  62146740493, 62284478628, 62421616575, 62558154335, 62694091906, 62829429288, 62964166481, 63098303485, 63231840300, 63364776926,
  63497113363, 63628849612, 63759985673, 63890521548, 64020457236, 64149792739, 64278528058, 64406663193, 64534198146, 64661132918,
  64787467511, 64913201925, 65038336162, 65162870224, 65286804111, 65410137825, 65532871368, 65655004741, 65776537945, 65897470981,
  66017803851, 66137536556, 66256669097, 66375201475, 66493133691, 66610465746, 66727197640, 66843329374, 66958860948, 67073792362,
  67188123616, 67301854709, 67414985641, 67527516411, 67639447018, 67750777459, 67861507733, 67971637838, 68081167771, 68190097529,
  68298427108, 68406156503, 68513285710, 68619814724, 68725743539, 68831072148, 68935800544, 69039928719, 69143456665, 69246384372,
  69348711829, 69450439025, 69551565949, 69652092588, 69752018929, 69851344959, 69950070665, 70048196032, 70145721046, 70242645692,
  70338969955, 70434693820, 70529817271, 70624340293, 70718262871, 70811584989, 70904306631, 70996427782, 71087948427, 71178868550,
  71269188136, 71358907170, 71448025638, 71536543525, 71624460816, 71711777498, 71798493557, 71884608979, 71970123752, 72055037863,
  72139351300, 72223064052, 72306176108, 72388687457, 72470598088, 72551907992, 72632617161, 72712725585, 72792233257, 72871140170,
  72949446317, 73027151692, 73104256289, 73180760104, 73256663133, 73331965373, 73406666820, 73480767473, 73554267331, 73627166393,
  73699464659, 73771162130, 73842258808, 73912754695, 73982649795, 74051944111, 74120637647, 74188730410, 74256222405, 74323113639,
  74389404119, 74455093854, 74520182853, 74584671126, 74648558683, 74711845535, 74774531695, 74836617175, 74898101989, 74958986150,
  75019269673, 75078952574, 75138034869, 75196516575, 75254397709, 75311678289, 75368358334, 75424437863, 75479916896, 75534795453,
  75589073555, 75642751224, 75695828482, 75748305352, 75800181857, 75851458021, 75902133868, 75952209423, 76001684710, 76050559756,
  76098834586, 76146509226, 76193583704, 76240058046, 76285932279, 76331206431, 76375880529, 76419954601, 76463428675, 76506302779,
  76548576942, 76590251191, 76631325555, 76671800061, 76711674738, 76750949614, 76789624716, 76827700072, 76865175710, 76902051656,
  76938327938, 76974004581, 77009081612, 77043559055, 77077436936, 77110715280, 77143394109, 77175473447, 77206953317, 77237833740,
  77268114736, 77297796325, 77326878526, 77355361357, 77383244834, 77410528973, 77437213787, 77463299290, 77488785493, 77513672407,
  77537960040, 77561648398, 77584737487, 77607227311, 77629117871, 77650409166, 77671101195, 77691193952, 77710687431, 77729581623,
  77747876516, 77765572096, 77782668346, 77799165247, 77815062777, 77830360910, 77845059617, 77859158867, 77872658624, 77885558849,
  77897859500, 77909560530, 77920661889, 77931163522, 77941065370, 77950367369, 77959069450, 77967171539, 77974673558, 77981575421,
  77987877038, 77993578313, 77998679142, 78003179415, 78007079015, 78010377817, 78013075688, 78015172486, 78016668059, 78017562265,
  78017854970, 78017546050, 78016635392, 78015122893, 78013008459, 78010292003, 78006973448, 78003052723, 77998529765, 77993404519,
  77987676936, 77981346976, 77974414604, 77966879793, 77958742522, 77950002777, 77940660550, 77930715839, 77920168649, 77909018990,
  77897266878, 77884912335, 77871955387, 77858396067, 77844234413, 77829470469, 77814104284, 77798135911, 77781565408, 77764392838,
  77746618267, 77728241767, 77709263413, 77689683284, 77669501462, 77648718034, 77627333090, 77605346724, 77582759032, 77559570115,
  77535780075, 77511389019, 77486397056, 77460804297, 77434610856, 77407816850, 77380422399, 77352427625, 77323832650, 77294637599,
  77264842599, 77234447778, 77203453266, 77171859194, 77139665694, 77106872900, 77073480946, 77039489967, 77004900100, 76969711481,
  76933924248, 76897538538, 76860554488, 76822972236, 76784791919, 76746013676, 76706637642, 76666663955, 76626092750, 76584924163,
  76543158328, 76500795378, 76457835445, 76414278660, 76370125153, 76325375051, 76280028481, 76234085567, 76187546431, 76140411193,
  76092679974, 76044352898, 75995430086, 75945911655, 75895797721, 75845088394, 75793783782, 75741883988, 75689389112, 75636299253,
  75582614504, 75528334955, 75473460691, 75417991792, 75361928332, 75305270380, 75248018001, 75190171253, 75131730190, 75072694858,
  75013065299, 74952841547, 74892023631, 74830611573, 74768605388, 74706005086, 74642810670, 74579022136, 74514639471, 74449662654,
  74384091656, 74317926441, 74251166963, 74183813167, 74115864989, 74047322356, 73978185184, 73908453381, 73838126844, 73767205458,
  73695689099, 73623577633, 73550870912, 73477568777, 73403671058, 73329177570, 73254088117, 73178402489, 73102120463, 73025241801,
  72947766250, 72869693543, 72791023398, 72711755516, 72631889583, 72551425266, 72470362215, 72388700062, 72306438420, 72223576884,
  72140115027, 72056052402, 71971388541, 71886122953, 71800255124, 71713784515, 71626710561, 71539032672, 71450750230, 71361862587,
  71272369066, 71182268959, 71091561523, 71000245982, 70908321522, 70815787291, 70722642395, 70628885896, 70534516810, 70439534103,
  70343936688, 70247723420, 70150893091, 70053444426, 69955376074, 69856686600, 69757374476, 69657438067, 69556875605, 69455688494,
  69353878120, 69251445849, 69148393389, 69044722599, 68940434774, 68835531191, 68730013083, 68623881692, 68517138240, 68409783932,
  68301819954, 68193247449, 68084067566, 67974281438, 67863890179, 67752894884, 67641296605, 67529096347, 67416295151, 67302894095,
  67188894128, 67074296155, 66959101172, 66843310128, 66726923983, 66609943817, 66492370494, 66374204832, 66255447660, 66136099843,
  66016162171, 65895635416, 65774520329, 65652817643, 65530528073, 65407652344, 65284191161, 65160145181, 65035515040, 64910301387,
  64784504851, 64658126103, 64531165733, 64403624215, 64275502068, 64146799791, 64017518409, 63887657923, 63757218803, 63626201499,
  63494606441, 63362434037, 63229684675, 63096358722, 62962456524, 62827978371, 62692924567, 62557295394, 62421091113, 62284311962,
  62146958159, 62009029861, 61870527241, 61731450449, 61591799612, 61451574834, 61310776159, 61169403644, 61027457324, 60884937209,
  60741843285, 60598175514, 60453933834, 60309118157, 60163728329, 60017764213, 59871225645, 59724112435, 59576424367, 59428161198,
  59279323171, 59129910928, 58979924046, 58829362162, 58678224795, 58526511435, 58374221633, 58221354818, 58067910390, 57913888272,
  57759287797, 57604108264, 57448348941, 57292009062, 57135087827, 56977584402, 56819498018, 56660827768, 56501572710, 56341731864,
  56181304318, 56020289014, 55858684856, 55696490816, 55533705714, 55370328666, 55206358518, 55041793958, 54876633628, 54710876125,
  54544519997, 54377563867, 54210006184, 54041845346, 53873079700, 53703707537, 53533727225, 53363136943, 53191934811, 53020118888,
  52847687371, 52674638299, 52500969338, 52326678405, 52151763275, 51976221519, 51800050872, 51623248732, 51445812717, 51267740026,
  51089027997, 50909673815, 50729674560, 50549027235, 50367728719, 50185775761, 50003165016, 49819893022, 49635956193, 49451350826,
  49266073048, 49080118987, 48893484469, 48706165158, 48518156546, 48329453943, 48140052463, 47949947013, 47759132277, 47567602703,
  47375352483, 47182375598, 46988665645, 46794215895, 46599019266, 46403068286, 46206355053, 46008871193, 45810607803, 45611555411,
  45411703833, 45211042116, 45009558418, 44807239852, 44604072296, 44400040110, 44195125785, 43989309413, 43782567040, 43575438597,
  43367922354, 43160016570, 42951781084, 42743243141, 42534308321, 42324974821, 42115236552, 41905095939, 41694551123, 41483600224,
  41272241341, 41060468167, 40848283153, 40635684339, 40422669742, 40209237361, 39995380651, 39781092981, 39566381395, 39351253019,
  39135687241, 38919677203, 38703239453, 38486367098, 38269062678, 38051347883, 37833186937, 37614572696, 37395507651, 37175999231,
  36956035230, 36735613218, 36514730726, 36293385277, 36071574352, 35849300504, 35626561185, 35403348641, 35179660216, 34955498498,
  34730860798, 34505755037, 34280167832, 34054080196, 33827500069, 33600424567, 33372944382, 33144885211, 32916327337, 32687267746,
  32457703381, 32227631145, 31997047896, 31765950449, 31534335574, 31302194094, 31069528592, 30836335697, 30602611988, 30368353995,
  30133558194, 29898214820, 29662326441, 29425889372, 29188899884, 28951354165, 28713241888, 28474565609, 28235321359, 27995505079,
  27755112656, 27514139910, 27272582594, 27030436386, 26787689968, 26544345808, 26300399363, 26055846009, 25810681041, 25564899673,
  25318584805, 25071804810, 24824378343, 24576315011, 24327594530, 24078211393, 23828175381, 23577465400, 23326075650, 23074095241,
  22821422974, 22568052661, 22313978018, 22059192602, 21803689848, 21547463072, 21290522563, 21032844151, 20774420706, 20515244903,
  20255327288, 19994642171, 19733181753, 19470956733, 19207940163, 18944181225, 18679633050, 18414267371, 18148075172, 17881047163,
  17613173836, 17344466288, 17074893594, 16804445460, 16533111331, 16260880313, 15987763702, 15713727468, 15438759739, 15162848310,
  14886014905, 14608230355, 14329429259, 14049652145, 13768872519, 13487053246, 13204220161, 12920313081, 12635367405, 12349308711,
  12062158173, 11773886970, 11484474249, 11193904068, 10902152119, 10609192889, 10315007442, 10019572103, 9722862329, 9424854350,
  9125515805, 8824842605, 8522779362, 8219294186, 7914353453, 7607921357, 7299959626, 6990428395, 6679284016, 6366480961,
  6051969778, 5735708895, 5417626309, 5097660062, 4775742947, 4451801238, 4125754009, 3797512559, 3466978002, 3134044386,
  2798580139, 2460443700, 2119472198, 1775475025, 1428228227, 1077457996, 722828971, 363913524, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 1018 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 888 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 119028558 119951260 1000000 tailC_130_1024 888 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 843091195757 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    843091195757 * 922702 ^ 300 ≤ 28 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 28 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 1018, (runPrimalTours 1018 130 1024 300 (gsInitList180 1018)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 1018) (b := 130) (epsP := 1024) (s_sub_b := 888) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 119028558) (bp := 119951260) (p := 922702) (q := 1000000)
    (D := 1000000000) (A := 843091195757) (B := 28) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 1018 169 44000 1 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 849) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 1018 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 848) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 1018 170 44000 9 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 848) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 1018 170 44000 23 c169_out = c170_out := by
  have ha0 : runPrimalTours 1018 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 1018 170 44000 23 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 1018 170 44000 t c169_out) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 1018 170 44000 14 9 c169_out).trans
        ((congrArg (runPrimalTours 1018 170 44000 9) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 1018 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 847) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 1018 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 1018 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 303604290 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 1018 W14_D_FIN W14_EPS_172 (runCone 1018 w14OuterCone c171_out) = 303604290 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 303604290 D24 (85024780 * 85024780) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 1018 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 1018 1018 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 1018 1018 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 1018, (gsSchedUQ24_180 1018 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 1018 w14OuterStages = (runPrimalTours 1018 171 W14_EPS_172 3 (runPrimalTours 1018 170 W14_EPS_172 23 (runPrimalTours 1018 169 W14_EPS_172 1 (runPrimalTours 1018 130 W14_EPS_PRE 300 (gsInitList180 1018))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 1018 w14OuterStages = (runPrimalTours 1018 171 44000 3 (runPrimalTours 1018 170 44000 23 (runPrimalTours 1018 169 44000 1 (runPrimalTours 1018 130 1024 300 (gsInitList180 1018))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 1018, (runPrimalTours 1018 169 44000 1 (runPrimalTours 1018 130 1024 300 (gsInitList180 1018))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h_stage0_le r hr
  have h2 : ∀ r ≤ 1018, (runPrimalTours 1018 170 44000 23 (runPrimalTours 1018 169 44000 1 (runPrimalTours 1018 130 1024 300 (gsInitList180 1018)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 1018 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 1018) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 1018) (le_refl 1018)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 1018) (le_refl 1018)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 303604290 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 1018 W14_D_FIN W14_EPS_172
            (runCone 1018 w14OuterCone (gsSchedUQ24_180 1018 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 1018 W14_D_FIN W14_EPS_172 (runCone 1018 w14OuterCone c171_out) := hmono_n
      _ = 303604290 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((303604290 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((85024780 * 85024780 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
