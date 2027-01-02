import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 948` Hermite Multiplier (`gamma = 44880672 / 10000 = 4488.067200`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 170x18 -> 171x7 -> 172x1` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `282164851` (`gamma_exact = 4488.024275 <= 4488.067200`).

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
def W14_GAMMA_NUM : Nat := 44880672
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 170 18 W14_EPS_172
  , .primal 171 7 W14_EPS_172
  , .primal 172 1 W14_EPS_172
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
[0, 2392015936, 4778980096, 7160892480, 9537753088, 11909561920, 14276318976, 16638024256, 18994677760, 21346279488,
  23692829440, 26034327616, 28370774016, 30702168640, 33028511488, 35349802560, 37666041856, 39977229376, 42283365120, 44584449088,
  46880481280, 49171461696, 51457390336, 53738267200, 56014092288, 58284865600, 60550587136, 62811256896, 65066874880, 67317441088,
  69562955520, 71803418176, 74038829056, 76269188160, 78494495488, 80714751040, 82929954816, 85140106816, 87345207040, 89545255488,
  91740252160, 93930197056, 96115090176, 98294931520, 100469721088, 102639458880, 104804144896, 106963779136, 109118361600, 111267892288,
  113412371200, 115551798336, 117686173696, 119815497280, 121939769088, 124058989120, 126173157376, 128282273856, 130386338560, 132485351488,
  134579312640, 136668222016, 138752079616, 140830885440, 142904639488, 144973341760, 147036992256, 149095590976, 151149137920, 153197633088,
  155241076480, 157279468096, 159312807936, 161341096000, 163364332288, 165382516800, 167395649536, 169403730496, 171406759680, 173404737088,
  175397662720, 177385536576, 179368358656, 181346128960, 183318847488, 185286514240, 187249129216, 189206692416, 191159203840, 193106663488,
  195049071360, 196986427456, 198918731776, 200845984320, 202768185088, 204685334080, 206597431296, 208504476736, 210406470400, 212303412288,
  214195302400, 216082140736, 217963927296, 219840662080, 221712345088, 223578976320, 225440555776, 227297083456, 229148559360, 230994983488,
  232836355840, 234672676416, 236503945216, 238330162240, 240151327488, 241967440960, 243778502656, 245584512576, 247385470720, 249181377088,
  250972231680, 252758034496, 254538785536, 256314484800, 258085132288, 259850728000, 261611271936, 263366764096, 265117204480, 266862593088,
  268602929920, 270338214976, 272068448256, 273793629760, 275513759488, 277228837440, 278938863616, 280643838016, 282343760640, 284038631488,
  285728450560, 287413217856, 289092933376, 290767597120, 292437209088, 294101769280, 295761277696, 297415734336, 299065139200, 300709492288,
  302348793600, 303983043136, 305612240896, 307236386880, 308855481088, 310469523520, 312078514176, 313682453056, 315281340160, 316875175488,
  318463959040, 320047690816, 321626370816, 323199999040, 324768575488, 326332100160, 327890573056, 329443994176, 330992363520, 332535681088,
  334073946880, 335607160896, 337135323136, 338658433600, 340176492288, 341689499200, 343197454336, 344700357696, 346198209280, 347691009088,
  349178757120, 350661453376, 352139097856, 353611690560, 355079231488, 356541720640, 357999158016, 359451543616, 360898877440, 362341159488,
  363778389760, 365210568256, 366637694976, 368059769920, 369476793088, 370888764480, 372295684096, 373697551936, 375094368000, 376486132288,
  377872844800, 379254505536, 380631114496, 382002671680, 383369177088, 384730630720, 386087032576, 387438382656, 388784680960, 390125927488,
  391462122240, 392793265216, 394119356416, 395440395840, 396756383488, 398067319360, 399373203456, 400674035776, 401969816320, 403260545088,
  404546222080, 405826847296, 407102420736, 408372942400, 409638412288, 410898830400, 412154196736, 413404511296, 414649774080, 415889985088,
  417125144320, 418355251776, 419580307456, 420800311360, 422015263488, 423225163840, 424430012416, 425629809216, 426824554240, 428014247488,
  429198888960, 430378478656, 431553016576, 432722502720, 433886937088, 435046319680, 436200650496, 437349929536, 438494156800, 439633332288,
  440767456000, 441896527936, 443020548096, 444139516480, 445253433088, 446362297920, 447466110976, 448564872256, 449658581760, 450747239488,
  451830845440, 452909399616, 453982902016, 455051352640, 456114751488, 457173098560, 458226393856, 459274637376, 460317829120, 461355969088,
  462389057280, 463417093696, 464440078336, 465458011200, 466470892288, 467478721600, 468481499136, 469479224896, 470471898880, 471459521088,
  472442091520, 473419610176, 474392077056, 475359492160, 476321855488, 477279167040, 478231426816, 479178634816, 480120791040, 481057895488,
  481989948160, 482916949056, 483838898176, 484755795520, 485667641088, 486574434880, 487476176896, 488372867136, 489264505600, 490151092288,
  491032627200, 491909110336, 492780541696, 493646921280, 494508249088, 495364525120, 496215749376, 497061921856, 497903042560, 498739111488,
  499570128640, 500396094016, 501217007616, 502032869440, 502843679488, 503649437760, 504450144256, 505245798976, 506036401920, 506821953088,
  507602452480, 508377900096, 509148295936, 509913640000, 510673932288, 511429172800, 512179361536, 512924498496, 513664583680, 514399617088,
  515129598720, 515854528576, 516574406656, 517289232960, 517999007488, 518703730240, 519403401216, 520098020416, 520787587840, 521472103488,
  522151567360, 522825979456, 523495339776, 524159648320, 524818905088, 525473110080, 526122263296, 526766364736, 527405414400, 528039412288,
  528668358400, 529292252736, 529911095296, 530524886080, 531133625088, 531737312320, 532335947776, 532929531456, 533518063360, 534101543488,
  534679971840, 535253348416, 535821673216, 536384946240, 536943167488, 537496336960, 538044454656, 538587520576, 539125534720, 539658497088,
  540186407680, 540709266496, 541227073536, 541739828800, 542247532288, 542750184000, 543247783936, 543740332096, 544227828480, 544710273088,
  545187665920, 545660006976, 546127296256, 546589533760, 547046719488, 547498853440, 547945935616, 548387966016, 548824944640, 549256871488,
  549683746560, 550105569856, 550522341376, 550934061120, 551340729088, 551742345280, 552138909696, 552530422336, 552916883200, 553298292288,
  553674649600, 554045955136, 554412208896, 554773410880, 555129561088, 555480659520, 555826706176, 556167701056, 556503644160, 556834535488,
  557160375040, 557481162816, 557796898816, 558107583040, 558413215488, 558713796160, 559009325056, 559299802176, 559585227520, 559865601088,
  560140922880, 560411192896, 560676411136, 560936577600, 561191692288, 561441755200, 561686766336, 561926725696, 562161633280, 562391489088,
  562616293120, 562836045376, 563050745856, 563260394560, 563464991488, 563664536640, 563859030016, 564048471616, 564232861440, 564412199488,
  564586485760, 564755720256, 564919902976, 565079033920, 565233113088, 565382140480, 565526116096, 565665039936, 565798912000, 565927732288,
  566051500800, 566170217536, 566283882496, 566392495680, 566496057088, 566594566720, 566688024576, 566776430656, 566859784960, 566938087488,
  567011338240, 567079537216, 567142684416, 567200779840, 567253823488, 567301815360, 567344755456, 567382643776, 567415480320, 567443265088,
  567465998080, 567483679296, 567496308736, 567503886400, 567506412288, 567503886400, 567496308736, 567483679296, 567465998080, 567443265088,
  567415480320, 567382643776, 567344755456, 567301815360, 567253823488, 567200779840, 567142684416, 567079537216, 567011338240, 566938087488,
  566859784960, 566776430656, 566688024576, 566594566720, 566496057088, 566392495680, 566283882496, 566170217536, 566051500800, 565927732288,
  565798912000, 565665039936, 565526116096, 565382140480, 565233113088, 565079033920, 564919902976, 564755720256, 564586485760, 564412199488,
  564232861440, 564048471616, 563859030016, 563664536640, 563464991488, 563260394560, 563050745856, 562836045376, 562616293120, 562391489088,
  562161633280, 561926725696, 561686766336, 561441755200, 561191692288, 560936577600, 560676411136, 560411192896, 560140922880, 559865601088,
  559585227520, 559299802176, 559009325056, 558713796160, 558413215488, 558107583040, 557796898816, 557481162816, 557160375040, 556834535488,
  556503644160, 556167701056, 555826706176, 555480659520, 555129561088, 554773410880, 554412208896, 554045955136, 553674649600, 553298292288,
  552916883200, 552530422336, 552138909696, 551742345280, 551340729088, 550934061120, 550522341376, 550105569856, 549683746560, 549256871488,
  548824944640, 548387966016, 547945935616, 547498853440, 547046719488, 546589533760, 546127296256, 545660006976, 545187665920, 544710273088,
  544227828480, 543740332096, 543247783936, 542750184000, 542247532288, 541739828800, 541227073536, 540709266496, 540186407680, 539658497088,
  539125534720, 538587520576, 538044454656, 537496336960, 536943167488, 536384946240, 535821673216, 535253348416, 534679971840, 534101543488,
  533518063360, 532929531456, 532335947776, 531737312320, 531133625088, 530524886080, 529911095296, 529292252736, 528668358400, 528039412288,
  527405414400, 526766364736, 526122263296, 525473110080, 524818905088, 524159648320, 523495339776, 522825979456, 522151567360, 521472103488,
  520787587840, 520098020416, 519403401216, 518703730240, 517999007488, 517289232960, 516574406656, 515854528576, 515129598720, 514399617088,
  513664583680, 512924498496, 512179361536, 511429172800, 510673932288, 509913640000, 509148295936, 508377900096, 507602452480, 506821953088,
  506036401920, 505245798976, 504450144256, 503649437760, 502843679488, 502032869440, 501217007616, 500396094016, 499570128640, 498739111488,
  497903042560, 497061921856, 496215749376, 495364525120, 494508249088, 493646921280, 492780541696, 491909110336, 491032627200, 490151092288,
  489264505600, 488372867136, 487476176896, 486574434880, 485667641088, 484755795520, 483838898176, 482916949056, 481989948160, 481057895488,
  480120791040, 479178634816, 478231426816, 477279167040, 476321855488, 475359492160, 474392077056, 473419610176, 472442091520, 471459521088,
  470471898880, 469479224896, 468481499136, 467478721600, 466470892288, 465458011200, 464440078336, 463417093696, 462389057280, 461355969088,
  460317829120, 459274637376, 458226393856, 457173098560, 456114751488, 455051352640, 453982902016, 452909399616, 451830845440, 450747239488,
  449658581760, 448564872256, 447466110976, 446362297920, 445253433088, 444139516480, 443020548096, 441896527936, 440767456000, 439633332288,
  438494156800, 437349929536, 436200650496, 435046319680, 433886937088, 432722502720, 431553016576, 430378478656, 429198888960, 428014247488,
  426824554240, 425629809216, 424430012416, 423225163840, 422015263488, 420800311360, 419580307456, 418355251776, 417125144320, 415889985088,
  414649774080, 413404511296, 412154196736, 410898830400, 409638412288, 408372942400, 407102420736, 405826847296, 404546222080, 403260545088,
  401969816320, 400674035776, 399373203456, 398067319360, 396756383488, 395440395840, 394119356416, 392793265216, 391462122240, 390125927488,
  388784680960, 387438382656, 386087032576, 384730630720, 383369177088, 382002671680, 380631114496, 379254505536, 377872844800, 376486132288,
  375094368000, 373697551936, 372295684096, 370888764480, 369476793088, 368059769920, 366637694976, 365210568256, 363778389760, 362341159488,
  360898877440, 359451543616, 357999158016, 356541720640, 355079231488, 353611690560, 352139097856, 350661453376, 349178757120, 347691009088,
  346198209280, 344700357696, 343197454336, 341689499200, 340176492288, 338658433600, 337135323136, 335607160896, 334073946880, 332535681088,
  330992363520, 329443994176, 327890573056, 326332100160, 324768575488, 323199999040, 321626370816, 320047690816, 318463959040, 316875175488,
  315281340160, 313682453056, 312078514176, 310469523520, 308855481088, 307236386880, 305612240896, 303983043136, 302348793600, 300709492288,
  299065139200, 297415734336, 295761277696, 294101769280, 292437209088, 290767597120, 289092933376, 287413217856, 285728450560, 284038631488,
  282343760640, 280643838016, 278938863616, 277228837440, 275513759488, 273793629760, 272068448256, 270338214976, 268602929920, 266862593088,
  265117204480, 263366764096, 261611271936, 259850728000, 258085132288, 256314484800, 254538785536, 252758034496, 250972231680, 249181377088,
  247385470720, 245584512576, 243778502656, 241967440960, 240151327488, 238330162240, 236503945216, 234672676416, 232836355840, 230994983488,
  229148559360, 227297083456, 225440555776, 223578976320, 221712345088, 219840662080, 217963927296, 216082140736, 214195302400, 212303412288,
  210406470400, 208504476736, 206597431296, 204685334080, 202768185088, 200845984320, 198918731776, 196986427456, 195049071360, 193106663488,
  191159203840, 189206692416, 187249129216, 185286514240, 183318847488, 181346128960, 179368358656, 177385536576, 175397662720, 173404737088,
  171406759680, 169403730496, 167395649536, 165382516800, 163364332288, 161341096000, 159312807936, 157279468096, 155241076480, 153197633088,
  151149137920, 149095590976, 147036992256, 144973341760, 142904639488, 140830885440, 138752079616, 136668222016, 134579312640, 132485351488,
  130386338560, 128282273856, 126173157376, 124058989120, 121939769088, 119815497280, 117686173696, 115551798336, 113412371200, 111267892288,
  109118361600, 106963779136, 104804144896, 102639458880, 100469721088, 98294931520, 96115090176, 93930197056, 91740252160, 89545255488,
  87345207040, 85140106816, 82929954816, 80714751040, 78494495488, 76269188160, 74038829056, 71803418176, 69562955520, 67317441088,
  65066874880, 62811256896, 60550587136, 58284865600, 56014092288, 53738267200, 51457390336, 49171461696, 46880481280, 44584449088,
  42283365120, 39977229376, 37666041856, 35349802560, 33028511488, 30702168640, 28370774016, 26034327616, 23692829440, 21346279488,
  18994677760, 16638024256, 14276318976, 11909561920, 9537753088, 7160892480, 4778980096, 2392015936, 0]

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
[0, 341287515, 681855525, 1021704030, 1360833030, 1699242525, 2036932515, 2373903000, 2710153980, 3045685455,
  3380497425, 3714589889, 4047962848, 4380616302, 4712550251, 5043764695, 5374259633, 5704035066, 6033090994, 6361427416,
  6689044333, 7015941745, 7342119651, 7667578052, 7992316948, 8316336338, 8639636223, 8962216602, 9284077476, 9605218845,
  9925640708, 10245343066, 10564325918, 10882589265, 11200133106, 11516957442, 11833062272, 12148447597, 12463113416, 12777059730,
  13090286538, 13402793841, 13714581638, 14025649930, 14335998716, 14645627997, 14954537772, 15262728042, 15570198806, 15876950065,
  16182981819, 16488294067, 16792886810, 17096760048, 17399913780, 17702348007, 18004062729, 18305057946, 18605333658, 18904889864,
  19203726565, 19501843761, 19799241452, 20095919638, 20391878319, 20687117496, 20981637168, 21275437335, 21568517997, 21860879155,
  22152520808, 22443442956, 22733645600, 23023128739, 23311892374, 23599936504, 23887261130, 24173866251, 24459751868, 24744917981,
  25029364589, 25313091693, 25596099293, 25878387389, 26159955981, 26440805069, 26720934652, 27000344731, 27279035306, 27557006377,
  27834257944, 28110790007, 28386602566, 28661695621, 28936069172, 29209723219, 29482657762, 29754872800, 30026368334, 30297144364,
  30567200890, 30836537912, 31105155429, 31373053442, 31640231951, 31906690955, 32172430455, 32437450450, 32701750941, 32965331927,
  33228193408, 33490335385, 33751757857, 34012460824, 34272444286, 34531708243, 34790252694, 35048077640, 35305183081, 35561569016,
  35817235446, 36072182370, 36326409788, 36579917700, 36832706106, 37084775006, 37336124400, 37586754288, 37836664670, 38085855545,
  38334326914, 38582078776, 38829111131, 39075423979, 39321017320, 39565891155, 39810045482, 40053480302, 40296195615, 40538191421,
  40779467720, 41020024511, 41259861795, 41498979571, 41737377840, 41975056601, 42212015855, 42448255601, 42683775840, 42918576571,
  43152657795, 43386019511, 43618661720, 43850584422, 44081787616, 44312271303, 44542035483, 44771080156, 44999405322, 45227010981,
  45453897133, 45680063778, 45905510917, 46130238549, 46354246675, 46577535295, 46800104409, 47021954018, 47243084121, 47463494719,
  47683185812, 47902157400, 48120409484, 48337942064, 48554755140, 48770848712, 48986222780, 49200877345, 49414812407, 49628027966,
  49840524023, 50052300578, 50263357631, 50473695182, 50683313232, 50892211781, 51100390829, 51307850376, 51514590423, 51720610969,
  51925912015, 52130493561, 52334355608, 52537498155, 52739921202, 52941624750, 53142608799, 53342873349, 53542418400, 53741243951,
  53939350003, 54136736556, 54333403610, 54529351165, 54724579221, 54919087777, 55112876834, 55305946391, 55498296449, 55689927007,
  55880838064, 56071029621, 56260501677, 56449254232, 56637287286, 56824600838, 57011194888, 57197069436, 57382224481, 57566660023,
  57750376061, 57933372595, 58115649625, 58297207150, 58478045169, 58658163682, 58837562688, 59016242187, 59194202179, 59371442663,
  59547963638, 59723765104, 59898847060, 60073209505, 60246852439, 60419775862, 60591979773, 60763464171, 60934229056, 61104274428,
  61273600285, 61442206628, 61610093456, 61777260768, 61943708564, 62109436844, 62274445607, 62438734853, 62602304581, 62765154792,
  62927285485, 63088696659, 63249388315, 63409360452, 63568613071, 63727146171, 63884959752, 64042053814, 64198428357, 64354083382,
  64509018888, 64663234876, 64816731346, 64969508298, 65121565733, 65272903651, 65423522053, 65573420939, 65722600309, 65871060165,
  66018800507, 66165821335, 66312122651, 66457704455, 66602566749, 66746709533, 66890132808, 67032836576, 67174820838, 67316085594,
  67456630846, 67596456596, 67735562844, 67873949592, 68011616842, 68148564594, 68284792851, 68420301613, 68555090883, 68689160661,
  68822510950, 68955141751, 69087053065, 69218244894, 69348717240, 69478470104, 69607503487, 69735817391, 69863411817, 69990286767,
  70116442242, 70241878243, 70366594772, 70490591829, 70613869415, 70736427531, 70858266178, 70979385356, 71099785066, 71219465307,
  71338426080, 71456667385, 71574189221, 71690991588, 71807074486, 71922437913, 72037081869, 72151006352, 72264211362, 72376696897,
  72488462955, 72599509534, 72709836633, 72819444250, 72928332382, 73036501027, 73143950183, 73250679847, 73356690016, 73461980688,
  73566551860, 73670403529, 73773535692, 73875948346, 73977641487, 74078615113, 74178869220, 74278403805, 74377218865, 74475314396,
  74572690395, 74669346859, 74765283784, 74860501168, 74954999007, 75048777298, 75141836038, 75234175224, 75325794853, 75416694922,
  75506875429, 75596336371, 75685077746, 75773099551, 75860401785, 75946984445, 76032847530, 76117991038, 76202414967, 76286119316,
  76369104085, 76451369272, 76532914877, 76613740900, 76693847340, 76773234198, 76851901474, 76929849169, 77007077283, 77083585818,
  77159374775, 77234444156, 77308793963, 77382424199, 77455334865, 77527525965, 77598997502, 77669749479, 77739781899, 77809094767,
  77877688087, 77945561863, 78012716101, 78079150805, 78144865980, 78209861633, 78274137768, 78337694392, 78400531512, 78462649133,
  78524047263, 78584725908, 78644685075, 78703924772, 78762445006, 78820245785, 78877327116, 78933689008, 78989331468, 79044254504,
  79098458124, 79151942336, 79204707149, 79256752570, 79308078608, 79358685270, 79408572565, 79457740500, 79506189082, 79553918319,
  79600928219, 79647218788, 79692790032, 79737641958, 79781774572, 79825187879, 79867881884, 79909856591, 79951112004, 79991648126,
  80031464960, 80070562507, 80108940769, 80146599745, 80183539434, 80219759834, 80255260942, 80290042753, 80324105262, 80357448461,
  80390072342, 80421976895, 80453162107, 80483627965, 80513374454, 80542401557, 80570709257, 80598297535, 80625166372, 80651315748,
  80676745641, 80701456030, 80725446894, 80748718210, 80771269955, 80793102108, 80814214645, 80834607545, 80854280785, 80873234343,
  80891468198, 80908982329, 80925776715, 80941851336, 80957206173, 80971841207, 80985756420, 80998951795, 81011427317, 81023182970,
  81034218740, 81044534615, 81054130582, 81063006631, 81071162752, 81078598937, 81085315179, 81091311472, 81096587812, 81101144196,
  81104980622, 81108097090, 81110493601, 81112170157, 81113126762, 81113363422, 81112880145, 81111676938, 81109753812, 81107110779,
  81103747852, 81099665046, 81094862376, 81089339861, 81083097519, 81076135371, 81068453439, 81060051746, 81050930316, 81041089176,
  81030528352, 81019247873, 81007247769, 80994528069, 80981088806, 80966930012, 80952051720, 80936453965, 80920136783, 80903100209,
  80885344280, 80866869034, 80847674509, 80827760743, 80807127776, 80785775646, 80763704394, 80740914059, 80717404681, 80693176301,
  80668228958, 80642562691, 80616177540, 80589073544, 80561250741, 80532709169, 80503448865, 80473469866, 80442772206, 80411355920,
  80379221041, 80346367600, 80312795627, 80278505150, 80243496196, 80207768790, 80171322954, 80134158708, 80096276070, 80057675054,
  80018355673, 79978317937, 79937561851, 79896087418, 79853894636, 79810983501, 79767354004, 79723006132, 79677939866, 79632155184,
  79585652059, 79538430457, 79490490340, 79441831662, 79392454373, 79342358415, 79291543723, 79240010225, 79187757840, 79134786481,
  79081096050, 79026686442, 78971557540, 78915709218, 78859141339, 78801853754, 78743846301, 78685118806, 78625671080, 78565502920,
  78504614105, 78443004396, 78380673573, 78317621435, 78253847797, 78189352490, 78124135362, 78058196276, 77991535116, 77924151777,
  77856046168, 77787218213, 77717667850, 77647395030, 77576399718, 77504681892, 77432241542, 77359078669, 77285193288, 77210585424,
  77135255112, 77059202399, 76982427343, 76904930009, 76826710473, 76747768820, 76668105144, 76587719548, 76506612141, 76424783040,
  76342232370, 76258960263, 76174966857, 76090252297, 76004816734, 75918660323, 75831783225, 75744185606, 75655867636, 75566829490,
  75477071345, 75386593383, 75295395793, 75203478778, 75110842540, 75017487285, 74923413218, 74828620545, 74733109472, 74636880205,
  74539932950, 74442267916, 74343885311, 74244785341, 74144968209, 74044434116, 73943183260, 73841215836, 73738532034, 73635132043,
  73531016045, 73426184218, 73320636736, 73214373767, 73107395473, 72999702010, 72891293528, 72782170173, 72672332085, 72561779394,
  72450512223, 72338530685, 72225834884, 72112424916, 71998300865, 71883462806, 71767910802, 71651644904, 71534665152, 71416971574,
  71298564184, 71179442983, 71059607959, 70939059087, 70817796323, 70695819610, 70573128873, 70449724021, 70325604946, 70200771519,
  70075223596, 69948961010, 69821983575, 69694291084, 69565883308, 69436759996, 69306920872, 69176365636, 69045093962, 68913105498,
  68780399864, 68646976653, 68512835426, 68377975716, 68242397022, 68106098810, 67969080511, 67831341519, 67692881190, 67553698838,
  67413793737, 67273165115, 67131812156, 66989733994, 66846929712, 66703398339, 66559138847, 66414150146, 66268431083, 66121980436,
  65974796908, 65826879125, 65678225628, 65528834865, 65378705185, 65227834827, 65076221910, 64923864417, 64770760178, 64616906849,
  64462301876, 64306947381, 64150845532, 63993998377, 63836407803, 63678075742, 63519004090, 63359195426, 63198650968, 63037372543,
  62875361940, 62712620911, 62549151171, 62384954397, 62220032230, 62054386272, 61888018043, 61720929070, 61553120844, 61384594817,
  61215352404, 61045394982, 60874723842, 60703340285, 60531245573, 60358440930, 60184927542, 60010706506, 59835778930, 59660145884,
  59483808397, 59306767459, 59129024021, 58950578993, 58771433246, 58591587556, 58411042713, 58229799466, 58047858522, 57865220547,
  57681886165, 57497856633, 57313133723, 57127717801, 56941609302, 56754808503, 56567315635, 56379131004, 56190254751, 56000686972,
  55810428446, 55619479169, 55427839089, 55235508106, 55042486072, 54848772789, 54654368009, 54459271566, 54263483109, 54067002234,
  53869828485, 53671961491, 53473400685, 53274145445, 53074195237, 52873549322, 52672207347, 52470168601, 52267432160, 52063997038,
  51859862186, 51655026490, 51449488930, 51243248255, 51036303146, 50828652212, 50620293989, 50411227113, 50201449966, 49990960854,
  49779758000, 49567839809, 49355204475, 49141849701, 48927773521, 48712973780, 48497448054, 48281194136, 48064209374, 47846491410,
  47628037329, 47408844404, 47188909707, 46968230171, 46746802632, 46524623762, 46301690064, 46077997921, 45853543564, 45628323063,
  45402332337, 45175567086, 44948023014, 44719695431, 44490579439, 44260669919, 44029961517, 43798448627, 43566125378, 43332985611,
  43099022865, 42864230348, 42628601002, 42392127270, 42154801179, 41916614301, 41677557707, 41437621916, 41196796840, 40955071710,
  40712435029, 40468874379, 40224376354, 39978926403, 39732508629, 39485105547, 39236697714, 38987263287, 38736777356, 38485210223,
  38233167442, 37980656935, 37727665323, 37474173621, 37220189772, 36965710894, 36710827683, 36455365838, 36199405645, 35942944093,
  35685978128, 35428504656, 35170520538, 34912022593, 34653007594, 34393466367, 34133401498, 33872809620, 33611687315, 33350031117,
  33087837505, 32825096718, 32561811328, 32297977653, 32033591968, 31768650465, 31503142822, 31237071598, 30970432829, 30703222459,
  30435436380, 30167070417, 29898120327, 29628581793, 29358443501, 29087707924, 28816370525, 28544426684, 28271871701, 27998700795,
  27724996872, 27450828310, 27176013770, 26900562865, 26624455316, 26347685623, 26070263573, 25792168078, 25513393344, 25234028489,
  24953972319, 24673218654, 24391761218, 24109593574, 23826709166, 23543101316, 23258780322, 22973722022, 22687919294, 22401364822,
  22114069160, 21826006629, 21537169439, 21247568297, 20957176266, 20666042539, 20374120257, 20081381165, 19787816257, 19493416255,
  19198171663, 18902093591, 18605151127, 18307333991, 18008631641, 17709033198, 17408549973, 17107147951, 16804815277, 16501539762,
  16197343148, 15892196285, 15586033790, 15278896211, 14970757076, 14661579269, 14351388651, 14040125061, 13727823923, 13414410841,
  13099907017, 12784283659, 12467519944, 12149599963, 11830499442, 11510192904, 11188661451, 10865881449, 10541828399, 10216478575,
  9889799668, 9561787640, 9232387161, 8901566403, 8569291806, 8235527637, 7900235701, 7563376219, 7224905635, 6884778524,
  6542945547, 6199365258, 5853965793, 5506685353, 5157456911, 4806206944, 4452854763, 4097311942, 3739479921, 3379253138,
  3016500499, 2651081040, 2282832657, 1911565766, 1537057845, 1159037234, 777172154, 391042140, 0]

private def eVec130 : List Nat :=
[0, 4111546, 8219107, 12322640, 16422105, 20517458, 24608658, 28695663, 32778431, 36856921,
  40931091, 45000900, 49066307, 53127269, 57183747, 61235698, 65283082, 69325858, 73363985, 77397422,
  81426129, 85450065, 89469190, 93483463, 97492845, 101497294, 105496771, 109491235, 113480648, 117464969,
  121444158, 125418176, 129386983, 133350540, 137308808, 141261747, 145209318, 149151483, 153088201, 157019435,
  160945146, 164865294, 168779842, 172688752, 176591984, 180489500, 184381263, 188267233, 192147375, 196021649,
  199890017, 203752443, 207608889, 211459316, 215303689, 219141969, 222974120, 226800104, 230619886, 234433426,
  238240691, 242041641, 245836242, 249624456, 253406248, 257181582, 260950420, 264712728, 268468469, 272217608,
  275960108, 279695936, 283425054, 287147429, 290863024, 294571804, 298273736, 301968782, 305656910, 309338085,
  313012271, 316679434, 320339541, 323992556, 327638446, 331277177, 334908715, 338533026, 342150077, 345759834,
  349362264, 352957333, 356545008, 360125256, 363698045, 367263341, 370821111, 374371324, 377913946, 381448945,
  384976289, 388495946, 392007884, 395512071, 399008475, 402497064, 405977807, 409450672, 412915629, 416372646,
  419821691, 423262734, 426695745, 430120691, 433537544, 436946271, 440346844, 443739231, 447123403, 450499329,
  453866980, 457226326, 460577337, 463919984, 467254237, 470580068, 473897446, 477206343, 480506730, 483798579,
  487081860, 490356545, 493622606, 496880014, 500128741, 503368760, 506600042, 509822559, 513036284, 516241189,
  519437247, 522624431, 525802713, 528972067, 532132465, 535283880, 538426287, 541559658, 544683967, 547799188,
  550905295, 554002261, 557090061, 560168669, 563238060, 566298207, 569349085, 572390670, 575422936, 578445857,
  581459410, 584463570, 587458311, 590443609, 593419440, 596385780, 599342605, 602289890, 605227612, 608155748,
  611074272, 613983163, 616882397, 619771950, 622651800, 625521923, 628382297, 631232899, 634073707, 636904698,
  639725850, 642537140, 645338548, 648130050, 650911626, 653683252, 656444909, 659196575, 661938228, 664669848,
  667391413, 670102902, 672804296, 675495573, 678176713, 680847695, 683508500, 686159107, 688799498, 691429650,
  694049546, 696659166, 699258490, 701847500, 704426175, 706994497, 709552448, 712100008, 714637160, 717163883,
  719680162, 722185976, 724681308, 727166141, 729640456, 732104236, 734557464, 737000122, 739432192, 741853659,
  744264504, 746664711, 749054263, 751433145, 753801339, 756158829, 758505599, 760841633, 763166915, 765481430,
  767785162, 770078095, 772360215, 774631505, 776891951, 779141538, 781380252, 783608077, 785824999, 788031004,
  790226077, 792410205, 794583373, 796745568, 798896775, 801036983, 803166176, 805284342, 807391467, 809487539,
  811572545, 813646472, 815709307, 817761038, 819801653, 821831139, 823849485, 825856678, 827852707, 829837559,
  831811225, 833773692, 835724948, 837664984, 839593787, 841511348, 843417655, 845312698, 847196466, 849068950,
  850930139, 852780022, 854618591, 856445836, 858261746, 860066313, 861859527, 863641379, 865411860, 867170961,
  868918673, 870654988, 872379896, 874093391, 875795463, 877486104, 879165307, 880833063, 882489365, 884134206,
  885767577, 887389473, 888999884, 890598806, 892186229, 893762149, 895326558, 896879450, 898420818, 899950657,
  901468959, 902975720, 904470934, 905954594, 907426695, 908887232, 910336200, 911773594, 913199407, 914613637,
  916016277, 917407323, 918786772, 920154617, 921510856, 922855485, 924188498, 925509893, 926819666, 928117812,
  929404330, 930679216, 931942466, 933194077, 934434047, 935662372, 936879051, 938084081, 939277459, 940459183,
  941629252, 942787662, 943934414, 945069503, 946192930, 947304693, 948404790, 949493220, 950569983, 951635077,
  952688502, 953730256, 954760341, 955778754, 956785496, 957780568, 958763968, 959735697, 960695755, 961644144,
  962580862, 963505912, 964419293, 965321008, 966211056, 967089439, 967956159, 968811217, 969654614, 970486353,
  971306434, 972114861, 972911635, 973696759, 974470235, 975232065, 975982252, 976720799, 977447708, 978162984,
  978866628, 979558645, 980239037, 980907809, 981564963, 982210504, 982844436, 983466762, 984077488, 984676616,
  985264152, 985840100, 986404465, 986957252, 987498465, 988028110, 988546192, 989052716, 989547687, 990031112,
  990502996, 990963344, 991412163, 991849459, 992275237, 992689505, 993092269, 993483534, 993863308, 994231598,
  994588411, 994933753, 995267632, 995590054, 995901029, 996200562, 996488661, 996765335, 997030591, 997284438,
  997526882, 997757933, 997977599, 998185888, 998382809, 998568370, 998742581, 998905450, 999056987, 999197200,
  999326098, 999443692, 999549990, 999645003, 999728739, 999801209, 999862422, 999912390, 999951121, 999978626,
  999994915, 1000000000, 999993890, 999976596, 999948130, 999908501, 999857721, 999795802, 999722753, 999638588,
  999543316, 999436951, 999319503, 999190984, 999051407, 998900782, 998739124, 998566443, 998382752, 998188064,
  997982391, 997765746, 997538142, 997299592, 997050109, 996789706, 996518396, 996236194, 995943112, 995639164,
  995324364, 994998726, 994662263, 994314991, 993956923, 993588073, 993208457, 992818088, 992416982, 992005153,
  991582616, 991149386, 990705479, 990250909, 989785692, 989309844, 988823380, 988326315, 987818667, 987300450,
  986771680, 986232374, 985682549, 985122220, 984551403, 983970117, 983378376, 982776198, 982163601, 981540600,
  980907213, 980263457, 979609350, 978944908, 978270150, 977585093, 976889755, 976184153, 975468306, 974742231,
  974005947, 973259471, 972502822, 971736019, 970959080, 970172023, 969374867, 968567631, 967750334, 966922995,
  966085632, 965238264, 964380912, 963513594, 962636329, 961749138, 960852039, 959945052, 959028197, 958101494,
  957164962, 956218621, 955262492, 954296594, 953320949, 952335575, 951340493, 950335724, 949321288, 948297205,
  947263497, 946220184, 945167286, 944104824, 943032821, 941951295, 940860268, 939759762, 938649798, 937530396,
  936401578, 935263366, 934115780, 932958842, 931792574, 930616997, 929432133, 928238004, 927034631, 925822036,
  924600240, 923369267, 922129137, 920879873, 919621497, 918354030, 917077496, 915791916, 914497312, 913193707,
  911881122, 910559582, 909229107, 907889721, 906541446, 905184306, 903818324, 902443524, 901059928, 899667561,
  898266447, 896856610, 895438073, 894010862, 892575000, 891130513, 889677425, 888215761, 886745545, 885266804,
  883779563, 882283846, 880779680, 879267089, 877746100, 876216738, 874679029, 873133000, 871578676, 870016084,
  868445249, 866866199, 865278959, 863683557, 862080018, 860468369, 858848638, 857220850, 855585034, 853941215,
  852289421, 850629679, 848962015, 847286458, 845603034, 843911771, 842212695, 840505835, 838791217, 837068870,
  835338820, 833601095, 831855722, 830102730, 828342146, 826573997, 824798311, 823015115, 821224439, 819426308,
  817620751, 815807795, 813987469, 812159800, 810324816, 808482545, 806633014, 804776251, 802912284, 801041141,
  799162849, 797277437, 795384933, 793485363, 791578755, 789665139, 787744540, 785816987, 783882509, 781941131,
  779992883, 778037791, 776075884, 774107188, 772131733, 770149545, 768160651, 766165080, 764162859, 762154015,
  760138576, 758116569, 756088021, 754052961, 752011415, 749963411, 747908975, 745848136, 743780920, 741707354,
  739627466, 737541282, 735448830, 733350136, 731245228, 729134132, 727016876, 724893485, 722763987, 720628409,
  718486777, 716339117, 714185457, 712025822, 709860239, 707688735, 705511336, 703328068, 701138958, 698944031,
  696743313, 694536832, 692324612, 690106679, 687883060, 685653781, 683418867, 681178343, 678932236, 676680571,
  674423373, 672160685, 669892550, 667619009, 665340103, 663055875, 660766365, 658471613, 656171660, 653866546,
  651556311, 649240994, 646920634, 644595270, 642264940, 639929683, 637589536, 635244538, 632894725, 630540134,
  628180803, 625816767, 623448064, 621074728, 618696795, 616314301, 613927282, 611535770, 609139802, 606739412,
  604334633, 601925500, 599512045, 597094302, 594672304, 592246084, 589815675, 587381107, 584942414, 582499628,
  580052779, 577601899, 575147018, 572688169, 570225381, 567758684, 565288109, 562813685, 560335442, 557853410,
  555367617, 552878093, 550384866, 547887964, 545387417, 542883251, 540375495, 537864177, 535349324, 532830962,
  530309120, 527783823, 525255099, 522722973, 520187472, 517648622, 515106449, 512560978, 510012235, 507460244,
  504905031, 502346620, 499785037, 497220304, 494652448, 492081491, 489507458, 486930373, 484350258, 481767137,
  479181033, 476591969, 473999968, 471405053, 468807245, 466206568, 463603042, 460996691, 458387536, 455775598,
  453160899, 450543460, 447923303, 445300447, 442674914, 440046724, 437415899, 434782457, 432146420, 429507807,
  426866638, 424222932, 421576710, 418927990, 416276792, 413623135, 410967038, 408308519, 405647597, 402984291,
  400318619, 397650599, 394980250, 392307588, 389632632, 386955400, 384275909, 381594177, 378910220, 376224056,
  373535702, 370845175, 368152490, 365457666, 362760718, 360061663, 357360517, 354657296, 351952016, 349244693,
  346537370, 343830047, 341122724, 338415401, 335708078, 333000755, 330293432, 327586109, 324878786, 322171463,
  319464140, 316756817, 314049494, 311342171, 308634848, 305927525, 303220202, 300512879, 297805556, 295098233,
  292390910, 289683587, 286976264, 284268941, 281561618, 278854295, 276146972, 273439649, 270732326, 268025003,
  265317680, 262610357, 259903034, 257195711, 254488388, 251781065, 249073742, 246366419, 243659096, 240951773,
  238244450, 235537127, 232829804, 230122481, 227415158, 224707835, 222000512, 219293189, 216585866, 213878543,
  211171220, 208463897, 205756574, 203049251, 200341928, 197634605, 194927282, 192219959, 189512636, 186805313,
  184097990, 181390667, 178683344, 175976021, 173268698, 170561375, 167854052, 165146729, 162439406, 159732083,
  157024760, 154317437, 151610114, 148902791, 146195468, 143488145, 140780822, 138073499, 135366176, 132658853,
  129951530, 127244207, 124536884, 121829561, 119122238, 116414915, 113707592, 111000269, 108292946, 105585623,
  102878300, 100170977, 97463654, 94756331, 92049008, 89341685, 86634362, 83927039, 81219716, 78512393,
  75805070, 73097747, 70390424, 67683100, 64975776, 62268452, 59561128, 56853804, 54146480, 51439156,
  48731832, 46024508, 43317184, 40609860, 37902536, 35195212, 32487888, 29780564, 27073240, 24365916,
  21658592, 18951268, 16243944, 13536620, 10829296, 8121972, 5414648, 2707324, 0]

private def u130 : List Nat :=
[0, 341287516, 681855526, 1021704031, 1360833031, 1699242526, 2036932516, 2373903001, 2710153981, 3045685456,
  3380497426, 3714589890, 4047962849, 4380616303, 4712550252, 5043764696, 5374259634, 5704035067, 6033090995, 6361427417,
  6689044334, 7015941746, 7342119652, 7667578053, 7992316949, 8316336339, 8639636224, 8962216603, 9284077477, 9605218846,
  9925640709, 10245343067, 10564325919, 10882589266, 11200133107, 11516957443, 11833062273, 12148447598, 12463113417, 12777059731,
  13090286539, 13402793842, 13714581639, 14025649931, 14335998717, 14645627998, 14954537773, 15262728043, 15570198807, 15876950066,
  16182981820, 16488294068, 16792886811, 17096760049, 17399913781, 17702348008, 18004062730, 18305057947, 18605333659, 18904889865,
  19203726566, 19501843762, 19799241453, 20095919639, 20391878320, 20687117497, 20981637169, 21275437336, 21568517998, 21860879156,
  22152520809, 22443442957, 22733645601, 23023128740, 23311892375, 23599936505, 23887261131, 24173866252, 24459751869, 24744917982,
  25029364590, 25313091694, 25596099294, 25878387390, 26159955982, 26440805070, 26720934653, 27000344732, 27279035307, 27557006378,
  27834257945, 28110790008, 28386602567, 28661695622, 28936069173, 29209723220, 29482657763, 29754872801, 30026368335, 30297144365,
  30567200891, 30836537913, 31105155430, 31373053443, 31640231952, 31906690956, 32172430456, 32437450451, 32701750942, 32965331928,
  33228193409, 33490335386, 33751757858, 34012460825, 34272444287, 34531708244, 34790252695, 35048077641, 35305183082, 35561569017,
  35817235447, 36072182371, 36326409789, 36579917701, 36832706107, 37084775007, 37336124401, 37586754289, 37836664671, 38085855546,
  38334326915, 38582078777, 38829111132, 39075423980, 39321017321, 39565891156, 39810045483, 40053480303, 40296195616, 40538191422,
  40779467721, 41020024512, 41259861796, 41498979572, 41737377841, 41975056602, 42212015856, 42448255602, 42683775841, 42918576572,
  43152657796, 43386019512, 43618661721, 43850584423, 44081787617, 44312271304, 44542035484, 44771080157, 44999405323, 45227010982,
  45453897134, 45680063779, 45905510918, 46130238550, 46354246676, 46577535296, 46800104410, 47021954019, 47243084122, 47463494720,
  47683185813, 47902157401, 48120409485, 48337942065, 48554755141, 48770848713, 48986222781, 49200877346, 49414812408, 49628027967,
  49840524024, 50052300579, 50263357632, 50473695183, 50683313233, 50892211782, 51100390830, 51307850377, 51514590424, 51720610970,
  51925912016, 52130493562, 52334355609, 52537498156, 52739921203, 52941624751, 53142608800, 53342873350, 53542418401, 53741243952,
  53939350004, 54136736557, 54333403611, 54529351166, 54724579222, 54919087778, 55112876835, 55305946392, 55498296450, 55689927008,
  55880838065, 56071029622, 56260501678, 56449254233, 56637287287, 56824600839, 57011194889, 57197069437, 57382224482, 57566660024,
  57750376062, 57933372596, 58115649626, 58297207151, 58478045170, 58658163683, 58837562689, 59016242188, 59194202180, 59371442664,
  59547963639, 59723765105, 59898847061, 60073209506, 60246852440, 60419775863, 60591979774, 60763464172, 60934229057, 61104274429,
  61273600286, 61442206629, 61610093457, 61777260769, 61943708565, 62109436845, 62274445608, 62438734854, 62602304582, 62765154793,
  62927285486, 63088696660, 63249388316, 63409360453, 63568613072, 63727146172, 63884959753, 64042053815, 64198428358, 64354083383,
  64509018889, 64663234877, 64816731347, 64969508299, 65121565734, 65272903652, 65423522054, 65573420940, 65722600310, 65871060166,
  66018800508, 66165821336, 66312122652, 66457704456, 66602566750, 66746709534, 66890132809, 67032836577, 67174820839, 67316085595,
  67456630847, 67596456597, 67735562845, 67873949593, 68011616843, 68148564595, 68284792852, 68420301614, 68555090884, 68689160662,
  68822510951, 68955141752, 69087053066, 69218244895, 69348717241, 69478470105, 69607503488, 69735817392, 69863411818, 69990286768,
  70116442243, 70241878244, 70366594773, 70490591830, 70613869416, 70736427532, 70858266179, 70979385357, 71099785067, 71219465308,
  71338426081, 71456667386, 71574189222, 71690991589, 71807074487, 71922437914, 72037081870, 72151006353, 72264211363, 72376696898,
  72488462956, 72599509535, 72709836634, 72819444251, 72928332383, 73036501028, 73143950184, 73250679848, 73356690017, 73461980689,
  73566551861, 73670403530, 73773535693, 73875948347, 73977641488, 74078615114, 74178869221, 74278403806, 74377218866, 74475314397,
  74572690396, 74669346860, 74765283785, 74860501169, 74954999008, 75048777299, 75141836039, 75234175225, 75325794854, 75416694923,
  75506875430, 75596336372, 75685077747, 75773099552, 75860401786, 75946984446, 76032847531, 76117991039, 76202414968, 76286119317,
  76369104086, 76451369273, 76532914878, 76613740901, 76693847341, 76773234199, 76851901475, 76929849170, 77007077284, 77083585819,
  77159374776, 77234444157, 77308793964, 77382424200, 77455334866, 77527525966, 77598997503, 77669749480, 77739781900, 77809094768,
  77877688088, 77945561864, 78012716102, 78079150806, 78144865981, 78209861634, 78274137769, 78337694393, 78400531513, 78462649134,
  78524047264, 78584725909, 78644685076, 78703924773, 78762445007, 78820245786, 78877327117, 78933689009, 78989331469, 79044254505,
  79098458125, 79151942337, 79204707150, 79256752571, 79308078609, 79358685271, 79408572566, 79457740501, 79506189083, 79553918320,
  79600928220, 79647218789, 79692790033, 79737641959, 79781774573, 79825187880, 79867881885, 79909856592, 79951112005, 79991648127,
  80031464961, 80070562508, 80108940770, 80146599746, 80183539435, 80219759835, 80255260943, 80290042754, 80324105263, 80357448462,
  80390072343, 80421976896, 80453162108, 80483627966, 80513374455, 80542401558, 80570709258, 80598297536, 80625166373, 80651315749,
  80676745642, 80701456031, 80725446895, 80748718211, 80771269956, 80793102109, 80814214646, 80834607546, 80854280786, 80873234344,
  80891468199, 80908982330, 80925776716, 80941851337, 80957206174, 80971841208, 80985756421, 80998951796, 81011427318, 81023182971,
  81034218741, 81044534616, 81054130583, 81063006632, 81071162753, 81078598938, 81085315180, 81091311473, 81096587813, 81101144197,
  81104980623, 81108097091, 81110493602, 81112170158, 81113126763, 81113363423, 81112880146, 81111676939, 81109753813, 81107110780,
  81103747853, 81099665047, 81094862377, 81089339862, 81083097520, 81076135372, 81068453440, 81060051747, 81050930317, 81041089177,
  81030528353, 81019247874, 81007247770, 80994528070, 80981088807, 80966930013, 80952051721, 80936453966, 80920136784, 80903100210,
  80885344281, 80866869035, 80847674510, 80827760744, 80807127777, 80785775647, 80763704395, 80740914060, 80717404682, 80693176302,
  80668228959, 80642562692, 80616177541, 80589073545, 80561250742, 80532709170, 80503448866, 80473469867, 80442772207, 80411355921,
  80379221042, 80346367601, 80312795628, 80278505151, 80243496197, 80207768791, 80171322955, 80134158709, 80096276071, 80057675055,
  80018355674, 79978317938, 79937561852, 79896087419, 79853894637, 79810983502, 79767354005, 79723006133, 79677939867, 79632155185,
  79585652060, 79538430458, 79490490341, 79441831663, 79392454374, 79342358416, 79291543724, 79240010226, 79187757841, 79134786482,
  79081096051, 79026686443, 78971557541, 78915709219, 78859141340, 78801853755, 78743846302, 78685118807, 78625671081, 78565502921,
  78504614106, 78443004397, 78380673574, 78317621436, 78253847798, 78189352491, 78124135363, 78058196277, 77991535117, 77924151778,
  77856046169, 77787218214, 77717667851, 77647395031, 77576399719, 77504681893, 77432241543, 77359078670, 77285193289, 77210585425,
  77135255113, 77059202400, 76982427344, 76904930010, 76826710474, 76747768821, 76668105145, 76587719549, 76506612142, 76424783041,
  76342232371, 76258960264, 76174966858, 76090252298, 76004816735, 75918660324, 75831783226, 75744185607, 75655867637, 75566829491,
  75477071346, 75386593384, 75295395794, 75203478779, 75110842541, 75017487286, 74923413219, 74828620546, 74733109473, 74636880206,
  74539932951, 74442267917, 74343885312, 74244785342, 74144968210, 74044434117, 73943183261, 73841215837, 73738532035, 73635132044,
  73531016046, 73426184219, 73320636737, 73214373768, 73107395474, 72999702011, 72891293529, 72782170174, 72672332086, 72561779395,
  72450512224, 72338530686, 72225834885, 72112424917, 71998300866, 71883462807, 71767910803, 71651644905, 71534665153, 71416971575,
  71298564185, 71179442984, 71059607960, 70939059088, 70817796324, 70695819611, 70573128874, 70449724022, 70325604947, 70200771520,
  70075223597, 69948961011, 69821983576, 69694291085, 69565883309, 69436759997, 69306920873, 69176365637, 69045093963, 68913105499,
  68780399865, 68646976654, 68512835427, 68377975717, 68242397023, 68106098811, 67969080512, 67831341520, 67692881191, 67553698839,
  67413793738, 67273165116, 67131812157, 66989733995, 66846929713, 66703398340, 66559138848, 66414150147, 66268431084, 66121980437,
  65974796909, 65826879126, 65678225629, 65528834866, 65378705186, 65227834828, 65076221911, 64923864418, 64770760179, 64616906850,
  64462301877, 64306947382, 64150845533, 63993998378, 63836407804, 63678075743, 63519004091, 63359195427, 63198650969, 63037372544,
  62875361941, 62712620912, 62549151172, 62384954398, 62220032231, 62054386273, 61888018044, 61720929071, 61553120845, 61384594818,
  61215352405, 61045394983, 60874723843, 60703340286, 60531245574, 60358440931, 60184927543, 60010706507, 59835778931, 59660145885,
  59483808398, 59306767460, 59129024022, 58950578994, 58771433247, 58591587557, 58411042714, 58229799467, 58047858523, 57865220548,
  57681886166, 57497856634, 57313133724, 57127717802, 56941609303, 56754808504, 56567315636, 56379131005, 56190254752, 56000686973,
  55810428447, 55619479170, 55427839090, 55235508107, 55042486073, 54848772790, 54654368010, 54459271567, 54263483110, 54067002235,
  53869828486, 53671961492, 53473400686, 53274145446, 53074195238, 52873549323, 52672207348, 52470168602, 52267432161, 52063997039,
  51859862187, 51655026491, 51449488931, 51243248256, 51036303147, 50828652213, 50620293990, 50411227114, 50201449967, 49990960855,
  49779758001, 49567839810, 49355204476, 49141849702, 48927773522, 48712973781, 48497448055, 48281194137, 48064209375, 47846491411,
  47628037330, 47408844405, 47188909708, 46968230172, 46746802633, 46524623763, 46301690065, 46077997922, 45853543565, 45628323064,
  45402332338, 45175567087, 44948023015, 44719695432, 44490579440, 44260669920, 44029961518, 43798448628, 43566125379, 43332985612,
  43099022866, 42864230349, 42628601003, 42392127271, 42154801180, 41916614302, 41677557708, 41437621917, 41196796841, 40955071711,
  40712435030, 40468874380, 40224376355, 39978926404, 39732508630, 39485105548, 39236697715, 38987263288, 38736777357, 38485210224,
  38233167443, 37980656936, 37727665324, 37474173622, 37220189773, 36965710895, 36710827684, 36455365839, 36199405646, 35942944094,
  35685978129, 35428504657, 35170520539, 34912022594, 34653007595, 34393466368, 34133401499, 33872809621, 33611687316, 33350031118,
  33087837506, 32825096719, 32561811329, 32297977654, 32033591969, 31768650466, 31503142823, 31237071599, 30970432830, 30703222460,
  30435436381, 30167070418, 29898120328, 29628581794, 29358443502, 29087707925, 28816370526, 28544426685, 28271871702, 27998700796,
  27724996873, 27450828311, 27176013771, 26900562866, 26624455317, 26347685624, 26070263574, 25792168079, 25513393345, 25234028490,
  24953972320, 24673218655, 24391761219, 24109593575, 23826709167, 23543101317, 23258780323, 22973722023, 22687919295, 22401364823,
  22114069161, 21826006630, 21537169440, 21247568298, 20957176267, 20666042540, 20374120258, 20081381166, 19787816258, 19493416256,
  19198171664, 18902093592, 18605151128, 18307333992, 18008631642, 17709033199, 17408549974, 17107147952, 16804815278, 16501539763,
  16197343149, 15892196286, 15586033791, 15278896212, 14970757077, 14661579270, 14351388652, 14040125062, 13727823924, 13414410842,
  13099907018, 12784283660, 12467519945, 12149599964, 11830499443, 11510192905, 11188661452, 10865881450, 10541828400, 10216478576,
  9889799669, 9561787641, 9232387162, 8901566404, 8569291807, 8235527638, 7900235702, 7563376220, 7224905636, 6884778525,
  6542945548, 6199365259, 5853965794, 5506685354, 5157456912, 4806206945, 4452854764, 4097311943, 3739479922, 3379253139,
  3016500500, 2651081041, 2282832658, 1911565767, 1537057846, 1159037235, 777172155, 391042141, 0]

private def c170_m0 : List Nat :=
[0, 290339666, 580073877, 869202566, 1157725666, 1445643109, 1732954828, 2019660756, 2305760827, 2591254974,
  2876143130, 3160425230, 3444101207, 3727170996, 4009634531, 4291491746, 4572742577, 4853386958, 5133424825, 5412856112,
  5691680756, 5969898692, 6247509856, 6524514185, 6800911615, 7076702082, 7351885523, 7626461875, 7900431076, 8173793062,
  8446547772, 8718695143, 8990235113, 9261167621, 9531492605, 9801210003, 10070319755, 10338821800, 10606716077, 10874002525,
  11140681085, 11406751696, 11672214299, 11937068834, 12201315242, 12464953464, 12727983440, 12990405113, 13252218424, 13513423314,
  13774019726, 14034007602, 14293386885, 14552157517, 14810319441, 15067872601, 15324816940, 15581152402, 15836878931, 16091996471,
  16346504966, 16600404361, 16853694601, 17106375631, 17358447397, 17609909844, 17860762918, 18111006565, 18360640731, 18609665363,
  18858080408, 19105885812, 19353081524, 19599667490, 19845643659, 20091009978, 20335766396, 20579912861, 20823449322, 21066375728,
  21308692028, 21550398172, 21791494109, 22031979789, 22271855162, 22511120178, 22749774788, 22987818943, 23225252594, 23462075692,
  23698288189, 23933890036, 24168881185, 24403261588, 24637031198, 24870189967, 25102737847, 25334674792, 25566000754, 25796715687,
  26026819545, 26256312281, 26485193849, 26713464202, 26941123295, 27168171083, 27394607520, 27620432560, 27845646158, 28070248270,
  28294238850, 28517617853, 28740385235, 28962540952, 29184084959, 29405017212, 29625337667, 29845046280, 30064143008, 30282627807,
  30500500633, 30717761443, 30934410194, 31150446843, 31365871347, 31580683663, 31794883748, 32008471561, 32221447059, 32433810200,
  32645560941, 32856699242, 33067225060, 33277138354, 33486439083, 33695127205, 33903202680, 34110665467, 34317515525, 34523752814,
  34729377294, 34934388925, 35138787667, 35342573480, 35545746325, 35748306163, 35950252954, 36151586660, 36352307242, 36552414663,
  36751908883, 36950789866, 37149057573, 37346711967, 37543753011, 37740180668, 37935994901, 38131195674, 38325782951, 38519756696,
  38713116873, 38905863447, 39097996384, 39289515648, 39480421205, 39670713020, 39860391060, 40049455291, 40237905680, 40425742194,
  40612964800, 40799573466, 40985568160, 41170948850, 41355715505, 41539868093, 41723406584, 41906330948, 42088641154, 42270337173,
  42451418975, 42631886532, 42811739814, 42990978793, 43169603442, 43347613732, 43525009637, 43701791129, 43877958182, 44053510770,
  44228448866, 44402772446, 44576481484, 44749575956, 44922055837, 45093921103, 45265171731, 45435807698, 45605828980, 45775235555,
  45944027401, 46112204497, 46279766821, 46446714352, 46613047069, 46778764953, 46943867983, 47108356140, 47272229405, 47435487759,
  47598131184, 47760159661, 47921573173, 48082371703, 48242555234, 48402123749, 48561077232, 48719415667, 48877139039, 49034247332,
  49190740532, 49346618623, 49501881592, 49656529425, 49810562108, 49963979628, 50116781971, 50268969125, 50420541078, 50571497817,
  50721839331, 50871565607, 51020676635, 51169172403, 51317052900, 51464318116, 51610968040, 51757002661, 51902421970, 52047225956,
  52191414610, 52334987922, 52477945883, 52620288483, 52762015713, 52903127563, 53043624025, 53183505089, 53322770747, 53461420989,
  53599455807, 53736875191, 53873679132, 54009867622, 54145440651, 54280398210, 54414740289, 54548466879, 54681577971, 54814073554,
  54945953619, 55077218155, 55207867151, 55337900597, 55467318481, 55596120791, 55724307516, 55851878643, 55978834159, 56105174050,
  56230898303, 56356006903, 56480499834, 56604377080, 56727638625, 56850284451, 56972314541, 57093728878, 57214527443, 57334710218,
  57454277184, 57573228322, 57691563613, 57809283039, 57926386580, 58042874218, 58158745933, 58274001707, 58388641521, 58502665357,
  58616073196, 58728865021, 58841040813, 58952600556, 59063544232, 59173871825, 59283583318, 59392678696, 59501157944, 59609021047,
  59716267990, 59822898760, 59928913345, 60034311731, 60139093907, 60243259862, 60346809586, 60449743069, 60552060301, 60653761275,
  60754845983, 60855314419, 60955166577, 61054402451, 61153022038, 61251025334, 61348412336, 61445183043, 61541337454, 61636875568,
  61731797387, 61826102913, 61919792149, 62012865098, 62105321764, 62197162154, 62288386273, 62378994129, 62468985731, 62558361087,
  62647120208, 62735263105, 62822789789, 62909700274, 62995994574, 63081672703, 63166734677, 63251180513, 63335010228, 63418223840,
  63500821369, 63582802835, 63664168260, 63744917665, 63825051073, 63904568507, 63983469992, 64061755554, 64139425218, 64216479012,
  64292916963, 64368739099, 64443945450, 64518536046, 64592510917, 64665870095, 64738613612, 64810741501, 64882253795, 64953150528,
  65023431736, 65093097453, 65162147716, 65230582561, 65298402025, 65365606146, 65432194962, 65498168511, 65563526832, 65628269964,
  65692397946, 65755910819, 65818808622, 65881091396, 65942759181, 66003812017, 66064249946, 66124073008, 66183281243, 66241874693,
  66299853398, 66357217399, 66413966737, 66470101451, 66525621582, 66580527169, 66634818252, 66688494869, 66741557060, 66794004862,
  66845838312, 66897057448, 66947662305, 66997652919, 67047029325, 67095791556, 67143939646, 67191473626, 67238393526, 67284699377,
  67330391207, 67375469043, 67419932910, 67463782834, 67507018836, 67549640939, 67591649161, 67633043521, 67673824034, 67713990714,
  67753543574, 67792482623, 67830807868, 67868519315, 67905616966, 67942100821, 67977970878, 68013227131, 68047869572, 68081898189,
  68115312968, 68148113890, 68180300934, 68211874075, 68242833283, 68273178525, 68302909764, 68332026958, 68360530061, 68388419021,
  68415693782, 68442354283, 68468400456, 68493832229, 68518649522, 68542852250, 68566440320, 68589413632, 68611772079, 68633515545,
  68654643905, 68675157025, 68695054781, 68714337057, 68733003748, 68751054763, 68768490018, 68785309439, 68801512958, 68817100517,
  68832072065, 68846427560, 68860166966, 68873290256, 68885797409, 68897688413, 68908963261, 68919621955, 68929664502, 68939090916,
  68947901217, 68956095433, 68963673596, 68970635745, 68976981925, 68982712185, 68987826582, 68992325179, 68996208043, 68999475247,
  69002126868, 69004162988, 69005583694, 69006389078, 69006579236, 69006154267, 69005114275, 69003459368, 69001189658, 68998305260,
  68994806293, 68990692879, 68985965145, 68980623219, 68974667233, 68968097323, 68960913626, 68953116281, 68944705434, 68935681230,
  68926043816, 68915793341, 68904929957, 68893453817, 68881365075, 68868663889, 68855350416, 68841424815, 68826887246, 68811737871,
  68795976852, 68779604352, 68762620534, 68745025562, 68726819601, 68708002815, 68688575368, 68668537425, 68647889151, 68626630709,
  68604762262, 68582283973, 68559196004, 68535498516, 68511191669, 68486275622, 68460750533, 68434616557, 68407873849, 68380522561,
  68352562844, 68323994846, 68294818717, 68265034609, 68234642673, 68203643054, 68172035897, 68139821341, 68106999522, 68073570573,
  68039534623, 68004891799, 67969642224, 67933786017, 67897323292, 67860254158, 67822578718, 67784297071, 67745409311, 67705915525,
  67665815795, 67625110198, 67583798804, 67541881677, 67499358874, 67456230447, 67412496440, 67368156891, 67323211833, 67277661291,
  67231505280, 67184743810, 67137376880, 67089404482, 67040826599, 66991643205, 66941854265, 66891459734, 66840459557, 66788853670,
  66736641998, 66683824456, 66630400947, 66576371365, 66521735590, 66466493492, 66410644927, 66354189739, 66297127760, 66239458807,
  66181182683, 66122299179, 66062808069, 66002709113, 65942002054, 65880686621, 65818762526, 65756229463, 65693087108, 65629335119,
  65564973135, 65500000775, 65434417638, 65368223303, 65301417327, 65233999244, 65165968563, 65097324770, 65028067325, 64958195660,
  64887709181, 64816607263, 64744889252, 64672554462, 64599602174, 64526031632, 64451842043, 64377032576, 64301602358, 64225550471,
  64148875951, 64071577782, 63993654896, 63915106166, 63835930401, 63756126342, 63675692653, 63594627915, 63512930613, 63430599123,
  63347631689, 63264029772, 63179794812, 63094928594, 63009433051, 62923309551, 62836559443, 62749184032, 62661184629, 62572562527,
  62483319001, 62393455305, 62302972651, 62211872257, 62120155323, 62027823030, 61934876540, 61841316970, 61747145391, 61652362910,
  61556970668, 61460969679, 61364360911, 61267145423, 61169324228, 61070898347, 60971868923, 60872236882, 60772003102, 60671168471,
  60569733915, 60467700284, 60365068407, 60261839094, 60158013137, 60053591307, 59948574387, 59842963138, 59736758273, 59629960485,
  59522570478, 59414588935, 59306016582, 59196854063, 59087101906, 58976760682, 58865830942, 58754313768, 58642209209, 58529517787,
  58416240003, 58302376336, 58187927246, 58072893170, 57957274525, 57841071706, 57724285051, 57606914912, 57488961619, 57370425480,
  57251306781, 57131605785, 57011322696, 56890457733, 56769011090, 56646982940, 56524373431, 56401182651, 56277410701, 56153057658,
  56028123576, 55902608484, 55776512386, 55649835260, 55522577061, 55394737676, 55266317008, 55137314933, 55007731301, 54877565935,
  54746818631, 54615489675, 54483579751, 54351088475, 54218015519, 54084360440, 53950122765, 53815302079, 53679897848, 53543909506,
  53407337014, 53270179738, 53132437013, 52994108139, 52855192383, 52715688977, 52575597120, 52434916074, 52293644965, 52151782881,
  52009328873, 51866282059, 51722641411, 51578405862, 51433574414, 51288145916, 51142119513, 50995494079, 50848268330, 50700440935,
  50552010516, 50402975648, 50253334980, 50103086986, 49952230088, 49800762657, 49648683009, 49495989535, 49342680437, 49188753856,
  49034207874, 48879040710, 48723250424, 48566834701, 48409791480, 48252118554, 48093813512, 47934874108, 47775297757, 47615082096,
  47454224338, 47292721838, 47130571796, 46967771306, 46804317386, 46640206929, 46475436694, 46310003350, 46143903444, 45977133401,
  45809689527, 45641567959, 45472764832, 45303275978, 45133097067, 44962223596, 44790650877, 44618374027, 44445387954, 44271687342,
  44097266637, 43922120026, 43746241488, 43569624612, 43392262661, 43214148542, 43035274770, 42855633428, 42675216124, 42494013934,
  42312017363, 42129216197, 41945599451, 41761155245, 41575870649, 41389731490, 41202722070, 41014824808, 40826019713, 40636282725,
  40446157936, 40255643606, 40064799574, 39873653086, 39682109721, 39490167676, 39297820862, 39105071704, 38911918343, 38718358899,
  38524391471, 38330009752, 38135216193, 37940008833, 37744385691, 37548344765, 37351879509, 37154983294, 36957663162, 36759926240,
  36561751917, 36363133334, 36164087039, 35964606139, 35764693174, 35564369834, 35363600343, 35162377556, 34960703966, 34758587000,
  34556014454, 34352983897, 34149492860, 33945538866, 33741119395, 33536237002, 33330889138, 33125068049, 32918771079, 32712000816,
  32504754571, 32297040264, 32088844514, 31880148333, 31670959661, 31461275613, 31251186883, 31040519167, 30829352748, 30617684612,
  30405511702, 30192830921, 29979639127, 29765933135, 29551709715, 29336959690, 29121685643, 28905884203, 28689551949, 28472685411,
  28255281065, 28037329146, 27818832222, 27599786608, 27380188575, 27160034311, 26939313489, 26718028665, 26496175870, 26273751045,
  26050750077, 25827168786, 25603002924, 25378248171, 25152893208, 24926940503, 24700385513, 24473223614, 24245450101, 24017060187,
  23788136774, 23558748233, 23328713221, 23098041344, 22866712318, 22634720636, 22402076079, 22168757553, 21934759258, 21700170304,
  21464889491, 21228910633, 20992227445, 20754833483, 20516722184, 20277886863, 20038337809, 19798050852, 19557018862, 19315234514,
  19072708354, 18829414692, 18585345729, 18340512164, 18094887049, 17848519566, 17601362846, 17353388622, 17104587878, 16854951324,
  16604469451, 16353153357, 16100972118, 15847915439, 15593972765, 15339133202, 15083408046, 14826763267, 14569186993, 14310667019,
  14051225069, 13790831974, 13529422333, 13267036674, 13003648503, 12739220685, 12473779055, 12207263430, 11939709209, 11671041970,
  11401282887, 11130403139, 10858381873, 10585203147, 10310842653, 10035274877, 9758480885, 9480437001, 9201118682, 8920502157,
  8638555067, 8355273322, 8070601534, 7784507813, 7496958535, 7207917894, 6917347618, 6625207842, 6331454918, 6036043318,
  5738923590, 5440054162, 5139363030, 4836788238, 4532262578, 4225712324, 3917056550, 3606206555, 3293063453, 2977521292,
  2659448500, 2338703516, 2015123469, 1688517751, 1358662408, 1025283631, 688046061, 346522069, 0]

private def c170_out : List Nat :=
[0, 287063592, 573525884, 859386841, 1144646427, 1429304606, 1713361343, 1996816602, 2279670348, 2561922545,
  2843573159, 3124622154, 3405069495, 3684915147, 3964159076, 4242801247, 4520841625, 4798280176, 5075116865, 5351351658,
  5626984521, 5902015420, 6176444321, 6450271190, 6723495994, 6996118699, 7268139271, 7539557677, 7810373884, 8080587859,
  8350199568, 8619208979, 8887616059, 9155420775, 9422623095, 9689222986, 9955220416, 10220615353, 10485407764, 10749597618,
  11013184883, 11276169528, 11538551521, 11800330830, 12061507424, 12322081272, 12582052343, 12841420606, 13100186031, 13358348587,
  13615908243, 13872864969, 14129218735, 14384969511, 14640117266, 14894661971, 15148603597, 15401942114, 15654677492, 15906809702,
  16158338716, 16409264504, 16659587037, 16909306287, 17158422225, 17406934823, 17654844052, 17902149885, 18148852293, 18394951249,
  18640446725, 18885338693, 19129627126, 19373311997, 19616393279, 19858870944, 20100744966, 20342015318, 20582681973, 20822744905,
  21062204088, 21301059495, 21539311100, 21776958877, 22014002801, 22250442846, 22486278986, 22721511196, 22956139450, 23190163723,
  23423583991, 23656400228, 23888612409, 24120220509, 24351224504, 24581624370, 24811420081, 25040611614, 25269198944, 25497182047,
  25724560898, 25951335474, 26177505751, 26403071705, 26628033312, 26852390548, 27076143389, 27299291812, 27521835794, 27743775310,
  27965110337, 28185840852, 28405966831, 28625488251, 28844405088, 29062717319, 29280424921, 29497527870, 29714026144, 29929919719,
  30145208572, 30359892679, 30573972018, 30787446566, 31000316300, 31212581196, 31424241232, 31635296385, 31845746632, 32055591951,
  32264832318, 32473467711, 32681498108, 32888923486, 33095743822, 33301959094, 33507569280, 33712574357, 33916974303, 34120769096,
  34323958714, 34526543135, 34728522337, 34929896298, 35130664997, 35330828412, 35530386521, 35729339304, 35927686738, 36125428803,
  36322565478, 36519096741, 36715022572, 36910342951, 37105057856, 37299167268, 37492671166, 37685569530, 37877862340, 38069549576,
  38260631219, 38451107249, 38640977647, 38830242394, 39018901471, 39206954859, 39394402539, 39581244493, 39767480703, 39953111151,
  40138135819, 40322554689, 40506367744, 40689574967, 40872176341, 41054171849, 41235561474, 41416345200, 41596523011, 41776094891,
  41955060825, 42133420797, 42311174791, 42488322793, 42664864788, 42840800762, 43016130701, 43190854590, 43364972416, 43538484165,
  43711389824, 43883689380, 44055382821, 44226470134, 44396951307, 44566826328, 44736095185, 44904757867, 45072814363, 45240264662,
  45407108753, 45573346626, 45738978271, 45904003678, 46068422838, 46232235741, 46395442378, 46558042741, 46720036821, 46881424610,
  47042206099, 47202381281, 47361950149, 47520912695, 47679268913, 47837018795, 47994162335, 48150699527, 48306630365, 48461954842,
  48616672954, 48770784694, 48924290058, 49077189041, 49229481637, 49381167843, 49532247654, 49682721065, 49832588073, 49981848673,
  50130502862, 50278550636, 50425991992, 50572826926, 50719055436, 50864677518, 51009693169, 51154102386, 51297905166, 51441101507,
  51583691406, 51725674860, 51867051867, 52007822423, 52147986527, 52287544175, 52426495365, 52564840094, 52702578359, 52839710158,
  52976235487, 53112154344, 53247466725, 53382172626, 53516272044, 53649764976, 53782651417, 53914931363, 54046604810, 54177671753,
  54308132186, 54437986104, 54567233501, 54695874371, 54823908708, 54951336503, 55078157750, 55204372440, 55329980564, 55454982112,
  55579377075, 55703165441, 55826347199, 55948922336, 56070890839, 56192252695, 56313007889, 56433156407, 56552698233, 56671633353,
  56789961750, 56907683408, 57024798312, 57141306444, 57257207789, 57372502329, 57487190048, 57601270929, 57714744956, 57827612112,
  57939872380, 58051525745, 58162572190, 58273011699, 58382844257, 58492069848, 58600688457, 58708700070, 58816104672, 58922902250,
  59029092789, 59134676277, 59239652702, 59344022051, 59447784313, 59550939477, 59653487533, 59755428471, 59856762282, 59957488957,
  60057608489, 60157120871, 60256026096, 60354324158, 60452015052, 60549098774, 60645575320, 60741444688, 60836706875, 60931361880,
  61025409703, 61118850344, 61211683804, 61303910085, 61395529190, 61486541122, 61576945885, 61666743485, 61755933928, 61844517220,
  61932493369, 62019862384, 62106624273, 62192779047, 62278326717, 62363267295, 62447600793, 62531327225, 62614446604, 62696958946,
  62778864267, 62860162583, 62940853911, 63020938270, 63100415678, 63179286155, 63257549721, 63335206398, 63412256207, 63488699170,
  63564535311, 63639764654, 63714387223, 63788403043, 63861812140, 63934614540, 64006810270, 64078399358, 64149381832, 64219757721,
  64289527054, 64358689861, 64427246172, 64495196018, 64562539430, 64629276439, 64695407077, 64760931377, 64825849371, 64890161092,
  64953866573, 65016965848, 65079458949, 65141345911, 65202626766, 65263301549, 65323370293, 65382833032, 65441689800, 65499940630,
  65557585555, 65614624609, 65671057825, 65726885235, 65782106872, 65836722767, 65890732952, 65944137458, 65996936316, 66049129556,
  66100717207, 66151699297, 66202075855, 66251846907, 66301012479, 66349572597, 66397527285, 66444876566, 66491620462, 66537758994,
  66583292181, 66628220041, 66672542591, 66716259846, 66759371820, 66801878524, 66843779969, 66885076163, 66925767113, 66965852823,
  67005333295, 67044208529, 67082478522, 67120143270, 67157202766, 67193656999, 67229505957, 67264749625, 67299387983, 67333421010,
  67366848681, 67399670967, 67431887836, 67463499252, 67494505176, 67524905563, 67554700366, 67583889531, 67612473002, 67640450716,
  67667822606, 67694588600, 67720748619, 67746302579, 67771250389, 67795591953, 67819327166, 67842455918, 67864978089, 67886893552,
  67908202171, 67928903801, 67948998304, 67968485554, 67987365434, 68005637839, 68023302674, 68040359851, 68056809291, 68072650923,
  68087884683, 68102510515, 68116528371, 68129938210, 68142739998, 68154933709, 68166519323, 68177496827, 68187866215, 68197627487,
  68206780649, 68215325714, 68223262701, 68230591634, 68237312543, 68243425463, 68248930436, 68253827509, 68258116735, 68261798172,
  68264871881, 68267337930, 68269196391, 68270447339, 68271090855, 68271127023, 68270555931, 68269377671, 68267592339, 68265200035,
  68262200861, 68258594924, 68254382333, 68249563201, 68244137644, 68238105780, 68231467730, 68224223618, 68216373572, 68207917721,
  68198856195, 68189189126, 68178916649, 68168038900, 68156556017, 68144468140, 68131775409, 68118477966, 68104575954, 68090069517,
  68074958800, 68059243949, 68042925110, 68026002429, 68008476053, 67990346128, 67971612802, 67952276222, 67932336534, 67911793884,
  67890648417, 67868900279, 67846549613, 67823596563, 67800041271, 67775883877, 67751124522, 67725763343, 67699800476, 67673236055,
  67646070213, 67618303081, 67589934790, 67560965474, 67531395264, 67501224289, 67470452674, 67439080541, 67407108007, 67374535187,
  67341362191, 67307589128, 67273216103, 67238243216, 67202670563, 67166498234, 67129726314, 67092354882, 67054384014, 67015813780,
  66976644242, 66936875459, 66896507482, 66855540357, 66813974122, 66771808810, 66729044447, 66685681052, 66641718640, 66597157216,
  66551996778, 66506237316, 66459878811, 66412921236, 66365364556, 66317208726, 66268453692, 66219099391, 66169145749, 66118592683,
  66067440100, 66015687895, 65963335954, 65910384151, 65856832349, 65802680397, 65747928135, 65692575387, 65636621965, 65580067669,
  65522912284, 65465155581, 65406797316, 65347837230, 65288275048, 65228110481, 65167343221, 65105972944, 65043999307, 64981421950,
  64918240494, 64854454539, 64790063666, 64725067435, 64659465384, 64593257029, 64526441861, 64459019347, 64390988929, 64322350021,
  64253102009, 64183244252, 64112776076, 64041696778, 63970005619, 63897701825, 63824784586, 63751253053, 63677106333, 63602343491,
  63526963544, 63450965459, 63374348149, 63297110469, 63219251211, 63140769097, 63061662773, 62981930802, 62901571651, 62820583678,
  62738965110, 62656717375, 62573841883, 62490340387, 62406214790, 62321466429, 62236096622, 62150106643, 62063497774, 61976271278,
  61888428399, 61799970363, 61710898351, 61621213553, 61530917139, 61440010261, 61348494052, 61256369601, 61163637951, 61070300179,
  60976357400, 60881810599, 60786660716, 60690908783, 60594555784, 60497602714, 60400050689, 60301900607, 60203153320, 60103809689,
  60003870614, 59903336918, 59802209404, 59700488857, 59598176042, 59495271705, 59391776602, 59287691470, 59183016996, 59077753848,
  58971902704, 58865464223, 58758439107, 58650827975, 58542631330, 58433849719, 58324483669, 58214534238, 58104001452, 57992885808,
  57881187784, 57768907836, 57656046400, 57542603891, 57428580701, 57313977203, 57198793713, 57083030560, 56966688052, 56849766474,
  56732266089, 56614187139, 56495529806, 56376294286, 56256480753, 56136089357, 56015120226, 55893573425, 55771449035, 55648747113,
  55525467690, 55401610775, 55277176351, 55152164377, 55026574785, 54900407443, 54773662234, 54646339013, 54518437611, 54389957831,
  54260899449, 54131262731, 54001048343, 53870255879, 53738884995, 53606935226, 53474406081, 53341297126, 53207607808, 53073337543,
  52938486273, 52803053346, 52667038077, 52530439749, 52393257610, 52255490876, 52117138725, 51978200404, 51838675019, 51698561642,
  51557859305, 51416567109, 51274684010, 51132208923, 50989140832, 50845478569, 50701221263, 50556367771, 50410916792, 50264866978,
  50118216935, 49970965222, 49823110470, 49674651138, 49525585633, 49375912308, 49225629463, 49074735475, 48923228528, 48771106749,
  48618368203, 48465011095, 48311033469, 48156432995, 48001207595, 47845355049, 47688872930, 47531758977, 47374010590, 47215625391,
  47056600580, 46896933496, 46736621324, 46575661145, 46414049962, 46251784653, 46088861964, 45925278549, 45761030942, 45596115553,
  45430528674, 45264266429, 45097324939, 44929700022, 44761387335, 44592382361, 44422680400, 44252276554, 44081165720, 43909342567,
  43736801528, 43563536778, 43389542282, 43214811617, 43039338032, 42863114423, 42686133291, 42508386708, 42329866268, 42150563035,
  41970467502, 41789569443, 41607857860, 41425320862, 41241945506, 41057717608, 40872621457, 40686639461, 40499751617, 40311933853,
  40123728289, 39935133183, 39746208375, 39556981111, 39367356970, 39177334149, 38986906559, 38796076625, 38604842488, 38413202268,
  38221154064, 38028691569, 37835817234, 37642529099, 37448825181, 37254703479, 37060157448, 36865180457, 36669779550, 36473961852,
  36277706753, 36081007394, 35883880323, 35686318647, 35488324906, 35289920790, 35091070523, 34891766961, 34692012595, 34491814854,
  34291161532, 34090050199, 33888478386, 33686443616, 33483943370, 33280980201, 33077551561, 32873649696, 32669271950, 32464420911,
  32259093890, 32053298807, 31847022281, 31640245324, 31432975876, 31225211053, 31017041547, 30808293055, 30599045860, 30389296948,
  30179043262, 29968281705, 29757009135, 29545222367, 29332918171, 29120087370, 28906732547, 28692850331, 28478437301, 28263489987,
  28048004865, 27831972170, 27615394470, 27398268080, 27180589271, 26962354231, 26743552633, 26524187033, 26304253462, 26083747861,
  25862666117, 25641004050, 25418757413, 25195921884, 24972486145, 24748452664, 24523816898, 24298574223, 24072719934, 23846249245,
  23619245056, 23391775739, 23163659951, 22934907298, 22705497496, 22475425038, 22244699705, 22013300403, 21781221332, 21548551602,
  21315190014, 21081130380, 20846366416, 20610891679, 20374699604, 20137783507, 19900153677, 19661785944, 19422673178, 19182808054,
  18942201118, 18700826680, 18458676941, 18215762600, 17972056709, 17727608450, 17482370954, 17236315954, 16989434434, 16741717104,
  16493154455, 16243757586, 15993495571, 15742358116, 15490334666, 15237414327, 14983608395, 14728882840, 14473225790, 14216625040,
  13959102314, 13700628443, 13441138026, 13180671591, 12919202644, 12656694050, 12393171644, 12128575243, 11862940246, 11596192231,
  11328352372, 11059391848, 10789289806, 10518030304, 10245589034, 9971940483, 9697065715, 9420941055, 9143541960, 8864844659,
  8584816793, 8303454272, 8020701708, 7736527211, 7450897157, 7163775740, 6875124688, 6584904136, 6293070436, 5999578060,
  5704377556, 5407427352, 5108655445, 4807999877, 4505393441, 4200762411, 3894025861, 3585095090, 3273871212, 2960248275,
  2644094707, 2325268947, 2003608124, 1678921630, 1350985511, 1019525959, 684207613, 344602845, 0]

private def c171_out : List Nat :=
[0, 283836625, 567077073, 849721328, 1131769375, 1413221198, 1694076782, 1974336111, 2253999170, 2533065943,
  2811536415, 3089410571, 3366688395, 3643369873, 3919454989, 4194943727, 4469836073, 4744132012, 5017831529, 5290934609,
  5563441236, 5835351397, 6106665076, 6377382258, 6647502929, 6917027074, 7185954679, 7454285729, 7722020210, 7989158107,
  8255699406, 8521644093, 8786992154, 9051743574, 9315898339, 9579456435, 9842417849, 10104782566, 10366550573, 10627721855,
  10888296400, 11148274193, 11407655221, 11666439470, 11924626927, 12182217579, 12439211412, 12695608413, 12951408569, 13206611867,
  13461218294, 13715227837, 13968640483, 14221456219, 14473675033, 14725296912, 14976321843, 15226749814, 15476580813, 15725814827,
  15974451844, 16222491851, 16469934837, 16716780789, 16963029696, 17208681545, 17453736325, 17698194024, 17942054631, 18185318133,
  18427984519, 18670053778, 18911525898, 19152400868, 19392678677, 19632359313, 19871442765, 20109929022, 20347818073, 20585109907,
  20821804513, 21057901880, 21293401998, 21528304855, 21762610441, 21996318746, 22229429758, 22461943467, 22693859863, 22925178934,
  23155900671, 23386025063, 23615552099, 23844481769, 24072814063, 24300548971, 24527686481, 24754226584, 24980169269, 25205514526,
  25430262345, 25654412715, 25877965625, 26100921065, 26323279025, 26545039495, 26766202463, 26986767920, 27206735854, 27426106256,
  27644879114, 27863054418, 28080632157, 28297612321, 28513994898, 28729779878, 28944967251, 29159557005, 29373549129, 29586943613,
  29799740446, 30011939616, 30223541113, 30434544926, 30644951043, 30854759454, 31063970148, 31272583113, 31480598339, 31688015814,
  31894835528, 32101057469, 32306681626, 32511707988, 32716136544, 32919967283, 33123200194, 33325835266, 33527872488, 33729311849,
  33930153338, 34130396944, 34330042656, 34529090463, 34727540355, 34925392320, 35122646348, 35319302428, 35515360550, 35710820703,
  35905682877, 36099947061, 36293613245, 36486681418, 36679151571, 36871023693, 37062297775, 37252973806, 37443051777, 37632531678,
  37821413499, 38009697231, 38197382864, 38384470390, 38570959799, 38756851082, 38942144230, 39126839234, 39310936086, 39494434778,
  39677335301, 39859637646, 40041341806, 40222447773, 40402955539, 40582865097, 40762176439, 40940889558, 41119004446, 41296521097,
  41473439504, 41649759661, 41825481561, 42000605198, 42175130565, 42349057657, 42522386468, 42695116993, 42867249226, 43038783162,
  43209718796, 43380056124, 43549795141, 43718935842, 43887478223, 44055422280, 44222768010, 44389515409, 44555664473, 44721215199,
  44886167584, 45050521625, 45214277320, 45377434665, 45539993659, 45701954300, 45863316585, 46024080513, 46184246082, 46343813291,
  46502782139, 46661152624, 46818924746, 46976098503, 47132673896, 47288650923, 47444029585, 47598809881, 47752991811, 47906575376,
  48059560575, 48211947409, 48363735879, 48514925985, 48665517727, 48815511107, 48964906125, 49113702782, 49261901079, 49409501017,
  49556502598, 49702905822, 49848710691, 49993917206, 50138525368, 50282535178, 50425946637, 50568759747, 50710974508, 50852590922,
  50993608989, 51134028711, 51273850088, 51413073121, 51551697810, 51689724156, 51827152159, 51963981820, 52100213138, 52235846112,
  52370880742, 52505317028, 52639154968, 52772394560, 52905035803, 53037078694, 53168523231, 53299369411, 53429617231, 53559266686,
  53688317773, 53816770486, 53944624820, 54071880769, 54198538326, 54324597483, 54450058233, 54574920566, 54699184473, 54822849943,
  54945916965, 55068385527, 55190255616, 55311527220, 55432200324, 55552274915, 55671750979, 55790628501, 55908907466, 56026587859,
  56143669664, 56260152866, 56376037449, 56491323398, 56606010697, 56720099330, 56833589282, 56946480536, 57058773078, 57170466892,
  57281561963, 57392058276, 57501955816, 57611254569, 57719954521, 57828055658, 57935557967, 58042461434, 58148766047, 58254471794,
  58359578663, 58464086643, 58567995723, 58671305893, 58774017143, 58876129464, 58977642848, 59078557286, 59178872771, 59278589297,
  59377706857, 59476225446, 59574145059, 59671465692, 59768187342, 59864310006, 59959833681, 60054758367, 60149084063, 60242810769,
  60335938486, 60428467216, 60520396960, 60611727723, 60702459507, 60792592318, 60882126161, 60971061042, 61059396967, 61147133945,
  61234271983, 61320811091, 61406751279, 61492092557, 61576834937, 61660978430, 61744523050, 61827468810, 61909815724, 61991563806,
  62072713073, 62153263541, 62233215226, 62312568146, 62391322320, 62469477766, 62547034504, 62623992554, 62700351936, 62776112672,
  62851274783, 62925838292, 62999803222, 63073169596, 63145937438, 63218106773, 63289677626, 63360650022, 63431023987, 63500799548,
  63569976731, 63638555563, 63706536071, 63773918283, 63840702227, 63906887931, 63972475423, 64037464732, 64101855886, 64165648914,
  64228843845, 64291440708, 64353439531, 64414840344, 64475643175, 64535848052, 64595455004, 64654464059, 64712875244, 64770688588,
  64827904117, 64884521859, 64940541840, 64995964086, 65050788622, 65105015473, 65158644664, 65211676217, 65264110156, 65315946502,
  65367185277, 65417826500, 65467870191, 65517316368, 65566165048, 65614416246, 65662069977, 65709126254, 65755585089, 65801446493,
  65846710474, 65891377039, 65935446193, 65978917941, 66021792284, 66064069222, 66105748752, 66146830870, 66187315570, 66227202842,
  66266492675, 66305185055, 66343279965, 66380777386, 66417677295, 66453979667, 66489684474, 66524791683, 66559301259, 66593213163,
  66626527353, 66659243782, 66691362399, 66722883149, 66753805973, 66784130807, 66813857582, 66842986224, 66871516654, 66899448787,
  66926782532, 66953517791, 66979654462, 67005192434, 67030131590, 67054471804, 67078212942, 67101354862, 67123897413, 67145840451,
  67167183843, 67187927463, 67208071197, 67227614942, 67246558604, 67264902095, 67282645336, 67299788256, 67316330791, 67332272885,
  67347614488, 67362355558, 67376496060, 67390035965, 67402975251, 67415313902, 67427051910, 67438189271, 67448725988, 67458662070,
  67467997531, 67476732392, 67484866677, 67492400418, 67499333650, 67505666416, 67511398763, 67516530742, 67521062410, 67524993827,
  67528325058, 67531056172, 67533187243, 67534718347, 67535649564, 67535980980, 67535712682, 67534844761, 67533377312, 67531310432,
  67528644222, 67525378786, 67521514231, 67517050666, 67511988202, 67506326953, 67500067038, 67493208575, 67485751684, 67477696488,
  67469043110, 67459791676, 67449942313, 67439495149, 67428450314, 67416807938, 67404568154, 67391731093, 67378296889, 67364265676,
  67349637588, 67334412759, 67318591324, 67302173417, 67285159173, 67267548727, 67249342212, 67230539762, 67211141509, 67191147586,
  67170558123, 67149373251, 67127593099, 67105217794, 67082247463, 67058682230, 67034522218, 67009767547, 66984418337, 66958474705,
  66931936768, 66904804646, 66877078457, 66848758316, 66819844334, 66790336618, 66760235272, 66729540396, 66698252087, 66666370439,
  66633895543, 66600827485, 66567166346, 66532912202, 66498065125, 66462625179, 66426592426, 66389966921, 66352748713, 66314937845,
  66276534355, 66237538274, 66197949627, 66157768432, 66116994701, 66075628439, 66033669646, 65991118314, 65947974427, 65904237960,
  65859908880, 65814987147, 65769472711, 65723365514, 65676665488, 65629372555, 65581486629, 65533007613, 65483935400, 65434269871,
  65384010899, 65333158346, 65281712060, 65229671878, 65177037626, 65123809116, 65069986147, 65015568505, 64960555964, 64904948281,
  64848745200, 64791946450, 64734551745, 64676560782, 64617973242, 64558788789, 64499007069, 64438627710, 64377650322, 64316074494,
  64253899796, 64191125778, 64127751967, 64063777868, 63999202963, 63934026709, 63868248538, 63801867855, 63734884038, 63667296436,
  63599104367, 63530307119, 63460903946, 63390894067, 63320276665, 63249050883, 63177215823, 63104770543, 63031714055, 62958045322,
  62883763252, 62808866696, 62733354443, 62657225213, 62580477651, 62503110319, 62425121684, 62346510106, 62267273815, 62187414207,
  62106932659, 62025830530, 61944109520, 61861771481, 61778817700, 61695249446, 61611067945, 61526274431, 61440870119, 61354856206,
  61268233872, 61181004251, 61093168487, 61004727704, 60915683009, 60826035491, 60735786193, 60644936114, 60553486289, 60461437787,
  60368791552, 60275548481, 60181709563, 60087275741, 59992247967, 59896627315, 59800414643, 59703610762, 59606216493, 59508232696,
  59409660155, 59310499634, 59210751878, 59110417614, 59009497550, 58907992405, 58805902878, 58703229619, 58599973259, 58496134440,
  58391713784, 58286711957, 58181129542, 58074967008, 57968224868, 57860903614, 57753004266, 57644526818, 57535471736, 57425839463,
  57315630422, 57204845017, 57093483629, 56981546620, 56869034331, 56755947045, 56642285061, 56528048656, 56413238085, 56297853581,
  56181895355, 56065363560, 55948258363, 55830579909, 55712328319, 55593503692, 55474106067, 55354135496, 55233592007, 55112475607,
  54990786276, 54868523971, 54745688624, 54622280142, 54498298368, 54373743158, 54248614343, 54122911729, 53996635095, 53869784192,
  53742359259, 53614360933, 53485788787, 53356642452, 53226921443, 53096625245, 52965753404, 52834305345, 52702280463, 52569678676,
  52436499312, 52302741667, 52168405004, 52033488552, 51897991507, 51761913030, 51625252347, 51488008548, 51350180686, 51211767777,
  51072768904, 50933183005, 50793008979, 50652245795, 50510892268, 50368947510, 50226410363, 50083279510, 49939553590, 49795231195,
  49650310870, 49504791233, 49358670729, 49211947753, 49064620646, 48916687697, 48768147270, 48618997539, 48469236620, 48318862568,
  48167873578, 48016267683, 47864042546, 47711196081, 47557726059, 47403630046, 47248905775, 47093550639, 46937562253, 46780937812,
  46623674650, 46465769949, 46307220785, 46148024158, 45988176944, 45827675887, 45666517639, 45504698735, 45342215585, 45179064482,
  45015241551, 44850742916, 44685564400, 44519701663, 44353150194, 44185905299, 44017962089, 43849315468, 43679960117, 43509890480,
  43339100746, 43167584893, 42995336515, 42822348879, 42648614900, 42474127103, 42298877584, 42122857965, 41946059340, 41768472234,
  41590086460, 41410891061, 41230874193, 41050022966, 40868323255, 40685759418, 40502313941, 40317966914, 40132694380, 39947035777,
  39760989373, 39574553428, 39387787781, 39200719677, 39013254696, 38825391035, 38637122605, 38448451832, 38259376856, 38069895796,
  37880006753, 37689703418, 37498988243, 37307859268, 37116314510, 36924351968, 36731965097, 36539147266, 36345905519, 36152246982,
  35958151043, 35763610844, 35568642933, 35373240417, 35177405836, 34981160880, 34784469773, 34587325371, 34389730166, 34191691585,
  33993197423, 33794245250, 33594832598, 33394956989, 33194615903, 32993811894, 32792542414, 32590799709, 32388581123, 32185889244,
  31982721383, 31779085461, 31574968095, 31370350299, 31165240011, 30959634348, 30753624002, 30547034670, 30339946636, 30132356884,
  29924262358, 29715659961, 29506546551, 29296918943, 29086773908, 28876102267, 28664906604, 28453183548, 28240929679, 28028141525,
  27814815563, 27600942028, 27386523488, 27171556258, 26956036609, 26739960729, 26523318291, 26306111851, 26088337441, 25869991000,
  25651068416, 25431565509, 25211478032, 24990801664, 24769525085, 24547650764, 24325174158, 24102090644, 23878395516, 23654083987,
  23429238958, 23203928802, 22977972174, 22751378682, 22524128040, 22296214742, 22067648569, 21838408427, 21608488516, 21377977946,
  21146775518, 20914875044, 20682270241, 20448954664, 20214921750, 19980164813, 19744694144, 19508485571, 19271531965, 19033826001,
  18795378225, 18556162948, 18316172370, 18075417189, 17833870458, 17591581360, 17348503024, 17104607185, 16859884825, 16614326655,
  16367923167, 16120685458, 15872582603, 15623604308, 15373740019, 15122978840, 14871332068, 14618765673, 14365267783, 14110826193,
  13855462627, 13599147916, 13341816659, 13083509384, 12824199598, 12563850164, 12302486919, 12040049678, 11776573841, 11511984986,
  11246304287, 10979502924, 10711560042, 10442459700, 10172177590, 9900688199, 9627972591, 9354007091, 9078767156, 8802229016,
  8524360310, 8245156949, 7964563545, 7682548208, 7399077314, 7114115057, 6827623165, 6539561773, 6249887233, 5958554017,
  5665512673, 5370721629, 5074108882, 4775612474, 4475165199, 4172693329, 3868115940, 3561344329, 3252279611, 2940815834,
  2626821427, 2310154827, 1990653164, 1668125830, 1342348871, 1013048479, 679889293, 342443685, 0]

private def c172_out : List Nat :=
[0, 283392045, 566189404, 848392056, 1129999981, 1411013158, 1691431567, 1971255188, 2250484001, 2529117986,
  2807157124, 3084601394, 3361450777, 3637705252, 3913364801, 4188429404, 4462899041, 4736773693, 5010053341, 5282737966,
  5554827548, 5826322069, 6097221510, 6367525851, 6637235074, 6906349161, 7174868093, 7442791851, 7710120417, 7976853773,
  8242991900, 8508534780, 8773482396, 9037834729, 9301591761, 9564753475, 9827319853, 10089290878, 10350666532, 10611446797,
  10871631656, 11131221093, 11390215090, 11648613630, 11906416696, 12163624271, 12420236338, 12676252881, 12931673884, 13186499330,
  13440729203, 13694363486, 13947402163, 14199845219, 14451692637, 14702944401, 14953600496, 15203660906, 15453125616, 15701994610,
  15950267873, 16197945389, 16445027144, 16691513122, 16937403308, 17182697688, 17427396246, 17671498968, 17915005840, 18157916847,
  18400231974, 18641951207, 18883074532, 19123601935, 19363533401, 19602868917, 19841608469, 20079752043, 20317299625, 20554251201,
  20790606758, 21026366282, 21261529760, 21496097179, 21730068525, 21963443785, 22196222946, 22428405994, 22659992917, 22890983701,
  23121378333, 23351176801, 23580379091, 23808985191, 24036995088, 24264408769, 24491226221, 24717447432, 24943072388, 25168101077,
  25392533487, 25616369604, 25839609416, 26062252910, 26284300073, 26505750892, 26726605355, 26946863449, 27166525161, 27385590478,
  27604059387, 27821931876, 28039207931, 28255887540, 28471970690, 28687457368, 28902347561, 29116641256, 29330338440, 29543439100,
  29755943223, 29967850796, 30179161806, 30389876240, 30599994085, 30809515328, 31018439957, 31226767958, 31434499317, 31641634022,
  31848172060, 32054113418, 32259458084, 32464206044, 32668357285, 32871911794, 33074869558, 33277230565, 33478994802, 33680162256,
  33880732914, 34080706764, 34280083793, 34478863988, 34677047337, 34874633827, 35071623446, 35268016182, 35463812023, 35659010956,
  35853612969, 36047618050, 36241026188, 36433837370, 36626051585, 36817668821, 37008689066, 37199112310, 37388938540, 37578167746,
  37766799917, 37954835041, 38142273108, 38329114107, 38515358027, 38701004859, 38886054591, 39070507214, 39254362717, 39437621091,
  39620282326, 39802346413, 39983813342, 40164683103, 40344955688, 40524631088, 40703709294, 40882190298, 41060074091, 41237360665,
  41414050012, 41590142124, 41765636993, 41940534612, 42114834973, 42288538070, 42461643895, 42634152442, 42806063704, 42977377675,
  43148094349, 43318213719, 43487735780, 43656660527, 43824987954, 43992718056, 44159850827, 44326386263, 44492324360, 44657665113,
  44822408518, 44986554570, 45150103266, 45313054603, 45475408577, 45637165184, 45798324422, 45958886287, 46118850777, 46278217889,
  46436987621, 46595159971, 46752734937, 46909712517, 47066092709, 47221875511, 47377060922, 47531648941, 47685639566, 47839032797,
  47991828632, 48144027071, 48295628113, 48446631758, 48597038005, 48746846854, 48896058304, 49044672355, 49192689007, 49340108260,
  49486930113, 49633154567, 49778781621, 49923811276, 50068243531, 50212078387, 50355315843, 50497955900, 50639998557, 50781443813,
  50922291669, 51062542124, 51202195178, 51341250830, 51479709079, 51617569924, 51754833364, 51891499398, 52027568025, 52163039242,
  52297913047, 52432189439, 52565868414, 52698949970, 52831434103, 52963320809, 53094610085, 53225301926, 53355396326, 53484893281,
  53613792784, 53742094829, 53869799408, 53996906514, 54123416138, 54249328271, 54374642902, 54499360021, 54623479617, 54747001676,
  54869926186, 54992253134, 55113982505, 55235114285, 55355648458, 55475585010, 55594923924, 55713665185, 55831808776, 55949354681,
  56066302884, 56182653368, 56298406116, 56413561111, 56528118337, 56642077776, 56755439413, 56868203230, 56980369212, 57091937342,
  57202907604, 57313279982, 57423054461, 57532231026, 57640809662, 57748790354, 57856173089, 57962957852, 58069144631, 58174733413,
  58279724185, 58384116935, 58487911652, 58591108326, 58693706946, 58795707503, 58897109987, 58997914390, 59098120704, 59197728922,
  59296739037, 59395151044, 59492964937, 59590180712, 59686798365, 59782817892, 59878239291, 59973062561, 60067287700, 60160914708,
  60253943586, 60346374334, 60438206955, 60529441451, 60620077826, 60710116084, 60799556229, 60888398268, 60976642206, 61064288051,
  61151335811, 61237785494, 61323637110, 61408890668, 61493546180, 61577603657, 61661063111, 61743924555, 61826188003, 61907853469,
  61988920968, 62069390515, 62149262127, 62228535821, 62307211614, 62385289524, 62462769571, 62539651773, 62615936150, 62691622723,
  62766711513, 62841202542, 62915095831, 62988391404, 63061089283, 63133189492, 63204692055, 63275596997, 63345904343, 63415614117,
  63484726346, 63553241055, 63621158271, 63688478020, 63755200329, 63821325225, 63886852735, 63951782886, 64016115706, 64079851221,
  64142989460, 64205530449, 64267474216, 64328820789, 64389570194, 64449722458, 64509277608, 64568235671, 64626596673, 64684360639,
  64741527595, 64798097567, 64854070578, 64909446653, 64964225815, 65018408087, 65071993491, 65124982049, 65177373781, 65229168706,
  65280366843, 65330968211, 65380972825, 65430380702, 65479191856, 65527406300, 65575024045, 65622045103, 65668469482, 65714297190,
  65759528232, 65804162613, 65848200335, 65891641398, 65934485801, 65976733541, 66018384612, 66059439006, 66099896712, 66139757718,
  66179022009, 66217689567, 66255760371, 66293234398, 66330111621, 66366392010, 66402075532, 66437162151, 66471651827, 66505544516,
  66538840171, 66571538739, 66603640165, 66635144389, 66666051345, 66696360964, 66726073171, 66755187885, 66783705021, 66811624487,
  66838946186, 66865670013, 66891795857, 66917323600, 66942253116, 66966584270, 66990316920, 67013450914, 67035986108, 67057922367,
  67079259566, 67099997589, 67120136333, 67139675701, 67158615606, 67176955968, 67194696715, 67211837781, 67228379109, 67244320648,
  67259662355, 67274404193, 67288546132, 67302088149, 67315030227, 67327372355, 67339114528, 67350256748, 67360799021, 67370741361,
  67380083786, 67388826320, 67396968991, 67404511834, 67411454889, 67417798202, 67423541822, 67428685803, 67433230204, 67437175087,
  67440520520, 67443266574, 67445413324, 67446960849, 67447909230, 67448258554, 67448008909, 67447160388, 67445713086, 67443667102,
  67441022537, 67437779496, 67433938086, 67429498416, 67424460597, 67418824746, 67412590979, 67405759414, 67398330170, 67390303369,
  67381679134, 67372457590, 67362638863, 67352223081, 67341210371, 67329600863, 67317394687, 67304591974, 67291192855, 67277197463,
  67262605929, 67247418385, 67231634964, 67215255797, 67198281017, 67180710756, 67162545144, 67143784312, 67124428389, 67104477505,
  67083931787, 67062791362, 67041056355, 67018726890, 66995803089, 66972285073, 66948172961, 66923466869, 66898166912, 66872273205,
  66845785866, 66818705011, 66791030752, 66762763198, 66733902454, 66704448622, 66674401801, 66643762084, 66612529564, 66580704330,
  66548286466, 66515276051, 66481673159, 66447477859, 66412690215, 66377310286, 66341338125, 66304773779, 66267617291, 66229868696,
  66191528023, 66152595296, 66113070531, 66072953739, 66032244924, 65990944084, 65949051209, 65906566281, 65863489275, 65819820156,
  65775558883, 65730705405, 65685259663, 65639221587, 65592591099, 65545368112, 65497552527, 65449144237, 65400143123, 65350549056,
  65300361897, 65249581494, 65198207683, 65146240290, 65093679126, 65040523990, 64986774668, 64932430933, 64877492543, 64821959241,
  64765830757, 64709106804, 64651787079, 64593871264, 64535359023, 64476250003, 64416543833, 64356240122, 64295338461, 64233838421,
  64171739552, 64109041382, 64045743419, 63981845144, 63917346017, 63852245471, 63786542913, 63720237722, 63653329250, 63585816817,
  63517699713, 63448977194, 63379648483, 63309712764, 63239169185, 63168016850, 63096254822, 63023882116, 62950897698, 62877300481,
  62803089322, 62728263013, 62652820280, 62576759774, 62500080063, 62422779620, 62344856814, 62266309881, 62187140206, 62107349155,
  62026938075, 61945908655, 61864262731, 61782001580, 61699126461, 61615638590, 61531539190, 61446829467, 61361510608, 61275583783,
  61189050118, 61101910747, 61014166785, 60925819330, 60836869462, 60747318216, 60657166583, 60566415588, 60475066294, 60383119636,
  60290576503, 60197437878, 60103704695, 60009377899, 59914458556, 59818947517, 59722845586, 59626153578, 59528872345, 59431002665,
  59332545296, 59233500978, 59133870432, 59033654359, 58932853473, 58831468467, 58729499986, 58626948655, 58523815112, 58420099974,
  58315803901, 58210927472, 58105471151, 57999435447, 57892820848, 57785628366, 57677857996, 57569510197, 57460585410, 57351084055,
  57241006531, 57130353217, 57019124471, 56907320631, 56794941978, 56681988807, 56568461393, 56454359988, 56339684823, 56224436106,
  56108613989, 55992218637, 55875250193, 55757708777, 55639594486, 55520907357, 55401647441, 55281814767, 55161409338, 55040431135,
  54918880114, 54796756207, 54674059320, 54550789295, 54426945990, 54302529235, 54177538836, 54051974572, 53925836196, 53799123945,
  53671838450, 53543979286, 53415546085, 53286538364, 53156955610, 53026797371, 52896063075, 52764752118, 52632864419, 52500399309,
  52367356087, 52233734018, 52099532336, 51964750240, 51829386894, 51693441529, 51556913239, 51419801080, 51282104074, 51143821307,
  51004951724, 50865494228, 50725447792, 50584811238, 50443583681, 50301763968, 50159350789, 50016342789, 49872738567, 49728536675,
  49583735738, 49438334208, 49292330488, 49145722927, 48998509822, 48850689544, 48702260277, 48553220146, 48403567216, 48253299689,
  48102415609, 47950912650, 47798788736, 47646041648, 47492668965, 47338668430, 47184037449, 47028773649, 46872874238, 46716336564,
  46559157822, 46401335102, 46242865419, 46083745664, 45923972597, 45763542888, 45602453087, 45440699622, 45278278805, 45115186779,
  44951419687, 44786973372, 44621843516, 44456025631, 44289515046, 44122306896, 43954396110, 43785777396, 43616445225, 43446393815,
  43275617174, 43104108928, 42931862379, 42758870477, 42585125784, 42410620436, 42235346098, 42059293909, 41882454443, 41704817565,
  41526372375, 41347107089, 41167008884, 40986063709, 40804256004, 40621568349, 40437980938, 40253469944, 40068574585, 39883293157,
  39697623928, 39511565158, 39325176686, 39138485758, 38951397953, 38763911467, 38576020213, 38387726615, 38199028814, 38009924929,
  37820413061, 37630486902, 37440148903, 37249397103, 37058229521, 36866644154, 36674634458, 36482193803, 36289329231, 36096047869,
  35902329106, 35708166083, 35513575347, 35318550007, 35123092602, 34927224821, 34730910889, 34534143662, 34336925632, 34139264226,
  33941147239, 33742572241, 33543536764, 33344038330, 33144074419, 32943647586, 32742755281, 32541389751, 32339548340, 32137233636,
  31934442950, 31731184203, 31527444012, 31323203391, 31118470278, 30913241790, 30707608619, 30501396463, 30294685604, 30087473027,
  29879755677, 29671530455, 29462794220, 29253543787, 29043775927, 28833481461, 28622662974, 28411317094, 28199440400, 27987029421,
  27774080635, 27560584275, 27346542911, 27131952857, 26916810383, 26701111678, 26484846416, 26268017151, 26050619916, 25832650650,
  25614105241, 25394979510, 25175269208, 24954970015, 24734070612, 24512573467, 24290474037, 24067767698, 23844449745, 23620515391,
  23396047537, 23171114556, 22945535103, 22719318786, 22492445319, 22264909196, 22036720198, 21807857231, 21578314495, 21348181100,
  21117355847, 20885832548, 20653604920, 20420666518, 20187010779, 19952631018, 19717537524, 19481706127, 19245129696, 19007800907,
  18769730306, 18530892204, 18291278801, 18050900796, 17809731240, 17567819317, 17325118157, 17081599493, 16837254308, 16592073313,
  16346047000, 16099186466, 15851460787, 15602859668, 15353372554, 15102988551, 14851718954, 14599529735, 14346409021, 14092344606,
  13837358215, 13581420679, 13324466597, 13066536497, 12807603886, 12547631627, 12286645557, 12024585492, 11761486831, 11497275152,
  11231971629, 10965547441, 10697981734, 10429258567, 10159353632, 9888241416, 9615902983, 9342314658, 9067451899, 8791290934,
  8513799403, 8234973217, 7954756988, 7673118827, 7390025108, 7105440027, 6819325310, 6531641093, 6242343728, 5951387687,
  5658723519, 5364309651, 5068074079, 4769954847, 4469884747, 4167790053, 3863589839, 3557195404, 3248507861, 2937421259,
  2623804027, 2307514602, 1988390114, 1666239955, 1340840171, 1011916954, 679134943, 342066510, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 948 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 818 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117558861 118470170 1000000 tailC_130_1024 818 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 739096538132 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    739096538132 * 911309 ^ 300 ≤ 1 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 948, (runPrimalTours 948 130 1024 300 (gsInitList180 948)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 948) (b := 130) (epsP := 1024) (s_sub_b := 818) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117558861) (bp := 118470170) (p := 911309) (q := 1000000)
    (D := 1000000000) (A := 739096538132) (B := 1) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 948 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 778) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 948 170 44000 4 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 778) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 948 170 44000 18 u130 = c170_out := by
  have ha0 : runPrimalTours 948 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 948 170 44000 18 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 948 170 44000 t u130) (show (18 : Nat) = 14 + 4 from rfl)).trans
      ((runPrimalTours_add 948 170 44000 14 4 u130).trans
        ((congrArg (runPrimalTours 948 170 44000 4) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 948 171 44000 7 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 777) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_all : runPrimalTours 948 172 44000 1 c171_out = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 776) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 948 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 948 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) = 282164851 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 948 W14_D_FIN W14_EPS_172 (runCone 948 w14OuterCone c172_out) = 282164851 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 282164851 D24 (44880672 * 44880672) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 948 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 948 948 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 948 948 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 948, (gsSchedUQ24_180 948 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 948 w14OuterStages = (runPrimalTours 948 172 W14_EPS_172 1 (runPrimalTours 948 171 W14_EPS_172 7 (runPrimalTours 948 170 W14_EPS_172 18 (runPrimalTours 948 130 W14_EPS_PRE 300 (gsInitList180 948))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 948 w14OuterStages = (runPrimalTours 948 172 44000 1 (runPrimalTours 948 171 44000 7 (runPrimalTours 948 170 44000 18 (runPrimalTours 948 130 1024 300 (gsInitList180 948))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 948, (runPrimalTours 948 170 44000 18 (runPrimalTours 948 130 1024 300 (gsInitList180 948))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 18 h_stage0_le r hr
  have h2 : ∀ r ≤ 948, (runPrimalTours 948 171 44000 7 (runPrimalTours 948 170 44000 18 (runPrimalTours 948 130 1024 300 (gsInitList180 948)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 948 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 948) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 948) (le_refl 948)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 948) (le_refl 948)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 282164851 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 948 W14_D_FIN W14_EPS_172
            (runCone 948 w14OuterCone (gsSchedUQ24_180 948 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 948 W14_D_FIN W14_EPS_172 (runCone 948 w14OuterCone c172_out) := hmono_n
      _ = 282164851 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((282164851 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((44880672 * 44880672 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
