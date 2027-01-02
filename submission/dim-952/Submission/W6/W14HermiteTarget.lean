import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 952` Hermite Multiplier (`gamma = 46531911 / 10000 = 4653.191100`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 170x19 -> 171x8` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `283376998` (`gamma_exact = 4653.117256 <= 4653.191100`).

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
def W14_GAMMA_NUM : Nat := 46531911
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 170 19 W14_EPS_172
  , .primal 171 8 W14_EPS_172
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
[0, 2402119488, 4799187200, 7191203136, 9578167296, 11960079680, 14336940288, 16708749120, 19075506176, 21437211456,
  23793864960, 26145466688, 28492016640, 30833514816, 33169961216, 35501355840, 37827698688, 40148989760, 42465229056, 44776416576,
  47082552320, 49383636288, 51679668480, 53970648896, 56256577536, 58537454400, 60813279488, 63084052800, 65349774336, 67610444096,
  69866062080, 72116628288, 74362142720, 76602605376, 78838016256, 81068375360, 83293682688, 85513938240, 87729142016, 89939294016,
  92144394240, 94344442688, 96539439360, 98729384256, 100914277376, 103094118720, 105268908288, 107438646080, 109603332096, 111762966336,
  113917548800, 116067079488, 118211558400, 120350985536, 122485360896, 124614684480, 126738956288, 128858176320, 130972344576, 133081461056,
  135185525760, 137284538688, 139378499840, 141467409216, 143551266816, 145630072640, 147703826688, 149772528960, 151836179456, 153894778176,
  155948325120, 157996820288, 160040263680, 162078655296, 164111995136, 166140283200, 168163519488, 170181704000, 172194836736, 174202917696,
  176205946880, 178203924288, 180196849920, 182184723776, 184167545856, 186145316160, 188118034688, 190085701440, 192048316416, 194005879616,
  195958391040, 197905850688, 199848258560, 201785614656, 203717918976, 205645171520, 207567372288, 209484521280, 211396618496, 213303663936,
  215205657600, 217102599488, 218994489600, 220881327936, 222763114496, 224639849280, 226511532288, 228378163520, 230239742976, 232096270656,
  233947746560, 235794170688, 237635543040, 239471863616, 241303132416, 243129349440, 244950514688, 246766628160, 248577689856, 250383699776,
  252184657920, 253980564288, 255771418880, 257557221696, 259337972736, 261113672000, 262884319488, 264649915200, 266410459136, 268165951296,
  269916391680, 271661780288, 273402117120, 275137402176, 276867635456, 278592816960, 280312946688, 282028024640, 283738050816, 285443025216,
  287142947840, 288837818688, 290527637760, 292212405056, 293892120576, 295566784320, 297236396288, 298900956480, 300560464896, 302214921536,
  303864326400, 305508679488, 307147980800, 308782230336, 310411428096, 312035574080, 313654668288, 315268710720, 316877701376, 318481640256,
  320080527360, 321674362688, 323263146240, 324846878016, 326425558016, 327999186240, 329567762688, 331131287360, 332689760256, 334243181376,
  335791550720, 337334868288, 338873134080, 340406348096, 341934510336, 343457620800, 344975679488, 346488686400, 347996641536, 349499544896,
  350997396480, 352490196288, 353977944320, 355460640576, 356938285056, 358410877760, 359878418688, 361340907840, 362798345216, 364250730816,
  365698064640, 367140346688, 368577576960, 370009755456, 371436882176, 372858957120, 374275980288, 375687951680, 377094871296, 378496739136,
  379893555200, 381285319488, 382672032000, 384053692736, 385430301696, 386801858880, 388168364288, 389529817920, 390886219776, 392237569856,
  393583868160, 394925114688, 396261309440, 397592452416, 398918543616, 400239583040, 401555570688, 402866506560, 404172390656, 405473222976,
  406769003520, 408059732288, 409345409280, 410626034496, 411901607936, 413172129600, 414437599488, 415698017600, 416953383936, 418203698496,
  419448961280, 420689172288, 421924331520, 423154438976, 424379494656, 425599498560, 426814450688, 428024351040, 429229199616, 430428996416,
  431623741440, 432813434688, 433998076160, 435177665856, 436352203776, 437521689920, 438686124288, 439845506880, 440999837696, 442149116736,
  443293344000, 444432519488, 445566643200, 446695715136, 447819735296, 448938703680, 450052620288, 451161485120, 452265298176, 453364059456,
  454457768960, 455546426688, 456630032640, 457708586816, 458782089216, 459850539840, 460913938688, 461972285760, 463025581056, 464073824576,
  465117016320, 466155156288, 467188244480, 468216280896, 469239265536, 470257198400, 471270079488, 472277908800, 473280686336, 474278412096,
  475271086080, 476258708288, 477241278720, 478218797376, 479191264256, 480158679360, 481121042688, 482078354240, 483030614016, 483977822016,
  484919978240, 485857082688, 486789135360, 487716136256, 488638085376, 489554982720, 490466828288, 491373622080, 492275364096, 493172054336,
  494063692800, 494950279488, 495831814400, 496708297536, 497579728896, 498446108480, 499307436288, 500163712320, 501014936576, 501861109056,
  502702229760, 503538298688, 504369315840, 505195281216, 506016194816, 506832056640, 507642866688, 508448624960, 509249331456, 510044986176,
  510835589120, 511621140288, 512401639680, 513177087296, 513947483136, 514712827200, 515473119488, 516228360000, 516978548736, 517723685696,
  518463770880, 519198804288, 519928785920, 520653715776, 521373593856, 522088420160, 522798194688, 523502917440, 524202588416, 524897207616,
  525586775040, 526271290688, 526950754560, 527625166656, 528294526976, 528958835520, 529618092288, 530272297280, 530921450496, 531565551936,
  532204601600, 532838599488, 533467545600, 534091439936, 534710282496, 535324073280, 535932812288, 536536499520, 537135134976, 537728718656,
  538317250560, 538900730688, 539479159040, 540052535616, 540620860416, 541184133440, 541742354688, 542295524160, 542843641856, 543386707776,
  543924721920, 544457684288, 544985594880, 545508453696, 546026260736, 546539016000, 547046719488, 547549371200, 548046971136, 548539519296,
  549027015680, 549509460288, 549986853120, 550459194176, 550926483456, 551388720960, 551845906688, 552298040640, 552745122816, 553187153216,
  553624131840, 554056058688, 554482933760, 554904757056, 555321528576, 555733248320, 556139916288, 556541532480, 556938096896, 557329609536,
  557716070400, 558097479488, 558473836800, 558845142336, 559211396096, 559572598080, 559928748288, 560279846720, 560625893376, 560966888256,
  561302831360, 561633722688, 561959562240, 562280350016, 562596086016, 562906770240, 563212402688, 563512983360, 563808512256, 564098989376,
  564384414720, 564664788288, 564940110080, 565210380096, 565475598336, 565735764800, 565990879488, 566240942400, 566485953536, 566725912896,
  566960820480, 567190676288, 567415480320, 567635232576, 567849933056, 568059581760, 568264178688, 568463723840, 568658217216, 568847658816,
  569032048640, 569211386688, 569385672960, 569554907456, 569719090176, 569878221120, 570032300288, 570181327680, 570325303296, 570464227136,
  570598099200, 570726919488, 570850688000, 570969404736, 571083069696, 571191682880, 571295244288, 571393753920, 571487211776, 571575617856,
  571658972160, 571737274688, 571810525440, 571878724416, 571941871616, 571999967040, 572053010688, 572101002560, 572143942656, 572181830976,
  572214667520, 572242452288, 572265185280, 572282866496, 572295495936, 572303073600, 572305599488, 572303073600, 572295495936, 572282866496,
  572265185280, 572242452288, 572214667520, 572181830976, 572143942656, 572101002560, 572053010688, 571999967040, 571941871616, 571878724416,
  571810525440, 571737274688, 571658972160, 571575617856, 571487211776, 571393753920, 571295244288, 571191682880, 571083069696, 570969404736,
  570850688000, 570726919488, 570598099200, 570464227136, 570325303296, 570181327680, 570032300288, 569878221120, 569719090176, 569554907456,
  569385672960, 569211386688, 569032048640, 568847658816, 568658217216, 568463723840, 568264178688, 568059581760, 567849933056, 567635232576,
  567415480320, 567190676288, 566960820480, 566725912896, 566485953536, 566240942400, 565990879488, 565735764800, 565475598336, 565210380096,
  564940110080, 564664788288, 564384414720, 564098989376, 563808512256, 563512983360, 563212402688, 562906770240, 562596086016, 562280350016,
  561959562240, 561633722688, 561302831360, 560966888256, 560625893376, 560279846720, 559928748288, 559572598080, 559211396096, 558845142336,
  558473836800, 558097479488, 557716070400, 557329609536, 556938096896, 556541532480, 556139916288, 555733248320, 555321528576, 554904757056,
  554482933760, 554056058688, 553624131840, 553187153216, 552745122816, 552298040640, 551845906688, 551388720960, 550926483456, 550459194176,
  549986853120, 549509460288, 549027015680, 548539519296, 548046971136, 547549371200, 547046719488, 546539016000, 546026260736, 545508453696,
  544985594880, 544457684288, 543924721920, 543386707776, 542843641856, 542295524160, 541742354688, 541184133440, 540620860416, 540052535616,
  539479159040, 538900730688, 538317250560, 537728718656, 537135134976, 536536499520, 535932812288, 535324073280, 534710282496, 534091439936,
  533467545600, 532838599488, 532204601600, 531565551936, 530921450496, 530272297280, 529618092288, 528958835520, 528294526976, 527625166656,
  526950754560, 526271290688, 525586775040, 524897207616, 524202588416, 523502917440, 522798194688, 522088420160, 521373593856, 520653715776,
  519928785920, 519198804288, 518463770880, 517723685696, 516978548736, 516228360000, 515473119488, 514712827200, 513947483136, 513177087296,
  512401639680, 511621140288, 510835589120, 510044986176, 509249331456, 508448624960, 507642866688, 506832056640, 506016194816, 505195281216,
  504369315840, 503538298688, 502702229760, 501861109056, 501014936576, 500163712320, 499307436288, 498446108480, 497579728896, 496708297536,
  495831814400, 494950279488, 494063692800, 493172054336, 492275364096, 491373622080, 490466828288, 489554982720, 488638085376, 487716136256,
  486789135360, 485857082688, 484919978240, 483977822016, 483030614016, 482078354240, 481121042688, 480158679360, 479191264256, 478218797376,
  477241278720, 476258708288, 475271086080, 474278412096, 473280686336, 472277908800, 471270079488, 470257198400, 469239265536, 468216280896,
  467188244480, 466155156288, 465117016320, 464073824576, 463025581056, 461972285760, 460913938688, 459850539840, 458782089216, 457708586816,
  456630032640, 455546426688, 454457768960, 453364059456, 452265298176, 451161485120, 450052620288, 448938703680, 447819735296, 446695715136,
  445566643200, 444432519488, 443293344000, 442149116736, 440999837696, 439845506880, 438686124288, 437521689920, 436352203776, 435177665856,
  433998076160, 432813434688, 431623741440, 430428996416, 429229199616, 428024351040, 426814450688, 425599498560, 424379494656, 423154438976,
  421924331520, 420689172288, 419448961280, 418203698496, 416953383936, 415698017600, 414437599488, 413172129600, 411901607936, 410626034496,
  409345409280, 408059732288, 406769003520, 405473222976, 404172390656, 402866506560, 401555570688, 400239583040, 398918543616, 397592452416,
  396261309440, 394925114688, 393583868160, 392237569856, 390886219776, 389529817920, 388168364288, 386801858880, 385430301696, 384053692736,
  382672032000, 381285319488, 379893555200, 378496739136, 377094871296, 375687951680, 374275980288, 372858957120, 371436882176, 370009755456,
  368577576960, 367140346688, 365698064640, 364250730816, 362798345216, 361340907840, 359878418688, 358410877760, 356938285056, 355460640576,
  353977944320, 352490196288, 350997396480, 349499544896, 347996641536, 346488686400, 344975679488, 343457620800, 341934510336, 340406348096,
  338873134080, 337334868288, 335791550720, 334243181376, 332689760256, 331131287360, 329567762688, 327999186240, 326425558016, 324846878016,
  323263146240, 321674362688, 320080527360, 318481640256, 316877701376, 315268710720, 313654668288, 312035574080, 310411428096, 308782230336,
  307147980800, 305508679488, 303864326400, 302214921536, 300560464896, 298900956480, 297236396288, 295566784320, 293892120576, 292212405056,
  290527637760, 288837818688, 287142947840, 285443025216, 283738050816, 282028024640, 280312946688, 278592816960, 276867635456, 275137402176,
  273402117120, 271661780288, 269916391680, 268165951296, 266410459136, 264649915200, 262884319488, 261113672000, 259337972736, 257557221696,
  255771418880, 253980564288, 252184657920, 250383699776, 248577689856, 246766628160, 244950514688, 243129349440, 241303132416, 239471863616,
  237635543040, 235794170688, 233947746560, 232096270656, 230239742976, 228378163520, 226511532288, 224639849280, 222763114496, 220881327936,
  218994489600, 217102599488, 215205657600, 213303663936, 211396618496, 209484521280, 207567372288, 205645171520, 203717918976, 201785614656,
  199848258560, 197905850688, 195958391040, 194005879616, 192048316416, 190085701440, 188118034688, 186145316160, 184167545856, 182184723776,
  180196849920, 178203924288, 176205946880, 174202917696, 172194836736, 170181704000, 168163519488, 166140283200, 164111995136, 162078655296,
  160040263680, 157996820288, 155948325120, 153894778176, 151836179456, 149772528960, 147703826688, 145630072640, 143551266816, 141467409216,
  139378499840, 137284538688, 135185525760, 133081461056, 130972344576, 128858176320, 126738956288, 124614684480, 122485360896, 120350985536,
  118211558400, 116067079488, 113917548800, 111762966336, 109603332096, 107438646080, 105268908288, 103094118720, 100914277376, 98729384256,
  96539439360, 94344442688, 92144394240, 89939294016, 87729142016, 85513938240, 83293682688, 81068375360, 78838016256, 76602605376,
  74362142720, 72116628288, 69866062080, 67610444096, 65349774336, 63084052800, 60813279488, 58537454400, 56256577536, 53970648896,
  51679668480, 49383636288, 47082552320, 44776416576, 42465229056, 40148989760, 37827698688, 35501355840, 33169961216, 30833514816,
  28492016640, 26145466688, 23793864960, 21437211456, 19075506176, 16708749120, 14336940288, 11960079680, 9578167296, 7191203136,
  4799187200, 2402119488, 0]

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
[0, 342723996, 684728487, 1026013473, 1366578954, 1706424930, 2045551401, 2383958367, 2721645828, 3058613784,
  3394862235, 3730391181, 4065200622, 4399290558, 4732660989, 5065311914, 5397243334, 5728455249, 6058947659, 6388720564,
  6717773963, 7046107857, 7373722246, 7700617129, 8026792507, 8352248380, 8676984747, 9001001609, 9324298966, 9646876817,
  9968735163, 10289874003, 10610293338, 10929993168, 11248973492, 11567234311, 11884775624, 12201597432, 12517699734, 12833082531,
  13147745822, 13461689608, 13774913888, 14087418663, 14399203932, 14710269696, 15020615954, 15330242707, 15639149954, 15947337696,
  16254805932, 16561554663, 16867583888, 17172893608, 17477483823, 17781354532, 18084505736, 18386937435, 18688649628, 18989642316,
  19289915499, 19589469177, 19888303350, 20186418017, 20483813179, 20780488836, 21076444988, 21371681635, 21666198777, 21959996415,
  22253074548, 22545433176, 22837072299, 23127991918, 23418192032, 23707672641, 23996433746, 24284475346, 24571797442, 24858400033,
  25144283120, 25429446702, 25713890780, 25997615354, 26280620423, 26562905988, 26844472049, 27125318606, 27405445659, 27684853208,
  27963541252, 28241509792, 28518758828, 28795288360, 29071098388, 29346188912, 29620559932, 29894211448, 30167143460, 30439355968,
  30710848972, 30981622471, 31251676466, 31521010957, 31789625944, 32057521427, 32324697405, 32591153879, 32856890849, 33121908314,
  33386206275, 33649784731, 33912643683, 34174783130, 34436203072, 34696903510, 34956884443, 35216145871, 35474687794, 35732510212,
  35989613124, 36245996531, 36501660433, 36756604829, 37010829720, 37264335105, 37517120984, 37769187357, 38020534224, 38271161585,
  38521069440, 38770257789, 39018726632, 39266475968, 39513505798, 39759816121, 40005406937, 40250278246, 40494430048, 40737862344,
  40980575132, 41222568413, 41463842187, 41704396454, 41944231214, 42183346466, 42421742211, 42659418448, 42896375178, 43132612400,
  43368130115, 43602928322, 43837007022, 44070366214, 44303005899, 44534926076, 44766126746, 44996607909, 45226369564, 45455411712,
  45683734353, 45911337487, 46138221114, 46364385234, 46589829847, 46814554953, 47038560553, 47261846646, 47484413233, 47706260314,
  47927387889, 48147795959, 48367484523, 48586453582, 48804703136, 49022233185, 49239043730, 49455134771, 49670506308, 49885158341,
  50099090870, 50312303896, 50524797419, 50736571439, 50947625957, 51157960973, 51367576487, 51576472499, 51784649010, 51992106020,
  52198843529, 52404861537, 52610160045, 52814739052, 53018598559, 53221738566, 53424159074, 53625860082, 53826841590, 54027103599,
  54226646109, 54425469120, 54623572632, 54820956644, 55017621157, 55213566171, 55408791686, 55603297702, 55797084219, 55990151236,
  56182498754, 56374126772, 56565035291, 56755224310, 56944693828, 57133443846, 57321474363, 57508785379, 57695376894, 57881248907,
  58066401418, 58250834427, 58434547933, 58617541936, 58799816435, 58981371430, 59162206921, 59342322907, 59521719387, 59700396361,
  59878353828, 60055591788, 60232110241, 60407909186, 60582988622, 60757348549, 60930988966, 61103909872, 61276111267, 61447593151,
  61618355523, 61788398382, 61957721728, 62126325561, 62294209879, 62461374683, 62627819972, 62793545745, 62958552002, 63122838743,
  63286405967, 63449253674, 63611381863, 63772790535, 63933479689, 64093449324, 64252699441, 64411230039, 64569041119, 64726132680,
  64882504722, 65038157245, 65193090249, 65347303735, 65500797702, 65653572151, 65805627082, 65956962495, 66107578391, 66257474770,
  66406651633, 66555108980, 66702846811, 66849865128, 66996163931, 67141743220, 67286602997, 67430743262, 67574164017, 67716865262,
  67858846998, 68000109227, 68140651950, 68280475167, 68419578880, 68557963091, 68695627800, 68832573009, 68968798720, 69104304933,
  69239091651, 69373158874, 69506506605, 69639134844, 69771043594, 69902232856, 70032702631, 70162452921, 70291483728, 70419795053,
  70547386897, 70674259262, 70800412149, 70925845560, 71050559496, 71174553958, 71297828948, 71420384466, 71542220513, 71663337090,
  71783734198, 71903411837, 72022370008, 72140608710, 72258127944, 72374927710, 72491008007, 72606368835, 72721010194, 72834932082,
  72948134499, 73060617443, 73172380914, 73283424910, 73393749429, 73503354469, 73612240029, 73720406107, 73827852700, 73934579806,
  74040587423, 74145875548, 74250444178, 74354293311, 74457422944, 74559833074, 74661523698, 74762494813, 74862746415, 74962278502,
  75061091070, 75159184116, 75256557637, 75353211629, 75449146089, 75544361014, 75638856400, 75732632245, 75825688545, 75918025297,
  76009642498, 76100540145, 76190718235, 76280176766, 76368915734, 76456935137, 76544234973, 76630815239, 76716675934, 76801817055,
  76886238601, 76969940570, 77052922960, 77135185770, 77216729000, 77297552648, 77377656714, 77457041198, 77535706099, 77613651418,
  77690877155, 77767383311, 77843169886, 77918236882, 77992584300, 78066212142, 78139120410, 78211309107, 78282778234, 78353527795,
  78423557793, 78492868231, 78561459112, 78629330441, 78696482222, 78762914460, 78828627159, 78893620324, 78957893961, 79021448075,
  79084282671, 79146397756, 79207793337, 79268469419, 79328426010, 79387663116, 79446180744, 79503978902, 79561057597, 79617416837,
  79673056629, 79727976982, 79782177903, 79835659400, 79888421481, 79940464155, 79991787429, 80042391311, 80092275810, 80141440933,
  80189886689, 80237613085, 80284620128, 80330907826, 80376476187, 80421325217, 80465454922, 80508865309, 80551556384, 80593528152,
  80634780618, 80675313786, 80715127660, 80754222243, 80792597538, 80830253546, 80867190269, 80903407706, 80938905856, 80973684717,
  81007744286, 81041084558, 81073705528, 81105607188, 81136789530, 81167252544, 81196996217, 81226020536, 81254325486, 81281911050,
  81308777211, 81334923950, 81360351248, 81385059085, 81409047439, 81432316289, 81454865614, 81476695391, 81497805597, 81518196211,
  81537867209, 81556818570, 81575050271, 81592562290, 81609354606, 81625427198, 81640780045, 81655413127, 81669326425, 81682519920,
  81694993594, 81706747430, 81717781413, 81728095527, 81737689758, 81746564094, 81754718522, 81762153032, 81768867614, 81774862260,
  81780136963, 81784691717, 81788526518, 81791641363, 81794036250, 81795711179, 81796666151, 81796901168, 81796416234, 81795211355,
  81793286539, 81790641793, 81787277129, 81783192557, 81778388091, 81772863746, 81766619537, 81759655483, 81751971602, 81743567915,
  81734444444, 81724601212, 81714038244, 81702755565, 81690753202, 81678031184, 81664589541, 81650428302, 81635547500, 81619947167,
  81603627336, 81586588042, 81568829321, 81550351208, 81531153740, 81511236955, 81490600891, 81469245586, 81447171080, 81424377412,
  81400864621, 81376632747, 81351681830, 81326011911, 81299623029, 81272515223, 81244688533, 81216142998, 81186878656, 81156895545,
  81126193702, 81094773164, 81062633965, 81029776140, 80996199722, 80961904742, 80926891230, 80891159214, 80854708721, 80817539776,
  80779652401, 80741046616, 80701722439, 80661679884, 80620918964, 80579439689, 80537242064, 80494326092, 80450691771, 80406339097,
  80361268061, 80315478650, 80268970845, 80221744624, 80173799960, 80125136819, 80075755163, 80025654946, 79974836118, 79923298621,
  79871042390, 79818067353, 79764373429, 79709960531, 79654828561, 79598977414, 79542406973, 79485117112, 79427107694, 79368378570,
  79308929578, 79248760544, 79187871280, 79126261581, 79063931227, 79000879979, 78937107617, 78872613940, 78807398763, 78741461917,
  78674803250, 78607422625, 78539319926, 78470495048, 78400947900, 78330678406, 78259686504, 78187972145, 78115535294, 78042375929,
  77968494040, 77893889629, 77818562709, 77742513306, 77665741455, 77588247203, 77510030608, 77431091735, 77351430660, 77271047469,
  77189942254, 77108115119, 77025566173, 76942295533, 76858303324, 76773589678, 76688154733, 76601998634, 76515121532, 76427523582,
  76339204945, 76250165787, 76160406278, 76069926593, 75978726909, 75886807408, 75794168279, 75700809725, 75606731948, 75511935154,
  75416419548, 75320185336, 75223232724, 75125561918, 75027173124, 74928066551, 74828242407, 74727700898, 74626442227, 74524466595,
  74421774200, 74318365237, 74214239896, 74109398366, 74003840829, 73897567463, 73790578442, 73682873934, 73574454101, 73465319099,
  73355469078, 73244904184, 73133624557, 73021630327, 72908921617, 72795498540, 72681361200, 72566509693, 72450944103, 72334664505,
  72217670962, 72099963525, 71981542234, 71862407117, 71742558188, 71621995448, 71500718885, 71378728474, 71256024171, 71132605919,
  71008473643, 70883627252, 70758066638, 70631791672, 70504802210, 70377098085, 70248679111, 70119545081, 69989695766, 69859130915,
  69727850252, 69595853477, 69463140264, 69329710261, 69195563088, 69060698338, 68925115572, 68788814323, 68651794090, 68514054339,
  68375594501, 68236413970, 68096512102, 67955888211, 67814541571, 67672471410, 67529676912, 67386157211, 67241911390, 67096938478,
  66951237447, 66804807207, 66657646605, 66509754419, 66361129352, 66211770030, 66061674994, 65910842692, 65759271473, 65606959576,
  65453905120, 65300106088, 65145560310, 64990265442, 64834218930, 64677422896, 64519879508, 64361590814, 64202558701, 64042785101,
  63882271910, 63721021707, 63559035710, 63396315746, 63232863604, 63068681036, 62903769757, 62738131444, 62571767738, 62404680241,
  62236870473, 62068339961, 61899090196, 61729122630, 61558438679, 61387039718, 61214927039, 61042101943, 60868565692, 60694319510,
  60519364583, 60343702008, 60167332893, 59990258308, 59812479282, 59633996805, 59454811828, 59274925261, 59094337975, 58913050746,
  58731064364, 58548379578, 58364997095, 58180917581, 57996141660, 57810670589, 57624506140, 57437648679, 57250098641, 57061856303,
  56872921896, 56683295726, 56492977934, 56301968616, 56110268551, 55917877735, 55724796116, 55531023594, 55336560021, 55141405199,
  54945558880, 54749020898, 54551790902, 54353868488, 54155253200, 53955944667, 53755942322, 53555245543, 53353853796, 53151766342,
  52948982828, 52745502543, 52541324563, 52336447902, 52130871511, 51924594276, 51717615177, 51509932963, 51301546315, 51092453842,
  50882654080, 50672145665, 50460926979, 50248996328, 50036351935, 49822992205, 49608915332, 49394119019, 49178601300, 48962360020,
  48745392755, 48527697298, 48309270997, 48090111494, 47870215874, 47649581410, 47428205174, 47206084099, 46983215021, 46759594612,
  46535219375, 46310085693, 46084189797, 45857527757, 45630095492, 45401888702, 45172903091, 44943133969, 44712576438, 44481225379,
  44249075438, 44016121009, 43782356221, 43547774915, 43312370630, 43076136574, 42839065689, 42601150418, 42362382788, 42122754371,
  41882256238, 41640878908, 41398612293, 41155445624, 40911367404, 40666365215, 40420425651, 40173534161, 39925674848, 39676830227,
  39426980855, 39176104889, 38924177419, 38671168747, 38417684427, 38163732381, 37909299230, 37654365989, 37398940601, 37143020184,
  36886695434, 36629792050, 36372390318, 36114487227, 35856079724, 35597164713, 35337739056, 35077799572, 34817343034, 34556360268,
  34294853861, 34032820444, 33770256601, 33507158864, 33243523713, 32979341387, 32714614458, 32449339244, 32183512020, 31917128978,
  31650179796, 31382667033, 31114586725, 30845934816, 30576707198, 30306899696, 30036508067, 29765527994, 29493948163, 29221771047,
  28948992109, 28675606729, 28401610207, 28126997762, 27851852300, 27576242199, 27299986120, 27023093676, 26745544588, 26467333356,
  26188469767, 25908932733, 25628716460, 25347910066, 25066412357, 24784217153, 24501318178, 24217708995, 23933383048, 23648333659,
  23362571126, 23076071287, 22788827020, 22500831009, 22212093808, 21922589738, 21632311009, 21341268328, 21049434758, 20756859492,
  20463495671, 20169315040, 19874308593, 19578467052, 19281780921, 18984261310, 18685877308, 18386618633, 18086474745, 17785434763,
  17483509999, 17180666438, 16876892225, 16572175171, 16266537018, 15959948616, 15652344582, 15343765464, 15034184790, 14723565445,
  14411933288, 14099228159, 13785485482, 13470630861, 13154685498, 12837620601, 12519415348, 12200053828, 11879511768, 11557763691,
  11234790699, 10910569158, 10585074569, 10258283206, 9930162760, 9600709193, 9269867175, 8937604878, 8603888742, 8268683034,
  7931949559, 7593648538, 7253736415, 6912167765, 6568893249, 6223871421, 5877030417, 5528308438, 5177638457, 4824946951,
  4470153231, 4113168871, 3753895311, 3392226989, 3028032811, 2661171813, 2291481891, 1918773461, 1542824001, 1163361851,
  780055232, 392483679, 0]

private def eVec130 : List Nat :=
[0, 4090693, 8177456, 12260245, 16339020, 20413739, 24484361, 28550844, 32613148, 36671231,
  40725052, 44774571, 48819745, 52860536, 56896902, 60928802, 64956196, 68979044, 72997305, 77010939,
  81019906, 85024166, 89023679, 93018405, 97008304, 100993337, 104973463, 108948645, 112918841, 116884013,
  120844122, 124799128, 128748993, 132693677, 136633142, 140567349, 144496259, 148419833, 152338034, 156250823,
  160158161, 164060011, 167956334, 171847092, 175732248, 179611764, 183485602, 187353724, 191216093, 195072672,
  198923423, 202768309, 206607293, 210440338, 214267407, 218088464, 221903471, 225712393, 229515192, 233311832,
  237102277, 240886492, 244664439, 248436082, 252201387, 255960317, 259712836, 263458910, 267198502, 270931577,
  274658100, 278378036, 282091350, 285798007, 289497972, 293191211, 296877688, 300557370, 304230222, 307896210,
  311555299, 315207456, 318852647, 322490837, 326121994, 329746083, 333363071, 336972925, 340575612, 344171097,
  347759349, 351340334, 354914019, 358480372, 362039360, 365590950, 369135111, 372671810, 376201015, 379722693,
  383236814, 386743344, 390242253, 393733508, 397217079, 400692934, 404161041, 407621370, 411073890, 414518569,
  417955378, 421384285, 424805259, 428218271, 431623290, 435020286, 438409228, 441790088, 445162834, 448527438,
  451883869, 455232099, 458572098, 461903836, 465227285, 468542415, 471849198, 475147605, 478437607, 481719176,
  484992283, 488256900, 491513000, 494760553, 497999532, 501229909, 504451657, 507664747, 510869154, 514064848,
  517251804, 520429993, 523599390, 526759967, 529911698, 533054555, 536188513, 539313546, 542429626, 545536729,
  548634827, 551723896, 554803909, 557874841, 560936667, 563989361, 567032898, 570067253, 573092402, 576108318,
  579114978, 582112356, 585100430, 588079173, 591048563, 594008574, 596959184, 599900367, 602832102, 605754363,
  608667128, 611570373, 614464076, 617348212, 620222760, 623087696, 625942997, 628788643, 631624608, 634450873,
  637267414, 640074209, 642871237, 645658475, 648435903, 651203499, 653961240, 656709107, 659447078, 662175132,
  664893248, 667601405, 670299583, 672987762, 675665921, 678334039, 680992098, 683640076, 686277954, 688905713,
  691523333, 694130794, 696728077, 699315163, 701892034, 704458669, 707015051, 709561161, 712096980, 714622489,
  717137672, 719642509, 722136983, 724621075, 727094769, 729558046, 732010889, 734453281, 736885204, 739306642,
  741717578, 744117995, 746507876, 748887204, 751255964, 753614139, 755961713, 758298671, 760624995, 762940671,
  765245682, 767540015, 769823652, 772096579, 774358781, 776610243, 778850951, 781080889, 783300043, 785508399,
  787705942, 789892658, 792068534, 794233555, 796387708, 798530980, 800663356, 802784824, 804895369, 806994981,
  809083644, 811161347, 813228077, 815283822, 817328568, 819362305, 821385019, 823396698, 825397332, 827386908,
  829365415, 831332840, 833289174, 835234404, 837168521, 839091512, 841003367, 842904075, 844793627, 846672011,
  848539217, 850395236, 852240056, 854073670, 855896066, 857707235, 859507169, 861295856, 863073289, 864839459,
  866594356, 868337971, 870070297, 871791324, 873501044, 875199450, 876886532, 878562284, 880226696, 881879762,
  883521474, 885151825, 886770806, 888378412, 889974635, 891559467, 893132904, 894694937, 896245560, 897784767,
  899312552, 900828908, 902333830, 903827312, 905309348, 906779933, 908239060, 909686726, 911122924, 912547649,
  913960897, 915362664, 916752943, 918131731, 919499023, 920854816, 922199104, 923531885, 924853153, 926162906,
  927461140, 928747851, 930023036, 931286691, 932538814, 933779402, 935008452, 936225961, 937431927, 938626347,
  939809219, 940980540, 942140310, 943288525, 944425184, 945550285, 946663827, 947765809, 948856229, 949935086,
  951002379, 952058107, 953102270, 954134866, 955155896, 956165359, 957163254, 958149582, 959124343, 960087537,
  961039164, 961979224, 962907719, 963824648, 964730013, 965623814, 966506053, 967376731, 968235849, 969083409,
  969919411, 970743859, 971556753, 972358096, 973147889, 973926136, 974692838, 975447997, 976191617, 976923700,
  977644249, 978353266, 979050756, 979736721, 980411165, 981074090, 981725502, 982365402, 982993796, 983610688,
  984216080, 984809978, 985392387, 985963309, 986522751, 987070716, 987607210, 988132238, 988645804, 989147915,
  989638574, 990117788, 990585563, 991041904, 991486816, 991920307, 992342381, 992753046, 993152307, 993540170,
  993916644, 994281733, 994635445, 994977787, 995308766, 995628389, 995936663, 996233596, 996519196, 996793468,
  997056423, 997308067, 997548408, 997777455, 997995215, 998201698, 998396910, 998580862, 998753562, 998915017,
  999065239, 999204234, 999332013, 999448584, 999553957, 999648142, 999731148, 999802984, 999863661, 999913188,
  999951575, 999978833, 999994971, 1000000000, 999993930, 999976773, 999948537, 999909235, 999858877, 999797474,
  999725037, 999641578, 999547107, 999441636, 999325176, 999197740, 999059338, 998909983, 998749686, 998578460,
  998396317, 998203269, 997999329, 997784509, 997558821, 997322279, 997074895, 996816682, 996547654, 996267823,
  995977203, 995675808, 995363650, 995040744, 994707103, 994362741, 994007672, 993641911, 993265471, 992878367,
  992480613, 992072224, 991653215, 991223599, 990783393, 990332611, 989871269, 989399380, 988916962, 988424029,
  987920597, 987406681, 986882298, 986347463, 985802192, 985246501, 984680406, 984103925, 983517072, 982919865,
  982312320, 981694454, 981066284, 980427827, 979779099, 979120119, 978450902, 977771466, 977081830, 976382009,
  975672023, 974951888, 974221623, 973481245, 972730772, 971970223, 971199615, 970418967, 969628297, 968827624,
  968016966, 967196342, 966365771, 965525270, 964674861, 963814560, 962944388, 962064363, 961174504, 960274832,
  959365365, 958446123, 957517126, 956578392, 955629942, 954671796, 953703973, 952726493, 951739377, 950742644,
  949736315, 948720410, 947694948, 946659952, 945615440, 944561434, 943497954, 942425020, 941342654, 940250876,
  939149708, 938039169, 936919281, 935790065, 934651542, 933503733, 932346660, 931180344, 930004805, 928820066,
  927626148, 926423072, 925210860, 923989533, 922759114, 921519623, 920271084, 919013516, 917746943, 916471385,
  915186866, 913893407, 912591031, 911279758, 909959612, 908630614, 907292787, 905946153, 904590736, 903226557,
  901853641, 900472009, 899081686, 897682696, 896275061, 894858806, 893433954, 892000530, 890558558, 889108063,
  887649068, 886181599, 884705680, 883221336, 881728592, 880227474, 878718006, 877200214, 875674123, 874139759,
  872597148, 871046314, 869487285, 867920086, 866344742, 864761281, 863169728, 861570109, 859962451, 858346780,
  856723123, 855091506, 853451955, 851804498, 850149161, 848485971, 846814955, 845136139, 843449551, 841755217,
  840053165, 838343421, 836626013, 834900968, 833168312, 831428074, 829680280, 827924958, 826162135, 824391839,
  822614095, 820828933, 819036380, 817236462, 815429207, 813614643, 811792798, 809963697, 808127370, 806283844,
  804433145, 802575302, 800710342, 798838292, 796959180, 795073034, 793179881, 791279748, 789372662, 787458652,
  785537745, 783609968, 781675348, 779733913, 777785691, 775830708, 773868992, 771900571, 769925471, 767943720,
  765955346, 763960374, 761958834, 759950751, 757936153, 755915067, 753887520, 751853540, 749813152, 747766385,
  745713264, 743653818, 741588073, 739516055, 737437792, 735353310, 733262636, 731165796, 729062818, 726953728,
  724838552, 722717316, 720590048, 718456774, 716317519, 714172311, 712021175, 709864138, 707701226, 705532465,
  703357880, 701177499, 698991346, 696799448, 694601831, 692398520, 690189540, 687974918, 685754680, 683528850,
  681297454, 679060518, 676818066, 674570125, 672316718, 670057890, 667793680, 665524131, 663249283, 660969177,
  658683854, 656393355, 654097717, 651796982, 649491189, 647180375, 644864581, 642543844, 640218202, 637887693,
  635552355, 633212224, 630867338, 628517732, 626163444, 623804510, 621440964, 619072843, 616700182, 614323016,
  611941379, 609555305, 607164830, 604769986, 602370807, 599967328, 597559580, 595147596, 592731410, 590311053,
  587886558, 585457956, 583025279, 580588559, 578147826, 575703111, 573254445, 570801859, 568345382, 565885045,
  563420876, 560952907, 558481165, 556005680, 553526480, 551043595, 548557052, 546066881, 543573107, 541075760,
  538574867, 536070455, 533562551, 531051182, 528536375, 526018156, 523496551, 520971587, 518443289, 515911683,
  513376794, 510838648, 508297269, 505752683, 503204914, 500653987, 498099926, 495542754, 492982497, 490419178,
  487852820, 485283446, 482711081, 480135746, 477557465, 474976260, 472392155, 469805170, 467215329, 464622653,
  462027164, 459428884, 456827834, 454224036, 451617510, 449008278, 446396361, 443781778, 441164552, 438544701,
  435922246, 433297208, 430669605, 428039459, 425406787, 422771611, 420133948, 417493819, 414851242, 412206235,
  409558819, 406909011, 404256829, 401602292, 398945418, 396286225, 393624731, 390960953, 388294909, 385626617,
  382956093, 380283356, 377608421, 374931307, 372252029, 369570604, 366887049, 364201380, 361513614, 358823766,
  356131853, 353437890, 350741894, 348043880, 345345866, 342647852, 339949838, 337251824, 334553810, 331855796,
  329157782, 326459768, 323761754, 321063740, 318365726, 315667712, 312969698, 310271684, 307573670, 304875656,
  302177642, 299479628, 296781614, 294083600, 291385586, 288687572, 285989558, 283291544, 280593530, 277895516,
  275197502, 272499488, 269801474, 267103460, 264405446, 261707432, 259009418, 256311404, 253613390, 250915376,
  248217362, 245519348, 242821334, 240123320, 237425306, 234727292, 232029278, 229331264, 226633250, 223935236,
  221237222, 218539208, 215841194, 213143180, 210445166, 207747152, 205049138, 202351124, 199653110, 196955095,
  194257080, 191559065, 188861050, 186163035, 183465020, 180767005, 178068990, 175370975, 172672960, 169974945,
  167276930, 164578915, 161880900, 159182885, 156484870, 153786855, 151088840, 148390825, 145692810, 142994795,
  140296780, 137598765, 134900750, 132202735, 129504720, 126806705, 124108690, 121410675, 118712660, 116014645,
  113316630, 110618615, 107920600, 105222585, 102524570, 99826555, 97128540, 94430525, 91732510, 89034495,
  86336480, 83638465, 80940450, 78242435, 75544420, 72846405, 70148390, 67450375, 64752360, 62054345,
  59356330, 56658315, 53960300, 51262285, 48564270, 45866255, 43168240, 40470225, 37772210, 35074195,
  32376180, 29678165, 26980150, 24282135, 21584120, 18886105, 16188090, 13490075, 10792060, 8094045,
  5396030, 2698015, 0]

private def u130 : List Nat :=
[0, 342723997, 684728488, 1026013474, 1366578955, 1706424931, 2045551402, 2383958368, 2721645829, 3058613785,
  3394862236, 3730391182, 4065200623, 4399290559, 4732660990, 5065311915, 5397243335, 5728455250, 6058947660, 6388720565,
  6717773964, 7046107858, 7373722247, 7700617130, 8026792508, 8352248381, 8676984748, 9001001610, 9324298967, 9646876818,
  9968735164, 10289874004, 10610293339, 10929993169, 11248973493, 11567234312, 11884775625, 12201597433, 12517699735, 12833082532,
  13147745823, 13461689609, 13774913889, 14087418664, 14399203933, 14710269697, 15020615955, 15330242708, 15639149955, 15947337697,
  16254805933, 16561554664, 16867583889, 17172893609, 17477483824, 17781354533, 18084505737, 18386937436, 18688649629, 18989642317,
  19289915500, 19589469178, 19888303351, 20186418018, 20483813180, 20780488837, 21076444989, 21371681636, 21666198778, 21959996416,
  22253074549, 22545433177, 22837072300, 23127991919, 23418192033, 23707672642, 23996433747, 24284475347, 24571797443, 24858400034,
  25144283121, 25429446703, 25713890781, 25997615355, 26280620424, 26562905989, 26844472050, 27125318607, 27405445660, 27684853209,
  27963541253, 28241509793, 28518758829, 28795288361, 29071098389, 29346188913, 29620559933, 29894211449, 30167143461, 30439355969,
  30710848973, 30981622472, 31251676467, 31521010958, 31789625945, 32057521428, 32324697406, 32591153880, 32856890850, 33121908315,
  33386206276, 33649784732, 33912643684, 34174783131, 34436203073, 34696903511, 34956884444, 35216145872, 35474687795, 35732510213,
  35989613125, 36245996532, 36501660434, 36756604830, 37010829721, 37264335106, 37517120985, 37769187358, 38020534225, 38271161586,
  38521069441, 38770257790, 39018726633, 39266475969, 39513505799, 39759816122, 40005406938, 40250278247, 40494430049, 40737862345,
  40980575133, 41222568414, 41463842188, 41704396455, 41944231215, 42183346467, 42421742212, 42659418449, 42896375179, 43132612401,
  43368130116, 43602928323, 43837007023, 44070366215, 44303005900, 44534926077, 44766126747, 44996607910, 45226369565, 45455411713,
  45683734354, 45911337488, 46138221115, 46364385235, 46589829848, 46814554954, 47038560554, 47261846647, 47484413234, 47706260315,
  47927387890, 48147795960, 48367484524, 48586453583, 48804703137, 49022233186, 49239043731, 49455134772, 49670506309, 49885158342,
  50099090871, 50312303897, 50524797420, 50736571440, 50947625958, 51157960974, 51367576488, 51576472500, 51784649011, 51992106021,
  52198843530, 52404861538, 52610160046, 52814739053, 53018598560, 53221738567, 53424159075, 53625860083, 53826841591, 54027103600,
  54226646110, 54425469121, 54623572633, 54820956645, 55017621158, 55213566172, 55408791687, 55603297703, 55797084220, 55990151237,
  56182498755, 56374126773, 56565035292, 56755224311, 56944693829, 57133443847, 57321474364, 57508785380, 57695376895, 57881248908,
  58066401419, 58250834428, 58434547934, 58617541937, 58799816436, 58981371431, 59162206922, 59342322908, 59521719388, 59700396362,
  59878353829, 60055591789, 60232110242, 60407909187, 60582988623, 60757348550, 60930988967, 61103909873, 61276111268, 61447593152,
  61618355524, 61788398383, 61957721729, 62126325562, 62294209880, 62461374684, 62627819973, 62793545746, 62958552003, 63122838744,
  63286405968, 63449253675, 63611381864, 63772790536, 63933479690, 64093449325, 64252699442, 64411230040, 64569041120, 64726132681,
  64882504723, 65038157246, 65193090250, 65347303736, 65500797703, 65653572152, 65805627083, 65956962496, 66107578392, 66257474771,
  66406651634, 66555108981, 66702846812, 66849865129, 66996163932, 67141743221, 67286602998, 67430743263, 67574164018, 67716865263,
  67858846999, 68000109228, 68140651951, 68280475168, 68419578881, 68557963092, 68695627801, 68832573010, 68968798721, 69104304934,
  69239091652, 69373158875, 69506506606, 69639134845, 69771043595, 69902232857, 70032702632, 70162452922, 70291483729, 70419795054,
  70547386898, 70674259263, 70800412150, 70925845561, 71050559497, 71174553959, 71297828949, 71420384467, 71542220514, 71663337091,
  71783734199, 71903411838, 72022370009, 72140608711, 72258127945, 72374927711, 72491008008, 72606368836, 72721010195, 72834932083,
  72948134500, 73060617444, 73172380915, 73283424911, 73393749430, 73503354470, 73612240030, 73720406108, 73827852701, 73934579807,
  74040587424, 74145875549, 74250444179, 74354293312, 74457422945, 74559833075, 74661523699, 74762494814, 74862746416, 74962278503,
  75061091071, 75159184117, 75256557638, 75353211630, 75449146090, 75544361015, 75638856401, 75732632246, 75825688546, 75918025298,
  76009642499, 76100540146, 76190718236, 76280176767, 76368915735, 76456935138, 76544234974, 76630815240, 76716675935, 76801817056,
  76886238602, 76969940571, 77052922961, 77135185771, 77216729001, 77297552649, 77377656715, 77457041199, 77535706100, 77613651419,
  77690877156, 77767383312, 77843169887, 77918236883, 77992584301, 78066212143, 78139120411, 78211309108, 78282778235, 78353527796,
  78423557794, 78492868232, 78561459113, 78629330442, 78696482223, 78762914461, 78828627160, 78893620325, 78957893962, 79021448076,
  79084282672, 79146397757, 79207793338, 79268469420, 79328426011, 79387663117, 79446180745, 79503978903, 79561057598, 79617416838,
  79673056630, 79727976983, 79782177904, 79835659401, 79888421482, 79940464156, 79991787430, 80042391312, 80092275811, 80141440934,
  80189886690, 80237613086, 80284620129, 80330907827, 80376476188, 80421325218, 80465454923, 80508865310, 80551556385, 80593528153,
  80634780619, 80675313787, 80715127661, 80754222244, 80792597539, 80830253547, 80867190270, 80903407707, 80938905857, 80973684718,
  81007744287, 81041084559, 81073705529, 81105607189, 81136789531, 81167252545, 81196996218, 81226020537, 81254325487, 81281911051,
  81308777212, 81334923951, 81360351249, 81385059086, 81409047440, 81432316290, 81454865615, 81476695392, 81497805598, 81518196212,
  81537867210, 81556818571, 81575050272, 81592562291, 81609354607, 81625427199, 81640780046, 81655413128, 81669326426, 81682519921,
  81694993595, 81706747431, 81717781414, 81728095528, 81737689759, 81746564095, 81754718523, 81762153033, 81768867615, 81774862261,
  81780136964, 81784691718, 81788526519, 81791641364, 81794036251, 81795711180, 81796666152, 81796901169, 81796416235, 81795211356,
  81793286540, 81790641794, 81787277130, 81783192558, 81778388092, 81772863747, 81766619538, 81759655484, 81751971603, 81743567916,
  81734444445, 81724601213, 81714038245, 81702755566, 81690753203, 81678031185, 81664589542, 81650428303, 81635547501, 81619947168,
  81603627337, 81586588043, 81568829322, 81550351209, 81531153741, 81511236956, 81490600892, 81469245587, 81447171081, 81424377413,
  81400864622, 81376632748, 81351681831, 81326011912, 81299623030, 81272515224, 81244688534, 81216142999, 81186878657, 81156895546,
  81126193703, 81094773165, 81062633966, 81029776141, 80996199723, 80961904743, 80926891231, 80891159215, 80854708722, 80817539777,
  80779652402, 80741046617, 80701722440, 80661679885, 80620918965, 80579439690, 80537242065, 80494326093, 80450691772, 80406339098,
  80361268062, 80315478651, 80268970846, 80221744625, 80173799961, 80125136820, 80075755164, 80025654947, 79974836119, 79923298622,
  79871042391, 79818067354, 79764373430, 79709960532, 79654828562, 79598977415, 79542406974, 79485117113, 79427107695, 79368378571,
  79308929579, 79248760545, 79187871281, 79126261582, 79063931228, 79000879980, 78937107618, 78872613941, 78807398764, 78741461918,
  78674803251, 78607422626, 78539319927, 78470495049, 78400947901, 78330678407, 78259686505, 78187972146, 78115535295, 78042375930,
  77968494041, 77893889630, 77818562710, 77742513307, 77665741456, 77588247204, 77510030609, 77431091736, 77351430661, 77271047470,
  77189942255, 77108115120, 77025566174, 76942295534, 76858303325, 76773589679, 76688154734, 76601998635, 76515121533, 76427523583,
  76339204946, 76250165788, 76160406279, 76069926594, 75978726910, 75886807409, 75794168280, 75700809726, 75606731949, 75511935155,
  75416419549, 75320185337, 75223232725, 75125561919, 75027173125, 74928066552, 74828242408, 74727700899, 74626442228, 74524466596,
  74421774201, 74318365238, 74214239897, 74109398367, 74003840830, 73897567464, 73790578443, 73682873935, 73574454102, 73465319100,
  73355469079, 73244904185, 73133624558, 73021630328, 72908921618, 72795498541, 72681361201, 72566509694, 72450944104, 72334664506,
  72217670963, 72099963526, 71981542235, 71862407118, 71742558189, 71621995449, 71500718886, 71378728475, 71256024172, 71132605920,
  71008473644, 70883627253, 70758066639, 70631791673, 70504802211, 70377098086, 70248679112, 70119545082, 69989695767, 69859130916,
  69727850253, 69595853478, 69463140265, 69329710262, 69195563089, 69060698339, 68925115573, 68788814324, 68651794091, 68514054340,
  68375594502, 68236413971, 68096512103, 67955888212, 67814541572, 67672471411, 67529676913, 67386157212, 67241911391, 67096938479,
  66951237448, 66804807208, 66657646606, 66509754420, 66361129353, 66211770031, 66061674995, 65910842693, 65759271474, 65606959577,
  65453905121, 65300106089, 65145560311, 64990265443, 64834218931, 64677422897, 64519879509, 64361590815, 64202558702, 64042785102,
  63882271911, 63721021708, 63559035711, 63396315747, 63232863605, 63068681037, 62903769758, 62738131445, 62571767739, 62404680242,
  62236870474, 62068339962, 61899090197, 61729122631, 61558438680, 61387039719, 61214927040, 61042101944, 60868565693, 60694319511,
  60519364584, 60343702009, 60167332894, 59990258309, 59812479283, 59633996806, 59454811829, 59274925262, 59094337976, 58913050747,
  58731064365, 58548379579, 58364997096, 58180917582, 57996141661, 57810670590, 57624506141, 57437648680, 57250098642, 57061856304,
  56872921897, 56683295727, 56492977935, 56301968617, 56110268552, 55917877736, 55724796117, 55531023595, 55336560022, 55141405200,
  54945558881, 54749020899, 54551790903, 54353868489, 54155253201, 53955944668, 53755942323, 53555245544, 53353853797, 53151766343,
  52948982829, 52745502544, 52541324564, 52336447903, 52130871512, 51924594277, 51717615178, 51509932964, 51301546316, 51092453843,
  50882654081, 50672145666, 50460926980, 50248996329, 50036351936, 49822992206, 49608915333, 49394119020, 49178601301, 48962360021,
  48745392756, 48527697299, 48309270998, 48090111495, 47870215875, 47649581411, 47428205175, 47206084100, 46983215022, 46759594613,
  46535219376, 46310085694, 46084189798, 45857527758, 45630095493, 45401888703, 45172903092, 44943133970, 44712576439, 44481225380,
  44249075439, 44016121010, 43782356222, 43547774916, 43312370631, 43076136575, 42839065690, 42601150419, 42362382789, 42122754372,
  41882256239, 41640878909, 41398612294, 41155445625, 40911367405, 40666365216, 40420425652, 40173534162, 39925674849, 39676830228,
  39426980856, 39176104890, 38924177420, 38671168748, 38417684428, 38163732382, 37909299231, 37654365990, 37398940602, 37143020185,
  36886695435, 36629792051, 36372390319, 36114487228, 35856079725, 35597164714, 35337739057, 35077799573, 34817343035, 34556360269,
  34294853862, 34032820445, 33770256602, 33507158865, 33243523714, 32979341388, 32714614459, 32449339245, 32183512021, 31917128979,
  31650179797, 31382667034, 31114586726, 30845934817, 30576707199, 30306899697, 30036508068, 29765527995, 29493948164, 29221771048,
  28948992110, 28675606730, 28401610208, 28126997763, 27851852301, 27576242200, 27299986121, 27023093677, 26745544589, 26467333357,
  26188469768, 25908932734, 25628716461, 25347910067, 25066412358, 24784217154, 24501318179, 24217708996, 23933383049, 23648333660,
  23362571127, 23076071288, 22788827021, 22500831010, 22212093809, 21922589739, 21632311010, 21341268329, 21049434759, 20756859493,
  20463495672, 20169315041, 19874308594, 19578467053, 19281780922, 18984261311, 18685877309, 18386618634, 18086474746, 17785434764,
  17483510000, 17180666439, 16876892226, 16572175172, 16266537019, 15959948617, 15652344583, 15343765465, 15034184791, 14723565446,
  14411933289, 14099228160, 13785485483, 13470630862, 13154685499, 12837620602, 12519415349, 12200053829, 11879511769, 11557763692,
  11234790700, 10910569159, 10585074570, 10258283207, 9930162761, 9600709194, 9269867176, 8937604879, 8603888743, 8268683035,
  7931949560, 7593648539, 7253736416, 6912167766, 6568893250, 6223871422, 5877030418, 5528308439, 5177638458, 4824946952,
  4470153232, 4113168872, 3753895312, 3392226990, 3028032812, 2661171814, 2291481892, 1918773462, 1542824002, 1163361852,
  780055233, 392483680, 0]

private def c170_m0 : List Nat :=
[0, 291681528, 582757487, 873227808, 1163092423, 1452351264, 1741004263, 2029051352, 2316492463, 2603327529,
  2889556482, 3175179256, 3460195783, 3744605997, 4028409831, 4311607218, 4594198093, 4876182389, 5157560041, 5438330983,
  5718495150, 5998052476, 6277002896, 6555346346, 6833082761, 7110212077, 7386734229, 7662649153, 7937956786, 8212657064,
  8486749924, 8760235302, 9033113136, 9305383362, 9577045919, 9848100743, 10118547773, 10388386947, 10657618203, 10926241480,
  11194256717, 11461663852, 11728462825, 11994653575, 12260236042, 12525210166, 12789575887, 13053333145, 13316481881, 13579022035,
  13840953549, 14102276364, 14362990421, 14623095663, 14882592031, 15141479467, 15399757914, 15657427314, 15914487611, 16170938747,
  16426780666, 16682013312, 16936636628, 17190650559, 17444055048, 17696850041, 17949035482, 18200611317, 18451577490, 18701933948,
  18951680636, 19200817500, 19449344486, 19697261541, 19944568612, 20191265646, 20437352590, 20682829391, 20927695998, 21171952358,
  21415598419, 21658634130, 21901059440, 22142874297, 22384078651, 22624672451, 22864655647, 23104028189, 23342790026, 23580941110,
  23818481390, 24055410818, 24291729344, 24527436920, 24762533497, 24997019027, 25230893462, 25464156753, 25696808853, 25928849715,
  26160279291, 26391097535, 26621304399, 26850899837, 27079883802, 27308256248, 27536017129, 27763166398, 27989704010, 28215629920,
  28440944082, 28665646450, 28889736980, 29113215626, 29336082344, 29558337089, 29779979816, 30001010481, 30221429040, 30441235448,
  30660429662, 30879011638, 31096981332, 31314338701, 31531083701, 31747216289, 31962736422, 32177644057, 32391939152, 32605621663,
  32818691548, 33031148765, 33242993272, 33454225026, 33664843986, 33874850110, 34084243357, 34293023685, 34501191053, 34708745420,
  34915686746, 35122014989, 35327730109, 35532832066, 35737320820, 35941196331, 36144458559, 36347107465, 36549143009, 36750565153,
  36951373857, 37151569083, 37351150793, 37550118948, 37748473510, 37946214442, 38143341706, 38339855265, 38535755082, 38731041120,
  38925713343, 39119771714, 39313216198, 39506046759, 39698263361, 39889865969, 40080854549, 40271229066, 40460989485, 40650135773,
  40838667895, 41026585819, 41213889511, 41400578939, 41586654070, 41772114872, 41956961313, 42141193361, 42324810986, 42507814156,
  42690202841, 42871977011, 43053136636, 43233681686, 43413612132, 43592927946, 43771629099, 43949715562, 44127187308, 44304044310,
  44480286541, 44655913973, 44830926581, 45005324338, 45179107219, 45352275199, 45524828253, 45696766357, 45868089486, 46038797616,
  46208890725, 46378368789, 46547231786, 46715479693, 46883112489, 47050130152, 47216532661, 47382319995, 47547492134, 47712049059,
  47875990749, 48039317185, 48202028349, 48364124222, 48525604786, 48686470023, 48846719916, 49006354447, 49165373601, 49323777360,
  49481565709, 49638738632, 49795296114, 49951238140, 50106564696, 50261275767, 50415371339, 50568851399, 50721715933, 50873964928,
  51025598372, 51176616252, 51327018556, 51476805272, 51625976388, 51774531894, 51922471778, 52069796029, 52216504636, 52362597589,
  52508074878, 52652936493, 52797182424, 52940812662, 53083827196, 53226226018, 53368009119, 53509176489, 53649728119, 53789664001,
  53928984126, 54067688485, 54205777069, 54343249870, 54480106879, 54616348087, 54751973486, 54886983067, 55021376821, 55155154739,
  55288316812, 55420863031, 55552793387, 55684107870, 55814806471, 55944889179, 56074355984, 56203206876, 56331441844, 56459060876,
  56586063961, 56712451087, 56838222241, 56963377410, 57087916580, 57211839737, 57335146866, 57457837951, 57579912976, 57701371924,
  57822214778, 57942441521, 58062052135, 58181046602, 58299424904, 58417187022, 58534332938, 58650862633, 58766776089, 58882073287,
  58996754209, 59110818836, 59224267150, 59337099133, 59449314767, 59560914034, 59671896917, 59782263400, 59892013465, 60001147097,
  60109664279, 60217564997, 60324849235, 60431516979, 60537568216, 60643002932, 60747821115, 60852022753, 60955607834, 61058576348,
  61160928285, 61262663636, 61363782392, 61464284545, 61564170089, 61663439017, 61762091323, 61860127004, 61957546055, 62054348473,
  62150534256, 62246103403, 62341055914, 62435391789, 62529111029, 62622213637, 62714699616, 62806568970, 62897821704, 62988457825,
  63078477339, 63167880253, 63256666577, 63344836320, 63432389493, 63519326108, 63605646177, 63691349713, 63776436730, 63860907244,
  63944761272, 64027998830, 64110619936, 64192624609, 64274012869, 64354784737, 64434940234, 64514479382, 64593402205, 64671708727,
  64749398973, 64826472969, 64902930742, 64978772318, 65053997726, 65128606995, 65202600155, 65275977236, 65348738269, 65420883287,
  65492412322, 65563325407, 65633622576, 65703303864, 65772369306, 65840818939, 65908652798, 65975870921, 66042473345, 66108460108,
  66173831249, 66238586807, 66302726821, 66366251330, 66429160375, 66491453996, 66553132234, 66614195129, 66674642722, 66734475055,
  66793692168, 66852294103, 66910280901, 66967652604, 67024409253, 67080550888, 67136077551, 67190989283, 67245286124, 67298968114,
  67352035294, 67404487703, 67456325380, 67507548363, 67558156690, 67608150399, 67657529527, 67706294109, 67754444181, 67801979777,
  67848900930, 67895207673, 67940900037, 67985978052, 68030441747, 68074291150, 68117526287, 68160147183, 68202153862, 68243546345,
  68284324652, 68324488802, 68364038811, 68402974694, 68441296463, 68479004128, 68516097698, 68552577178, 68588442571, 68623693878,
  68658331097, 68692354223, 68725763248, 68758558162, 68790738950, 68822305594, 68853258074, 68883596364, 68913320437, 68942430259,
  68970925794, 68998807000, 69026073832, 69052726239, 69078764166, 69104187551, 69128996328, 69153190424, 69176769761, 69199734253,
  69222083809, 69243818329, 69264937707, 69285441827, 69305330566, 69324603789, 69343261373, 69361303203, 69378729175, 69395539197,
  69411733187, 69427311070, 69442272781, 69456618261, 69470347460, 69483460336, 69495956854, 69507836987, 69519100716, 69529748028,
  69539778918, 69549193388, 69557991446, 69566173106, 69573738389, 69580687324, 69587019943, 69592736286, 69597836398, 69602320330,
  69606188138, 69609439886, 69612075642, 69614095480, 69615499477, 69616287716, 69616460285, 69616017276, 69614958785, 69613284913,
  69610995764, 69608091447, 69604572074, 69600437762, 69595688629, 69590324799, 69584346398, 69577753556, 69570546406, 69562725083,
  69554289726, 69545240475, 69535577475, 69525300873, 69514410816, 69502907455, 69490790941, 69478061428, 69464719071, 69450764028,
  69436196458, 69421016520, 69405224375, 69388820184, 69371804111, 69354176320, 69335936974, 69317086238, 69297624277, 69277551257,
  69256867342, 69235572698, 69213667489, 69191151880, 69168026035, 69144290117, 69119944289, 69094988713, 69069423549, 69043248957,
  69016465095, 68989072120, 68961070186, 68932459447, 68903240054, 68873412156, 68842975904, 68811931451, 68780278947, 68748018539,
  68715150372, 68681674585, 68647591316, 68612900699, 68577602862, 68541697934, 68505186039, 68468067296, 68430341819, 68392009718,
  68353071098, 68313526057, 68273374690, 68232617085, 68191253325, 68149283487, 68106707642, 68063525854, 68019738182, 67975344677,
  67930345385, 67884740345, 67838529589, 67791713143, 67744291024, 67696263241, 67647629795, 67598390678, 67548545874, 67498095358,
  67447039095, 67395377041, 67343109141, 67290235333, 67236755541, 67182669681, 67127977657, 67072679364, 67016774683, 66960263483,
  66903145623, 66845420946, 66787089284, 66728150455, 66668604265, 66608450503, 66547688944, 66486319349, 66424341463, 66361755014,
  66298559715, 66234755260, 66170341326, 66105317572, 66039683638, 65973439144, 65906583689, 65839116852, 65771038191, 65702347240,
  65633043510, 65563126487, 65492595631, 65421450376, 65349690128, 65277314263, 65204322127, 65130713035, 65056486267, 64981641069,
  64906176649, 64830092177, 64753386779, 64676059539, 64598109492, 64519535624, 64440336867, 64360512095, 64280060118, 64198979676,
  64117269436, 64034927977, 63951953786, 63868345240, 63784100584, 63699221278, 63613708764, 63527564828, 63440791405, 63353389863,
  63265361551, 63176707776, 63087429850, 62997529067, 62907006701, 62815864010, 62724102205, 62631722506, 62538726113, 62445114208,
  62350887954, 62256048469, 62160596825, 62064534129, 61967861524, 61870580025, 61772690601, 61674194311, 61575092169, 61475385196,
  61375074537, 61274161119, 61172645820, 61070529530, 60967813175, 60864497606, 60760583653, 60656072127, 60550963820, 60445259504,
  60338959963, 60232065959, 60124578206, 60016497397, 59907824237, 59798559410, 59688703643, 59578257580, 59467221750, 59355596725,
  59243383057, 59130581828, 59017193089, 58903217362, 58788655148, 58673506928, 58557773162, 58441454288, 58324550724, 58207062865,
  58088991050, 57970335632, 57851096942, 57731275288, 57610870956, 57489884211, 57368315257, 57246164313, 57123431576, 57000117217,
  56876221387, 56751744173, 56626685677, 56501045977, 56374825128, 56248023159, 56120640074, 55992675854, 55864130452, 55735003757,
  55605295672, 55475006074, 55344134814, 55212681716, 55080646576, 54948029679, 54814831712, 54681052290, 54546691088, 54411747661,
  54276221537, 54140112303, 54003419424, 53866142335, 53728280998, 53589834780, 53450803016, 53311185006, 53170980018, 53030187286,
  52888806007, 52746835446, 52604274728, 52461122942, 52317379139, 52173042438, 52028111812, 51882586194, 51736464586, 51589745838,
  51442429096, 51294513235, 51145996970, 50996878971, 50847157861, 50696832215, 50545900683, 50394361739, 50242213807, 50089455257,
  49936084405, 49782099644, 49627499175, 49472281141, 49316443623, 49159984842, 49002902857, 48845195355, 48686860274, 48527895408,
  48368298347, 48208066845, 48047198317, 47885690401, 47723540311, 47560745402, 47397302874, 47233209823, 47068463266, 46903060096,
  46736997074, 46570270868, 46402878027, 46234814975, 46066078019, 45896663295, 45726566940, 45555784787, 45384312505, 45212145592,
  45039279361, 44865708928, 44691429203, 44516434870, 44340720375, 44164279906, 43987107441, 43809196571, 43630540558, 43451132310,
  43270964343, 43090028740, 42908317110, 42725820528, 42542529500, 42358433813, 42173522481, 41987783625, 41801204316, 41613770381,
  41425466122, 41236273959, 41046173901, 40855141889, 40663722076, 40471912722, 40279773666, 40087332154, 39894493764, 39701256694,
  39507614856, 39313570674, 39119122289, 38924267820, 38729005368, 38533328624, 38337240040, 38140737656, 37943819489, 37746483538,
  37548723258, 37350532018, 37151916862, 36952884916, 36753415568, 36553501961, 36353160641, 36152384717, 35951176727, 35749558362,
  35547493846, 35344976035, 35142007421, 34938595431, 34734727860, 34530402278, 34325616217, 34120367199, 33914652704, 33708475286,
  33501832397, 33294716283, 33087124288, 32879059000, 32670517730, 32461508399, 32252017624, 32042026419, 31831542722, 31620563650,
  31409179895, 31197217154, 30984755711, 30771792550, 30558324615, 30344348809, 30129861990, 29914860973, 29699342529, 29483297479,
  29266728408, 29049631943, 28832004665, 28613843102, 28395143731, 28175896787, 27956104838, 27735764199, 27514871141, 27293421852,
  27071406005, 26848826156, 26625678337, 26401958487, 26177662494, 25952786178, 25727325292, 25501275515, 25274625527, 25047377798,
  24819527784, 24591070861, 24362002324, 24132317386, 23902098948, 23671415383, 23440085346, 23208118445, 22975494394, 22742207687,
  22508268105, 22273654554, 22038361234, 21802477255, 21565901418, 21328627535, 21090649323, 20851960337, 20612554014, 20372423668,
  20131579590, 19889997608, 19647670593, 19404591220, 19160770035, 18916181349, 18670817362, 18424688772, 18177768632, 17930106125,
  17681654380, 17432385132, 17182289363, 16931357784, 16679580887, 16426969769, 16173493505, 15919141801, 15663904103, 15407769515,
  15150749334, 14892809530, 14633938231, 14374123232, 14113386257, 13851698137, 13588993471, 13325312787, 13060629592, 12794906749,
  12528170095, 12260359445, 11991510199, 11721547936, 11450493828, 11178319056, 10905002765, 10630529014, 10354873495, 10078010695,
  9799921678, 9520582769, 9239969425, 8958057876, 8674815761, 8390238991, 8104272178, 7816883432, 7528039129, 7237703463,
  6945838162, 6652403361, 6357355412, 6060648787, 5762234034, 5462069581, 5160083425, 4856213608, 4550392924, 4242547645,
  3932596847, 3620451828, 3306013701, 2989176515, 2669808699, 2347768690, 2022893618, 1694992875, 1363842507, 1029168706,
  690636111, 347817094, 0]

private def c170_out : List Nat :=
[0, 287802582, 575004474, 861605644, 1147606062, 1433005697, 1717804517, 2002002492, 2285599591, 2568595783,
  2850991037, 3132785323, 3413978610, 3694570868, 3974562066, 4253952175, 4532741164, 4810929003, 5088515662, 5365501111,
  5641885320, 5917668260, 6192849900, 6467430212, 6741409166, 7014786733, 7287562883, 7559737587, 7831310816, 8102282542,
  8372652735, 8642421367, 8911588409, 9180153832, 9448117608, 9715479709, 9982240107, 10248398773, 10513955679, 10778910798,
  11043264102, 11307015563, 11570165153, 11832712845, 12094658612, 12356002426, 12616744260, 12876884088, 13136421882, 13395357616,
  13653691263, 13911422797, 14168552191, 14425079419, 14681004454, 14936327271, 15191047844, 15445166147, 15698682154, 15951595840,
  16203907179, 16455616146, 16706722716, 16957226863, 17207128563, 17456427791, 17705124523, 17953218733, 18200710398, 18447599493,
  18693885994, 18939569877, 19184651118, 19429129693, 19673005578, 19916278750, 20158949186, 20401016862, 20642481755, 20883343842,
  21123603100, 21363259506, 21602313037, 21840763671, 22078611386, 22315856159, 22552497968, 22788536790, 23023972604, 23258805388,
  23493035120, 23726661778, 23959685341, 24192105787, 24423923095, 24655137244, 24885748212, 25115755978, 25345160522, 25573961822,
  25802159857, 26029754607, 26256746051, 26483134169, 26708918939, 26934100342, 27158678357, 27382652963, 27606024140, 27828791868,
  28050956127, 28272516896, 28493474155, 28713827884, 28933578063, 29152724672, 29371267691, 29589207099, 29806542877, 30023275005,
  30239403462, 30454928229, 30669849286, 30884166613, 31097880190, 31310989997, 31523496014, 31735398221, 31946696599, 32157391128,
  32367481788, 32576968559, 32785851421, 32994130355, 33201805342, 33408876361, 33615343394, 33821206420, 34026465420, 34231120375,
  34435171266, 34638618073, 34841460776, 35043699357, 35245333797, 35446364076, 35646790176, 35846612077, 36045829761, 36244443209,
  36442452402, 36639857322, 36836657950, 37032854268, 37228446258, 37423433901, 37617817180, 37811596076, 38004770572, 38197340650,
  38389306292, 38580667481, 38771424199, 38961576430, 39151124156, 39340067361, 39528406027, 39716140138, 39903269678, 40089794631,
  40275714980, 40461030709, 40645741803, 40829848246, 41013350023, 41196247118, 41378539517, 41560227204, 41741310166, 41921788387,
  42101661853, 42280930551, 42459594466, 42637653585, 42815107895, 42991957382, 43168202034, 43343841837, 43518876779, 43693306848,
  43867132032, 44040352319, 44212967697, 44384978155, 44556383682, 44727184267, 44897379900, 45066970570, 45235956267, 45404336981,
  45572112702, 45739283421, 45905849129, 46071809816, 46237165475, 46401916096, 46566061672, 46729602194, 46892537655, 47054868048,
  47216593365, 47377713600, 47538228745, 47698138794, 47857443741, 48016143580, 48174238305, 48331727911, 48488612392, 48644891743,
  48800565960, 48955635037, 49110098971, 49263957757, 49417211391, 49569859869, 49721903187, 49873341342, 50024174331, 50174402151,
  50324024799, 50473042272, 50621454567, 50769261682, 50916463615, 51063060363, 51209051924, 51354438297, 51499219479, 51643395469,
  51786966265, 51929931866, 52072292269, 52214047474, 52355197479, 52495742282, 52635681882, 52775016278, 52913745468, 53051869451,
  53189388225, 53326301788, 53462610139, 53598313276, 53733411198, 53867903902, 54001791386, 54135073648, 54267750685, 54399822494,
  54531289072, 54662150416, 54792406523, 54922057389, 55051103009, 55179543379, 55307378494, 55434608348, 55561232936, 55687252251,
  55812666286, 55937475034, 56061678487, 56185276636, 56308269472, 56430656984, 56552439162, 56673615994, 56794187467, 56914153569,
  57033514286, 57152269604, 57270419509, 57387963985, 57504903018, 57621236592, 57736964692, 57852087302, 57966604405, 58080515986,
  58193822029, 58306522517, 58418617434, 58530106764, 58640990491, 58751268600, 58860941074, 58970007898, 59078469057, 59186324536,
  59293574320, 59400218395, 59506256747, 59611689362, 59716516228, 59820737331, 59924352659, 60027362201, 60129765945, 60231563881,
  60332755998, 60433342287, 60533322739, 60632697345, 60731466098, 60829628991, 60927186018, 61024137172, 61120482449, 61216221845,
  61311355356, 61405882979, 61499804712, 61593120554, 61685830504, 61777934563, 61869432732, 61960325012, 62050611406, 62140291917,
  62229366550, 62317835310, 62405698202, 62492955233, 62579606411, 62665651744, 62751091240, 62835924910, 62920152764, 63003774814,
  63086791073, 63169201553, 63251006268, 63332205233, 63412798463, 63492785974, 63572167783, 63650943908, 63729114368, 63806679181,
  63883638368, 63959991949, 64035739945, 64110882379, 64185419273, 64259350650, 64332676534, 64405396950, 64477511923, 64549021479,
  64619925644, 64690224445, 64759917910, 64829006067, 64897488944, 64965366571, 65032638977, 65099306192, 65165368247, 65230825172,
  65295676999, 65359923759, 65423565484, 65486602205, 65549033956, 65610860768, 65672082674, 65732699707, 65792711900, 65852119285,
  65910921896, 65969119765, 66026712925, 66083701408, 66140085247, 66195864474, 66251039122, 66305609221, 66359574804, 66412935901,
  66465692543, 66517844759, 66569392580, 66620336034, 66670675149, 66720409953, 66769540473, 66818066734, 66865988762, 66913306581,
  66960020213, 67006129681, 67051635006, 67096536207, 67140833302, 67184526309, 67227615243, 67270100117, 67311980945, 67353257736,
  67393930500, 67433999244, 67473463973, 67512324690, 67550581396, 67588234089, 67625282766, 67661727421, 67697568045, 67732804627,
  67767437153, 67801465606, 67834889966, 67867710209, 67899926310, 67931538238, 67962545960, 67992949438, 68022748631, 68051943494,
  68080533977, 68108520026, 68135901583, 68162678584, 68188850960, 68214418636, 68239381534, 68263739567, 68287492643, 68310640664,
  68333183525, 68355121113, 68376453307, 68397179978, 68417300989, 68436816192, 68455725449, 68474028631, 68491725620, 68508816310,
  68525300604, 68541178412, 68556449653, 68571114254, 68585172150, 68598623283, 68611467603, 68623705067, 68635335640, 68646359293,
  68656776005, 68666585761, 68675788552, 68684384377, 68692373240, 68699755152, 68706530130, 68712698196, 68718259377, 68723213708,
  68727561227, 68731301980, 68734436018, 68736963396, 68738884174, 68740198417, 68740906195, 68741007582, 68740502655, 68739391497,
  68737674193, 68735350833, 68732421511, 68728886325, 68724745375, 68719998764, 68714646600, 68708688994, 68702126060, 68694957913,
  68687184672, 68678806458, 68669823397, 68660235616, 68650043242, 68639246406, 68627845239, 68615839876, 68603230452, 68590017104,
  68576199970, 68561779190, 68546754904, 68531127254, 68514896383, 68498062433, 68480625548, 68462585872, 68443943550, 68424698725,
  68404851543, 68384402147, 68363350682, 68341697291, 68319442117, 68296585302, 68273126988, 68249067316, 68224406425, 68199144453,
  68173281538, 68146817814, 68119753416, 68092088475, 68063823121, 68034957482, 68005491687, 67975425867, 67944760151, 67913494665,
  67881629532, 67849164870, 67816100795, 67782437418, 67748174847, 67713313189, 67677852546, 67641793015, 67605134689, 67567877655,
  67530021997, 67491567791, 67452515110, 67412864021, 67372614584, 67331766855, 67290320882, 67248276709, 67205634371, 67162393899,
  67118555315, 67074118637, 67029083876, 66983451035, 66937220110, 66890391087, 66842963945, 66794938654, 66746315177, 66697093466,
  66647273464, 66596855105, 66545838313, 66494223003, 66442009078, 66389196431, 66335784945, 66281774492, 66227164932, 66171956112,
  66116147868, 66059740022, 66002732384, 65945124750, 65886916903, 65828108611, 65768699628, 65708689692, 65648078526, 65586865837,
  65525051315, 65462634633, 65399615447, 65335993393, 65271768089, 65206939133, 65141506103, 65075468557, 65008826030, 64941578035,
  64873724060, 64805263571, 64736196005, 64666520775, 64596237265, 64525344830, 64453842795, 64381730452, 64309007061, 64235671845,
  64161723992, 64087162649, 64011986922, 63936195872, 63859788514, 63782763813, 63705120679, 63626857964, 63547974457, 63468468878,
  63388339871, 63307585995, 63226205715, 63144197387, 63061559235, 62978292683, 62894399136, 62809880343, 62724738202, 62638974046,
  62552589188, 62465584898, 62377962454, 62289723114, 62200868118, 62111398688, 62021316001, 61930621241, 61839315575, 61747400151,
  61654876098, 61561744501, 61468006398, 61373662863, 61278715005, 61183163807, 61087010204, 60990255224, 60892899848, 60794945067,
  60696391992, 60597241518, 60497494492, 60397151773, 60296214256, 60194682760, 60092558084, 59989841010, 59886532299, 59782632693,
  59678142944, 59573063786, 59467395903, 59361139958, 59254296627, 59146866564, 59038850468, 58930248954, 58821062522, 58711291716,
  58600937059, 58489999605, 58378479376, 58266376867, 58153692552, 58040426884, 57926580296, 57812153198, 57697145981, 57581559013,
  57465392607, 57348647089, 57231322763, 57113419912, 56994938796, 56875879652, 56756242660, 56636028013, 56515235882, 56393866414,
  56271919733, 56149395902, 56026294998, 55902617074, 55778362160, 55653530261, 55528121358, 55402135405, 55275572334, 55148432008,
  55020714307, 54892419084, 54763546166, 54634095354, 54504066422, 54373459632, 54242275647, 54110514059, 53978174520, 53845256564,
  53711759695, 53577683479, 53443027359, 53307790747, 53171973583, 53035575213, 52898594950, 52761032073, 52622885829, 52484155429,
  52344840051, 52204938937, 52064451192, 51923375884, 51781712044, 51639458771, 51496615016, 51353179693, 51209151784, 51064530119,
  50919313823, 50773501751, 50627092600, 50480085019, 50332477612, 50184268936, 50035457620, 49886042119, 49736020838, 49585392129,
  49434154289, 49282305692, 49129844521, 48976768900, 48823076892, 48668766700, 48513836365, 48358283555, 48202106191, 48045302049,
  47887868701, 47729803884, 47571104995, 47411769655, 47251795060, 47091178548, 46929917303, 46768008402, 46605448847, 46442235514,
  46278365146, 46113834396, 45948639795, 45782777753, 45616244558, 45449036332, 45281149195, 45112578963, 44943321291, 44773371660,
  44602725368, 44431377515, 44259322995, 44086556476, 43913072390, 43738864909, 43563927997, 43388255228, 43211839851, 43034674758,
  42856752450, 42678064996, 42498603989, 42318360491, 42137324992, 41955487266, 41772836312, 41589360238, 41405046099, 41219879709,
  41033845356, 40846925446, 40659099974, 40470344867, 40281201959, 40091669510, 39901807359, 39711642752, 39521081268, 39330121104,
  39138756171, 38946988894, 38754817414, 38562239851, 38369254304, 38175854466, 37982042788, 37787817309, 37593176048, 37398117003,
  37202633628, 37006719294, 36810381043, 36613626002, 36416433560, 36218796858, 36020732443, 35822233424, 35623302340, 35423960880,
  35224173269, 35023932363, 34823240654, 34622105569, 34420514903, 34218466226, 34015957070, 33812984957, 33609547367, 33405646855,
  33201280871, 32996441662, 32791126572, 32585338189, 32379073825, 32172341399, 31965127530, 31757413230, 31549206439, 31340504272,
  31131397423, 30921711588, 30711527050, 30500840794, 30289649765, 30077950864, 29865740950, 29653016838, 29439775299, 29226007155,
  29011714989, 28796895430, 28581545057, 28365660400, 28149237935, 27932267897, 27714752854, 27496689121, 27278072969, 27058900585,
  26839161644, 26618858701, 26397987787, 26176544843, 25954525756, 25731926346, 25508742365, 25284969493, 25060596411, 24835625587,
  24610052478, 24383872460, 24157080828, 23929672795, 23701731262, 23473324602, 23244271471, 23014581475, 22784234329, 22553224528,
  22321561852, 22089225207, 21856208792, 21622601719, 21388302787, 21153305809, 20917604502, 20681192421, 20444063003, 20206209563,
  19967642390, 19728337314, 19488287205, 19247484738, 19005940458, 18763628677, 18520541595, 18276689911, 18032046677, 17786661075,
  17540486236, 17293493893, 17045675030, 16797020357, 16547520365, 16297186152, 16045986794, 15793911996, 15540951203, 15287093521,
  15032350246, 14776687348, 14520092955, 14262554861, 14004094791, 13744683577, 13484255816, 13222852037, 12960445747, 12696999809,
  12432540060, 12167006316, 11900433976, 11632748618, 11363971416, 11094073549, 10823034164, 10550837319, 10277458706, 10002872811,
  9727060700, 9449998697, 9171662259, 8892027615, 8611062406, 8328762541, 8045072634, 7759960794, 7473393397, 7185334637,
  6895746242, 6604588346, 6311817303, 6017387583, 5721249736, 5423362189, 5123652938, 4822060027, 4518516248, 4212947875,
  3905273982, 3595405868, 3283244647, 2968684367, 2651593456, 2331830352, 2009232186, 1683608348, 1354734886, 1022337990,
  686082300, 345540188, 0]

private def c171_out : List Nat :=
[0, 284677799, 568759857, 852246163, 1135136704, 1417431468, 1699130442, 1980233615, 2260740974, 2540652508,
  2819968204, 3098688050, 3376812034, 3654340145, 3931272370, 4207608697, 4483349115, 4758493612, 5033042175, 5306994794,
  5580351456, 5853112150, 6125276864, 6396845587, 6667818307, 6938195012, 7207975691, 7477160333, 7745748926, 8013741459,
  8281137921, 8547938300, 8814142586, 9079750767, 9344762832, 9609178770, 9872998570, 10136222221, 10398849713, 10660881034,
  10922316174, 11183155122, 11443397868, 11703044400, 11962094709, 12220548784, 12478406614, 12735668189, 12992333499, 13248402533,
  13503875282, 13758751735, 14013031882, 14266715714, 14519803220, 14772294391, 15024189216, 15275487686, 15526189791, 15776295522,
  16025804869, 16274717823, 16523034374, 16770754513, 17017878231, 17264405518, 17510336366, 17755670765, 18000408706, 18244550180,
  18488095178, 18731043692, 18973395712, 19215151230, 19456310238, 19696872726, 19936838686, 20176208110, 20414980989, 20653157315,
  20890737079, 21127720274, 21364106890, 21599896920, 21835090356, 22069687189, 22303687412, 22537091016, 22769897994, 23002108337,
  23233722038, 23464739089, 23695159482, 23924983209, 24154210262, 24382840634, 24610874316, 24838311301, 25065151582, 25291395150,
  25517041998, 25742092118, 25966545502, 26190402143, 26413662032, 26636325162, 26858391525, 27079861114, 27300733920, 27521009935,
  27740689152, 27959771562, 28178257157, 28396145930, 28613437872, 28830132975, 29046231230, 29261732630, 29476637166, 29690944830,
  29904655613, 30117769507, 30330286504, 30542206595, 30753529771, 30964256024, 31174385345, 31383917726, 31592853158, 31801191632,
  32008933140, 32216077673, 32422625222, 32628575778, 32833929332, 33038685876, 33242845401, 33446407897, 33649373356, 33851741770,
  34053513129, 34254687424, 34455264647, 34655244789, 34854627841, 35053413794, 35251602640, 35449194369, 35646188973, 35842586444,
  36038386772, 36233589949, 36428195967, 36622204817, 36815616491, 37008430980, 37200648276, 37392268371, 37583291256, 37773716924,
  37963545366, 38152776575, 38341410542, 38529447260, 38716886721, 38903728918, 39089973843, 39275621489, 39460671848, 39645124914,
  39828980679, 40012239137, 40194900280, 40376964102, 40558430597, 40739299758, 40919571579, 41099246053, 41278323175, 41456802939,
  41634685339, 41811970370, 41988658026, 42164748302, 42340241193, 42515136694, 42689434800, 42863135507, 43036238810, 43208744705,
  43380653188, 43551964255, 43722677903, 43892794127, 44062312925, 44231234293, 44399558228, 44567284727, 44734413788, 44900945408,
  45066879584, 45232216315, 45396955599, 45561097433, 45724641817, 45887588748, 46049938226, 46211690250, 46372844818, 46533401930,
  46693361585, 46852723783, 47011488524, 47169655807, 47327225633, 47484198002, 47640572914, 47796350370, 47951530370, 48106112915,
  48260098007, 48413485646, 48566275834, 48718468571, 48870063860, 49021061702, 49171462098, 49321265050, 49470470560, 49619078630,
  49767089262, 49914502458, 50061318221, 50207536552, 50353157453, 50498180927, 50642606976, 50786435602, 50929666807, 51072300594,
  51214336965, 51355775922, 51496617467, 51636861602, 51776508329, 51915557649, 52054009565, 52191864078, 52329121190, 52465780902,
  52601843215, 52737308130, 52872175647, 53006445768, 53140118492, 53273193819, 53405671750, 53537552283, 53668835417, 53799521151,
  53929609484, 54059100413, 54187993935, 54316290047, 54443988746, 54571090027, 54697593886, 54823500317, 54948809314, 55073520870,
  55197634978, 55321151630, 55444070816, 55566392527, 55688116751, 55809243478, 55929772695, 56049704390, 56169038551, 56287775163,
  56405914213, 56523455687, 56640399571, 56756745849, 56872494507, 56987645530, 57102198903, 57216154610, 57329512637, 57442272968,
  57554435587, 57666000480, 57776967631, 57887337026, 57997108650, 58106282488, 58214858526, 58322836749, 58430217144, 58536999698,
  58643184397, 58748771229, 58853760181, 58958151242, 59061944400, 59165139643, 59267736962, 59369736346, 59471137786, 59571941273,
  59672146799, 59771754355, 59870763935, 59969175532, 60066989140, 60164204754, 60260822369, 60356841981, 60452263586, 60547087182,
  60641312767, 60734940340, 60827969900, 60920401447, 61012234983, 61103470509, 61194108027, 61284147540, 61373589052, 61462432567,
  61550678091, 61638325630, 61725375191, 61811826781, 61897680408, 61982936081, 62067593810, 62151653606, 62235115479, 62317979442,
  62400245507, 62481913687, 62562983996, 62643456449, 62723331061, 62802607849, 62881286829, 62959368018, 63036851434, 63113737095,
  63190025021, 63265715232, 63340807748, 63415302589, 63489199778, 63562499336, 63635201286, 63707305651, 63778812454, 63849721720,
  63920033473, 63989747738, 64058864540, 64127383906, 64195305861, 64262630433, 64329357648, 64395487533, 64461020115, 64525955422,
  64590293482, 64654034323, 64717177973, 64779724460, 64841673812, 64903026057, 64963781224, 65023939341, 65083500436, 65142464536,
  65200831670, 65258601865, 65315775148, 65372351546, 65428331086, 65483713794, 65538499695, 65592688815, 65646281179, 65699276810,
  65751675732, 65803477968, 65854683540, 65905292469, 65955304775, 66004720478, 66053539596, 66101762146, 66149388144, 66196417606,
  66242850544, 66288686972, 66333926900, 66378570338, 66422617293, 66466067772, 66508921780, 66551179319, 66592840390, 66633904992,
  66674373121, 66714244773, 66753519939, 66792198610, 66830280774, 66867766415, 66904655516, 66940948056, 66976644012, 67011743358,
  67046246063, 67080152095, 67113461418, 67146173992, 67178289773, 67209808713, 67240730761, 67271055860, 67300783951, 67329914968,
  67358448841, 67386385495, 67413724850, 67440466819, 67466611311, 67492158227, 67517107463, 67541458908, 67565212443, 67588367941,
  67610925268, 67632884280, 67654244824, 67675006756, 67695169941, 67714734252, 67733699574, 67752065803, 67769832842, 67787000604,
  67803569008, 67819537981, 67834907459, 67849677383, 67863847703, 67877418375, 67890389362, 67902760634, 67914532168, 67925703947,
  67936275961, 67946248205, 67955620680, 67964393394, 67972566359, 67980139594, 67987113123, 67993486975, 67999261185, 68004435793,
  68009010845, 68012986391, 68016362485, 68019139186, 68021316558, 68022894669, 68023873589, 68024253394, 68024034163, 68023215979,
  68021798928, 68019783099, 68017168585, 68013955482, 68010143889, 68005733909, 68000725647, 67995119209, 67988914706, 67982112249,
  67974711956, 67966713942, 67958118327, 67948925230, 67939134774, 67928747083, 67917762282, 67906180497, 67894001856, 67881226489,
  67867854525, 67853886094, 67839321328, 67824160359, 67808403319, 67792050341, 67775101557, 67757557101, 67739417105, 67720681701,
  67701351022, 67681425198, 67660904361, 67639788641, 67618078167, 67595773068, 67572873470, 67549379499, 67525291280, 67500608935,
  67475332585, 67449462348, 67422998342, 67395940682, 67368289483, 67340044864, 67311206941, 67281775826, 67251751628, 67221134452,
  67189924401, 67158121573, 67125726062, 67092737961, 67059157359, 67024984339, 66990218981, 66954861359, 66918911542, 66882369593,
  66845235572, 66807509531, 66769191518, 66730281574, 66690779735, 66650686030, 66610000481, 66568723105, 66526853911, 66484392904,
  66441340080, 66397695430, 66353458935, 66308630569, 66263210297, 66217198076, 66170593855, 66123397574, 66075609162, 66027228540,
  65978255620, 65928690302, 65878532478, 65827782027, 65776438820, 65724502716, 65671973561, 65618851191, 65565135429, 65510826086,
  65455922959, 65400425831, 65344334474, 65287648644, 65230368083, 65172492517, 65114021658, 65054955202, 64995292827, 64935034196,
  64874178952, 64812726722, 64750677113, 64688029713, 64624784089, 64560939789, 64496496339, 64431453242, 64365809977, 64299565999,
  64232720739, 64165273599, 64097223956, 64028571156, 63959314516, 63889453321, 63818986824, 63747914241, 63676234753, 63603947502,
  63531051587, 63457546065, 63383429946, 63308702190, 63233361704, 63157407337, 63080837876, 63003652039, 62925848469, 62847425725,
  62768382274, 62688716473, 62608426550, 62527513897, 62445979888, 62363825879, 62281053567, 62197664799, 62113660860, 62029043015,
  61943812488, 61857970508, 61771518288, 61684457021, 61596787883, 61508512007, 61419630532, 61330144579, 61240055252, 61149363637,
  61058070774, 60966177659, 60873685323, 60780594833, 60686907129, 60592623106, 60497743750, 60402270000, 60306202806, 60209543238,
  60112292152, 60014450356, 59916018667, 59816997943, 59717388965, 59617192493, 59516409271, 59415040023, 59313085453, 59210546278,
  59107423194, 59003716848, 58899427868, 58794556894, 58689104546, 58583071486, 58476458295, 58369265439, 58261493427, 58153142750,
  58044214425, 57934708444, 57824625269, 57713965341, 57602729082, 57490916891, 57378529149, 57265566214, 57152028424, 57037916061,
  56923229420, 56807968776, 56692134381, 56575726467, 56458745242, 56341190856, 56223063474, 56104363239, 55985090270, 55865244663,
  55744826454, 55623835693, 55502272407, 55380136599, 55257428248, 55134147308, 55010293709, 54885867356, 54760868089, 54635295762,
  54509150205, 54382431221, 54255138586, 54127272050, 53998831850, 53869818620, 53740231931, 53610071412, 53479336575, 53348026905,
  53216141944, 53083681116, 52950643813, 52817029952, 52682838859, 52548069828, 52412722119, 52276794959, 52140287543, 52003199030,
  51865528644, 51727275472, 51588438566, 51449016939, 51309009673, 51168415705, 51027233931, 50885463318, 50743102680, 50600151126,
  50456607497, 50312470474, 50167738694, 50022410747, 49876485176, 49729960598, 49582835456, 49435108143, 49286776999, 49137840310,
  48988296439, 48838143558, 48687379782, 48536003164, 48384011896, 48231404011, 48078177170, 47924329284, 47769858123, 47614761253,
  47459036403, 47302680965, 47145692553, 46988068360, 46829805719, 46670901810, 46511353707, 46351158409, 46190312790, 46028813593,
  45866657468, 45703840949, 45540360444, 45376212245, 45211392475, 45045897256, 44879722409, 44712863594, 44545316298, 44377075826,
  44208137287, 44038495584, 43868145396, 43697081166, 43525297081, 43352787118, 43179544869, 43005563601, 42830836227, 42655355270,
  42479112825, 42302100512, 42124309424, 41945730086, 41766352308, 41586165133, 41405156714, 41223314161, 41040623347, 40857068629,
  40672632492, 40487295024, 40301032267, 40114383441, 39927346814, 39739920646, 39552164776, 39364106450, 39175651246, 38986797362,
  38797538710, 38607877714, 38417812515, 38227341232, 38036461966, 37845168408, 37653463010, 37461343812, 37268808831, 37075856066,
  36882478972, 36688670919, 36494438949, 36299790189, 36104704028, 35909173607, 35713215473, 35516822735, 35319997931, 35122762752,
  34925081422, 34726946797, 34528361369, 34329332565, 34129848180, 33929905784, 33729502909, 33528637077, 33327305768, 33125511536,
  32923251833, 32720518905, 32517310096, 32313627994, 32109469910, 31904843765, 31699736176, 31494128157, 31288027646, 31081431760,
  30874431191, 30666851636, 30458773379, 30250193404, 30041108656, 29831516036, 29621412403, 29410794572, 29199659314, 28987997450,
  28775811565, 28563098287, 28349854195, 28136075818, 27921759634, 27706895876, 27491487113, 27275529660, 27059019788, 26841953685,
  26624321024, 26406124361, 26187359728, 25968023064, 25748110257, 25527617128, 25306539428, 25084872837, 24862606035, 24639741492,
  24416274664, 24192200927, 23967515576, 23742213824, 23516378572, 23290078193, 23063131342, 22835547627, 22607306762, 22378403241,
  22148846845, 21918616480, 21687706346, 21456205553, 21224012902, 20991122205, 20757527179, 20523221379, 20288198242, 20052451082,
  19815990190, 19578791395, 19340847566, 19102151379, 18862713380, 18622507880, 18381527079, 18139781675, 17897244721, 17653965400,
  17409896841, 17165010779, 16919298196, 16672749803, 16425356092, 16177128160, 15928035083, 15678066566, 15427212054, 15175460652,
  14922823657, 14669267039, 14414778926, 14159347113, 13902993324, 13645688390, 13387366910, 13128069412, 12867769403, 12606429746,
  12344076278, 12080648814, 11816182754, 11550603677, 11283932755, 11016141169, 10747208064, 10477117499, 10205845166, 9933365552,
  9659659721, 9384703998, 9108473840, 8830945477, 8552086548, 8271892964, 7990309337, 7707303778, 7422842661, 7136890182,
  6849408067, 6560356452, 6269691689, 5977368250, 5683336684, 5387555418, 5089952448, 4790465817, 4489028319, 4185566227,
  3879998615, 3572236782, 3262181841, 2949727841, 2634743211, 2317086388, 1996594502, 1673076945, 1346309763, 1016019148,
  681869739, 343433908, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 952 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 822 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117651225 118563250 1000000 tailC_130_1024 822 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 744857166844 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    744857166844 * 912025 ^ 300 ≤ 1 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 952, (runPrimalTours 952 130 1024 300 (gsInitList180 952)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 952) (b := 130) (epsP := 1024) (s_sub_b := 822) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117651225) (bp := 118563250) (p := 912025) (q := 1000000)
    (D := 1000000000) (A := 744857166844) (B := 1) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 952 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 782) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 952 170 44000 5 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 782) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 952 170 44000 19 u130 = c170_out := by
  have ha0 : runPrimalTours 952 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 952 170 44000 19 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 952 170 44000 t u130) (show (19 : Nat) = 14 + 5 from rfl)).trans
      ((runPrimalTours_add 952 170 44000 14 5 u130).trans
        ((congrArg (runPrimalTours 952 170 44000 5) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 952 171 44000 8 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 781) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 952 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 952 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 283376998 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 952 W14_D_FIN W14_EPS_172 (runCone 952 w14OuterCone c171_out) = 283376998 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 283376998 D24 (46531911 * 46531911) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 952 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 952 952 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 952 952 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 952, (gsSchedUQ24_180 952 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 952 w14OuterStages = (runPrimalTours 952 171 W14_EPS_172 8 (runPrimalTours 952 170 W14_EPS_172 19 (runPrimalTours 952 130 W14_EPS_PRE 300 (gsInitList180 952)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 952 w14OuterStages = (runPrimalTours 952 171 44000 8 (runPrimalTours 952 170 44000 19 (runPrimalTours 952 130 1024 300 (gsInitList180 952)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 952, (runPrimalTours 952 170 44000 19 (runPrimalTours 952 130 1024 300 (gsInitList180 952))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 19 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 8 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 952 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 952) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 952) (le_refl 952)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 952) (le_refl 952)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 283376998 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 952 W14_D_FIN W14_EPS_172
            (runCone 952 w14OuterCone (gsSchedUQ24_180 952 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 952 W14_D_FIN W14_EPS_172 (runCone 952 w14OuterCone c171_out) := hmono_n
      _ = 283376998 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((283376998 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((46531911 * 46531911 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
