import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 973` Hermite Multiplier (`gamma = 56321488 / 10000 = 5632.148800`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x3 -> 170x14 -> 171x9` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `289784339` (`gamma_exact = 5632.148664 <= 5632.148800`).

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
def W14_GAMMA_NUM : Nat := 56321488
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 14 W14_EPS_172
  , .primal 171 9 W14_EPS_172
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
[0, 2455163136, 4905274496, 7350334080, 9790341888, 12225297920, 14655202176, 17080054656, 19499855360, 21914604288,
  24324301440, 26728946816, 29128540416, 31523082240, 33912572288, 36297010560, 38676397056, 41050731776, 43420014720, 45784245888,
  48143425280, 50497552896, 52846628736, 55190652800, 57529625088, 59863545600, 62192414336, 64516231296, 66834996480, 69148709888,
  71457371520, 73760981376, 76059539456, 78353045760, 80641500288, 82924903040, 85203254016, 87476553216, 89744800640, 92007996288,
  94266140160, 96519232256, 98767272576, 101010261120, 103248197888, 105481082880, 107708916096, 109931697536, 112149427200, 114362105088,
  116569731200, 118772305536, 120969828096, 123162298880, 125349717888, 127532085120, 129709400576, 131881664256, 134048876160, 136211036288,
  138368144640, 140520201216, 142667206016, 144809159040, 146946060288, 149077909760, 151204707456, 153326453376, 155443147520, 157554789888,
  159661380480, 161762919296, 163859406336, 165950841600, 168037225088, 170118556800, 172194836736, 174266064896, 176332241280, 178393365888,
  180449438720, 182500459776, 184546429056, 186587346560, 188623212288, 190654026240, 192679788416, 194700498816, 196716157440, 198726764288,
  200732319360, 202732822656, 204728274176, 206718673920, 208704021888, 210684318080, 212659562496, 214629755136, 216594896000, 218554985088,
  220510022400, 222460007936, 224404941696, 226344823680, 228279653888, 230209432320, 232134158976, 234053833856, 235968456960, 237878028288,
  239782547840, 241682015616, 243576431616, 245465795840, 247350108288, 249229368960, 251103577856, 252972734976, 254836840320, 256695893888,
  258549895680, 260398845696, 262242743936, 264081590400, 265915385088, 267744128000, 269567819136, 271386458496, 273200046080, 275008581888,
  276812065920, 278610498176, 280403878656, 282192207360, 283975484288, 285753709440, 287526882816, 289295004416, 291058074240, 292816092288,
  294569058560, 296316973056, 298059835776, 299797646720, 301530405888, 303258113280, 304980768896, 306698372736, 308410924800, 310118425088,
  311820873600, 313518270336, 315210615296, 316897908480, 318580149888, 320257339520, 321929477376, 323596563456, 325258597760, 326915580288,
  328567511040, 330214390016, 331856217216, 333492992640, 335124716288, 336751388160, 338373008256, 339989576576, 341601093120, 343207557888,
  344808970880, 346405332096, 347996641536, 349582899200, 351164105088, 352740259200, 354311361536, 355877412096, 357438410880, 358994357888,
  360545253120, 362091096576, 363631888256, 365167628160, 366698316288, 368223952640, 369744537216, 371260070016, 372770551040, 374275980288,
  375776357760, 377271683456, 378761957376, 380247179520, 381727349888, 383202468480, 384672535296, 386137550336, 387597513600, 389052425088,
  390502284800, 391947092736, 393386848896, 394821553280, 396251205888, 397675806720, 399095355776, 400509853056, 401919298560, 403323692288,
  404723034240, 406117324416, 407506562816, 408890749440, 410269884288, 411643967360, 413012998656, 414376978176, 415735905920, 417089781888,
  418438606080, 419782378496, 421121099136, 422454768000, 423783385088, 425106950400, 426425463936, 427738925696, 429047335680, 430350693888,
  431649000320, 432942254976, 434230457856, 435513608960, 436791708288, 438064755840, 439332751616, 440595695616, 441853587840, 443106428288,
  444354216960, 445596953856, 446834638976, 448067272320, 449294853888, 450517383680, 451734861696, 452947287936, 454154662400, 455356985088,
  456554256000, 457746475136, 458933642496, 460115758080, 461292821888, 462464833920, 463631794176, 464793702656, 465950559360, 467102364288,
  468249117440, 469390818816, 470527468416, 471659066240, 472785612288, 473907106560, 475023549056, 476134939776, 477241278720, 478342565888,
  479438801280, 480529984896, 481616116736, 482697196800, 483773225088, 484844201600, 485910126336, 486970999296, 488026820480, 489077589888,
  490123307520, 491163973376, 492199587456, 493230149760, 494255660288, 495276119040, 496291526016, 497301881216, 498307184640, 499307436288,
  500302636160, 501292784256, 502277880576, 503257925120, 504232917888, 505202858880, 506167748096, 507127585536, 508082371200, 509032105088,
  509976787200, 510916417536, 511850996096, 512780522880, 513704997888, 514624421120, 515538792576, 516448112256, 517352380160, 518251596288,
  519145760640, 520034873216, 520918934016, 521797943040, 522671900288, 523540805760, 524404659456, 525263461376, 526117211520, 526965909888,
  527809556480, 528648151296, 529481694336, 530310185600, 531133625088, 531952012800, 532765348736, 533573632896, 534376865280, 535175045888,
  535968174720, 536756251776, 537539277056, 538317250560, 539090172288, 539858042240, 540620860416, 541378626816, 542131341440, 542879004288,
  543621615360, 544359174656, 545091682176, 545819137920, 546541541888, 547258894080, 547971194496, 548678443136, 549380640000, 550077785088,
  550769878400, 551456919936, 552138909696, 552815847680, 553487733888, 554154568320, 554816350976, 555473081856, 556124760960, 556771388288,
  557412963840, 558049487616, 558680959616, 559307379840, 559928748288, 560545064960, 561156329856, 561762542976, 562363704320, 562959813888,
  563550871680, 564136877696, 564717831936, 565293734400, 565864585088, 566430384000, 566991131136, 567546826496, 568097470080, 568643061888,
  569183601920, 569719090176, 570249526656, 570774911360, 571295244288, 571810525440, 572320754816, 572825932416, 573326058240, 573821132288,
  574311154560, 574796125056, 575276043776, 575750910720, 576220725888, 576685489280, 577145200896, 577599860736, 578049468800, 578494025088,
  578933529600, 579367982336, 579797383296, 580221732480, 580641029888, 581055275520, 581464469376, 581868611456, 582267701760, 582661740288,
  583050727040, 583434662016, 583813545216, 584187376640, 584556156288, 584919884160, 585278560256, 585632184576, 585980757120, 586324277888,
  586662746880, 586996164096, 587324529536, 587647843200, 587966105088, 588279315200, 588587473536, 588890580096, 589188634880, 589481637888,
  589769589120, 590052488576, 590330336256, 590603132160, 590870876288, 591133568640, 591391209216, 591643798016, 591891335040, 592133820288,
  592371253760, 592603635456, 592830965376, 593053243520, 593270469888, 593482644480, 593689767296, 593891838336, 594088857600, 594280825088,
  594467740800, 594649604736, 594826416896, 594998177280, 595164885888, 595326542720, 595483147776, 595634701056, 595781202560, 595922652288,
  596059050240, 596190396416, 596316690816, 596437933440, 596554124288, 596665263360, 596771350656, 596872386176, 596968369920, 597059301888,
  597145182080, 597226010496, 597301787136, 597372512000, 597438185088, 597498806400, 597554375936, 597604893696, 597650359680, 597690773888,
  597726136320, 597756446976, 597781705856, 597801912960, 597817068288, 597827171840, 597832223616, 597832223616, 597827171840, 597817068288,
  597801912960, 597781705856, 597756446976, 597726136320, 597690773888, 597650359680, 597604893696, 597554375936, 597498806400, 597438185088,
  597372512000, 597301787136, 597226010496, 597145182080, 597059301888, 596968369920, 596872386176, 596771350656, 596665263360, 596554124288,
  596437933440, 596316690816, 596190396416, 596059050240, 595922652288, 595781202560, 595634701056, 595483147776, 595326542720, 595164885888,
  594998177280, 594826416896, 594649604736, 594467740800, 594280825088, 594088857600, 593891838336, 593689767296, 593482644480, 593270469888,
  593053243520, 592830965376, 592603635456, 592371253760, 592133820288, 591891335040, 591643798016, 591391209216, 591133568640, 590870876288,
  590603132160, 590330336256, 590052488576, 589769589120, 589481637888, 589188634880, 588890580096, 588587473536, 588279315200, 587966105088,
  587647843200, 587324529536, 586996164096, 586662746880, 586324277888, 585980757120, 585632184576, 585278560256, 584919884160, 584556156288,
  584187376640, 583813545216, 583434662016, 583050727040, 582661740288, 582267701760, 581868611456, 581464469376, 581055275520, 580641029888,
  580221732480, 579797383296, 579367982336, 578933529600, 578494025088, 578049468800, 577599860736, 577145200896, 576685489280, 576220725888,
  575750910720, 575276043776, 574796125056, 574311154560, 573821132288, 573326058240, 572825932416, 572320754816, 571810525440, 571295244288,
  570774911360, 570249526656, 569719090176, 569183601920, 568643061888, 568097470080, 567546826496, 566991131136, 566430384000, 565864585088,
  565293734400, 564717831936, 564136877696, 563550871680, 562959813888, 562363704320, 561762542976, 561156329856, 560545064960, 559928748288,
  559307379840, 558680959616, 558049487616, 557412963840, 556771388288, 556124760960, 555473081856, 554816350976, 554154568320, 553487733888,
  552815847680, 552138909696, 551456919936, 550769878400, 550077785088, 549380640000, 548678443136, 547971194496, 547258894080, 546541541888,
  545819137920, 545091682176, 544359174656, 543621615360, 542879004288, 542131341440, 541378626816, 540620860416, 539858042240, 539090172288,
  538317250560, 537539277056, 536756251776, 535968174720, 535175045888, 534376865280, 533573632896, 532765348736, 531952012800, 531133625088,
  530310185600, 529481694336, 528648151296, 527809556480, 526965909888, 526117211520, 525263461376, 524404659456, 523540805760, 522671900288,
  521797943040, 520918934016, 520034873216, 519145760640, 518251596288, 517352380160, 516448112256, 515538792576, 514624421120, 513704997888,
  512780522880, 511850996096, 510916417536, 509976787200, 509032105088, 508082371200, 507127585536, 506167748096, 505202858880, 504232917888,
  503257925120, 502277880576, 501292784256, 500302636160, 499307436288, 498307184640, 497301881216, 496291526016, 495276119040, 494255660288,
  493230149760, 492199587456, 491163973376, 490123307520, 489077589888, 488026820480, 486970999296, 485910126336, 484844201600, 483773225088,
  482697196800, 481616116736, 480529984896, 479438801280, 478342565888, 477241278720, 476134939776, 475023549056, 473907106560, 472785612288,
  471659066240, 470527468416, 469390818816, 468249117440, 467102364288, 465950559360, 464793702656, 463631794176, 462464833920, 461292821888,
  460115758080, 458933642496, 457746475136, 456554256000, 455356985088, 454154662400, 452947287936, 451734861696, 450517383680, 449294853888,
  448067272320, 446834638976, 445596953856, 444354216960, 443106428288, 441853587840, 440595695616, 439332751616, 438064755840, 436791708288,
  435513608960, 434230457856, 432942254976, 431649000320, 430350693888, 429047335680, 427738925696, 426425463936, 425106950400, 423783385088,
  422454768000, 421121099136, 419782378496, 418438606080, 417089781888, 415735905920, 414376978176, 413012998656, 411643967360, 410269884288,
  408890749440, 407506562816, 406117324416, 404723034240, 403323692288, 401919298560, 400509853056, 399095355776, 397675806720, 396251205888,
  394821553280, 393386848896, 391947092736, 390502284800, 389052425088, 387597513600, 386137550336, 384672535296, 383202468480, 381727349888,
  380247179520, 378761957376, 377271683456, 375776357760, 374275980288, 372770551040, 371260070016, 369744537216, 368223952640, 366698316288,
  365167628160, 363631888256, 362091096576, 360545253120, 358994357888, 357438410880, 355877412096, 354311361536, 352740259200, 351164105088,
  349582899200, 347996641536, 346405332096, 344808970880, 343207557888, 341601093120, 339989576576, 338373008256, 336751388160, 335124716288,
  333492992640, 331856217216, 330214390016, 328567511040, 326915580288, 325258597760, 323596563456, 321929477376, 320257339520, 318580149888,
  316897908480, 315210615296, 313518270336, 311820873600, 310118425088, 308410924800, 306698372736, 304980768896, 303258113280, 301530405888,
  299797646720, 298059835776, 296316973056, 294569058560, 292816092288, 291058074240, 289295004416, 287526882816, 285753709440, 283975484288,
  282192207360, 280403878656, 278610498176, 276812065920, 275008581888, 273200046080, 271386458496, 269567819136, 267744128000, 265915385088,
  264081590400, 262242743936, 260398845696, 258549895680, 256695893888, 254836840320, 252972734976, 251103577856, 249229368960, 247350108288,
  245465795840, 243576431616, 241682015616, 239782547840, 237878028288, 235968456960, 234053833856, 232134158976, 230209432320, 228279653888,
  226344823680, 224404941696, 222460007936, 220510022400, 218554985088, 216594896000, 214629755136, 212659562496, 210684318080, 208704021888,
  206718673920, 204728274176, 202732822656, 200732319360, 198726764288, 196716157440, 194700498816, 192679788416, 190654026240, 188623212288,
  186587346560, 184546429056, 182500459776, 180449438720, 178393365888, 176332241280, 174266064896, 172194836736, 170118556800, 168037225088,
  165950841600, 163859406336, 161762919296, 159661380480, 157554789888, 155443147520, 153326453376, 151204707456, 149077909760, 146946060288,
  144809159040, 142667206016, 140520201216, 138368144640, 136211036288, 134048876160, 131881664256, 129709400576, 127532085120, 125349717888,
  123162298880, 120969828096, 118772305536, 116569731200, 114362105088, 112149427200, 109931697536, 107708916096, 105481082880, 103248197888,
  101010261120, 98767272576, 96519232256, 94266140160, 92007996288, 89744800640, 87476553216, 85203254016, 82924903040, 80641500288,
  78353045760, 76059539456, 73760981376, 71457371520, 69148709888, 66834996480, 64516231296, 62192414336, 59863545600, 57529625088,
  55190652800, 52846628736, 50497552896, 48143425280, 45784245888, 43420014720, 41050731776, 38676397056, 36297010560, 33912572288,
  31523082240, 29128540416, 26728946816, 24324301440, 21914604288, 19499855360, 17080054656, 14655202176, 12225297920, 9790341888,
  7350334080, 4905274496, 2455163136, 0]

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
[0, 350265861, 699812217, 1048639068, 1396746414, 1744134256, 2090802593, 2436751425, 2781980752, 3126490574,
  3470280891, 3813351703, 4155703010, 4497334812, 4838247109, 5178439901, 5517913189, 5856666972, 6194701250, 6532016023,
  6868611291, 7204487054, 7539643312, 7874080065, 8207797313, 8540795056, 8873073294, 9204632027, 9535471255, 9865590978,
  10194991196, 10523671909, 10851633116, 11178874818, 11505397015, 11831199707, 12156282894, 12480646576, 12804290753, 13127215424,
  13449420590, 13770906251, 14091672407, 14411719057, 14731046202, 15049653842, 15367541976, 15684710605, 16001159729, 16316889347,
  16631899460, 16946190067, 17259761169, 17572612766, 17884744857, 18196157443, 18506850523, 18816824098, 19126078167, 19434612731,
  19742427789, 20049523342, 20355899389, 20661555931, 20966492967, 21270710498, 21574208523, 21876987043, 22179046057, 22480385566,
  22781005569, 23080906067, 23380087059, 23678548546, 23976290528, 24273313004, 24569615975, 24865199440, 25160063400, 25454207855,
  25747632805, 26040338249, 26332324188, 26623590622, 26914137551, 27203964975, 27493072894, 27781461308, 28069130217, 28356079621,
  28642309520, 28927819914, 29212610803, 29496682188, 29780034068, 30062666443, 30344579314, 30625772680, 30906246542, 31186000899,
  31465035752, 31743351100, 32020946944, 32297823284, 32573980119, 32849417450, 33124135277, 33398133600, 33671412418, 33943971732,
  34215811542, 34486931848, 34757332650, 35027013948, 35295975742, 35564218032, 35831740818, 36098544099, 36364627876, 36629992149,
  36894636918, 37158562183, 37421767944, 37684254201, 37946020954, 38207068202, 38467395946, 38727004186, 38985892922, 39244062153,
  39501511880, 39758242102, 40014252820, 40269544033, 40524115742, 40777967946, 41031100645, 41283513839, 41535207528, 41786181712,
  42036436391, 42285971565, 42534787234, 42782883397, 43030260055, 43276917207, 43522854853, 43768072994, 44012571629, 44256350758,
  44499410381, 44741750498, 44983371108, 45224272212, 45464453810, 45703915901, 45942658485, 46180681563, 46417985134, 46654569198,
  46890433755, 47125578805, 47360004348, 47593710384, 47826696912, 48058963933, 48290511447, 48521339453, 48751447952, 48980836943,
  49209506427, 49437456403, 49664686872, 49891197833, 50116989287, 50342061233, 50566413672, 50790046603, 51012960027, 51235153944,
  51456628353, 51677383255, 51897418650, 52116734538, 52335330919, 52553207793, 52770365161, 52986803022, 53202521377, 53417520226,
  53631799569, 53845359406, 54058199737, 54270320563, 54481721884, 54692403700, 54902366011, 55111608818, 55320132120, 55527935918,
  55735020212, 55941385003, 56147030291, 56351956076, 56556162358, 56759649138, 56962416415, 57164464190, 57365792464, 57566401236,
  57766290507, 57965460277, 58163910547, 58361641316, 58558652585, 58754944354, 58950516623, 59145369392, 59339502661, 59532916431,
  59725610702, 59917585473, 60108840745, 60299376518, 60489192792, 60678289567, 60866666843, 61054324620, 61241262898, 61427481676,
  61612980955, 61797760734, 61981821014, 62165161794, 62347783074, 62529684854, 62710867133, 62891329912, 63071073190, 63250096966,
  63428401241, 63605986014, 63782851284, 63958997052, 64134423316, 64309130077, 64483117334, 64656385086, 64828933333, 65000762075,
  65171871310, 65342261039, 65511931261, 65680881975, 65849113181, 66016624878, 66183417066, 66349489744, 66514842912, 66679476569,
  66843390714, 67006585347, 67169060468, 67330816076, 67491852170, 67652168750, 67811765815, 67970643365, 68128801400, 68286239919,
  68442958921, 68598958407, 68754238375, 68908798826, 69062639759, 69215761174, 69368163071, 69519845449, 69670808309, 69821051650,
  69970575472, 70119379776, 70267464561, 70414829827, 70561475574, 70707401803, 70852608514, 70997095707, 71140863382, 71283911539,
  71426240180, 71567849304, 71708738912, 71848909005, 71988359583, 72127090647, 72265102198, 72402394236, 72538966763, 72674819779,
  72809953286, 72944367284, 73078061774, 73211036758, 73343292237, 73474828212, 73605644684, 73735741655, 73865119126, 73993777098,
  74121715573, 74248934552, 74375434037, 74501214029, 74626274530, 74750615541, 74874237064, 74997139101, 75119321653, 75240784721,
  75361528307, 75481552413, 75600857040, 75719442189, 75837307862, 75954454060, 76070880784, 76186588035, 76301575814, 76415844123,
  76529392962, 76642222331, 76754332232, 76865722664, 76976393628, 77086345124, 77195577151, 77304089710, 77411882800, 77518956420,
  77625310570, 77730945248, 77835860454, 77940056186, 78043532443, 78146289223, 78248326525, 78349644346, 78450242685, 78550121539,
  78649280907, 78747720785, 78845441171, 78942442063, 79038723458, 79134285352, 79229127743, 79323250628, 79416654004, 79509337868,
  79601302216, 79692547045, 79783072352, 79872878134, 79961964387, 80050331109, 80137978295, 80224905943, 80311114049, 80396602610,
  80481371623, 80565421085, 80648750993, 80731361345, 80813252137, 80894423367, 80974875032, 81054607129, 81133619657, 81211912613,
  81289485996, 81366339803, 81442474033, 81517888685, 81592583757, 81666559248, 81739815158, 81812351486, 81884168231, 81955265394,
  82025642974, 82095300973, 82164239390, 82232458227, 82299957485, 82366737165, 82432797269, 82498137799, 82562758757, 82626660146,
  82689841968, 82752304227, 82814046926, 82875070069, 82935373660, 82994957703, 83053822202, 83111967162, 83169392588, 83226098486,
  83282084861, 83337351719, 83391899066, 83445726908, 83498835252, 83551224104, 83602893471, 83653843361, 83704073781, 83753584738,
  83802376239, 83850448293, 83897800907, 83944434089, 83990347847, 84035542190, 84080017125, 84123772660, 84166808804, 84209125564,
  84250722949, 84291600966, 84331759623, 84371198928, 84409918888, 84447919510, 84485200801, 84521762768, 84557605416, 84592728752,
  84627132781, 84660817508, 84693782937, 84726029073, 84757555918, 84788363475, 84818451745, 84847820729, 84876470427, 84904400838,
  84931611960, 84958103790, 84983876323, 85008929554, 85033263476, 85056878079, 85079773354, 85101949289, 85123405869, 85144143080,
  85164160906, 85183459329, 85202038330, 85219897889, 85237037987, 85253458603, 85269159715, 85284141301, 85298403339, 85311945807,
  85324768682, 85336871942, 85348255564, 85358919526, 85368863807, 85378088385, 85386593238, 85394378346, 85401443689, 85407789248,
  85413415004, 85418320939, 85422507037, 85425973281, 85428719657, 85430746150, 85432052747, 85432639437, 85432506208, 85431653052,
  85430079960, 85427786925, 85424773941, 85421041004, 85416588110, 85411415258, 85405522448, 85398909681, 85391576959, 85383524287,
  85374751670, 85365259115, 85355046631, 85344114228, 85332461918, 85320089714, 85306997630, 85293185683, 85278653890, 85263402271,
  85247430846, 85230739636, 85213328665, 85195197958, 85176347540, 85156777439, 85136487683, 85115478301, 85093749324, 85071300783,
  85048132711, 85024245142, 84999638110, 84974311650, 84948265798, 84921500592, 84894016068, 84865812265, 84836889222, 84807246977,
  84776885570, 84745805040, 84714005428, 84681486773, 84648249115, 84614292494, 84579616950, 84544222522, 84508109248, 84471277168,
  84433726319, 84395456738, 84356468461, 84316761524, 84276335960, 84235191803, 84193329084, 84150747833, 84107448079, 84063429848,
  84018693164, 83973238050, 83927064526, 83880172610, 83832562317, 83784233659, 83735186645, 83685421281, 83634937570, 83583735511,
  83531815099, 83479176324, 83425819174, 83371743631, 83316949672, 83261437269, 83205206390, 83148256995, 83090589040, 83032202473,
  82973097237, 82913273267, 82852730491, 82791468829, 82729488192, 82666788484, 82603369598, 82539231419, 82474373820, 82408796663,
  82342499800, 82275483070, 82207746298, 82139289295, 82070111857, 82000213764, 81929594778, 81858254678, 81786193262, 81713410346,
  81639905761, 81565679355, 81490730991, 81415060554, 81338667938, 81261553052, 81183715820, 81105156179, 81025874082, 80945869493,
  80865142389, 80783692761, 80701520611, 80618625953, 80535008811, 80450669222, 80365607232, 80279822898, 80193316287, 80106087474,
  80018136544, 79929463591, 79840068717, 79749952032, 79659113654, 79567553707, 79475272323, 79382269640, 79288545803, 79194100962,
  79098935274, 79003048899, 78906442003, 78809114756, 78711067332, 78612299909, 78512812669, 78412605802, 78311679509, 78210033994,
  78107669461, 78004586117, 77900784166, 77796263816, 77691025272, 77585068739, 77478394427, 77371002544, 77262893296, 77154066887,
  77044523517, 76934263384, 76823286682, 76711593603, 76599184334, 76486059059, 76372217955, 76257661196, 76142388949, 76026401377,
  75909698637, 75792280878, 75674148246, 75555300880, 75435738911, 75315462462, 75194471646, 75072766568, 74950347322, 74827213994,
  74703366658, 74578805377, 74453530202, 74327541173, 74200838318, 74073421651, 73945291173, 73816446872, 73686888722, 73556616681,
  73425630690, 73293930676, 73161516547, 73028388194, 72894545490, 72759988289, 72624716425, 72488729713, 72352027945, 72214610892,
  72076478302, 71937629900, 71798065386, 71657784434, 71516786692, 71375071781, 71232639292, 71089488788, 70945619800, 70801031829,
  70655724340, 70509696764, 70362948495, 70215478888, 70067287259, 69918372880, 69768734981, 69618372744, 69467285304, 69315471745,
  69162931095, 69009662325, 68855664347, 68700936007, 68545476082, 68389283276, 68232356215, 68074693440, 67916293399, 67757154442,
  67597274807, 67436652613, 67275285842, 67113172326, 66950309720, 66786695469, 66622331696, 66457220569, 66291364137, 66124764285,
  65957422946, 65789342016, 65620524074, 65450970339, 65280682636, 65109662756, 64937912450, 64765433433, 64592227382, 64418295937,
  64243640701, 64068263194, 63892164944, 63715347441, 63537812137, 63359560447, 63180593748, 63000913331, 62820520496, 62639416506,
  62457602586, 62275079921, 62091849608, 61907912755, 61723270431, 61537923666, 61351873450, 61165120734, 60977666429, 60789511404,
  60600656437, 60411102317, 60220849792, 60029899571, 59838252319, 59645908659, 59452869849, 59259137662, 59064712462, 58869594686,
  58673784609, 58477282464, 58280088556, 58082203026, 57883625969, 57684358165, 57484399610, 57283750252, 57082409991, 56880378679,
  56677656118, 56474242061, 56270136340, 56065338605, 55859848453, 55653665427, 55446789155, 55239219071, 55030954554, 54821995068,
  54612339876, 54401988624, 54190940600, 53979194881, 53766750482, 53553606353, 53339761380, 53125214542, 52909964590, 52694010203,
  52477349991, 52259982491, 52041906337, 51823119913, 51603621523, 51383409392, 51162481924, 50940837312, 50718473261, 50495387803,
  50271578784, 50047043780, 49821780585, 49595786546, 49369059304, 49141595946, 48913393744, 48684449769, 48454760955, 48224324138,
  47993135990, 47761193014, 47528491594, 47295027960, 47060798182, 46825798178, 46590023650, 46353470300, 46116133440, 45878008171,
  45639089374, 45399371695, 45158849527, 44917517001, 44675367957, 44432395933, 44188594138, 43943955514, 43698472505, 43452137136,
  43204940980, 42956875108, 42707930039, 42458095685, 42207361278, 41955715320, 41703145393, 41449638090, 41195178862, 40939751811,
  40683339451, 40425922341, 40167478637, 39907983428, 39647407018, 39386354959, 39124835174, 38862834284, 38600333305, 38337340178,
  38073852022, 37809959533, 37545488410, 37280518940, 37015048110, 36749072868, 36482590119, 36215596724, 35948089501, 35680065225,
  35411514720, 35142440574, 34872839419, 34602707837, 34332042361, 34060839472, 33789089407, 33516794739, 33243951787, 32970556825,
  32696606045, 32422089124, 32147008623, 31871360576, 31595140929, 31318345573, 31040970333, 30763010965, 30484463154, 30205315585,
  29925570731, 29645224054, 29364270935, 29082706674, 28800526490, 28517813289, 28234635449, 27950811632, 27666351450, 27381234624,
  27095455654, 26809024327, 26521919554, 26234135543, 25945761410, 25656695963, 25366933021, 25076466308, 24785289386, 24493395700,
  24200778573, 23907448302, 23613380724, 23318568718, 23023004968, 22726700029, 22429628221, 22131781753, 21833171334, 21533770026,
  21233627022, 20932695463, 20630947093, 20328372907, 20024963627, 19720709757, 19415622407, 19109670666, 18802844252, 18495132625,
  18186524904, 17877032401, 17566621102, 17255279150, 16942994357, 16629788465, 16315632324, 16000460551, 15684313695, 15367165282,
  15048978198, 14729778302, 14409505434, 14088195018, 13765772659, 13442259558, 13117626923, 12791853931, 12464924673, 12136814875,
  11807499059, 11476958329, 11145169050, 10812106722, 10477747621, 10142059436, 9805038131, 9466628375, 9126798339, 8785514465,
  8442741019, 8098439806, 7752571046, 7405091185, 7055954796, 6705112542, 6352522975, 5998114232, 5641824515, 5283586795,
  4923327551, 4560966092, 4196413994, 3829572695, 3460336635, 3088574719, 2714145982, 2336888322, 1956612153, 1573094955,
  1186065066, 795190709, 400051417, 0]

private def eVec130 : List Nat :=
[0, 3984540, 7965417, 11942590, 15916021, 19885671, 23851502, 27813475, 31771552, 35725693,
  39675861, 43622017, 47564123, 51502141, 55436033, 59365760, 63291286, 67212571, 71129579, 75042271,
  78950611, 82854559, 86754080, 90649136, 94539689, 98425702, 102307138, 106183960, 110056132, 113923615,
  117786374, 121644372, 125497572, 129345938, 133189433, 137028020, 140861664, 144690329, 148513978, 152332575,
  156146084, 159954469, 163757696, 167555727, 171348528, 175136063, 178918296, 182695192, 186466717, 190232834,
  193993509, 197748707, 201498393, 205242532, 208981089, 212714030, 216441321, 220162926, 223878813, 227588945,
  231293290, 234991813, 238684480, 242371257, 246052112, 249727009, 253395915, 257058797, 260715622, 264366355,
  268010965, 271649417, 275281680, 278907719, 282527502, 286140996, 289748170, 293348989, 296943422, 300531437,
  304113000, 307688081, 311256646, 314818665, 318374105, 321922934, 325465121, 329000634, 332529441, 336051513,
  339566816, 343075320, 346576994, 350071808, 353559729, 357040728, 360514773, 363981835, 367441882, 370894884,
  374340812, 377779635, 381211323, 384635846, 388053174, 391463277, 394866127, 398261692, 401649945, 405030855,
  408404394, 411770532, 415129240, 418480490, 421824252, 425160499, 428489200, 431810329, 435123856, 438429754,
  441727993, 445018547, 448301387, 451576485, 454843814, 458103346, 461355054, 464598909, 467834886, 471062956,
  474283092, 477495269, 480699458, 483895633, 487083767, 490263834, 493435808, 496599662, 499755370, 502902905,
  506042243, 509173356, 512296220, 515410808, 518517096, 521615057, 524704667, 527785899, 530858730, 533923134,
  536979086, 540026562, 543065536, 546095985, 549117884, 552131208, 555135934, 558132037, 561119493, 564098279,
  567068371, 570029746, 572982378, 575926247, 578861327, 581787596, 584705031, 587613609, 590513307, 593404102,
  596285973, 599158895, 602022848, 604877808, 607723754, 610560663, 613388515, 616207286, 619016955, 621817502,
  624608903, 627391139, 630164187, 632928027, 635682638, 638427999, 641164089, 643890888, 646608374, 649316529,
  652015331, 654704760, 657384797, 660055421, 662716612, 665368352, 668010620, 670643397, 673266664, 675880401,
  678484590, 681079211, 683664246, 686239675, 688805481, 691361645, 693908148, 696444973, 698972100, 701489513,
  703997193, 706495122, 708983283, 711461658, 713930230, 716388982, 718837896, 721276956, 723706144, 726125444,
  728534838, 730934311, 733323846, 735703427, 738073037, 740432660, 742782280, 745121883, 747451450, 749770969,
  752080421, 754379794, 756669070, 758948235, 761217274, 763476173, 765724915, 767963488, 770191875, 772410064,
  774618039, 776815786, 779003292, 781180542, 783347523, 785504220, 787650622, 789786713, 791912481, 794027913,
  796132995, 798227714, 800312059, 802386015, 804449571, 806502714, 808545432, 810577712, 812599543, 814610912,
  816611808, 818602218, 820582132, 822551538, 824510425, 826458780, 828396594, 830323855, 832240552, 834146675,
  836042213, 837927155, 839801492, 841665212, 843518306, 845360763, 847192575, 849013730, 850824220, 852624035,
  854413165, 856191602, 857959336, 859716358, 861462658, 863198230, 864923063, 866637149, 868340480, 870033047,
  871714843, 873385858, 875046087, 876695519, 878334149, 879961967, 881578968, 883185143, 884780485, 886364987,
  887938643, 889501445, 891053387, 892594461, 894124663, 895643985, 897152420, 898649964, 900136610, 901612352,
  903077184, 904531101, 905974097, 907406167, 908827306, 910237508, 911636768, 913025082, 914402445, 915768852,
  917124298, 918468780, 919802292, 921124832, 922436393, 923736974, 925026569, 926305176, 927572790, 928829408,
  930075027, 931309644, 932533255, 933745857, 934947448, 936138025, 937317586, 938486127, 939643646, 940790141,
  941925610, 943050052, 944163463, 945265842, 946357187, 947437498, 948506772, 949565008, 950612205, 951648362,
  952673478, 953687551, 954690582, 955682570, 956663514, 957633413, 958592268, 959540078, 960476843, 961402564,
  962317241, 963220873, 964113461, 964995007, 965865510, 966724971, 967573391, 968410772, 969237114, 970052418,
  970856687, 971649921, 972432122, 973203292, 973963433, 974712546, 975450634, 976177699, 976893743, 977598768,
  978292778, 978975774, 979647760, 980308738, 980958711, 981597683, 982225657, 982842636, 983448623, 984043623,
  984627638, 985200672, 985762731, 986313816, 986853934, 987383087, 987901280, 988408519, 988904806, 989390148,
  989864548, 990328013, 990780546, 991222153, 991652840, 992072611, 992481472, 992879429, 993266488, 993642654,
  994007933, 994362332, 994705856, 995038512, 995360306, 995671245, 995971335, 996260582, 996538995, 996806579,
  997063342, 997309291, 997544433, 997768776, 997982326, 998185092, 998377081, 998558301, 998728760, 998888466,
  999037427, 999175651, 999303147, 999419923, 999525987, 999621348, 999706015, 999779996, 999843301, 999895939,
  999937918, 999969249, 999989940, 1000000000, 999999440, 999988269, 999966496, 999934132, 999891186, 999837669,
  999773591, 999698961, 999613791, 999518090, 999411870, 999295140, 999167912, 999030196, 998882003, 998723345,
  998554232, 998374675, 998184686, 997984277, 997773458, 997552241, 997320639, 997078662, 996826323, 996563633,
  996290606, 996007252, 995713585, 995409616, 995095358, 994770825, 994436028, 994090980, 993735694, 993370184,
  992994462, 992608541, 992212436, 991806158, 991389723, 990963143, 990526433, 990079605, 989622675, 989155656,
  988678561, 988191407, 987694206, 987186973, 986669723, 986142470, 985605230, 985058017, 984500845, 983933731,
  983356688, 982769733, 982172881, 981566147, 980949547, 980323095, 979686809, 979040704, 978384795, 977719099,
  977043632, 976358410, 975663449, 974958766, 974244377, 973520298, 972786547, 972043140, 971290094, 970527426,
  969755153, 968973291, 968181859, 967380872, 966570350, 965750309, 964920766, 964081739, 963233247, 962375306,
  961507934, 960631150, 959744972, 958849417, 957944503, 957030250, 956106674, 955173796, 954231632, 953280202,
  952319524, 951349617, 950370500, 949382191, 948384710, 947378075, 946362305, 945337420, 944303438, 943260380,
  942208263, 941147108, 940076934, 938997761, 937909608, 936812494, 935706440, 934591465, 933467589, 932334831,
  931193213, 930042752, 928883471, 927715389, 926538525, 925352900, 924158535, 922955450, 921743664, 920523199,
  919294075, 918056313, 916809932, 915554954, 914291399, 913019287, 911738641, 910449480, 909151825, 907845697,
  906531117, 905208106, 903876684, 902536874, 901188696, 899832171, 898467320, 897094164, 895712726, 894323026,
  892925087, 891518930, 890104578, 888682052, 887251375, 885812570, 884365659, 882910666, 881447612, 879976521,
  878497417, 877010321, 875515259, 874012254, 872501328, 870982506, 869455811, 867921268, 866378901, 864828734,
  863270790, 861705094, 860131671, 858550546, 856961741, 855365284, 853761197, 852149506, 850530235, 848903410,
  847269056, 845627197, 843977859, 842321067, 840656846, 838985221, 837306218, 835619862, 833926178, 832225193,
  830516931, 828801418, 827078680, 825348741, 823611629, 821867368, 820115985, 818357504, 816591953, 814819356,
  813039739, 811253128, 809459550, 807659030, 805851593, 804037266, 802216075, 800388045, 798553202, 796711573,
  794863184, 793008059, 791146226, 789277710, 787402537, 785520732, 783632323, 781737335, 779835793, 777927724,
  776013153, 774092107, 772164611, 770230691, 768290373, 766343682, 764390646, 762431288, 760465636, 758493714,
  756515549, 754531166, 752540591, 750543850, 748540967, 746531970, 744516882, 742495731, 740468540, 738435336,
  736396144, 734350990, 732299899, 730242895, 728180005, 726111254, 724036666, 721956268, 719870083, 717778138,
  715680456, 713577064, 711467986, 709353247, 707232872, 705106885, 702975311, 700838176, 698695503, 696547318,
  694393644, 692234507, 690069930, 687899939, 685724557, 683543809, 681357719, 679166311, 676969609, 674767638,
  672560421, 670347982, 668130346, 665907535, 663679574, 661446487, 659208313, 656965091, 654716860, 652463658,
  650205524, 647942495, 645674610, 643401905, 641124418, 638842186, 636555244, 634263630, 631967379, 629666526,
  627361108, 625051159, 622736715, 620417809, 618094476, 615766750, 613434666, 611098255, 608757553, 606412591,
  604063403, 601710021, 599352477, 596990803, 594625032, 592255194, 589881320, 587503443, 585121593, 582735799,
  580346094, 577952506, 575555066, 573153802, 570748746, 568339925, 565927369, 563511106, 561091166, 558667575,
  556240364, 553809558, 551375186, 548937275, 546495853, 544050946, 541602582, 539150787, 536695587, 534237008,
  531775077, 529309819, 526841260, 524369426, 521894340, 519416030, 516934518, 514449831, 511961991, 509471025,
  506976955, 504479805, 501979600, 499476362, 496970116, 494460883, 491948688, 489433552, 486915499, 484394552,
  481870731, 479344060, 476814560, 474282253, 471747160, 469209304, 466668705, 464125385, 461579363, 459030662,
  456479302, 453925303, 451368685, 448809469, 446247675, 443683322, 441116430, 438547019, 435975108, 433400716,
  430823863, 428244567, 425662846, 423078721, 420492209, 417903329, 415312098, 412718535, 410122658, 407524485,
  404924033, 402321320, 399716363, 397109179, 394499786, 391888201, 389274440, 386658520, 384040458, 381420271,
  378797974, 376173584, 373547117, 370918589, 368288015, 365655412, 363020796, 360384181, 357745582, 355105017,
  352462498, 349818042, 347171663, 344523377, 341873198, 339223019, 336572840, 333922661, 331272482, 328622303,
  325972124, 323321945, 320671766, 318021587, 315371408, 312721229, 310071050, 307420871, 304770692, 302120513,
  299470334, 296820155, 294169976, 291519797, 288869618, 286219439, 283569260, 280919080, 278268900, 275618720,
  272968540, 270318360, 267668180, 265018000, 262367820, 259717640, 257067460, 254417280, 251767100, 249116920,
  246466740, 243816560, 241166380, 238516200, 235866020, 233215840, 230565660, 227915480, 225265300, 222615120,
  219964940, 217314760, 214664580, 212014400, 209364220, 206714040, 204063860, 201413680, 198763500, 196113320,
  193463140, 190812960, 188162780, 185512600, 182862420, 180212240, 177562060, 174911880, 172261700, 169611520,
  166961340, 164311160, 161660980, 159010800, 156360620, 153710440, 151060260, 148410080, 145759900, 143109720,
  140459540, 137809360, 135159180, 132509000, 129858820, 127208640, 124558460, 121908280, 119258100, 116607920,
  113957740, 111307560, 108657380, 106007200, 103357020, 100706840, 98056660, 95406480, 92756300, 90106120,
  87455940, 84805760, 82155580, 79505400, 76855220, 74205040, 71554860, 68904680, 66254500, 63604320,
  60954140, 58303960, 55653780, 53003600, 50353420, 47703240, 45053060, 42402880, 39752700, 37102520,
  34452340, 31802160, 29151980, 26501800, 23851620, 21201440, 18551260, 15901080, 13250900, 10600720,
  7950540, 5300360, 2650180, 0]

private def u130 : List Nat :=
[0, 350265862, 699812218, 1048639069, 1396746415, 1744134257, 2090802594, 2436751426, 2781980753, 3126490575,
  3470280892, 3813351704, 4155703011, 4497334813, 4838247110, 5178439902, 5517913190, 5856666973, 6194701251, 6532016024,
  6868611292, 7204487055, 7539643313, 7874080066, 8207797314, 8540795057, 8873073295, 9204632028, 9535471256, 9865590979,
  10194991197, 10523671910, 10851633117, 11178874819, 11505397016, 11831199708, 12156282895, 12480646577, 12804290754, 13127215425,
  13449420591, 13770906252, 14091672408, 14411719058, 14731046203, 15049653843, 15367541977, 15684710606, 16001159730, 16316889348,
  16631899461, 16946190068, 17259761170, 17572612767, 17884744858, 18196157444, 18506850524, 18816824099, 19126078168, 19434612732,
  19742427790, 20049523343, 20355899390, 20661555932, 20966492968, 21270710499, 21574208524, 21876987044, 22179046058, 22480385567,
  22781005570, 23080906068, 23380087060, 23678548547, 23976290529, 24273313005, 24569615976, 24865199441, 25160063401, 25454207856,
  25747632806, 26040338250, 26332324189, 26623590623, 26914137552, 27203964976, 27493072895, 27781461309, 28069130218, 28356079623,
  28642309522, 28927819916, 29212610805, 29496682190, 29780034070, 30062666445, 30344579316, 30625772682, 30906246544, 31186000901,
  31465035754, 31743351102, 32020946946, 32297823286, 32573980121, 32849417452, 33124135279, 33398133602, 33671412420, 33943971734,
  34215811544, 34486931850, 34757332652, 35027013950, 35295975744, 35564218034, 35831740820, 36098544101, 36364627878, 36629992151,
  36894636920, 37158562185, 37421767946, 37684254203, 37946020956, 38207068204, 38467395948, 38727004188, 38985892924, 39244062155,
  39501511882, 39758242104, 40014252822, 40269544035, 40524115744, 40777967948, 41031100647, 41283513841, 41535207530, 41786181714,
  42036436393, 42285971567, 42534787236, 42782883399, 43030260057, 43276917209, 43522854855, 43768072996, 44012571631, 44256350760,
  44499410383, 44741750500, 44983371110, 45224272214, 45464453812, 45703915903, 45942658487, 46180681565, 46417985136, 46654569200,
  46890433757, 47125578807, 47360004350, 47593710386, 47826696914, 48058963935, 48290511449, 48521339455, 48751447954, 48980836945,
  49209506429, 49437456405, 49664686874, 49891197835, 50116989289, 50342061235, 50566413674, 50790046605, 51012960029, 51235153946,
  51456628355, 51677383257, 51897418652, 52116734540, 52335330921, 52553207795, 52770365163, 52986803024, 53202521379, 53417520228,
  53631799571, 53845359408, 54058199739, 54270320565, 54481721886, 54692403702, 54902366014, 55111608821, 55320132123, 55527935921,
  55735020215, 55941385006, 56147030294, 56351956079, 56556162361, 56759649141, 56962416418, 57164464193, 57365792467, 57566401239,
  57766290510, 57965460280, 58163910550, 58361641319, 58558652588, 58754944357, 58950516626, 59145369395, 59339502664, 59532916434,
  59725610705, 59917585476, 60108840748, 60299376521, 60489192795, 60678289570, 60866666846, 61054324623, 61241262901, 61427481679,
  61612980958, 61797760737, 61981821017, 62165161797, 62347783077, 62529684857, 62710867136, 62891329915, 63071073193, 63250096969,
  63428401244, 63605986017, 63782851287, 63958997055, 64134423319, 64309130080, 64483117337, 64656385089, 64828933336, 65000762078,
  65171871313, 65342261042, 65511931264, 65680881978, 65849113184, 66016624881, 66183417069, 66349489747, 66514842915, 66679476572,
  66843390717, 67006585350, 67169060471, 67330816079, 67491852173, 67652168753, 67811765818, 67970643368, 68128801403, 68286239922,
  68442958924, 68598958410, 68754238378, 68908798829, 69062639762, 69215761177, 69368163074, 69519845452, 69670808312, 69821051653,
  69970575475, 70119379779, 70267464564, 70414829830, 70561475577, 70707401806, 70852608517, 70997095710, 71140863385, 71283911542,
  71426240183, 71567849307, 71708738915, 71848909008, 71988359586, 72127090650, 72265102201, 72402394239, 72538966766, 72674819782,
  72809953289, 72944367287, 73078061777, 73211036761, 73343292240, 73474828215, 73605644687, 73735741658, 73865119129, 73993777101,
  74121715576, 74248934555, 74375434040, 74501214032, 74626274533, 74750615544, 74874237067, 74997139104, 75119321656, 75240784724,
  75361528310, 75481552416, 75600857043, 75719442192, 75837307865, 75954454063, 76070880787, 76186588038, 76301575817, 76415844126,
  76529392965, 76642222334, 76754332235, 76865722667, 76976393631, 77086345127, 77195577154, 77304089713, 77411882803, 77518956423,
  77625310573, 77730945251, 77835860457, 77940056189, 78043532446, 78146289226, 78248326528, 78349644349, 78450242688, 78550121542,
  78649280910, 78747720788, 78845441174, 78942442066, 79038723461, 79134285355, 79229127746, 79323250631, 79416654007, 79509337871,
  79601302219, 79692547048, 79783072355, 79872878137, 79961964390, 80050331112, 80137978298, 80224905946, 80311114052, 80396602613,
  80481371626, 80565421088, 80648750996, 80731361348, 80813252140, 80894423370, 80974875035, 81054607132, 81133619660, 81211912616,
  81289485999, 81366339806, 81442474036, 81517888688, 81592583760, 81666559251, 81739815161, 81812351489, 81884168234, 81955265397,
  82025642977, 82095300976, 82164239393, 82232458230, 82299957488, 82366737168, 82432797272, 82498137802, 82562758760, 82626660149,
  82689841971, 82752304230, 82814046929, 82875070072, 82935373663, 82994957706, 83053822205, 83111967165, 83169392591, 83226098489,
  83282084864, 83337351722, 83391899069, 83445726911, 83498835255, 83551224107, 83602893474, 83653843364, 83704073784, 83753584741,
  83802376242, 83850448296, 83897800910, 83944434092, 83990347850, 84035542193, 84080017128, 84123772663, 84166808807, 84209125567,
  84250722952, 84291600969, 84331759626, 84371198931, 84409918891, 84447919513, 84485200804, 84521762771, 84557605419, 84592728755,
  84627132784, 84660817511, 84693782940, 84726029076, 84757555921, 84788363478, 84818451748, 84847820732, 84876470430, 84904400841,
  84931611963, 84958103793, 84983876326, 85008929557, 85033263479, 85056878082, 85079773357, 85101949292, 85123405872, 85144143083,
  85164160909, 85183459332, 85202038333, 85219897892, 85237037990, 85253458606, 85269159718, 85284141304, 85298403342, 85311945810,
  85324768685, 85336871945, 85348255567, 85358919529, 85368863810, 85378088388, 85386593241, 85394378349, 85401443692, 85407789251,
  85413415007, 85418320942, 85422507040, 85425973284, 85428719660, 85430746153, 85432052750, 85432639440, 85432506211, 85431653055,
  85430079963, 85427786928, 85424773944, 85421041007, 85416588113, 85411415261, 85405522451, 85398909684, 85391576962, 85383524290,
  85374751673, 85365259118, 85355046634, 85344114231, 85332461921, 85320089717, 85306997633, 85293185686, 85278653893, 85263402274,
  85247430849, 85230739639, 85213328668, 85195197961, 85176347543, 85156777442, 85136487686, 85115478304, 85093749327, 85071300786,
  85048132714, 85024245145, 84999638113, 84974311653, 84948265801, 84921500595, 84894016071, 84865812268, 84836889225, 84807246980,
  84776885573, 84745805043, 84714005431, 84681486776, 84648249118, 84614292497, 84579616953, 84544222525, 84508109251, 84471277171,
  84433726322, 84395456741, 84356468464, 84316761527, 84276335963, 84235191806, 84193329087, 84150747836, 84107448082, 84063429851,
  84018693167, 83973238053, 83927064529, 83880172613, 83832562320, 83784233662, 83735186648, 83685421284, 83634937573, 83583735514,
  83531815102, 83479176327, 83425819177, 83371743634, 83316949675, 83261437272, 83205206393, 83148256998, 83090589043, 83032202476,
  82973097240, 82913273270, 82852730494, 82791468832, 82729488195, 82666788487, 82603369601, 82539231422, 82474373823, 82408796666,
  82342499803, 82275483073, 82207746301, 82139289298, 82070111860, 82000213767, 81929594781, 81858254681, 81786193265, 81713410349,
  81639905764, 81565679358, 81490730994, 81415060557, 81338667941, 81261553055, 81183715823, 81105156182, 81025874085, 80945869496,
  80865142392, 80783692764, 80701520614, 80618625956, 80535008814, 80450669225, 80365607235, 80279822901, 80193316290, 80106087477,
  80018136547, 79929463594, 79840068720, 79749952035, 79659113657, 79567553710, 79475272326, 79382269643, 79288545806, 79194100965,
  79098935277, 79003048902, 78906442006, 78809114759, 78711067335, 78612299912, 78512812672, 78412605805, 78311679512, 78210033997,
  78107669464, 78004586120, 77900784169, 77796263819, 77691025275, 77585068742, 77478394430, 77371002547, 77262893299, 77154066890,
  77044523520, 76934263387, 76823286685, 76711593606, 76599184337, 76486059062, 76372217958, 76257661199, 76142388952, 76026401380,
  75909698640, 75792280881, 75674148249, 75555300883, 75435738914, 75315462465, 75194471649, 75072766571, 74950347325, 74827213997,
  74703366661, 74578805380, 74453530205, 74327541176, 74200838321, 74073421654, 73945291176, 73816446875, 73686888725, 73556616684,
  73425630693, 73293930679, 73161516550, 73028388197, 72894545493, 72759988292, 72624716428, 72488729716, 72352027948, 72214610895,
  72076478305, 71937629903, 71798065389, 71657784437, 71516786695, 71375071784, 71232639295, 71089488791, 70945619803, 70801031832,
  70655724343, 70509696767, 70362948498, 70215478891, 70067287262, 69918372883, 69768734984, 69618372747, 69467285307, 69315471748,
  69162931098, 69009662328, 68855664350, 68700936010, 68545476085, 68389283279, 68232356218, 68074693443, 67916293402, 67757154445,
  67597274810, 67436652616, 67275285845, 67113172328, 66950309722, 66786695471, 66622331698, 66457220571, 66291364139, 66124764287,
  65957422948, 65789342018, 65620524076, 65450970341, 65280682638, 65109662758, 64937912452, 64765433435, 64592227384, 64418295939,
  64243640703, 64068263196, 63892164946, 63715347443, 63537812139, 63359560449, 63180593750, 63000913333, 62820520498, 62639416508,
  62457602588, 62275079923, 62091849610, 61907912757, 61723270433, 61537923668, 61351873452, 61165120736, 60977666431, 60789511406,
  60600656439, 60411102319, 60220849794, 60029899573, 59838252321, 59645908661, 59452869851, 59259137664, 59064712464, 58869594688,
  58673784611, 58477282466, 58280088558, 58082203028, 57883625971, 57684358167, 57484399612, 57283750254, 57082409993, 56880378681,
  56677656120, 56474242063, 56270136342, 56065338607, 55859848455, 55653665429, 55446789157, 55239219073, 55030954556, 54821995070,
  54612339878, 54401988626, 54190940602, 53979194883, 53766750484, 53553606355, 53339761382, 53125214544, 52909964592, 52694010205,
  52477349993, 52259982493, 52041906339, 51823119915, 51603621525, 51383409394, 51162481926, 50940837314, 50718473263, 50495387805,
  50271578786, 50047043782, 49821780587, 49595786548, 49369059306, 49141595948, 48913393746, 48684449771, 48454760957, 48224324140,
  47993135992, 47761193016, 47528491596, 47295027962, 47060798184, 46825798180, 46590023652, 46353470302, 46116133442, 45878008173,
  45639089376, 45399371697, 45158849529, 44917517003, 44675367959, 44432395935, 44188594140, 43943955516, 43698472507, 43452137138,
  43204940982, 42956875110, 42707930041, 42458095687, 42207361280, 41955715322, 41703145395, 41449638092, 41195178864, 40939751813,
  40683339453, 40425922343, 40167478639, 39907983430, 39647407020, 39386354961, 39124835176, 38862834286, 38600333306, 38337340179,
  38073852023, 37809959534, 37545488411, 37280518941, 37015048111, 36749072869, 36482590120, 36215596725, 35948089502, 35680065226,
  35411514721, 35142440575, 34872839420, 34602707838, 34332042362, 34060839473, 33789089408, 33516794740, 33243951788, 32970556826,
  32696606046, 32422089125, 32147008624, 31871360577, 31595140930, 31318345574, 31040970334, 30763010966, 30484463155, 30205315586,
  29925570732, 29645224055, 29364270936, 29082706675, 28800526491, 28517813290, 28234635450, 27950811633, 27666351451, 27381234625,
  27095455655, 26809024328, 26521919555, 26234135544, 25945761411, 25656695964, 25366933022, 25076466309, 24785289387, 24493395701,
  24200778574, 23907448303, 23613380725, 23318568719, 23023004969, 22726700030, 22429628222, 22131781754, 21833171335, 21533770027,
  21233627023, 20932695464, 20630947094, 20328372908, 20024963628, 19720709758, 19415622408, 19109670667, 18802844253, 18495132626,
  18186524905, 17877032402, 17566621103, 17255279151, 16942994358, 16629788466, 16315632325, 16000460552, 15684313696, 15367165283,
  15048978199, 14729778303, 14409505435, 14088195019, 13765772660, 13442259559, 13117626924, 12791853932, 12464924674, 12136814876,
  11807499060, 11476958330, 11145169051, 10812106723, 10477747622, 10142059437, 9805038132, 9466628376, 9126798340, 8785514466,
  8442741020, 8098439807, 7752571047, 7405091186, 7055954797, 6705112543, 6352522976, 5998114233, 5641824516, 5283586796,
  4923327552, 4560966093, 4196413995, 3829572696, 3460336636, 3088574720, 2714145983, 2336888323, 1956612154, 1573094956,
  1186065067, 795190710, 400051418, 0]

private def c169_out : List Nat :=
[0, 328716640, 656797345, 984241833, 1311049823, 1637221034, 1962755186, 2287652000, 2611911197, 2935532499,
  3258515628, 3580860309, 3902566265, 4223633221, 4544060902, 4863849035, 5182997347, 5501505565, 5819373417, 6136600632,
  6453186940, 6769132072, 7084435758, 7399097730, 7713117720, 8026495462, 8339230689, 8651323136, 8962772538, 9273578631,
  9583741151, 9893259836, 10202134423, 10510364651, 10817950259, 11124890988, 11431186578, 11736836770, 12041841307, 12346199931,
  12649912385, 12952978414, 13255397762, 13557170175, 13858295399, 14158773181, 14458603269, 14757785411, 15056319355, 15354204851,
  15651441650, 15948029502, 16243968159, 16539257374, 16833896899, 17127886488, 17421225895, 17713914876, 18005953186, 18297340582,
  18588076820, 18878161659, 19167594857, 19456376173, 19744505366, 20031982198, 20318806429, 20604977821, 20890496137, 21175361140,
  21459572594, 21743130263, 22026033912, 22308283308, 22589878217, 22870818406, 23151103643, 23430733696, 23709708335, 23988027329,
  24265690449, 24542697467, 24819048154, 25094742282, 25369779625, 25644159957, 25917883052, 26190948685, 26463356632, 26735106670,
  27006198576, 27276632127, 27546407102, 27815523280, 28083980440, 28351778363, 28618916830, 28885395622, 29151214522, 29416373313,
  29680871778, 29944709701, 30207886867, 30470403062, 30732258072, 30993451683, 31253983683, 31513853859, 31773062000, 32031607896,
  32289491336, 32546712111, 32803270011, 33059164829, 33314396356, 33568964386, 33822868712, 34076109128, 34328685429, 34580597411,
  34831844869, 35082427600, 35332345401, 35581598070, 35830185406, 36078107207, 36325363273, 36571953405, 36817877403, 37063135069,
  37307726204, 37551650612, 37794908095, 38037498458, 38279421504, 38520677039, 38761264869, 39001184800, 39240436639, 39479020193,
  39716935270, 39954181679, 40190759229, 40426667730, 40661906993, 40896476828, 41130377048, 41363607464, 41596167889, 41828058137,
  42059278022, 42289827358, 42519705961, 42748913646, 42977450230, 43205315530, 43432509363, 43659031548, 43884881903, 44110060248,
  44334566403, 44558400188, 44781561425, 45004049935, 45225865541, 45447008066, 45667477333, 45887273166, 46106395390, 46324843831,
  46542618314, 46759718666, 46976144714, 47191896285, 47406973208, 47621375312, 47835102426, 48048154380, 48260531005, 48472232132,
  48683257592, 48893607218, 49103280843, 49312278301, 49520599425, 49728244050, 49935212012, 50141503146, 50347117288, 50552054276,
  50756313947, 50959896139, 51162800691, 51365027441, 51566576230, 51767446898, 51967639286, 52167153235, 52365988587, 52564145184,
  52761622869, 52958421486, 53154540879, 53349980893, 53544741372, 53738822162, 53932223110, 54124944061, 54316984863, 54508345364,
  54699025411, 54889024853, 55078343539, 55266981319, 55454938042, 55642213559, 55828807720, 56014720377, 56199951381, 56384500585,
  56568367841, 56751553001, 56934055920, 57115876451, 57297014448, 57477469766, 57657242260, 57836331785, 58014738198, 58192461354,
  58369501111, 58545857325, 58721529854, 58896518556, 59070823290, 59244443914, 59417380288, 59589632271, 59761199724, 59932082507,
  60102280481, 60271793507, 60440621448, 60608764165, 60776221522, 60942993382, 61109079608, 61274480064, 61439194616, 61603223128,
  61766565466, 61929221495, 62091191083, 62252474096, 62413070402, 62572979868, 62732202364, 62890737758, 63048585919, 63205746718,
  63362220025, 63518005711, 63673103647, 63827513705, 63981235758, 64134269679, 64286615342, 64438272621, 64589241390, 64739521525,
  64889112901, 65038015395, 65186228883, 65333753243, 65480588353, 65626734091, 65772190336, 65916956968, 66061033868, 66204420915,
  66347117992, 66489124980, 66630441761, 66771068218, 66911004235, 67050249696, 67188804486, 67326668490, 67463841593, 67600323682,
  67736114644, 67871214366, 68005622736, 68139339643, 68272364976, 68404698624, 68536340477, 68667290426, 68797548362, 68927114177,
  69055987763, 69184169013, 69311657820, 69438454078, 69564557680, 69689968522, 69814686498, 69938711504, 70062043436, 70184682190,
  70306627663, 70427879753, 70548438357, 70668303373, 70787474699, 70905952234, 71023735877, 71140825527, 71257221084, 71372922448,
  71487929519, 71602242197, 71715860383, 71828783978, 71941012883, 72052546999, 72163386227, 72273530469, 72382979626, 72491733599,
  72599792290, 72707155600, 72813823430, 72919795682, 73025072256, 73129653054, 73233537976, 73336726922, 73439219792, 73541016486,
  73642116903, 73742520941, 73842228499, 73941239475, 74039553767, 74137171272, 74234091888, 74330315513, 74425842044, 74520671379,
  74614803415, 74708238050, 74800975183, 74893014711, 74984356533, 75075000549, 75164946657, 75254194757, 75342744749, 75430596534,
  75517750014, 75604205090, 75689961664, 75775019639, 75859378919, 75943039408, 76026001011, 76108263634, 76189827184, 76270691567,
  76350856692, 76430322468, 76509088804, 76587155611, 76664522801, 76741190286, 76817157980, 76892425796, 76966993650, 77040861458,
  77114029137, 77186496605, 77258263781, 77329330586, 77399696940, 77469362766, 77538327987, 77606592527, 77674156312, 77741019267,
  77807181320, 77872642399, 77937402434, 78001461355, 78064819093, 78127475581, 78189430751, 78250684538, 78311236877, 78371087705,
  78430236958, 78488684573, 78546430490, 78603474648, 78659816987, 78715457448, 78770395973, 78824632505, 78878166987, 78930999362,
  78983129576, 79034557573, 79085283300, 79135306702, 79184627727, 79233246321, 79281162433, 79328376010, 79374887001, 79420695354,
  79465801018, 79510203943, 79553904077, 79596901370, 79639195771, 79680787229, 79721675694, 79761861114, 79801343439, 79840122616,
  79878198594, 79915571321, 79952240744, 79988206810, 80023469464, 80058028652, 80091884318, 80125036406, 80157484858, 80189229616,
  80220270620, 80250607809, 80280241120, 80309170490, 80337395853, 80364917141, 80391734286, 80417847216, 80443255858, 80467960136,
  80491959973, 80515255288, 80537845997, 80559732014, 80580913250, 80601389612, 80621161005, 80640227328, 80658588477, 80676244345,
  80693194819, 80709439782, 80724979111, 80739812679, 80753940353, 80767361993, 80780077452, 80792086578, 80803389209, 80813985176,
  80823874322, 80833056506, 80841531602, 80849299497, 80856360089, 80862713290, 80868359022, 80873297219, 80877527826, 80881050799,
  80883866106, 80885973725, 80887373644, 80888065862, 80888050388, 80887327240, 80885896448, 80883758049, 80880912090, 80877358628,
  80873097729, 80868129466, 80862453922, 80856071189, 80848981367, 80841184565, 80832680899, 80823470493, 80813553479, 80802929996,
  80791600190, 80779564213, 80766822225, 80753374392, 80739220887, 80724361889, 80708797583, 80692528159, 80675553815, 80657874752,
  80639491180, 80620403311, 80600611365, 80580115564, 80558916136, 80537013316, 80514407342, 80491098456, 80467086903, 80442372932,
  80416956798, 80390838757, 80364019071, 80336498003, 80308275821, 80279352795, 80249729199, 80219405308, 80188381401, 80156657758,
  80124234662, 80091112398, 80057291253, 80022771516, 79987553476, 79951637425, 79915023656, 79877712462, 79839704138, 79800998979,
  79761597281, 79721499340, 79680705454, 79639215918, 79597031029, 79554151083, 79510576376, 79466307203, 79421343859, 79375686640,
  79329335847, 79282291780, 79234554736, 79186125010, 79137002896, 79087188684, 79036682663, 78985485117, 78933596332, 78881016590,
  78827746169, 78773785343, 78719134383, 78663793556, 78607763123, 78551043343, 78493634470, 78435536751, 78376750430, 78317275746,
  78257112932, 78196262215, 78134723816, 78072497952, 78009584833, 77945984665, 77881697645, 77816723964, 77751063806, 77684717346,
  77617684753, 77549966187, 77481561800, 77412471734, 77342696123, 77272235092, 77201088757, 77129257223, 77056740585, 76983538929,
  76909652331, 76835080853, 76759824548, 76683883456, 76607257604, 76529947008, 76451951669, 76373271577, 76293906706, 76213857017,
  76133122455, 76051702951, 75969598419, 75886808758, 75803333848, 75719173554, 75634327720, 75548796174, 75462578723, 75375675153,
  75288085232, 75199808704, 75110845292, 75021194694, 74930856584, 74839830610, 74748116394, 74655713530, 74562621582, 74468840084,
  74374368538, 74279206413, 74183353141, 74086808119, 73989570703, 73891640206, 73793015899, 73693697004, 73593682693, 73492972083,
  73391564233, 73289458138, 73186652723, 73083146837, 72978939243, 72874028609, 72768413492, 72662092317, 72555066956, 72447339626,
  72338912690, 72229787940, 72119967145, 72009452030, 71898244322, 71786345727, 71673757931, 71560482597, 71446521343, 71331875790,
  71216547539, 71100538169, 70983849238, 70866482257, 70748438688, 70629720025, 70510327798, 70390263403, 70269528190, 70148123596,
  70026051011, 69903311831, 69779907572, 69655839530, 69531108949, 69405717083, 69279665222, 69152954574, 69025586328, 68897561650,
  68768881685, 68639547556, 68509560395, 68378921312, 68247631364, 68115691586, 67983103023, 67849866697, 67715983672, 67581454926,
  67446281318, 67310463750, 67174003101, 67036900782, 66899157164, 66760773090, 66621749382, 66482086837, 66341786230, 66200848313,
  66059273815, 65917063440, 65774217836, 65630737660, 65486623546, 65341876105, 65196495923, 65050483561, 64903839520, 64756564313,
  64608658428, 64460122328, 64310956451, 64161161171, 64010736874, 63859683922, 63708002651, 63555693368, 63402756356, 63249191871,
  63095000141, 62940181325, 62784735598, 62628663105, 62471963963, 62314638262, 62156686061, 61998107911, 61838904764, 61679076492,
  61518623026, 61357544177, 61195839724, 61033509506, 60870553238, 60706970602, 60542761809, 60377926470, 60212464163, 60046374429,
  59879656775, 59712310673, 59544335557, 59375730925, 59206496136, 59036630511, 58866133330, 58695003941, 58523241543, 58350845295,
  58177814422, 58004147996, 57829845386, 57654905685, 57479327826, 57303110694, 57126253127, 56948753912, 56770611910, 56591825804,
  56412394226, 56232315753, 56051588906, 55870212281, 55688184281, 55505503249, 55322167464, 55138175346, 54953525150, 54768214755,
  54582242292, 54395605747, 54208302898, 54020331688, 53831689717, 53642374808, 53452384358, 53261715903, 53070366824, 52878334394,
  52685615807, 52492208131, 52298108299, 52103313151, 51907819406, 51711623657, 51514722375, 51317111863, 51118788419, 50919748037,
  50719986545, 50519499598, 50318282663, 50116331009, 49913639697, 49710203557, 49506017183, 49301074906, 49095370846, 48888898731,
  48681651960, 48473623574, 48264806217, 48055192099, 47844772951, 47633539968, 47421483770, 47208594253, 46994860537, 46780270842,
  46564812329, 46348470911, 46131230963, 45913074968, 45693982984, 45473930975, 45253489425, 45032718173, 44811644465, 44590173879,
  44368304613, 44146030579, 43923354201, 43700273620, 43476786955, 43252892307, 43028583368, 42803862589, 42578728009, 42353177646,
  42127209499, 41900817023, 41673993588, 41446746236, 41219082094, 40990980551, 40762434748, 40533461232, 40304053112, 40074212927,
  39843962366, 39613265654, 39382115647, 39150514837, 38918470651, 38685970884, 38453013106, 38219594849, 37985713635, 37751366944,
  37516557331, 37281282246, 37045533936, 36809309745, 36572612261, 36335438795, 36097797268, 35859674297, 35621050896, 35381935003,
  35142323735, 34902307784, 34661712847, 34420619208, 34179023851, 33936923721, 33694315719, 33451196704, 33207563491, 32963412851,
  32718735605, 32473534338, 32227805678, 31981546204, 31734752445, 31487420879, 31239541739, 30991117594, 30742144760, 30492619506,
  30242538021, 29991889979, 29740677934, 29488897919, 29236545873, 28983617684, 28730109173, 28476016091, 28221334118, 27966051935,
  27710172010, 27453689800, 27196600681, 26938899948, 26680582814, 26421732180, 26162416419, 25902454186, 25641855089, 25380598842,
  25118679939, 24856108161, 24592862414, 24328936898, 24064420723, 23799212690, 23533306611, 23266696203, 22999375021, 22731336502,
  22462573960, 22193097686, 21922883509, 21651924298, 21380212729, 21107759348, 20834538466, 20560542283, 20285781498, 20010229162,
  19733934459, 19456850519, 19178949075, 18900221110, 18620657335, 18340248242, 18059004928, 17776896469, 17493912570, 17210042676,
  16925275892, 16639623515, 16353051516, 16065548022, 15777100827, 15487731656, 15197411340, 14906074478, 14613761598, 14320446207,
  14026091168, 13730722318, 13434279473, 13136798031, 12838203572, 12538517269, 12237710301, 11935761814, 11632655867, 11328368152,
  11022873156, 10716151943, 10408180838, 10098935299, 9788391554, 9476517243, 9163308277, 8848709268, 8532688327, 8215211828,
  7896243967, 7575746470, 7253679473, 6929999328, 6604660507, 6277613559, 5948816911, 5618198559, 5285696547, 4951243667,
  4614766193, 4276183199, 3935405984, 3592335661, 3246866279, 2898866267, 2548194062, 2194686794, 1838153855, 1478371291,
  1115065294, 747900503, 376449290, 0]

private def c170_out : List Nat :=
[0, 295945401, 591288003, 886027759, 1180164622, 1473698545, 1766629480, 2058957380, 2350682199, 2641803889,
  2932322404, 3222237697, 3511549722, 3800258433, 4088363783, 4375865726, 4662764216, 4949059208, 5234750655, 5519838512,
  5804322733, 6088203273, 6371480087, 6654153129, 6936222355, 7217687720, 7498549178, 7778806685, 8058460197, 8337509669,
  8615955057, 8893796317, 9171033405, 9447666276, 9723694888, 9999119196, 10273939157, 10548154727, 10821765864, 11094772524,
  11367174664, 11638972242, 11910165215, 12180753540, 12450737175, 12720116078, 12988890206, 13257059518, 13524623972, 13791583526,
  14057938138, 14323687767, 14588832372, 14853371912, 15117306346, 15380635633, 15643359733, 15905478605, 16166992209, 16427900505,
  16688203452, 16947901011, 17206993142, 17465479806, 17723360963, 17980636574, 18237306600, 18493371002, 18748829742, 19003682781,
  19257930080, 19511571602, 19764607308, 20017037161, 20268861122, 20520079155, 20770691222, 21020697285, 21270097308, 21518891254,
  21767079086, 22014660768, 22261636263, 22508005536, 22753768550, 22998925269, 23243475658, 23487419682, 23730757305, 23973488492,
  24215613208, 24457131419, 24698043090, 24938348186, 25178046673, 25417138518, 25655623686, 25893502144, 26130773858, 26367438795,
  26603496921, 26838948204, 27073792611, 27308030109, 27541660666, 27774684249, 28007100827, 28238910367, 28470112837, 28700708206,
  28930696442, 29160077514, 29388851391, 29617018041, 29844577434, 30071529539, 30297874326, 30523611764, 30748741822, 30973264471,
  31197179680, 31420487420, 31643187661, 31865280373, 32086765527, 32307643093, 32527913042, 32747575345, 32966629973, 33185076897,
  33402916088, 33620147517, 33836771155, 34052786974, 34268194945, 34482995040, 34697187231, 34910771489, 35123747786, 35336116094,
  35547876385, 35759028631, 35969572803, 36179508874, 36388836817, 36597556603, 36805668205, 37013171595, 37220066746, 37426353631,
  37632032222, 37837102491, 38041564412, 38245417958, 38448663101, 38651299815, 38853328073, 39054747848, 39255559113, 39455761842,
  39655356008, 39854341586, 40052718548, 40250486869, 40447646523, 40644197484, 40840139726, 41035473223, 41230197950, 41424313882,
  41617820993, 41810719258, 42003008652, 42194689151, 42385760729, 42576223362, 42766077026, 42955321697, 43143957350, 43331983962,
  43519401509, 43706209967, 43892409313, 44077999524, 44262980578, 44447352451, 44631115121, 44814268565, 44996812761, 45178747688,
  45360073323, 45540789645, 45720896633, 45900394266, 46079282523, 46257561383, 46435230826, 46612290832, 46788741381, 46964582454,
  47139814031, 47314436093, 47488448621, 47661851596, 47834645001, 48006828817, 48178403026, 48349367611, 48519722555, 48689467840,
  48858603450, 49027129369, 49195045580, 49362352068, 49529048817, 49695135812, 49860613037, 50025480479, 50189738122, 50353385953,
  50516423958, 50678852124, 50840670437, 51001878884, 51162477453, 51322466132, 51481844908, 51640613770, 51798772706, 51956321706,
  52113260758, 52269589852, 52425308978, 52580418126, 52734917286, 52888806449, 53042085606, 53194754749, 53346813868, 53498262956,
  53649102004, 53799331005, 53948949952, 54097958837, 54246357654, 54394146396, 54541325056, 54687893629, 54833852109, 54979200490,
  55123938766, 55268066932, 55411584984, 55554492916, 55696790724, 55838478404, 55979555951, 56120023362, 56259880632, 56399127758,
  56537764736, 56675791563, 56813208235, 56950014749, 57086211102, 57221797291, 57356773313, 57491139165, 57624894845, 57758040349,
  57890575675, 58022500820, 58153815781, 58284520555, 58414615139, 58544099530, 58672973726, 58801237723, 58928891518, 59055935107,
  59182368487, 59308191654, 59433404604, 59558007333, 59681999836, 59805382109, 59928154146, 60050315942, 60171867491, 60292808787,
  60413139823, 60532860592, 60651971086, 60770471297, 60888361216, 61005640834, 61122310140, 61238369123, 61353817772, 61468656075,
  61582884018, 61696501588, 61809508772, 61921905555, 62033691923, 62144867861, 62255433354, 62365388386, 62474732943, 62583467009,
  62691590568, 62799103605, 62906006105, 63012298052, 63117979431, 63223050227, 63327510424, 63431360008, 63534598965, 63637227280,
  63739244940, 63840651931, 63941448240, 64041633854, 64141208760, 64240172947, 64338526404, 64436269120, 64533401084, 64629922287,
  64725832720, 64821132375, 64915821243, 65009899317, 65103366591, 65196223059, 65288468715, 65380103556, 65471127577, 65561540776,
  65651343150, 65740534698, 65829115420, 65917085315, 66004444385, 66091192631, 66177330056, 66262856664, 66347772458, 66432077444,
  66515771628, 66598855016, 66681327617, 66763189439, 66844440491, 66925080783, 67005110327, 67084529134, 67163337218, 67241534592,
  67319121270, 67396097268, 67472462602, 67548217289, 67623361347, 67697894795, 67771817652, 67845129939, 67917831677, 67989922887,
  68061403592, 68132273816, 68202533583, 68272182918, 68341221846, 68409650394, 68477468589, 68544676458, 68611274030, 68677261335,
  68742638401, 68807405260, 68871561942, 68935108479, 68998044903, 69060371247, 69122087545, 69183193830, 69243690136, 69303576498,
  69362852952, 69421519533, 69479576276, 69537023219, 69593860397, 69650087848, 69705705609, 69760713716, 69815112208, 69868901122,
  69922080495, 69974650365, 70026610770, 70077961747, 70128703334, 70178835568, 70228358487, 70277272127, 70325576526, 70373271720,
  70420357745, 70466834636, 70512702429, 70557961159, 70602610860, 70646651565, 70690083308, 70732906120, 70775120033, 70816725078,
  70857721284, 70898108680, 70937887293, 70977057149, 71015618274, 71053570692, 71090914426, 71127649496, 71163775923, 71199293725,
  71234202918, 71268503517, 71302195535, 71335278983, 71367753870, 71399620203, 71430877987, 71461527224, 71491567914, 71521000055,
  71549823641, 71578038665, 71605645116, 71632642980, 71659032240, 71684812876, 71709984864, 71734548178, 71758502786, 71781848653,
  71804585741, 71826714007, 71848233403, 71869143876, 71889445370, 71909137823, 71928221166, 71946695327, 71964560227, 71981815780,
  71998461895, 72014498473, 72029925408, 72044742586, 72058949885, 72072547175, 72085534314, 72097911172, 72109677626, 72120833566,
  72131378893, 72141313516, 72150637353, 72159350331, 72167452384, 72174943453, 72181823489, 72188092450, 72193750300, 72198797011,
  72203232563, 72207056942, 72210270141, 72212872159, 72214863003, 72216242685, 72217011224, 72217168645, 72216714977, 72215650257,
  72213974527, 72211687835, 72208790234, 72205281784, 72201162548, 72196432595, 72191091998, 72185140836, 72178579191, 72171407149,
  72163624801, 72155232242, 72146229571, 72136616890, 72126394305, 72115561926, 72104119865, 72092068239, 72079407167, 72066136772,
  72052257179, 72037768516, 72022670913, 72006964505, 71990649428, 71973725819, 71956193817, 71938053563, 71919305201, 71899948875,
  71879984732, 71859412919, 71838233586, 71816446882, 71794052958, 71771051967, 71747444060, 71723229391, 71698408114, 71672980382,
  71646946349, 71620306169, 71593059997, 71565207985, 71536750287, 71507687056, 71478018443, 71447744600, 71416865677, 71385381824,
  71353293188, 71320599916, 71287302154, 71253400044, 71218893728, 71183783346, 71148069036, 71111750936, 71074829188, 71037303930,
  70999175298, 70960443425, 70921108439, 70881170465, 70840629625, 70799486036, 70757739815, 70715391074, 70672439920, 70628886456,
  70584730780, 70539972984, 70494613155, 70448651376, 70402087723, 70354922267, 70307155073, 70258786200, 70209815701, 70160243622,
  70110070003, 70059294877, 70007918271, 69955940206, 69903360695, 69850179744, 69796397349, 69742013499, 69687028174, 69631441347,
  69575252980, 69518463026, 69461071428, 69403078121, 69344483029, 69285286066, 69225487135, 69165086128, 69104082927, 69042477402,
  68980269410, 68917458797, 68854045395, 68790029024, 68725409490, 68660186586, 68594360089, 68527929763, 68460895356, 68393256602,
  68325013216, 68256164899, 68186711334, 68116652186, 68045987101, 67974715707, 67902837612, 67830352404, 67757259650, 67683558895,
  67609249662, 67534331449, 67458803731, 67382665956, 67305917545, 67228557893, 67150586364, 67072002292, 66992804980, 66912993697,
  66832567676, 66751526114, 66669868168, 66587592954, 66504699543, 66421186959, 66337054175, 66252300112, 66166923632, 66080923533,
  65994298545, 65907047321, 65819168430, 65730660346, 65641521434, 65551749928, 65461347268, 65370314875, 65278654515, 65186368101,
  65093456982, 64999922488, 64905765904, 64810988523, 64715591620, 64619576449, 64522944248, 64425696209, 64327833532, 64229357399,
  64130268972, 64030569396, 63930259769, 63829341145, 63727814613, 63625681297, 63522942193, 63419598252, 63315650515, 63211099978,
  63105947645, 63000194641, 62893841876, 62786890212, 62679340519, 62571193708, 62462450611, 62353112041, 62243178792, 62132651639,
  62021531338, 61909818655, 61797514336, 61684619078, 61571133557, 61457058462, 61342394461, 61227142264, 61111302500, 60994875681,
  60877862363, 60760263083, 60642078907, 60523309869, 60403956477, 60284019216, 60163498552, 60042394929, 59920708770, 59798440477,
  59675590431, 59552158956, 59428146390, 59303553049, 59178379227, 59052625195, 58926291203, 58799377442, 58671884116, 58543811406,
  58415159471, 58285928447, 58156118407, 58025729439, 57894761608, 57763214954, 57631089493, 57498385216, 57365102089, 57231240053,
  57096798983, 56961778768, 56826179273, 56690000335, 56553241765, 56415903346, 56277985351, 56139488453, 56000412255, 55860756419,
  55720520488, 55579703977, 55438306460, 55296327391, 55153766191, 55010622811, 54866896606, 54722586897, 54577692974, 54432214093,
  54286149475, 54139498306, 53992259838, 53844433186, 53696017426, 53547011599, 53397414811, 53247226025, 53096444162, 52945068213,
  52793097016, 52640529706, 52487365148, 52333602045, 52179239056, 52024274794, 51868707823, 51712536781, 51555760133, 51398376291,
  51240383615, 51081780411, 50922565061, 50762735756, 50602290628, 50441227749, 50279545329, 50117241417, 49954313690, 49790760075,
  49626578358, 49461766117, 49296321098, 49130240705, 48963522567, 48796163888, 48628162013, 48459514133, 48290217334, 48120268624,
  47949664886, 47778402872, 47606479241, 47433890533, 47260633163, 47086703428, 46912097456, 46736811374, 46560841006, 46384182013,
  46206829884, 46028779923, 45850027237, 45670566728, 45490393070, 45309500701, 45127883801, 44945536340, 44762451899, 44578623733,
  44394044741, 44208707430, 44022603876, 43835725679, 43648063906, 43459609055, 43270350905, 43080278462, 42889379840, 42697642100,
  42505051063, 42311591022, 42117244391, 41921991170, 41725807291, 41529235612, 41332274391, 41134983468, 40937390089, 40739399833,
  40541010897, 40342217192, 40143021143, 39943420891, 39743414556, 39543000237, 39342171627, 39140931177, 38939276927, 38737206894,
  38534719077, 38331806930, 38128463824, 37924696802, 37720512989, 37515891775, 37310826301, 37105333115, 36899405324, 36693045468,
  36486275237, 36279058855, 36071389178, 35863268697, 35654704841, 35445685404, 35236207956, 35026270028, 34815869143, 34605002782,
  34393673498, 34181878743, 33969610763, 33756866902, 33543649748, 33329956612, 33115795414, 32901152773, 32686009701, 32470374138,
  32254243200, 32037707579, 31820592972, 31602979662, 31384864635, 31166244834, 30947117162, 30727478477, 30507325594, 30286655283,
  30065458367, 29843737429, 29621489098, 29398709953, 29175396524, 28951545287, 28727146477, 28502202662, 28276710157, 28050665233,
  27824064078, 27596896365, 27369164650, 27140864964, 26911993248, 26682545389, 26452517207, 26221904455, 25990702811, 25758900957,
  25526501361, 25293499480, 25059890690, 24825670286, 24590833482, 24355463178, 24119627746, 23883145843, 23646027075, 23408251158,
  23169812585, 22930721137, 22690955720, 22450510534, 22209474689, 21967746985, 21725321236, 21482191157, 21238350305, 20993792115,
  20748509903, 20502513958, 20255780110, 20008301229, 19760069990, 19511096939, 19261356386, 19010840532, 18759560076, 18507488070,
  18254673696, 18001070085, 17746648970, 17491401335, 17235317890, 16978389126, 16720626141, 16461998011, 16202494441, 15942104876,
  15680818422, 15418646375, 15155554705, 14891531540, 14626564675, 14360675834, 14093835848, 13825979316, 13557146766, 13287311704,
  13016436995, 12744548474, 12471585958, 12197584846, 11922470716, 11646264742, 11368938103, 11090469946, 10810844329, 10530036944,
  10248022278, 9964781395, 9680290620, 9394525410, 9107461994, 8819068013, 8529339377, 8238220698, 7945680086, 7651683917,
  7356196385, 7059179218, 6760592551, 6460392736, 6158534245, 5854967626, 5549651307, 5242513285, 4933491602, 4622519051,
  4309521906, 3994419241, 3677122355, 3357532362, 3035543310, 2711023627, 2383831752, 2053804814, 1720752205, 1384449971,
  1044624304, 700939843, 352968960, 0]

private def c171_out : List Nat :=
[0, 291264049, 581931977, 872003770, 1161479413, 1450358890, 1738642187, 2026329288, 2313420179, 2599914845,
  2885813271, 3171115442, 3455821343, 3739930959, 4023444276, 4306361279, 4588681953, 4870406284, 5151534256, 5432065856,
  5712001069, 5991339880, 6270082274, 6548228238, 6825777757, 7102730816, 7379087401, 7654847498, 7930011092, 8204578170,
  8478548717, 8751922719, 9024700161, 9296881030, 9568465312, 9839452992, 10109844057, 10379638493, 10648836286, 10917437422,
  11185441888, 11452849670, 11719660754, 11985875126, 12251492773, 12516513682, 12780937839, 13044765230, 13307995842, 13570629662,
  13832666677, 14094106874, 14354950239, 14615196760, 14874846423, 15133899215, 15392355124, 15650214137, 15907476241, 16164141423,
  16420209671, 16675680972, 16930555314, 17184832684, 17438513070, 17691596459, 17944082840, 18195972200, 18447264527, 18697959809,
  18948058034, 19197559190, 19446463266, 19694770249, 19942480128, 20189592892, 20436108529, 20682027027, 20927348375, 21172072562,
  21416199577, 21659729408, 21902662045, 22144997476, 22386735690, 22627876677, 22868420425, 23108366925, 23347716165, 23586468135,
  23824622824, 24062180222, 24299140318, 24535503103, 24771268566, 25006436697, 25241007485, 25474980921, 25708356995, 25941135697,
  26173317017, 26404900945, 26635887472, 26866276588, 27096068283, 27325262548, 27553859374, 27781858751, 28009260669, 28236065120,
  28462272094, 28687881581, 28912893573, 29137308061, 29361125035, 29584344486, 29806966405, 30028990783, 30250417612, 30471246882,
  30691478584, 30911112709, 31130149248, 31348588192, 31566429532, 31783673260, 32000319366, 32216367841, 32431818676, 32646671862,
  32860927390, 33074585251, 33287645436, 33500107935, 33711972740, 33923239841, 34133909229, 34343980894, 34553454827, 34762331019,
  34970609461, 35178290143, 35385373055, 35591858188, 35797745533, 36003035079, 36207726818, 36411820740, 36615316835, 36818215093,
  37020515505, 37222218061, 37423322751, 37623829566, 37823738496, 38023049531, 38221762662, 38419877878, 38617395170, 38814314529,
  39010635944, 39206359406, 39401484905, 39596012431, 39789941975, 39983273527, 40176007078, 40368142618, 40559680137, 40750619626,
  40940961075, 41130704475, 41319849817, 41508397091, 41696346288, 41883697399, 42070450415, 42256605327, 42442162126, 42627120803,
  42811481349, 42995243756, 43178408015, 43360974117, 43542942054, 43724311818, 43905083400, 44085256792, 44264831987, 44443808976,
  44622187752, 44799968307, 44977150634, 45153734725, 45329720573, 45505108171, 45679897512, 45854088589, 46027681396, 46200675926,
  46373072173, 46544870130, 46716069792, 46886671153, 47056674207, 47226078948, 47394885371, 47563093471, 47730703243, 47897714682,
  48064127783, 48229942542, 48395158954, 48559777016, 48723796723, 48887218072, 49050041059, 49212265680, 49373891933, 49534919814,
  49695349321, 49855180451, 50014413201, 50173047570, 50331083555, 50488521154, 50645360366, 50801601189, 50957243621, 51112287662,
  51266733311, 51420580566, 51573829428, 51726479895, 51878531968, 52029985646, 52180840929, 52331097818, 52480756313, 52629816414,
  52778278122, 52926141438, 53073406363, 53220072898, 53366141044, 53511610803, 53656482175, 53800755163, 53944429768, 54087505992,
  54229983837, 54371863304, 54513144396, 54653827114, 54793911461, 54933397439, 55072285050, 55210574297, 55348265181, 55485357705,
  55621851871, 55757747681, 55893045138, 56027744243, 56161844999, 56295347407, 56428251470, 56560557189, 56692264566, 56823373603,
  56953884301, 57083796661, 57213110684, 57341826371, 57469943723, 57597462740, 57724383422, 57850705769, 57976429781, 58101555456,
  58226082794, 58350011792, 58473342449, 58596074762, 58718208729, 58839744346, 58960681609, 59081020513, 59200761053, 59319903224,
  59438447019, 59556392430, 59673739450, 59790488069, 59906638279, 60022190068, 60137143426, 60251498341, 60365254801, 60478412793,
  60590972304, 60702933321, 60814295830, 60925059817, 61035225268, 61144792168, 61253760502, 61362130256, 61469901415, 61577073964,
  61683647888, 61789623172, 61894999801, 61999777761, 62103957038, 62207537617, 62310519483, 62412902623, 62514687024, 62615872672,
  62716459554, 62816447658, 62915836971, 63014627481, 63112819177, 63210412048, 63307406084, 63403801274, 63499597609, 63594795081,
  63689393680, 63783393399, 63876794231, 63969596169, 64061799207, 64153403340, 64244408563, 64334814872, 64424622264, 64513830736,
  64602440285, 64690450911, 64777862613, 64864675391, 64950889246, 65036504179, 65121520193, 65205937290, 65289755475, 65372974752,
  65455595126, 65537616603, 65619039190, 65699862895, 65780087726, 65859713691, 65938740801, 66017169066, 66094998497, 66172229106,
  66248860905, 66324893908, 66400328129, 66475163583, 66549400286, 66623038253, 66696077501, 66768518048, 66840359912, 66911603112,
  66982247667, 67052293597, 67121740923, 67190589666, 67258839848, 67326491491, 67393544618, 67459999252, 67525855418, 67591113140,
  67655772443, 67719833352, 67783295894, 67846160095, 67908425981, 67970093580, 68031162919, 68091634026, 68151506929, 68210781657,
  68269458238, 68327536701, 68385017075, 68441899389, 68498183672, 68553869953, 68608958262, 68663448628, 68717341080, 68770635647,
  68823332358, 68875431242, 68926932327, 68977835642, 69028141215, 69077849073, 69126959244, 69175471754, 69223386630, 69270703897,
  69317423581, 69363545707, 69409070298, 69453997377, 69498326967, 69542059089, 69585193763, 69627731009, 69669670846, 69711013290,
  69751758358, 69791906065, 69831456424, 69870409447, 69908765145, 69946523527, 69983684601, 70020248372, 70056214844, 70091584019,
  70126355898, 70160530478, 70194107755, 70227087723, 70259470373, 70291255694, 70322443672, 70353034291, 70383027532, 70412423372,
  70441221786, 70469422746, 70497026221, 70524032175, 70550440569, 70576251361, 70601464505, 70626079950, 70650097642, 70673517521,
  70696339524, 70718563582, 70740189621, 70761217563, 70781647322, 70801478808, 70820711924, 70839346567, 70857382626, 70874819984,
  70891658516, 70907898089, 70923538560, 70938579778, 70953021600, 70966863893, 70980106531, 70992749400, 71004792398, 71016235429,
  71027078407, 71037321253, 71046963896, 71056006272, 71064448324, 71072290004, 71079531269, 71086172084, 71092212421, 71097652257,
  71102491578, 71106730374, 71110368642, 71113406385, 71115843612, 71117680337, 71118916581, 71119552368, 71119587730, 71119022703,
  71117857329, 71116091655, 71113725733, 71110759619, 71107193373, 71103027061, 71098260751, 71092894517, 71086928436, 71080362588,
  71073197057, 71065431932, 71057067304, 71048103267, 71038539918, 71028377359, 71017615693, 71006255028, 70994295472, 70981737136,
  70968580134, 70954824585, 70940470607, 70925518321, 70909967848, 70893819312, 70877072839, 70859728556, 70841786591, 70823247073,
  70804110133, 70784375903, 70764044515, 70743116102, 70721590798, 70699468737, 70676750054, 70653434882, 70629523357, 70605015613,
  70579911784, 70554212004, 70527916406, 70501025122, 70473538285, 70445456026, 70416778475, 70387505760, 70357638009, 70327175348,
  70296117902, 70264465793, 70232219142, 70199378068, 70165942687, 70131913117, 70097289478, 70062071888, 70026260461, 69989855307,
  69952856535, 69915264248, 69877078546, 69838299525, 69798927279, 69758961900, 69718403473, 69677252078, 69635507792, 69593170686,
  69550240825, 69506718270, 69462603076, 69417895292, 69372594961, 69326702120, 69280216800, 69233139026, 69185468816, 69137206181,
  69088351128, 69038903655, 68988863754, 68938231408, 68887006593, 68835189276, 68782779416, 68729776963, 68676181859, 68621994035,
  68567213414, 68511839909, 68455873423, 68399313849, 68342161068, 68284414953, 68226075365, 68167142152, 68107615151, 68047494187,
  67986779072, 67925469605, 67863565573, 67801066748, 67737972887, 67674283735, 67609999020, 67545118455, 67479641738, 67413568549,
  67346898553, 67279631395, 67211766703, 67143304085, 67074243132, 67004583413, 66934324477, 66863465852, 66792007043, 66719947530,
  66647286771, 66574024198, 66500159215, 66425691200, 66350619502, 66274943438, 66198662297, 66121775332, 66044281762, 65966180769,
  65887471496, 65808153045, 65728224474, 65647684795, 65566532970, 65484767907, 65402388457, 65319393409, 65235781482, 65151551321,
  65066701488, 64981230450, 64895136567, 64808418068, 64721076348, 64633112783, 64544528733, 64455325897, 64365506126, 64275070707,
  64184020908, 64092357955, 64000083081, 63907197501, 63813702411, 63719598990, 63624888372, 63529571700, 63433650099, 63337124674,
  63239996514, 63142266661, 63043936114, 62945005907, 62845477110, 62745350664, 62644627467, 62543308508, 62441394729, 62338887081,
  62235786638, 62132094258, 62027810751, 61922936937, 61817473676, 61711421751, 61604781926, 61497554946, 61389741537, 61281342407,
  61172358274, 61062789836, 60952637744, 60841902627, 60730585128, 60618685868, 60506205513, 60393144645, 60279503732, 60165283287,
  60050483802, 59935106296, 59819150764, 59702617669, 59585507455, 59467820545, 59349557342, 59230718227, 59111303562, 58991313686,
  58870748883, 58749609451, 58627895667, 58505607785, 58382746038, 58259310636, 58135301732, 58010719493, 57885564063, 57759835564,
  57633534094, 57506659690, 57379212405, 57251192267, 57122599281, 56993433428, 56863694664, 56733382921, 56602498106, 56471040061,
  56339008642, 56206403680, 56073224980, 55939472320, 55805145452, 55670244614, 55534770443, 55398722511, 55262100449, 55124903771,
  54987131963, 54848784570, 54709861016, 54570360696, 54430283529, 54289628842, 54148395930, 54006584055, 53864192447, 53721220301,
  53577666778, 53433531104, 53288812368, 53143509623, 52997621885, 52851148236, 52704087614, 52556438919, 52408201117, 52259373025,
  52109953754, 51959942145, 51809336882, 51658136603, 51506339899, 51353945315, 51200951469, 51047356806, 50893159721, 50738358554,
  50582951594, 50426937204, 50270313559, 50113078774, 49955230904, 49796768143, 49637688525, 49477989712, 49317669617, 49156726011,
  48995156461, 48832958698, 48670130115, 48506668328, 48342570531, 48177834058, 48012456090, 47846433704, 47679763899, 47512443550,
  47344469402, 47175838107, 47006546198, 46836590086, 46665966064, 46494670256, 46322698786, 46150047476, 45976711987, 45802687807,
  45627970242, 45452554403, 45276435194, 45099607295, 44922065150, 44743802947, 44564814665, 44385093897, 44204633911, 44023427621,
  43841467552, 43658745798, 43475253983, 43290983200, 43105923974, 42920066117, 42733398673, 42545909797, 42357586598, 42168414952,
  41978379216, 41787461877, 41595643024, 41402898700, 41209768307, 41016250113, 40822342378, 40628104941, 40433565047, 40238628276,
  40043292825, 39847552605, 39651410042, 39454863276, 39257910426, 39060549592, 38862774467, 38664587502, 38465986737, 38266970189,
  38067535857, 37867677196, 37667387575, 37466674038, 37265543711, 37063975982, 36861963993, 36659524292, 36456649986, 36253343615,
  36049626869, 35845463972, 35640847780, 35435780784, 35230270413, 35024304461, 34817880498, 34610996055, 34403648655, 34195835779,
  33987559980, 33778818710, 33569604215, 33359913839, 33149750170, 32939110519, 32728002807, 32516413651, 32304324064, 32091741986,
  31878664533, 31665182397, 31451121275, 31236561450, 31021499908, 30805933592, 30589859405, 30373274205, 30156174807, 29938557981,
  29720414550, 29501747097, 29282552251, 29062826591, 28842566647, 28621768895, 28400423570, 28178533240, 27956094220, 27733102781,
  27509555111, 27285440883, 27060762653, 26835516452, 26609698221, 26383303847, 26156329150, 25928769883, 25700621725, 25471873356,
  25242527245, 25012578849, 24782023544, 24550856625, 24319073306, 24086756487, 23853974541, 23620546123, 23386480840, 23151758408,
  22916373320, 22680335357, 22443623425, 22206231724, 21968249364, 21729575146, 21490202882, 21250126289, 21009338922, 20767834218,
  20525605491, 20282663032, 20038982669, 19794557273, 19549379519, 19303459953, 19056772885, 18809310516, 18561083545, 18312065024,
  18062304135, 17811754009, 17560386380, 17308192230, 17055162270, 16801286992, 16546577493, 16291002848, 16034552763, 15777216684,
  15518983715, 15259865153, 14999826968, 14738857288, 14476943908, 14214108552, 13950322051, 13685519004, 13419739939, 13152958362,
  12885137138, 12616302102, 12346393071, 12075445444, 11803384799, 11530232310, 11255959156, 10980544484, 10703972352, 10426218452,
  10147257271, 9867069873, 9585632583, 9302920858, 9018910928, 8733570432, 8446895281, 8158830087, 7869342960, 7578400276,
  7285966229, 6992002547, 6696469365, 6399323035, 6100518029, 5800004895, 5497742061, 5193657524, 4887689326, 4579770260,
  4269826600, 3957777420, 3643534019, 3326997511, 3008061944, 2686595747, 2362457357, 2035483904, 1705484780, 1372236031,
  1035463849, 694832873, 349915475, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 973 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 843 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118118463 119034110 1000000 tailC_130_1024 843 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 775461183392 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    775461183392 * 915647 ^ 300 ≤ 3 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 3 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 973, (runPrimalTours 973 130 1024 300 (gsInitList180 973)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 973) (b := 130) (epsP := 1024) (s_sub_b := 843) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118118463) (bp := 119034110) (p := 915647) (q := 1000000)
    (D := 1000000000) (A := 775461183392) (B := 3) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 973 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 804) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 973 170 44000 14 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 803) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 973 171 44000 9 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 802) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 973 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 973 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 289784339 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 973 W14_D_FIN W14_EPS_172 (runCone 973 w14OuterCone c171_out) = 289784339 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 289784339 D24 (56321488 * 56321488) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 973 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 973 973 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 973 973 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 973, (gsSchedUQ24_180 973 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 973 w14OuterStages = (runPrimalTours 973 171 W14_EPS_172 9 (runPrimalTours 973 170 W14_EPS_172 14 (runPrimalTours 973 169 W14_EPS_172 3 (runPrimalTours 973 130 W14_EPS_PRE 300 (gsInitList180 973))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 973 w14OuterStages = (runPrimalTours 973 171 44000 9 (runPrimalTours 973 170 44000 14 (runPrimalTours 973 169 44000 3 (runPrimalTours 973 130 1024 300 (gsInitList180 973))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 973, (runPrimalTours 973 169 44000 3 (runPrimalTours 973 130 1024 300 (gsInitList180 973))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 973, (runPrimalTours 973 170 44000 14 (runPrimalTours 973 169 44000 3 (runPrimalTours 973 130 1024 300 (gsInitList180 973)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 14 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 9 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 973 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 973) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 973) (le_refl 973)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 973) (le_refl 973)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 289784339 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 973 W14_D_FIN W14_EPS_172
            (runCone 973 w14OuterCone (gsSchedUQ24_180 973 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 973 W14_D_FIN W14_EPS_172 (runCone 973 w14OuterCone c171_out) := hmono_n
      _ = 289784339 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((289784339 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((56321488 * 56321488 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
