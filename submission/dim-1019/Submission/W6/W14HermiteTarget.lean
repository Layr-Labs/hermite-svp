import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 1019` Hermite Multiplier (`gamma = 85801438 / 10000 = 8580.143800`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x1 -> 170x23 -> 171x3` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `303909401` (`gamma_exact = 8580.143740 <= 8580.143800`).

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
def W14_GAMMA_NUM : Nat := 85801438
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
[0, 2571353984, 5137656192, 7698906624, 10255105280, 12806252160, 15352347264, 17893390592, 20429382144, 22960321920,
  25486209920, 28007046144, 30522830592, 33033563264, 35539244160, 38039873280, 40535450624, 43025976192, 45511449984, 47991872000,
  50467242240, 52937560704, 55402827392, 57863042304, 60318205440, 62768316800, 65213376384, 67653384192, 70088340224, 72518244480,
  74943096960, 77362897664, 79777646592, 82187343744, 84591989120, 86991582720, 89386124544, 91775614592, 94160052864, 96539439360,
  98913774080, 101283057024, 103647288192, 106006467584, 108360595200, 110709671040, 113053695104, 115392667392, 117726587904, 120055456640,
  122379273600, 124698038784, 127011752192, 129320413824, 131624023680, 133922581760, 136216088064, 138504542592, 140787945344, 143066296320,
  145339595520, 147607842944, 149871038592, 152129182464, 154382274560, 156630314880, 158873303424, 161111240192, 163344125184, 165571958400,
  167794739840, 170012469504, 172225147392, 174432773504, 176635347840, 178832870400, 181025341184, 183212760192, 185395127424, 187572442880,
  189744706560, 191911918464, 194074078592, 196231186944, 198383243520, 200530248320, 202672201344, 204809102592, 206940952064, 209067749760,
  211189495680, 213306189824, 215417832192, 217524422784, 219625961600, 221722448640, 223813883904, 225900267392, 227981599104, 230057879040,
  232129107200, 234195283584, 236256408192, 238312481024, 240363502080, 242409471360, 244450388864, 246486254592, 248517068544, 250542830720,
  252563541120, 254579199744, 256589806592, 258595361664, 260595864960, 262591316480, 264581716224, 266567064192, 268547360384, 270522604800,
  272492797440, 274457938304, 276418027392, 278373064704, 280323050240, 282267984000, 284207865984, 286142696192, 288072474624, 289997201280,
  291916876160, 293831499264, 295741070592, 297645590144, 299545057920, 301439473920, 303328838144, 305213150592, 307092411264, 308966620160,
  310835777280, 312699882624, 314558936192, 316412937984, 318261888000, 320105786240, 321944632704, 323778427392, 325607170304, 327430861440,
  329249500800, 331063088384, 332871624192, 334675108224, 336473540480, 338266920960, 340055249664, 341838526592, 343616751744, 345389925120,
  347158046720, 348921116544, 350679134592, 352432100864, 354180015360, 355922878080, 357660689024, 359393448192, 361121155584, 362843811200,
  364561415040, 366273967104, 367981467392, 369683915904, 371381312640, 373073657600, 374760950784, 376443192192, 378120381824, 379792519680,
  381459605760, 383121640064, 384778622592, 386430553344, 388077432320, 389719259520, 391356034944, 392987758592, 394614430464, 396236050560,
  397852618880, 399464135424, 401070600192, 402672013184, 404268374400, 405859683840, 407445941504, 409027147392, 410603301504, 412174403840,
  413740454400, 415301453184, 416857400192, 418408295424, 419954138880, 421494930560, 423030670464, 424561358592, 426086994944, 427607579520,
  429123112320, 430633593344, 432139022592, 433639400064, 435134725760, 436624999680, 438110221824, 439590392192, 441065510784, 442535577600,
  444000592640, 445460555904, 446915467392, 448365327104, 449810135040, 451249891200, 452684595584, 454114248192, 455538849024, 456958398080,
  458372895360, 459782340864, 461186734592, 462586076544, 463980366720, 465369605120, 466753791744, 468132926592, 469507009664, 470876040960,
  472240020480, 473598948224, 474952824192, 476301648384, 477645420800, 478984141440, 480317810304, 481646427392, 482969992704, 484288506240,
  485601968000, 486910377984, 488213736192, 489512042624, 490805297280, 492093500160, 493376651264, 494654750592, 495927798144, 497195793920,
  498458737920, 499716630144, 500969470592, 502217259264, 503459996160, 504697681280, 505930314624, 507157896192, 508380425984, 509597904000,
  510810330240, 512017704704, 513220027392, 514417298304, 515609517440, 516796684800, 517978800384, 519155864192, 520327876224, 521494836480,
  522656744960, 523813601664, 524965406592, 526112159744, 527253861120, 528390510720, 529522108544, 530648654592, 531770148864, 532886591360,
  533997982080, 535104321024, 536205608192, 537301843584, 538393027200, 539479159040, 540560239104, 541636267392, 542707243904, 543773168640,
  544834041600, 545889862784, 546940632192, 547986349824, 549027015680, 550062629760, 551093192064, 552118702592, 553139161344, 554154568320,
  555164923520, 556170226944, 557170478592, 558165678464, 559155826560, 560140922880, 561120967424, 562095960192, 563065901184, 564030790400,
  564990627840, 565945413504, 566895147392, 567839829504, 568779459840, 569714038400, 570643565184, 571568040192, 572487463424, 573401834880,
  574311154560, 575215422464, 576114638592, 577008802944, 577897915520, 578781976320, 579660985344, 580534942592, 581403848064, 582267701760,
  583126503680, 583980253824, 584828952192, 585672598784, 586511193600, 587344736640, 588173227904, 588996667392, 589815055104, 590628391040,
  591436675200, 592239907584, 593038088192, 593831217024, 594619294080, 595402319360, 596180292864, 596953214592, 597721084544, 598483902720,
  599241669120, 599994383744, 600742046592, 601484657664, 602222216960, 602954724480, 603682180224, 604404584192, 605121936384, 605834236800,
  606541485440, 607243682304, 607940827392, 608632920704, 609319962240, 610001952000, 610678889984, 611350776192, 612017610624, 612679393280,
  613336124160, 613987803264, 614634430592, 615276006144, 615912529920, 616544001920, 617170422144, 617791790592, 618408107264, 619019372160,
  619625585280, 620226746624, 620822856192, 621413913984, 621999920000, 622580874240, 623156776704, 623727627392, 624293426304, 624854173440,
  625409868800, 625960512384, 626506104192, 627046644224, 627582132480, 628112568960, 628637953664, 629158286592, 629673567744, 630183797120,
  630688974720, 631189100544, 631684174592, 632174196864, 632659167360, 633139086080, 633613953024, 634083768192, 634548531584, 635008243200,
  635462903040, 635912511104, 636357067392, 636796571904, 637231024640, 637660425600, 638084774784, 638504072192, 638918317824, 639327511680,
  639731653760, 640130744064, 640524782592, 640913769344, 641297704320, 641676587520, 642050418944, 642419198592, 642782926464, 643141602560,
  643495226880, 643843799424, 644187320192, 644525789184, 644859206400, 645187571840, 645510885504, 645829147392, 646142357504, 646450515840,
  646753622400, 647051677184, 647344680192, 647632631424, 647915530880, 648193378560, 648466174464, 648733918592, 648996610944, 649254251520,
  649506840320, 649754377344, 649996862592, 650234296064, 650466677760, 650694007680, 650916285824, 651133512192, 651345686784, 651552809600,
  651754880640, 651951899904, 652143867392, 652330783104, 652512647040, 652689459200, 652861219584, 653027928192, 653189585024, 653346190080,
  653497743360, 653644244864, 653785694592, 653922092544, 654053438720, 654179733120, 654300975744, 654417166592, 654528305664, 654634392960,
  654735428480, 654831412224, 654922344192, 655008224384, 655089052800, 655164829440, 655235554304, 655301227392, 655361848704, 655417418240,
  655467936000, 655513401984, 655553816192, 655589178624, 655619489280, 655644748160, 655664955264, 655680110592, 655690214144, 655695265920,
  655695265920, 655690214144, 655680110592, 655664955264, 655644748160, 655619489280, 655589178624, 655553816192, 655513401984, 655467936000,
  655417418240, 655361848704, 655301227392, 655235554304, 655164829440, 655089052800, 655008224384, 654922344192, 654831412224, 654735428480,
  654634392960, 654528305664, 654417166592, 654300975744, 654179733120, 654053438720, 653922092544, 653785694592, 653644244864, 653497743360,
  653346190080, 653189585024, 653027928192, 652861219584, 652689459200, 652512647040, 652330783104, 652143867392, 651951899904, 651754880640,
  651552809600, 651345686784, 651133512192, 650916285824, 650694007680, 650466677760, 650234296064, 649996862592, 649754377344, 649506840320,
  649254251520, 648996610944, 648733918592, 648466174464, 648193378560, 647915530880, 647632631424, 647344680192, 647051677184, 646753622400,
  646450515840, 646142357504, 645829147392, 645510885504, 645187571840, 644859206400, 644525789184, 644187320192, 643843799424, 643495226880,
  643141602560, 642782926464, 642419198592, 642050418944, 641676587520, 641297704320, 640913769344, 640524782592, 640130744064, 639731653760,
  639327511680, 638918317824, 638504072192, 638084774784, 637660425600, 637231024640, 636796571904, 636357067392, 635912511104, 635462903040,
  635008243200, 634548531584, 634083768192, 633613953024, 633139086080, 632659167360, 632174196864, 631684174592, 631189100544, 630688974720,
  630183797120, 629673567744, 629158286592, 628637953664, 628112568960, 627582132480, 627046644224, 626506104192, 625960512384, 625409868800,
  624854173440, 624293426304, 623727627392, 623156776704, 622580874240, 621999920000, 621413913984, 620822856192, 620226746624, 619625585280,
  619019372160, 618408107264, 617791790592, 617170422144, 616544001920, 615912529920, 615276006144, 614634430592, 613987803264, 613336124160,
  612679393280, 612017610624, 611350776192, 610678889984, 610001952000, 609319962240, 608632920704, 607940827392, 607243682304, 606541485440,
  605834236800, 605121936384, 604404584192, 603682180224, 602954724480, 602222216960, 601484657664, 600742046592, 599994383744, 599241669120,
  598483902720, 597721084544, 596953214592, 596180292864, 595402319360, 594619294080, 593831217024, 593038088192, 592239907584, 591436675200,
  590628391040, 589815055104, 588996667392, 588173227904, 587344736640, 586511193600, 585672598784, 584828952192, 583980253824, 583126503680,
  582267701760, 581403848064, 580534942592, 579660985344, 578781976320, 577897915520, 577008802944, 576114638592, 575215422464, 574311154560,
  573401834880, 572487463424, 571568040192, 570643565184, 569714038400, 568779459840, 567839829504, 566895147392, 565945413504, 564990627840,
  564030790400, 563065901184, 562095960192, 561120967424, 560140922880, 559155826560, 558165678464, 557170478592, 556170226944, 555164923520,
  554154568320, 553139161344, 552118702592, 551093192064, 550062629760, 549027015680, 547986349824, 546940632192, 545889862784, 544834041600,
  543773168640, 542707243904, 541636267392, 540560239104, 539479159040, 538393027200, 537301843584, 536205608192, 535104321024, 533997982080,
  532886591360, 531770148864, 530648654592, 529522108544, 528390510720, 527253861120, 526112159744, 524965406592, 523813601664, 522656744960,
  521494836480, 520327876224, 519155864192, 517978800384, 516796684800, 515609517440, 514417298304, 513220027392, 512017704704, 510810330240,
  509597904000, 508380425984, 507157896192, 505930314624, 504697681280, 503459996160, 502217259264, 500969470592, 499716630144, 498458737920,
  497195793920, 495927798144, 494654750592, 493376651264, 492093500160, 490805297280, 489512042624, 488213736192, 486910377984, 485601968000,
  484288506240, 482969992704, 481646427392, 480317810304, 478984141440, 477645420800, 476301648384, 474952824192, 473598948224, 472240020480,
  470876040960, 469507009664, 468132926592, 466753791744, 465369605120, 463980366720, 462586076544, 461186734592, 459782340864, 458372895360,
  456958398080, 455538849024, 454114248192, 452684595584, 451249891200, 449810135040, 448365327104, 446915467392, 445460555904, 444000592640,
  442535577600, 441065510784, 439590392192, 438110221824, 436624999680, 435134725760, 433639400064, 432139022592, 430633593344, 429123112320,
  427607579520, 426086994944, 424561358592, 423030670464, 421494930560, 419954138880, 418408295424, 416857400192, 415301453184, 413740454400,
  412174403840, 410603301504, 409027147392, 407445941504, 405859683840, 404268374400, 402672013184, 401070600192, 399464135424, 397852618880,
  396236050560, 394614430464, 392987758592, 391356034944, 389719259520, 388077432320, 386430553344, 384778622592, 383121640064, 381459605760,
  379792519680, 378120381824, 376443192192, 374760950784, 373073657600, 371381312640, 369683915904, 367981467392, 366273967104, 364561415040,
  362843811200, 361121155584, 359393448192, 357660689024, 355922878080, 354180015360, 352432100864, 350679134592, 348921116544, 347158046720,
  345389925120, 343616751744, 341838526592, 340055249664, 338266920960, 336473540480, 334675108224, 332871624192, 331063088384, 329249500800,
  327430861440, 325607170304, 323778427392, 321944632704, 320105786240, 318261888000, 316412937984, 314558936192, 312699882624, 310835777280,
  308966620160, 307092411264, 305213150592, 303328838144, 301439473920, 299545057920, 297645590144, 295741070592, 293831499264, 291916876160,
  289997201280, 288072474624, 286142696192, 284207865984, 282267984000, 280323050240, 278373064704, 276418027392, 274457938304, 272492797440,
  270522604800, 268547360384, 266567064192, 264581716224, 262591316480, 260595864960, 258595361664, 256589806592, 254579199744, 252563541120,
  250542830720, 248517068544, 246486254592, 244450388864, 242409471360, 240363502080, 238312481024, 236256408192, 234195283584, 232129107200,
  230057879040, 227981599104, 225900267392, 223813883904, 221722448640, 219625961600, 217524422784, 215417832192, 213306189824, 211189495680,
  209067749760, 206940952064, 204809102592, 202672201344, 200530248320, 198383243520, 196231186944, 194074078592, 191911918464, 189744706560,
  187572442880, 185395127424, 183212760192, 181025341184, 178832870400, 176635347840, 174432773504, 172225147392, 170012469504, 167794739840,
  165571958400, 163344125184, 161111240192, 158873303424, 156630314880, 154382274560, 152129182464, 149871038592, 147607842944, 145339595520,
  143066296320, 140787945344, 138504542592, 136216088064, 133922581760, 131624023680, 129320413824, 127011752192, 124698038784, 122379273600,
  120055456640, 117726587904, 115392667392, 113053695104, 110709671040, 108360595200, 106006467584, 103647288192, 101283057024, 98913774080,
  96539439360, 94160052864, 91775614592, 89386124544, 86991582720, 84591989120, 82187343744, 79777646592, 77362897664, 74943096960,
  72518244480, 70088340224, 67653384192, 65213376384, 62768316800, 60318205440, 57863042304, 55402827392, 52937560704, 50467242240,
  47991872000, 45511449984, 43025976192, 40535450624, 38039873280, 35539244160, 33033563264, 30522830592, 28007046144, 25486209920,
  22960321920, 20429382144, 17893390592, 15352347264, 12806252160, 10255105280, 7698906624, 5137656192, 2571353984, 0]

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
[0, 366788006, 732856506, 1098205501, 1462834991, 1826744976, 2189935456, 2552406431, 2914157901, 3275189865,
  3635502324, 3995095278, 4353968727, 4712122671, 5069557110, 5426272044, 5782267473, 6137543396, 6492099814, 6845936727,
  7199054135, 7551452038, 7903130436, 8254089329, 8604328717, 8953848600, 9302648978, 9650729851, 9998091219, 10344733082,
  10690655440, 11035858293, 11380341641, 11724105484, 12067149822, 12409474655, 12751079983, 13091965806, 13432132124, 13771578937,
  14110306245, 14448314048, 14785602346, 15122171139, 15458020427, 15793150210, 16127560488, 16461251261, 16794222529, 17126474292,
  17458006551, 17788819305, 18118912554, 18448286298, 18776940537, 19104875271, 19432090500, 19758586224, 20084362443, 20409419157,
  20733756366, 21057374071, 21380272271, 21702450966, 22023910156, 22344649841, 22664670021, 22983970696, 23302551866, 23620413531,
  23937555691, 24253978346, 24569681496, 24884665141, 25198929281, 25512473916, 25825299046, 26137404671, 26448790791, 26759457405,
  27069404514, 27378632118, 27687140217, 27994928811, 28301997900, 28608347483, 28913977561, 29218888134, 29523079202, 29826550764,
  30129302821, 30431335373, 30732648420, 31033241961, 31333115997, 31632270527, 31930705552, 32228421072, 32525417086, 32821693595,
  33117250598, 33412088096, 33706206088, 33999604575, 34292283556, 34584243032, 34875483002, 35166003467, 35455804426, 35744885880,
  36033247828, 36320890271, 36607813208, 36894016640, 37179500566, 37464264987, 37748309902, 38031635312, 38314241217, 38596127616,
  38877294510, 39157741898, 39437469781, 39716478159, 39994767031, 40272336398, 40549186260, 40825316617, 41100727468, 41375418814,
  41649390655, 41922642991, 42195175822, 42466989148, 42738082969, 43008457285, 43278112096, 43547047402, 43815263204, 44082759501,
  44349536293, 44615593581, 44880931364, 45145549642, 45409448416, 45672627685, 45935087450, 46196827710, 46457848466, 46718149718,
  46977731465, 47236593708, 47494736447, 47752159682, 48008863413, 48264847639, 48520112361, 48774657579, 49028483293, 49281589503,
  49533976209, 49785643411, 50036591109, 50286819303, 50536327993, 50785117179, 51033186860, 51280537037, 51527167710, 51773078879,
  52018270544, 52262742705, 52506495361, 52749528513, 52991842161, 53233436304, 53474310943, 53714466078, 53953901708, 54192617833,
  54430614454, 54667891570, 54904449181, 55140287287, 55375405888, 55609804984, 55843484575, 56076444661, 56308685242, 56540206317,
  56771007887, 57001089951, 57230452510, 57459095563, 57687019110, 57914223151, 58140707686, 58366472715, 58591518238, 58815844254,
  59039450764, 59262337767, 59484505264, 59705953254, 59926681737, 60146690713, 60365980182, 60584550144, 60802400599, 61019531547,
  61235942988, 61451634921, 61666607347, 61880860266, 62094393677, 62307207581, 62519301977, 62730676866, 62941332247, 63151268121,
  63360484487, 63568981346, 63776758697, 63983816541, 64190154877, 64395773706, 64600673028, 64804852842, 65008313149, 65211053949,
  65413075242, 65614377029, 65814959309, 66014822083, 66213965350, 66412389111, 66610093366, 66807078115, 67003343359, 67198889097,
  67393715330, 67587822058, 67781209281, 67973877000, 68165825214, 68357053924, 68547563131, 68737352834, 68926423034, 69114773731,
  69302404925, 69489316617, 69675508807, 69860981495, 70045734681, 70229768366, 70413082549, 70595677231, 70777552413, 70958708094,
  71139144275, 71318860956, 71497858137, 71676135818, 71853694000, 72030532682, 72206651865, 72382051549, 72556731733, 72730692418,
  72903933604, 73076455291, 73248257479, 73419340168, 73589703358, 73759347048, 73928271239, 74096475931, 74263961123, 74430726815,
  74596773007, 74762099699, 74926706891, 75090594582, 75253762772, 75416211461, 75577940648, 75738950333, 75899240516, 76058811196,
  76217662373, 76375794046, 76533206215, 76689898879, 76845872038, 77001125692, 77155659840, 77309474481, 77462569615, 77614945241,
  77766601359, 77917537968, 78067755068, 78217252658, 78366030738, 78514089307, 78661428365, 78808047911, 78953947944, 79099128464,
  79243589470, 79387330962, 79530352939, 79672655401, 79814238348, 79955101779, 80095245693, 80234670091, 80373374972, 80511360335,
  80648626180, 80785172507, 80920999316, 81056106607, 81190494379, 81324162632, 81457111367, 81589340583, 81720850280, 81851640458,
  81981711117, 82111062258, 82239693881, 82367605986, 82494798573, 82621271643, 82747025196, 82872059232, 82996373752, 83119968757,
  83242844247, 83365000223, 83486436686, 83607153637, 83727151076, 83846429004, 83964987423, 84082826333, 84199945736, 84316345632,
  84432026023, 84546986910, 84661228294, 84774750177, 84887552560, 84999635444, 85110998831, 85221642722, 85331567119, 85440772023,
  85549257436, 85657023359, 85764069794, 85870396743, 85976004207, 86080892187, 86185060685, 86288509703, 86391239242, 86493249303,
  86594539888, 86695110998, 86794962634, 86894094797, 86992507489, 87090200710, 87187174461, 87283428743, 87378963556, 87473778900,
  87567874776, 87661251184, 87753908124, 87845845595, 87937063597, 88027562129, 88117341191, 88206400782, 88294740900, 88382361544,
  88469262713, 88555444405, 88640906619, 88725649353, 88809672604, 88892976371, 88975560651, 89057425441, 89138570740, 89218996544,
  89298702851, 89377689658, 89455956961, 89533504758, 89610333046, 89686441822, 89761831082, 89836500824, 89910451043, 89983681737,
  90056192903, 90127984537, 90199056635, 90269409195, 90339042213, 90407955687, 90476149613, 90543623988, 90610378809, 90676414073,
  90741729777, 90806325919, 90870202496, 90933359506, 90995796946, 91057514814, 91118513109, 91178791828, 91238350970, 91297190534,
  91355310518, 91412710921, 91469391743, 91525352983, 91580594640, 91635116715, 91688919208, 91742002119, 91794365448, 91846009197,
  91896933367, 91947137959, 91996622975, 92045388417, 92093434287, 92140760588, 92187367322, 92233254493, 92278422104, 92322870159,
  92366598662, 92409607617, 92451897028, 92493466900, 92534317239, 92574448049, 92613859336, 92652551106, 92690523365, 92727776119,
  92764309375, 92800123139, 92835217419, 92869592221, 92903247553, 92936183422, 92968399836, 92999896802, 93030674328, 93060732422,
  93090071093, 93118690348, 93146590195, 93173770642, 93200231698, 93225973370, 93250995667, 93275298596, 93298882165, 93321746382,
  93343891254, 93365316788, 93386022991, 93406009870, 93425277431, 93443825679, 93461654620, 93478764259, 93495154601, 93510825649,
  93525777406, 93540009875, 93553523057, 93566316953, 93578391563, 93589746886, 93600382920, 93610299662, 93619497108, 93627975251,
  93635734085, 93642773601, 93649093788, 93654694635, 93659576128, 93663738251, 93667180989, 93669904324, 93671908237, 93673192709,
  93673757719, 93673603247, 93672729271, 93671135769, 93668822719, 93665790099, 93662037886, 93657566058, 93652374592, 93646463467,
  93639832660, 93632482150, 93624411915, 93615621935, 93606112190, 93595882661, 93584933329, 93573264177, 93560875187, 93547766343,
  93533937631, 93519389036, 93504120545, 93488132147, 93471423830, 93453995586, 93435847406, 93416979283, 93397391211, 93377083186,
  93356055204, 93334307265, 93311839367, 93288651512, 93264743703, 93240115943, 93214768238, 93188700595, 93161913023, 93134405532,
  93106178134, 93077230842, 93047563670, 93017176635, 92986069754, 92954243047, 92921696534, 92888430236, 92854444178, 92819738383,
  92784312878, 92748167689, 92711302845, 92673718375, 92635414310, 92596390681, 92556647521, 92516184864, 92475002744, 92433101196,
  92390480257, 92347139963, 92303080352, 92258301461, 92212803330, 92166585997, 92119649502, 92071993885, 92023619185, 91974525442,
  91924712696, 91874180987, 91822930355, 91770960839, 91718272477, 91664865309, 91610739372, 91555894703, 91500331338, 91444049313,
  91387048662, 91329329417, 91270891610, 91211735271, 91151860429, 91091267110, 91029955338, 90967925136, 90905176524, 90841709520,
  90777524139, 90712620393, 90646998291, 90580657839, 90513599040, 90445821893, 90377326393, 90308112531, 90238180293, 90167529662,
  90096160615, 90024073124, 89951267157, 89877742674, 89803499631, 89728537976, 89652857652, 89576458594, 89499340730, 89421503980,
  89342948256, 89263673460, 89183679486, 89102966219, 89021533532, 88939381288, 88856509337, 88772917519, 88688605659, 88603573568,
  88517821042, 88431347861, 88344153787, 88256238599, 88167602095, 88078244091, 87988164419, 87897362925, 87805839474, 87713593949,
  87620626245, 87526936271, 87432523951, 87337389222, 87241532037, 87144952360, 87047650168, 86949625452, 86850878214, 86751408468,
  86651216238, 86550301561, 86448664483, 86346305061, 86243223362, 86139419461, 86034893443, 85929645402, 85823675440, 85716983667,
  85609570201, 85501435166, 85392578694, 85283000923, 85172701998, 85061682069, 84949941293, 84837479830, 84724297846, 84610395511,
  84495772999, 84380430489, 84264368161, 84147586206, 84030084825, 83911864222, 83792924602, 83673266170, 83552889132, 83431793694,
  83309980062, 83187448442, 83064199043, 82940232072, 82815547736, 82690146239, 82564027781, 82437192560, 82309640770, 82181372603,
  82052388246, 81922687883, 81792271691, 81661139844, 81529292510, 81396729850, 81263452022, 81129459175, 80994751455, 80859329001,
  80723191944, 80586340407, 80448774503, 80310494337, 80171500003, 80031791587, 79891369163, 79750232794, 79608382531, 79465818414,
  79322540471, 79178548716, 79033843150, 78888423761, 78742290523, 78595443394, 78447882315, 78299607213, 78150617996, 78000914555,
  77850496763, 77699364474, 77547517523, 77394955723, 77241678867, 77087686726, 76932979048, 76777555558, 76621415956, 76464559916,
  76306987087, 76148697088, 75989689511, 75829963919, 75669519843, 75508356784, 75346474207, 75183871543, 75020548186, 74856503491,
  74691736774, 74526247307, 74360034320, 74193096995, 74025434467, 73857045820, 73687930082, 73518086225, 73347513159, 73176209731,
  73004174718, 72831406825, 72657904677, 72483666814, 72308691686, 72132977641, 71956522918, 71779325636, 71601383777, 71422695173,
  71243257479, 71063068140, 70882129280, 70700443066, 70518011546, 70334836606, 70150920179, 69966264161, 69780871132, 69594742309,
  69407879519, 69220284551, 69031959157, 68842905052, 68653123913, 68462617380, 68271387056, 68079434461, 67886761123, 67693368532,
  67499258140, 67304431362, 67108889575, 66912634070, 66715666147, 66517987070, 66319598062, 66120500309, 65920694908, 65720182967,
  65518965555, 65317043702, 65114418399, 64911090595, 64707061202, 64502331089, 64296901034, 64090771826, 63883944214, 63676418905,
  63468196565, 63259277817, 63049663919, 62839356644, 62628356356, 62416663492, 62204278327, 61991201094, 61777432098, 61562971480,
  61347819335, 61131976443, 60915442800, 60698218354, 60480303006, 60261696606, 60042398957, 59822409812, 59601729003, 59380356180,
  59158290940, 58935532826, 58712081466, 58487936295, 58263096690, 58037562116, 57811331836, 57584405496, 57356782384, 57128461577,
  56899442090, 56669722873, 56439302812, 56208180886, 55976355846, 55743826371, 55510591072, 55276648484, 55041997242, 54806635730,
  54570562252, 54333775033, 54096272477, 53858052777, 53619113638, 53379453093, 53139068986, 52897958894, 52656120611, 52413551484,
  52170249154, 51926210708, 51681433418, 51435914355, 51189650454, 50942638549, 50694875314, 50446357250, 50197080742, 49947042020,
  49696237154, 49444662062, 49192312446, 48939184009, 48685272061, 48430571704, 48175077819, 47918785052, 47661687796, 47403780182,
  47145056050, 46885508938, 46625132055, 46363918343, 46101860246, 45838949790, 45575178546, 45310537586, 45045017429, 44778607988,
  44511298493, 44243077447, 43973932432, 43703850042, 43432815726, 43160813587, 42887826139, 42613833941, 42338815149, 42062744852,
  41785593354, 41507966207, 41229871334, 40951295356, 40672219289, 40392651074, 40112587830, 39832120253, 39551074043, 39269529485,
  38987483567, 38704933237, 38421875400, 38138306917, 37854224607, 37569625243, 37284499650, 36998850416, 36712674173, 36425967503,
  36138726939, 35850948962, 35562623809, 35273754053, 34984336013, 34694365963, 34403840095, 34112748086, 33821092497, 33528869363,
  33236074628, 32942704184, 32648753856, 32354219400, 32059096501, 31763373844, 31467053902, 31170132137, 30872603930, 30574464582,
  30275709310, 29976421021, 29676668094, 29376269189, 29075233919, 28773542005, 28471187947, 28168181532, 27864501672, 27560142573,
  27255193352, 26949552817, 26643214787, 26336172986, 26028420977, 25719952203, 25410759988, 25100854629, 24790211964, 24478824870,
  24166686032, 23853806005, 23540159109, 23225737553, 22910552046, 22594575650, 22277857558, 21960350911, 21642027453, 21322878179,
  21002893811, 20682064853, 20360402415, 20037875586, 19714474085, 19390187370, 19065004562, 18738936971, 18411950584, 18084033545,
  17755173665, 17425392686, 17094661457, 16762914596, 16430192652, 16096469151, 15761706979, 15425931995, 15089084039, 14751198535,
  14412201088, 14072112899, 13730905176, 13388557096, 13045052750, 12700367864, 12354476960, 12007361142, 11658996775, 11309359359,
  10958425170, 10606161897, 10252565504, 9897580660, 9541175536, 9183316574, 8823968040, 8463091739, 8100647891, 7736592942,
  7370881465, 7003464123, 6634299468, 6263315638, 5890450833, 5515638025, 5138803693, 4759867147, 4378739961, 3995323574,
  3609512426, 3221175422, 2830171598, 2436338850, 2039487593, 1639395307, 1235790330, 828340885, 416626505, 0]

private def eVec130 : List Nat :=
[0, 3769915, 7536673, 11300238, 15060577, 18817657, 22571444, 26321904, 30069004, 33812711,
  37552991, 41289811, 45023138, 48752938, 52479178, 56201826, 59920848, 63636211, 67347883, 71055830,
  74760021, 78460422, 82157001, 85849724, 89538561, 93223477, 96904442, 100581422, 104254386, 107923300,
  111588134, 115248855, 118905431, 122557831, 126206022, 129849972, 133489650, 137125025, 140756065, 144382738,
  148005012, 151622858, 155236242, 158845135, 162449504, 166049319, 169644549, 173235163, 176821130, 180402418,
  183978999, 187550840, 191117912, 194680183, 198237623, 201790203, 205337891, 208880657, 212418472, 215951304,
  219479125, 223001904, 226519612, 230032218, 233539693, 237042007, 240539131, 244031035, 247517689, 250999066,
  254475134, 257945865, 261411230, 264871200, 268325746, 271774839, 275218450, 278656550, 282089112, 285516105,
  288937502, 292353275, 295763394, 299167832, 302566561, 305959552, 309346778, 312728209, 316103820, 319473581,
  322837465, 326195445, 329547492, 332893580, 336233681, 339567768, 342895813, 346217789, 349533670, 352843428,
  356147036, 359444468, 362735696, 366020695, 369299437, 372571896, 375838046, 379097860, 382351313, 385598377,
  388839027, 392073237, 395300980, 398522232, 401736966, 404945157, 408146779, 411341806, 414530214, 417711976,
  420887069, 424055465, 427217142, 430372072, 433520232, 436661597, 439796142, 442923842, 446044673, 449158611,
  452265630, 455365708, 458458818, 461544938, 464624044, 467696111, 470761115, 473819034, 476869842, 479913517,
  482950035, 485979373, 489001507, 492016414, 495024072, 498024456, 501017544, 504003313, 506981740, 509952803,
  512916479, 515872745, 518821580, 521762960, 524696863, 527623268, 530542152, 533453494, 536357271, 539253461,
  542142043, 545022996, 547896297, 550761926, 553619861, 556470081, 559312564, 562147290, 564974237, 567793385,
  570604714, 573408201, 576203827, 578991572, 581771414, 584543334, 587307310, 590063325, 592811356, 595551384,
  598283390, 601007353, 603723254, 606431073, 609130792, 611822390, 614505848, 617181147, 619848268, 622507192,
  625157900, 627800374, 630434593, 633060541, 635678199, 638287547, 640888568, 643481243, 646065554, 648641484,
  651209014, 653768127, 656318804, 658861028, 661394782, 663920048, 666436808, 668945046, 671444744, 673935885,
  676418452, 678892429, 681357798, 683814542, 686262646, 688702093, 691132866, 693554948, 695968325, 698372979,
  700768895, 703156057, 705534449, 707904054, 710264859, 712616846, 714960002, 717294309, 719619754, 721936321,
  724243994, 726542760, 728832603, 731113509, 733385462, 735648448, 737902454, 740147464, 742383464, 744610440,
  746828379, 749037266, 751237087, 753427828, 755609477, 757782019, 759945441, 762099729, 764244871, 766380853,
  768507662, 770625286, 772733711, 774832924, 776922913, 779003666, 781075170, 783137412, 785190380, 787234063,
  789268448, 791293523, 793309276, 795315696, 797312771, 799300489, 801278839, 803247810, 805207390, 807157568,
  809098333, 811029674, 812951581, 814864042, 816767046, 818660585, 820544646, 822419219, 824284295, 826139862,
  827985912, 829822434, 831649418, 833466855, 835274734, 837073046, 838861783, 840640934, 842410490, 844170442,
  845920781, 847661498, 849392584, 851114031, 852825829, 854527971, 856220447, 857903250, 859576371, 861239802,
  862893535, 864537562, 866171875, 867796467, 869411329, 871016455, 872611837, 874197467, 875773338, 877339443,
  878895775, 880442328, 881979093, 883506065, 885023237, 886530602, 888028154, 889515887, 890993794, 892461869,
  893920106, 895368499, 896807042, 898235731, 899654558, 901063518, 902462606, 903851817, 905231145, 906600586,
  907960134, 909309784, 910649531, 911979371, 913299299, 914609311, 915909401, 917199566, 918479802, 919750104,
  921010469, 922260891, 923501368, 924731896, 925952471, 927163090, 928363749, 929554444, 930735173, 931905932,
  933066719, 934217530, 935358362, 936489214, 937610081, 938720962, 939821854, 940912755, 941993662, 943064574,
  944125488, 945176402, 946217315, 947248224, 948269128, 949280026, 950280915, 951271795, 952252665, 953223522,
  954184367, 955135197, 956076013, 957006813, 957927597, 958838363, 959739112, 960629844, 961510557, 962381252,
  963241928, 964092585, 964933225, 965763845, 966584448, 967395033, 968195601, 968986153, 969766688, 970537208,
  971297713, 972048205, 972788685, 973519153, 974239611, 974950060, 975650502, 976340938, 977021369, 977691799,
  978352227, 979002656, 979643089, 980273526, 980893971, 981504425, 982104892, 982695373, 983275870, 983846388,
  984406928, 984957493, 985498086, 986028710, 986549368, 987060064, 987560801, 988051582, 988532410, 989003290,
  989464225, 989915218, 990356274, 990787397, 991208590, 991619858, 992021205, 992412635, 992794153, 993165763,
  993527471, 993879280, 994221195, 994553222, 994875365, 995187629, 995490020, 995782543, 996065203, 996338005,
  996600956, 996854061, 997097325, 997330755, 997554355, 997768134, 997972095, 998166246, 998350593, 998525142,
  998689899, 998844872, 998990066, 999125489, 999251147, 999367048, 999473197, 999569603, 999656273, 999733213,
  999800431, 999857934, 999905731, 999943828, 999972233, 999990955, 1000000000, 999999377, 999989094, 999969160,
  999939581, 999900367, 999851526, 999793066, 999724996, 999647325, 999560061, 999463214, 999356791, 999240802,
  999115256, 998980163, 998835531, 998681369, 998517688, 998344496, 998161803, 997969619, 997767954, 997556816,
  997336217, 997106166, 996866673, 996617748, 996359401, 996091643, 995814484, 995527935, 995232005, 994926706,
  994612048, 994288042, 993954699, 993612029, 993260044, 992898754, 992528171, 992148306, 991759170, 991360775,
  990953131, 990536251, 990110146, 989674827, 989230307, 988776597, 988313709, 987841656, 987360449, 986870100,
  986370621, 985862026, 985344326, 984817534, 984281662, 983736723, 983182730, 982619695, 982047632, 981466553,
  980876472, 980277402, 979669355, 979052345, 978426386, 977791491, 977147673, 976494947, 975833325, 975162823,
  974483452, 973795228, 973098165, 972392276, 971677576, 970954079, 970221800, 969480752, 968730951, 967972411,
  967205146, 966429171, 965644502, 964851152, 964049138, 963238474, 962419174, 961591255, 960754732, 959909619,
  959055933, 958193688, 957322901, 956443587, 955555761, 954659440, 953754639, 952841374, 951919661, 950989517,
  950050956, 949103996, 948148653, 947184943, 946212882, 945232486, 944243773, 943246759, 942241461, 941227894,
  940206076, 939176024, 938137755, 937091285, 936036632, 934973812, 933902843, 932823742, 931736525, 930641212,
  929537817, 928426360, 927306857, 926179327, 925043786, 923900252, 922748742, 921589276, 920421869, 919246541,
  918063308, 916872189, 915673202, 914466365, 913251696, 912029212, 910798933, 909560875, 908315058, 907061500,
  905800218, 904531232, 903254560, 901970220, 900678230, 899378609, 898071376, 896756549, 895434147, 894104188,
  892766692, 891421676, 890069160, 888709163, 887341702, 885966798, 884584468, 883194733, 881797610, 880393119,
  878981279, 877562109, 876135627, 874701854, 873260808, 871812509, 870356976, 868894229, 867424289, 865947174,
  864462906, 862971504, 861472988, 859967380, 858454699, 856934967, 855408203, 853874429, 852333666, 850785935,
  849231256, 847669652, 846101143, 844525750, 842943496, 841354402, 839758489, 838155779, 836546293, 834930055,
  833307084, 831677404, 830041037, 828398003, 826748327, 825092029, 823429132, 821759658, 820083630, 818401069,
  816711999, 815016442, 813314420, 811605956, 809891072, 808169791, 806442135, 804708128, 802967792, 801221149,
  799468223, 797709036, 795943611, 794171970, 792394137, 790610135, 788819986, 787023713, 785221339, 783412887,
  781598379, 779777840, 777951291, 776118755, 774280257, 772435817, 770585460, 768729208, 766867084, 764999111,
  763125313, 761245711, 759360329, 757469190, 755572316, 753669730, 751761456, 749847516, 747927933, 746002730,
  744071929, 742135554, 740193627, 738246170, 736293207, 734334760, 732370852, 730401506, 728426744, 726446588,
  724461062, 722470188, 720473988, 718472485, 716465701, 714453659, 712436381, 710413889, 708386206, 706353355,
  704315356, 702272233, 700224008, 698170702, 696112338, 694048938, 691980525, 689907119, 687828743, 685745419,
  683657168, 681564013, 679465975, 677363076, 675255337, 673142781, 671025429, 668903301, 666776421, 664644809,
  662508486, 660367475, 658221796, 656071470, 653916519, 651756964, 649592826, 647424125, 645250884, 643073123,
  640890862, 638704123, 636512940, 634317347, 632117378, 629913067, 627704447, 625491552, 623274414, 621053065,
  618827539, 616597867, 614364082, 612126215, 609884296, 607638359, 605388432, 603134548, 600876737, 598615028,
  596349451, 594080038, 591806816, 589529815, 587249065, 584964594, 582676431, 580384604, 578089142, 575790071,
  573487421, 571181219, 568871491, 566558266, 564241570, 561921429, 559597871, 557270921, 554940605, 552606950,
  550269982, 547929724, 545586204, 543239446, 540889475, 538536315, 536179992, 533820529, 531457951, 529092281,
  526723544, 524351763, 521976961, 519599162, 517218389, 514834664, 512448010, 510058451, 507666007, 505270702,
  502872558, 500471595, 498067837, 495661303, 493252017, 490839999, 488425269, 486007849, 483587760, 481165022,
  478739655, 476311680, 473881116, 471447984, 469012304, 466574094, 464133375, 461690166, 459244485, 456796353,
  454345787, 451892806, 449437430, 446979676, 444519563, 442057108, 439592331, 437125248, 434655878, 432184238,
  429710346, 427234218, 424755873, 422275327, 419792596, 417307699, 414820651, 412331470, 409840170, 407346770,
  404851285, 402353730, 399854123, 397352478, 394848812, 392343139, 389835476, 387325838, 384814239, 382300695,
  379785222, 377267833, 374748543, 372227368, 369704321, 367179417, 364652671, 362124096, 359593707, 357061517,
  354527540, 351991790, 349454282, 346915027, 344374040, 341831334, 339286923, 336740818, 334193035, 331643584,
  329092480, 326541376, 323990272, 321439168, 318888064, 316336960, 313785856, 311234752, 308683648, 306132544,
  303581440, 301030336, 298479232, 295928128, 293377024, 290825920, 288274816, 285723712, 283172608, 280621504,
  278070400, 275519296, 272968192, 270417088, 267865984, 265314880, 262763776, 260212672, 257661568, 255110464,
  252559360, 250008256, 247457152, 244906048, 242354944, 239803840, 237252736, 234701632, 232150528, 229599424,
  227048320, 224497216, 221946112, 219395008, 216843904, 214292800, 211741696, 209190592, 206639488, 204088384,
  201537280, 198986176, 196435072, 193883968, 191332864, 188781760, 186230656, 183679552, 181128448, 178577344,
  176026240, 173475136, 170924032, 168372928, 165821824, 163270720, 160719615, 158168510, 155617405, 153066300,
  150515195, 147964090, 145412985, 142861880, 140310775, 137759670, 135208565, 132657460, 130106355, 127555250,
  125004145, 122453040, 119901935, 117350830, 114799725, 112248620, 109697515, 107146410, 104595305, 102044200,
  99493095, 96941990, 94390885, 91839780, 89288675, 86737570, 84186465, 81635360, 79084255, 76533150,
  73982045, 71430940, 68879835, 66328730, 63777625, 61226520, 58675415, 56124310, 53573205, 51022100,
  48470995, 45919890, 43368785, 40817680, 38266575, 35715470, 33164365, 30613260, 28062155, 25511050,
  22959945, 20408840, 17857735, 15306630, 12755525, 10204420, 7653315, 5102210, 2551105, 0]

private def u130 : List Nat :=
[0, 366788007, 732856507, 1098205502, 1462834992, 1826744977, 2189935457, 2552406432, 2914157902, 3275189867,
  3635502326, 3995095280, 4353968729, 4712122673, 5069557112, 5426272046, 5782267475, 6137543398, 6492099817, 6845936730,
  7199054138, 7551452041, 7903130439, 8254089332, 8604328720, 8953848603, 9302648981, 9650729855, 9998091223, 10344733086,
  10690655444, 11035858297, 11380341645, 11724105488, 12067149826, 12409474659, 12751079988, 13091965811, 13432132129, 13771578942,
  14110306250, 14448314053, 14785602351, 15122171144, 15458020432, 15793150215, 16127560494, 16461251267, 16794222535, 17126474298,
  17458006557, 17788819311, 18118912560, 18448286304, 18776940543, 19104875278, 19432090507, 19758586231, 20084362450, 20409419164,
  20733756373, 21057374078, 21380272278, 21702450973, 22023910164, 22344649849, 22664670029, 22983970704, 23302551874, 23620413539,
  23937555699, 24253978354, 24569681504, 24884665149, 25198929290, 25512473925, 25825299055, 26137404680, 26448790800, 26759457414,
  27069404523, 27378632127, 27687140226, 27994928820, 28301997910, 28608347493, 28913977571, 29218888144, 29523079212, 29826550774,
  30129302831, 30431335383, 30732648430, 31033241971, 31333116008, 31632270538, 31930705563, 32228421083, 32525417097, 32821693606,
  33117250609, 33412088107, 33706206099, 33999604586, 34292283568, 34584243044, 34875483014, 35166003479, 35455804438, 35744885892,
  36033247840, 36320890283, 36607813220, 36894016652, 37179500579, 37464265000, 37748309915, 38031635325, 38314241230, 38596127629,
  38877294523, 39157741911, 39437469794, 39716478172, 39994767045, 40272336412, 40549186274, 40825316631, 41100727482, 41375418828,
  41649390669, 41922643005, 42195175836, 42466989162, 42738082983, 43008457300, 43278112111, 43547047417, 43815263219, 44082759516,
  44349536308, 44615593596, 44880931379, 45145549657, 45409448431, 45672627700, 45935087466, 46196827726, 46457848482, 46718149734,
  46977731481, 47236593724, 47494736463, 47752159698, 48008863429, 48264847655, 48520112377, 48774657596, 49028483310, 49281589520,
  49533976226, 49785643428, 50036591126, 50286819320, 50536328010, 50785117196, 51033186877, 51280537054, 51527167727, 51773078897,
  52018270562, 52262742723, 52506495379, 52749528531, 52991842179, 53233436322, 53474310961, 53714466096, 53953901726, 54192617851,
  54430614472, 54667891589, 54904449200, 55140287306, 55375405907, 55609805003, 55843484594, 56076444680, 56308685261, 56540206336,
  56771007906, 57001089970, 57230452529, 57459095582, 57687019130, 57914223171, 58140707706, 58366472735, 58591518258, 58815844274,
  59039450784, 59262337787, 59484505284, 59705953274, 59926681757, 60146690733, 60365980202, 60584550165, 60802400620, 61019531568,
  61235943009, 61451634942, 61666607368, 61880860287, 62094393698, 62307207602, 62519301998, 62730676887, 62941332268, 63151268142,
  63360484509, 63568981368, 63776758719, 63983816563, 64190154899, 64395773728, 64600673050, 64804852864, 65008313171, 65211053971,
  65413075264, 65614377051, 65814959331, 66014822105, 66213965373, 66412389134, 66610093389, 66807078138, 67003343382, 67198889120,
  67393715353, 67587822081, 67781209304, 67973877023, 68165825237, 68357053947, 68547563154, 68737352857, 68926423057, 69114773754,
  69302404949, 69489316641, 69675508831, 69860981519, 70045734705, 70229768390, 70413082573, 70595677255, 70777552437, 70958708118,
  71139144299, 71318860980, 71497858161, 71676135842, 71853694024, 72030532706, 72206651890, 72382051574, 72556731758, 72730692443,
  72903933629, 73076455316, 73248257504, 73419340193, 73589703383, 73759347073, 73928271264, 74096475956, 74263961148, 74430726840,
  74596773032, 74762099724, 74926706916, 75090594608, 75253762798, 75416211487, 75577940674, 75738950359, 75899240542, 76058811222,
  76217662399, 76375794072, 76533206241, 76689898905, 76845872064, 77001125718, 77155659866, 77309474507, 77462569641, 77614945267,
  77766601385, 77917537994, 78067755094, 78217252685, 78366030765, 78514089334, 78661428392, 78808047938, 78953947971, 79099128491,
  79243589497, 79387330989, 79530352966, 79672655428, 79814238375, 79955101806, 80095245720, 80234670118, 80373374999, 80511360362,
  80648626207, 80785172534, 80920999343, 81056106634, 81190494406, 81324162660, 81457111395, 81589340611, 81720850308, 81851640486,
  81981711145, 82111062286, 82239693909, 82367606014, 82494798601, 82621271671, 82747025224, 82872059260, 82996373780, 83119968785,
  83242844275, 83365000251, 83486436714, 83607153665, 83727151104, 83846429032, 83964987451, 84082826361, 84199945764, 84316345660,
  84432026051, 84546986939, 84661228323, 84774750206, 84887552589, 84999635473, 85110998860, 85221642751, 85331567148, 85440772052,
  85549257465, 85657023388, 85764069823, 85870396772, 85976004236, 86080892216, 86185060714, 86288509732, 86391239271, 86493249332,
  86594539917, 86695111027, 86794962663, 86894094826, 86992507518, 87090200739, 87187174490, 87283428772, 87378963585, 87473778929,
  87567874805, 87661251213, 87753908153, 87845845624, 87937063626, 88027562159, 88117341221, 88206400812, 88294740930, 88382361574,
  88469262743, 88555444435, 88640906649, 88725649383, 88809672634, 88892976401, 88975560681, 89057425471, 89138570770, 89218996574,
  89298702881, 89377689688, 89455956991, 89533504788, 89610333076, 89686441852, 89761831112, 89836500854, 89910451073, 89983681767,
  90056192933, 90127984567, 90199056665, 90269409225, 90339042243, 90407955717, 90476149643, 90543624018, 90610378839, 90676414103,
  90741729807, 90806325949, 90870202526, 90933359536, 90995796976, 91057514844, 91118513139, 91178791858, 91238351000, 91297190564,
  91355310548, 91412710951, 91469391773, 91525353013, 91580594670, 91635116745, 91688919238, 91742002149, 91794365478, 91846009227,
  91896933397, 91947137989, 91996623005, 92045388447, 92093434317, 92140760618, 92187367352, 92233254523, 92278422134, 92322870189,
  92366598692, 92409607647, 92451897058, 92493466930, 92534317269, 92574448079, 92613859366, 92652551136, 92690523395, 92727776149,
  92764309405, 92800123169, 92835217449, 92869592251, 92903247583, 92936183452, 92968399866, 92999896832, 93030674358, 93060732452,
  93090071123, 93118690378, 93146590225, 93173770672, 93200231728, 93225973400, 93250995697, 93275298626, 93298882195, 93321746412,
  93343891284, 93365316818, 93386023021, 93406009900, 93425277461, 93443825709, 93461654650, 93478764289, 93495154631, 93510825679,
  93525777436, 93540009905, 93553523087, 93566316983, 93578391593, 93589746916, 93600382950, 93610299692, 93619497138, 93627975281,
  93635734115, 93642773631, 93649093818, 93654694665, 93659576158, 93663738281, 93667181019, 93669904354, 93671908267, 93673192739,
  93673757749, 93673603277, 93672729301, 93671135799, 93668822749, 93665790129, 93662037916, 93657566088, 93652374622, 93646463497,
  93639832690, 93632482180, 93624411945, 93615621965, 93606112220, 93595882691, 93584933359, 93573264207, 93560875217, 93547766373,
  93533937661, 93519389066, 93504120575, 93488132177, 93471423860, 93453995616, 93435847436, 93416979313, 93397391241, 93377083216,
  93356055234, 93334307295, 93311839397, 93288651542, 93264743733, 93240115973, 93214768268, 93188700625, 93161913053, 93134405562,
  93106178164, 93077230871, 93047563699, 93017176664, 92986069783, 92954243076, 92921696563, 92888430265, 92854444207, 92819738412,
  92784312907, 92748167718, 92711302874, 92673718404, 92635414339, 92596390710, 92556647550, 92516184893, 92475002773, 92433101225,
  92390480286, 92347139992, 92303080381, 92258301490, 92212803359, 92166586026, 92119649531, 92071993914, 92023619214, 91974525471,
  91924712725, 91874181016, 91822930384, 91770960868, 91718272506, 91664865338, 91610739401, 91555894731, 91500331366, 91444049341,
  91387048690, 91329329445, 91270891638, 91211735299, 91151860457, 91091267138, 91029955366, 90967925164, 90905176552, 90841709548,
  90777524167, 90712620421, 90646998319, 90580657867, 90513599068, 90445821921, 90377326421, 90308112559, 90238180321, 90167529690,
  90096160643, 90024073152, 89951267185, 89877742702, 89803499659, 89728538003, 89652857679, 89576458621, 89499340757, 89421504007,
  89342948283, 89263673487, 89183679513, 89102966246, 89021533559, 88939381315, 88856509364, 88772917546, 88688605686, 88603573595,
  88517821069, 88431347888, 88344153814, 88256238626, 88167602122, 88078244118, 87988164446, 87897362952, 87805839501, 87713593975,
  87620626271, 87526936297, 87432523977, 87337389248, 87241532063, 87144952386, 87047650194, 86949625478, 86850878240, 86751408494,
  86651216264, 86550301587, 86448664509, 86346305087, 86243223388, 86139419487, 86034893469, 85929645428, 85823675466, 85716983693,
  85609570226, 85501435191, 85392578719, 85283000948, 85172702023, 85061682094, 84949941318, 84837479855, 84724297871, 84610395536,
  84495773024, 84380430514, 84264368186, 84147586231, 84030084850, 83911864247, 83792924627, 83673266195, 83552889157, 83431793719,
  83309980086, 83187448466, 83064199067, 82940232096, 82815547760, 82690146263, 82564027805, 82437192584, 82309640794, 82181372627,
  82052388270, 81922687907, 81792271715, 81661139868, 81529292534, 81396729874, 81263452046, 81129459199, 80994751479, 80859329024,
  80723191967, 80586340430, 80448774526, 80310494360, 80171500026, 80031791610, 79891369186, 79750232817, 79608382554, 79465818437,
  79322540494, 79178548739, 79033843173, 78888423784, 78742290546, 78595443417, 78447882337, 78299607235, 78150618018, 78000914577,
  77850496785, 77699364496, 77547517545, 77394955745, 77241678889, 77087686748, 76932979070, 76777555580, 76621415978, 76464559938,
  76306987109, 76148697110, 75989689533, 75829963940, 75669519864, 75508356805, 75346474228, 75183871564, 75020548207, 74856503512,
  74691736795, 74526247328, 74360034341, 74193097016, 74025434488, 73857045841, 73687930103, 73518086246, 73347513180, 73176209751,
  73004174738, 72831406845, 72657904697, 72483666834, 72308691706, 72132977661, 71956522938, 71779325656, 71601383797, 71422695193,
  71243257499, 71063068160, 70882129300, 70700443086, 70518011565, 70334836625, 70150920198, 69966264180, 69780871151, 69594742328,
  69407879538, 69220284570, 69031959176, 68842905071, 68653123932, 68462617399, 68271387075, 68079434480, 67886761142, 67693368550,
  67499258158, 67304431380, 67108889593, 66912634088, 66715666165, 66517987088, 66319598080, 66120500327, 65920694926, 65720182985,
  65518965573, 65317043720, 65114418417, 64911090612, 64707061219, 64502331106, 64296901051, 64090771843, 63883944231, 63676418922,
  63468196582, 63259277834, 63049663936, 62839356661, 62628356373, 62416663509, 62204278344, 61991201111, 61777432114, 61562971496,
  61347819351, 61131976459, 60915442816, 60698218370, 60480303022, 60261696622, 60042398973, 59822409828, 59601729019, 59380356196,
  59158290956, 58935532842, 58712081481, 58487936310, 58263096705, 58037562131, 57811331851, 57584405511, 57356782399, 57128461592,
  56899442105, 56669722888, 56439302827, 56208180901, 55976355861, 55743826385, 55510591086, 55276648498, 55041997256, 54806635744,
  54570562266, 54333775047, 54096272491, 53858052791, 53619113652, 53379453107, 53139069000, 52897958908, 52656120625, 52413551497,
  52170249167, 51926210721, 51681433431, 51435914368, 51189650467, 50942638562, 50694875327, 50446357263, 50197080755, 49947042033,
  49696237167, 49444662075, 49192312458, 48939184021, 48685272073, 48430571716, 48175077831, 47918785064, 47661687808, 47403780194,
  47145056062, 46885508950, 46625132067, 46363918355, 46101860258, 45838949802, 45575178557, 45310537597, 45045017440, 44778607999,
  44511298504, 44243077458, 43973932443, 43703850053, 43432815737, 43160813598, 42887826150, 42613833952, 42338815160, 42062744862,
  41785593364, 41507966217, 41229871344, 40951295366, 40672219299, 40392651084, 40112587840, 39832120263, 39551074053, 39269529495,
  38987483577, 38704933247, 38421875409, 38138306926, 37854224616, 37569625252, 37284499659, 36998850425, 36712674182, 36425967512,
  36138726948, 35850948971, 35562623818, 35273754062, 34984336022, 34694365971, 34403840103, 34112748094, 33821092505, 33528869371,
  33236074636, 32942704192, 32648753864, 32354219408, 32059096509, 31763373852, 31467053910, 31170132145, 30872603937, 30574464589,
  30275709317, 29976421028, 29676668101, 29376269196, 29075233926, 28773542012, 28471187954, 28168181539, 27864501679, 27560142580,
  27255193359, 26949552823, 26643214793, 26336172992, 26028420983, 25719952209, 25410759994, 25100854635, 24790211970, 24478824876,
  24166686038, 23853806011, 23540159115, 23225737559, 22910552051, 22594575655, 22277857563, 21960350916, 21642027458, 21322878184,
  21002893816, 20682064858, 20360402420, 20037875591, 19714474090, 19390187375, 19065004567, 18738936975, 18411950588, 18084033549,
  17755173669, 17425392690, 17094661461, 16762914600, 16430192656, 16096469155, 15761706983, 15425931999, 15089084043, 14751198539,
  14412201091, 14072112902, 13730905179, 13388557099, 13045052753, 12700367867, 12354476963, 12007361145, 11658996778, 11309359362,
  10958425173, 10606161900, 10252565507, 9897580662, 9541175538, 9183316576, 8823968042, 8463091741, 8100647893, 7736592944,
  7370881467, 7003464125, 6634299470, 6263315640, 5890450835, 5515638027, 5138803694, 4759867148, 4378739962, 3995323575,
  3609512427, 3221175423, 2830171599, 2436338851, 2039487594, 1639395308, 1235790331, 828340886, 416626506, 0]

private def c169_out : List Nat :=
[0, 356676168, 712692664, 1068049135, 1422745228, 1776780593, 2130154883, 2482867752, 2834918857, 3186307855,
  3537034407, 3887098176, 4236498825, 4585236022, 4933309434, 5280718732, 5627463588, 5973543676, 6318958672, 6663708255,
  7007792104, 7351209901, 7693961330, 8036046076, 8377463827, 8718214272, 9058297102, 9397712010, 9736458691, 10074536842,
  10411946161, 10748686348, 11084757105, 11420158135, 11754889144, 12088949840, 12422339931, 12755059128, 13087107143, 13418483690,
  13749188485, 14079221246, 14408581691, 14737269541, 15065284519, 15392626349, 15719294756, 16045289468, 16370610213, 16695256723,
  17019228729, 17342525965, 17665148166, 17987095069, 18308366413, 18628961937, 18948881383, 19268124494, 19586691015, 19904580691,
  20221793271, 20538328503, 20854186137, 21169365926, 21483867623, 21797690984, 22110835764, 22423301722, 22735088616, 23046196208,
  23356624259, 23666372533, 23975440795, 24283828811, 24591536349, 24898563178, 25204909069, 25510573793, 25815557123, 26119858834,
  26423478702, 26726416504, 27028672018, 27330245024, 27631135304, 27931342639, 28230866814, 28529707613, 28827864823, 29125338231,
  29422127625, 29718232796, 30013653535, 30308389635, 30602440889, 30895807093, 31188488042, 31480483534, 31771793367, 32062417341,
  32352355257, 32641606918, 32930172126, 33218050686, 33505242404, 33791747086, 34077564540, 34362694575, 34647137002, 34930891632,
  35213958277, 35496336750, 35778026867, 36059028443, 36339341295, 36618965240, 36897900098, 37176145689, 37453701834, 37730568355,
  38006745075, 38282231818, 38557028410, 38831134677, 39104550446, 39377275546, 39649309806, 39920653057, 40191305130, 40461265857,
  40730535071, 40999112607, 41266998301, 41534191988, 41800693506, 42066502693, 42331619388, 42596043432, 42859774665, 43122812930,
  43385158069, 43646809926, 43907768346, 44168033175, 44427604259, 44686481446, 44944664584, 45202153523, 45458948113, 45715048204,
  45970453649, 46225164301, 46479180013, 46732500640, 46985126037, 47237056061, 47488290569, 47738829418, 47988672468, 48237819578,
  48486270609, 48734025422, 48981083879, 49227445843, 49473111177, 49718079747, 49962351417, 50205926054, 50448803525, 50690983698,
  50932466441, 51173251623, 51413339115, 51652728787, 51891420511, 52129414160, 52366709606, 52603306724, 52839205388, 53074405473,
  53308906856, 53542709414, 53775813024, 54008217565, 54239922915, 54470928955, 54701235565, 54930842626, 55159750021, 55387957632,
  55615465342, 55842273035, 56068380596, 56293787911, 56518494866, 56742501347, 56965807243, 57188412441, 57410316830, 57631520300,
  57852022740, 58071824042, 58290924097, 58509322798, 58727020037, 58944015707, 59160309703, 59375901919, 59590792251, 59804980594,
  60018466845, 60231250901, 60443332661, 60654712022, 60865388883, 61075363145, 61284634707, 61493203470, 61701069335, 61908232204,
  62114691980, 62320448566, 62525501866, 62729851783, 62933498223, 63136441091, 63338680292, 63540215733, 63741047321, 63941174964,
  64140598569, 64339318045, 64537333301, 64734644247, 64931250793, 65127152849, 65322350326, 65516843137, 65710631193, 65903714407,
  66096092692, 66287765961, 66478734129, 66668997111, 66858554821, 67047407175, 67235554089, 67422995480, 67609731265, 67795761361,
  67981085686, 68165704159, 68349616698, 68532823223, 68715323654, 68897117910, 69078205913, 69258587584, 69438262844, 69617231616,
  69795493822, 69973049385, 70149898229, 70326040277, 70501475454, 70676203685, 70850224895, 71023539009, 71196145954, 71368045656,
  71539238042, 71709723040, 71879500577, 72048570582, 72216932984, 72384587711, 72551534694, 72717773862, 72883305146, 73048128476,
  73212243784, 73375651002, 73538350062, 73700340897, 73861623439, 74022197622, 74182063380, 74341220647, 74499669358, 74657409448,
  74814440853, 74970763508, 75126377350, 75281282316, 75435478343, 75588965369, 75741743332, 75893812170, 76045171822, 76195822227,
  76345763325, 76494995056, 76643517361, 76791330180, 76938433455, 77084827128, 77230511140, 77375485434, 77519749953, 77663304640,
  77806149439, 77948284294, 78089709149, 78230423949, 78370428639, 78509723164, 78648307470, 78786181504, 78923345212, 79059798541,
  79195541438, 79330573850, 79464895726, 79598507014, 79731407662, 79863597619, 79995076835, 80125845258, 80255902839, 80385249527,
  80513885273, 80641810027, 80769023740, 80895526363, 81021317848, 81146398145, 81270767207, 81394424985, 81517371432, 81639606499,
  81761130139, 81881942305, 82002042949, 82121432025, 82240109485, 82358075282, 82475329370, 82591871703, 82707702234, 82822820916,
  82937227704, 83050922552, 83163905414, 83276176244, 83387734996, 83498581626, 83608716088, 83718138337, 83826848328, 83934846016,
  84042131357, 84148704307, 84254564821, 84359712855, 84464148365, 84567871307, 84670881638, 84773179315, 84874764295, 84975636534,
  85075795991, 85175242622, 85273976386, 85371997240, 85469305143, 85565900053, 85661781930, 85756950732, 85851406418, 85945148949,
  86038178284, 86130494383, 86222097207, 86312986717, 86403162873, 86492625638, 86581374973, 86669410840, 86756733202, 86843342022,
  86929237262, 87014418887, 87098886860, 87182641146, 87265681709, 87348008515, 87429621528, 87510520715, 87590706042, 87670177476,
  87748934983, 87826978532, 87904308089, 87980923624, 88056825105, 88132012501, 88206485781, 88280244915, 88353289874, 88425620628,
  88497237149, 88568139408, 88638327377, 88707801028, 88776560335, 88844605270, 88911935807, 88978551919, 89044453581, 89109640768,
  89174113455, 89237871617, 89300915230, 89363244269, 89424858712, 89485758535, 89545943715, 89605414229, 89664170055, 89722211171,
  89779537555, 89836149185, 89892046040, 89947228098, 90001695339, 90055447741, 90108485284, 90160807947, 90212415710, 90263308552,
  90313486453, 90362949392, 90411697349, 90459730303, 90507048234, 90553651121, 90599538943, 90644711680, 90689169310, 90732911812,
  90775939163, 90818251342, 90859848327, 90900730094, 90940896620, 90980347881, 91019083852, 91057104508, 91094409823, 91130999771,
  91166874323, 91202033452, 91236477127, 91270205318, 91303217992, 91335515117, 91367096658, 91397962581, 91428112849, 91457547426,
  91486266275, 91514269359, 91541556639, 91568128078, 91593983636, 91619123275, 91643546957, 91667254643, 91690246294, 91712521872,
  91734081338, 91754924655, 91775051786, 91794462693, 91813157340, 91831135690, 91848397709, 91864943361, 91880772613, 91895885431,
  91910281783, 91923961637, 91936924963, 91949171730, 91960701910, 91971515475, 91981612398, 91990992653, 91999656216, 92007603063,
  92014833171, 92021346519, 92027143087, 92032222856, 92036585807, 92040231925, 92043161194, 92045373599, 92046869128, 92047647770,
  92047709515, 92047054353, 92045682277, 92043593281, 92040787359, 92037264508, 92033024725, 92028068009, 92022394360, 92016003778,
  92008896266, 92001071827, 91992530465, 91983272186, 91973296997, 91962604904, 91951195916, 91939070043, 91926227294, 91912667681,
  91898391215, 91883397909, 91867687776, 91851260830, 91834117085, 91816256557, 91797679261, 91778385213, 91758374429, 91737646925,
  91716202718, 91694041826, 91671164265, 91647570052, 91623259203, 91598231736, 91572487667, 91546027011, 91518849785, 91490956003,
  91462345680, 91433018830, 91402975466, 91372215599, 91340739240, 91308546400, 91275637086, 91242011306, 91207669065, 91172610367,
  91136835214, 91100343606, 91063135541, 91025211015, 90986570021, 90947212550, 90907138590, 90866348127, 90824841142, 90782617615,
  90739677521, 90696020831, 90651647514, 90606557533, 90560750848, 90514227414, 90466987180, 90419030092, 90370356089, 90320965104,
  90270857066, 90220031895, 90168489506, 90116229807, 90063252697, 90009558067, 89955145801, 89900015773, 89844167848, 89787601879,
  89730317710, 89672315171, 89613594081, 89554154244, 89493995478, 89433117614, 89371520498, 89309203987, 89246167950, 89182412268,
  89117936838, 89052741565, 88986826366, 88920191169, 88852835911, 88784760542, 88715965020, 88646449315, 88576213405, 88505257278,
  88433580931, 88361184369, 88288067607, 88214230668, 88139673581, 88064396386, 87988399127, 87911681857, 87834244636, 87756087530,
  87677210612, 87597613960, 87517297659, 87436261798, 87354506473, 87272031784, 87188837837, 87104924741, 87020292609, 86934941560,
  86848871715, 86762083198, 86674576138, 86586350666, 86497406919, 86407745044, 86317365191, 86226267509, 86134452150, 86041919265,
  85948669006, 85854701526, 85760016977, 85664615515, 85568497295, 85471662470, 85374111192, 85275843611, 85176859876, 85077160133,
  84976744526, 84875613195, 84773766279, 84671203912, 84567926226, 84463933348, 84359225400, 84253802502, 84147664767, 84040812307,
  83933245227, 83824963628, 83715967604, 83606257242, 83495832621, 83384693815, 83272840889, 83160273901, 83046992899, 82932997923,
  82818289005, 82702866166, 82586729418, 82469878762, 82352314189, 82234035680, 82115043203, 81995336714, 81874916156, 81753781459,
  81631932540, 81509369300, 81386091627, 81262099394, 81137392456, 81011970653, 80885833808, 80758981726, 80631414194, 80503130978,
  80374131826, 80244416463, 80113984594, 79982835901, 79850970043, 79718386655, 79585085347, 79451065701, 79316327273, 79180869588,
  79044692142, 78907794399, 78770175790, 78631835711, 78492773521, 78352988540, 78212480050, 78071247288, 77929289446, 77786605669,
  77643195049, 77499056625, 77354189378, 77208592227, 77062264024, 76915203548, 76767409499, 76618880490, 76469615041, 76319611564,
  76168868351, 76017383558, 75865155175, 75712184787, 75558474018, 75404024401, 75248837350, 75092914316, 74936256724, 74778866529,
  74620744641, 74461892442, 74302311286, 74142002501, 73980967391, 73819207231, 73656723271, 73493516735, 73329588785, 73164940590,
  72999573294, 72833488014, 72666685839, 72499167831, 72330934987, 72161988316, 71992328796, 71821957380, 71650874991, 71479082485,
  71306580730, 71133370565, 70959452799, 70784828212, 70609497556, 70433461552, 70256720892, 70079276196, 69901128096, 69722277194,
  69542724059, 69362469231, 69181513216, 68999857010, 68817502007, 68634448520, 68450696916, 68266247440, 68081100304, 67895255776,
  67708713997, 67521475074, 67333539641, 67144907728, 66955579329, 66765554401, 66574832863, 66383414596, 66191299441, 65998487303,
  65804977943, 65610771081, 65415866397, 65220263634, 65023962385, 64826962199, 64629262692, 64430863322, 64231763841, 64031963726,
  63831462289, 63630258794, 63428352454, 63225742430, 63022427953, 62818408078, 62613681803, 62408248069, 62202105761, 61995253836,
  61787691056, 61579416121, 61370427665, 61160724461, 60950305115, 60739167854, 60527311157, 60314733355, 60101432569, 59887407083,
  59672654837, 59457173992, 59240962279, 59024017569, 58806337575, 58587919900, 58368762068, 58148861472, 57928215371, 57706820929,
  57484675185, 57261775053, 57038117323, 56813698613, 56588515538, 56362564405, 56135841355, 55908342353, 55680063176, 55450999401,
  55221146395, 54990499294, 54759052996, 54526802136, 54293741135, 54059864022, 53825164497, 53589635899, 53353271173, 53116062826,
  52878002889, 52639082854, 52399293641, 52158625447, 51917067693, 51674608904, 51431236550, 51186936859, 50941694533, 50695492402,
  50448310908, 50200126781, 49951553113, 49702649743, 49453443917, 49203841214, 48953839830, 48703433678, 48452625182, 48201412483,
  47949793700, 47697766934, 47445325877, 47192472980, 46939206282, 46685523802, 46431423538, 46176898944, 45921943391, 45666563921,
  45410767661, 45154534000, 44897856079, 44640750445, 44383210207, 44125237904, 43866855225, 43608026395, 43348744270, 43089011342,
  42828835038, 42568203153, 42307113257, 42045562882, 41783549550, 41521070741, 41258129010, 40994721807, 40730841379, 40466485070,
  40201655468, 39936349884, 39670576239, 39404321150, 39137565631, 38870317620, 38602574234, 38334426166, 38065699112, 37796473355,
  37526745880, 37256513632, 36985773512, 36714522379, 36442757048, 36170474290, 35897664926, 35624331541, 35350470763, 35076079171,
  34801153294, 34525689610, 34249678352, 33973122090, 33696017138, 33418359767, 33140146164, 32861366004, 32582021842, 32302109709,
  32021625545, 31740565238, 31458924609, 31176699409, 30893885318, 30610471017, 30326458974, 30041844646, 29756623409, 29470790558,
  29184341306, 28897358554, 28609910675, 28321816325, 28033085110, 27743696745, 27453645724, 27162941829, 26871563964, 26579506330,
  26286858037, 25993517886, 25699479689, 25404737163, 25109283863, 24813113226, 24516218567, 24218610175, 23920263880, 23621172551,
  23321328864, 23020743365, 22719390365, 22417262064, 22114369161, 21810684707, 21506257886, 21201041828, 20895008266, 20588148183,
  20280452290, 19971911079, 19662535647, 19352295070, 19041179053, 18729177041, 18416278140, 18102493645, 17787789528, 17472153916,
  17155574603, 16838073314, 16519620880, 16200151900, 15879706902, 15558259393, 15235772236, 14912271268, 14587696305, 14262082746,
  13935356169, 13607537748, 13278598662, 12948518058, 12617279993, 12284860160, 11951233046, 11616379715, 11280276492, 10942898835,
  10604222972, 10264216543, 9922875459, 9580144333, 9235991274, 8890382658, 8543282679, 8194653064, 7844453949, 7492641686,
  7139170747, 6783991681, 6427062915, 6068312445, 5707678315, 5345093317, 4980483725, 4613768613, 4244859280, 3873656839,
  3500055340, 3123923210, 2745118887, 2363479501, 1978814444, 1590899763, 1199461648, 804164739, 404581408, 0]

private def c170_m0 : List Nat :=
[0, 313152052, 625698004, 937637783, 1248971315, 1559698527, 1869819346, 2179333700, 2488241515, 2796542719,
  3104237240, 3411325005, 3717805942, 4023679980, 4328947047, 4633607071, 4937659982, 5241105708, 5543944178, 5846175321,
  6147799067, 6448815345, 6749224085, 7049025217, 7348218671, 7646804377, 7944782266, 8242152269, 8538914316, 8835068338,
  9130614267, 9425552033, 9719881569, 10013602806, 10306715676, 10599220110, 10891116042, 11182403403, 11473082126, 11763152144,
  12052613390, 12341465797, 12629709298, 12917343827, 13204369318, 13490785704, 13776592919, 14061790898, 14346379575, 14630358884,
  14913728760, 15196489138, 15478639953, 15760181141, 16041112637, 16321434376, 16601146295, 16880248329, 17158740415, 17436622489,
  17713894488, 17990556348, 18266608007, 18542049401, 18816880468, 19091101146, 19364711372, 19637711084, 19910100220, 20181878719,
  20453046519, 20723603559, 20993549777, 21262885113, 21531609506, 21799722896, 22067225222, 22334116424, 22600396442, 22866065217,
  23131122688, 23395568797, 23659403485, 23922626692, 24185238360, 24447238431, 24708626846, 24969403548, 25229568478, 25489121579,
  25748062793, 26006392063, 26264109333, 26521214545, 26777707643, 27033588570, 27288857271, 27543513690, 27797557771, 28050989458,
  28303808696, 28556015431, 28807609607, 29058591171, 29308960067, 29558716242, 29807859642, 30056390213, 30304307902, 30551612656,
  30798304422, 31044383147, 31289848779, 31534701266, 31778940555, 32022566595, 32265579335, 32507978723, 32749764708, 32990937240,
  33231496268, 33471441742, 33710773612, 33949491828, 34187596340, 34425087100, 34661964058, 34898227165, 35133876373, 35368911634,
  35603332900, 35837140123, 36070333255, 36302912249, 36534877058, 36766227636, 36996963936, 37227085911, 37456593516, 37685486704,
  37913765431, 38141429651, 38368479318, 38594914389, 38820734818, 39045940562, 39270531576, 39494507816, 39717869239, 39940615802,
  40162747462, 40384264176, 40605165901, 40825452595, 41045124216, 41264180722, 41482622071, 41700448222, 41917659134, 42134254766,
  42350235077, 42565600027, 42780349575, 42994483682, 43208002308, 43420905413, 43633192957, 43844864902, 44055921208, 44266361837,
  44476186750, 44685395909, 44893989275, 45101966811, 45309328479, 45516074241, 45722204059, 45927717897, 46132615717, 46336897482,
  46540563155, 46743612699, 46946046078, 47147863256, 47349064196, 47549648862, 47749617219, 47948969230, 48147704860, 48345824073,
  48543326834, 48740213108, 48936482860, 49132136055, 49327172658, 49521592634, 49715395949, 49908582569, 50101152459, 50293105586,
  50484441915, 50675161413, 50865264047, 51054749783, 51243618588, 51431870429, 51619505273, 51806523087, 51992923839, 52178707497,
  52363874028, 52548423401, 52732355584, 52915670546, 53098368255, 53280448680, 53461911790, 53642757554, 53822985942, 54002596924,
  54181590470, 54359966550, 54537725134, 54714866193, 54891389698, 55067295621, 55242583932, 55417254604, 55591307608, 55764742916,
  55937560501, 56109760335, 56281342392, 56452306645, 56622653067, 56792381632, 56961492315, 57129985090, 57297859931, 57465116814,
  57631755713, 57797776605, 57963179465, 58127964270, 58292130996, 58455679621, 58618610121, 58780922474, 58942616658, 59103692651,
  59264150432, 59423989979, 59583211272, 59741814291, 59899799015, 60057165425, 60213913501, 60370043224, 60525554576, 60680447538,
  60834722093, 60988378223, 61141415910, 61293835138, 61445635891, 61596818152, 61747381906, 61897327137, 62046653830, 62195361971,
  62343451546, 62490922540, 62637774941, 62784008735, 62929623909, 63074620451, 63218998349, 63362757591, 63505898166, 63648420063,
  63790323272, 63931607782, 64072273584, 64212320668, 64351749025, 64490558646, 64628749523, 64766321648, 64903275013, 65039609611,
  65175325435, 65310422477, 65444900732, 65578760193, 65712000855, 65844622712, 65976625759, 66108009991, 66238775403, 66368921991,
  66498449751, 66627358679, 66755648772, 66883320026, 67010372438, 67136806005, 67262620725, 67387816595, 67512393613, 67636351777,
  67759691085, 67882411535, 68004513125, 68125995854, 68246859721, 68367104724, 68486730862, 68605738134, 68724126539, 68841896076,
  68959046744, 69075578542, 69191491469, 69306785523, 69421460704, 69535517010, 69648954440, 69761772993, 69873972667, 69985553460,
  70096515371, 70206858397, 70316582536, 70425687785, 70534174141, 70642041600, 70749290159, 70855919814, 70961930559, 71067322390,
  71172095301, 71276249286, 71379784338, 71482700449, 71584997611, 71686675816, 71787735054, 71888175315, 71987996589, 72087198866,
  72185782136, 72283746387, 72381091608, 72477817788, 72573924916, 72669412981, 72764281971, 72858531875, 72952162683, 73045174383,
  73137566964, 73229340416, 73320494728, 73411029891, 73500945894, 73590242728, 73678920385, 73766978856, 73854418132, 73941238206,
  74027439071, 74113020720, 74197983148, 74282326349, 74366050318, 74449155050, 74531640543, 74613506793, 74694753799, 74775381559,
  74855390072, 74934779338, 75013549358, 75091700134, 75169231668, 75246143963, 75322437024, 75398110855, 75473165462, 75547600852,
  75621417032, 75694614010, 75767191796, 75839150400, 75910489833, 75981210107, 76051311235, 76120793231, 76189656109, 76257899885,
  76325524575, 76392530197, 76458916770, 76524684313, 76589832846, 76654362390, 76718272967, 76781564600, 76844237313, 76906291131,
  76967726080, 77028542186, 77088739476, 77148317979, 77207277724, 77265618741, 77323341061, 77380444715, 77436929736, 77492796158,
  77548044014, 77602673339, 77656684169, 77710076540, 77762850489, 77815006054, 77866543274, 77917462188, 77967762835, 78017445257,
  78066509494, 78114955589, 78162783583, 78209993520, 78256585443, 78302559397, 78347915426, 78392653575, 78436773889, 78480276414,
  78523161196, 78565428282, 78607077718, 78648109551, 78688523829, 78728320599, 78767499908, 78806061804, 78844006335, 78881333548,
  78918043491, 78954136211, 78989611756, 79024470173, 79058711509, 79092335811, 79125343126, 79157733499, 79189506977, 79220663604,
  79251203426, 79281126487, 79310432830, 79339122498, 79367195533, 79394651977, 79421491870, 79447715251, 79473322159, 79498312632,
  79522686706, 79546444415, 79569585794, 79592110875, 79614019689, 79635312265, 79655988632, 79676048815, 79695492839, 79714320726,
  79732532496, 79750128169, 79767107760, 79783471283, 79799218750, 79814350170, 79828865550, 79842764894, 79856048202, 79868715473,
  79880766701, 79892201878, 79903020993, 79913224030, 79922810971, 79931781792, 79940136467, 79947874965, 79954997250, 79961503282,
  79967393017, 79972666404, 79977323388, 79981363909, 79984787899, 79987595286, 79989785990, 79991359925, 79992316997, 79992657106,
  79992380141, 79991485984, 79989974507, 79987845592, 79985099129, 79981735021, 79977753181, 79973153533, 79967936007, 79962100543,
  79955647088, 79948575598, 79940886036, 79932578373, 79923652588, 79914108667, 79903946603, 79893166396, 79881768053, 79869751588,
  79857117022, 79843864380, 79829993696, 79815505009, 79800398364, 79784673811, 79768331407, 79751371214, 79733793300, 79715597740,
  79696784612, 79677353999, 79657305990, 79636640678, 79615358160, 79593458538, 79570941919, 79547808412, 79524058131, 79499691193,
  79474707721, 79449107839, 79422891675, 79396059361, 79368611033, 79340546828, 79311866888, 79282571356, 79252660377, 79222134103,
  79190992685, 79159236276, 79126865031, 79093879108, 79060278666, 79026063865, 78991234868, 78955791838, 78919734941, 78883064343,
  78845780211, 78807882712, 78769372016, 78730248292, 78690511710, 78650162440, 78609200652, 78567626517, 78525440205, 78482641886,
  78439231729, 78395209904, 78350576579, 78305331921, 78259476098, 78213009275, 78165931617, 78118243288, 78069944448, 78021035258,
  77971515876, 77921386458, 77870647158, 77819298132, 77767339538, 77714771531, 77661594263, 77607807884, 77553412538, 77498408368,
  77442795512, 77386574104, 77329744277, 77272306160, 77214259877, 77155605548, 77096343286, 77036473201, 76975995397, 76914909973,
  76853217022, 76790916632, 76728008884, 76664493855, 76600371613, 76535642222, 76470305737, 76404362209, 76337811682, 76270654193,
  76202889772, 76134518441, 76065540214, 75995955096, 75925763084, 75854964166, 75783558322, 75711545521, 75638925724, 75565698882,
  75491864935, 75417423813, 75342375436, 75266719714, 75190456545, 75113585814, 75036107396, 74958021153, 74879326934, 74800024575,
  74720113898, 74639594713, 74558466814, 74476729980, 74394383977, 74311428554, 74227863444, 74143688363, 74058903010, 73973507067,
  73887500197, 73800882044, 73713652231, 73625810363, 73537356024, 73448288774, 73358608153, 73268313675, 73177404831, 73085881085,
  72993741875, 72900986611, 72807614673, 72713625412, 72619018147, 72523792162, 72427946707, 72331480995, 72234394198, 72136685448,
  72038353831, 71939398388, 71839818109, 71739611929, 71638778726, 71537317315, 71435226440, 71332504770, 71229150891, 71125163292,
  71020540354, 70915280326, 70809384674, 70702854846, 70595692633, 70487899976, 70379478248, 70270428805, 70160752959, 70050452027,
  69939527309, 69827980085, 69715811617, 69603023123, 69489615827, 69375590935, 69260949634, 69145693093, 69029822434, 68913338735,
  68796243109, 68678536703, 68560220537, 68441295585, 68321762912, 68201623536, 68080878484, 67959528906, 67837575733, 67715019849,
  67591862147, 67468103560, 67343744942, 67218787129, 67093230937, 66967077162, 66840326582, 66712979984, 66585038136, 66456501755,
  66327371540, 66197648200, 66067332423, 65936424942, 65804926405, 65672837345, 65540158339, 65406889943, 65273033243, 65138588295,
  65003555625, 64867935739, 64731729122, 64594936238, 64457557529, 64319593417, 64181044302, 64041910527, 63902192449, 63761890403,
  63621004701, 63479535634, 63337483470, 63194848417, 63051630699, 62907830516, 62763448044, 62618483436, 62472936784, 62326808195,
  62180097750, 62032805507, 61884931500, 61736475736, 61587438200, 61437818849, 61287617576, 61136834287, 60985468863, 60833521158,
  60680991000, 60527878189, 60374183014, 60219906165, 60065047261, 59909605979, 59753581879, 59596974492, 59439783408, 59282008097,
  59123647996, 58964703071, 58805172692, 58645056197, 58484352891, 58323062044, 58161182893, 57998714640, 57835656551, 57672007755,
  57507767345, 57342934375, 57177507967, 57011487097, 56844870702, 56677657787, 56509847205, 56341438104, 56172429363, 56002819700,
  55832607788, 55661792253, 55490371673, 55318344700, 55145709813, 54972465437, 54798609946, 54624141659, 54449058971, 54273360087,
  54097043153, 53920106252, 53742547608, 53564365284, 53385556968, 53206120602, 53026053982, 52845354701, 52664020516, 52482048845,
  52299437328, 52116183182, 51932283764, 51747736278, 51562537821, 51376685414, 51190175952, 51003006199, 50815172825, 50626672382,
  50437501297, 50247655879, 50057132267, 49865926600, 49674034713, 49481452278, 49288174796, 49094197582, 48899515754, 48704124225,
  48508017681, 48311190570, 48113637084, 47915351202, 47716326517, 47516556295, 47316033445, 47114750486, 46912699503, 46709872107,
  46506259376, 46301851817, 46096639220, 45890610601, 45683754084, 45476056741, 45267504403, 45058081372, 44847770072, 44636550514,
  44424398639, 44211858963, 43998929746, 43785670827, 43572109452, 43358151200, 43143794268, 42929032567, 42713868522, 42498300274,
  42282325943, 42065943628, 41849147022, 41631938576, 41414316329, 41196278300, 40977822487, 40758942344, 40539631242, 40319896223,
  40099744414, 39879155204, 39658121734, 39436660551, 39214764764, 38992436912, 38769698685, 38546514306, 38322876632, 38098788155,
  37874256302, 37649268868, 37423823424, 37197917500, 36971548619, 36744714261, 36517416981, 36289654230, 36061418254, 35832706397,
  35603521246, 35373860114, 35143730920, 34913120283, 34682009215, 34450405656, 34218306721, 33985803104, 33752720501, 33519139195,
  33285056172, 33050468375, 32815372706, 32579766025, 32343645146, 32107006839, 31869841927, 31632152993, 31393936666, 31155189525,
  30915908100, 30676088867, 30435722061, 30194810250, 29953349749, 29711336829, 29468767677, 29225631968, 28981932257, 28737664575,
  28492824863, 28247409008, 28001412830, 27754832081, 27507662441, 27259892591, 27011524999, 26762555122, 26512978336, 26262789936,
  26011985135, 25760646835, 25508843407, 25256393508, 25003306744, 24749562831, 24495156262, 24240096818, 23984363405, 23727950223,
  23470946382, 23213250682, 22954856937, 22695758862, 22435950013, 22175423827, 21914173619, 21652209678, 21389507834, 21126060957,
  20861861722, 20596920674, 20331212125, 20064728275, 19797479823, 19529439821, 19260657451, 18991085844, 18720696733, 18449481102,
  18177429661, 17904532901, 17630801920, 17356205794, 17080734228, 16804376667, 16527122217, 16248982174, 15969922508, 15689931347,
  15408996486, 15127139648, 14844331666, 14560507138, 14275706592, 13989903534, 13703060828, 13415204311, 13126273799, 12836304691,
  12545222565, 12253048595, 11959753960, 11665317807, 11369724194, 11072948813, 10774966150, 10475757271, 10175298500, 9873565294,
  9570533882, 9266171905, 8960475273, 8653388598, 8344879990, 8034915825, 7723460297, 7410475134, 7095920471, 6779752660,
  6461926172, 6142391557, 5821107242, 5498001223, 5173011544, 4846070997, 4517105856, 4186035195, 3852770313, 3517212324,
  3179255276, 2838767597, 2495607726, 2149612792, 1800592187, 1448321957, 1092528293, 732875836, 368936956, 0]

private def c170_out : List Nat :=
[0, 307012231, 613425085, 919238541, 1224452577, 1529067173, 1833082307, 2136497959, 2439314108, 2741530733,
  3043147813, 3344165327, 3644583255, 3944401576, 4243620270, 4542239316, 4840258693, 5137678382, 5434498361, 5730718611,
  6026339111, 6321359841, 6615780781, 6909601911, 7202823210, 7495444659, 7787466237, 8078887925, 8369709703, 8659931551,
  8949553449, 9238575378, 9526997317, 9814819247, 10102041149, 10388663003, 10674684789, 10960106488, 11244928080, 11529149546,
  11812770867, 12095792024, 12378212997, 12660033767, 12941254314, 13221874620, 13501894666, 13781314432, 14060133900, 14338353050,
  14615971864, 14892990323, 15169408408, 15445226100, 15720443381, 15995060232, 16269076634, 16542492569, 16815308018, 17087522963,
  17359137385, 17630151266, 17900564587, 18170377331, 18439589478, 18708201011, 18976211912, 19243622162, 19510431744, 19776640639,
  20042248830, 20307256298, 20571663026, 20835468996, 21098674190, 21361278591, 21623282181, 21884684942, 22145486857, 22405687909,
  22665288080, 22924287352, 23182685709, 23440483133, 23697679607, 23954275114, 24210269637, 24465663159, 24720455663, 24974647132,
  25228237549, 25481226898, 25733615162, 25985402325, 26236588370, 26487173280, 26737157039, 26986539631, 27235321040, 27483501250,
  27731080244, 27978058007, 28224434522, 28470209774, 28715383747, 28959956425, 29203927793, 29447297835, 29690066536, 29932233880,
  30173799852, 30414764437, 30655127620, 30894889385, 31134049718, 31372608604, 31610566028, 31847921975, 32084676431, 32320829382,
  32556380812, 32791330708, 33025679055, 33259425839, 33492571047, 33725114664, 33957056676, 34188397069, 34419135830, 34649272945,
  34878808401, 35107742184, 35336074281, 35563804679, 35790933364, 36017460324, 36243385545, 36468709015, 36693430720, 36917550649,
  37141068788, 37363985125, 37586299648, 37808012344, 38029123201, 38249632207, 38469539350, 38688844618, 38907547999, 39125649481,
  39343149053, 39560046703, 39776342419, 39992036190, 40207128004, 40421617851, 40635505718, 40848791595, 41061475471, 41273557334,
  41485037174, 41695914980, 41906190741, 42115864446, 42324936084, 42533405645, 42741273118, 42948538493, 43155201759, 43361262905,
  43566721921, 43771578797, 43975833522, 44179486086, 44382536478, 44584984688, 44786830706, 44988074521, 45188716123, 45388755502,
  45588192647, 45787027548, 45985260195, 46182890577, 46379918684, 46576344505, 46772168030, 46967389249, 47162008151, 47356024725,
  47549438961, 47742250849, 47934460378, 48126067538, 48317072318, 48507474707, 48697274695, 48886472271, 49075067425, 49263060146,
  49450450423, 49637238246, 49823423605, 50009006488, 50193986885, 50378364786, 50562140180, 50745313056, 50927883404, 51109851213,
  51291216473, 51471979173, 51652139302, 51831696851, 52010651809, 52189004165, 52366753910, 52543901033, 52720445523, 52896387371,
  53071726567, 53246463100, 53420596961, 53594128139, 53767056625, 53939382409, 54111105482, 54282225834, 54452743455, 54622658336,
  54791970468, 54960679842, 55128786448, 55296290278, 55463191322, 55629489572, 55795185019, 55960277655, 56124767472, 56288654461,
  56451938614, 56614619924, 56776698382, 56938173981, 57099046713, 57259316571, 57418983548, 57578047637, 57736508831, 57894367123,
  58051622507, 58208274976, 58364324525, 58519771147, 58674614836, 58828855587, 58982493395, 59135528254, 59287960159, 59439789105,
  59591015088, 59741638103, 59891658145, 60041075211, 60189889297, 60338100399, 60485708514, 60632713639, 60779115770, 60924914905,
  61070111040, 61214704174, 61358694304, 61502081429, 61644865546, 61787046654, 61928624751, 62069599836, 62209971909, 62349740968,
  62488907013, 62627470043, 62765430058, 62902787059, 63039541045, 63175692016, 63311239974, 63446184919, 63580526851, 63714265772,
  63847401683, 63979934586, 64111864482, 64243191373, 64373915260, 64504036146, 64633554032, 64762468921, 64890780816, 65018489718,
  65145595631, 65272098557, 65397998499, 65523295459, 65647989441, 65772080448, 65895568482, 66018453547, 66140735646, 66262414782,
  66383490958, 66503964177, 66623834443, 66743101758, 66861766126, 66979827549, 67097286031, 67214141574, 67330394181, 67446043855,
  67561090598, 67675534412, 67789375300, 67902613263, 68015248303, 68127280422, 68238709621, 68349535901, 68459759263, 68569379707,
  68678397233, 68786811840, 68894623528, 69001832295, 69108438140, 69214441061, 69319841054, 69424638117, 69528832246, 69632423436,
  69735411681, 69837796976, 69939579314, 70040758687, 70141335087, 70241308505, 70340678931, 70439446355, 70537610766, 70635172153,
  70732130504, 70828485806, 70924238048, 71019387217, 71113933299, 71207876282, 71301216152, 71393952896, 71486086501, 71577616953,
  71668544239, 71758868345, 71848589258, 71937706965, 72026221453, 72114132709, 72201440721, 72288145476, 72374246963, 72459745170,
  72544640085, 72628931697, 72712619996, 72795704972, 72878186615, 72960064916, 73041339867, 73122011459, 73202079684, 73281544536,
  73360406008, 73438664094, 73516318789, 73593370088, 73669817988, 73745662485, 73820903576, 73895541259, 73969575533, 74043006398,
  74115833853, 74188057900, 74259678540, 74330695775, 74401109609, 74470920045, 74540127088, 74608730744, 74676731018, 74744127918,
  74810921451, 74877111625, 74942698450, 75007681936, 75072062094, 75135838935, 75199012471, 75261582715, 75323549682, 75384913385,
  75445673840, 75505831064, 75565385072, 75624335883, 75682683514, 75740427985, 75797569315, 75854107524, 75910042634, 75965374666,
  76020103642, 76074229585, 76127752518, 76180672466, 76232989453, 76284703504, 76335814646, 76386322905, 76436228307, 76485530881,
  76534230654, 76582327655, 76629821913, 76676713457, 76723002317, 76768688523, 76813772105, 76858253095, 76902131523, 76945407421,
  76988080820, 77030151753, 77071620251, 77112486346, 77152750070, 77192411455, 77231470534, 77269927339, 77307781902, 77345034254,
  77381684428, 77417732455, 77453178367, 77488022194, 77522263968, 77555903719, 77588941477, 77621377271, 77653211130, 77684443083,
  77715073158, 77745101381, 77774527779, 77803352378, 77831575202, 77859196275, 77886215619, 77912633257, 77938449209, 77963663494,
  77988276131, 78012287136, 78035696525, 78058504312, 78080710509, 78102315127, 78123318175, 78143719660, 78163519588, 78182717962,
  78201314784, 78219310053, 78236703765, 78253495915, 78269686496, 78285275496, 78300262903, 78314648700, 78328432869, 78341615388,
  78354196231, 78366175370, 78377552773, 78388328405, 78398502226, 78408074192, 78417044256, 78425412367, 78433178468, 78440342498,
  78446904391, 78452864076, 78458221477, 78462976512, 78467129092, 78470679124, 78473626506, 78475971131, 78477712883, 78478851639,
  78479387268, 78479319630, 78478648575, 78477373962, 78475495659, 78473013546, 78469927514, 78466237463, 78461943300, 78457044942,
  78451542312, 78445435342, 78438723972, 78431408148, 78423487825, 78414962963, 78405833532, 78396099506, 78385760867, 78374817604,
  78363269711, 78351117190, 78338360047, 78324998296, 78311031956, 78296461050, 78281285609, 78265505668, 78249121269, 78232132459,
  78214539290, 78196341818, 78177540104, 78158134214, 78138124217, 78117510188, 78096292205, 78074470350, 78052044708, 78029015369,
  78005382427, 77981145977, 77956306120, 77930862958, 77904816598, 77878167150, 77850914725, 77823059438, 77794601405, 77765540748,
  77735877589, 77705612051, 77674744261, 77643274345, 77611202433, 77578528657, 77545253148, 77511376041, 77476897470, 77441817571,
  77406136482, 77369854340, 77332971283, 77295487451, 77257402982, 77218718017, 77179432695, 77139547155, 77099061538, 77057975982,
  77016290626, 76974005608, 76931121066, 76887637137, 76843553956, 76798871658, 76753590376, 76707710243, 76661231389, 76614153942,
  76566478029, 76518203776, 76469331305, 76419860739, 76369792206, 76319125829, 76267861729, 76216000024, 76163540827, 76110484249,
  76056830396, 76002579371, 75947731275, 75892286205, 75836244254, 75779605509, 75722370053, 75664537963, 75606109312, 75547084166,
  75487462587, 75427244631, 75366430348, 75305019781, 75243012968, 75180409940, 75117210722, 75053415331, 74989023780, 74924036075,
  74858452213, 74792272184, 74725495971, 74658123546, 74590154875, 74521589914, 74452428611, 74382670904, 74312316721, 74241365981,
  74169818594, 74097674457, 74024933458, 73951595475, 73877660375, 73803128012, 73727998228, 73652270853, 73575945704, 73499022587,
  73421501291, 73343381595, 73264663261, 73185346038, 73105429658, 73024913840, 72943798284, 72862082676, 72779766684, 72696849957,
  72613332127, 72529212806, 72444491588, 72359168045, 72273241729, 72186712170, 72099578876, 72011841331, 71923498993, 71834551296,
  71744997647, 71654837424, 71564069978, 71472694627, 71380710659, 71288117328, 71194913853, 71101099416, 71006673159, 70911634182,
  70815981541, 70719714246, 70622831257, 70525331478, 70427213756, 70328476876, 70229119551, 70129140421, 70028538040, 69927310867,
  69825457253, 69722975417, 69619866773, 69516132717, 69411774988, 69306795476, 69201195504, 69094976376, 68988139354, 68880685705,
  68772616679, 68663933507, 68554637402, 68444729533, 68334211075, 68223083186, 68111347005, 67999003653, 67886054205, 67772499691,
  67658341177, 67543579764, 67428216426, 67312252090, 67195687776, 67078524456, 66960763112, 66842404849, 66723450553, 66603901063,
  66483757229, 66363019939, 66241690004, 66119768216, 65997255348, 65874152154, 65750459368, 65626177735, 65501307980, 65375850780,
  65249806791, 65123176680, 64995961096, 64868160729, 64739776187, 64610807962, 64481256591, 64351122590, 64220407006, 64089109855,
  63957231623, 63824772778, 63691733765, 63558115010, 63423916918, 63289139871, 63153784231, 63017850304, 62881338410, 62744248846,
  62606581887, 62468337787, 62329516778, 62190119032, 62050144735, 61909594052, 61768467123, 61626764066, 61484484938, 61341629810,
  61198198728, 61054191716, 60909608773, 60764449873, 60618714965, 60472403973, 60325516755, 60178053185, 60030013110, 59881396352,
  59732202705, 59582431936, 59432084303, 59281160462, 59129660000, 58977582563, 58824927679, 58671694847, 58517883626, 58363493454,
  58208523738, 58052974412, 57896844816, 57740134258, 57582842011, 57424967317, 57266509382, 57107467377, 56947840540, 56787627971,
  56626828733, 56465441851, 56303466418, 56140901381, 55977745648, 55813998196, 55649657850, 55484723730, 55319194687, 55153069411,
  54986346548, 54819024696, 54651102406, 54482578303, 54313450839, 54143718412, 53973379370, 53802432005, 53630874686, 53458705591,
  53285922840, 53112524491, 52938508742, 52763873630, 52588616819, 52412736224, 52236229618, 52059094567, 51881328804, 51702929722,
  51523894937, 51344221641, 51163907168, 50982948697, 50801343301, 50619087978, 50436179599, 50252614903, 50068390538, 49883503033,
  49697948791, 49511724098, 49324825071, 49137247826, 48948988176, 48760041770, 48570404086, 48380070418, 48189035862, 47997295308,
  47804843420, 47611674626, 47417783095, 47223162785, 47027807268, 46831709789, 46634863236, 46437260106, 46238892464, 46039751900,
  45839829472, 45639115667, 45437600254, 45235272229, 45032119696, 44828129706, 44623288071, 44417579074, 44210985119, 44003486196,
  43795058229, 43586242461, 43377037152, 43167502141, 42957664674, 42747430330, 42536797306, 42325759513, 42114319376, 41902475036,
  41690224613, 41477566206, 41264493508, 41051008970, 40837110631, 40622796510, 40408064605, 40192908370, 39977321176, 39761310065,
  39544882164, 39328016862, 39110707300, 38892970025, 38674798146, 38456194202, 38237179882, 38017719411, 37797805645, 37577441076,
  37356633131, 37135369605, 36913648068, 36691466052, 36468821079, 36245710629, 36022137257, 35798098413, 35573586344, 35348598394,
  35123137151, 34897199926, 34670794640, 34443907911, 34216520751, 33988641099, 33760266072, 33531486363, 33302127668, 33072270270,
  32841911154, 32611047265, 32379675504, 32147792730, 31915395758, 31682481359, 31449040354, 31215075328, 30980582909, 30745559676,
  30510002159, 30273906834, 30037263935, 29800076032, 29562339439, 29324050427, 29085205183, 28845793382, 28605817579, 28365273805,
  28124158000, 27882466052, 27640193782, 27397336941, 27153891209, 26909845267, 26665201583, 26419955614, 26174102736, 25927638244,
  25680557351, 25432942958, 25184863438, 24936137447, 24686774591, 24436754585, 24186071923, 23934736387, 23682726881, 23430037606,
  23176757672, 22922785880, 22668116042, 22412741875, 22156656934, 21899854656, 21642328356, 21384088323, 21125110387, 20865387417,
  20604912089, 20343694949, 20081710308, 19818950366, 19555425822, 19291109728, 19026051266, 18760203567, 18493538364, 18226046640,
  17957719106, 17688546254, 17418539181, 17147666963, 16875919305, 16603285652, 16329755110, 16055338975, 15780003217, 15503735964,
  15226525010, 14948392080, 14669308005, 14389207384, 14108130745, 13826051595, 13542932797, 13258800188, 12973593584, 12687348384,
  12399990166, 12111540104, 11821969377, 11531257132, 11239387426, 10946335952, 10652077197, 10356592225, 10059857361, 9761848063,
  9462540559, 9161902489, 8859929764, 8556566997, 8251782297, 7945542040, 7637810420, 7328549165, 7017718409, 6705274505,
  6391171925, 6075361218, 5757800811, 5438418700, 5117152929, 4793936290, 4468695057, 4141348304, 3811807330, 3479973248,
  3145740108, 2808976337, 2469540373, 2127269347, 1781972649, 1433426327, 1081356571, 725428021, 365213049, 0]

private def c171_out : List Nat :=
[0, 305715001, 610833263, 915354767, 1219279493, 1522607422, 1825338535, 2127472812, 2429010234, 2729950782,
  3030294436, 3330041178, 3629190988, 3927743847, 4225699737, 4523058638, 4819820532, 5115985399, 5411553221, 5706523979,
  6000897654, 6294674228, 6587853681, 6880435996, 7172421153, 7463809135, 7754599922, 8044793497, 8334389841, 8623388935,
  8911790761, 9199595301, 9486802537, 9773412451, 10059425024, 10344840238, 10629658075, 10913878518, 11197501548, 11480527147,
  11762955297, 12044785981, 12326019180, 12606654877, 12886693054, 13166133693, 13444976777, 13723222288, 14000870208, 14277920520,
  14554373206, 14830228249, 15105485631, 15380145335, 15654207343, 15927671638, 16200538203, 16472807021, 16744478074, 17015551346,
  17286026819, 17555904476, 17825184300, 18093866274, 18361950381, 18629436604, 18896324927, 19162615332, 19428307803, 19693402323,
  19957898875, 20221797443, 20485098010, 20747800559, 21009905074, 21271411539, 21532319937, 21792630252, 22052342468, 22311456568,
  22569972536, 22827890356, 23085210012, 23341931488, 23598054768, 23853579836, 24108506676, 24362835273, 24616565610, 24869697672,
  25122231444, 25374166909, 25625504053, 25876242860, 26126383314, 26375925400, 26624869103, 26873214408, 27120961300, 27368109763,
  27614659783, 27860611345, 28105964434, 28350719035, 28594875133, 28838432714, 29081391763, 29323752266, 29565514208, 29806677575,
  30047242353, 30287208528, 30526576085, 30765345011, 31003515291, 31241086912, 31478059860, 31714434121, 31950209681, 32185386527,
  32419964646, 32653944024, 32887324647, 33120106503, 33352289578, 33583873859, 33814859334, 34045245989, 34275033812, 34504222789,
  34732812909, 34960804158, 35188196524, 35414989995, 35641184558, 35866780201, 36091776912, 36316174679, 36539973490, 36763173333,
  36985774196, 37207776067, 37429178934, 37649982786, 37870187612, 38089793400, 38308800138, 38527207815, 38745016420, 38962225942,
  39178836370, 39394847692, 39610259898, 39825072977, 40039286918, 40252901710, 40465917342, 40678333804, 40890151085, 41101369174,
  41311988061, 41522007735, 41731428186, 41940249404, 42148471378, 42356094098, 42563117554, 42769541735, 42975366631, 43180592232,
  43385218527, 43589245507, 43792673161, 43995501479, 44197730450, 44399360065, 44600390313, 44800821184, 45000652667, 45199884752,
  45398517429, 45596550688, 45793984518, 45990818909, 46187053850, 46382689331, 46577725341, 46772161870, 46965998907, 47159236442,
  47351874464, 47543912962, 47735351926, 47926191345, 48116431209, 48306071506, 48495112227, 48683553360, 48871394894, 49058636819,
  49245279124, 49431321798, 49616764831, 49801608211, 49985851928, 50169495971, 50352540329, 50534984992, 50716829949, 50898075189,
  51078720701, 51258766475, 51438212500, 51617058765, 51795305260, 51972951974, 52149998896, 52326446017, 52502293325, 52677540811,
  52852188464, 53026236274, 53199684230, 53372532323, 53544780542, 53716428878, 53887477320, 54057925859, 54227774485, 54397023189,
  54565671961, 54733720791, 54901169671, 55068018591, 55234267542, 55399916515, 55564965501, 55729414491, 55893263477, 56056512450,
  56219161402, 56381210325, 56542659211, 56703508051, 56863756838, 57023405565, 57182454223, 57340902806, 57498751306, 57655999717,
  57812648031, 57968696242, 58124144343, 58278992328, 58433240191, 58586887926, 58739935527, 58892382988, 59044230304, 59195477470,
  59346124480, 59496171330, 59645618015, 59794464530, 59942710871, 60090357034, 60237403015, 60383848810, 60529694416, 60674939829,
  60819585046, 60963630064, 61107074880, 61249919491, 61392163895, 61533808090, 61674852074, 61815295845, 61955139401, 62094382740,
  62233025862, 62371068765, 62508511448, 62645353910, 62781596150, 62917238168, 63052279964, 63186721537, 63320562887, 63453804014,
  63586444919, 63718485602, 63849926063, 63980766303, 64111006322, 64240646122, 64369685703, 64498125066, 64625964213, 64753203144,
  64879841861, 65005880365, 65131318657, 65256156739, 65380394612, 65504032277, 65627069736, 65749506991, 65871344042, 65992580891,
  66113217540, 66233253989, 66352690240, 66471526294, 66589762152, 66707397815, 66824433284, 66940868559, 67056703641, 67171938530,
  67286573226, 67400607729, 67514042039, 67626876155, 67739110076, 67850743801, 67961777328, 68072210655, 68182043780, 68291276700,
  68399909412, 68507941913, 68615374198, 68722206262, 68828438101, 68934069708, 69039101077, 69143532200, 69247363070, 69350593678,
  69453224014, 69555254068, 69656683829, 69757513285, 69857742424, 69957371234, 70056399700, 70154827810, 70252655549, 70349882902,
  70446509855, 70542536393, 70637962501, 70732788164, 70827013366, 70920638091, 71013662324, 71106086050, 71197909253, 71289131918,
  71379754030, 71469775573, 71559196532, 71648016893, 71736236641, 71823855762, 71910874242, 71997292067, 72083109224, 72168325701,
  72252941484, 72336956562, 72420370923, 72503184557, 72585397452, 72667009599, 72748020988, 72828431610, 72908241456, 72987450519,
  73066058791, 73144066266, 73221472938, 73298278802, 73374483852, 73450088085, 73525091498, 73599494088, 73673295853, 73746496792,
  73819096904, 73891096189, 73962494649, 74033292285, 74103489099, 74173085095, 74242080277, 74310474649, 74378268217, 74445460986,
  74512052964, 74578044158, 74643434577, 74708224229, 74772413125, 74836001275, 74898988690, 74961375382, 75023161364, 75084346650,
  75144931253, 75204915189, 75264298472, 75323081119, 75381263147, 75438844573, 75495825416, 75552205694, 75607985426, 75663164632,
  75717743333, 75771721550, 75825099304, 75877876618, 75930053514, 75981630016, 76032606147, 76082981932, 76132757395, 76181932562,
  76230507458, 76278482109, 76325856541, 76372630781, 76418804856, 76464378794, 76509352621, 76553726366, 76597500056, 76640673719,
  76683247384, 76725221078, 76766594830, 76807368668, 76847542620, 76887116714, 76926090979, 76964465442, 77002240130, 77039415071,
  77075990292, 77111965820, 77147341682, 77182117903, 77216294509, 77249871524, 77282848973, 77315226880, 77347005268, 77378184160,
  77408763577, 77438743539, 77468124067, 77496905179, 77525086893, 77552669225, 77579652191, 77606035806, 77631820082, 77657005031,
  77681590663, 77705576986, 77728964007, 77751751732, 77773940164, 77795529305, 77816519155, 77836909711, 77856700968, 77875892920,
  77894485558, 77912478870, 77929872843, 77946667459, 77962862699, 77978458541, 77993454959, 78007851925, 78021649407, 78034847370,
  78047445775, 78059444579, 78070843736, 78081643195, 78091842902, 78101442798, 78110442818, 78118842895, 78126642954, 78133842916,
  78140442697, 78146442206, 78151841347, 78156640016, 78160838103, 78164435492, 78167432057, 78169827665, 78171622174, 78172815433,
  78173407299, 78173397640, 78172786330, 78171573256, 78169758316, 78167341415, 78164322468, 78160701397, 78156478131, 78151652607,
  78146224770, 78140194571, 78133561970, 78126326932, 78118489430, 78110049443, 78101006958, 78091361966, 78081114466, 78070264462,
  78058811965, 78046756991, 78034099561, 78020839702, 78006977447, 77992512834, 77977445907, 77961776714, 77945505310, 77928631752,
  77911156102, 77893078428, 77874398801, 77855117296, 77835233993, 77814748974, 77793662325, 77771974137, 77749684503, 77726793520,
  77703301288, 77679207910, 77654513493, 77629218146, 77603321980, 77576825109, 77549727650, 77522029724, 77493731452, 77464832956,
  77435334362, 77405235796, 77374537386, 77343239262, 77311341556, 77278844399, 77245747926, 77212052271, 77177757569, 77142863957,
  77107371571, 77071280548, 77034591026, 76997303142, 76959417035, 76920932841, 76881850699, 76842170745, 76801893116, 76761017947,
  76719545374, 76677475532, 76634808554, 76591544572, 76547683717, 76503226118, 76458171903, 76412521199, 76366274130, 76319430818,
  76271991383, 76223955946, 76175324631, 76126097560, 76076274850, 76025856615, 75974842967, 75923234013, 75871029857, 75818230599,
  75764836337, 75710847166, 75656263175, 75601084448, 75545311066, 75488943103, 75431980628, 75374423706, 75316272396, 75257526751,
  75198186818, 75138252638, 75077724246, 75016601670, 74954884932, 74892574048, 74829669028, 74766169874, 74702076583, 74637389142,
  74572107530, 74506231718, 74439761670, 74372697340, 74305038673, 74236785606, 74167938064, 74098495965, 74028459217, 73957827715,
  73886601346, 73814779986, 73742363500, 73669351741, 73595744550, 73521541757, 73446743177, 73371348614, 73295357858, 73218770685,
  73141586858, 73063806125, 72985428219, 72906452857, 72826879740, 72746708554, 72665938966, 72584570627, 72502603169, 72420036205,
  72336869329, 72253102115, 72168734116, 72083764864, 71998193868, 71912020613, 71825244561, 71737865148, 71649881783, 71561293848,
  71472100695, 71382301648, 71291895998, 71200883003, 71109261886, 71017031834, 70924191994, 70830741472, 70736679331, 70642004587,
  70546716206, 70450813101, 70354294127, 70257158076, 70159403673, 70061029567, 69962034324, 69862416415, 69762174205, 69661305927,
  69559812984, 69457696762, 69354958627, 69251600289, 69147623605, 69043029871, 68937820364, 68831996318, 68725558973, 68618509553,
  68510849262, 68402579286, 68293700768, 68184214859, 68074122690, 67963425376, 67852124012, 67740219649, 67627713293, 67514605986,
  67400898804, 67286592698, 67171688572, 67056187422, 66940090198, 66823397859, 66706111486, 66588231943, 66469760048, 66350696629,
  66231042553, 66110798609, 65989965568, 65868544183, 65746535187, 65623939294, 65500757228, 65376989696, 65252637355, 65127700841,
  65002180802, 64876077868, 64749392710, 64622125918, 64494277966, 64365849373, 64236840637, 64107252785, 63977085817, 63846340204,
  63715016395, 63583114820, 63450635888, 63317579986, 63183947482, 63049738722, 62914953996, 62779593607, 62643657839, 62507146951,
  62370061183, 62232400751, 62094165814, 61955356544, 61815973091, 61676015583, 61535484123, 61394378755, 61252699537, 61110446504,
  60967619665, 60824219007, 60680244492, 60535696058, 60390573616, 60244877014, 60098606114, 59951760752, 59804340738, 59656345856,
  59507775863, 59358631003, 59208911917, 59058618183, 58907749437, 58756305199, 58604284958, 58451688266, 58298514552, 58144763215,
  57990434179, 57835526777, 57680040308, 57523974040, 57367327207, 57210099009, 57052288612, 56893895247, 56734918008, 56575355952,
  56415208099, 56254473538, 56093151210, 55931240019, 55768738938, 55605646787, 55441962681, 55277685467, 55112813832, 54947346420,
  54781281826, 54614618599, 54447355362, 54279490564, 54111022603, 53941949826, 53772270524, 53601983066, 53431085630, 53259576336,
  53087453243, 52914714549, 52741358292, 52567382138, 52392784005, 52217561668, 52041712697, 51865234828, 51688125458, 51510382206,
  51332002270, 51152982989, 50973321548, 50793015027, 50612060429, 50430454633, 50248194387, 50065276348, 49881697053, 49697452917,
  49512540235, 49326955136, 49140693747, 48953751894, 48766125241, 48577809281, 48388799323, 48199090481, 48008677663, 47817555553,
  47625718598, 47433160990, 47239876711, 47045859358, 46851102201, 46655598159, 46459339759, 46262319100, 46064527808, 45865956980,
  45666597145, 45466438118, 45265468945, 45063677785, 44861051751, 44657576721, 44453237056, 44248015246, 44041891383, 43834841513,
  43627405574, 43419581834, 43211368553, 43002825570, 42793980130, 42584737813, 42375096816, 42165051050, 41954602941, 41743750629,
  41532492233, 41320825854, 41108745183, 40896252672, 40683346361, 40470024267, 40256284389, 40042120182, 39827525015, 39612505932,
  39397070059, 39181196784, 38964879249, 38748134002, 38530954150, 38313342233, 38095319941, 37876851498, 37657929760, 37438557218,
  37218741301, 36998469803, 36777740294, 36556550305, 36334897359, 36112778937, 35890197592, 35667150776, 35443630735, 35219634813,
  34995165598, 34770220401, 34544807143, 34318912441, 34092517309, 33865629685, 33638246686, 33410459004, 33182092336, 32953226965,
  32723859877, 32493988015, 32263608282, 32032717536, 31801312592, 31569390221, 31336941244, 31103968245, 30870467853, 30636436647,
  30401871157, 30166767859, 29931116988, 29694921112, 29458176546, 29220879561, 28983026345, 28744606571, 28505622795, 28266071048,
  28025947271, 27785247351, 27543967108, 27302102295, 27059648591, 26816594676, 26572943019, 26328689077, 26083828226, 25838355761,
  25592266896, 25345644531, 25098557039, 24850823075, 24602452246, 24353424268, 24103733634, 23853390125, 23602372647, 23350675400,
  23098387494, 22845407730, 22591729920, 22337347781, 22082254868, 21826444618, 21569910345, 21312662340, 21054676431, 20795945489,
  20536462189, 20276237077, 20015244463, 19753476549, 19490944032, 19227619965, 18963553531, 18698697859, 18433024684, 18166524988,
  17899189482, 17631008658, 17361993613, 17092113422, 16821357791, 16549716166, 16277177651, 16003753543, 15729409812, 15454134586,
  15177915660, 14900774758, 14622682711, 14343574118, 14063489507, 13782402384, 13500275614, 13217135032, 12932920455, 12647667282,
  12361301091, 12073843056, 11785264356, 11495544138, 11204666460, 10912607014, 10619340287, 10324847343, 10029104507, 9732087236,
  9433771760, 9134125718, 8833145021, 8530774281, 8226981608, 7921733378, 7614993785, 7306724557, 6996885829, 6685433953,
  6372323401, 6057504721, 5740936341, 5422546258, 5102272514, 4780047903, 4455798697, 4129443972, 3800895025, 3470052971,
  3136811858, 2801040115, 2462596179, 2121317180, 1777012510, 1429458215, 1078380487, 723443965, 364221021, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 1019 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 889 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 119047521 119970370 1000000 tailC_130_1024 889 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 844625163998 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    844625163998 * 922849 ^ 300 ≤ 30 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 30 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 1019, (runPrimalTours 1019 130 1024 300 (gsInitList180 1019)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 1019) (b := 130) (epsP := 1024) (s_sub_b := 889) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 119047521) (bp := 119970370) (p := 922849) (q := 1000000)
    (D := 1000000000) (A := 844625163998) (B := 30) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 1019 169 44000 1 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 850) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 1019 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 849) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 1019 170 44000 9 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 849) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 1019 170 44000 23 c169_out = c170_out := by
  have ha0 : runPrimalTours 1019 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 1019 170 44000 23 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 1019 170 44000 t c169_out) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 1019 170 44000 14 9 c169_out).trans
        ((congrArg (runPrimalTours 1019 170 44000 9) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 1019 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 848) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 1019 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 1019 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 303909401 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 1019 W14_D_FIN W14_EPS_172 (runCone 1019 w14OuterCone c171_out) = 303909401 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 303909401 D24 (85801438 * 85801438) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 1019 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 1019 1019 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 1019 1019 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 1019, (gsSchedUQ24_180 1019 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 1019 w14OuterStages = (runPrimalTours 1019 171 W14_EPS_172 3 (runPrimalTours 1019 170 W14_EPS_172 23 (runPrimalTours 1019 169 W14_EPS_172 1 (runPrimalTours 1019 130 W14_EPS_PRE 300 (gsInitList180 1019))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 1019 w14OuterStages = (runPrimalTours 1019 171 44000 3 (runPrimalTours 1019 170 44000 23 (runPrimalTours 1019 169 44000 1 (runPrimalTours 1019 130 1024 300 (gsInitList180 1019))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 1019, (runPrimalTours 1019 169 44000 1 (runPrimalTours 1019 130 1024 300 (gsInitList180 1019))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h_stage0_le r hr
  have h2 : ∀ r ≤ 1019, (runPrimalTours 1019 170 44000 23 (runPrimalTours 1019 169 44000 1 (runPrimalTours 1019 130 1024 300 (gsInitList180 1019)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 1019 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 1019) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 1019) (le_refl 1019)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 1019) (le_refl 1019)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 303909401 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 1019 W14_D_FIN W14_EPS_172
            (runCone 1019 w14OuterCone (gsSchedUQ24_180 1019 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 1019 W14_D_FIN W14_EPS_172 (runCone 1019 w14OuterCone c171_out) := hmono_n
      _ = 303909401 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((303909401 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((85801438 * 85801438 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
