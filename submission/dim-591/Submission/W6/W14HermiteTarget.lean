import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 591` Hermite Multiplier (`gamma = 1897334 / 10000 = 189.733400`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 169x5 -> 170x3 -> 171x2 -> 172x20` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `176013777` (`gamma_exact = 189.733286 <= 189.733400`).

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
def W14_GAMMA_NUM : Nat := 1897334
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 169 5 W14_EPS_172
  , .primal 170 3 W14_EPS_172
  , .primal 171 2 W14_EPS_172
  , .primal 172 20 W14_EPS_172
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
[0, 1490273920, 2975496064, 4455666432, 5930785024, 7400851840, 8865866880, 10325830144, 11780741632, 13230601344,
  14675409280, 16115165440, 17549869824, 18979522432, 20404123264, 21823672320, 23238169600, 24647615104, 26052008832, 27451350784,
  28845640960, 30234879360, 31619065984, 32998200832, 34372283904, 35741315200, 37105294720, 38464222464, 39818098432, 41166922624,
  42510695040, 43849415680, 45183084544, 46511701632, 47835266944, 49153780480, 50467242240, 51775652224, 53079010432, 54377316864,
  55670571520, 56958774400, 58241925504, 59520024832, 60793072384, 62061068160, 63324012160, 64581904384, 65834744832, 67082533504,
  68325270400, 69562955520, 70795588864, 72023170432, 73245700224, 74463178240, 75675604480, 76882978944, 78085301632, 79282572544,
  80474791680, 81661959040, 82844074624, 84021138432, 85193150464, 86360110720, 87522019200, 88678875904, 89830680832, 90977433984,
  92119135360, 93255784960, 94387382784, 95513928832, 96635423104, 97751865600, 98863256320, 99969595264, 101070882432, 102167117824,
  103258301440, 104344433280, 105425513344, 106501541632, 107572518144, 108638442880, 109699315840, 110755137024, 111805906432, 112851624064,
  113892289920, 114927904000, 115958466304, 116983976832, 118004435584, 119019842560, 120030197760, 121035501184, 122035752832, 123030952704,
  124021100800, 125006197120, 125986241664, 126961234432, 127931175424, 128896064640, 129855902080, 130810687744, 131760421632, 132705103744,
  133644734080, 134579312640, 135508839424, 136433314432, 137352737664, 138267109120, 139176428800, 140080696704, 140979912832, 141874077184,
  142763189760, 143647250560, 144526259584, 145400216832, 146269122304, 147132976000, 147991777920, 148845528064, 149694226432, 150537873024,
  151376467840, 152210010880, 153038502144, 153861941632, 154680329344, 155493665280, 156301949440, 157105181824, 157903362432, 158696491264,
  159484568320, 160267593600, 161045567104, 161818488832, 162586358784, 163349176960, 164106943360, 164859657984, 165607320832, 166349931904,
  167087491200, 167819998720, 168547454464, 169269858432, 169987210624, 170699511040, 171406759680, 172108956544, 172806101632, 173498194944,
  174185236480, 174867226240, 175544164224, 176216050432, 176882884864, 177544667520, 178201398400, 178853077504, 179499704832, 180141280384,
  180777804160, 181409276160, 182035696384, 182657064832, 183273381504, 183884646400, 184490859520, 185092020864, 185688130432, 186279188224,
  186865194240, 187446148480, 188022050944, 188592901632, 189158700544, 189719447680, 190275143040, 190825786624, 191371378432, 191911918464,
  192447406720, 192977843200, 193503227904, 194023560832, 194538841984, 195049071360, 195554248960, 196054374784, 196549448832, 197039471104,
  197524441600, 198004360320, 198479227264, 198949042432, 199413805824, 199873517440, 200328177280, 200777785344, 201222341632, 201661846144,
  202096298880, 202525699840, 202950049024, 203369346432, 203783592064, 204192785920, 204596928000, 204996018304, 205390056832, 205779043584,
  206162978560, 206541861760, 206915693184, 207284472832, 207648200704, 208006876800, 208360501120, 208709073664, 209052594432, 209391063424,
  209724480640, 210052846080, 210376159744, 210694421632, 211007631744, 211315790080, 211618896640, 211916951424, 212209954432, 212497905664,
  212780805120, 213058652800, 213331448704, 213599192832, 213861885184, 214119525760, 214372114560, 214619651584, 214862136832, 215099570304,
  215331952000, 215559281920, 215781560064, 215998786432, 216210961024, 216418083840, 216620154880, 216817174144, 217009141632, 217196057344,
  217377921280, 217554733440, 217726493824, 217893202432, 218054859264, 218211464320, 218363017600, 218509519104, 218650968832, 218787366784,
  218918712960, 219045007360, 219166249984, 219282440832, 219393579904, 219499667200, 219600702720, 219696686464, 219787618432, 219873498624,
  219954327040, 220030103680, 220100828544, 220166501632, 220227122944, 220282692480, 220333210240, 220378676224, 220419090432, 220454452864,
  220484763520, 220510022400, 220530229504, 220545384832, 220555488384, 220560540160, 220560540160, 220555488384, 220545384832, 220530229504,
  220510022400, 220484763520, 220454452864, 220419090432, 220378676224, 220333210240, 220282692480, 220227122944, 220166501632, 220100828544,
  220030103680, 219954327040, 219873498624, 219787618432, 219696686464, 219600702720, 219499667200, 219393579904, 219282440832, 219166249984,
  219045007360, 218918712960, 218787366784, 218650968832, 218509519104, 218363017600, 218211464320, 218054859264, 217893202432, 217726493824,
  217554733440, 217377921280, 217196057344, 217009141632, 216817174144, 216620154880, 216418083840, 216210961024, 215998786432, 215781560064,
  215559281920, 215331952000, 215099570304, 214862136832, 214619651584, 214372114560, 214119525760, 213861885184, 213599192832, 213331448704,
  213058652800, 212780805120, 212497905664, 212209954432, 211916951424, 211618896640, 211315790080, 211007631744, 210694421632, 210376159744,
  210052846080, 209724480640, 209391063424, 209052594432, 208709073664, 208360501120, 208006876800, 207648200704, 207284472832, 206915693184,
  206541861760, 206162978560, 205779043584, 205390056832, 204996018304, 204596928000, 204192785920, 203783592064, 203369346432, 202950049024,
  202525699840, 202096298880, 201661846144, 201222341632, 200777785344, 200328177280, 199873517440, 199413805824, 198949042432, 198479227264,
  198004360320, 197524441600, 197039471104, 196549448832, 196054374784, 195554248960, 195049071360, 194538841984, 194023560832, 193503227904,
  192977843200, 192447406720, 191911918464, 191371378432, 190825786624, 190275143040, 189719447680, 189158700544, 188592901632, 188022050944,
  187446148480, 186865194240, 186279188224, 185688130432, 185092020864, 184490859520, 183884646400, 183273381504, 182657064832, 182035696384,
  181409276160, 180777804160, 180141280384, 179499704832, 178853077504, 178201398400, 177544667520, 176882884864, 176216050432, 175544164224,
  174867226240, 174185236480, 173498194944, 172806101632, 172108956544, 171406759680, 170699511040, 169987210624, 169269858432, 168547454464,
  167819998720, 167087491200, 166349931904, 165607320832, 164859657984, 164106943360, 163349176960, 162586358784, 161818488832, 161045567104,
  160267593600, 159484568320, 158696491264, 157903362432, 157105181824, 156301949440, 155493665280, 154680329344, 153861941632, 153038502144,
  152210010880, 151376467840, 150537873024, 149694226432, 148845528064, 147991777920, 147132976000, 146269122304, 145400216832, 144526259584,
  143647250560, 142763189760, 141874077184, 140979912832, 140080696704, 139176428800, 138267109120, 137352737664, 136433314432, 135508839424,
  134579312640, 133644734080, 132705103744, 131760421632, 130810687744, 129855902080, 128896064640, 127931175424, 126961234432, 125986241664,
  125006197120, 124021100800, 123030952704, 122035752832, 121035501184, 120030197760, 119019842560, 118004435584, 116983976832, 115958466304,
  114927904000, 113892289920, 112851624064, 111805906432, 110755137024, 109699315840, 108638442880, 107572518144, 106501541632, 105425513344,
  104344433280, 103258301440, 102167117824, 101070882432, 99969595264, 98863256320, 97751865600, 96635423104, 95513928832, 94387382784,
  93255784960, 92119135360, 90977433984, 89830680832, 88678875904, 87522019200, 86360110720, 85193150464, 84021138432, 82844074624,
  81661959040, 80474791680, 79282572544, 78085301632, 76882978944, 75675604480, 74463178240, 73245700224, 72023170432, 70795588864,
  69562955520, 68325270400, 67082533504, 65834744832, 64581904384, 63324012160, 62061068160, 60793072384, 59520024832, 58241925504,
  56958774400, 55670571520, 54377316864, 53079010432, 51775652224, 50467242240, 49153780480, 47835266944, 46511701632, 45183084544,
  43849415680, 42510695040, 41166922624, 39818098432, 38464222464, 37105294720, 35741315200, 34372283904, 32998200832, 31619065984,
  30234879360, 28845640960, 27451350784, 26052008832, 24647615104, 23238169600, 21823672320, 20404123264, 18979522432, 17549869824,
  16115165440, 14675409280, 13230601344, 11780741632, 10325830144, 8865866880, 7400851840, 5930785024, 4455666432, 2975496064,
  1490273920, 0]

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
[0, 213219176, 425718772, 637498788, 848559222, 1058900074, 1268521344, 1477423031, 1685605136, 1893067659,
  2099810601, 2305833962, 2511137744, 2715721948, 2919586576, 3122731630, 3325157113, 3526863026, 3727849373, 3928116157,
  4127663381, 4326491048, 4524599163, 4721987730, 4918656754, 5114606239, 5309836190, 5504346613, 5698137513, 5891208896,
  6083560767, 6275193134, 6466106002, 6656299379, 6845773271, 7034527685, 7222562629, 7409878110, 7596474136, 7782350714,
  7967507853, 8151945560, 8335663843, 8518662710, 8700942170, 8882502230, 9063342898, 9243464183, 9422866092, 9601548634,
  9779511816, 9956755645, 10133280129, 10309085276, 10484171092, 10658537583, 10832184756, 11005112617, 11177321171, 11348810423,
  11519580377, 11689631037, 11858962406, 12027574487, 12195467281, 12362640790, 12529095013, 12694829949, 12859845596, 13024141951,
  13187719009, 13350576765, 13512715211, 13674134339, 13834834139, 13994814598, 14154075703, 14312617439, 14470439789, 14627542736,
  14783926261, 14939590345, 15094534968, 15248760108, 15402265744, 15555051855, 15707118418, 15858465410, 16009092810, 16159000594,
  16308188741, 16456657228, 16604406033, 16751435135, 16897744513, 17043334146, 17188204014, 17332354098, 17475784379, 17618494839,
  17760485461, 17901756230, 18042307130, 18182138147, 18321249269, 18459640483, 18597311779, 18734263147, 18870494579, 19006006068,
  19140797608, 19274869195, 19408220826, 19540852499, 19672764214, 19803955972, 19934427775, 20064179627, 20193211534, 20321523504,
  20449115545, 20575987667, 20702139881, 20827572201, 20952284642, 21076277219, 21199549951, 21322102856, 21443935955, 21565049270,
  21685442824, 21805116642, 21924070749, 22042305173, 22159819941, 22276615084, 22392690631, 22508046615, 22622683068, 22736600023,
  22849797515, 22962275580, 23074034253, 23185073571, 23295393572, 23404994294, 23513875775, 23622038055, 23729481173, 23836205168,
  23942210080, 24047495950, 24152062817, 24255910721, 24359039701, 24461449797, 24563141048, 24664113492, 24764367167, 24863902110,
  24962718358, 25060815945, 25158194906, 25254855274, 25350797080, 25446020354, 25540525124, 25634311417, 25727379258, 25819728669,
  25911359670, 26002272279, 26092466510, 26181942376, 26270699887, 26358739048, 26446059862, 26532662327, 26618546439, 26703712189,
  26788159564, 26871888545, 26954899111, 27037191233, 27118764878, 27199620008, 27279756577, 27359174535, 27437873824, 27515854379,
  27593116128, 27669658990, 27745482878, 27820587695, 27894973334, 27968639679, 28041586604, 28113813972, 28185321634, 28256109428,
  28326177180, 28395524702, 28464151789, 28532058221, 28599243759, 28665708183, 28731451292, 28796472901, 28860772841, 28924350960,
  28987207121, 29049341208, 29110753116, 29171442754, 29231410046, 29290654930, 29349177357, 29406977292, 29464054713, 29520409610,
  29576041985, 29630951851, 29685139234, 29738604169, 29791346704, 29843366895, 29894664808, 29945240519, 29995094114, 30044225686,
  30092635337, 30140323177, 30187289323, 30233533900, 30279057040, 30323858881, 30367939568, 30411299252, 30453938088, 30495856237,
  30537053865, 30577531142, 30617288243, 30656325345, 30694642630, 30732240287, 30769118519, 30805277528, 30840717520, 30875438700,
  30909441274, 30942725448, 30975291429, 31007139421, 31038269634, 31068682276, 31098377553, 31127355668, 31155616822, 31183161213,
  31209989036, 31236100482, 31261495738, 31286174987, 31310138407, 31333386172, 31355918450, 31377735403, 31398837187, 31419223952,
  31438895844, 31457853003, 31476095559, 31493623635, 31510437344, 31526536790, 31541922069, 31556593265, 31570550453, 31583793696,
  31596323045, 31608138540, 31619240209, 31629628067, 31639302113, 31648262336, 31656508711, 31664041194, 31670859728, 31676964239,
  31682354634, 31687030806, 31690992626, 31694239950, 31696772611, 31698590423, 31699693179, 31700080650, 31699752585, 31698708708,
  31696948719, 31694472292, 31691279075, 31687368689, 31682740725, 31677394745, 31671330282, 31664546835, 31657043871, 31648820820,
  31639877075, 31630211993, 31619824888, 31608715034, 31596881660, 31584323948, 31571041033, 31557031998, 31542295872, 31526831627,
  31510638174, 31493714358, 31476058958, 31457670677, 31438548141, 31418689891, 31398094375, 31376759942, 31354684832, 31331867162,
  31308304916, 31283995924, 31258937842, 31233128116, 31206568868, 31179262266, 31151210358, 31122415031, 31092878217, 31062601812,
  31031588395, 30999839184, 30967356006, 30934140650, 30900194868, 30865520375, 30830118849, 30793991929, 30757141218, 30719568236,
  30681274510, 30642261531, 30602530752, 30562083587, 30520921412, 30479045519, 30436457209, 30393157744, 30349148349, 30304430208,
  30259004419, 30212872090, 30166034291, 30118492051, 30070246360, 30021298169, 29971648388, 29921297888, 29870247445, 29818497849,
  29766049849, 29712904152, 29659061424, 29604522289, 29549288004, 29493360342, 29436739667, 29379426415, 29321420863, 29262723242,
  29203333858, 29143252852, 29082480320, 29021017041, 28958863011, 28896018178, 28832482442, 28768255655, 28703337619, 28637728086,
  28571426890, 28504433680, 28436748052, 28368369550, 28299297803, 28229532244, 28159072251, 28087917290, 28016066623, 27943519895,
  27870276396, 27796335202, 27721695327, 27646355723, 27570315274, 27493572961, 27416127533, 27337977671, 27259121984, 27179559009,
  27099287380, 27018305480, 26936611615, 26854204008, 26771081065, 26687240978, 26602681451, 26517400518, 26431396024, 26344665545,
  26257206874, 26169017360, 26080094643, 25990435809, 25900038131, 25808898681, 25717014392, 25624382100, 25530998477, 25436860026,
  25341963131, 25246304021, 25149878767, 25052683288, 24954713284, 24855964459, 24756432123, 24656111378, 24554997105, 24453083951,
  24350366308, 24246838306, 24142493786, 24037326287, 23931329017, 23824494918, 23716816433, 23608285589, 23498893958, 23388632611,
  23277492067, 23165462238, 23052532356, 22938690922, 22823925519, 22708222741, 22591568037, 22473945511, 22355337676, 22235725091,
  22115085911, 21993395227, 21870623341, 21747375807, 21623660547, 21499464182, 21374767727, 21249579125, 21123895494, 20997807530,
  20871140932, 20743975986, 20616309681, 20488138964, 20359460739, 20230271869, 20100569171, 19970349419, 19839603439, 19708333818,
  19576537187, 19444210130, 19311349179, 19177950814, 19044005274, 18909515131, 18774476703, 18638886265, 18502740009, 18366027613,
  18228751636, 18090908114, 17952492991, 17813502159, 17673931443, 17533776600, 17393033313, 17251690268, 17109749939, 16967207787,
  16824059193, 16680299457, 16535923798, 16391015122, 16245641807, 16099622514, 15952966857, 15805654555, 15657680109, 15509053306,
  15359753058, 15209773572, 15059203964, 14907943041, 14755984624, 14603322436, 14449950039, 14295860878, 14141048275, 13985522528,
  13829259475, 13672251994, 13514492769, 13355992354, 13196725070, 13036683127, 12875877233, 12714280450, 12551941970, 12388814935,
  12224871090, 12060101429, 11894496674, 11728047329, 11560764504, 11392617288, 11223595399, 11053688297, 10882885101, 10711197123,
  10538590348, 10365052921, 10190572653, 10015171286, 9838819670, 9661452422, 9483110090, 9303766202, 9123383643, 8941988272,
  8759519929, 8576014038, 8391396204, 8205687627, 8018859516, 7830891049, 7641766315, 7451461041, 7259949750, 7067213544,
  6873228789, 6677970986, 6481416410, 6283532750, 6084315970, 5883710739, 5681685228, 5478205878, 5273236956, 5066740267,
  4858676032, 4649000695, 4437668831, 4224631101, 4009846059, 3793241841, 3574756648, 3354323453, 3131868733, 2907311799,
  2680564225, 2451527451, 2220095915, 1986138523, 1749514311, 1510061175, 1267589531, 1021876857, 772651493, 519581660,
  262246893, 0]

private def eVec130 : List Nat :=
[0, 7461733, 14904581, 22328371, 29732931, 37118089, 44483677, 51829524, 59155462, 66461325,
  73746947, 81012161, 88256806, 95480716, 102683731, 109865690, 117026432, 124165800, 131283634, 138379779,
  145454078, 152506378, 159536524, 166544364, 173529746, 180492520, 187432536, 194349647, 201243704, 208114562,
  214962075, 221786100, 228586492, 235363111, 242115815, 248844464, 255548920, 262229044, 268884700, 275515753,
  282122067, 288703510, 295259948, 301791251, 308297289, 314777931, 321233049, 327662518, 334066210, 340444001,
  346795766, 353121383, 359420731, 365693688, 371940135, 378159953, 384353024, 390519233, 396658464, 402770603,
  408855536, 414913151, 420943337, 426945984, 432920983, 438868227, 444787607, 450679019, 456542357, 462377519,
  468184401, 473962901, 479712919, 485434356, 491127114, 496791094, 502426200, 508032338, 513609412, 519157330,
  524676001, 530165331, 535625233, 541055616, 546456394, 551827480, 557168787, 562480233, 567761733, 573013205,
  578234568, 583425743, 588586650, 593717211, 598817351, 603886993, 608926064, 613934489, 618912198, 623859118,
  628775181, 633660318, 638514460, 643337542, 648129498, 652890264, 657619777, 662317975, 666984797, 671620184,
  676224077, 680796419, 685337153, 689846225, 694323580, 698769165, 703182929, 707564821, 711914791, 716232791,
  720518774, 724772693, 728994504, 733184161, 737341623, 741466847, 745559793, 749620421, 753648693, 757644571,
  761608018, 765539000, 769437482, 773303431, 777136814, 780937602, 784705763, 788441269, 792144092, 795814206,
  799451583, 803056200, 806628033, 810167060, 813673257, 817146606, 820587085, 823994677, 827369364, 830711129,
  834019957, 837295832, 840538742, 843748674, 846925615, 850069555, 853180484, 856258394, 859303277, 862315125,
  865293933, 868239695, 871152408, 874032068, 876878673, 879692222, 882472714, 885220150, 887934530, 890615858,
  893264136, 895879368, 898461559, 901010716, 903526844, 906009951, 908460045, 910877135, 913261233, 915612347,
  917930490, 920215675, 922467914, 924687222, 926873614, 929027105, 931147712, 933235452, 935290344, 937312405,
  939301656, 941258117, 943181809, 945072753, 946930974, 948756493, 950549335, 952309524, 954037087, 955732049,
  957394437, 959024279, 960621604, 962186439, 963718816, 965218764, 966686318, 968121509, 969524375, 970894951,
  972233277, 973539390, 974813333, 976055147, 977264875, 978442562, 979588253, 980701997, 981783839, 982833831,
  983852021, 984838463, 985793207, 986716309, 987607822, 988467803, 989296307, 990093393, 990859120, 991593547,
  992296734, 992968744, 993609638, 994219480, 994798335, 995346266, 995863341, 996349625, 996805186, 997230093,
  997624414, 997988219, 998321578, 998624564, 998897247, 999139701, 999351999, 999534214, 999686422, 999808697,
  999901116, 999963754, 999996690, 1000000000, 999973763, 999918057, 999832962, 999718558, 999574924, 999402143,
  999200294, 998969460, 998709723, 998421166, 998103872, 997757924, 997383406, 996980403, 996549000, 996089281,
  995601332, 995085240, 994541089, 993968967, 993368962, 992741159, 992085646, 991402512, 990691844, 989953730,
  989188260, 988395523, 987575606, 986728601, 985854596, 984953682, 984025947, 983071484, 982090382, 981082731,
  980048624, 978988150, 977901401, 976788468, 975649443, 974484418, 973293484, 972076732, 970834256, 969566148,
  968272498, 966953401, 965608947, 964239231, 962844343, 961424378, 959979427, 958509584, 957014941, 955495592,
  953951628, 952383144, 950790231, 949172984, 947531494, 945865856, 944176161, 942462504, 940724976, 938963672,
  937178684, 935370104, 933538027, 931682544, 929803749, 927901735, 925976594, 924028418, 922057302, 920063336,
  918046614, 916007228, 913945271, 911860835, 909754092, 907625215, 905474373, 903301736, 901107471, 898891744,
  896654721, 894396566, 892117441, 889817506, 887496924, 885155851, 882794447, 880412867, 878011266, 875589798,
  873148617, 870687874, 868207719, 865708302, 863189771, 860652272, 858095953, 855520957, 852927428, 850315509,
  847685342, 845037066, 842370821, 839686745, 836984976, 834265649, 831528899, 828774861, 826003668, 823215451,
  820410341, 817588469, 814749963, 811894952, 809023561, 806135918, 803232147, 800312372, 797376717, 794425303,
  791458252, 788475685, 785477719, 782464475, 779436068, 776392617, 773334237, 770261042, 767173147, 764070664,
  760953707, 757822385, 754676810, 751517092, 748343338, 745155658, 741954158, 738738944, 735510123, 732267798,
  729012074, 725743053, 722460838, 719165531, 715857232, 712536040, 709202057, 705855378, 702496103, 699124328,
  695740150, 692343663, 688934962, 685514142, 682081296, 678636516, 675179893, 671711520, 668231486, 664739881,
  661236794, 657722314, 654196527, 650659522, 647111384, 643552199, 639982052, 636401027, 632809208, 629206678,
  625593520, 621969815, 618335643, 614691087, 611036225, 607371138, 603695902, 600010598, 596315301, 592610090,
  588895039, 585170226, 581435725, 577691610, 573937955, 570174835, 566402321, 562620486, 558829402, 555029139,
  551219769, 547401362, 543573986, 539737711, 535892606, 532038738, 528176175, 524304983, 520425229, 516536979,
  512640299, 508735252, 504821904, 500908556, 496995208, 493081860, 489168512, 485255164, 481341816, 477428468,
  473515120, 469601772, 465688424, 461775076, 457861728, 453948380, 450035032, 446121684, 442208336, 438294988,
  434381640, 430468292, 426554944, 422641596, 418728248, 414814900, 410901552, 406988204, 403074856, 399161508,
  395248160, 391334812, 387421464, 383508116, 379594768, 375681420, 371768072, 367854724, 363941376, 360028028,
  356114680, 352201332, 348287984, 344374636, 340461288, 336547940, 332634592, 328721244, 324807896, 320894548,
  316981200, 313067852, 309154504, 305241156, 301327808, 297414460, 293501112, 289587764, 285674416, 281761068,
  277847720, 273934372, 270021024, 266107676, 262194328, 258280980, 254367632, 250454284, 246540936, 242627588,
  238714240, 234800892, 230887544, 226974196, 223060848, 219147500, 215234152, 211320804, 207407456, 203494108,
  199580760, 195667412, 191754064, 187840716, 183927368, 180014020, 176100672, 172187324, 168273976, 164360628,
  160447280, 156533932, 152620584, 148707236, 144793888, 140880540, 136967192, 133053844, 129140496, 125227148,
  121313800, 117400452, 113487104, 109573756, 105660408, 101747060, 97833712, 93920364, 90007016, 86093668,
  82180320, 78266972, 74353624, 70440276, 66526928, 62613580, 58700232, 54786884, 50873536, 46960188,
  43046839, 39133490, 35220141, 31306792, 27393443, 23480094, 19566745, 15653396, 11740047, 7826698,
  3913349, 0]

private def u130 : List Nat :=
[0, 213219177, 425718773, 637498789, 848559223, 1058900075, 1268521345, 1477423032, 1685605137, 1893067660,
  2099810602, 2305833963, 2511137745, 2715721949, 2919586578, 3122731632, 3325157115, 3526863028, 3727849375, 3928116159,
  4127663383, 4326491050, 4524599165, 4721987732, 4918656756, 5114606241, 5309836192, 5504346615, 5698137516, 5891208899,
  6083560770, 6275193137, 6466106005, 6656299382, 6845773274, 7034527688, 7222562632, 7409878113, 7596474139, 7782350717,
  7967507856, 8151945563, 8335663846, 8518662714, 8700942174, 8882502234, 9063342902, 9243464187, 9422866096, 9601548638,
  9779511820, 9956755649, 10133280133, 10309085280, 10484171096, 10658537587, 10832184760, 11005112621, 11177321175, 11348810428,
  11519580382, 11689631042, 11858962411, 12027574492, 12195467286, 12362640795, 12529095018, 12694829954, 12859845601, 13024141956,
  13187719014, 13350576770, 13512715216, 13674134344, 13834834144, 13994814603, 14154075709, 14312617445, 14470439795, 14627542742,
  14783926267, 14939590351, 15094534974, 15248760114, 15402265750, 15555051861, 15707118424, 15858465416, 16009092816, 16159000600,
  16308188747, 16456657234, 16604406039, 16751435141, 16897744519, 17043334153, 17188204021, 17332354105, 17475784386, 17618494846,
  17760485468, 17901756237, 18042307137, 18182138154, 18321249276, 18459640490, 18597311786, 18734263154, 18870494586, 19006006075,
  19140797615, 19274869202, 19408220833, 19540852506, 19672764221, 19803955979, 19934427783, 20064179635, 20193211542, 20321523512,
  20449115553, 20575987675, 20702139889, 20827572209, 20952284650, 21076277227, 21199549959, 21322102864, 21443935963, 21565049278,
  21685442832, 21805116650, 21924070757, 22042305181, 22159819949, 22276615092, 22392690639, 22508046623, 22622683076, 22736600031,
  22849797523, 22962275589, 23074034262, 23185073580, 23295393581, 23404994303, 23513875784, 23622038064, 23729481182, 23836205177,
  23942210089, 24047495959, 24152062826, 24255910730, 24359039710, 24461449806, 24563141057, 24664113501, 24764367176, 24863902119,
  24962718367, 25060815954, 25158194915, 25254855283, 25350797089, 25446020363, 25540525133, 25634311426, 25727379267, 25819728678,
  25911359679, 26002272288, 26092466519, 26181942386, 26270699897, 26358739058, 26446059872, 26532662337, 26618546449, 26703712199,
  26788159574, 26871888555, 26954899121, 27037191243, 27118764888, 27199620018, 27279756587, 27359174545, 27437873834, 27515854389,
  27593116138, 27669659000, 27745482888, 27820587705, 27894973344, 27968639689, 28041586614, 28113813982, 28185321644, 28256109438,
  28326177190, 28395524712, 28464151799, 28532058231, 28599243769, 28665708193, 28731451302, 28796472911, 28860772851, 28924350970,
  28987207131, 29049341218, 29110753126, 29171442764, 29231410056, 29290654940, 29349177367, 29406977302, 29464054723, 29520409620,
  29576041995, 29630951861, 29685139244, 29738604179, 29791346714, 29843366905, 29894664818, 29945240529, 29995094124, 30044225696,
  30092635347, 30140323187, 30187289333, 30233533910, 30279057050, 30323858891, 30367939578, 30411299262, 30453938098, 30495856247,
  30537053875, 30577531152, 30617288253, 30656325355, 30694642640, 30732240297, 30769118529, 30805277538, 30840717530, 30875438710,
  30909441284, 30942725458, 30975291439, 31007139431, 31038269644, 31068682286, 31098377563, 31127355678, 31155616832, 31183161223,
  31209989046, 31236100492, 31261495748, 31286174997, 31310138417, 31333386182, 31355918460, 31377735413, 31398837197, 31419223962,
  31438895854, 31457853013, 31476095569, 31493623645, 31510437354, 31526536800, 31541922079, 31556593275, 31570550463, 31583793706,
  31596323055, 31608138550, 31619240219, 31629628077, 31639302123, 31648262346, 31656508721, 31664041204, 31670859738, 31676964249,
  31682354644, 31687030816, 31690992636, 31694239960, 31696772621, 31698590433, 31699693189, 31700080660, 31699752595, 31698708718,
  31696948729, 31694472302, 31691279085, 31687368699, 31682740735, 31677394755, 31671330292, 31664546845, 31657043881, 31648820830,
  31639877085, 31630212003, 31619824898, 31608715044, 31596881670, 31584323958, 31571041043, 31557032008, 31542295882, 31526831637,
  31510638184, 31493714368, 31476058968, 31457670687, 31438548151, 31418689901, 31398094385, 31376759952, 31354684842, 31331867172,
  31308304926, 31283995934, 31258937852, 31233128126, 31206568878, 31179262276, 31151210368, 31122415041, 31092878227, 31062601821,
  31031588404, 30999839193, 30967356015, 30934140659, 30900194877, 30865520384, 30830118858, 30793991938, 30757141227, 30719568245,
  30681274519, 30642261540, 30602530761, 30562083596, 30520921421, 30479045528, 30436457218, 30393157753, 30349148358, 30304430217,
  30259004428, 30212872099, 30166034300, 30118492060, 30070246369, 30021298178, 29971648397, 29921297897, 29870247454, 29818497858,
  29766049858, 29712904161, 29659061433, 29604522298, 29549288013, 29493360351, 29436739676, 29379426424, 29321420871, 29262723250,
  29203333866, 29143252860, 29082480328, 29021017049, 28958863019, 28896018186, 28832482450, 28768255663, 28703337627, 28637728094,
  28571426898, 28504433688, 28436748060, 28368369558, 28299297811, 28229532252, 28159072259, 28087917298, 28016066631, 27943519903,
  27870276404, 27796335210, 27721695335, 27646355731, 27570315282, 27493572969, 27416127541, 27337977679, 27259121992, 27179559016,
  27099287387, 27018305487, 26936611622, 26854204015, 26771081072, 26687240985, 26602681458, 26517400525, 26431396031, 26344665552,
  26257206881, 26169017367, 26080094650, 25990435816, 25900038138, 25808898688, 25717014399, 25624382107, 25530998484, 25436860033,
  25341963138, 25246304028, 25149878774, 25052683295, 24954713291, 24855964466, 24756432130, 24656111385, 24554997111, 24453083957,
  24350366314, 24246838312, 24142493792, 24037326293, 23931329023, 23824494924, 23716816439, 23608285595, 23498893964, 23388632617,
  23277492073, 23165462244, 23052532362, 22938690928, 22823925525, 22708222747, 22591568043, 22473945517, 22355337682, 22235725097,
  22115085917, 21993395233, 21870623347, 21747375813, 21623660552, 21499464187, 21374767732, 21249579130, 21123895499, 20997807535,
  20871140937, 20743975991, 20616309686, 20488138969, 20359460744, 20230271874, 20100569176, 19970349424, 19839603444, 19708333823,
  19576537192, 19444210135, 19311349184, 19177950819, 19044005279, 18909515136, 18774476708, 18638886270, 18502740014, 18366027617,
  18228751640, 18090908118, 17952492995, 17813502163, 17673931447, 17533776604, 17393033317, 17251690272, 17109749943, 16967207791,
  16824059197, 16680299461, 16535923802, 16391015126, 16245641811, 16099622518, 15952966861, 15805654559, 15657680113, 15509053310,
  15359753062, 15209773576, 15059203968, 14907943045, 14755984628, 14603322439, 14449950042, 14295860881, 14141048278, 13985522531,
  13829259478, 13672251997, 13514492772, 13355992357, 13196725073, 13036683130, 12875877236, 12714280453, 12551941973, 12388814938,
  12224871093, 12060101432, 11894496677, 11728047332, 11560764507, 11392617291, 11223595402, 11053688300, 10882885104, 10711197126,
  10538590350, 10365052923, 10190572655, 10015171288, 9838819672, 9661452424, 9483110092, 9303766204, 9123383645, 8941988274,
  8759519931, 8576014040, 8391396206, 8205687629, 8018859518, 7830891051, 7641766317, 7451461043, 7259949752, 7067213546,
  6873228791, 6677970988, 6481416412, 6283532752, 6084315972, 5883710741, 5681685229, 5478205879, 5273236957, 5066740268,
  4858676033, 4649000696, 4437668832, 4224631102, 4009846060, 3793241842, 3574756649, 3354323454, 3131868734, 2907311800,
  2680564226, 2451527452, 2220095916, 1986138524, 1749514312, 1510061176, 1267589532, 1021876858, 772651494, 519581661,
  262246894, 0]

private def c169_out : List Nat :=
[0, 184348606, 368077642, 551187009, 733676609, 915546347, 1096796128, 1277425859, 1457435448, 1636824805,
  1815593840, 1993742467, 2171270599, 2348178150, 2524465037, 2700131177, 2875176489, 3049600892, 3223404307, 3396586655,
  3569147859, 3741087843, 3912406531, 4083103849, 4253179722, 4422634078, 4591466845, 4759677951, 4927267325, 5094234897,
  5260580598, 5426304358, 5591406108, 5755885780, 5919743306, 6082978619, 6245591651, 6407582334, 6568950601, 6729696385,
  6889819619, 7049320236, 7208198168, 7366453347, 7524085705, 7681095174, 7837481685, 7993245169, 8148385556, 8302902775,
  8456796755, 8610067424, 8762714708, 8914738534, 9066138826, 9216915507, 9367068499, 9516597723, 9665503099, 9813784543,
  9961441972, 10108475299, 10254884436, 10400669293, 10545829777, 10690365794, 10834277246, 10977564033, 11120226051, 11262263195,
  11403675356, 11544462421, 11684624274, 11824160795, 11963071860, 12101357341, 12239017106, 12376051018, 12512458935, 12648240710,
  12783396189, 12917925214, 13051827620, 13185103236, 13317751882, 13449773372, 13581167511, 13711934096, 13842072933, 13971583842,
  14100466656, 14228721218, 14356347382, 14483345010, 14609713974, 14735454156, 14860565447, 14985047746, 15108900962, 15232125013,
  15354719823, 15476685327, 15598021468, 15718728195, 15838805466, 15958253246, 16077071508, 16195260233, 16312819408, 16429749027,
  16546049091, 16661719607, 16776760592, 16891172067, 17004954060, 17118106604, 17230629740, 17342523512, 17453787972, 17564423175,
  17674429183, 17783806062, 17892553884, 18000672725, 18108162665, 18215023790, 18321256189, 18426859957, 18531835192, 18636181996,
  18739900475, 18842990738, 18945452897, 19047287072, 19148493382, 19249071950, 19349022901, 19448346363, 19547042467, 19645111347,
  19742553138, 19839367979, 19935556010, 20031117372, 20126052210, 20220360668, 20314042894, 20407099036, 20499529243, 20591333665,
  20682512454, 20773065762, 20862993741, 20952296545, 21040974326, 21129027238, 21216455435, 21303259069, 21389438294, 21474993263,
  21559924128, 21644231040, 21727914149, 21810973605, 21893409556, 21975222148, 22056411527, 22136977839, 22216921236, 22296241865,
  22374939871, 22453015398, 22530468585, 22607299569, 22683508483, 22759095458, 22834060623, 22908404103, 22982126020, 23055226491,
  23127705628, 23199563540, 23270800329, 23341416093, 23411410926, 23480784916, 23549538145, 23617670690, 23685182621, 23752074004,
  23818344897, 23883995352, 23949025417, 24013435132, 24077224531, 24140393640, 24202942476, 24264871050, 24326179364, 24386867411,
  24446935176, 24506382635, 24565209754, 24623416491, 24681002792, 24737968595, 24794313827, 24850038405, 24905142234, 24959625209,
  25013487211, 25066728111, 25119347767, 25171346023, 25222722711, 25273477649, 25323610641, 25373121476, 25422009929, 25470275758,
  25517918707, 25564938501, 25611334851, 25657107447, 25702255963, 25746780054, 25790679354, 25833953478, 25876602020, 25918624552,
  25960020624, 26000789761, 26040931464, 26080445208, 26119330442, 26157586587, 26195213034, 26232209143, 26268574244, 26304307632,
  26339408567, 26373876271, 26407709928, 26440908678, 26473471617, 26505397795, 26536686210, 26567335807, 26597345471, 26626714024,
  26655440218, 26683522729, 26710960147, 26737750966, 26763893572, 26789386216, 26814230439, 26838428126, 26861981314, 26884891468,
  26907160034, 26928788413, 26949778013, 26970130222, 26989846408, 27008927921, 27027376064, 27045192149, 27062377467, 27078933290,
  27094860871, 27110161416, 27124836086, 27138886075, 27152312614, 27165116804, 27177299698, 27188862442, 27199806134, 27210131880,
  27219840908, 27228934228, 27237412801, 27245277596, 27252529622, 27259169810, 27265199069, 27270618290, 27275428343, 27279630078,
  27283224355, 27286212015, 27288593847, 27290370620, 27291543114, 27292112087, 27292078342, 27291442596, 27290205449, 27288367547,
  27285929513, 27282892503, 27279256636, 27275022504, 27270190679, 27264761710, 27258736126, 27252114433, 27244897116, 27237084637,
  27228677402, 27219675830, 27210080317, 27199891236, 27189108938, 27177733752, 27165765945, 27153205799, 27140053572, 27126309499,
  27111973790, 27097046594, 27081528074, 27065418368, 27048717589, 27031425826, 27013543141, 26995069573, 26976005133, 26956349765,
  26936103430, 26915266060, 26893837562, 26871817814, 26849206667, 26826004465, 26802211952, 26777828796, 26752854723, 26727289342,
  26701132230, 26674383025, 26647041243, 26619106369, 26590578416, 26561456800, 26531740903, 26501430075, 26470523629, 26439020846,
  26406920970, 26374223311, 26340927039, 26307031289, 26272535155, 26237437801, 26201738243, 26165435457, 26128528487, 26091016226,
  26052897862, 26014172311, 25974838329, 25934894625, 25894339862, 25853172653, 25811391687, 25768995475, 25725982478, 25682351103,
  25638099703, 25593226705, 25547730347, 25501608805, 25454860194, 25407482769, 25359474623, 25310833473, 25261557289, 25211643897,
  25161090916, 25109896131, 25058056985, 25005571145, 24952435852, 24898648488, 24844206280, 24789106349, 24733345738, 24676921363,
  24619830008, 24562068364, 24503633002, 24444520367, 24384726785, 24324248412, 24263081402, 24201221605, 24138664707, 24075406220,
  24011441471, 23946765587, 23881373490, 23815259872, 23748419188, 23680845633, 23612533190, 23543475452, 23473665683, 23403096789,
  23331761282, 23259651240, 23186758262, 23113073413, 23038587182, 22963289337, 22887168869, 22810213870, 22732411374, 22653747168,
  22574205502, 22493768735, 22412416800, 22330125538, 22247444735, 22164434230, 22081121268, 21997411429, 21913302910, 21828789622,
  21743873991, 21658554157, 21572828239, 21486694337, 21400146144, 21313186111, 21225812278, 21138022662, 21049815262, 20961183533,
  20872120844, 20782634239, 20692730844, 20602390047, 20511604990, 20420392221, 20328744847, 20236665408, 20144175594, 20051239629,
  19957850369, 19864010305, 19769726866, 19674987846, 19579790815, 19484133304, 19388012836, 19291426892, 19194378025, 19096863687,
  18998876124, 18900412680, 18801475943, 18702063224, 18602182444, 18501820220, 18400957565, 18299602419, 18197751898, 18095496694,
  17992662504, 17889329611, 17785495001, 17681155617, 17576308362, 17470950094, 17365077628, 17258687734, 17151771235, 17044330714,
  16936362800, 16827864072, 16718831060, 16609260240, 16499141847, 16388478449, 16277266361, 16165501854, 16053181116, 15940293820,
  15826842522, 15712823253, 15598231954, 15483064512, 15367316747, 15250984412, 15134063186, 15016541749, 14898422570, 14779701106,
  14660372733, 14540432746, 14419876359, 14298786472, 14177231458, 14055029972, 13932191621, 13808696121, 13684537965, 13559726934,
  13434241934, 13308077165, 13181321737, 13053874451, 12925729119, 12796879458, 12667319023, 12537041251, 12406039456, 12274323929,
  12141870498, 12008672034, 11874721212, 11740028578, 11604568442, 11468333005, 11331332966, 11193541377, 11055007420, 10915684226,
  10775543528, 10634576310, 10492773282, 10350124936, 10206642369, 10062294656, 9917071503, 9770962356, 9623956319, 9476064689,
  9327253436, 9177510688, 9026824240, 8875215816, 8722656247, 8569080132, 8414527999, 8258973354, 8102379062, 7944770958,
  7786088859, 7626368164, 7465534451, 7303608894, 7140562672, 6976374932, 6811029732, 6644502764, 6476768515, 6307808049,
  6137597691, 5966112898, 5793329900, 5619216336, 5443768117, 5266929855, 5088669660, 4908953908, 4727746793, 4545010043,
  4360703793, 4174784395, 3987206321, 3797920119, 3606884217, 3414026612, 3219285346, 3022593212, 2823876484, 2623054236,
  2420037767, 2214728191, 2007019556, 1796780291, 1583868833, 1368122312, 1149350120, 927328303, 701783053, 472379009,
  238688543, 0]

private def c170_out : List Nat :=
[0, 179479252, 358355223, 536627897, 714297257, 891363288, 1067825974, 1243685302, 1418941257, 1593593827,
  1767642999, 1941088761, 2113931102, 2286170010, 2457805475, 2628837487, 2799266036, 2969091112, 3138312706, 3306930809,
  3474945412, 3642356506, 3809164082, 3975368133, 4140968649, 4305965622, 4470359044, 4634148905, 4797335197, 4959917911,
  5121897038, 5283272568, 5444044491, 5604212796, 5763777473, 5922738510, 6081095895, 6238849615, 6395999657, 6552546007,
  6708488650, 6863827569, 7018562748, 7172694169, 7326221812, 7479145657, 7631465682, 7783181864, 7934294179, 8084802600,
  8234707100, 8384007649, 8532704217, 8680796769, 8828285271, 8975169686, 9121449973, 9267126092, 9412197997, 9556665642,
  9700528978, 9843787952, 9986442509, 10128492590, 10269938134, 10410779076, 10551015347, 10690646875, 10829673585, 10968095395,
  11105912222, 11243123977, 11379730566, 11515731890, 11651127846, 11785918325, 11920103212, 12053682387, 12186655722, 12319023083,
  12450784330, 12581939313, 12712487877, 12842429855, 12971765073, 13100493366, 13228614579, 13356128567, 13483035198, 13609334349,
  13735025905, 13860109760, 13984585816, 14108453984, 14231714182, 14354366337, 14476410382, 14597846259, 14718673917, 14838893312,
  14958504407, 15077507172, 15195901583, 15313687624, 15430865285, 15547434561, 15663395455, 15778747974, 15893492133, 16007627951,
  16121155455, 16234074676, 16346385651, 16458088422, 16569183036, 16679669544, 16789548003, 16898818474, 17007481022, 17115535715,
  17222982628, 17329821837, 17436053424, 17541677474, 17646694076, 17751103321, 17854905305, 17958100127, 18060687888, 18162668693,
  18264042648, 18364809867, 18464970461, 18564524545, 18663472237, 18761813655, 18859548920, 18956678156, 19053201487, 19149119040,
  19244430942, 19339137322, 19433238310, 19526734037, 19619624636, 19711910239, 19803590980, 19894666992, 19985138410, 20075005368,
  20164268000, 20252926441, 20340980824, 20428431284, 20515277953, 20601520965, 20687160451, 20772196542, 20856629368, 20940459058,
  21023685739, 21106309537, 21188330576, 21269748978, 21350564864, 21430778355, 21510389576, 21589398649, 21667805692, 21745610822,
  21822814151, 21899415789, 21975415841, 22050814408, 22125611591, 22199807487, 22273402188, 22346395781, 22418788348, 22490579967,
  22561770711, 22632360647, 22702349837, 22771738337, 22840526198, 22908713464, 22976300175, 23043286362, 23109672051, 23175457262,
  23240642009, 23305226299, 23369210132, 23432593499, 23495376385, 23557558765, 23619140607, 23680121870, 23740502504, 23800282450,
  23859461639, 23918039993, 23976017423, 24033393832, 24090169110, 24146343139, 24201915788, 24256886916, 24311256368, 24365023978,
  24418189568, 24470752946, 24522713907, 24574072233, 24624827691, 24674980034, 24724528999, 24773474308, 24821815668, 24869552769,
  24916685283, 24963212865, 25009135151, 25054451759, 25099162287, 25143266313, 25186763395, 25229653068, 25271934846, 25313608217,
  25354672647, 25395127575, 25434972413, 25474206546, 25512829329, 25550840088, 25588238117, 25625022676, 25661192990, 25696748247,
  25731687596, 25766010143, 25799714952, 25832801038, 25865267368, 25897112853, 25928336347, 25958936641, 25988912456, 26018262438,
  26046985149, 26075079054, 26102542512, 26129373749, 26155574203, 26181145292, 26206088780, 26230406579, 26254100035, 26277170475,
  26299619183, 26321447450, 26342656548, 26363247730, 26383222231, 26402581242, 26421325960, 26439457565, 26456977218, 26473886061,
  26490185190, 26505875658, 26520958551, 26535434991, 26549305973, 26562572445, 26575235447, 26587295972, 26598755022, 26609613722,
  26619872979, 26629533652, 26638596611, 26647062764, 26654932941, 26662207954, 26668888596, 26674975639, 26680469837, 26685371954,
  26689682735, 26693402875, 26696533048, 26699073941, 26701026221, 26702390597, 26703167695, 26703358025, 26702962143, 26701980582,
  26700414408, 26698263653, 26695528823, 26692210402, 26688308854, 26683824621, 26678758125, 26673109766, 26666879924, 26660068921,
  26652677093, 26644704755, 26636152199, 26627019695, 26617307491, 26607015776, 26596144753, 26584694602, 26572665481, 26560057523,
  26546870800, 26533105399, 26518761383, 26503838791, 26488337637, 26472257910, 26455599576, 26438362574, 26420546777, 26402152074,
  26383178327, 26363625372, 26343493019, 26322781050, 26301489737, 26279619751, 26257170693, 26234142224, 26210533886, 26186345192,
  26161575715, 26136224908, 26110292191, 26083777513, 26056680228, 26028999656, 26000735085, 25971885770, 25942450931, 25912429753,
  25881821486, 25850625244, 25818840102, 25786465099, 25753499342, 25719941790, 25685791364, 25651047054, 25615707697, 25579772427,
  25543240106, 25506109438, 25468379081, 25430047645, 25391113694, 25351575865, 25311432621, 25270682373, 25229323481, 25187354248,
  25144773056, 25101578095, 25057767496, 25013339329, 24968291804, 24922622969, 24876330499, 24829412321, 24781866219, 24733689770,
  24684880719, 24635436470, 24585354650, 24534632462, 24483267250, 24431256204, 24378596409, 24325284872, 24271318476, 24216693971,
  24161408015, 24105457147, 24048837781, 23991546214, 23933578572, 23874930981, 23815599265, 23755579083, 23694865923, 23633455089,
  23571341687, 23508520617, 23444986553, 23380733932, 23315756933, 23250049525, 23183605288, 23116417476, 23048478988, 22979782330,
  22910319576, 22840082326, 22769061646, 22697248033, 22624631265, 22551200348, 22476943394, 22401847464, 22325898378, 22249080428,
  22171376027, 22092765174, 22013223801, 21933294627, 21852975912, 21772327495, 21691376622, 21610028872, 21528282442, 21446131243,
  21363577700, 21280619954, 21197256125, 21113484312, 21029298208, 20944700264, 20859688519, 20774260992, 20688415681, 20602146040,
  20515445440, 20428320923, 20340779616, 20252800908, 20164377940, 20075527259, 19986241974, 19896524624, 19806396899, 19715823022,
  19624795850, 19533317875, 19441396524, 19349019592, 19256184650, 19162889228, 19069130849, 18974906993, 18880220215, 18785067966,
  18689442492, 18593341137, 18496766488, 18399715858, 18302197166, 18204197031, 18105696465, 18006703408, 17907214975, 17807321860,
  17706849759, 17605878955, 17504406434, 17402429139, 17299943972, 17196947793, 17093437416, 16989409611, 16884855201, 16779776769,
  16674170944, 16568034305, 16461363382, 16354154651, 16246398347, 16138097038, 16029247039, 15919844621, 15809885971, 15699360764,
  15588271555, 15476614375, 15364385165, 15251579812, 15138194136, 15024223889, 14909664751, 14794505403, 14678748313, 14562388938,
  14445422654, 14327844756, 14209650457, 14090922659, 13971729733, 13851890336, 13731414074, 13610280663, 13488484596, 13366035654,
  13242912743, 13119110063, 12994716724, 12869631526, 12743848283, 12617360710, 12490162363, 12362246679, 12233606973, 12104253534,
  11974162192, 11843325817, 11711737084, 11579406538, 11446308491, 11312435143, 11177797193, 11042367693, 10906195825, 10769234720,
  10631456111, 10492850982, 10353410043, 10213123785, 10072003306, 9930017682, 9787156618, 9643409559, 9498765611, 9353236070,
  9206786906, 9059406247, 8911081888, 8761835552, 8611638072, 8460424046, 8308234002, 8155041446, 8000809242, 7845563227,
  7689243217, 7531884611, 7373412987, 7213849519, 7053165386, 6891339735, 6728356624, 6564191745, 6398819584, 6232221207,
  6064372938, 5895250234, 5724829324, 5553077849, 5379991719, 5205515546, 5029617440, 4852263777, 4673418751, 4493044090,
  4311099929, 4127542620, 3942326634, 3755402521, 3566728708, 3376233191, 3183854014, 2989523969, 2793169330, 2594709171,
  2394054791, 2191107304, 1985760758, 1777883581, 1567334212, 1353949780, 1137539677, 917879949, 694696787, 467654832,
  236326454, 0]

private def c171_out : List Nat :=
[0, 177975669, 355353388, 532133157, 708314977, 883898849, 1058884775, 1233272757, 1407062798, 1580254901,
  1752849069, 1924845306, 2096243616, 2267044002, 2437246469, 2606851022, 2775857665, 2944266403, 3112077240, 3279290181,
  3445905231, 3611922394, 3777341675, 3942163079, 4106386609, 4270012269, 4433040063, 4595469995, 4757302066, 4918536280,
  5079172638, 5239211141, 5398651790, 5557494586, 5715739527, 5873386612, 6030435838, 6186887202, 6342740700, 6497996326,
  6652654074, 6806713936, 6960175903, 7113039965, 7265306110, 7416974324, 7568044593, 7718516901, 7868391229, 8017667557,
  8166345863, 8314426123, 8461908311, 8608792398, 8755078354, 8900766145, 9045855736, 9190347088, 9334240160, 9477534908,
  9620231285, 9762329240, 9903828720, 10044729667, 10185032021, 10324735717, 10463840686, 10602346856, 10740254150, 10877562486,
  11014271777, 11150381932, 11285892855, 11420804443, 11555116589, 11688829178, 11821942090, 11954455198, 12086368368, 12217681458,
  12348394317, 12478506787, 12608018699, 12736929894, 12865240222, 12992949545, 13120057735, 13246564673, 13372470250, 13497774362,
  13622476916, 13746577825, 13870077010, 13992974400, 14115269931, 14236963546, 14358055196, 14478544838, 14598432436, 14717717960,
  14836401388, 14954482702, 15071961892, 15188838954, 15305113888, 15420786702, 15535857407, 15650326022, 15764192572, 15877457086,
  15990119598, 16102180147, 16213638778, 16324495538, 16434750481, 16544403664, 16653455148, 16761904998, 16869753283, 16977000076,
  17083645454, 17189689497, 17295132287, 17399973912, 17504214462, 17607854029, 17710892710, 17813330603, 17915167808, 18016404431,
  18117040578, 18217076357, 18316511878, 18415347253, 18513582596, 18611218023, 18708253650, 18804689597, 18900525983, 18995762928,
  19090400555, 19184438987, 19277878347, 19370718760, 19462960350, 19554603243, 19645647563, 19736093436, 19825940988, 19915190343,
  20003841626, 20091894961, 20179350472, 20266208283, 20352468515, 20438131289, 20523196726, 20607664944, 20691536060, 20774810190,
  20857487448, 20939567946, 21021051794, 21101939103, 21182229987, 21261924558, 21341022924, 21419525190, 21497431458, 21574741826,
  21651456389, 21727575237, 21803098461, 21878026146, 21952358372, 22026095217, 22099236751, 22171783041, 22243734149, 22315090131,
  22385851038, 22456016915, 22525587801, 22594563731, 22662944732, 22730730825, 22797922025, 22864518340, 22930519773, 22995926321,
  23060737972, 23124954707, 23188576499, 23251603313, 23314035106, 23375871826, 23437113412, 23497759794, 23557810893, 23617266620,
  23676126876, 23734391553, 23792060530, 23849133679, 23905610860, 23961491919, 24016776693, 24071465006, 24125556669, 24179051481,
  24231949227, 24284249679, 24335952595, 24387057718, 24437564776, 24487473482, 24536783534, 24585494612, 24633606380, 24681118484,
  24728030552, 24774342194, 24820052999, 24865162538, 24909670360, 24953575994, 24996878945, 25039578695, 25081674702, 25123166399,
  25164053191, 25204334457, 25244009547, 25283077781, 25321538447, 25359390801, 25396634063, 25433267416, 25469290005, 25504700934,
  25539499263, 25573684005, 25607254124, 25640208530, 25672546076, 25704265553, 25735365682, 25765845111, 25795702403, 25824936028,
  25853544347, 25881525593, 25908881175, 25935612484, 25961720893, 25987208116, 26012076017, 26036325897, 26059959039, 26082976682,
  26105380073, 26127170440, 26148348994, 26168916926, 26188875384, 26208225525, 26226968485, 26245105385, 26262637325, 26279565361,
  26295890505, 26311613803, 26326736338, 26341259065, 26355182893, 26368508824, 26381237813, 26393370823, 26404908941, 26415853036,
  26426203931, 26435962458, 26445129489, 26453705819, 26461692224, 26469089461, 26475898268, 26482119364, 26487753478, 26492801322,
  26497263556, 26501140822, 26504433773, 26507143043, 26509269308, 26510813161, 26511775082, 26512155595, 26511955202, 26511174934,
  26509814796, 26507875262, 26505356787, 26502259805, 26498584729, 26494331951, 26489501842, 26484094753, 26478110978, 26471550825,
  26464414581, 26456702511, 26448414857, 26439551841, 26430113624, 26420100384, 26409512274, 26398349426, 26386611948, 26374299887,
  26361413305, 26347952241, 26333916708, 26319306697, 26304122174, 26288363080, 26272029331, 26255120778, 26237637286, 26219578696,
  26200944822, 26181735451, 26161950344, 26141589748, 26120654308, 26099143606, 26077057281, 26054394856, 26031155826, 26007339744,
  25982946043, 25957974127, 25932423922, 25906294764, 25879585957, 25852296772, 25824426446, 25795974182, 25766939150, 25737320584,
  25707117581, 25676329202, 25644954470, 25612992477, 25580442168, 25547302450, 25513572298, 25479250536, 25444336283, 25408828388,
  25372725542, 25336026390, 25298729532, 25260833520, 25222336980, 25183238364, 25143536073, 25103228456, 25062313808, 25020790500,
  24978656714, 24935910573, 24892550138, 24848573611, 24803979032, 24758764070, 24712926646, 24666464538, 24619375318, 24571656726,
  24523306161, 24474321245, 24424699179, 24374437304, 24323532808, 24271982774, 24219784208, 24166933991, 24113428874, 24059265516,
  24004440457, 23948950114, 23892790786, 23835958604, 23778449697, 23720259894, 23661384862, 23601820096, 23541560907, 23480602412,
  23418939522, 23356566922, 23293479063, 23229670138, 23165134133, 23099864645, 23033854949, 22967097965, 22899586223, 22831311824,
  22762266396, 22692441039, 22621826283, 22550411946, 22478187077, 22405139837, 22331257341, 22256525470, 22180928585, 22104449180,
  22027067349, 21948759140, 21870064862, 21790982783, 21711511163, 21631709841, 21551606062, 21471105406, 21390206070, 21308901965,
  21227195517, 21145084866, 21062568131, 20979643413, 20896304403, 20812553553, 20728388903, 20643808470, 20558810253, 20473387707,
  20387534201, 20301256779, 20214562567, 20127430953, 20039855079, 19951851493, 19863413302, 19774543046, 19685262415, 19595535633,
  19505355556, 19414724675, 19323650419, 19232120582, 19140132734, 19047684406, 18954773122, 18861396361, 18767556677, 18673251522,
  18578473142, 18483218881, 18387491327, 18291287791, 18194616194, 18097463153, 17999809682, 17901663719, 17803022381, 17703976360,
  17604351353, 17504227643, 17403602216, 17302472015, 17200833943, 17098684858, 16996021575, 16892840865, 16789133549, 16684902211,
  16580143480, 16474853936, 16369030107, 16262668470, 16155759260, 16048305045, 15940302140, 15831746816, 15722635261, 15612957148,
  15502715033, 15391904947, 15280522831, 15168564572, 15056025990, 14942902838, 14829190795, 14714878541, 14599968545, 14484456264,
  14368337074, 14251606270, 14134259066, 14016378362, 13898032531, 13779040228, 13659411060, 13539124743, 13418175770, 13296573922,
  13174298105, 13051342519, 12927796274, 12803558171, 12678622022, 12552981544, 12426630292, 12299561703, 12171769091, 12043262747,
  11914018499, 11784029218, 11653287579, 11521804128, 11389553175, 11256526922, 11122736066, 10988153660, 10852828887, 10716714876,
  10579783362, 10442025327, 10303431482, 10163992319, 10023718935, 9882580405, 9740566435, 9597666471, 9453869617, 9309187170,
  9163585100, 9017051535, 8869574270, 8721175029, 8571824643, 8421457711, 8270114761, 8117769299, 7964384190, 7809985270,
  7654512354, 7498000842, 7340376312, 7181659938, 7021822899, 6860844342, 6698708325, 6535390540, 6370865474, 6205114191,
  6038113016, 5869837406, 5700263591, 5529359210, 5357120174, 5183491095, 5008440083, 4831933514, 4653935582, 4474408015,
  4293310948, 4110600733, 3926231842, 3740154823, 3552328104, 3362679682, 3171147599, 2977664649, 2782157104, 2584544040,
  2384736754, 2182636361, 1978136909, 1771106827, 1561404552, 1348867214, 1133304205, 914491571, 692155504, 465960643,
  235479360, 0]

private def c172_m0 : List Nat :=
[0, 176019305, 351447079, 526283347, 700528135, 874181467, 1047243368, 1219713864, 1391592980, 1562880741,
  1733577173, 1903682301, 2073196150, 2242118746, 2410450114, 2578190278, 2745339263, 2911897094, 3077863795, 3243239389,
  3408023900, 3572217351, 3735819764, 3898831161, 4061251563, 4223080991, 4384319465, 4544967004, 4705023627, 4864489351,
  5023364193, 5181648169, 5339341294, 5496443581, 5652955042, 5808875689, 5964205531, 6118944577, 6273092835, 6426650310,
  6579617006, 6731992925, 6883778068, 7034972434, 7185576020, 7335588821, 7485010830, 7633842037, 7782082431, 7929731998,
  8076790721, 8223258582, 8369135559, 8514421628, 8659116761, 8803220928, 8946734095, 9089656225, 9231987278, 9373727211,
  9514875975, 9655433519, 9795399788, 9934774721, 10073558255, 10211750320, 10349350843, 10486359745, 10622776942, 10758602344,
  10893835856, 11028477376, 11162526796, 11295984001, 11428848869, 11561121270, 11692801066, 11823888111, 11954382249, 12084283333,
  12213591224, 12342305792, 12470426916, 12597954485, 12724888399, 12851228565, 12976974899, 13102127323, 13226685768, 13350650172,
  13474020478, 13596796638, 13718978611, 13840566360, 13961559858, 14081959081, 14201764014, 14320974646, 14439590973, 14557612995,
  14675040720, 14791874161, 14908113334, 15023758263, 15138808975, 15253265504, 15367127888, 15480396171, 15593070400, 15705150627,
  15816636909, 15927529306, 16037827883, 16147532708, 16256643852, 16365161391, 16473085404, 16580415973, 16687153183, 16793297123,
  16898847884, 17003805560, 17108170248, 17211942049, 17315121064, 17417707398, 17519701157, 17621102453, 17721911396, 17822128098,
  17921752674, 18020785239, 18119225911, 18217074809, 18314332052, 18410997762, 18507072060, 18602555069, 18697446913, 18791747716,
  18885457602, 18978576696, 19071105123, 19163043008, 19254390476, 19345147652, 19435314661, 19524891626, 19613878670, 19702275917,
  19790083488, 19877301504, 19963930084, 20049969347, 20135419411, 20220280391, 20304552400, 20388235551, 20471329954, 20553835717,
  20635752945, 20717081746, 20797822229, 20877974500, 20957538662, 21036514815, 21114903055, 21192703476, 21269916166, 21346541209,
  21422578690, 21498028687, 21572891275, 21647166523, 21720854497, 21793955255, 21866468852, 21938395338, 22009734756, 22080487143,
  22150652532, 22220230948, 22289222412, 22357626936, 22425444528, 22492675187, 22559318908, 22625375680, 22690845482, 22755728287,
  22820024060, 22883732756, 22946854324, 23009388703, 23071335823, 23132695606, 23193467962, 23253652795, 23313249997, 23372259449,
  23430681024, 23488514582, 23545759975, 23602417040, 23658485605, 23713965484, 23768856480, 23823158382, 23876870965, 23929993993,
  23982527214, 24034470363, 24085823158, 24136585304, 24186756489, 24236336385, 24285324647, 24333720912, 24381524799, 24428735909,
  24475353824, 24521378105, 24566808294, 24611643910, 24655884451, 24699529392, 24742578182, 24785030246, 24826884983, 24868141764,
  24908799932, 24948858800, 24988317650, 25027175730, 25065432255, 25103086403, 25140137313, 25176584084, 25212425770, 25247661381,
  25282289877, 25316310165, 25349721094, 25382521453, 25414709962, 25446285267, 25477245931, 25507590425, 25537317113, 25566424230,
  25594913143, 25622785202, 25650041739, 25676684067, 25702713841, 25728132864, 25752942379, 25777143611, 25800737744, 25823725969,
  25846109458, 25867889366, 25889066830, 25909642945, 25929618811, 25948995513, 25967774118, 25985955673, 26003541183, 26020531607,
  26036927941, 26052731215, 26067942335, 26082562160, 26096591641, 26110031684, 26122883204, 26135147237, 26146824604, 26157916080,
  26168422452, 26178344543, 26187683101, 26196438856, 26204612519, 26212204783, 26219216322, 26225647821, 26231499946, 26236773314,
  26241468523, 26245586183, 26249126884, 26252091259, 26254479861, 26256293127, 26257531538, 26258195557, 26258286171, 26257803347,
  26256747520, 26255119104, 26252918493, 26250146061, 26246802162, 26242887129, 26238401274, 26233344854, 26227718140, 26221521381,
  26214754805, 26207418619, 26199513008, 26191038099, 26181994033, 26172380929, 26162198883, 26151447970, 26140128203, 26128239610,
  26115782196, 26102755943, 26089160808, 26074996724, 26060263601, 26044961323, 26029089710, 26012648596, 25995637791, 25978057079,
  25959906217, 25941184936, 25921893451, 25902032373, 25881601255, 25860599708, 25839027228, 25816883282, 25794167396, 25770878977,
  25747017402, 25722582569, 25697573789, 25671990340, 25645831468, 25619096386, 25591784274, 25563894277, 25535425606, 25506377334,
  25476748500, 25446538105, 25415745217, 25384368761, 25352407622, 25319860754, 25286726960, 25253005336, 25218694712, 25183793759,
  25148301104, 25112215327, 25075534962, 25038258617, 25000384726, 24961911673, 24922837791, 24883161359, 24842880731, 24801994073,
  24760499493, 24718395039, 24675678896, 24632349090, 24588403279, 24543839371, 24498655130, 24452848118, 24406416062, 24359356351,
  24311666597, 24263343991, 24214385865, 24164789398, 24114551665, 24063669665, 24012140273, 23959960233, 23907126199, 23853634707,
  23799482169, 23744664882, 23689178974, 23633020573, 23576185507, 23518669443, 23460467878, 23401576126, 23341989307, 23281702337,
  23220709908, 23159006479, 23096586251, 23033443220, 22969570997, 22904962869, 22839611773, 22773510258, 22706650445, 22639023985,
  22570622004, 22501435063, 22431453013, 22360664940, 22289059047, 22216622498, 22143341230, 22069199668, 21994180379, 21918263546,
  21841425328, 21764202745, 21686594092, 21608597639, 21530211645, 21451495948, 21372477795, 21293062765, 21213249055, 21133030576,
  21052409753, 20971384727, 20889953618, 20808114525, 20725861141, 20643195917, 20560116893, 20476622086, 20392709495, 20308372575,
  20223604695, 20138412899, 20052804313, 19966758325, 19880268077, 19793350117, 19705997552, 19618212922, 19530017917, 19441376761,
  19352282310, 19262737055, 19172748425, 19082304214, 18991401992, 18900039290, 18808213631, 18715922496, 18623168438, 18529948909,
  18436256155, 18342087520, 18247445592, 18152327682, 18056741710, 17960674295, 17864106449, 17767046112, 17669490400, 17571530005,
  17472990624, 17373952540, 17274412739, 17174368164, 17073815718, 16972752259, 16871174602, 16769079517, 16666457827, 16563312115,
  16459639010, 16355435091, 16250696888, 16145420877, 16039597293, 15933228704, 15826311425, 15718841727, 15610815798, 15502223311,
  15393066822, 15283342362, 15173045872, 15062173239, 14950720283, 14838682757, 14726056339, 14612829711, 14499005341, 14384578686,
  14269545122, 14153899944, 14037638366, 13920843288, 13803583082, 13685676405, 13567132863, 13447932172, 13328068825, 13207552603,
  13086362412, 12964492452, 12842031833, 12718879356, 12595028833, 12470473980, 12345208354, 12219225390, 12092518404, 11965097685,
  11836939063, 11708035408, 11578379395, 11447981570, 11316816243, 11184875615, 11052170385, 10918673605, 10784434457, 10649406072,
  10513560183, 10376887774, 10239379555, 10101026017, 9961838259, 9821785355, 9680857011, 9539042672, 9396331444, 9252734623,
  9108218179, 8962770240, 8816378601, 8669064986, 8520800226, 8371518920, 8221261596, 8070001760, 7917702277, 7764388982,
  7610001692, 7454575806, 7298036902, 7140406154, 6981654741, 6821761810, 6660711419, 6498479260, 6335039820, 6170374163,
  6004458614, 5837268630, 5668780440, 5498961685, 5327808275, 5155264822, 4981299436, 4805878493, 4628966187, 4450524246,
  4270512805, 4088888216, 3905604951, 3720613558, 3533872465, 3345309669, 3154863212, 2962465887, 2768043968, 2571516529,
  2372794869, 2171780102, 1968366276, 1762421819, 1553805170, 1342353458, 1127876075, 910149067, 688898626, 463789391,
  234393734, 0]

private def c172_out : List Nat :=
[0, 176014088, 351436663, 526267750, 700507374, 874155560, 1047212334, 1219677721, 1391551746, 1562834434,
  1733525812, 1903625904, 2073134737, 2242052335, 2410378723, 2578113927, 2745257971, 2911810880, 3077772678, 3243143388,
  3407923034, 3572111640, 3735709227, 3898715818, 4061131434, 4222956096, 4384189824, 4544832637, 4704884554, 4864345592,
  5023215768, 5181495098, 5339183597, 5496281278, 5652788154, 5808704236, 5964029534, 6118764057, 6272907812, 6426460805,
  6579423040, 6731794519, 6883575243, 7034765211, 7185364420, 7335372865, 7484790539, 7633617433, 7781853535, 7929498832,
  8076553307, 8223016941, 8368889712, 8514171597, 8658862567, 8802962593, 8946471641, 9089389674, 9231716652, 9373452532,
  9514597265, 9655150801, 9795113083, 9934484052, 10073263644, 10211451789, 10349048415, 10486053442, 10622466786, 10758288358,
  10893518062, 11028155797, 11162201454, 11295654919, 11428516070, 11560784777, 11692460902, 11823544299, 11954034811, 12083932292,
  12213236603, 12341947615, 12470065205, 12597589263, 12724519689, 12850856391, 12976599284, 13101748290, 13226303340, 13350264372,
  13473631330, 13596404165, 13718582836, 13840167307, 13961157549, 14081553541, 14201355265, 14320562712, 14439175877, 14557194761,
  14674619372, 14791449722, 14907685828, 15023327713, 15138375405, 15252828937, 15366688347, 15479953680, 15592624983, 15704702308,
  15816185711, 15927075253, 16037370998, 16147073014, 16256181374, 16364696152, 16472617427, 16579945282, 16686679802, 16792821075,
  16898369192, 17003324248, 17107686340, 17211455568, 17314632034, 17417215843, 17519207100, 17620605917, 17721412405, 17821626676,
  17921248844, 18020279025, 18118717337, 18216563898, 18313818828, 18410482248, 18506554279, 18602035045, 18696924669, 18791223275,
  18884930988, 18978047932, 19070574233, 19162510015, 19253855404, 19344610524, 19434775500, 19524350455, 19613335513, 19701730797,
  19789536428, 19876752527, 19963379214, 20049416607, 20134864824, 20219723979, 20303994187, 20387675560, 20470768208, 20553272239,
  20635187758, 20716514873, 20797253692, 20877404322, 20956966867, 21035941426, 21114328095, 21192126967, 21269338130, 21345961670,
  21421997670, 21497446209, 21572307361, 21646581196, 21720267779, 21793367169, 21865879421, 21937804584, 22009142701, 22079893810,
  22150057943, 22219635126, 22288625378, 22357028713, 22424845138, 22492074653, 22558717252, 22624772923, 22690241647, 22755123396,
  22819418134, 22883125818, 22946246395, 23008779805, 23070725978, 23132084835, 23192856288, 23253040239, 23312636581, 23371645195,
  23430065953, 23487898716, 23545143335, 23601799648, 23657867482, 23713346652, 23768236960, 23822538195, 23876250133, 23929372537,
  23981905155, 24033847722, 24085199957, 24135961563, 24186132229, 24235711627, 24284699411, 24333095219, 24380898671, 24428109367,
  24474726888, 24520750796, 24566180632, 24611015916, 24655256146, 24698900796, 24741949316, 24784401130, 24826255637, 24867512209,
  24908170188, 24948228887, 24987687588, 25026545540, 25064801957, 25102456017, 25139506859, 25175953581, 25211795239, 25247030841,
  25281659348, 25315679666, 25349090645, 25381891073, 25414079671, 25445655085, 25476615878, 25506960520, 25536687375, 25565794678,
  25594283797, 25622156081, 25649412862, 25676055453, 25702085509, 25727504832, 25752314666, 25776516236, 25800110725, 25823099324,
  25845483205, 25867263523, 25888441415, 25909017975, 25928994305, 25948371489, 25967150592, 25985332663, 26002918706, 26019909681,
  26036306583, 26052110442, 26067322164, 26081942608, 26095972725, 26109413420, 26122265609, 26134530327, 26146208395, 26157300589,
  26167807694, 26177730534, 26187069858, 26195826395, 26204000856, 26211593933, 26218606301, 26225038644, 26230891628, 26236165871,
  26240861970, 26244980535, 26248522156, 26251487467, 26253877019, 26255691250, 26256930641, 26257595655, 26257687278, 26257205477,
  26256150687, 26254523323, 26252323778, 26249552427, 26246209623, 26242295698, 26237810965, 26232755681, 26227130117, 26220934522,
  26214169123, 26206834128, 26198929721, 26190456029, 26181413193, 26171801332, 26161620543, 26150870900, 26139552415, 26127665117,
  26115209011, 26102184079, 26088590277, 26074427539, 26059695775, 26044394868, 26028524638, 26012084920, 25995075523, 25977496231,
  25959346801, 25940626964, 25921336935, 25901477325, 25881047686, 25860047630, 25838476653, 25816334221, 25793619861, 25770332980,
  25746472954, 25722039681, 25697032472, 25671450605, 25645293327, 25618559850, 25591249354, 25563360984, 25534893950, 25505847326,
  25476220151, 25446011426, 25415220218, 25383845453, 25351886015, 25319340858, 25286208786, 25252488895, 25218180014, 25183280814,
  25147789922, 25111705918, 25075027337, 25037752785, 24999880697, 24961409457, 24922337398, 24882662798, 24842384012, 24801499206,
  24760006487, 24717903903, 24675189640, 24631861724, 24587917812, 24543355812, 24498173488, 24452368403, 24405938282, 24358880516,
  24311192716, 24262872073, 24213915919, 24164321433, 24114085689, 24063205687, 24011678301, 23959500276, 23906668266, 23853178806,
  23799028309, 23744213071, 23688729221, 23632572886, 23575739894, 23518225913, 23460026439, 23401136786, 23341552075, 23281267221,
  23220276916, 23158575618, 23096157530, 23033016646, 22969146578, 22904540613, 22839191688, 22773092351, 22706234724, 22638610458,
  22570210678, 22501025946, 22431046112, 22360260262, 22288656600, 22216222290, 22142943267, 22068803958, 21993786929, 21917872363,
  21841036419, 21763816110, 21686209732, 21608215553, 21529831833, 21451118411, 21372102533, 21292689777, 21212878341, 21132662137,
  21052043589, 20971020838, 20889592003, 20807755185, 20725504075, 20642841125, 20559764375, 20476271842, 20392361525, 20308026879,
  20223261274, 20138071752, 20052465440, 19966421727, 19879933754, 19793018068, 19705667778, 19617885422, 19529692691, 19441053809,
  19351961632, 19262418652, 19172432296, 19081990359, 18991090411, 18899729984, 18807906600, 18715617739, 18622865955, 18529648700,
  18435958220, 18341791859, 18247152205, 18152036569, 18056452872, 17960387731, 17863822160, 17766764097, 17669210659, 17571252538,
  17472715431, 17373679622, 17274142095, 17174099795, 17073549623, 16972488438, 16870913055, 16768820245, 16666200829, 16563057392,
  16459386561, 16355184917, 16250448988, 16145175252, 16039353942, 15932987627, 15826072622, 15718605198, 15610581543, 15501991330,
  15392837115, 15283114930, 15172820714, 15061950355, 14950499674, 14838464422, 14725840279, 14612615925, 14498793830, 14384369450,
  14269338161, 14153695258, 14037435954, 13920643150, 13803385219, 13685480816, 13566939549, 13447741132, 13327880059, 13207366111,
  13086178194, 12964310508, 12841852163, 12718701960, 12594853711, 12470301133, 12345037781, 12219057092, 12092352380, 11964933936,
  11836777588, 11707876207, 11578222468, 11447826917, 11316663865, 11184725512, 11052022556, 10918528050, 10784291177, 10649265066,
  10513421452, 10376751317, 10239245372, 10100894109, 9961708625, 9821657996, 9680731927, 9538919863, 9396210909, 9252616362,
  9108102192, 8962656527, 8816267162, 8668955821, 8520693335, 8371414303, 8221159253, 8069901692, 7917604483, 7764293463,
  7609908447, 7454484835, 7297948206, 7140319732, 6981570594, 6821679937, 6660631820, 6498401935, 6334964769, 6170301386,
  6004388111, 5837200401, 5668714486, 5498898005, 5327746869, 5155205690, 4981242579, 4805823910, 4628913879, 4450474212,
  4270465045, 4088842730, 3905561739, 3720572620, 3533833802, 3345273280, 3154829097, 2962434047, 2768014403, 2571489239,
  2372769854, 2171757361, 1968345809, 1762403627, 1553789252, 1342339814, 1127864705, 910139971, 688891804, 463784843,
  234391460, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 591 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 461 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 101286672 102071840 1000000 tailC_130_1024 461 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 313804627955 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    313804627955 * 785168 ^ 100 ≤ 10 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 10 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 591, (runPrimalTours 591 130 1024 100 (gsInitList180 591)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 591) (b := 130) (epsP := 1024) (s_sub_b := 461) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 101286672) (bp := 102071840) (p := 785168) (q := 1000000)
    (D := 1000000000) (A := 313804627955) (B := 10) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 591 169 44000 5 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 422) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 591 170 44000 3 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 421) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 591 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 420) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 591 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 419) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 591 172 44000 6 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 419) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 591 172 44000 20 c171_out = c172_out := by
  have ha0 : runPrimalTours 591 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 591 172 44000 20 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 591 172 44000 t c171_out) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 591 172 44000 14 6 c171_out).trans
        ((congrArg (runPrimalTours 591 172 44000 6) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 591 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 591 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 176013777 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 591 W14_D_FIN W14_EPS_172 (runCone 591 w14OuterCone c172_out) = 176013777 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 176013777 D24 (1897334 * 1897334) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 591 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 591 591 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 591 591 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 591, (gsSchedUQ24_180 591 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 591 w14OuterStages = (runPrimalTours 591 172 W14_EPS_172 20 (runPrimalTours 591 171 W14_EPS_172 2 (runPrimalTours 591 170 W14_EPS_172 3 (runPrimalTours 591 169 W14_EPS_172 5 (runPrimalTours 591 130 W14_EPS_PRE 100 (gsInitList180 591)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 591 w14OuterStages = (runPrimalTours 591 172 44000 20 (runPrimalTours 591 171 44000 2 (runPrimalTours 591 170 44000 3 (runPrimalTours 591 169 44000 5 (runPrimalTours 591 130 1024 100 (gsInitList180 591)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 591, (runPrimalTours 591 169 44000 5 (runPrimalTours 591 130 1024 100 (gsInitList180 591))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h_stage0_le r hr
  have h2 : ∀ r ≤ 591, (runPrimalTours 591 170 44000 3 (runPrimalTours 591 169 44000 5 (runPrimalTours 591 130 1024 100 (gsInitList180 591)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  have h3 : ∀ r ≤ 591, (runPrimalTours 591 171 44000 2 (runPrimalTours 591 170 44000 3 (runPrimalTours 591 169 44000 5 (runPrimalTours 591 130 1024 100 (gsInitList180 591))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 591 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 591) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 591) (le_refl 591)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 591) (le_refl 591)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 176013777 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 591 W14_D_FIN W14_EPS_172
            (runCone 591 w14OuterCone (gsSchedUQ24_180 591 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 591 W14_D_FIN W14_EPS_172 (runCone 591 w14OuterCone c172_out) := hmono_n
      _ = 176013777 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((176013777 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1897334 * 1897334 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
