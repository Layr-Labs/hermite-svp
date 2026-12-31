import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 559` Hermite Multiplier (`gamma = 1435289 / 10000 = 143.528900`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 169x3 -> 170x3 -> 171x3 -> 172x22` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `166648603` (`gamma_exact = 143.525884 <= 143.528900`).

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
def W14_GAMMA_NUM : Nat := 1435289
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 3 W14_EPS_172
  , .primal 171 3 W14_EPS_172
  , .primal 172 22 W14_EPS_172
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
[0, 1409445504, 2813839232, 4213181184, 5607471360, 6996709760, 8380896384, 9760031232, 11134114304, 12503145600,
  13867125120, 15226052864, 16579928832, 17928753024, 19272525440, 20611246080, 21944914944, 23273532032, 24597097344, 25915610880,
  27229072640, 28537482624, 29840840832, 31139147264, 32432401920, 33720604800, 35003755904, 36281855232, 37554902784, 38822898560,
  40085842560, 41343734784, 42596575232, 43844363904, 45087100800, 46324785920, 47557419264, 48785000832, 50007530624, 51225008640,
  52437434880, 53644809344, 54847132032, 56044402944, 57236622080, 58423789440, 59605905024, 60782968832, 61954980864, 63121941120,
  64283849600, 65440706304, 66592511232, 67739264384, 68880965760, 70017615360, 71149213184, 72275759232, 73397253504, 74513696000,
  75625086720, 76731425664, 77832712832, 78928948224, 80020131840, 81106263680, 82187343744, 83263372032, 84334348544, 85400273280,
  86461146240, 87516967424, 88567736832, 89613454464, 90654120320, 91689734400, 92720296704, 93745807232, 94766265984, 95781672960,
  96792028160, 97797331584, 98797583232, 99792783104, 100782931200, 101768027520, 102748072064, 103723064832, 104693005824, 105657895040,
  106617732480, 107572518144, 108522252032, 109466934144, 110406564480, 111341143040, 112270669824, 113195144832, 114114568064, 115028939520,
  115938259200, 116842527104, 117741743232, 118635907584, 119525020160, 120409080960, 121288089984, 122162047232, 123030952704, 123894806400,
  124753608320, 125607358464, 126456056832, 127299703424, 128138298240, 128971841280, 129800332544, 130623772032, 131442159744, 132255495680,
  133063779840, 133867012224, 134665192832, 135458321664, 136246398720, 137029424000, 137807397504, 138580319232, 139348189184, 140111007360,
  140868773760, 141621488384, 142369151232, 143111762304, 143849321600, 144581829120, 145309284864, 146031688832, 146749041024, 147461341440,
  148168590080, 148870786944, 149567932032, 150260025344, 150947066880, 151629056640, 152305994624, 152977880832, 153644715264, 154306497920,
  154963228800, 155614907904, 156261535232, 156903110784, 157539634560, 158171106560, 158797526784, 159418895232, 160035211904, 160646476800,
  161252689920, 161853851264, 162449960832, 163041018624, 163627024640, 164207978880, 164783881344, 165354732032, 165920530944, 166481278080,
  167036973440, 167587617024, 168133208832, 168673748864, 169209237120, 169739673600, 170265058304, 170785391232, 171300672384, 171810901760,
  172316079360, 172816205184, 173311279232, 173801301504, 174286272000, 174766190720, 175241057664, 175710872832, 176175636224, 176635347840,
  177090007680, 177539615744, 177984172032, 178423676544, 178858129280, 179287530240, 179711879424, 180131176832, 180545422464, 180954616320,
  181358758400, 181757848704, 182151887232, 182540873984, 182924808960, 183303692160, 183677523584, 184046303232, 184410031104, 184768707200,
  185122331520, 185470904064, 185814424832, 186152893824, 186486311040, 186814676480, 187137990144, 187456252032, 187769462144, 188077620480,
  188380727040, 188678781824, 188971784832, 189259736064, 189542635520, 189820483200, 190093279104, 190361023232, 190623715584, 190881356160,
  191133944960, 191381481984, 191623967232, 191861400704, 192093782400, 192321112320, 192543390464, 192760616832, 192972791424, 193179914240,
  193381985280, 193579004544, 193770972032, 193957887744, 194139751680, 194316563840, 194488324224, 194655032832, 194816689664, 194973294720,
  195124848000, 195271349504, 195412799232, 195549197184, 195680543360, 195806837760, 195928080384, 196044271232, 196155410304, 196261497600,
  196362533120, 196458516864, 196549448832, 196635329024, 196716157440, 196791934080, 196862658944, 196928332032, 196988953344, 197044522880,
  197095040640, 197140506624, 197180920832, 197216283264, 197246593920, 197271852800, 197292059904, 197307215232, 197317318784, 197322370560,
  197322370560, 197317318784, 197307215232, 197292059904, 197271852800, 197246593920, 197216283264, 197180920832, 197140506624, 197095040640,
  197044522880, 196988953344, 196928332032, 196862658944, 196791934080, 196716157440, 196635329024, 196549448832, 196458516864, 196362533120,
  196261497600, 196155410304, 196044271232, 195928080384, 195806837760, 195680543360, 195549197184, 195412799232, 195271349504, 195124848000,
  194973294720, 194816689664, 194655032832, 194488324224, 194316563840, 194139751680, 193957887744, 193770972032, 193579004544, 193381985280,
  193179914240, 192972791424, 192760616832, 192543390464, 192321112320, 192093782400, 191861400704, 191623967232, 191381481984, 191133944960,
  190881356160, 190623715584, 190361023232, 190093279104, 189820483200, 189542635520, 189259736064, 188971784832, 188678781824, 188380727040,
  188077620480, 187769462144, 187456252032, 187137990144, 186814676480, 186486311040, 186152893824, 185814424832, 185470904064, 185122331520,
  184768707200, 184410031104, 184046303232, 183677523584, 183303692160, 182924808960, 182540873984, 182151887232, 181757848704, 181358758400,
  180954616320, 180545422464, 180131176832, 179711879424, 179287530240, 178858129280, 178423676544, 177984172032, 177539615744, 177090007680,
  176635347840, 176175636224, 175710872832, 175241057664, 174766190720, 174286272000, 173801301504, 173311279232, 172816205184, 172316079360,
  171810901760, 171300672384, 170785391232, 170265058304, 169739673600, 169209237120, 168673748864, 168133208832, 167587617024, 167036973440,
  166481278080, 165920530944, 165354732032, 164783881344, 164207978880, 163627024640, 163041018624, 162449960832, 161853851264, 161252689920,
  160646476800, 160035211904, 159418895232, 158797526784, 158171106560, 157539634560, 156903110784, 156261535232, 155614907904, 154963228800,
  154306497920, 153644715264, 152977880832, 152305994624, 151629056640, 150947066880, 150260025344, 149567932032, 148870786944, 148168590080,
  147461341440, 146749041024, 146031688832, 145309284864, 144581829120, 143849321600, 143111762304, 142369151232, 141621488384, 140868773760,
  140111007360, 139348189184, 138580319232, 137807397504, 137029424000, 136246398720, 135458321664, 134665192832, 133867012224, 133063779840,
  132255495680, 131442159744, 130623772032, 129800332544, 128971841280, 128138298240, 127299703424, 126456056832, 125607358464, 124753608320,
  123894806400, 123030952704, 122162047232, 121288089984, 120409080960, 119525020160, 118635907584, 117741743232, 116842527104, 115938259200,
  115028939520, 114114568064, 113195144832, 112270669824, 111341143040, 110406564480, 109466934144, 108522252032, 107572518144, 106617732480,
  105657895040, 104693005824, 103723064832, 102748072064, 101768027520, 100782931200, 99792783104, 98797583232, 97797331584, 96792028160,
  95781672960, 94766265984, 93745807232, 92720296704, 91689734400, 90654120320, 89613454464, 88567736832, 87516967424, 86461146240,
  85400273280, 84334348544, 83263372032, 82187343744, 81106263680, 80020131840, 78928948224, 77832712832, 76731425664, 75625086720,
  74513696000, 73397253504, 72275759232, 71149213184, 70017615360, 68880965760, 67739264384, 66592511232, 65440706304, 64283849600,
  63121941120, 61954980864, 60782968832, 59605905024, 58423789440, 57236622080, 56044402944, 54847132032, 53644809344, 52437434880,
  51225008640, 50007530624, 48785000832, 47557419264, 46324785920, 45087100800, 43844363904, 42596575232, 41343734784, 40085842560,
  38822898560, 37554902784, 36281855232, 35003755904, 33720604800, 32432401920, 31139147264, 29840840832, 28537482624, 27229072640,
  25915610880, 24597097344, 23273532032, 21944914944, 20611246080, 19272525440, 17928753024, 16579928832, 15226052864, 13867125120,
  12503145600, 11134114304, 9760031232, 8380896384, 6996709760, 5607471360, 4213181184, 2813839232, 1409445504, 0]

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
[0, 201760650, 402801816, 603123504, 802725722, 1001608477, 1199771777, 1397215629, 1593940041, 1789945022,
  1985230579, 2179796720, 2373643453, 2566770787, 2759178729, 2950867288, 3141836471, 3332086286, 3521616741, 3710427844,
  3898519602, 4085892022, 4272545111, 4458478876, 4643693323, 4828188457, 5011964284, 5195020809, 5377358037, 5558975971,
  5739874614, 5920053969, 6099514037, 6278254819, 6456276315, 6633578525, 6810161446, 6986025074, 7161169406, 7335594435,
  7509300155, 7682286557, 7854553630, 8026101363, 8196929742, 8367038752, 8536428376, 8705098597, 8873049396, 9040280754,
  9206792650, 9372585064, 9537657974, 9702011358, 9865645194, 10028559460, 10190754133, 10352229191, 10512984612, 10673020373,
  10832336452, 10990932828, 11148809479, 11305966386, 11462403528, 11618120885, 11773118439, 11927396173, 12080954069, 12233792112,
  12385910286, 12537308577, 12687986972, 12837945460, 12987184030, 13135702672, 13283501378, 13430580141, 13576938955, 13722577816,
  13867496721, 14011695668, 14155174656, 14297933687, 14439972764, 14581291890, 14721891071, 14861770314, 15000929628, 15139369023,
  15277088511, 15414088105, 15550367819, 15685927670, 15820767676, 15954887855, 16088288228, 16220968817, 16352929645, 16484170736,
  16614692117, 16744493814, 16873575856, 17001938272, 17129581093, 17256504351, 17382708078, 17508192307, 17632957073, 17757002411,
  17880328358, 18002934950, 18124822225, 18245990221, 18366438976, 18486168529, 18605178920, 18723470189, 18841042375, 18957895518,
  19074029658, 19189444835, 19304141089, 19418118459, 19531376984, 19643916702, 19755737651, 19866839868, 19977223389, 20086888250,
  20195834485, 20304062126, 20411571206, 20518361754, 20624433798, 20729787365, 20834422480, 20938339165, 21041537440, 21144017322,
  21245778827, 21346821967, 21447146751, 21546753186, 21645641273, 21743811012, 21841262398, 21937995422, 22034010070, 22129306325,
  22223884164, 22317743560, 22410884479, 22503306882, 22595010725, 22685995957, 22776262519, 22865810348, 22954639370, 23042749506,
  23130140668, 23216812758, 23302765671, 23387999290, 23472513489, 23556308131, 23639383067, 23721738135, 23803373161, 23884287956,
  23964482317, 24043956022, 24122708834, 24200740532, 24278050915, 24354639798, 24430507012, 24505652405, 24580075840, 24653777201,
  24726756383, 24799013295, 24870547861, 24941360019, 25011449720, 25080816929, 25149461624, 25217383794, 25284583442, 25351060582,
  25416815238, 25481847447, 25546157255, 25609744719, 25672609906, 25734752891, 25796173759, 25856872604, 25916849528, 25976104641,
  26034638061, 26092449912, 26149540326, 26205909441, 26261557402, 26316484360, 26370690470, 26424175893, 26476940795, 26528985346,
  26580309720, 26630914096, 26680798655, 26729963586, 26778409091, 26826135374, 26873142640, 26919431094, 26965000942, 27009852390,
  27053985644, 27097400910, 27140098397, 27182078313, 27223340863, 27263886252, 27303714680, 27342826345, 27381221441, 27418900160,
  27455862690, 27492109213, 27527639907, 27562454946, 27596554498, 27629938725, 27662607783, 27694561822, 27725800988, 27756325420,
  27786135250, 27815230599, 27843611582, 27871278302, 27898230855, 27924469325, 27949993787, 27974804304, 27998900927, 28022283696,
  28044952639, 28066907770, 28088149090, 28108676587, 28128490235, 28147589992, 28165975800, 28183647584, 28200605253, 28216848698,
  28232377792, 28247192389, 28261292324, 28274677410, 28287347440, 28299302185, 28310541393, 28321064790, 28330872074, 28339962921,
  28348336978, 28355993865, 28362933175, 28369154469, 28374657280, 28379441107, 28383505416, 28386849638, 28389473167, 28391375358,
  28392555527, 28393012947, 28392746846, 28391756408, 28390040767, 28387599006, 28384430154, 28380533183, 28375907003, 28370550461,
  28364462334, 28357641327, 28350086065, 28341795088, 28332766846, 28322999687, 28312491850, 28301241454, 28289246482, 28276504764,
  28263013956, 28248771503, 28233779529, 28218040201, 28201555567, 28184327513, 28166357973, 28147648842, 28128202699, 28108020762,
  28087104858, 28065456776, 28043078268, 28019971049, 27996136796, 27971577150, 27946293713, 27920288004, 27893561552, 27866115847,
  27837952341, 27809072449, 27779477548, 27749168929, 27718147893, 27686415702, 27653973580, 27620822713, 27586964198, 27552399143,
  27517128617, 27481153650, 27444475233, 27407094316, 27369011809, 27330228583, 27290745414, 27250563092, 27209682366, 27168103943,
  27125828489, 27082856628, 27039189616, 26994829227, 26949775826, 26904029848, 26857591569, 26810461222, 26762639112, 26714125380,
  26664920121, 26615024116, 26564437359, 26513159800, 26461191338, 26408531825, 26355181062, 26301138803, 26246404881, 26190978944,
  26134860590, 26078049362, 26020544889, 25962346604, 25903453885, 25843866198, 25783582804, 25722603350, 25660927125, 25598553205,
  25535480604, 25471708273, 25407235098, 25342060059, 25276181905, 25209599317, 25142310904, 25074315202, 25005610846, 24936196220,
  24866069628, 24795229295, 24723673625, 24651400812, 24578408559, 24504694900, 24430257679, 24355094473, 24279203076, 24202580835,
  24125225391, 24047133831, 23968303427, 23888731250, 23808414235, 23727349216, 23645532867, 23562961689, 23479632067, 23395540231,
  23310682251, 23225054046, 23138651316, 23051469765, 22963504703, 22874751232, 22785204233, 22694858352, 22603707982, 22511747254,
  22418970008, 22325369783, 22230939787, 22135672962, 22039561751, 21942598181, 21844773823, 21746079749, 21646506479, 21546043924,
  21444681315, 21342407155, 21239209026, 21135073522, 21029986092, 20923930839, 20816890277, 20708844965, 20599773059, 20489649648,
  20378445036, 20266764775, 20154616789, 20041987697, 19928858516, 19815237187, 19701120830, 19586600139, 19471500815, 19355903143,
  19239804112, 19123200668, 19006089717, 18888468120, 18770332696, 18651680218, 18532501512, 18412799164, 18292569807, 18171810023,
  18050516346, 17928685255, 17806306989, 17683384119, 17559912965, 17435889801, 17311310819, 17186165697, 17060456994, 16934180746,
  16807332897, 16679909339, 16551905897, 16423318327, 16294142314, 16164366543, 16033993487, 15903018608, 15771437288, 15639244826,
  15506436441, 15373095039, 15239288998, 15104836979, 14969748595, 14834003567, 14697596395, 14560536866, 14422803892, 14284391679,
  14145389344, 14005695695, 13865304551, 13724209636, 13582404513, 13439882626, 13296637297, 13152678824, 13007983045, 12862542838,
  12716350887, 12569417746, 12421717736, 12273243066, 12124004445, 11973974935, 11823203729, 11671643968, 11519267396, 11366065008,
  11212027527, 11057145456, 10901429905, 10744849962, 10587395347, 10429055518, 10269819596, 10109698891, 9948659390, 9786689237,
  9623776243, 9459942150, 9295157807, 9129357832, 8962582774, 8794806159, 8625990873, 8456162776, 8285261707, 8113323090,
  7940272529, 7766131226, 7590870389, 7414469195, 7236911735, 7058173735, 6878229717, 6697060785, 6514643304, 6330952774,
  6145965471, 5959649085, 5771999578, 5582961620, 5392503382, 5200591306, 5007189658, 4812260243, 4615763281, 4417655218,
  4217890628, 4016420172, 3813202403, 3608165459, 3401247540, 3192381618, 2981494172, 2768504512, 2553324212, 2335854711,
  2115990449, 1893600331, 1668543393, 1440657531, 1209753161, 975607761, 737949671, 496447112, 250679619, 0]

private def eVec130 : List Nat :=
[0, 8035391, 16047997, 24037615, 32004045, 39947086, 47866539, 55762209, 63633899, 71481414,
  79304563, 87103152, 94876992, 102625894, 110349670, 118048134, 125721100, 133368386, 140989808, 148585187,
  156154342, 163697095, 171213270, 178702691, 186165183, 193600575, 201008695, 208389372, 215742439, 223067727,
  230365071, 237634306, 244875269, 252087798, 259271732, 266426913, 273553182, 280650384, 287718362, 294756963,
  301766035, 308745426, 315694988, 322614571, 329504029, 336363216, 343191988, 349990201, 356757715, 363494390,
  370200086, 376874666, 383517995, 390129938, 396710363, 403259137, 409776130, 416261215, 422714263, 429135148,
  435523748, 441879938, 448203597, 454494606, 460752846, 466978199, 473170551, 479329787, 485455795, 491548463,
  497607682, 503633344, 509625343, 515583572, 521507928, 527398310, 533254616, 539076746, 544864604, 550618093,
  556337117, 562021584, 567671402, 573286480, 578866729, 584412062, 589922392, 595397636, 600837709, 606242531,
  611612021, 616946100, 622244691, 627507718, 632735107, 637926784, 643082678, 648202720, 653286839, 658334970,
  663347046, 668323002, 673262775, 678166305, 683033530, 687864392, 692658833, 697416798, 702138231, 706823079,
  711471290, 716082813, 720657600, 725195603, 729696774, 734161069, 738588443, 742978855, 747332262, 751648626,
  755927907, 760170068, 764375073, 768542887, 772673478, 776766812, 780822859, 784841589, 788822974, 792766987,
  796673601, 800542793, 804374538, 808168815, 811925603, 815644882, 819326633, 822970838, 826577483, 830146551,
  833678029, 837171905, 840628166, 844046802, 847427805, 850771165, 854076877, 857344934, 860575332, 863768066,
  866923136, 870040538, 873120272, 876162341, 879166744, 882133486, 885062569, 887954000, 890807783, 893623927,
  896402439, 899143327, 901846603, 904512277, 907140362, 909730870, 912283815, 914799213, 917277079, 919717430,
  922120285, 924485661, 926813579, 929104060, 931357128, 933572808, 935751127, 937892114, 939995801, 942062219,
  944091402, 946083388, 948038212, 949955914, 951836536, 953680118, 955486706, 957256345, 958989080, 960684962,
  962344039, 963966362, 965551985, 967100961, 968613345, 970089194, 971528567, 972931521, 974298118, 975628419,
  976922487, 978180386, 979402181, 980587939, 981737727, 982851613, 983929667, 984971960, 985978563, 986949550,
  987884993, 988784968, 989649550, 990478816, 991272843, 992031709, 992755494, 993444278, 994098142, 994717168,
  995301437, 995851035, 996366044, 996846550, 997292638, 997704395, 998081908, 998425264, 998734553, 999009862,
  999251283, 999458905, 999632819, 999773117, 999879891, 999953234, 999993239, 1000000000, 999973612, 999914168,
  999821766, 999696500, 999538467, 999347764, 999124488, 998868737, 998580609, 998260202, 997907615, 997522949,
  997106301, 996657774, 996177466, 995665479, 995121914, 994546873, 993940456, 993302766, 992633906, 991933977,
  991203084, 990441328, 989648813, 988825644, 987971923, 987087754, 986173243, 985228493, 984253609, 983248696,
  982213859, 981149202, 980054832, 978930854, 977777372, 976594494, 975382325, 974140970, 972870536, 971571129,
  970242855, 968885821, 967500132, 966085895, 964643218, 963172205, 961672965, 960145602, 958590225, 957006940,
  955395854, 953757072, 952090703, 950396852, 948675627, 946927133, 945151479, 943348770, 941519112, 939662613,
  937779380, 935869517, 933933231, 931970725, 929982200, 927967856, 925927892, 923862506, 921771892, 919656245,
  917515757, 915350619, 913161021, 910947152, 908709197, 906447343, 904161772, 901852668, 899520212, 897164582,
  894785958, 892384515, 889960431, 887513878, 885045030, 882554059, 880041133, 877506423, 874950096, 872372318,
  869773254, 867153068, 864511923, 861849979, 859167396, 856464334, 853740950, 850997400, 848233839, 845450421,
  842647299, 839824625, 836982549, 834121220, 831240787, 828341395, 825423192, 822486322, 819530928, 816557152,
  813565137, 810555023, 807526949, 804481052, 801417470, 798336340, 795237796, 792121971, 788989000, 785839013,
  782672142, 779488517, 776288267, 773071518, 769838399, 766589036, 763323552, 760042073, 756744720, 753431617,
  750102885, 746758643, 743399012, 740024108, 736634051, 733228956, 729808939, 726374115, 722924598, 719460501,
  715981936, 712489013, 708981845, 705460540, 701925207, 698375954, 694812888, 691236115, 687645741, 684041870,
  680424607, 676794053, 673150312, 669493485, 665823673, 662140974, 658445490, 654737317, 651016554, 647283297,
  643537642, 639779685, 636009521, 632227243, 628432944, 624626718, 620808655, 616978847, 613137385, 609284356,
  605419852, 601543960, 597656767, 593758361, 589848828, 585928253, 581996722, 578054318, 574101125, 570137227,
  566162705, 562177642, 558182118, 554176214, 550160009, 546133584, 542097016, 538050384, 533993765, 529927235,
  525850872, 521774509, 517698146, 513621783, 509545420, 505469057, 501392694, 497316331, 493239968, 489163605,
  485087242, 481010879, 476934516, 472858153, 468781790, 464705427, 460629064, 456552701, 452476338, 448399975,
  444323612, 440247249, 436170886, 432094523, 428018160, 423941797, 419865434, 415789071, 411712708, 407636345,
  403559982, 399483619, 395407256, 391330893, 387254530, 383178167, 379101804, 375025441, 370949078, 366872715,
  362796352, 358719989, 354643626, 350567263, 346490900, 342414537, 338338174, 334261811, 330185448, 326109085,
  322032722, 317956359, 313879996, 309803633, 305727270, 301650907, 297574544, 293498181, 289421818, 285345455,
  281269092, 277192729, 273116366, 269040003, 264963640, 260887277, 256810914, 252734551, 248658188, 244581825,
  240505462, 236429099, 232352736, 228276373, 224200010, 220123647, 216047284, 211970921, 207894558, 203818195,
  199741832, 195665469, 191589106, 187512743, 183436380, 179360016, 175283652, 171207288, 167130924, 163054560,
  158978196, 154901832, 150825468, 146749104, 142672740, 138596376, 134520012, 130443648, 126367284, 122290920,
  118214556, 114138192, 110061828, 105985464, 101909100, 97832736, 93756372, 89680008, 85603644, 81527280,
  77450916, 73374552, 69298188, 65221824, 61145460, 57069096, 52992732, 48916368, 44840004, 40763640,
  36687276, 32610912, 28534548, 24458184, 20381820, 16305456, 12229092, 8152728, 4076364, 0]

private def u130 : List Nat :=
[0, 201760651, 402801817, 603123505, 802725723, 1001608478, 1199771778, 1397215630, 1593940042, 1789945023,
  1985230580, 2179796721, 2373643454, 2566770788, 2759178730, 2950867289, 3141836472, 3332086287, 3521616742, 3710427845,
  3898519603, 4085892023, 4272545112, 4458478877, 4643693324, 4828188458, 5011964285, 5195020810, 5377358038, 5558975972,
  5739874615, 5920053970, 6099514038, 6278254820, 6456276316, 6633578526, 6810161447, 6986025075, 7161169407, 7335594436,
  7509300156, 7682286558, 7854553631, 8026101364, 8196929743, 8367038753, 8536428377, 8705098598, 8873049397, 9040280755,
  9206792651, 9372585065, 9537657975, 9702011359, 9865645195, 10028559461, 10190754134, 10352229192, 10512984613, 10673020374,
  10832336453, 10990932829, 11148809480, 11305966387, 11462403529, 11618120886, 11773118440, 11927396174, 12080954070, 12233792113,
  12385910287, 12537308578, 12687986973, 12837945461, 12987184031, 13135702673, 13283501379, 13430580142, 13576938956, 13722577817,
  13867496722, 14011695669, 14155174657, 14297933688, 14439972765, 14581291891, 14721891072, 14861770315, 15000929629, 15139369024,
  15277088512, 15414088106, 15550367820, 15685927671, 15820767677, 15954887856, 16088288229, 16220968818, 16352929646, 16484170737,
  16614692118, 16744493815, 16873575857, 17001938273, 17129581094, 17256504352, 17382708079, 17508192308, 17632957074, 17757002412,
  17880328359, 18002934951, 18124822226, 18245990222, 18366438977, 18486168530, 18605178921, 18723470190, 18841042376, 18957895519,
  19074029659, 19189444836, 19304141090, 19418118460, 19531376985, 19643916703, 19755737652, 19866839869, 19977223390, 20086888251,
  20195834486, 20304062127, 20411571207, 20518361755, 20624433799, 20729787366, 20834422481, 20938339166, 21041537441, 21144017323,
  21245778828, 21346821968, 21447146752, 21546753187, 21645641274, 21743811013, 21841262399, 21937995423, 22034010071, 22129306326,
  22223884165, 22317743561, 22410884480, 22503306883, 22595010726, 22685995958, 22776262520, 22865810349, 22954639371, 23042749507,
  23130140669, 23216812759, 23302765672, 23387999291, 23472513490, 23556308132, 23639383068, 23721738136, 23803373162, 23884287957,
  23964482318, 24043956023, 24122708835, 24200740533, 24278050916, 24354639799, 24430507013, 24505652406, 24580075841, 24653777202,
  24726756384, 24799013296, 24870547862, 24941360020, 25011449721, 25080816930, 25149461625, 25217383795, 25284583443, 25351060583,
  25416815239, 25481847448, 25546157256, 25609744720, 25672609907, 25734752892, 25796173760, 25856872605, 25916849529, 25976104642,
  26034638062, 26092449913, 26149540327, 26205909442, 26261557403, 26316484361, 26370690471, 26424175894, 26476940796, 26528985347,
  26580309721, 26630914097, 26680798656, 26729963587, 26778409092, 26826135375, 26873142641, 26919431095, 26965000943, 27009852391,
  27053985645, 27097400911, 27140098398, 27182078314, 27223340864, 27263886253, 27303714681, 27342826346, 27381221442, 27418900161,
  27455862691, 27492109214, 27527639908, 27562454947, 27596554499, 27629938726, 27662607784, 27694561823, 27725800989, 27756325421,
  27786135251, 27815230600, 27843611583, 27871278303, 27898230856, 27924469326, 27949993788, 27974804305, 27998900928, 28022283697,
  28044952640, 28066907771, 28088149091, 28108676588, 28128490236, 28147589993, 28165975801, 28183647585, 28200605254, 28216848699,
  28232377793, 28247192390, 28261292325, 28274677411, 28287347441, 28299302186, 28310541394, 28321064791, 28330872075, 28339962922,
  28348336979, 28355993866, 28362933176, 28369154470, 28374657281, 28379441108, 28383505417, 28386849639, 28389473168, 28391375359,
  28392555528, 28393012948, 28392746847, 28391756409, 28390040768, 28387599007, 28384430155, 28380533184, 28375907004, 28370550462,
  28364462335, 28357641328, 28350086066, 28341795089, 28332766847, 28322999688, 28312491851, 28301241455, 28289246483, 28276504765,
  28263013957, 28248771504, 28233779530, 28218040202, 28201555568, 28184327514, 28166357974, 28147648843, 28128202700, 28108020763,
  28087104859, 28065456777, 28043078269, 28019971050, 27996136797, 27971577151, 27946293714, 27920288005, 27893561553, 27866115848,
  27837952342, 27809072450, 27779477549, 27749168930, 27718147894, 27686415703, 27653973581, 27620822714, 27586964199, 27552399144,
  27517128618, 27481153651, 27444475234, 27407094317, 27369011810, 27330228584, 27290745415, 27250563093, 27209682367, 27168103944,
  27125828490, 27082856629, 27039189617, 26994829228, 26949775827, 26904029849, 26857591570, 26810461223, 26762639113, 26714125381,
  26664920122, 26615024117, 26564437360, 26513159801, 26461191339, 26408531826, 26355181063, 26301138804, 26246404882, 26190978945,
  26134860591, 26078049363, 26020544890, 25962346605, 25903453886, 25843866199, 25783582805, 25722603351, 25660927126, 25598553206,
  25535480605, 25471708274, 25407235099, 25342060060, 25276181906, 25209599318, 25142310905, 25074315203, 25005610847, 24936196221,
  24866069629, 24795229296, 24723673626, 24651400813, 24578408560, 24504694901, 24430257680, 24355094474, 24279203077, 24202580836,
  24125225392, 24047133832, 23968303428, 23888731251, 23808414236, 23727349217, 23645532868, 23562961690, 23479632068, 23395540232,
  23310682252, 23225054047, 23138651317, 23051469766, 22963504704, 22874751233, 22785204234, 22694858353, 22603707983, 22511747255,
  22418970009, 22325369784, 22230939788, 22135672963, 22039561752, 21942598182, 21844773824, 21746079750, 21646506480, 21546043925,
  21444681316, 21342407156, 21239209027, 21135073523, 21029986093, 20923930840, 20816890278, 20708844966, 20599773060, 20489649649,
  20378445037, 20266764776, 20154616790, 20041987698, 19928858517, 19815237188, 19701120831, 19586600140, 19471500816, 19355903144,
  19239804113, 19123200669, 19006089718, 18888468121, 18770332697, 18651680219, 18532501513, 18412799165, 18292569808, 18171810024,
  18050516347, 17928685256, 17806306990, 17683384120, 17559912966, 17435889802, 17311310820, 17186165698, 17060456995, 16934180747,
  16807332898, 16679909340, 16551905898, 16423318328, 16294142315, 16164366544, 16033993488, 15903018609, 15771437289, 15639244827,
  15506436442, 15373095040, 15239288999, 15104836980, 14969748596, 14834003568, 14697596396, 14560536867, 14422803893, 14284391680,
  14145389345, 14005695696, 13865304552, 13724209637, 13582404514, 13439882627, 13296637298, 13152678825, 13007983046, 12862542839,
  12716350888, 12569417747, 12421717737, 12273243067, 12124004446, 11973974936, 11823203730, 11671643969, 11519267397, 11366065009,
  11212027528, 11057145457, 10901429906, 10744849963, 10587395348, 10429055519, 10269819597, 10109698892, 9948659391, 9786689238,
  9623776244, 9459942151, 9295157808, 9129357833, 8962582775, 8794806160, 8625990874, 8456162777, 8285261708, 8113323091,
  7940272530, 7766131227, 7590870390, 7414469196, 7236911736, 7058173736, 6878229718, 6697060786, 6514643305, 6330952775,
  6145965472, 5959649086, 5771999579, 5582961621, 5392503383, 5200591307, 5007189659, 4812260244, 4615763282, 4417655219,
  4217890629, 4016420173, 3813202404, 3608165460, 3401247541, 3192381619, 2981494173, 2768504513, 2553324213, 2335854712,
  2115990450, 1893600332, 1668543394, 1440657532, 1209753162, 975607762, 737949672, 496447113, 250679620, 0]

private def c169_out : List Nat :=
[0, 180208419, 359781100, 538717780, 717018198, 894682092, 1071709201, 1248099265, 1423852025, 1598967222,
  1773444597, 1947283891, 2120484847, 2293047208, 2464970716, 2636255113, 2806900142, 2976905547, 3146271070, 3314996453,
  3483081439, 3650525770, 3817329187, 3983491432, 4149012245, 4313891366, 4478128535, 4641723489, 4804675966, 4966985703,
  5128652434, 5289675893, 5450055813, 5609791924, 5768883956, 5927331636, 6085134689, 6242292838, 6398805804, 6554673306,
  6709895059, 6864470776, 7018400167, 7171682938, 7324318793, 7476307430, 7627648545, 7778341829, 7928386969, 8077783645,
  8226531534, 8374630306, 8522079625, 8668879148, 8815028526, 8960527401, 9105375428, 9249572278, 9393117638, 9536011208,
  9678252699, 9819841835, 9960778352, 10101061998, 10240692533, 10379669727, 10517993362, 10655663231, 10792679138, 10929040897,
  11064748333, 11199801281, 11334199586, 11467943103, 11601031696, 11733465239, 11865243615, 11996366717, 12126834445, 12256646710,
  12385803431, 12514304536, 12642149962, 12769339652, 12895873558, 13021751640, 13146973865, 13271540208, 13395450649, 13518705177,
  13641303787, 13763246480, 13884533265, 14005164156, 14125139174, 14244458345, 14363121703, 14481129286, 14598481137, 14715177306,
  14831217846, 14946602819, 15061332289, 15175406325, 15288825001, 15401588394, 15513696585, 15625149661, 15735947712, 15846090832,
  15955579117, 16064412668, 16172591589, 16280115987, 16386985971, 16493201654, 16598763151, 16703670580, 16807924060, 16911523714,
  17014469665, 17116762039, 17218400963, 17319386566, 17419718977, 17519398328, 17618424751, 17716798379, 17814519345, 17911587784,
  18008003829, 18103767616, 18198879278, 18293338950, 18387146766, 18480302862, 18572807379, 18664660458, 18755862237, 18846412853,
  18936312441, 19025561135, 19114159065, 19202106359, 19289403147, 19376049554, 19462045703, 19547391714, 19632087702, 19716133780,
  19799530056, 19882276634, 19964373615, 20045821095, 20126619165, 20206767912, 20286267418, 20365117759, 20443319006, 20520871225,
  20597774478, 20674028820, 20749634300, 20824590961, 20898898839, 20972557961, 21045568349, 21117930016, 21189642968, 21260707202,
  21331122706, 21400889461, 21470007437, 21538476596, 21606296889, 21673468259, 21739990638, 21805863947, 21871088096, 21935662984,
  21999588497, 22062864510, 22125490885, 22187467471, 22248794103, 22309470602, 22369496776, 22428872417, 22487597302, 22545671191,
  22603093829, 22659864944, 22715984244, 22771451421, 22826266147, 22880428074, 22933936835, 22986792041, 23038993280, 23090540118,
  23141432096, 23191668731, 23241249512, 23290173901, 23338441332, 23386051208, 23433002902, 23479295752, 23524929062, 23569902099,
  23614214091, 23657864224, 23700851640, 23743175435, 23784834653, 23825828286, 23866155266, 23905814463, 23944804677, 23983124632,
  24020772967, 24057748225, 24094048841, 24129673116, 24164622748, 24198899777, 24232506393, 24265444216, 24297714843, 24329319827,
  24360260726, 24390539078, 24420156401, 24449114192, 24477413902, 24505056987, 24532044885, 24558379013, 24584060766, 24609091495,
  24633472501, 24657205120, 24680290723, 24702730550, 24724525794, 24745677738, 24766187617, 24786056673, 24805286270, 24823877551,
  24841831612, 24859149556, 24875832523, 24891881574, 24907297751, 24922082073, 24936235540, 24949759131, 24962653833, 24974920613,
  24986560387, 24997574049, 25007962503, 25017726633, 25026867362, 25035385531, 25043281863, 25050557123, 25057212054, 25063247933,
  25068664996, 25073463955, 25077645498, 25081210292, 25084158981, 25086492186, 25088210507, 25089314521, 25089804747, 25089681715,
  25088945934, 25087597889, 25085638041, 25083066828, 25079884628, 25076091831, 25071688803, 25066675886, 25061053398, 25054821593,
  25047980740, 25040531081, 25032472834, 25023806191, 25014531318, 25004648356, 24994157417, 24983058548, 24971351809, 24959037233,
  24946114826, 24932584565, 24918446399, 24903700769, 24888348517, 24872389408, 24855823263, 24838649787, 24820868652, 24802479590,
  24783482210, 24763876090, 24743661337, 24722837458, 24701403927, 24679360184, 24656705634, 24633439646, 24609561555, 24585070759,
  24559966517, 24534248050, 24507914541, 24480965241, 24453399251, 24425215633, 24396413517, 24366991879, 24336949992, 24306286857,
  24275001312, 24243092149, 24210558113, 24177397899, 24143610276, 24109193838, 24074147125, 24038468624, 24002156767, 23965210061,
  23927626821, 23889405301, 23850543695, 23811040334, 23770893388, 23730100649, 23688660164, 23646569834, 23603827352, 23560430578,
  23516377028, 23471664444, 23426290139, 23380251568, 23333546030, 23286170717, 23238122744, 23189399098, 23139996634, 23089912112,
  23039142173, 22987683331, 22935531981, 22882684347, 22829136652, 22774884813, 22719924584, 22664251542, 22607861082, 22550748397,
  22492908473, 22434336069, 22375025704, 22314971638, 22254167917, 22192608199, 22130285811, 22067193722, 22003324506, 21938670304,
  21873222776, 21806973048, 21739911672, 21672028476, 21603312511, 21533751929, 21463333824, 21392044042, 21319866892, 21246784791,
  21172777731, 21097821611, 21022475950, 20946800587, 20870822768, 20794448072, 20717674695, 20640496550, 20562916061, 20484931369,
  20406540593, 20327741834, 20248528784, 20168903894, 20088865203, 20008410730, 19927538472, 19846241885, 19764514339, 19682362876,
  19599794623, 19516788969, 19433339055, 19349461428, 19265149197, 19180404901, 19095250229, 19009649406, 18923595288, 18837090367,
  18750142070, 18662738192, 18574876303, 18486553935, 18397768610, 18308517808, 18218804084, 18128624888, 18037972467, 17946844165,
  17855242570, 17763164993, 17670619355, 17577592273, 17484064761, 17390044757, 17295529378, 17200609317, 17105110270, 17009112520,
  16912613052, 16815608811, 16718096698, 16620073572, 16521536248, 16422481497, 16322900140, 16222794762, 16122161991, 16020998406,
  15919300536, 15817064859, 15714281608, 15610953353, 15507076408, 15402647044, 15297661448, 15192109295, 15085993140, 14979309014,
  14872052857, 14764220557, 14655807935, 14546810742, 14437224658, 14327038364, 14216254328, 14104868007, 13992874777, 13880269933,
  13767048688, 13653293943, 13539074071, 13424207727, 13308704519, 13192544161, 13075721147, 12958245258, 12840095400, 12721265773,
  12601845487, 12481733343, 12360923153, 12239408634, 12117183341, 11994240711, 11870574059, 11746193674, 11621075386, 11495212064,
  11368596384, 11241238892, 11113113899, 10984213605, 10854548709, 10724092262, 10592893448, 10460905397, 10328099842, 10194467766,
  10059999880, 9924686676, 9788539251, 9651526681, 9513638671, 9374864666, 9235193772, 9094637284, 8953161174, 8810753569,
  8667402263, 8523128981, 8377904554, 8231663581, 8084446590, 7936227088, 7786967938, 7636694977, 7485348021, 7332962469,
  7179463899, 7024873485, 6869162406, 6712309808, 6554299750, 6395107924, 6234708817, 6073083493, 5910208277, 5746058627,
  5580610771, 5413832349, 5245719272, 5076216153, 4905291101, 4732910491, 4559038519, 4383636911, 4206665803, 4028081547,
  3847838615, 3665887556, 3482186797, 3296664334, 3109258211, 2919901220, 2728519635, 2535032530, 2339351204, 2141376770,
  1941003277, 1738099154, 1532522838, 1324111459, 1112674409, 897987735, 679777627, 457708725, 231353401, 0]

private def c170_out : List Nat :=
[0, 171145865, 341684167, 511614860, 680937898, 849653232, 1017760816, 1185260600, 1352152536, 1518436575,
  1684112666, 1849180759, 2013640801, 2177492740, 2340736522, 2503372092, 2665399394, 2826818371, 2987628964, 3147831113,
  3307424756, 3466409831, 3624786272, 3782554012, 3939712982, 4096263112, 4252204328, 4407536556, 4562259717, 4716373731,
  4869878516, 5022773985, 5175060050, 5326736619, 5477803597, 5628260885, 5778108382, 5927345981, 6075973572, 6223991041,
  6371398270, 6518195135, 6664381508, 6809957256, 6954922240, 7099276315, 7243019331, 7386151131, 7528671551, 7670580419,
  7811877557, 7952562777, 8092635882, 8232096685, 8370945010, 8509180691, 8646803577, 8783813524, 8920210399, 9055994076,
  9191164439, 9325721380, 9459664800, 9592994608, 9725710721, 9857813063, 9989301568, 10120176176, 10250436834, 10380083497,
  10509116128, 10637534695, 10765339174, 10892529548, 11019105805, 11145067940, 11270415955, 11395149858, 11519269663, 11642775390,
  11765667065, 11887944719, 12009608388, 12130658114, 12251093943, 12370915927, 12490124121, 12608718586, 12726699386, 12844066591,
  12960820274, 13076960512, 13192487386, 13307400981, 13421701386, 13535388694, 13648462999, 13760924400, 13872772998, 13984008901,
  14094632215, 14204643051, 14314041520, 14422827738, 14531001821, 14638563889, 14745514063, 14851852465, 14957579221, 15062694456,
  15167198298, 15271090875, 15374372318, 15477042758, 15579102326, 15680551154, 15781389376, 15881617125, 15981234534, 16080241737,
  16178638868, 16276426061, 16373603449, 16470171164, 16566129339, 16661478106, 16756217596, 16850347938, 16943869261, 17036781692,
  17129085357, 17220780380, 17311866884, 17402344992, 17492214832, 17581476528, 17670130201, 17758175971, 17845613953, 17932444260,
  18018667000, 18104282279, 18189290201, 18273690867, 18357484373, 18440670810, 18523250265, 18605222821, 18686588554, 18767347537,
  18847499837, 18927045515, 19005984627, 19084317224, 19162043350, 19239163042, 19315676333, 19391583248, 19466883807, 19541578023,
  19615665903, 19689147445, 19762022640, 19834291470, 19905953910, 19977009926, 20047459474, 20117302503, 20186538952, 20255168750,
  20323191816, 20390608060, 20457417381, 20523619668, 20589214799, 20654202639, 20718583043, 20782355854, 20845520901, 20908078001,
  20970026958, 21031367562, 21092099589, 21152222801, 21211736945, 21270641752, 21328936937, 21386622200, 21443697222, 21500161668,
  21556015184, 21611257397, 21665887915, 21719906326, 21773312197, 21826105073, 21878284478, 21929849912, 21980800849, 22031136738,
  22080857003, 22129961039, 22178448211, 22226317856, 22273569278, 22320201748, 22366214502, 22411606739, 22456377618, 22500526257,
  22544051730, 22586953064, 22629229235, 22670879167, 22711901725, 22752295711, 22792059858, 22831192823, 22869693178, 22907559402,
  22944789864, 22981382802, 23017339684, 23052661961, 23087351426, 23121410023, 23154839128, 23187640099, 23219814249, 23251362899,
  23282287351, 23312588888, 23342268774, 23371328229, 23399768480, 23427590735, 23454796184, 23481385997, 23507361300, 23532723172,
  23557472728, 23581611119, 23605139366, 23628058445, 23650369424, 23672073323, 23693171172, 23713664122, 23733553106, 23752839011,
  23771522733, 23789605205, 23807087285, 23823969810, 23840253598, 23855939448, 23871028139, 23885520461, 23899417184, 23912719028,
  23925426692, 23937540888, 23949062307, 23959991682, 23970329664, 23980076788, 23989233633, 23997800757, 24005779248, 24013169163,
  24019971031, 24026185360, 24031812636, 24036853326, 24041307873, 24045176702, 24048460213, 24051158752, 24053272678, 24054802327,
  24055748014, 24056110031, 24055888648, 24055084075, 24053696537, 24051726236, 24049173350, 24046038034, 24042320382, 24038020501,
  24033138476, 24027674365, 24021628204, 24015000003, 24007789747, 23999997396, 23991622843, 23982665997, 23973126740, 23963004928,
  23952300391, 23941012930, 23929142836, 23916690800, 23903656442, 23890039442, 23875839361, 23861055731, 23845688145, 23829736073,
  23813198954, 23796076756, 23778368850, 23760074576, 23741193239, 23721724112, 23701666433, 23681019405, 23659782296, 23637954237,
  23615534322, 23592521606, 23568915213, 23544714120, 23519917265, 23494523655, 23468532144, 23441941882, 23414751748, 23386960463,
  23358566700, 23329569087, 23299966204, 23269756704, 23238939066, 23207511718, 23175473035, 23142821337, 23109555020, 23075672291,
  23041171296, 23006050120, 22970306988, 22933939964, 22896946739, 22859325254, 22821073308, 22782188494, 22742668571, 22702510958,
  22661713296, 22620272803, 22578186838, 22535452605, 22492067203, 22448027654, 22403330855, 22357973569, 22311952469, 22265264108,
  22217904914, 22169871196, 22121159095, 22071764751, 22021684000, 21970912516, 21919445800, 21867279169, 21814407742, 21760826432,
  21706529926, 21651512674, 21595768868, 21539292490, 21482077133, 21424116064, 21365402193, 21305928039, 21245685689, 21184666755,
  21122862316, 21060262880, 20996858238, 20932637408, 20867588514, 20801698629, 20734953584, 20667337684, 20598833352, 20529420600,
  20459075372, 20388342343, 20317219773, 20245767501, 20174012773, 20101861167, 20029310881, 19956355827, 19882998429, 19809236828,
  19735069143, 19660493475, 19585503515, 19510101715, 19434286115, 19358054732, 19281405565, 19204332069, 19126827614, 19048899242,
  18970554080, 18891771517, 18812544694, 18732890158, 18652801018, 18572279812, 18491348231, 18409970499, 18328139472, 18245857642,
  18163132436, 18079951649, 17996312851, 17912213574, 17827651340, 17742623629, 17657132995, 17571176890, 17484747560, 17397842349,
  17310463845, 17222609359, 17134286812, 17045482821, 16956178400, 16866381487, 16776089199, 16685392228, 16594116271, 16502341612,
  16410065235, 16317284085, 16223995063, 16130195028, 16035880795, 15941049135, 15845690869, 15749808582, 15653398902, 15556458408,
  15458983629, 15360971043, 15262410883, 15163305718, 15063651864, 14963445590, 14862683085, 14761354022, 14659460957, 14556999922,
  14453966856, 14350357647, 14246168116, 14141394014, 14036031021, 13930067818, 13823506873, 13716343643, 13608573504, 13500191751,
  13391193597, 13281661943, 13171665162, 13061021909, 12949741792, 12837804525, 12725204602, 12611951804, 12498025037, 12383418501,
  12268221306, 12152332253, 12035745154, 11918453726, 11800451524, 11681731985, 11562288423, 11442131129, 11321235932, 11199595701,
  11077203112, 10954068711, 10830166809, 10705489606, 10580047801, 10453814445, 10326838722, 10199073762, 10070491298, 9941082313,
  9810837518, 9679747405, 9547823071, 9415033592, 9281368673, 9146817759, 9011369955, 8875036558, 8737783539, 8599599024,
  8460470809, 8320420618, 8179419282, 8037401400, 7894407500, 7750411089, 7605375030, 7459325160, 7312201294, 7164038832,
  7014763353, 6864396029, 6712908041, 6560278534, 6406491567, 6251522832, 6095346816, 5937944583, 5779292458, 5619365899,
  5458141134, 5295585803, 5131695817, 4966415788, 4799713827, 4631556308, 4461907427, 4290728910, 4117980893, 3943619728,
  3767599887, 3589871919, 3410394251, 3229094879, 3045911847, 2860777947, 2673619453, 2484355439, 2292897204, 2099145861,
  1902995459, 1704314427, 1502961202, 1298772914, 1091558955, 881095371, 667108354, 449262543, 227130310, 0]

private def c171_out : List Nat :=
[0, 168304219, 336011502, 503121843, 669635236, 835551673, 1000871146, 1165593644, 1329719157, 1493247673,
  1656179178, 1818513657, 1980251093, 2141391469, 2301934765, 2461880960, 2621230030, 2779981950, 2938136693, 3095694230,
  3252654529, 3409017557, 3564783277, 3719951651, 3874522637, 4028496191, 4181872266, 4334650811, 4486831774, 4638415098,
  4789400723, 4939788585, 5089578617, 5238770748, 5387364902, 5535360999, 5682758955, 5829558681, 5975760083, 6121363062,
  6266367513, 6410773326, 6554580384, 6697788565, 6840397739, 6982407769, 7123818511, 7264629812, 7404841512, 7544453440,
  7683465435, 7821877345, 7959689027, 8096900349, 8233511191, 8369521440, 8504930993, 8639739754, 8773947635, 8907554556,
  9040560444, 9172965234, 9304768868, 9435971295, 9566572471, 9696572360, 9825970930, 9954768158, 10082964027, 10210558524,
  10337551645, 10463943390, 10589733765, 10714922782, 10839510459, 10963496818, 11086881889, 11209665706, 11331848308, 11453429738,
  11574410045, 11694789281, 11814567504, 11933744775, 12052321159, 12170296726, 12287671548, 12404445702, 12520619269, 12636192332,
  12751164979, 12865537299, 12979309386, 13092481337, 13205053251, 13317025230, 13428397377, 13539169801, 13649342612, 13758915920,
  13867889838, 13976264482, 14084039968, 14191216414, 14297793940, 14403772668, 14509152720, 14613934219, 14718117290, 14821702058,
  14924688649, 15027077190, 15128867807, 15230060628, 15330655780, 15430653391, 15530053588, 15628856498, 15727062248, 15824670964,
  15921682771, 16018097794, 16113916157, 16209137983, 16303763394, 16397792510, 16491225449, 16584062328, 16676303263, 16767948368,
  16858997753, 16949451531, 17039309818, 17128572726, 17217240364, 17305312839, 17392790253, 17479672706, 17565960293, 17651653106,
  17736751236, 17821254769, 17905163787, 17988478367, 18071198581, 18153324496, 18234856174, 18315793672, 18396137042, 18475886329,
  18555041573, 18633602809, 18711570064, 18788943360, 18865722712, 18941908129, 19017499614, 19092497163, 19166900766, 19240710403,
  19313926048, 19386547665, 19458575211, 19530008634, 19600847874, 19671092860, 19740743513, 19809799744, 19878261455, 19946128536,
  20013400867, 20080078319, 20146160752, 20211648013, 20276539937, 20340836348, 20404537056, 20467641861, 20530150546, 20592062884,
  20653378631, 20714097530, 20774219309, 20833743680, 20892670340, 20950998970, 21008729232, 21065860771, 21122393216, 21178326174,
  21233659235, 21288391969, 21342523924, 21396054627, 21448983583, 21501310274, 21553034156, 21604154661, 21654671195, 21704583134,
  21753889828, 21802590595, 21850684723, 21898171466, 21945050044, 21991319639, 22036979394, 22082028412, 22126465752, 22170290426,
  22213501397, 22256097574, 22298077809, 22339440890, 22380185539, 22420310401, 22459814039, 22498694921, 22536951407, 22574581729,
  22611587290, 22647969476, 22683729654, 22718869534, 22753390975, 22787295272, 22820583703, 22853257502, 22885317910, 22916766152,
  22947603432, 22977830937, 23007449810, 23036461202, 23064866246, 23092666057, 23119861730, 23146454317, 23172444825, 23197834295,
  23222623805, 23246814306, 23270406702, 23293401990, 23315801120, 23337605052, 23358814867, 23379431430, 23399455559, 23418888083,
  23437729869, 23455981707, 23473644368, 23490718605, 23507205152, 23523104724, 23538418046, 23553145824, 23567288715, 23580847357,
  23593822398, 23606214468, 23618024239, 23629252301, 23639899129, 23649965241, 23659451137, 23668357844, 23676685363, 23684434164,
  23691604697, 23698197393, 23704212660, 23709650887, 23714512442, 23718797671, 23722506865, 23725640327, 23728198341, 23730181168,
  23731589046, 23732422193, 23732680768, 23732364944, 23731474871, 23730010676, 23727972465, 23725360281, 23722174182, 23718414203,
  23714080355, 23709172624, 23703690973, 23697635340, 23691005637, 23683801712, 23676023427, 23667670618, 23658743097, 23649240647,
  23639163026, 23628510478, 23617283645, 23605482104, 23593105492, 23580153329, 23566625106, 23552520374, 23537838562, 23522579070,
  23506741823, 23490326153, 23473331360, 23455756712, 23437601444, 23418864756, 23399545814, 23379643849, 23359157956, 23338087192,
  23316430578, 23294187202, 23271356006, 23247935895, 23223925841, 23199324665, 23174131483, 23148345141, 23121964327, 23094987685,
  23067413810, 23039241253, 23010468635, 22981094407, 22951116967, 22920534661, 22889345782, 22857548698, 22825141588, 22792122572,
  22758489709, 22724241198, 22689375076, 22653889011, 22617780920, 22581048579, 22543689558, 22505701593, 22467082082, 22427828644,
  22387938477, 22347408920, 22306237159, 22264420273, 22221955267, 22178839019, 22135068278, 22090639701, 22045549825, 21999795065,
  21953371717, 21906275909, 21858503770, 21810051125, 21760913639, 21711086805, 21660565932, 21609346134, 21557422320, 21504789173,
  21451441142, 21397372418, 21342576983, 21287048434, 21230780043, 21173764728, 21115995017, 21057463009, 20998160329, 20938078075,
  20877206776, 20815536247, 20753055536, 20689752801, 20625615155, 20560628477, 20494777127, 20428043596, 20360407975, 20291846312,
  20222898580, 20153563047, 20083837973, 20013783197, 19943425964, 19872671854, 19801519064, 19729961505, 19658001603, 19585637498,
  19512867309, 19439689137, 19366096673, 19292092369, 19217674265, 19142840378, 19067588707, 18991912707, 18915805747, 18839274871,
  18762327205, 18684942137, 18607112809, 18528855769, 18450164124, 18371040414, 18291506329, 18211526093, 18131092562, 18050208228,
  17968880518, 17887097227, 17804855925, 17722154143, 17638989405, 17555359190, 17471266052, 17386707443, 17301675609, 17216167894,
  17130186886, 17043729896, 16956804845, 16869398350, 16781491425, 16693092008, 16604197216, 16514897741, 16425019280, 16334642117,
  16243763236, 16152379581, 16060488055, 15968085516, 15875168779, 15781734615, 15687773845, 15593289053, 15498276868, 15402733870,
  15306656587, 15210041496, 15112878832, 15015171163, 14916914804, 14818106026, 14718741017, 14618809450, 14518313881, 14417250342,
  14315614772, 14213403059, 14110611023, 14007234417, 13903268920, 13798703212, 13693539762, 13587774027, 13481401384, 13374417127,
  13266816469, 13158682311, 13050083026, 12940837269, 12830954648, 12720414877, 12609212450, 12497357148, 12384827877, 12271618837,
  12157819138, 12043327581, 11928137978, 11812244046, 11695639340, 11578317297, 11460271231, 11341511433, 11222013731, 11101770996,
  10980775903, 10859038998, 10736534592, 10613254885, 10489210575, 10364374715, 10238796488, 10112429023, 9985244055, 9857232566,
  9728385267, 9598692650, 9468165812, 9336773828, 9204506404, 9071352986, 8937302678, 8802366777, 8666511253, 8529724234,
  8391993515, 8253340820, 8113736980, 7973116594, 7831520190, 7688921274, 7545282711, 7400630337, 7254903967, 7108139001,
  6960261017, 6811291189, 6661200697, 6509968686, 6357579215, 6204007976, 6049229456, 5893224719, 5735970090, 5577441026,
  5417613757, 5256455922, 5093963432, 4930080899, 4764776433, 4598016410, 4429765024, 4259984003, 4088633482, 3915669813,
  3741047468, 3564716995, 3386636822, 3206734946, 3024949409, 2841213005, 2655452006, 2467585488, 2277524748, 2085170901,
  1890417995, 1693134459, 1493178730, 1290387938, 1084571475, 875505387, 662915866, 446467551, 225732814, 0]

private def c172_m0 : List Nat :=
[0, 166650915, 332711018, 498180320, 663058831, 827346559, 991043512, 1154149695, 1316665113, 1478589768,
  1639923660, 1800666789, 1960819151, 2120380742, 2279351554, 2437731578, 2595520803, 2752719214, 2909326796, 3065343529,
  3220769392, 3375604360, 3529848406, 3683501500, 3836563608, 3989034693, 4140914715, 4292203630, 4442901391, 4593007946,
  4742523240, 4891447212, 5039779799, 5187520931, 5334670535, 5481228532, 5627194838, 5772569363, 5917352012, 6061542683,
  6205141269, 6348147654, 6490561716, 6632383326, 6773612345, 6914248627, 7054292016, 7193742365, 7332599536, 7470863398,
  7608533831, 7745610723, 7882093974, 8017983491, 8153279191, 8287980996, 8422088836, 8555602649, 8688522379, 8820847977,
  8952579402, 9083716618, 9214259597, 9344208316, 9473562759, 9602322915, 9730488780, 9858060356, 9985037649, 10111420672,
  10237209442, 10362403982, 10487004320, 10611010488, 10734422526, 10857240477, 10979464389, 11101094314, 11222130308, 11342572432,
  11462420750, 11581675330, 11700336244, 11818403567, 11935877378, 12052757760, 12169044797, 12284738578, 12399839195, 12514346741,
  12628261314, 12741583014, 12854311943, 12966448205, 13077991906, 13188943158, 13299302071, 13409068758, 13518243333, 13626825912,
  13734816612, 13842215552, 13949022851, 14055238631, 14160863014, 14265896122, 14370338079, 14474189009, 14577449036, 14680118285,
  14782196882, 14883684951, 14984582617, 15084890005, 15184607239, 15283734444, 15382271742, 15480219257, 15577577110, 15674345421,
  15770524311, 15866113898, 15961114299, 16055525630, 16149348005, 16242581535, 16335226331, 16427282501, 16518750150, 16609629385,
  16699920316, 16789623049, 16878737687, 16967264330, 17055203074, 17142554011, 17229317231, 17315492818, 17401080856, 17486081424,
  17570494597, 17654320444, 17737559029, 17820210413, 17902274649, 17983751787, 18064641870, 18144944936, 18224661017, 18303790139,
  18382332321, 18460287577, 18537655914, 18614437332, 18690631825, 18766239382, 18841259982, 18915693599, 18989540196, 19062799729,
  19135472147, 19207557389, 19279055386, 19349966058, 19420289317, 19490025065, 19559173195, 19627733589, 19695706118, 19763090643,
  19829887015, 19896095073, 19961714643, 20026745540, 20091187566, 20155040511, 20218304150, 20280978246, 20343062548, 20404556790,
  20465460691, 20525773956, 20585496272, 20644627311, 20703166728, 20761114161, 20818469228, 20875231531, 20931400651, 20986976149,
  21041957567, 21096344425, 21150136220, 21203332427, 21255932495, 21307935849, 21359341888, 21410149983, 21460359477, 21509969683,
  21558979883, 21607389325, 21655197224, 21702402758, 21749005066, 21795003246, 21840396353, 21885183397, 21929363337, 21972935080,
  22015897477, 22058249315, 22099989314, 22141116121, 22181628299, 22221524318, 22260802542, 22299461207, 22337501680, 22374925310,
  22411733429, 22447927350, 22483508728, 22518479366, 22552840507, 22586593376, 22619739157, 22652279040, 22684214198, 22715545786,
  22746274941, 22776402756, 22805930334, 22834858758, 22863189095, 22890922392, 22918059654, 22944601841, 22970549948, 22995905005,
  23020667918, 23044839546, 23068420840, 23091412706, 23113816058, 23135631932, 23156861150, 23177504488, 23197562730, 23217036701,
  23235927148, 23254234802, 23271960373, 23289104555, 23305668021, 23321651456, 23337055525, 23351880847, 23366128019, 23379797650,
  23392890332, 23405406697, 23417347297, 23428712570, 23439502997, 23449719041, 23459361688, 23468430905, 23476927128, 23484850770,
  23492202226, 23498981869, 23505190054, 23510827113, 23515893358, 23520389046, 23524314448, 23527669813, 23530455369, 23532671323,
  23534317860, 23535395106, 23535903203, 23535842270, 23535212403, 23534013677, 23532246104, 23529909713, 23527004509, 23523530473,
  23519487562, 23514875710, 23509694826, 23503944795, 23497625436, 23490736583, 23483278047, 23475249610, 23466651030, 23457482039,
  23447742851, 23437434076, 23426555268, 23415106038, 23403085882, 23390494267, 23377330719, 23363594645, 23349285422, 23334402947,
  23318946531, 23302915453, 23286308959, 23269126262, 23251366541, 23233028941, 23214112673, 23194616811, 23174540393, 23153882420,
  23132641961, 23110817940, 23088409242, 23065414821, 23041833480, 23017664316, 22992906157, 22967557675, 22941617497, 22915084204,
  22887956329, 22860232479, 22831911089, 22802990543, 22773469174, 22743345260, 22712617156, 22681283028, 22649340983, 22616789070,
  22583625473, 22549848219, 22515454966, 22480443621, 22444811948, 22408557510, 22371678033, 22334170907, 22296033743, 22257263733,
  22217858208, 22177814347, 22137129225, 22095799841, 22053823070, 22011195656, 21967914254, 21923975398, 21879375502, 21834110861,
  21788177604, 21741571859, 21694289454, 21646326056, 21597677162, 21548338086, 21498303948, 21447569664, 21396129926, 21343979191,
  21291111663, 21237521336, 21183201821, 21128146407, 21072348029, 21015799236, 20958492150, 20900418422, 20841569177, 20781934976,
  20721505670, 20660270346, 20598217207, 20535333416, 20471604910, 20407016115, 20341549597, 20275185539, 20207900100, 20140230296,
  20072174423, 20003730749, 19934897534, 19865734617, 19796269243, 19726406992, 19656146061, 19585480361, 19514412318, 19442940072,
  19371061742, 19298775429, 19226074824, 19152962379, 19079436134, 19005494106, 18931134294, 18856350153, 18781135052, 18705496035,
  18629440228, 18552947019, 18476009550, 18398644369, 18320844583, 18242612732, 18163970506, 18084882129, 18005340457, 17925347981,
  17844912130, 17764020698, 17682671255, 17600861332, 17518588452, 17435850096, 17352648817, 17268982067, 17184842092, 17100226236,
  17015137087, 16929571956, 16843538764, 16757024128, 16670009062, 16582501504, 16494498571, 16406090955, 16317104353, 16227619048,
  16137632026, 16047140230, 15956140563, 15864629883, 15772605005, 15680062699, 15586993788, 15493400855, 15399280529, 15304629389,
  15209443965, 15113720733, 15017449928, 14920634118, 14823269618, 14725352699, 14626879549, 14527839841, 14428236131, 14328064450,
  14227320739, 14126000885, 14024100708, 13921615961, 13818542323, 13714868474, 13610596883, 13505723007, 13400242222, 13294149823,
  13187441024, 13080198725, 12972491299, 12864137401, 12755146638, 12645498726, 12535188158, 12424224715, 12312587303, 12200270122,
  12087362282, 11973762584, 11859464840, 11744462767, 11628749920, 11512319736, 11395165529, 11277297590, 11158691747, 11039340871,
  10919237637, 10798392591, 10676780043, 10554392194, 10431239743, 10307295742, 10182609374, 10057133768, 9930840659, 9803721029,
  9675765589, 9546964831, 9417329852, 9286829727, 9155454162, 9023192603, 8890034154, 8755990112, 8621026447, 8485131287,
  8348292427, 8210531591, 8071819610, 7932091083, 7791386538, 7649679481, 7506932777, 7363172261, 7218337750, 7072464643,
  6925478518, 6777400549, 6628201915, 6477861763, 6326364151, 6173684771, 6019798110, 5864685232, 5708322462, 5550685257,
  5391749847, 5231483871, 5069883240, 4906892566, 4742479959, 4576611795, 4409252268, 4240363106, 4069904444, 3897832634,
  3724102148, 3548663534, 3371475220, 3192465203, 3011571525, 2828726979, 2643857839, 2456883180, 2267714299, 2076252311,
  1882391264, 1685999587, 1486935717, 1285036784, 1080112180, 871937951, 660240289, 444683833, 224840955, 0]

private def c172_out : List Nat :=
[0, 166648641, 332706478, 498173523, 663049786, 827335275, 991029998, 1154133960, 1316647165, 1478569616,
  1639901314, 1800642257, 1960792443, 2120351866, 2279320520, 2437698395, 2595485480, 2752681761, 2909287222, 3065301843,
  3220725603, 3375558478, 3529800441, 3683451461, 3836511505, 3988980535, 4140858512, 4292145392, 4442841127, 4592945666,
  4742458953, 4891380929, 5039711529, 5187450684, 5334598321, 5481154361, 5627118720, 5772491308, 5917272030, 6061460784,
  6205057463, 6348061951, 6490474126, 6632293859, 6773521012, 6914155438, 7054196982, 7193645496, 7332500842, 7470762890,
  7608431518, 7745506616, 7881988083, 8017875827, 8153169764, 8287869817, 8421975915, 8555487996, 8688406005, 8820729893,
  8952459618, 9083595145, 9214136445, 9344083496, 9473436282, 9602194792, 9730359022, 9857928973, 9984904652, 10111286072,
  10237073249, 10362266207, 10486864974, 10610869582, 10734280071, 10857096484, 10979318868, 11100947276, 11221981764, 11342422393,
  11462269227, 11581522334, 11700181786, 11818247658, 11935720029, 12052598981, 12168884599, 12284576972, 12399676191, 12514182351,
  12628095549, 12741415885, 12854143460, 12966278379, 13077820749, 13188770680, 13299128284, 13408893672, 13518066959, 13626648261,
  13734637695, 13842035380, 13948841436, 14055055983, 14160679144, 14265711041, 14370151798, 14474001539, 14577260388, 14679928470,
  14782005910, 14883492834, 14984389366, 15084695631, 15184411753, 15283537856, 15382074064, 15480020499, 15577377283, 15674144536,
  15770322379, 15865910930, 15960910306, 16055320623, 16149141994, 16242374531, 16335018345, 16427073543, 16518540232, 16609418518,
  16699708510, 16789410315, 16878524036, 16967049772, 17054987620, 17142337673, 17229100019, 17315274743, 17400861929, 17485861655,
  17570273997, 17654099023, 17737336799, 17819987384, 17902050832, 17983527192, 18064416508, 18144718818, 18224434153, 18303562539,
  18382103997, 18460058539, 18537426172, 18614206897, 18690400708, 18766007593, 18841027532, 18915460497, 18989306453, 19062565356,
  19135237154, 19207321787, 19278819185, 19349729268, 19420051949, 19489787129, 19558934701, 19627494547, 19695466539, 19762850537,
  19829646393, 19895853945, 19961473019, 20026503430, 20090944981, 20154797460, 20218060644, 20280734295, 20342818162, 20404311979,
  20465215466, 20525528326, 20585250247, 20644380902, 20702919945, 20760867013, 20818221726, 20874983684, 20931152469, 20986727642,
  21041708745, 21096095298, 21149886798, 21203082719, 21255682511, 21307685600, 21359091383, 21409899232, 21460108490, 21509718469,
  21558728452, 21607137687, 21654945388, 21702150734, 21748752863, 21794750874, 21840143822, 21884930716, 21929110516, 21972682129,
  22015644404, 22057996130, 22099736027, 22140862741, 22181374835, 22221270780, 22260548939, 22299207548, 22337247974, 22374671567,
  22411479658, 22447673561, 22483254929, 22518225566, 22552586715, 22586339601, 22619485408, 22652025326, 22683960528, 22715292168,
  22746021383, 22776149268, 22805676924, 22834605435, 22862935867, 22890669268, 22917806642, 22944348949, 22970297184, 22995652378,
  23020415435, 23044587215, 23068168670, 23091160704, 23113564233, 23135380292, 23156609703, 23177253241, 23197311691, 23216785877,
  23235676548, 23253984433, 23271710243, 23288854671, 23305418390, 23321402086, 23336806424, 23351632022, 23365879477, 23379549399,
  23392642379, 23405159049, 23417099961, 23428465553, 23439256307, 23449472684, 23459115671, 23468185236, 23476681813, 23484605816,
  23491957640, 23498737659, 23504946225, 23510583672, 23515650312, 23520146402, 23524072212, 23527427992, 23530213970, 23532430352,
  23534077323, 23535155010, 23535663555, 23535603076, 23534973669, 23533775409, 23532008309, 23529672397, 23526767678, 23523294133,
  23519251719, 23514640370, 23509459995, 23503710479, 23497391641, 23490503315, 23483045312, 23475017414, 23466419379, 23457250938,
  23447512306, 23437204093, 23426325853, 23414877196, 23402857619, 23390266588, 23377103630, 23363368152, 23349059530, 23334177662,
  23318721858, 23302691397, 23286085525, 23268903456, 23251144368, 23232807407, 23213891783, 23194396570, 23174320806, 23153663493,
  23132423698, 23110600346, 23088192322, 23065198580, 23041617924, 23017449449, 22992691985, 22967344203, 22941404729, 22914872145,
  22887744984, 22860021853, 22831701186, 22802781368, 22773260732, 22743137556, 22712410194, 22681076813, 22649135520, 22616584363,
  22583421527, 22549645039, 22515252556, 22480241985, 22444611091, 22408357436, 22371478747, 22333972413, 22295836045, 22257066835,
  22217662114, 22177619062, 22136934753, 22095606187, 22053630238, 22011003650, 21967723078, 21923785057, 21879185999, 21833922200,
  21787989790, 21741384895, 21694103344, 21646140804, 21597492772, 21548154562, 21498121294, 21447387884, 21395949023, 21343799170,
  21290932527, 21237343089, 21183024468, 21127969950, 21072172473, 21015624584, 20958318406, 20900245590, 20841397261, 20781763979,
  20721335596, 20660101198, 20598048988, 20535166130, 20471438561, 20406850706, 20341385132, 20275022021, 20207737532, 20140068679,
  20072013756, 20003571032, 19934738767, 19865576800, 19796112377, 19726251077, 19655991097, 19585326348, 19514259255, 19442787959,
  19370910580, 19298625217, 19225925563, 19152814069, 19079288774, 19005347697, 18930988836, 18856205645, 18780991495, 18705353428,
  18629298571, 18552806313, 18475869795, 18398505564, 18320706729, 18242475829, 18163834554, 18084747127, 18005206405, 17925214880,
  17844779979, 17763889497, 17682541005, 17600732033, 17518460104, 17435722698, 17352522370, 17268856570, 17184717546, 17100102641,
  17015014442, 16929450262, 16843418020, 16756904335, 16669890219, 16582383612, 16494381629, 16405974964, 16316989313, 16227504959,
  16137518888, 16047028043, 15956029326, 15864519596, 15772495669, 15679954314, 15586886354, 15493294372, 15399174997, 15304524808,
  15209340335, 15113618054, 15017348200, 14920533341, 14823169792, 14725253824, 14626781624, 14527742867, 14428140108, 14327969378,
  14227226618, 14125907715, 14024008489, 13921524692, 13818452004, 13714779106, 13610508466, 13505635541, 13400155707, 13294064259,
  13187356410, 13080115062, 12972408586, 12864055639, 12755065827, 12645418866, 12535109249, 12424146757, 12312510296, 12200194066,
  12087287177, 11973688429, 11859391635, 11744390512, 11628678615, 11512249381, 11395096125, 11277229136, 11158624244, 11039274319,
  10919172036, 10798327940, 10676716343, 10554329445, 10431177945, 10307234895, 10182549477, 10057074822, 9930782663, 9803663984,
  9675709495, 9546909687, 9417275658, 9286776484, 9155401870, 9023141261, 8889983763, 8755940672, 8620977958, 8485083749,
  8348245840, 8210485954, 8071774924, 7932047347, 7791343753, 7649637647, 7506891893, 7363132328, 7218298768, 7072426612,
  6925441438, 6777364420, 6628166737, 6477827536, 6326330875, 6173652446, 6019766735, 5864654808, 5708292989, 5550656735,
  5391722275, 5231457250, 5069857570, 4906867847, 4742456191, 4576588978, 4409230402, 4240342191, 4069884480, 3897813621,
  3724084085, 3548646422, 3371459059, 3192449992, 3011557265, 2828713670, 2643845481, 2456871772, 2267703842, 2076242805,
  1882382709, 1685991982, 1486929063, 1285031081, 1080107428, 871934150, 660237438, 444681932, 224840004, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 559 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 429 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 98386236 99148920 1000000 tailC_130_1024 429 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 284264576226 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    284264576226 * 762684 ^ 100 ≤ 1 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 559, (runPrimalTours 559 130 1024 100 (gsInitList180 559)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 559) (b := 130) (epsP := 1024) (s_sub_b := 429) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 98386236) (bp := 99148920) (p := 762684) (q := 1000000)
    (D := 1000000000) (A := 284264576226) (B := 1) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 559 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 390) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 559 170 44000 3 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 389) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 559 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 388) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 559 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 387) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 559 172 44000 8 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 387) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 559 172 44000 22 c171_out = c172_out := by
  have ha0 : runPrimalTours 559 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 559 172 44000 22 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 559 172 44000 t c171_out) (show (22 : Nat) = 14 + 8 from rfl)).trans
      ((runPrimalTours_add 559 172 44000 14 8 c171_out).trans
        ((congrArg (runPrimalTours 559 172 44000 8) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 559 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 559 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 166648603 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 559 W14_D_FIN W14_EPS_172 (runCone 559 w14OuterCone c172_out) = 166648603 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 166648603 D24 (1435289 * 1435289) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 559 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 559 559 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 559 559 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 559, (gsSchedUQ24_180 559 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 559 w14OuterStages = (runPrimalTours 559 172 W14_EPS_172 22 (runPrimalTours 559 171 W14_EPS_172 3 (runPrimalTours 559 170 W14_EPS_172 3 (runPrimalTours 559 169 W14_EPS_172 3 (runPrimalTours 559 130 W14_EPS_PRE 100 (gsInitList180 559)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 559 w14OuterStages = (runPrimalTours 559 172 44000 22 (runPrimalTours 559 171 44000 3 (runPrimalTours 559 170 44000 3 (runPrimalTours 559 169 44000 3 (runPrimalTours 559 130 1024 100 (gsInitList180 559)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 559, (runPrimalTours 559 169 44000 3 (runPrimalTours 559 130 1024 100 (gsInitList180 559))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 559, (runPrimalTours 559 170 44000 3 (runPrimalTours 559 169 44000 3 (runPrimalTours 559 130 1024 100 (gsInitList180 559)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  have h3 : ∀ r ≤ 559, (runPrimalTours 559 171 44000 3 (runPrimalTours 559 170 44000 3 (runPrimalTours 559 169 44000 3 (runPrimalTours 559 130 1024 100 (gsInitList180 559))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 22 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 559 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 559) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 559) (le_refl 559)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 559) (le_refl 559)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 166648603 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 559 W14_D_FIN W14_EPS_172
            (runCone 559 w14OuterCone (gsSchedUQ24_180 559 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 559 W14_D_FIN W14_EPS_172 (runCone 559 w14OuterCone c172_out) := hmono_n
      _ = 166648603 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((166648603 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1435289 * 1435289 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
