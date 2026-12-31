import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 554` Hermite Multiplier (`gamma = 1374142 / 10000 = 137.414200`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 170x7 -> 171x1 -> 172x23` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `165188066` (`gamma_exact = 137.412589 <= 137.414200`).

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
def W14_GAMMA_NUM : Nat := 1374142
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 170 7 W14_EPS_172
  , .primal 171 1 W14_EPS_172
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
[0, 1396816064, 2788580352, 4175292864, 5556953600, 6933562560, 8305119744, 9671625152, 11033078784, 12389480640,
  13740830720, 15087129024, 16428375552, 17764570304, 19095713280, 20421804480, 21742843904, 23058831552, 24369767424, 25675651520,
  26976483840, 28272264384, 29562993152, 30848670144, 32129295360, 33404868800, 34675390464, 35940860352, 37201278464, 38456644800,
  39706959360, 40952222144, 42192433152, 43427592384, 44657699840, 45882755520, 47102759424, 48317711552, 49527611904, 50732460480,
  51932257280, 53127002304, 54316695552, 55501337024, 56680926720, 57855464640, 59024950784, 60189385152, 61348767744, 62503098560,
  63652377600, 64796604864, 65935780352, 67069904064, 68198976000, 69322996160, 70441964544, 71555881152, 72664745984, 73768559040,
  74867320320, 75961029824, 77049687552, 78133293504, 79211847680, 80285350080, 81353800704, 82417199552, 83475546624, 84528841920,
  85577085440, 86620277184, 87658417152, 88691505344, 89719541760, 90742526400, 91760459264, 92773340352, 93781169664, 94783947200,
  95781672960, 96774346944, 97761969152, 98744539584, 99722058240, 100694525120, 101661940224, 102624303552, 103581615104, 104533874880,
  105481082880, 106423239104, 107360343552, 108292396224, 109219397120, 110141346240, 111058243584, 111970089152, 112876882944, 113778624960,
  114675315200, 115566953664, 116453540352, 117335075264, 118211558400, 119082989760, 119949369344, 120810697152, 121666973184, 122518197440,
  123364369920, 124205490624, 125041559552, 125872576704, 126698542080, 127519455680, 128335317504, 129146127552, 129951885824, 130752592320,
  131548247040, 132338849984, 133124401152, 133904900544, 134680348160, 135450744000, 136216088064, 136976380352, 137731620864, 138481809600,
  139226946560, 139967031744, 140702065152, 141432046784, 142156976640, 142876854720, 143591681024, 144301455552, 145006178304, 145705849280,
  146400468480, 147090035904, 147774551552, 148454015424, 149128427520, 149797787840, 150462096384, 151121353152, 151775558144, 152424711360,
  153068812800, 153707862464, 154341860352, 154970806464, 155594700800, 156213543360, 156827334144, 157436073152, 158039760384, 158638395840,
  159231979520, 159820511424, 160403991552, 160982419904, 161555796480, 162124121280, 162687394304, 163245615552, 163798785024, 164346902720,
  164889968640, 165427982784, 165960945152, 166488855744, 167011714560, 167529521600, 168042276864, 168549980352, 169052632064, 169550232000,
  170042780160, 170530276544, 171012721152, 171490113984, 171962455040, 172429744320, 172891981824, 173349167552, 173801301504, 174248383680,
  174690414080, 175127392704, 175559319552, 175986194624, 176408017920, 176824789440, 177236509184, 177643177152, 178044793344, 178441357760,
  178832870400, 179219331264, 179600740352, 179977097664, 180348403200, 180714656960, 181075858944, 181432009152, 181783107584, 182129154240,
  182470149120, 182806092224, 183136983552, 183462823104, 183783610880, 184099346880, 184410031104, 184715663552, 185016244224, 185311773120,
  185602250240, 185887675584, 186168049152, 186443370944, 186713640960, 186978859200, 187239025664, 187494140352, 187744203264, 187989214400,
  188229173760, 188464081344, 188693937152, 188918741184, 189138493440, 189353193920, 189562842624, 189767439552, 189966984704, 190161478080,
  190350919680, 190535309504, 190714647552, 190888933824, 191058168320, 191222351040, 191381481984, 191535561152, 191684588544, 191828564160,
  191967488000, 192101360064, 192230180352, 192353948864, 192472665600, 192586330560, 192694943744, 192798505152, 192897014784, 192990472640,
  193078878720, 193162233024, 193240535552, 193313786304, 193381985280, 193445132480, 193503227904, 193556271552, 193604263424, 193647203520,
  193685091840, 193717928384, 193745713152, 193768446144, 193786127360, 193798756800, 193806334464, 193808860352, 193806334464, 193798756800,
  193786127360, 193768446144, 193745713152, 193717928384, 193685091840, 193647203520, 193604263424, 193556271552, 193503227904, 193445132480,
  193381985280, 193313786304, 193240535552, 193162233024, 193078878720, 192990472640, 192897014784, 192798505152, 192694943744, 192586330560,
  192472665600, 192353948864, 192230180352, 192101360064, 191967488000, 191828564160, 191684588544, 191535561152, 191381481984, 191222351040,
  191058168320, 190888933824, 190714647552, 190535309504, 190350919680, 190161478080, 189966984704, 189767439552, 189562842624, 189353193920,
  189138493440, 188918741184, 188693937152, 188464081344, 188229173760, 187989214400, 187744203264, 187494140352, 187239025664, 186978859200,
  186713640960, 186443370944, 186168049152, 185887675584, 185602250240, 185311773120, 185016244224, 184715663552, 184410031104, 184099346880,
  183783610880, 183462823104, 183136983552, 182806092224, 182470149120, 182129154240, 181783107584, 181432009152, 181075858944, 180714656960,
  180348403200, 179977097664, 179600740352, 179219331264, 178832870400, 178441357760, 178044793344, 177643177152, 177236509184, 176824789440,
  176408017920, 175986194624, 175559319552, 175127392704, 174690414080, 174248383680, 173801301504, 173349167552, 172891981824, 172429744320,
  171962455040, 171490113984, 171012721152, 170530276544, 170042780160, 169550232000, 169052632064, 168549980352, 168042276864, 167529521600,
  167011714560, 166488855744, 165960945152, 165427982784, 164889968640, 164346902720, 163798785024, 163245615552, 162687394304, 162124121280,
  161555796480, 160982419904, 160403991552, 159820511424, 159231979520, 158638395840, 158039760384, 157436073152, 156827334144, 156213543360,
  155594700800, 154970806464, 154341860352, 153707862464, 153068812800, 152424711360, 151775558144, 151121353152, 150462096384, 149797787840,
  149128427520, 148454015424, 147774551552, 147090035904, 146400468480, 145705849280, 145006178304, 144301455552, 143591681024, 142876854720,
  142156976640, 141432046784, 140702065152, 139967031744, 139226946560, 138481809600, 137731620864, 136976380352, 136216088064, 135450744000,
  134680348160, 133904900544, 133124401152, 132338849984, 131548247040, 130752592320, 129951885824, 129146127552, 128335317504, 127519455680,
  126698542080, 125872576704, 125041559552, 124205490624, 123364369920, 122518197440, 121666973184, 120810697152, 119949369344, 119082989760,
  118211558400, 117335075264, 116453540352, 115566953664, 114675315200, 113778624960, 112876882944, 111970089152, 111058243584, 110141346240,
  109219397120, 108292396224, 107360343552, 106423239104, 105481082880, 104533874880, 103581615104, 102624303552, 101661940224, 100694525120,
  99722058240, 98744539584, 97761969152, 96774346944, 95781672960, 94783947200, 93781169664, 92773340352, 91760459264, 90742526400,
  89719541760, 88691505344, 87658417152, 86620277184, 85577085440, 84528841920, 83475546624, 82417199552, 81353800704, 80285350080,
  79211847680, 78133293504, 77049687552, 75961029824, 74867320320, 73768559040, 72664745984, 71555881152, 70441964544, 69322996160,
  68198976000, 67069904064, 65935780352, 64796604864, 63652377600, 62503098560, 61348767744, 60189385152, 59024950784, 57855464640,
  56680926720, 55501337024, 54316695552, 53127002304, 51932257280, 50732460480, 49527611904, 48317711552, 47102759424, 45882755520,
  44657699840, 43427592384, 42192433152, 40952222144, 39706959360, 38456644800, 37201278464, 35940860352, 34675390464, 33404868800,
  32129295360, 30848670144, 29562993152, 28272264384, 26976483840, 25675651520, 24369767424, 23058831552, 21742843904, 20421804480,
  19095713280, 17764570304, 16428375552, 15087129024, 13740830720, 12389480640, 11033078784, 9671625152, 8305119744, 6933562560,
  5556953600, 4175292864, 2788580352, 1396816064, 0]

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
[0, 199971257, 399223067, 597755437, 795568375, 992661889, 1189035987, 1384690678, 1579625969, 1773841869,
  1967338385, 2160115526, 2352173299, 2543511712, 2734130773, 2924030489, 3113210867, 3301671914, 3489413636, 3676436040,
  3862739132, 4048322917, 4233187400, 4417332585, 4600758476, 4783465077, 4965452389, 5146720415, 5327269155, 5507098609,
  5686208776, 5864599654, 6042271240, 6219223529, 6395456516, 6570970193, 6745764552, 6919839583, 7093195273, 7265831609,
  7437748576, 7608946158, 7779424336, 7949183093, 8118222408, 8286542262, 8454142633, 8621023501, 8787184843, 8952626637,
  9117348861, 9281351492, 9444634508, 9607197886, 9769041604, 9930165641, 10090569974, 10250254583, 10409219447, 10567464546,
  10724989861, 10881795373, 11037881064, 11193246918, 11347892918, 11501819049, 11655025298, 11807511651, 11959278096, 12110324623,
  12260651222, 12410257885, 12559144605, 12707311377, 12854758195, 13001485057, 13147491961, 13292778907, 13437345896, 13581192930,
  13724320014, 13866727153, 14008414354, 14149381626, 14289628979, 14429156425, 14567963976, 14706051648, 14843419457, 14980067420,
  15115995556, 15251203886, 15385692432, 15519461217, 15652510266, 15784839604, 15916449259, 16047339259, 16177509633, 16306960412,
  16435691627, 16563703311, 16690995498, 16817568222, 16943421518, 17068555422, 17192969972, 17316665204, 17439641157, 17561897870,
  17683435381, 17804253730, 17924352956, 18043733100, 18162394201, 18280336299, 18397559434, 18514063645, 18629848972, 18744915454,
  18859263129, 18972892035, 19085802210, 19197993689, 19309466508, 19420220700, 19530256299, 19639573336, 19748171841, 19856051843,
  19963213368, 20069656440, 20175381082, 20280387314, 20384675154, 20488244617, 20591095715, 20693228457, 20794642849, 20895338894,
  20995316591, 21094575934, 21193116915, 21290939521, 21388043734, 21484429531, 21580096884, 21675045760, 21769276121, 21862787922,
  21955581111, 22047655631, 22139011417, 22229648397, 22319566491, 22408765610, 22497245658, 22585006528, 22672048104, 22758370260,
  22843972859, 22928855752, 23013018778, 23096461762, 23179184515, 23261186833, 23342468496, 23423029265, 23502868921, 23581987261,
  23660384101, 23738059272, 23815012622, 23891244014, 23966753332, 24041540471, 24115605340, 24188947863, 24261567978, 24333465636,
  24404640802, 24475093454, 24544823582, 24613831188, 24682116285, 24749678899, 24816519066, 24882636832, 24948032254, 25012705398,
  25076656341, 25139885167, 25202391970, 25264176852, 25325239923, 25385581300, 25445201108, 25504099479, 25562276552, 25619732471,
  25676467386, 25732481453, 25787774834, 25842347694, 25896200203, 25949332535, 26001744868, 26053437384, 26104410273, 26154663736,
  26204197977, 26253013200, 26301109611, 26348487416, 26395146822, 26441088034, 26486311257, 26530816701, 26574604574, 26617675082,
  26660028428, 26701664814, 26742584437, 26782787491, 26822274168, 26861044655, 26899099135, 26936437787, 26973060783, 27008968292,
  27044160476, 27078637492, 27112399489, 27145446613, 27177779003, 27209396790, 27240300097, 27270489037, 27299963714, 27328724224,
  27356770652, 27384103072, 27410721546, 27436626126, 27461816853, 27486293754, 27510056843, 27533106120, 27555441574, 27577063180,
  27597970894, 27618164659, 27637644401, 27656410027, 27674461430, 27691798481, 27708421036, 27724328928, 27739521971, 27753999959,
  27767762662, 27780809828, 27793141182, 27804756424, 27815655228, 27825837242, 27835302087, 27844049354, 27852078605, 27859389373,
  27865981157, 27871853424, 27877005604, 27881437091, 27885147240, 27888135367, 27890400744, 27891942601, 27892760120, 27892852436,
  27892218632, 27890857738, 27888768724, 27885950502, 27882401918, 27878121749, 27873108699, 27867361394, 27860878375, 27853658090,
  27845698888, 27836999009, 27827556570, 27817369555, 27806435794, 27794752944, 27782318449, 27769134432, 27755203061, 27740526384,
  27725106288, 27708944705, 27692043531, 27674405345, 27656031366, 27636923419, 27617083294, 27596512744, 27575213483, 27553187188,
  27530435499, 27506960019, 27482762268, 27457843774, 27432206026, 27405850478, 27378778544, 27350991601, 27322490939, 27293277860,
  27263353626, 27232719462, 27201376553, 27169325996, 27136568899, 27103106331, 27068939322, 27034068862, 26998495902, 26962221353,
  26925246084, 26887570873, 26849196509, 26810123740, 26770353274, 26729885777, 26688721873, 26646862819, 26604310388, 26561064944,
  26517126923, 26472496602, 26427174213, 26381160061, 26334454287, 26287056986, 26238968938, 26190190139, 26140720537, 26090560032,
  26039708476, 25988165671, 25935931369, 25883005404, 25829387425, 25775077029, 25720073759, 25664377243, 25607986915, 25550902154,
  25493122424, 25434646988, 25375475492, 25315607224, 25255041261, 25193776618, 25131812245, 25069147028, 25005779946, 24941709750,
  24876935119, 24811454663, 24745266919, 24678370521, 24610763853, 24542445219, 24473412843, 24403665131, 24333200275, 24262015979,
  24190110277, 24117481014, 24044125766, 23970042326, 23895228043, 23819680557, 23743396955, 23666374509, 23588610290, 23510101232,
  23430844171, 23350835779, 23270072559, 23188550895, 23106267017, 23023216995, 22939396747, 22854801975, 22769428381, 22683271277,
  22596325763, 22508586722, 22420048799, 22330706387, 22240553617, 22149584329, 22057792061, 21965170022, 21871711154, 21777407901,
  21682252288, 21586235888, 21489349772, 21391584459, 21292929861, 21193375210, 21092909008, 20991518837, 20889191290, 20785911817,
  20681664522, 20576431918, 20470194564, 20362930616, 20254615163, 20145218508, 20035346205, 19925006176, 19814185042, 19702863819,
  19591050448, 19478742048, 19366029315, 19252737948, 19138948234, 19024657160, 18909861674, 18794558680, 18678745041, 18562417574,
  18445573054, 18328202305, 18210307915, 18091886516, 17972934690, 17853448970, 17733425837, 17612855528, 17491740616, 17370077420,
  17247862214, 17125091190, 17001754025, 16877853279, 16753384988, 16628345097, 16502729497, 16376534013, 16249754401, 16122386345,
  15994418532, 15865853434, 15736686513, 15606913150, 15476528645, 15345528217, 15213994772, 15081996688, 14949352627, 14816072201,
  14682135131, 14547535916, 14412284344, 14276359327, 14139755072, 14002560695, 13864675004, 13726091818, 13586804861, 13446807695,
  13306093765, 13164656394, 13022505879, 12879618057, 12735985807, 12591601813, 12446476630, 12300584577, 12153917865, 12006487202,
  11858265650, 11709302402, 11559550599, 11408981985, 11257587555, 11105358031, 10952283917, 10798376323, 10643604338, 10487957680,
  10331425809, 10173997844, 10015685097, 9856453554, 9696291358, 9535186321, 9373160185, 9210183800, 9046191783, 8881224682,
  8715256025, 8548248697, 8380228557, 8211135445, 8041004785, 7869762182, 7697428837, 7523975958, 7349382722, 7173633219,
  6996703176, 6818567116, 6639206142, 6458596619, 6276714047, 6093534702, 5909026273, 5723184724, 5535954724, 5347304444,
  5157200326, 4965606636, 4772485179, 4577796175, 4381496069, 4183539436, 3983876937, 3782467126, 3579238139, 3374128178,
  3167070214, 2957990725, 2746809022, 2533436680, 2317775137, 2099718833, 1879136673, 1655887692, 1429809788, 1200713375,
  968375932, 732525799, 492831198, 248871662, 0]

private def eVec130 : List Nat :=
[0, 8132746, 16242003, 24327565, 32389225, 40426777, 48440020, 56428750, 64392768, 72331873,
  80245869, 88134559, 95997747, 103835241, 111646847, 119432377, 127191639, 134924446, 142630611, 150309950,
  157962278, 165587414, 173185176, 180755385, 188297863, 195812432, 203298919, 210757149, 218186950, 225588150,
  232960580, 240304072, 247618459, 254903576, 262159258, 269385344, 276581672, 283748081, 290884415, 297990516,
  305066228, 312111398, 319125872, 326109500, 333062132, 339983620, 346873817, 353732577, 360559757, 367355214,
  374118808, 380850399, 387549850, 394217024, 400851786, 407454003, 414023543, 420560276, 427064074, 433534808,
  439972354, 446376588, 452747386, 459084628, 465388194, 471657966, 477893828, 484095665, 490263363, 496396811,
  502495899, 508560518, 514590560, 520585920, 526546494, 532472180, 538362876, 544218483, 550038903, 555824039,
  561573797, 567288084, 572966807, 578609877, 584217204, 589788701, 595324283, 600823866, 606287366, 611714702,
  617105795, 622460567, 627778941, 633060841, 638306194, 643514928, 648686972, 653822256, 658920713, 663982276,
  669006881, 673994464, 678944962, 683858317, 688734467, 693573356, 698374928, 703139127, 707865900, 712555194,
  717206961, 721821149, 726397712, 730936602, 735437775, 739901187, 744326796, 748714560, 753064441, 757376399,
  761650398, 765886402, 770084377, 774244290, 778366109, 782449804, 786495345, 790502706, 794471858, 798402779,
  802295442, 806149826, 809965908, 813743670, 817483092, 821184155, 824846845, 828471144, 832057040, 835604520,
  839113570, 842584182, 846016346, 849410053, 852765297, 856082071, 859360371, 862600194, 865801536, 868964397,
  872088777, 875174675, 878222095, 881231039, 884201511, 887133517, 890027063, 892882156, 895698805, 898477019,
  901216809, 903918185, 906581161, 909205751, 911791968, 914339828, 916849347, 919320544, 921753437, 924148049,
  926504401, 928822521, 931102434, 933344170, 935547760, 937713236, 939840633, 941929987, 943981335, 945994717,
  947970174, 949907749, 951807486, 953669431, 955493632, 957280137, 959028996, 960740262, 962413987, 964050227,
  965649038, 967210476, 968734601, 970221472, 971671152, 973083702, 974459186, 975797670, 977099220, 978363903,
  979591787, 980782943, 981937441, 983055352, 984136751, 985181711, 986190306, 987162614, 988098710, 988998673,
  989862582, 990690517, 991482558, 992238786, 992959285, 993644138, 994293428, 994907242, 995485664, 996028781,
  996536680, 997009450, 997447180, 997849958, 998217875, 998551022, 998849490, 999113372, 999342760, 999537749,
  999698431, 999824902, 999917256, 999975590, 1000000000, 999990583, 999947435, 999870656, 999760343, 999616594,
  999439511, 999229191, 998985736, 998709246, 998399822, 998057565, 997682577, 997274961, 996834819, 996362253,
  995857368, 995320267, 994751053, 994149831, 993516705, 992851780, 992155161, 991426954, 990667264, 989876197,
  989053859, 988200356, 987315794, 986400282, 985453924, 984476829, 983469104, 982430856, 981362193, 980263222,
  979134052, 977974790, 976785545, 975566424, 974317537, 973038991, 971730896, 970393360, 969026491, 967630398,
  966205191, 964750979, 963267869, 961755972, 960215395, 958646249, 957048643, 955422685, 953768484, 952086150,
  950375792, 948637519, 946871439, 945077662, 943256298, 941407454, 939531240, 937627866, 935697541, 933740473,
  931756867, 929746928, 927710858, 925648857, 923561126, 921447863, 919309263, 917145521, 914956832, 912743387,
  910505376, 908242989, 905956412, 903645833, 901311435, 898953402, 896571915, 894167155, 891739302, 889288532,
  886815022, 884318947, 881800480, 879259795, 876697061, 874112448, 871506124, 868878257, 866229013, 863558555,
  860867047, 858154650, 855421527, 852667835, 849893733, 847099379, 844284927, 841450533, 838596350, 835722530,
  832829224, 829916582, 826984753, 824033885, 821064123, 818075614, 815068501, 812042927, 808999035, 805936966,
  802856859, 799758853, 796643085, 793509693, 790358812, 787190576, 784005119, 780802574, 777583071, 774346742,
  771093716, 767824120, 764538084, 761235732, 757917191, 754582585, 751232038, 747865672, 744483609, 741085970,
  737672875, 734244442, 730800789, 727342034, 723868293, 720379680, 716876311, 713358299, 709825757, 706278796,
  702717527, 699142060, 695552504, 691948969, 688331561, 684700387, 681055553, 677397164, 673725325, 670040138,
  666341707, 662630133, 658905518, 655167961, 651417563, 647654422, 643878636, 640090302, 636289517, 632476377,
  628650977, 624813411, 620963772, 617102154, 613228649, 609343348, 605446341, 601537719, 597617572, 593685987,
  589743054, 585788858, 581823487, 577847027, 573859563, 569861180, 565851962, 561831991, 557801351, 553760124,
  549708392, 545646234, 541573731, 537490964, 533398010, 529294949, 525191888, 521088827, 516985766, 512882705,
  508779644, 504676583, 500573522, 496470461, 492367400, 488264339, 484161278, 480058217, 475955156, 471852095,
  467749034, 463645973, 459542912, 455439851, 451336790, 447233729, 443130668, 439027607, 434924546, 430821485,
  426718424, 422615363, 418512302, 414409241, 410306180, 406203119, 402100058, 397996997, 393893936, 389790875,
  385687814, 381584753, 377481692, 373378631, 369275570, 365172509, 361069448, 356966387, 352863326, 348760265,
  344657204, 340554143, 336451082, 332348021, 328244960, 324141898, 320038836, 315935774, 311832712, 307729650,
  303626588, 299523526, 295420464, 291317402, 287214340, 283111278, 279008216, 274905154, 270802092, 266699030,
  262595968, 258492906, 254389844, 250286782, 246183720, 242080658, 237977596, 233874534, 229771472, 225668410,
  221565348, 217462286, 213359224, 209256162, 205153100, 201050038, 196946976, 192843914, 188740852, 184637790,
  180534728, 176431666, 172328604, 168225542, 164122480, 160019418, 155916356, 151813294, 147710232, 143607170,
  139504108, 135401046, 131297984, 127194922, 123091860, 118988798, 114885736, 110782674, 106679612, 102576550,
  98473488, 94370426, 90267364, 86164302, 82061240, 77958178, 73855116, 69752054, 65648992, 61545930,
  57442868, 53339806, 49236744, 45133682, 41030620, 36927558, 32824496, 28721434, 24618372, 20515310,
  16412248, 12309186, 8206124, 4103062, 0]

private def u130 : List Nat :=
[0, 199971258, 399223068, 597755438, 795568376, 992661890, 1189035988, 1384690679, 1579625970, 1773841870,
  1967338386, 2160115527, 2352173300, 2543511713, 2734130774, 2924030490, 3113210868, 3301671915, 3489413637, 3676436041,
  3862739133, 4048322918, 4233187401, 4417332586, 4600758477, 4783465078, 4965452390, 5146720416, 5327269156, 5507098610,
  5686208777, 5864599655, 6042271241, 6219223530, 6395456517, 6570970194, 6745764553, 6919839584, 7093195274, 7265831610,
  7437748577, 7608946159, 7779424337, 7949183094, 8118222409, 8286542263, 8454142634, 8621023502, 8787184844, 8952626638,
  9117348862, 9281351493, 9444634509, 9607197887, 9769041605, 9930165642, 10090569975, 10250254584, 10409219448, 10567464547,
  10724989862, 10881795374, 11037881065, 11193246919, 11347892919, 11501819050, 11655025299, 11807511652, 11959278097, 12110324624,
  12260651223, 12410257886, 12559144606, 12707311378, 12854758196, 13001485058, 13147491962, 13292778908, 13437345897, 13581192931,
  13724320015, 13866727154, 14008414355, 14149381627, 14289628980, 14429156426, 14567963977, 14706051649, 14843419458, 14980067421,
  15115995557, 15251203887, 15385692433, 15519461218, 15652510267, 15784839605, 15916449260, 16047339260, 16177509634, 16306960413,
  16435691628, 16563703312, 16690995499, 16817568223, 16943421519, 17068555423, 17192969973, 17316665205, 17439641158, 17561897871,
  17683435382, 17804253731, 17924352957, 18043733101, 18162394202, 18280336300, 18397559435, 18514063646, 18629848973, 18744915455,
  18859263130, 18972892036, 19085802211, 19197993690, 19309466509, 19420220701, 19530256300, 19639573337, 19748171842, 19856051844,
  19963213369, 20069656441, 20175381083, 20280387315, 20384675155, 20488244618, 20591095716, 20693228458, 20794642850, 20895338895,
  20995316592, 21094575935, 21193116916, 21290939522, 21388043735, 21484429532, 21580096885, 21675045761, 21769276122, 21862787923,
  21955581112, 22047655632, 22139011418, 22229648398, 22319566492, 22408765611, 22497245659, 22585006529, 22672048105, 22758370261,
  22843972860, 22928855753, 23013018779, 23096461763, 23179184516, 23261186834, 23342468497, 23423029266, 23502868922, 23581987262,
  23660384102, 23738059273, 23815012623, 23891244015, 23966753333, 24041540472, 24115605341, 24188947864, 24261567979, 24333465637,
  24404640803, 24475093455, 24544823583, 24613831189, 24682116286, 24749678900, 24816519067, 24882636833, 24948032255, 25012705399,
  25076656342, 25139885168, 25202391971, 25264176853, 25325239924, 25385581301, 25445201109, 25504099480, 25562276553, 25619732472,
  25676467387, 25732481454, 25787774835, 25842347695, 25896200204, 25949332536, 26001744869, 26053437385, 26104410274, 26154663737,
  26204197978, 26253013201, 26301109612, 26348487417, 26395146823, 26441088035, 26486311258, 26530816702, 26574604575, 26617675083,
  26660028429, 26701664815, 26742584438, 26782787492, 26822274169, 26861044656, 26899099136, 26936437788, 26973060784, 27008968293,
  27044160477, 27078637493, 27112399490, 27145446614, 27177779004, 27209396791, 27240300098, 27270489038, 27299963715, 27328724225,
  27356770653, 27384103073, 27410721547, 27436626127, 27461816854, 27486293755, 27510056844, 27533106121, 27555441575, 27577063181,
  27597970895, 27618164660, 27637644402, 27656410028, 27674461431, 27691798482, 27708421037, 27724328929, 27739521972, 27753999960,
  27767762663, 27780809829, 27793141183, 27804756425, 27815655229, 27825837243, 27835302088, 27844049355, 27852078606, 27859389374,
  27865981158, 27871853425, 27877005605, 27881437092, 27885147241, 27888135368, 27890400745, 27891942602, 27892760121, 27892852437,
  27892218633, 27890857739, 27888768725, 27885950503, 27882401919, 27878121750, 27873108700, 27867361395, 27860878376, 27853658091,
  27845698889, 27836999010, 27827556571, 27817369556, 27806435795, 27794752945, 27782318450, 27769134433, 27755203062, 27740526385,
  27725106289, 27708944706, 27692043532, 27674405346, 27656031367, 27636923420, 27617083295, 27596512745, 27575213484, 27553187189,
  27530435500, 27506960020, 27482762269, 27457843775, 27432206027, 27405850479, 27378778545, 27350991602, 27322490940, 27293277861,
  27263353627, 27232719463, 27201376554, 27169325997, 27136568900, 27103106332, 27068939323, 27034068863, 26998495903, 26962221354,
  26925246085, 26887570874, 26849196510, 26810123741, 26770353275, 26729885778, 26688721874, 26646862820, 26604310389, 26561064945,
  26517126924, 26472496603, 26427174214, 26381160062, 26334454288, 26287056987, 26238968939, 26190190140, 26140720538, 26090560033,
  26039708477, 25988165672, 25935931370, 25883005405, 25829387426, 25775077030, 25720073760, 25664377244, 25607986916, 25550902155,
  25493122425, 25434646989, 25375475493, 25315607225, 25255041262, 25193776619, 25131812246, 25069147029, 25005779947, 24941709751,
  24876935120, 24811454664, 24745266920, 24678370522, 24610763854, 24542445220, 24473412844, 24403665132, 24333200276, 24262015980,
  24190110278, 24117481015, 24044125767, 23970042327, 23895228044, 23819680558, 23743396956, 23666374510, 23588610291, 23510101233,
  23430844172, 23350835780, 23270072560, 23188550896, 23106267018, 23023216996, 22939396748, 22854801976, 22769428382, 22683271278,
  22596325764, 22508586723, 22420048800, 22330706388, 22240553618, 22149584330, 22057792062, 21965170023, 21871711155, 21777407902,
  21682252289, 21586235889, 21489349773, 21391584460, 21292929862, 21193375211, 21092909009, 20991518838, 20889191291, 20785911818,
  20681664523, 20576431919, 20470194565, 20362930617, 20254615164, 20145218509, 20035346206, 19925006177, 19814185043, 19702863820,
  19591050449, 19478742049, 19366029316, 19252737949, 19138948235, 19024657161, 18909861675, 18794558681, 18678745042, 18562417575,
  18445573055, 18328202306, 18210307916, 18091886517, 17972934691, 17853448971, 17733425838, 17612855529, 17491740617, 17370077421,
  17247862215, 17125091191, 17001754026, 16877853280, 16753384989, 16628345098, 16502729498, 16376534014, 16249754402, 16122386346,
  15994418533, 15865853435, 15736686514, 15606913151, 15476528646, 15345528218, 15213994773, 15081996689, 14949352628, 14816072202,
  14682135132, 14547535917, 14412284345, 14276359328, 14139755073, 14002560696, 13864675005, 13726091819, 13586804862, 13446807696,
  13306093766, 13164656395, 13022505880, 12879618058, 12735985808, 12591601814, 12446476631, 12300584578, 12153917866, 12006487203,
  11858265651, 11709302403, 11559550600, 11408981986, 11257587556, 11105358032, 10952283918, 10798376324, 10643604339, 10487957681,
  10331425810, 10173997845, 10015685098, 9856453555, 9696291359, 9535186322, 9373160186, 9210183801, 9046191784, 8881224683,
  8715256026, 8548248698, 8380228558, 8211135446, 8041004786, 7869762183, 7697428838, 7523975959, 7349382723, 7173633220,
  6996703177, 6818567117, 6639206143, 6458596620, 6276714048, 6093534703, 5909026274, 5723184725, 5535954725, 5347304445,
  5157200327, 4965606637, 4772485180, 4577796176, 4381496070, 4183539437, 3983876938, 3782467127, 3579238140, 3374128179,
  3167070215, 2957990726, 2746809023, 2533436681, 2317775138, 2099718834, 1879136674, 1655887693, 1429809789, 1200713376,
  968375933, 732525800, 492831199, 248871663, 0]

private def c170_out : List Nat :=
[0, 168233270, 335864233, 502892867, 669319149, 835143055, 1000364561, 1164983640, 1329000266, 1492414410,
  1655226042, 1817435131, 1979041645, 2140045549, 2300446807, 2460245382, 2619441234, 2778034321, 2936024600, 3093412025,
  3250196548, 3406378118, 3561956682, 3716932185, 3871304568, 4025073769, 4178239724, 4330802366, 4482761623, 4634117421,
  4784869681, 4935018322, 5084563257, 5233504397, 5381841646, 5529574905, 5676704070, 5823229031, 5969149673, 6114465876,
  6259177514, 6403284454, 6546786556, 6689683674, 6831975653, 6973662331, 7114743538, 7255219093, 7395088825, 7534352574,
  7673010189, 7811061534, 7948506480, 8085344907, 8221576703, 8357201765, 8492219999, 8626631318, 8760435642, 8893632901,
  9026223031, 9158205975, 9289581684, 9420350117, 9550511239, 9680065021, 9809011441, 9937350484, 10065082141, 10192206409,
  10318723291, 10444632796, 10569934939, 10694629741, 10818717230, 10942197437, 11065070400, 11187336160, 11308994765, 11430046266,
  11550490719, 11670328185, 11789558728, 11908182417, 12026199325, 12143609528, 12260413107, 12376610145, 12492200730, 12607184954,
  12721562910, 12835334696, 12948500412, 13061060160, 13173014048, 13284362185, 13395104680, 13505241647, 13614773200, 13723699456,
  13832020533, 13939736553, 14046847637, 14153353909, 14259255493, 14364552516, 14469245104, 14573333385, 14676817489, 14779697544,
  14881973680, 14983646027, 15084714716, 15185179877, 15285041640, 15384300136, 15482955494, 15581007844, 15678457314, 15775304032,
  15871548125, 15967189720, 16062228941, 16156665912, 16250500754, 16343733588, 16436364533, 16528393705, 16619821222, 16710647205,
  16800871773, 16890495040, 16979517119, 17067938119, 17155758145, 17242977300, 17329595681, 17415613385, 17501030506, 17585847131,
  17670063345, 17753679227, 17836694850, 17919110284, 18000925592, 18082140833, 18162756061, 18242771322, 18322186658, 18401002104,
  18479217688, 18556833434, 18633849358, 18710265470, 18786081774, 18861298267, 18935914937, 19009931765, 19083348724, 19156165778,
  19228382882, 19299999984, 19371017021, 19441433921, 19511250604, 19580466978, 19649082941, 19717098381, 19784513177, 19851327195,
  19917540290, 19983152306, 20048163073, 20112572409, 20176380120, 20239585998, 20302189822, 20364191356, 20425590350, 20486386538,
  20546579640, 20606169359, 20665155383, 20723537380, 20781315003, 20838487886, 20895055643, 20951017870, 21006374142, 21061124013,
  21115267017, 21168802664, 21221730440, 21274049808, 21325760204, 21376861038, 21427351692, 21477231518, 21526499840, 21575155949,
  21623199103, 21670628523, 21717443396, 21763642867, 21809226041, 21854191978, 21898539691, 21942268144, 21985376247, 22027862850,
  22069726742, 22110966642, 22151581193, 22191568954, 22230928389, 22269657854, 22307755572, 22345222978, 22382061489, 22418272864,
  22453859013, 22488821280, 22523160989, 22556879421, 22589977865, 22622457589, 22654319845, 22685565864, 22716196835, 22746213952,
  22775618393, 22804411316, 22832593860, 22860167120, 22887132145, 22913490019, 22939241862, 22964388666, 22988931376, 23012871030,
  23036208619, 23058945143, 23081081724, 23102619266, 23123558627, 23143900673, 23163646310, 23182796367, 23201351653, 23219312957,
  23236681051, 23253456685, 23269640622, 23285233604, 23300236324, 23314649455, 23328473680, 23341709664, 23354358114, 23366419654,
  23377894793, 23388784083, 23399088056, 23408807775, 23417943271, 23426495047, 23434463585, 23441849347, 23448652773, 23454874283,
  23460514276, 23465573128, 23470051160, 23473948706, 23477266079, 23480003569, 23482161444, 23483739950, 23484739274, 23485159617,
  23485001157, 23484264050, 23482948427, 23481054359, 23478581930, 23475531202, 23471902212, 23467694972, 23462909470, 23457545669,
  23451603506, 23445082853, 23437983597, 23430305598, 23422048691, 23413212683, 23403797355, 23393802977, 23383230218, 23372078678,
  23360348016, 23348037772, 23335147458, 23321676645, 23307624784, 23292991294, 23277776122, 23261978620, 23245598107, 23228633869,
  23211085159, 23192951196, 23174231163, 23154924309, 23135029746, 23114546548, 23093473752, 23071810462, 23049555638, 23026708198,
  23003267131, 22979231273, 22954599755, 22929371439, 22903545026, 22877119173, 22850092489, 22822463536, 22794230950, 22765393193,
  22735948674, 22705895752, 22675232729, 22643957984, 22612069707, 22579566027, 22546445013, 22512704873, 22478343653, 22443359028,
  22407748923, 22371511121, 22334643198, 22297142897, 22259007621, 22220234995, 22180822221, 22140766643, 22100065449, 22058715722,
  22016714469, 21974058570, 21930744775, 21886769740, 21842130003, 21796821977, 21750841957, 21704186069, 21656850438, 21608830885,
  21560123070, 21510722478, 21460624412, 21409823977, 21358316073, 21306095372, 21253156309, 21199493063, 21145099601, 21089969503,
  21034096021, 20977472053, 20920090104, 20861942247, 20803020080, 20743314670, 20682816511, 20621515381, 20559400284, 20496459331,
  20432679583, 20368046857, 20302545446, 20236157760, 20168863799, 20100639493, 20032027386, 19963025738, 19893694388, 19824060582,
  19754029899, 19683600536, 19612766404, 19541529928, 19469889249, 19397842487, 19325387741, 19252518704, 19179237827, 19105543149,
  19031432689, 18956904445, 18881951871, 18806568338, 18730760888, 18654536648, 18577875007, 18500769106, 18423235492, 18345267274,
  18266866991, 18188056333, 18108799523, 18029089418, 17948928510, 17868324226, 17787264361, 17705746485, 17623768130, 17541326818,
  17458420029, 17375050318, 17291215135, 17206906727, 17122122438, 17036864856, 16951131293, 16864929668, 16778246600, 16691063101,
  16603387111, 16515215745, 16426639697, 16337484663, 16247830926, 16157675471, 16067015243, 15975847143, 15884168030, 15791974719,
  15699263981, 15606026638, 15512265273, 15417976515, 15323156943, 15227803087, 15131911423, 15035472186, 14938487944, 14840955012,
  14742869661, 14644228078, 14545019938, 14445247796, 14344907683, 14243995540, 14142507254, 14040438645, 13937785465, 13834543394,
  13730701113, 13626261090, 13521218782, 13415569565, 13309308734, 13202431502, 13095020771, 12987144912, 12878622582, 12769463387,
  12659647042, 12549168042, 12438036167, 12326230323, 12213744709, 12100668437, 11986900306, 11872434129, 11757263623, 11641382343,
  11524783726, 11407461087, 11289424715, 11170650440, 11051131132, 10930859466, 10809845987, 10688065007, 10565508726, 10442187843,
  10318075410, 10193220609, 10067576571, 9941115029, 9813826967, 9685703095, 9556733904, 9426930492, 9296261935, 9164717938,
  9032287946, 8898961065, 8764748591, 8629616494, 8493552902, 8356545609, 8218616340, 8079735927, 7939838967, 7798965990,
  7657090501, 7514175364, 7370246416, 7225243473, 7079201934, 6932047377, 6783800976, 6634433910, 6483925326, 6332259282,
  6179411470, 6025356376, 5870075066, 5713543864, 5555738227, 5396634384, 5236199976, 5074430912, 4911271806, 4746690767,
  4580654171, 4413126212, 4244068618, 4073441524, 3901201282, 3727302363, 3551695317, 3374338571, 3195160121, 3014098011,
  2831085033, 2646047461, 2458904369, 2269567056, 2077936636, 1883907157, 1687347047, 1488114745, 1286047380, 1080954343,
  872611682, 660745587, 445020698, 225009387, 0]

private def c171_out : List Nat :=
[0, 167365590, 334132614, 500301055, 665870895, 830842116, 995214697, 1158988617, 1322163853, 1484740381,
  1646718176, 1808097210, 1968877454, 2129058878, 2288641450, 2447625135, 2606009896, 2763795695, 2920982491, 3077570240,
  3233558897, 3388948414, 3543738740, 3697929820, 3851521598, 4004514014, 4156907004, 4308700502, 4459894438, 4610488737,
  4760483322, 4909878111, 5058673017, 5206867950, 5354462814, 5501457509, 5647851929, 5793645963, 5938839495, 6083432401,
  6227424553, 6370815815, 6513606043, 6655795087, 6797382788, 6938368979, 7078753483, 7218536133, 7357716770, 7496295248,
  7634271432, 7771645195, 7908416420, 8044584997, 8180150825, 8315113810, 8449473867, 8583230917, 8716384891, 8848935725,
  8980883364, 9112227759, 9242968869, 9373106658, 9502641097, 9631572165, 9759899845, 9887624128, 10014745010, 10141262493,
  10267176585, 10392487300, 10517194657, 10641298682, 10764799405, 10887696861, 11009991090, 11131682136, 11252770049, 11373254883,
  11493136695, 11612415547, 11731091504, 11849164637, 11966635019, 12083502727, 12199767842, 12315430447, 12430490630, 12544948482,
  12658804096, 12772057567, 12884708995, 12996758483, 13108206135, 13219052056, 13329296355, 13438939142, 13547980530, 13656420632,
  13764259563, 13871497441, 13978134385, 14084170513, 14189605947, 14294440808, 14398675219, 14502309303, 14605343184, 14707776986,
  14809610833, 14910844850, 15011479161, 15111513891, 15210949164, 15309785104, 15408021833, 15505659475, 15602698151, 15699137982,
  15794979088, 15890221587, 15984865597, 16078911232, 16172358607, 16265207833, 16357459021, 16449112282, 16540167730, 16630625476,
  16720485629, 16809748294, 16898413574, 16986481566, 17073952366, 17160826065, 17247102753, 17332782516, 17417865435, 17502351587,
  17586241044, 17669533873, 17752230136, 17834329889, 17915833184, 17996740067, 18077050578, 18156764751, 18235882614, 18314404188,
  18392329490, 18469658528, 18546391305, 18622527818, 18698068057, 18773012003, 18847359629, 18921110901, 18994265776, 19066824203,
  19138786122, 19210151463, 19280920147, 19351092085, 19420667180, 19489645323, 19558026395, 19625810267, 19692996799, 19759585839,
  19825577223, 19890970776, 19955766308, 20019963619, 20083562494, 20146562705, 20208964010, 20270766152, 20331968859, 20392571844,
  20452574805, 20511977421, 20570779357, 20628980258, 20686579751, 20743577446, 20799972932, 20855765779, 20910955535, 20965541728,
  21019523862, 21072901419, 21125673855, 21177840602, 21229401065, 21280354620, 21330700616, 21380438371, 21429567171, 21478086270,
  21525994886, 21573292201, 21619977356, 21666049453, 21711507548, 21756350652, 21800577725, 21844187674, 21887179348, 21929551533,
  21971302946, 22012432230, 22052937943, 22092818548, 22132072401, 22170697727, 22208695933, 22246068409, 22282816886, 22318943245,
  22354448802, 22389334857, 22423602665, 22457253489, 22490288573, 22522709143, 22554516408, 22585711530, 22616295682, 22646270016,
  22675635667, 22704393751, 22732545340, 22760091461, 22787033175, 22813371579, 22839107644, 22864242294, 22888776544, 22912711365,
  22936047735, 22958786754, 22980929306, 23002476228, 23023428368, 23043786611, 23063551765, 23082724621, 23101305949, 23119296502,
  23136697012, 23153508222, 23169730857, 23185365591, 23200413079, 23214873988, 23228748964, 23242038697, 23254743794, 23266864747,
  23278402092, 23289356345, 23299728550, 23309518724, 23318727355, 23327354909, 23335401833, 23342868552, 23349755471, 23356062973,
  23361791421, 23366941122, 23371512396, 23375505541, 23378920834, 23381758529, 23384018860, 23385702000, 23386808138, 23387337439,
  23387290046, 23386666079, 23385465597, 23383688672, 23381335354, 23378405669, 23374899618, 23370817177, 23366158299, 23360922911,
  23355110875, 23348722067, 23341756338, 23334213513, 23326093389, 23317395738, 23308120818, 23298269284, 23287840728, 23276834800,
  23265251033, 23253088932, 23240348060, 23227027861, 23213127747, 23198647655, 23183586932, 23167944890, 23151720810, 23134913940,
  23117523492, 23099548645, 23080988643, 23061842593, 23042109565, 23021788592, 23000878773, 22979379065, 22957288383, 22934605711,
  22911329883, 22887460025, 22862994997, 22837933498, 22812274183, 22786015660, 22759156490, 22731695307, 22703630572, 22674960695,
  22645684034, 22615798892, 22585303648, 22554196493, 22522475558, 22490138913, 22457184767, 22423611169, 22389415797, 22354596580,
  22319151303, 22283077547, 22246373059, 22209035246, 22171061739, 22132449746, 22093196617, 22053299546, 22012755624, 21971561865,
  21929715159, 21887212263, 21844049845, 21800224451, 21755732506, 21710570316, 21664734019, 21618219753, 21571023354, 21523140495,
  21474566678, 21425297223, 21375327252, 21324651684, 21273265212, 21221162293, 21168337127, 21114783706, 21060495636, 21005466197,
  20949688317, 20893154532, 20835856950, 20777787206, 20718936405, 20659295086, 20598853072, 20537599419, 20475522294, 20412608818,
  20348844879, 20284214846, 20218701217, 20152284093, 20084939529, 20017208895, 19949090460, 19880582484, 19811744806, 19742604672,
  19673067661, 19603131970, 19532791510, 19462048706, 19390901699, 19319348609, 19247387535, 19175012170, 19102224965, 19029023959,
  18955407171, 18881372599, 18806913697, 18732023836, 18656710059, 18580979491, 18504811522, 18428199293, 18351159352, 18273684806,
  18195778195, 18117461209, 18038698072, 17959481639, 17879814403, 17799703791, 17719137599, 17638113396, 17556628713, 17474681073,
  17392267956, 17309391917, 17226050407, 17142235672, 17057945056, 16973181147, 16887941256, 16802233303, 16716043907, 16629354080,
  16542171762, 16454494069, 16366411693, 16277750331, 16188590266, 16098928484, 16008761928, 15918087501, 15826902061, 15735202423,
  15642985357, 15550241686, 15456973993, 15363178907, 15268853007, 15173992823, 15078594831, 14982649266, 14886158696, 14789119436,
  14691527757, 14593379847, 14494665379, 14395386909, 14295540468, 14195121997, 14094127383, 13992552446, 13890392938, 13787644539,
  13684295930, 13580349579, 13475800943, 13370645398, 13264878239, 13158494680, 13051577621, 12944195434, 12836166776, 12727501253,
  12618178581, 12508193253, 12397555050, 12286242878, 12174250937, 12061668337, 11948393878, 11834421374, 11719744540, 11604356932,
  11488251987, 11371423020, 11253880320, 11135599717, 11016574081, 10896796087, 10776276281, 10654988973, 10532926364, 10410099153,
  10286480392, 10162119263, 10036968897, 9911001027, 9784206637, 9656576437, 9528100918, 9398791178, 9268616293, 9137565968,
  9005629648, 8872796439, 8739077637, 8604439212, 8468869292, 8332355672, 8194920076, 8056533335, 7917130048, 7776750743,
  7635368926, 7492947462, 7349512186, 7205002915, 7059455048, 6912794163, 6765041434, 6616168040, 6466153128, 6314980756,
  6162626616, 6009065194, 5854277556, 5698240026, 5540928061, 5382317890, 5222377154, 5061101763, 4898436329, 4734348962,
  4568806038, 4401771751, 4233207829, 4063074407, 3891327837, 3717922591, 3542809217, 3365946143, 3187261366, 3006692928,
  2824173622, 2639629722, 2452980302, 2264136661, 2072999913, 1879464106, 1683397668, 1484659038, 1283085345, 1078485981,
  870636992, 659264569, 444033353, 224515715, 0]

private def c172_m0 : List Nat :=
[0, 165190799, 329790827, 493800088, 657218584, 820046316, 982283283, 1143929482, 1304984907, 1465449552,
  1625323408, 1784606463, 1943298703, 2101400111, 2258910669, 2415830355, 2572159145, 2727897011, 2883043923, 3037599847,
  3191564747, 3344938582, 3497721308, 3649912878, 3801513240, 3952522339, 4102940115, 4252766504, 4402001436, 4550644838,
  4698696632, 4846156733, 4993025051, 5139301491, 5284985952, 5430078325, 5574578495, 5718486341, 5861801732, 6004524531,
  6146654591, 6288191756, 6429135879, 6569486822, 6709244455, 6848408656, 6986979314, 7124956329, 7262339609, 7399129069,
  7535324632, 7670926228, 7805933795, 7940347277, 8074166626, 8207391799, 8340022761, 8472059484, 8603501945, 8734350128,
  8864604022, 8994263623, 9123328933, 9251799958, 9379676711, 9506959209, 9633647475, 9759741536, 9885241426, 10010147184,
  10134458853, 10258176481, 10381300119, 10503829824, 10625765657, 10747107682, 10867855967, 10988010584, 11107571608, 11226539118,
  11344913196, 11462693928, 11579881402, 11696475709, 11812476943, 11927885202, 12042700586, 12156923196, 12270553137, 12383590516,
  12496035443, 12607888029, 12719148387, 12829816631, 12939892877, 13049377241, 13158269843, 13266570803, 13374280241, 13481398280,
  13587925042, 13693860651, 13799205230, 13903958905, 14008121800, 14111694040, 14214675750, 14317067055, 14418868080, 14520078949,
  14620699786, 14720730715, 14820171858, 14919023337, 15017285272, 15114957784, 15212040991, 15308535010, 15404439956, 15499755944,
  15594483085, 15688621490, 15782171266, 15875132520, 15967505358, 16059289889, 16150486220, 16241094454, 16331114690, 16420547025,
  16509391552, 16597648359, 16685317532, 16772399153, 16858893302, 16944800053, 17030119476, 17114851636, 17198996592, 17282554398,
  17365525104, 17447908753, 17529705383, 17610915026, 17691537707, 17771573447, 17851022259, 17929884149, 18008159118, 18085847160,
  18162948264, 18239462409, 18315389568, 18390729706, 18465482778, 18539648733, 18613227510, 18686219039, 18758623241, 18830440028,
  18901669302, 18972310956, 19042364872, 19111830921, 19180708964, 19248998852, 19316700424, 19383813506, 19450337913, 19516273447,
  19581619897, 19646377040, 19710544638, 19774122440, 19837110180, 19899507577, 19961314335, 20022530142, 20083154670, 20143187574,
  20202628492, 20261477043, 20319732827, 20377395426, 20434464402, 20490939295, 20546819626, 20602104892, 20656794568, 20710888103,
  20764384923, 20817284426, 20869585983, 20921288937, 20972392601, 21022896256, 21072799152, 21122100503, 21170799486, 21218895241,
  21266386867, 21313273418, 21359553904, 21405227284, 21450292465, 21494748298, 21538593570, 21581827001, 21624447238, 21666452844,
  21707842290, 21748613939, 21788766027, 21828299920, 21867216969, 21905518505, 21943205842, 21980280634, 22016744683, 22052599233,
  22087845510, 22122484697, 22156517985, 22189946546, 22222771535, 22254994089, 22286615302, 22317636275, 22348058093, 22377881822,
  22407108510, 22435739161, 22463774735, 22491216227, 22518064668, 22544320963, 22569985971, 22595060644, 22619545887, 22643442615,
  22666751863, 22689474454, 22711611162, 22733162773, 22754130111, 22774513924, 22794314942, 22813533876, 22832171419, 22850228244,
  22867705037, 22884602463, 22900921140, 22916661666, 22931824650, 22946410683, 22960420397, 22973854345, 22986712964, 22998996736,
  23010706123, 23021842112, 23032404670, 23042394232, 23051811212, 23060656004, 23068928983, 23076630501, 23083760892, 23090320468,
  23096309486, 23101728216, 23106576908, 23110855790, 23114565069, 23117704929, 23120275497, 23122276915, 23123709301, 23124572752,
  23124867342, 23124593085, 23123750008, 23122338117, 23120357392, 23117807791, 23114689248, 23111001672, 23106744947, 23101918893,
  23096523345, 23090558112, 23084022977, 23076917698, 23069242006, 23060996116, 23052180639, 23042795127, 23032839192, 23022312330,
  23011214007, 22999543751, 22987300967, 22974485033, 22961095847, 22947132719, 22932594927, 22917481718, 22901792304, 22885525866,
  22868681548, 22851258561, 22833255979, 22814672840, 22795508145, 22775760962, 22755430216, 22734514792, 22713013644, 22690925576,
  22668249683, 22644984795, 22621129583, 22596682674, 22571642648, 22546008039, 22519777454, 22492949328, 22465522046, 22437493939,
  22408863287, 22379628444, 22349787575, 22319338789, 22288280133, 22256609793, 22224325795, 22191425797, 22157907706, 22123769287,
  22089008101, 22053621876, 22017608001, 21980964087, 21943687325, 21905775048, 21867224434, 21828032558, 21788196419, 21747712892,
  21706578722, 21664790563, 21622344949, 21579238294, 21535466894, 21491026877, 21445914371, 21400125204, 21353655043, 21306499385,
  21258653544, 21210112641, 21160871591, 21110925086, 21060267584, 21008893287, 20956796191, 20903969906, 20850407721, 20796102572,
  20741047007, 20685233148, 20628652646, 20571296627, 20513155651, 20454219569, 20394477468, 20333917551, 20272526982, 20210291697,
  20147196122, 20083222824, 20018351985, 19952559764, 19886383178, 19819820523, 19752870067, 19685530070, 19617860371, 19549888216,
  19481519183, 19412751470, 19343578989, 19274004164, 19204025136, 19133640024, 19062846929, 18991639543, 18920020317, 18847987290,
  18775538480, 18702671886, 18629380963, 18555659081, 18481513282, 18406950693, 18331950703, 18256506453, 18180634490, 18104327923,
  18027589291, 17950440283, 17872845124, 17794796670, 17716297413, 17637354780, 17557956566, 17478100341, 17397783637, 17317003976,
  17235758838, 17154050778, 17071877246, 16989230489, 16906107851, 16822511920, 16738440007, 16653900033, 16568878615, 16483356767,
  16397342427, 16310832712, 16223918314, 16136424930, 16048432844, 15959939040, 15870940463, 15781434014, 15691416552, 15600884892,
  15509835805, 15418260112, 15326160398, 15233533291, 15140375370, 15046683164, 14952453151, 14857675564, 14762352973, 14666481692,
  14570057991, 14473078059, 14375531570, 14277421078, 14178742616, 14079492123, 13979665487, 13879258529, 13778267000, 13676686580,
  13574505950, 13471727578, 13368346921, 13264359355, 13159760175, 13054544594, 12948795513, 12842581305, 12735720625, 12628223081,
  12520068387, 12411251037, 12301780812, 12191636618, 12080812655, 11969398033, 11857291553, 11744487027, 11630978172, 11516758543,
  11401821577, 11286160589, 11169785868, 11052673244, 10934815586, 10816205570, 10696853742, 10576734413, 10455839783, 10334180551,
  10211729768, 10088536618, 9964554231, 9839754340, 9714127928, 9587665706, 9460358166, 9332216405, 9203209499, 9073327153,
  8942558812, 8810893582, 8678342758, 8544872312, 8410470371, 8275124729, 8138857111, 8001638348, 7863403039, 7724191712,
  7583977874, 7442724388, 7300457091, 7157115799, 7012735911, 6867243005, 6720658255, 6572952840, 6424105906, 6274101512,
  6122915350, 5970521907, 5816902247, 5662032695, 5505888709, 5348446517, 5189673759, 5029566346, 4868068890, 4705149502,
  4540774556, 4374908248, 4207512304, 4038546860, 3867968268, 3695731000, 3521785605, 3346090510, 3168573711, 2989173252,
  2807821925, 2624446004, 2438964563, 2251288901, 2061320131, 1868952302, 1674053843, 1476483191, 1276077476, 1072646090,
  865965079, 655760635, 441697397, 223347737, 0]

private def c172_out : List Nat :=
[0, 165188092, 329785423, 493791998, 657207819, 820032886, 982267199, 1143910754, 1304963547, 1465425571,
  1625296816, 1784577271, 1943266922, 2101365753, 2258873744, 2415790875, 2572117120, 2727852453, 2882996843, 3037550257,
  3191512658, 3344884006, 3497664257, 3649853363, 3801451273, 3952457931, 4102873278, 4252697249, 4401929775, 4550570783,
  4698620194, 4846077924, 4992943884, 5139217978, 5284900104, 5429990154, 5574488014, 5718393561, 5861706666, 6004427191,
  6146554989, 6288089905, 6429031791, 6569380509, 6709135929, 6848297930, 6986866400, 7124841240, 7262222357, 7399009667,
  7535203092, 7670802563, 7805808017, 7940219399, 8074036660, 8207259758, 8339888658, 8471923332, 8603363756, 8734209915,
  8864461799, 8994119402, 9123182726, 9251651779, 9379526572, 9506807123, 9633493455, 9759585596, 9885083578, 10009987441,
  10134297228, 10258012987, 10381134769, 10503662632, 10625596635, 10746936843, 10867683324, 10987836150, 11107395397, 11226361143,
  11344733470, 11462512463, 11579698211, 11696290806, 11812290341, 11927696914, 12042510625, 12156731576, 12270359871, 12383395616,
  12495838923, 12607689903, 12718948667, 12829615330, 12939690008, 13049172818, 13158063879, 13266363311, 13374071235, 13481187772,
  13587713046, 13693647179, 13798990296, 13903742522, 14007903981, 14111474798, 14214455099, 14316845008, 14418644650, 14519854149,
  14620473629, 14720503214, 14819943026, 14918793187, 15017053818, 15114725039, 15211806968, 15308299722, 15404203417, 15499518166,
  15594244081, 15688381273, 15781929850, 15874889917, 15967261581, 16059044952, 16150240135, 16240847234, 16330866349, 16420297576,
  16509141007, 16597396732, 16685064835, 16772145400, 16858638505, 16944544226, 17029862631, 17114593786, 17198737750, 17282294577,
  17365264316, 17447647011, 17529442700, 17610651415, 17691273181, 17771308019, 17850755941, 17929616954, 18007891059, 18085578250,
  18162678515, 18239191834, 18315118180, 18390457517, 18465209801, 18539374980, 18612952993, 18685943771, 18758347235, 18830163297,
  18901391858, 18972032811, 19042086038, 19111551411, 19180428791, 19248718028, 19316418961, 19383531417, 19450055210, 19515990142,
  19581336003, 19646092569, 19710259602, 19773836851, 19836824050, 19899220919, 19961027161, 20022242464, 20082866501, 20142898926,
  20202339376, 20261187471, 20319442812, 20377104980, 20434173536, 20490648022, 20546527958, 20601812841, 20656502145, 20710595320,
  20764091792, 20816990958, 20869292190, 20920994831, 20972098194, 21022601560, 21072504178, 21121805263, 21170503992, 21218599505,
  21266090900, 21312977232, 21359257510, 21404930694, 21449995690, 21494451349, 21538296459, 21581529740, 21624149838, 21666155316,
  21707544645, 21748316189, 21788468183, 21828001994, 21866918971, 21905220446, 21942907733, 21979982486, 22016446508, 22052301042,
  22087547313, 22122186505, 22156219808, 22189648395, 22222473420, 22254696021, 22286317291, 22317338332, 22347760228, 22377584045,
  22406810831, 22435441591, 22463477284, 22490918905, 22517767484, 22544023927, 22569689093, 22594763934, 22619249354, 22643146269,
  22666455714, 22689178511, 22711315435, 22732867271, 22753834844, 22774218901, 22794020172, 22813239369, 22831877183, 22849934289,
  22867411371, 22884309096, 22900628080, 22916368922, 22931532231, 22946118598, 22960128655, 22973562954, 22986421933, 22998706074,
  23010415838, 23021552213, 23032115165, 23042105129, 23051522520, 23060367731, 23068641137, 23076343091, 23083473926, 23090033954,
  23096023432, 23101442630, 23106291798, 23110571164, 23114280934, 23117421293, 23119992368, 23121994301, 23123427210, 23124291191,
  23124586319, 23124312607, 23123470083, 23122058752, 23120078595, 23117529570, 23114411610, 23110724624, 23106468496, 23101643046,
  23096248109, 23090283494, 23083748985, 23076644339, 23068969287, 23060724043, 23051909219, 23042524367, 23032569099, 23022042911,
  23010945269, 22999275700, 22987033610, 22974218377, 22960829898, 22946867483, 22932330411, 22917217929, 22901529249, 22885263550,
  22868419978, 22850997743, 22832995919, 22814413545, 22795249621, 22775503216, 22755173254, 22734258620, 22712758268, 22690671001,
  22667995916, 22644731841, 22620877448, 22596431364, 22571392170, 22545758399, 22519528657, 22492701380, 22465274952, 22437247706,
  22408617920, 22379383948, 22349543957, 22319096054, 22288038287, 22256368841, 22224085743, 22191186650, 22157669469, 22123531965,
  22088771700, 22053386401, 22017373457, 21980730479, 21943454659, 21905543329, 21866993668, 21827802750, 21787967574, 21747485015,
  21706351818, 21664564636, 21622120005, 21579014338, 21535243930, 21490804910, 21445693406, 21399905246, 21353436097, 21306281456,
  21258436637, 21209896760, 21160656741, 21110711271, 21060054809, 21008681557, 20956585510, 20903760280, 20850199154, 20795895068,
  20740840571, 20685027784, 20628448359, 20571093421, 20512953531, 20454018539, 20394277532, 20333718714, 20272329248, 20210095070,
  20147000606, 20083028423, 20018158703, 19952367606, 19886192144, 19819630613, 19752681281, 19685342408, 19617673833, 19549702801,
  19481334892, 19412568303, 19343396945, 19273823244, 19203845340, 19133461352, 19062669381, 18991463118, 18919845015, 18847813112,
  18775365426, 18702499956, 18629210157, 18555489398, 18481344723, 18406783258, 18331784391, 18256341264, 18180470425, 18104164981,
  18027427472, 17950279588, 17872685553, 17794638223, 17716140090, 17637198581, 17557801491, 17477946390, 17397630809, 17316852272,
  17235608258, 17153901321, 17071728913, 16989083280, 16905961766, 16822366959, 16738296170, 16653757320, 16568737026, 16483216302,
  16397203086, 16310694495, 16223781221, 16136288961, 16048297998, 15959805318, 15870807864, 15781302539, 15691286201, 15600755665,
  15509707702, 15418133133, 15326034542, 15233408558, 15140251761, 15046560679, 14952331789, 14857555326, 14762233858, 14666363700,
  14569941123, 14472962315, 14375416949, 14277307581, 14178630242, 14079380873, 13979555361, 13879149526, 13778159121, 13676579825,
  13574400318, 13471623069, 13368243535, 13264257093, 13159659037, 13054444580, 12948696623, 12842483539, 12735623983, 12628127563,
  12519973993, 12411157767, 12301688666, 12191545596, 12080722757, 11969309259, 11857203903, 11744400501, 11630892770, 11516674265,
  11401738423, 11286078558, 11169704961, 11052593460, 10934736926, 10816128034, 10696777330, 10576659125, 10455765619, 10334107510,
  10211657851, 10088465825, 9964484561, 9839685794, 9714060506, 9587599408, 9460292992, 9332152355, 9203146572, 9073265349,
  8942498132, 8810834025, 8678284325, 8544815002, 8410414184, 8275069666, 8138803172, 8001585533, 7863351348, 7724141145,
  7583928430, 7442676068, 7300409895, 7157069726, 7012690961, 6867199178, 6720615551, 6572911260, 6424065450, 6274062180,
  6122877142, 5970484823, 5816866287, 5661997859, 5505854996, 5348413928, 5189642294, 5029536005, 4868039673, 4705121408,
  4540747586, 4374882401, 4207487581, 4038523261, 3867945793, 3695709649, 3521765377, 3346071405, 3168555730, 2989156394,
  2807806191, 2624431393, 2438951076, 2251276537, 2061308891, 1868942186, 1674044851, 1476475323, 1276070732, 1072640470,
  865960583, 655757263, 441695149, 223346613, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 554 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 424 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 97894488 98653360 1000000 tailC_130_1024 424 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 279777493492 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    279777493492 * 758872 ^ 100 ≤ 1 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 554, (runPrimalTours 554 130 1024 100 (gsInitList180 554)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 554) (b := 130) (epsP := 1024) (s_sub_b := 424) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 97894488) (bp := 98653360) (p := 758872) (q := 1000000)
    (D := 1000000000) (A := 279777493492) (B := 1) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 554 170 44000 7 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 384) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 554 171 44000 1 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 383) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 554 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 382) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 554 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 382) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 554 172 44000 23 c171_out = c172_out := by
  have ha0 : runPrimalTours 554 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 554 172 44000 23 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 554 172 44000 t c171_out) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 554 172 44000 14 9 c171_out).trans
        ((congrArg (runPrimalTours 554 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 554 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 554 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 165188066 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 554 W14_D_FIN W14_EPS_172 (runCone 554 w14OuterCone c172_out) = 165188066 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 165188066 D24 (1374142 * 1374142) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 554 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 554 554 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 554 554 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 554, (gsSchedUQ24_180 554 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 554 w14OuterStages = (runPrimalTours 554 172 W14_EPS_172 23 (runPrimalTours 554 171 W14_EPS_172 1 (runPrimalTours 554 170 W14_EPS_172 7 (runPrimalTours 554 130 W14_EPS_PRE 100 (gsInitList180 554))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 554 w14OuterStages = (runPrimalTours 554 172 44000 23 (runPrimalTours 554 171 44000 1 (runPrimalTours 554 170 44000 7 (runPrimalTours 554 130 1024 100 (gsInitList180 554))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 554, (runPrimalTours 554 170 44000 7 (runPrimalTours 554 130 1024 100 (gsInitList180 554))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h_stage0_le r hr
  have h2 : ∀ r ≤ 554, (runPrimalTours 554 171 44000 1 (runPrimalTours 554 170 44000 7 (runPrimalTours 554 130 1024 100 (gsInitList180 554)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 554 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 554) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 554) (le_refl 554)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 554) (le_refl 554)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 165188066 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 554 W14_D_FIN W14_EPS_172
            (runCone 554 w14OuterCone (gsSchedUQ24_180 554 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 554 W14_D_FIN W14_EPS_172 (runCone 554 w14OuterCone c172_out) := hmono_n
      _ = 165188066 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((165188066 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1374142 * 1374142 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
