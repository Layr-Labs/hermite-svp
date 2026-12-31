import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 520` Hermite Multiplier (`gamma = 1021977 / 10000 = 102.197700`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 170x7 -> 171x1 -> 172x23` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `155253290` (`gamma_exact = 102.197642 <= 102.197700`).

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
def W14_GAMMA_NUM : Nat := 1021977
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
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
[0, 1310935872, 2616819968, 3917652288, 5213432832, 6504161600, 7789838592, 9070463808, 10346037248, 11616558912,
  12882028800, 14142446912, 15397813248, 16648127808, 17893390592, 19133601600, 20368760832, 21598868288, 22823923968, 24043927872,
  25258880000, 26468780352, 27673628928, 28873425728, 30068170752, 31257864000, 32442505472, 33622095168, 34796633088, 35966119232,
  37130553600, 38289936192, 39444267008, 40593546048, 41737773312, 42876948800, 44011072512, 45140144448, 46264164608, 47383132992,
  48497049600, 49605914432, 50709727488, 51808488768, 52902198272, 53990856000, 55074461952, 56153016128, 57226518528, 58294969152,
  59358368000, 60416715072, 61470010368, 62518253888, 63561445632, 64599585600, 65632673792, 66660710208, 67683694848, 68701627712,
  69714508800, 70722338112, 71725115648, 72722841408, 73715515392, 74703137600, 75685708032, 76663226688, 77635693568, 78603108672,
  79565472000, 80522783552, 81475043328, 82422251328, 83364407552, 84301512000, 85233564672, 86160565568, 87082514688, 87999412032,
  88911257600, 89818051392, 90719793408, 91616483648, 92508122112, 93394708800, 94276243712, 95152726848, 96024158208, 96890537792,
  97751865600, 98608141632, 99459365888, 100305538368, 101146659072, 101982728000, 102813745152, 103639710528, 104460624128, 105276485952,
  106087296000, 106893054272, 107693760768, 108489415488, 109280018432, 110065569600, 110846068992, 111621516608, 112391912448, 113157256512,
  113917548800, 114672789312, 115422978048, 116168115008, 116908200192, 117643233600, 118373215232, 119098145088, 119818023168, 120532849472,
  121242624000, 121947346752, 122647017728, 123341636928, 124031204352, 124715720000, 125395183872, 126069595968, 126738956288, 127403264832,
  128062521600, 128716726592, 129365879808, 130009981248, 130649030912, 131283028800, 131911974912, 132535869248, 133154711808, 133768502592,
  134377241600, 134980928832, 135579564288, 136173147968, 136761679872, 137345160000, 137923588352, 138496964928, 139065289728, 139628562752,
  140186784000, 140739953472, 141288071168, 141831137088, 142369151232, 142902113600, 143430024192, 143952883008, 144470690048, 144983445312,
  145491148800, 145993800512, 146491400448, 146983948608, 147471444992, 147953889600, 148431282432, 148903623488, 149370912768, 149833150272,
  150290336000, 150742469952, 151189552128, 151631582528, 152068561152, 152500488000, 152927363072, 153349186368, 153765957888, 154177677632,
  154584345600, 154985961792, 155382526208, 155774038848, 156160499712, 156541908800, 156918266112, 157289571648, 157655825408, 158017027392,
  158373177600, 158724276032, 159070322688, 159411317568, 159747260672, 160078152000, 160403991552, 160724779328, 161040515328, 161351199552,
  161656832000, 161957412672, 162252941568, 162543418688, 162828844032, 163109217600, 163384539392, 163654809408, 163920027648, 164180194112,
  164435308800, 164685371712, 164930382848, 165170342208, 165405249792, 165635105600, 165859909632, 166079661888, 166294362368, 166504011072,
  166708608000, 166908153152, 167102646528, 167292088128, 167476477952, 167655816000, 167830102272, 167999336768, 168163519488, 168322650432,
  168476729600, 168625756992, 168769732608, 168908656448, 169042528512, 169171348800, 169295117312, 169413834048, 169527499008, 169636112192,
  169739673600, 169838183232, 169931641088, 170020047168, 170103401472, 170181704000, 170254954752, 170323153728, 170386300928, 170444396352,
  170497440000, 170545431872, 170588371968, 170626260288, 170659096832, 170686881600, 170709614592, 170727295808, 170739925248, 170747502912,
  170750028800, 170747502912, 170739925248, 170727295808, 170709614592, 170686881600, 170659096832, 170626260288, 170588371968, 170545431872,
  170497440000, 170444396352, 170386300928, 170323153728, 170254954752, 170181704000, 170103401472, 170020047168, 169931641088, 169838183232,
  169739673600, 169636112192, 169527499008, 169413834048, 169295117312, 169171348800, 169042528512, 168908656448, 168769732608, 168625756992,
  168476729600, 168322650432, 168163519488, 167999336768, 167830102272, 167655816000, 167476477952, 167292088128, 167102646528, 166908153152,
  166708608000, 166504011072, 166294362368, 166079661888, 165859909632, 165635105600, 165405249792, 165170342208, 164930382848, 164685371712,
  164435308800, 164180194112, 163920027648, 163654809408, 163384539392, 163109217600, 162828844032, 162543418688, 162252941568, 161957412672,
  161656832000, 161351199552, 161040515328, 160724779328, 160403991552, 160078152000, 159747260672, 159411317568, 159070322688, 158724276032,
  158373177600, 158017027392, 157655825408, 157289571648, 156918266112, 156541908800, 156160499712, 155774038848, 155382526208, 154985961792,
  154584345600, 154177677632, 153765957888, 153349186368, 152927363072, 152500488000, 152068561152, 151631582528, 151189552128, 150742469952,
  150290336000, 149833150272, 149370912768, 148903623488, 148431282432, 147953889600, 147471444992, 146983948608, 146491400448, 145993800512,
  145491148800, 144983445312, 144470690048, 143952883008, 143430024192, 142902113600, 142369151232, 141831137088, 141288071168, 140739953472,
  140186784000, 139628562752, 139065289728, 138496964928, 137923588352, 137345160000, 136761679872, 136173147968, 135579564288, 134980928832,
  134377241600, 133768502592, 133154711808, 132535869248, 131911974912, 131283028800, 130649030912, 130009981248, 129365879808, 128716726592,
  128062521600, 127403264832, 126738956288, 126069595968, 125395183872, 124715720000, 124031204352, 123341636928, 122647017728, 121947346752,
  121242624000, 120532849472, 119818023168, 119098145088, 118373215232, 117643233600, 116908200192, 116168115008, 115422978048, 114672789312,
  113917548800, 113157256512, 112391912448, 111621516608, 110846068992, 110065569600, 109280018432, 108489415488, 107693760768, 106893054272,
  106087296000, 105276485952, 104460624128, 103639710528, 102813745152, 101982728000, 101146659072, 100305538368, 99459365888, 98608141632,
  97751865600, 96890537792, 96024158208, 95152726848, 94276243712, 93394708800, 92508122112, 91616483648, 90719793408, 89818051392,
  88911257600, 87999412032, 87082514688, 86160565568, 85233564672, 84301512000, 83364407552, 82422251328, 81475043328, 80522783552,
  79565472000, 78603108672, 77635693568, 76663226688, 75685708032, 74703137600, 73715515392, 72722841408, 71725115648, 70722338112,
  69714508800, 68701627712, 67683694848, 66660710208, 65632673792, 64599585600, 63561445632, 62518253888, 61470010368, 60416715072,
  59358368000, 58294969152, 57226518528, 56153016128, 55074461952, 53990856000, 52902198272, 51808488768, 50709727488, 49605914432,
  48497049600, 47383132992, 46264164608, 45140144448, 44011072512, 42876948800, 41737773312, 40593546048, 39444267008, 38289936192,
  37130553600, 35966119232, 34796633088, 33622095168, 32442505472, 31257864000, 30068170752, 28873425728, 27673628928, 26468780352,
  25258880000, 24043927872, 22823923968, 21598868288, 20368760832, 19133601600, 17893390592, 16648127808, 15397813248, 14142446912,
  12882028800, 11616558912, 10346037248, 9070463808, 7789838592, 6504161600, 5213432832, 3917652288, 2616819968, 1310935872,
  0]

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
[0, 187812632, 374905946, 561279932, 746934577, 931869868, 1116085790, 1299582326, 1482359459, 1664417170,
  1845755440, 2026374249, 2206273575, 2385453397, 2563913694, 2741654443, 2918675621, 3094977207, 3270559177, 3445421510,
  3619564183, 3792987174, 3965690462, 4137674026, 4308937845, 4479481899, 4649306169, 4818410636, 4986795282, 5154460091,
  5321405046, 5487630132, 5653135335, 5817920643, 5981986043, 6145331525, 6307957079, 6469862697, 6631048372, 6791514098,
  6951259871, 7110285688, 7268591547, 7426177448, 7583043392, 7739189381, 7894615420, 8049321514, 8203307670, 8356573897,
  8509120205, 8660946605, 8812053111, 8962439738, 9112106501, 9261053419, 9409280510, 9556787795, 9703575296, 9849643036,
  9994991040, 10139619333, 10283527943, 10426716897, 10569186226, 10710935959, 10851966129, 10992276768, 11131867909, 11270739587,
  11408891838, 11546324697, 11683038201, 11819032388, 11954307296, 12088862963, 12222699429, 12355816733, 12488214914, 12619894012,
  12750854068, 12881095121, 13010617211, 13139420377, 13267504659, 13394870096, 13521516726, 13647444587, 13772653716, 13897144150,
  14020915923, 14143969070, 14266303624, 14387919616, 14508817076, 14628996032, 14748456511, 14867198538, 14985222135, 15102527322,
  15219114117, 15334982535, 15450132588, 15564564285, 15678277632, 15791272632, 15903549283, 16015107581, 16125947517, 16236069078,
  16345472246, 16454156998, 16562123306, 16669371137, 16775900453, 16881711208, 16986803352, 17091176827, 17194831568, 17297767503,
  17399984552, 17501482626, 17602261629, 17702321454, 17801661985, 17900283096, 17998184650, 18095366498, 18191828478, 18287570416,
  18382592124, 18476893397, 18570474015, 18663333739, 18755472350, 18846889645, 18937585440, 19027559566, 19116811871, 19205342218,
  19293150491, 19380236585, 19466600409, 19552241887, 19637160957, 19721357570, 19804831691, 19887583298, 19969612381, 20050918942,
  20131502994, 20211364563, 20290503684, 20368920405, 20446614782, 20523586881, 20599836778, 20675364559, 20750170317, 20824254154,
  20897616180, 20970256512, 21042175275, 21113372601, 21183848629, 21253603502, 21322637372, 21390950394, 21458542730, 21525414544,
  21591566007, 21656997294, 21721708582, 21785700053, 21848971896, 21911524314, 21973357509, 22034471687, 22094867053, 22154543813,
  22213502173, 22271742340, 22329264518, 22386068917, 22442155745, 22497525208, 22552177509, 22606112849, 22659331426, 22711833435,
  22763619067, 22814688509, 22865041944, 22914679550, 22963601501, 23011807965, 23059299104, 23106075074, 23152136026, 23197482105,
  23242113450, 23286030192, 23329232454, 23371720349, 23413493981, 23454553446, 23494898829, 23534530203, 23573447632, 23611651167,
  23649140849, 23685916704, 23721978748, 23757326980, 23791961389, 23825881950, 23859088619, 23891581339, 23923360036, 23954424617,
  23984774975, 24014410981, 24043332491, 24071539338, 24099031336, 24125808279, 24151869937, 24177216058, 24201846367, 24225760564,
  24248958323, 24271439292, 24293203092, 24314249314, 24334577520, 24354187243, 24373077982, 24391249204, 24408700339, 24425430781,
  24441439885, 24456726966, 24471291298, 24485132110, 24498248584, 24510639855, 24522305006, 24533243066, 24543453007, 24552933740,
  24561684110, 24569702896, 24576988801, 24583540451, 24589356387, 24594435057, 24598774810, 24602373886, 24605230402, 24607342342,
  24608707536, 24609323640, 24609188100, 24608303038, 24606670622, 24604292900, 24601171759, 24597309131, 24592706912, 24587367681,
  24581292656, 24574483664, 24566942494, 24558670899, 24549670592, 24539943252, 24529490518, 24518313993, 24506415197, 24493795657,
  24480456864, 24466400271, 24451627292, 24436139304, 24419937597, 24403023473, 24385398194, 24367062985, 24348019031, 24328267429,
  24307809287, 24286645674, 24264777620, 24242206115, 24218932110, 24194956515, 24170280201, 24144903944, 24118828534, 24092054720,
  24064583209, 24036414667, 24007549718, 23977989619, 23947736143, 23916789654, 23885150588, 23852819222, 23819795788, 23786080591,
  23751673772, 23716575426, 23680786333, 23644306489, 23607135842, 23569274292, 23530721691, 23491477841, 23451542494, 23410915484,
  23369596460, 23327585018, 23284880703, 23241483142, 23197391769, 23152605962, 23107125187, 23060948706, 23014076165, 22966506852,
  22918239844, 22869274156, 22819608738, 22769242475, 22718174348, 22666403106, 22613927430, 22560745929, 22506857140, 22452259697,
  22396951983, 22340932304, 22284198883, 22226750126, 22168584225, 22109698884, 22050092137, 21989761829, 21928705536, 21866921051,
  21804405723, 21741157192, 21677172545, 21612449053, 21546983789, 21480773686, 21413815580, 21346106143, 21277641878, 21208419169,
  21138434245, 21067683178, 20996161885, 20923866068, 20850791429, 20776933279, 20702286720, 20626846634, 20550607666, 20473564209,
  20395710394, 20317040061, 20237546748, 20157223664, 20076063751, 19994059452, 19911202794, 19827485349, 19742898188, 19657431830,
  19571076187, 19483820491, 19395653243, 19306562027, 19216533435, 19125552917, 19033604577, 18940670928, 18846732529, 18751767535,
  18655751037, 18558653337, 18461079989, 18363038915, 18264516736, 18165494467, 18065980051, 17965970606, 17865556828, 17764564416,
  17663073657, 17561081538, 17458585007, 17355580968, 17252066284, 17148037772, 17043492207, 16938420413, 16832824978, 16726702533,
  16620049662, 16512862897, 16405138718, 16296867364, 16188051407, 16078687165, 15968770914, 15858298844, 15747260634, 15635658843,
  15523489507, 15410748570, 15297431925, 15183535395, 15069054738, 14953985637, 14838316778, 14722050635, 14605182669, 14487708261,
  14369622711, 14250921238, 14131686748, 14011987619, 13891642513, 13770661042, 13649022927, 13526722667, 13403770050, 13280143988,
  13155838688, 13030943266, 12905356530, 12779072299, 12652084297, 12524386086, 12395971111, 12266832694, 12136981133, 12006392266,
  11875058971, 11742973932, 11610147703, 11476554605, 11342186848, 11207055140, 11071132543, 10934468249, 10797015400, 10658745741,
  10519650266, 10379719697, 10238944538, 10097335899, 9954862869, 9811515166, 9667282250, 9522153240, 9376139448, 9229206859,
  9081343618, 8932537536, 8782810355, 8632132925, 8480439863, 8327771717, 8174102015, 8019393642, 7863672457, 7706878300,
  7549046595, 7390102947, 7230068556, 7068914631, 6906620350, 6743169802, 6578538714, 6412701609, 6245639589, 6077329020,
  5907745403, 5736865013, 5564655539, 5391112945, 5216181900, 5039830575, 4862025411, 4682730675, 4501908173, 4319518124,
  4135516973, 3949859295, 3762495751, 3573384895, 3382454863, 3189643856, 2994884847, 2798104313, 2599221565, 2398148177,
  2194785589, 1989028239, 1780745034, 1569795008, 1356016059, 1139218601, 919180113, 695628935, 468233288, 236572707,
  0]

private def eVec130 : List Nat :=
[0, 8859719, 17690299, 26491492, 35263051, 44004731, 52716290, 61397487, 70048082, 78667839,
  87256523, 95813900, 104339740, 112833813, 121295891, 129725750, 138123166, 146487919, 154819787, 163118556,
  171384009, 179615933, 187814117, 195978352, 204108431, 212204149, 220265303, 228291692, 236283117, 244239383,
  252160293, 260045656, 267895282, 275708981, 283486568, 291227858, 298932669, 306600821, 314232137, 321826440,
  329383557, 336903317, 344385548, 351830085, 359236762, 366605415, 373935883, 381228007, 388481631, 395696598,
  402872757, 410009956, 417108047, 424166884, 431186320, 438166215, 445106426, 452006817, 458867251, 465687593,
  472467710, 479207474, 485906754, 492565426, 499183365, 505760449, 512296558, 518791572, 525245377, 531657859,
  538028903, 544358402, 550646245, 556892328, 563096545, 569258794, 575378974, 581456988, 587492738, 593486130,
  599437070, 605345469, 611211236, 617034285, 622814530, 628551889, 634246279, 639897621, 645505836, 651070850,
  656592587, 662070976, 667505946, 672897427, 678245353, 683549660, 688810282, 694027159, 699200231, 704329439,
  709414727, 714456040, 719453325, 724406531, 729315609, 734180509, 739001187, 743777596, 748509695, 753197442,
  757840797, 762439722, 766994181, 771504139, 775969562, 780390418, 784766679, 789098314, 793385297, 797627603,
  801825207, 805978088, 810086223, 814149594, 818168183, 822141974, 826070950, 829955099, 833794409, 837588869,
  841338469, 845043202, 848703062, 852318043, 855888142, 859413362, 862893703, 866329173, 869719779, 873065532,
  876366445, 879622533, 882833816, 886000314, 889122048, 892199045, 895231331, 898218937, 901161894, 904060235,
  906913998, 909723220, 912487941, 915208203, 917884052, 920515532, 923102692, 925645582, 928144253, 930598760,
  933009157, 935375503, 937697855, 939976274, 942210823, 944401565, 946548567, 948651895, 950711617, 952727805,
  954700529, 956629863, 958515882, 960358661, 962158278, 963914812, 965628343, 967298952, 968926722, 970511738,
  972054083, 973553846, 975011113, 976425973, 977798517, 979128835, 980417020, 981663165, 982867363, 984029712,
  985150307, 986229245, 987266625, 988262546, 989217108, 990130413, 991002563, 991833660, 992623808, 993373112,
  994081678, 994749611, 995377019, 995964009, 996510689, 997017170, 997483561, 997909972, 998296514, 998643301,
  998950444, 999218056, 999446251, 999635144, 999784850, 999895484, 999967161, 1000000000, 999994116, 999949628,
  999866653, 999745311, 999585719, 999387997, 999152266, 998878646, 998567256, 998218219, 997831655, 997407687,
  996946437, 996448027, 995912579, 995340218, 994731065, 994085246, 993402884, 992684103, 991929027, 991137782,
  990310493, 989447283, 988548280, 987613608, 986643393, 985637761, 984596839, 983520751, 982409626, 981263588,
  980082766, 978867286, 977617274, 976332857, 975014164, 973661320, 972274453, 970853690, 969399159, 967910987,
  966389302, 964834230, 963245900, 961624567, 959970485, 958283906, 956565081, 954814256, 953031678, 951217592,
  949372239, 947495861, 945588696, 943650980, 941682950, 939684837, 937656874, 935599290, 933512312, 931396168,
  929251081, 927077273, 924874967, 922644381, 920385733, 918099238, 915785110, 913443563, 911074807, 908679052,
  906256505, 903807372, 901331858, 898830166, 896302496, 893749050, 891170025, 888565617, 885936023, 883281436,
  880602048, 877898050, 875169631, 872416980, 869640282, 866839722, 864015484, 861167751, 858296703, 855402519,
  852485377, 849545454, 846582925, 843597964, 840590743, 837561435, 834510208, 831437231, 828342672, 825226696,
  822089469, 818931153, 815751912, 812551906, 809331294, 806090235, 802828887, 799547406, 796245946, 792924661,
  789583704, 786223226, 782843377, 779444306, 776026161, 772589089, 769133235, 765658744, 762165759, 758654422,
  755124875, 751577258, 748011709, 744428367, 740827368, 737208849, 733572943, 729919786, 726249509, 722562244,
  718858122, 715137272, 711399824, 707645905, 703875641, 700089159, 696286582, 692468036, 688633642, 684783523,
  680917799, 677036591, 673140018, 669228198, 665301248, 661359284, 657402423, 653430778, 649444464, 645443593,
  641428277, 637398628, 633354755, 629296768, 625224776, 621138886, 617039205, 612925839, 608798894, 604658475,
  600504683, 596337624, 592157398, 587964106, 583757850, 579538730, 575306843, 571062289, 566805164, 562535566,
  558253590, 553959332, 549665074, 545370816, 541076558, 536782300, 532488042, 528193784, 523899526, 519605268,
  515311010, 511016752, 506722494, 502428236, 498133978, 493839720, 489545462, 485251204, 480956946, 476662688,
  472368430, 468074172, 463779914, 459485656, 455191398, 450897140, 446602882, 442308624, 438014366, 433720108,
  429425850, 425131592, 420837334, 416543076, 412248818, 407954560, 403660302, 399366044, 395071786, 390777528,
  386483270, 382189012, 377894754, 373600496, 369306238, 365011980, 360717722, 356423464, 352129206, 347834948,
  343540690, 339246432, 334952174, 330657916, 326363658, 322069400, 317775142, 313480884, 309186626, 304892368,
  300598110, 296303852, 292009594, 287715336, 283421078, 279126820, 274832562, 270538304, 266244046, 261949788,
  257655530, 253361272, 249067014, 244772756, 240478498, 236184240, 231889982, 227595724, 223301466, 219007208,
  214712950, 210418691, 206124432, 201830173, 197535914, 193241655, 188947396, 184653137, 180358878, 176064619,
  171770360, 167476101, 163181842, 158887583, 154593324, 150299065, 146004806, 141710547, 137416288, 133122029,
  128827770, 124533511, 120239252, 115944993, 111650734, 107356475, 103062216, 98767957, 94473698, 90179439,
  85885180, 81590921, 77296662, 73002403, 68708144, 64413885, 60119626, 55825367, 51531108, 47236849,
  42942590, 38648331, 34354072, 30059813, 25765554, 21471295, 17177036, 12882777, 8588518, 4294259,
  0]

private def u130 : List Nat :=
[0, 187812633, 374905947, 561279933, 746934578, 931869869, 1116085791, 1299582327, 1482359460, 1664417171,
  1845755441, 2026374250, 2206273576, 2385453398, 2563913695, 2741654444, 2918675622, 3094977208, 3270559178, 3445421511,
  3619564184, 3792987175, 3965690463, 4137674027, 4308937846, 4479481900, 4649306170, 4818410637, 4986795283, 5154460092,
  5321405048, 5487630134, 5653135337, 5817920645, 5981986045, 6145331527, 6307957081, 6469862699, 6631048374, 6791514100,
  6951259873, 7110285690, 7268591549, 7426177450, 7583043394, 7739189383, 7894615422, 8049321516, 8203307672, 8356573899,
  8509120207, 8660946607, 8812053113, 8962439740, 9112106503, 9261053421, 9409280512, 9556787797, 9703575298, 9849643038,
  9994991042, 10139619335, 10283527945, 10426716899, 10569186228, 10710935962, 10851966132, 10992276771, 11131867912, 11270739590,
  11408891841, 11546324700, 11683038204, 11819032391, 11954307299, 12088862966, 12222699432, 12355816736, 12488214917, 12619894015,
  12750854071, 12881095124, 13010617214, 13139420380, 13267504662, 13394870099, 13521516729, 13647444590, 13772653719, 13897144153,
  14020915926, 14143969073, 14266303627, 14387919619, 14508817079, 14628996035, 14748456514, 14867198541, 14985222138, 15102527325,
  15219114120, 15334982538, 15450132591, 15564564288, 15678277635, 15791272635, 15903549286, 16015107584, 16125947520, 16236069082,
  16345472250, 16454157002, 16562123310, 16669371141, 16775900457, 16881711212, 16986803356, 17091176831, 17194831572, 17297767507,
  17399984556, 17501482630, 17602261633, 17702321458, 17801661989, 17900283100, 17998184654, 18095366502, 18191828482, 18287570420,
  18382592128, 18476893401, 18570474019, 18663333743, 18755472354, 18846889649, 18937585444, 19027559570, 19116811875, 19205342222,
  19293150495, 19380236589, 19466600413, 19552241891, 19637160961, 19721357574, 19804831695, 19887583302, 19969612385, 20050918946,
  20131502998, 20211364567, 20290503688, 20368920409, 20446614786, 20523586885, 20599836782, 20675364563, 20750170321, 20824254158,
  20897616184, 20970256516, 21042175279, 21113372605, 21183848633, 21253603506, 21322637376, 21390950398, 21458542734, 21525414548,
  21591566011, 21656997298, 21721708586, 21785700057, 21848971900, 21911524318, 21973357513, 22034471691, 22094867057, 22154543817,
  22213502177, 22271742344, 22329264522, 22386068921, 22442155749, 22497525212, 22552177513, 22606112853, 22659331430, 22711833439,
  22763619071, 22814688513, 22865041948, 22914679554, 22963601505, 23011807969, 23059299108, 23106075078, 23152136030, 23197482109,
  23242113454, 23286030196, 23329232458, 23371720353, 23413493985, 23454553450, 23494898833, 23534530207, 23573447636, 23611651171,
  23649140853, 23685916708, 23721978752, 23757326984, 23791961393, 23825881954, 23859088623, 23891581343, 23923360040, 23954424621,
  23984774979, 24014410985, 24043332495, 24071539342, 24099031340, 24125808283, 24151869941, 24177216062, 24201846371, 24225760568,
  24248958327, 24271439296, 24293203096, 24314249318, 24334577524, 24354187247, 24373077986, 24391249208, 24408700343, 24425430785,
  24441439889, 24456726970, 24471291302, 24485132114, 24498248588, 24510639859, 24522305010, 24533243070, 24543453011, 24552933744,
  24561684114, 24569702900, 24576988805, 24583540455, 24589356391, 24594435061, 24598774814, 24602373890, 24605230406, 24607342346,
  24608707540, 24609323644, 24609188104, 24608303042, 24606670626, 24604292904, 24601171763, 24597309135, 24592706916, 24587367685,
  24581292660, 24574483668, 24566942498, 24558670903, 24549670596, 24539943256, 24529490522, 24518313997, 24506415201, 24493795661,
  24480456868, 24466400275, 24451627296, 24436139308, 24419937601, 24403023477, 24385398198, 24367062989, 24348019035, 24328267433,
  24307809291, 24286645678, 24264777624, 24242206119, 24218932114, 24194956519, 24170280205, 24144903948, 24118828538, 24092054724,
  24064583213, 24036414671, 24007549722, 23977989623, 23947736147, 23916789658, 23885150592, 23852819226, 23819795792, 23786080595,
  23751673776, 23716575430, 23680786337, 23644306493, 23607135846, 23569274296, 23530721695, 23491477845, 23451542498, 23410915488,
  23369596464, 23327585022, 23284880707, 23241483146, 23197391773, 23152605966, 23107125191, 23060948710, 23014076169, 22966506856,
  22918239848, 22869274160, 22819608742, 22769242479, 22718174352, 22666403110, 22613927434, 22560745933, 22506857144, 22452259701,
  22396951987, 22340932308, 22284198886, 22226750129, 22168584228, 22109698887, 22050092140, 21989761832, 21928705539, 21866921054,
  21804405726, 21741157195, 21677172548, 21612449056, 21546983792, 21480773689, 21413815583, 21346106146, 21277641881, 21208419172,
  21138434248, 21067683181, 20996161888, 20923866071, 20850791432, 20776933282, 20702286723, 20626846637, 20550607669, 20473564212,
  20395710397, 20317040064, 20237546751, 20157223667, 20076063754, 19994059455, 19911202797, 19827485352, 19742898191, 19657431833,
  19571076190, 19483820494, 19395653246, 19306562030, 19216533438, 19125552920, 19033604580, 18940670931, 18846732532, 18751767538,
  18655751040, 18558653340, 18461079992, 18363038918, 18264516739, 18165494470, 18065980054, 17965970609, 17865556831, 17764564419,
  17663073660, 17561081541, 17458585010, 17355580971, 17252066286, 17148037774, 17043492209, 16938420415, 16832824980, 16726702535,
  16620049664, 16512862899, 16405138720, 16296867366, 16188051409, 16078687167, 15968770916, 15858298846, 15747260636, 15635658845,
  15523489509, 15410748572, 15297431927, 15183535397, 15069054740, 14953985639, 14838316780, 14722050637, 14605182671, 14487708263,
  14369622713, 14250921240, 14131686750, 14011987621, 13891642515, 13770661044, 13649022929, 13526722669, 13403770052, 13280143990,
  13155838690, 13030943268, 12905356532, 12779072301, 12652084299, 12524386088, 12395971113, 12266832696, 12136981135, 12006392268,
  11875058973, 11742973934, 11610147705, 11476554607, 11342186850, 11207055142, 11071132545, 10934468251, 10797015402, 10658745743,
  10519650268, 10379719699, 10238944539, 10097335900, 9954862870, 9811515167, 9667282251, 9522153241, 9376139449, 9229206860,
  9081343619, 8932537537, 8782810356, 8632132926, 8480439864, 8327771718, 8174102016, 8019393643, 7863672458, 7706878301,
  7549046596, 7390102948, 7230068557, 7068914632, 6906620351, 6743169803, 6578538715, 6412701610, 6245639590, 6077329021,
  5907745404, 5736865014, 5564655540, 5391112946, 5216181901, 5039830576, 4862025412, 4682730676, 4501908174, 4319518125,
  4135516974, 3949859296, 3762495752, 3573384896, 3382454864, 3189643857, 2994884848, 2798104314, 2599221566, 2398148178,
  2194785590, 1989028240, 1780745035, 1569795009, 1356016060, 1139218602, 919180114, 695628936, 468233289, 236572708,
  0]

private def c170_out : List Nat :=
[0, 157553036, 314504960, 470855664, 626605033, 781752948, 936299283, 1090243906, 1243586677, 1396327451,
  1548466074, 1700002384, 1850936210, 2001267372, 2150995700, 2300121033, 2448643221, 2596562126, 2743877620, 2890589582,
  3036697901, 3182202472, 3327103200, 3471399998, 3615092786, 3758181491, 3900666049, 4042546402, 4183822500, 4324494300,
  4464561766, 4604024867, 4742883580, 4881137888, 5018787781, 5155833253, 5292274306, 5428110947, 5563343188, 5697971049,
  5831994555, 5965413735, 6098228624, 6230439262, 6362045693, 6493047966, 6623446134, 6753240255, 6882430391, 7011016608,
  7138998976, 7266377568, 7393152461, 7519323736, 7644891478, 7769855774, 7894216716, 8017974397, 8141128914, 8263680366,
  8385628857, 8506974491, 8627717376, 8747857620, 8867395334, 8986330631, 9104663626, 9222394435, 9339523177, 9456049971,
  9571974937, 9687298197, 9802019874, 9916140092, 10029658975, 10142576648, 10254893237, 10366608867, 10477723664, 10588237753,
  10698151261, 10807464313, 10916177034, 11024289548, 11131801980, 11238714453, 11345027089, 11450740009, 11555853333, 11660367179,
  11764281665, 11867596906, 11970313015, 12072430104, 12173948285, 12274867675, 12375188386, 12474910529, 12574034210, 12672559533,
  12770486598, 12867815502, 12964546337, 13060679195, 13156214164, 13251151326, 13345490760, 13439232539, 13532376732, 13624923401,
  13716872606, 13808224399, 13898978828, 13989135934, 14078695752, 14167658313, 14256023639, 14343791747, 14430962647, 14517536344,
  14603512837, 14688892116, 14773674163, 14857858954, 14941446454, 15024436623, 15106829410, 15188624756, 15269822592, 15350422841,
  15430425415, 15509830217, 15588637140, 15666846065, 15744456864, 15821469398, 15897883516, 15973699054, 16048915838, 16123533679,
  16197552377, 16270971717, 16343791472, 16416011400, 16487631245, 16558650735, 16629069583, 16698887486, 16768104124, 16836719161,
  16904732243, 16972142997, 17038951032, 17105155936, 17170757279, 17235754608, 17300147451, 17363935311, 17427117668, 17489693978,
  17551663671, 17613026151, 17673780793, 17733926944, 17793463920, 17852391006, 17910707453, 17968412477, 18025505257, 18081984932,
  18137850601, 18193101317, 18247736087, 18301753869, 18355153565, 18407934020, 18460094015, 18511632264, 18562547403, 18612837984,
  18662502465, 18711539195, 18759946392, 18807725477, 18854877853, 18901405268, 18947309619, 18992592236, 19037254431, 19081297473,
  19124722637, 19167531180, 19209724341, 19251303339, 19292269350, 19332623558, 19372367127, 19411501204, 19450026916, 19487945345,
  19525257529, 19561964541, 19598067488, 19633567351, 19668465064, 19702761653, 19736458098, 19769555388, 19802054632, 19833956725,
  19865262513, 19895972851, 19926088634, 19955610680, 19984539787, 20012876734, 20040622281, 20067777169, 20094342149, 20120317954,
  20145705265, 20170504745, 20194717067, 20218342886, 20241382898, 20263837717, 20285707842, 20306993815, 20327696158, 20347815924,
  20367353134, 20386308281, 20404681838, 20422474257, 20439685969, 20456317383, 20472368889, 20487840854, 20502733590, 20517047421,
  20530782650, 20543939558, 20556518405, 20568519427, 20579942802, 20590788722, 20601057356, 20610748851, 20619863330, 20628400854,
  20636361499, 20643745318, 20650552339, 20656782565, 20662435976, 20667512527, 20672012147, 20675934698, 20679280059, 20682048083,
  20684238595, 20685851395, 20686886255, 20687343437, 20687223603, 20686526344, 20685251311, 20683398037, 20680966025, 20677954839,
  20674363921, 20670192683, 20665441064, 20660108409, 20654194029, 20647697203, 20640617176, 20632953159, 20624704328, 20615869925,
  20606449054, 20596440782, 20585844139, 20574658222, 20562881983, 20550514333, 20537554254, 20524000575, 20509852420, 20495108644,
  20479767942, 20463828963, 20447290310, 20430150538, 20412408275, 20394061977, 20375110047, 20355550836, 20335382641, 20314603834,
  20293212597, 20271207054, 20248585267, 20225345438, 20201485607, 20177003442, 20151896862, 20126163643, 20099801356, 20072807737,
  20045180183, 20016916313, 19988013323, 19958468550, 19928279177, 19897442280, 19865954861, 19833813794, 19801015823, 19767557599,
  19733435653, 19698646393, 19663186107, 19627050917, 19590236941, 19552739995, 19514555733, 19475679635, 19436106998, 19395832922,
  19354852301, 19313159801, 19270749853, 19227616630, 19183754094, 19139155819, 19093815052, 19047724686, 19000877220, 18953264723,
  18904878788, 18855710475, 18805750274, 18754987958, 18703412526, 18651012084, 18597773688, 18543683151, 18488724759, 18432880919,
  18376131625, 18318452803, 18260386180, 18201930016, 18143144150, 18084055827, 18024570627, 17964686747, 17904398098, 17843707106,
  17782611911, 17721110632, 17659201370, 17596877816, 17534142422, 17470993228, 17407428251, 17343445490, 17279038400, 17214200350,
  17148938384, 17083259628, 17017143470, 16950583052, 16883594922, 16816172187, 16748317387, 16680052212, 16611340886, 16542176265,
  16472560840, 16402502040, 16331987659, 16261015267, 16189582395, 16117686566, 16045325261, 15972501033, 15899211334, 15825448410,
  15751209605, 15676497507, 15601309427, 15525653286, 15449515701, 15372877686, 15295747179, 15218121297, 15140090732, 15061481181,
  14982372927, 14902762956, 14822648211, 14742025595, 14660891966, 14579244139, 14497078885, 14414387025, 14331171143, 14247427868,
  14163153779, 14078345406, 13992999225, 13907105471, 13820666712, 13733679263, 13646139395, 13558043296, 13469380639, 13380153980,
  13290359350, 13199992690, 13109049887, 13017526761, 12925419065, 12832722478, 12739425680, 12645531140, 12551034315, 12455930581,
  12360215233, 12263883485, 12167018237, 12069687862, 11971711015, 11873097303, 11773826442, 11673892925, 11573306533, 11472046172,
  11370106042, 11267575253, 11164352606, 11060431913, 10955806891, 10850471095, 10744417962, 10637640806, 10530149918, 10421921126,
  10312947301, 10203221118, 10092753123, 9981517626, 9869506828, 9756731428, 9643164478, 9528855161, 9413756606, 9297840548,
  9181097969, 9063519580, 8945095873, 8825837945, 8705714871, 8584716357, 8462831849, 8340050451, 8216383460, 8091796846,
  7966278737, 7839816928, 7712433143, 7584098213, 7454746737, 7324419243, 7193089237, 7060719584, 6927336119, 6792878659,
  6657382603, 6520773529, 6383072611, 6244251028, 6104287927, 5963167366, 5820865037, 5677355427, 5532619600, 5386633881,
  5239373727, 5090815368, 4940926443, 4789702863, 4637089240, 4483053684, 4327562571, 4170580095, 4012067984, 3851986373,
  3690291614, 3526938179, 3361876616, 3195065353, 3026432387, 2855915760, 2683448265, 2508956176, 2332358568, 2153566738,
  1972481801, 1788997805, 1602983179, 1414296360, 1222774478, 1028226925, 830429747, 629109136, 423929731, 214463904,
  0]

private def c171_out : List Nat :=
[0, 156897456, 313196884, 468898174, 624001209, 778505867, 932412018, 1085719526, 1238428248, 1390538034,
  1542048724, 1692960152, 1843272140, 1992984520, 2142097134, 2290609834, 2438522486, 2585834962, 2732547144, 2878658922,
  3024170193, 3169080863, 3313390846, 3457100063, 3600208443, 3742715921, 3884622441, 4025927952, 4166632412, 4306735784,
  4446238038, 4585139150, 4723439103, 4861137886, 4998235493, 5134731925, 5270627187, 5405921291, 5540614256, 5674706105,
  5808196865, 5941086570, 6073375258, 6205062972, 6336149758, 6466635668, 6596520757, 6725805085, 6854488715, 6982571714,
  7110054154, 7236936109, 7363217656, 7488898877, 7613979857, 7738460684, 7862341449, 7985622244, 8108303165, 8230384314,
  8351865790, 8472747697, 8593030140, 8712713226, 8831797064, 8950281765, 9068167442, 9185454208, 9302142179, 9418231471,
  9533722201, 9648614488, 9762908450, 9876604208, 9989701882, 10102201592, 10214103460, 10325407606, 10436114152, 10546223218,
  10655734925, 10764649393, 10872966741, 10980687089, 11087810554, 11194337253, 11300267303, 11405600818, 11510337911, 11614478693,
  11718023275, 11820971765, 11923324269, 12025080894, 12126241750, 12226806944, 12326776581, 12426150763, 12524929587, 12623113148,
  12720701536, 12817694839, 12914093142, 13009896527, 13105105072, 13199718848, 13293737924, 13387162362, 13479992219, 13572227548,
  13663868397, 13754914806, 13845366812, 13935224444, 14024487726, 14113156675, 14201231302, 14288711611, 14375597602, 14461889267,
  14547586590, 14632689549, 14717198113, 14801112242, 14884431889, 14967156998, 15049287505, 15130823335, 15211764405, 15292110622,
  15371861883, 15451018075, 15529579074, 15607544747, 15684914949, 15761689523, 15837868301, 15913451102, 15988437733, 16062827988,
  16136621648, 16209818480, 16282418237, 16354420658, 16425825466, 16496632369, 16566841060, 16636451214, 16705462490, 16773874529,
  16841686954, 16908899370, 16975511360, 17041522490, 17106932303, 17171740322, 17235946047, 17299548955, 17362548497, 17424944100,
  17486735163, 17547921059, 17608501132, 17668474694, 17727841028, 17786599381, 17844748968, 17902288964, 17959218507, 18015536693,
  18071242574, 18126335156, 18180813394, 18234676190, 18287922389, 18340550771, 18392560049, 18443948860, 18494715758, 18544859201,
  18594377541, 18643268997, 18691534967, 18739176831, 18786196310, 18832595276, 18878375036, 18923536880, 18968082055, 19012011813,
  19055327390, 19098030003, 19140120851, 19181601088, 19222471877, 19262734362, 19302389669, 19341438906, 19379883135, 19417723374,
  19454960676, 19491596130, 19527630697, 19563065293, 19597900926, 19632138557, 19665779156, 19698823815, 19731273410, 19763128770,
  19794390733, 19825060177, 19855137903, 19884624692, 19913521308, 19941828495, 19969546977, 19996677490, 20023220750, 20049177424,
  20074548160, 20099333616, 20123534431, 20147151288, 20170184785, 20192635408, 20214503685, 20235790125, 20256495764, 20276620612,
  20296165150, 20315129837, 20333515112, 20351321393, 20368549078, 20385198544, 20401270146, 20416764184, 20431680971, 20446020799,
  20459783937, 20472970634, 20485581115, 20497615548, 20509074114, 20519956972, 20530264259, 20539996087, 20549152509, 20557733591,
  20565739377, 20573169885, 20580025111, 20586305025, 20592009573, 20597138676, 20601692189, 20605669982, 20609071900, 20611897761,
  20614147358, 20615820456, 20616917306, 20617438559, 20617383799, 20616752671, 20615544703, 20613759392, 20611396297, 20608454856,
  20604934475, 20600835086, 20596156028, 20590896610, 20585056107, 20578633760, 20571628777, 20564040331, 20555867660, 20547109865,
  20537766012, 20527835127, 20517316306, 20506208499, 20494510616, 20482221636, 20469340387, 20455865992, 20441797303, 20427133016,
  20411871780, 20396012198, 20379552826, 20362492292, 20344829053, 20326561515, 20307688029, 20288206895, 20268116487, 20247414990,
  20226100530, 20204171173, 20181625124, 20158460426, 20134674753, 20110266029, 20085232034, 20059570345, 20033278704, 20006354514,
  19978795401, 19950598569, 19921761362, 19892280972, 19862154484, 19831378908, 19799951129, 19767867901, 19735125885, 19701721626,
  19667651543, 19632911938, 19597498945, 19561408697, 19524637026, 19487179601, 19449031920, 19410189299, 19370646856, 19330399506,
  19289441937, 19247768603, 19205373700, 19162251216, 19118394753, 19073797587, 19028452641, 18982352449, 18935489114, 18887854268,
  18839439012, 18790233880, 18740228692, 18689412501, 18637773469, 18585298715, 18531974122, 18477784056, 18422711011, 18366735084,
  18309832327, 18252543500, 18194866873, 18136800704, 18078404833, 18019706506, 17960611302, 17901117418, 17841218765, 17780917768,
  17720212568, 17659101285, 17597582018, 17535648460, 17473303062, 17410543864, 17347368883, 17283776118, 17219759024, 17155310970,
  17090439000, 17025150239, 16959424077, 16893253655, 16826655521, 16759622782, 16692157978, 16624282799, 16555961469, 16487186844,
  16417961415, 16348292611, 16278168226, 16207585830, 16136542954, 16065037121, 15993065812, 15920631580, 15847731877, 15774358949,
  15700510140, 15626188038, 15551389954, 15476123808, 15400376219, 15324128199, 15247387688, 15170151802, 15092511233, 15014291678,
  14935573420, 14856353445, 14776628696, 14696396076, 14615652443, 14534394612, 14452619353, 14370317489, 14287491603, 14204138324,
  14120254231, 14035835854, 13950879669, 13865375911, 13779327148, 13692729695, 13605579823, 13517873720, 13429601059, 13340764396,
  13251359762, 13161383098, 13070830291, 12979697161, 12887979461, 12795672869, 12702766067, 12609261523, 12515154694, 12420440956,
  12325115604, 12229173852, 12132698600, 12035758220, 11938171369, 11839947653, 11741066788, 11641523267, 11541326871, 11440456506,
  11338906372, 11236765579, 11133932928, 11030402231, 10926167204, 10821221404, 10715558266, 10609171106, 10502070213, 10394231417,
  10285647588, 10176311401, 10066233402, 9955387901, 9843767099, 9731381695, 9618204741, 9504285419, 9389576860, 9274050797,
  9157698214, 9040509821, 8922476109, 8803608177, 8683875099, 8563266581, 8441772068, 8319380666, 8196103671, 8071907053,
  7946778940, 7820707127, 7693713338, 7565768404, 7436806924, 7306869426, 7175929416, 7043949759, 6910956290, 6776888826,
  6641782766, 6505563688, 6368252766, 6229821179, 6090248074, 5949517509, 5807605176, 5664485562, 5520139731, 5374544008,
  5227673850, 5079505486, 4930006557, 4779172973, 4626949346, 4473303786, 4318202669, 4161610189, 4003488074, 3843796459,
  3682491696, 3519528257, 3354856690, 3188435423, 3020192453, 2850065822, 2677988323, 2503886230, 2327678617, 2149276783,
  1968581842, 1785487842, 1599863211, 1411566388, 1220434502, 1026276945, 828869763, 627939148, 423149739, 214073908,
  0]

private def c172_m0 : List Nat :=
[0, 155254128, 309916062, 463985680, 617462852, 770347440, 922639298, 1074338270, 1225444208, 1375956975,
  1525876440, 1675202482, 1823934990, 1972073863, 2119619010, 2266570346, 2412927794, 2558691284, 2703860753, 2848436146,
  2992417414, 3135804515, 3278597415, 3420796084, 3562400500, 3703410647, 3843826514, 3983648097, 4122875397, 4261508421,
  4399547182, 4536991697, 4673841989, 4810098085, 4945760019, 5080827829, 5215301559, 5349181257, 5482466975, 5615158769,
  5747256699, 5878760830, 6009671230, 6139987971, 6269711128, 6398840780, 6527377009, 6655319901, 6782669544, 6909426029,
  7035589450, 7161159905, 7286137494, 7410522318, 7534314482, 7657514093, 7780121261, 7902136097, 8023558714, 8144389226,
  8264627748, 8384274398, 8503329295, 8621792558, 8739664309, 8856944669, 8973633762, 9089731710, 9205238638, 9320154670,
  9434479931, 9548214546, 9661358640, 9773912338, 9885875765, 9997249045, 10108032302, 10218225659, 10327829239, 10436843164,
  10545267555, 10653102531, 10760348211, 10867004712, 10973072149, 11078550636, 11183440286, 11287741208, 11391453510, 11494577299,
  11597112680, 11699059764, 11800418656, 11901189460, 12001372275, 12100967198, 12199974321, 12298393733, 12396225519, 12493469763,
  12590126543, 12686195934, 12781678006, 12876572823, 12970880445, 13064600926, 13157734315, 13250280656, 13342239986, 13433612338,
  13524397737, 13614596203, 13704207749, 13793232383, 13881670104, 13969520907, 14056784779, 14143461702, 14229551647, 14315054579,
  14399970454, 14484299220, 14568040816, 14651195173, 14733762212, 14815741844, 14897133971, 14977938486, 15058155271, 15137784198,
  15216825127, 15295277910, 15373142384, 15450418377, 15527105703, 15603204164, 15678713550, 15753633637, 15827964187, 15901704949,
  15974855657, 16047416030, 16119385773, 16190764573, 16261552102, 16331748015, 16401351950, 16470363526, 16538782343, 16606607983,
  16673840008, 16740477958, 16806521354, 16871969693, 16936822450, 17001079074, 17064738990, 17127801597, 17190266266, 17252132340,
  17313399132, 17374065923, 17434131962, 17493596464, 17552458606, 17610717528, 17668372328, 17725422061, 17781865736, 17837702314,
  17892930701, 17947549746, 18001558238, 18054954897, 18107738370, 18159907219, 18211459915, 18262394822, 18312710175, 18362407341,
  18411487670, 18459952494, 18507803126, 18555041220, 18601668579, 18647686446, 18693096047, 18737898565, 18782095191, 18825687097,
  18868675438, 18911061351, 18952845930, 18994030276, 19034615474, 19074602589, 19113992670, 19152786721, 19190985702, 19228590607,
  19265602468, 19302022189, 19337850630, 19373088742, 19407737431, 19441797611, 19475270318, 19508156374, 19540456553, 19572171642,
  19603302464, 19633849767, 19663814281, 19693196717, 19721997768, 19750218108, 19777858421, 19804919373, 19831401582, 19857305645,
  19882632173, 19907381755, 19931555025, 19955152534, 19978174720, 20000622065, 20022495031, 20043794604, 20064520752, 20084673909,
  20104254490, 20123262888, 20141699478, 20159564613, 20176858626, 20193581830, 20209734481, 20225316850, 20240329186, 20254771717,
  20268644650, 20281948169, 20294682402, 20306847489, 20318443550, 20329470681, 20339928956, 20349818388, 20359139006, 20367890814,
  20376073794, 20383687903, 20390733075, 20397209218, 20403116218, 20408453893, 20413222078, 20417420583, 20421049191, 20424107660,
  20426595721, 20428513588, 20429861872, 20430640126, 20430847962, 20430484875, 20429550332, 20428043860, 20425964865, 20423312724,
  20420087335, 20416288008, 20411914022, 20406964623, 20401439024, 20395336405, 20388655910, 20381396750, 20373557999, 20365138695,
  20356137840, 20346554501, 20336387603, 20325636031, 20314298739, 20302374531, 20289862502, 20276761482, 20263070142, 20248787109,
  20233910963, 20218440238, 20202373541, 20185709307, 20168445920, 20150581712, 20132114963, 20113044026, 20093367068, 20073082196,
  20052187458, 20030681039, 20008560966, 19985824897, 19962470738, 19938496254, 19913899008, 19888676725, 19862826796, 19836346831,
  19809234023, 19781485702, 19753099048, 19724071136, 19694398964, 19664079408, 19633109212, 19601485029, 19569203396, 19536260725,
  19502653311, 19468377284, 19433428771, 19397803600, 19361497439, 19324505784, 19286823950, 19248447056, 19209370018, 19169587528,
  19129094044, 19087883769, 19045950697, 19003288440, 18959890285, 18915749169, 18870857640, 18825207820, 18778791361, 18731599387,
  18683622460, 18634850430, 18585272383, 18534876523, 18483650014, 18431578792, 18378647282, 18324838052, 18270131284, 18214503137,
  18158490625, 18102092044, 18045305662, 17988129739, 17930624114, 17872816033, 17814611074, 17756007435, 17696999028, 17637588277,
  17577773323, 17517552285, 17456923264, 17395879951, 17334424798, 17272555845, 17210271109, 17147568589, 17084441740, 17020883931,
  16956902206, 16892503691, 16827667775, 16762387599, 16696679710, 16630537217, 16563962658, 16496977724, 16429546639, 16361662259,
  16293327076, 16224548517, 16155314377, 16085622226, 16015469596, 15944854009, 15873772945, 15802228958, 15730219500, 15657736817,
  15584778253, 15511346396, 15437438557, 15363062657, 15288205313, 15212847539, 15136997273, 15060651632, 14983901308, 14906571998,
  14828743986, 14750414256, 14671579753, 14592237378, 14512383990, 14432016404, 14351131391, 14269719772, 14187784132, 14105321098,
  14022327251, 13938799119, 13854733179, 13770119666, 13684961148, 13599253940, 13512994313, 13426178455, 13338796039, 13250849621,
  13162335233, 13073248814, 12983586252, 12893343367, 12802515912, 12711099566, 12619083009, 12526468711, 12433252128, 12339428636,
  12244993530, 12149942023, 12054357016, 11958306882, 11861610276, 11764276806, 11666286186, 11567632910, 11468326759, 11368346639,
  11267686750, 11166436202, 11064493796, 10961853344, 10858508563, 10754453008, 10649680116, 10544183201, 10437972554, 10331024003,
  10223330419, 10114884477, 10005696723, 9895741468, 9785010912, 9673515753, 9561229044, 9448199968, 9334381654, 9219745837,
  9104283499, 8987985351, 8870841885, 8752864198, 8634021365, 8514303093, 8393698826, 8272197669, 8149810919, 8026504546,
  7902266678, 7777085110, 7650981566, 7523926877, 7395855642, 7266808389, 7136758625, 7005669213, 6873565990, 6740388771,
  6606172956, 6470844124, 6334423447, 6196882106, 6058199246, 5918358926, 5777336838, 5635107469, 5491651883, 5346946405,
  5200966492, 5053688374, 4905079690, 4755136351, 4603802969, 4451047655, 4296836783, 4141134549, 3983902679, 3825101309,
  3664686791, 3502613597, 3338832275, 3173301254, 3005948529, 2836712143, 2665524890, 2492313042, 2316995675, 2139484087,
  1959679391, 1777475636, 1592741251, 1405334673, 1215093032, 1021825720, 825308783, 625268413, 421369249, 213183663,
  0]

private def c172_out : List Nat :=
[0, 155253295, 309914399, 463983191, 617459541, 770343311, 922634354, 1074332515, 1225437646, 1375949609,
  1525868275, 1675193521, 1823925237, 1972063323, 2119607686, 2266558242, 2412914914, 2558677632, 2703846333, 2848420962,
  2992401470, 3135787815, 3278579963, 3420777884, 3562381556, 3703390963, 3843806094, 3983626945, 4122853517, 4261485818,
  4399523859, 4536967659, 4673817239, 4810072628, 4945733859, 5080800971, 5215274007, 5349153015, 5482438047, 5615129159,
  5747226412, 5878729870, 6009639601, 6139955677, 6269678174, 6398807170, 6527342747, 6655284991, 6782633990, 6909389835,
  7035552621, 7161122445, 7286099407, 7410483609, 7534275155, 7657474152, 7780080711, 7902094942, 8023516958, 8144346873,
  8264584803, 8384230865, 8503285178, 8621747862, 8739619038, 8856898828, 8973587355, 9089684742, 9205191113, 9320106592,
  9434431305, 9548165376, 9661308930, 9773862093, 9885824989, 9997197742, 10107980477, 10218173316, 10327776383, 10436789799,
  10545213685, 10653048160, 10760293344, 10866949353, 10973016303, 11078494307, 11183383478, 11287683926, 11391395758, 11494519081,
  11597054001, 11699000628, 11800359068, 11901129424, 12001311795, 12100906278, 12199912966, 12298331948, 12396163308, 12493407130,
  12590063493, 12686132471, 12781614134, 12876508547, 12970815769, 13064535854, 13157668852, 13250214806, 13342173754, 13433545727,
  13524330752, 13614528848, 13704140029, 13793164301, 13881601665, 13969452115, 14056715639, 14143392218, 14229481823, 14314984420,
  14399899964, 14484228403, 14567969677, 14651123716, 14733690441, 14815669763, 14897061585, 14977865799, 15058082287, 15137710921,
  15216751562, 15295204061, 15373068255, 15450343972, 15527031027, 15603129221, 15678638344, 15753558172, 15827888467, 15901628978,
  15974779440, 16047339571, 16119309076, 16190687642, 16261474942, 16331670630, 16401274343, 16470285701, 16538704305, 16606529736,
  16673761556, 16740399306, 16806442505, 16871890652, 16936743220, 17000999660, 17064659396, 17127721827, 17190186324, 17252052230,
  17313318857, 17373985488, 17434051371, 17493515721, 17552377715, 17610636493, 17668291153, 17725340750, 17781784293, 17837620742,
  17892849004, 17947467929, 18001476305, 18054872852, 18107656216, 18159824961, 18211377557, 18262312368, 18312627628, 18362324706,
  18411404950, 18459869693, 18507720248, 18554958269, 18601585558, 18647603359, 18693012898, 18737815358, 18782011929, 18825603784,
  18868592077, 18910977946, 18952762484, 18993946794, 19034531959, 19074519045, 19113909100, 19152703128, 19190902090, 19228506980,
  19265518829, 19301938541, 19337766977, 19373005087, 19407653777, 19441713962, 19475186677, 19508072744, 19540372938, 19572088044,
  19603218887, 19633766214, 19663730756, 19693113223, 19721914308, 19750134685, 19777775038, 19804836034, 19831318289, 19857222402,
  19882548982, 19907298620, 19931471948, 19955069518, 19978091769, 20000539181, 20022412217, 20043711863, 20064438087, 20084591323,
  20104171986, 20123180469, 20141617147, 20159482373, 20176776480, 20193499780, 20209652530, 20225235001, 20240247441, 20254690079,
  20268563122, 20281866754, 20294601102, 20306766308, 20318362490, 20329389745, 20339848146, 20349737707, 20359058456, 20367810398,
  20375993514, 20383607762, 20390653075, 20397129362, 20403036508, 20408374332, 20413142669, 20417341328, 20420970093, 20424028721,
  20426516943, 20428434974, 20429783424, 20430561847, 20430769854, 20430406940, 20429472573, 20427966278, 20425887463, 20423235504,
  20420010300, 20416211160, 20411837363, 20406888156, 20401362751, 20395260327, 20388580030, 20381321070, 20373482522, 20365063423,
  20356062775, 20346479645, 20336312958, 20325561600, 20314224524, 20302300533, 20289788724, 20276687925, 20262996808, 20248714000,
  20233838082, 20218367587, 20202301122, 20185637121, 20168373970, 20150510000, 20132043490, 20112972795, 20093296080, 20073011453,
  20052116962, 20030610793, 20008490971, 19985755155, 19962401251, 19938427024, 19913830036, 19888608014, 19862758347, 19836278647,
  19809166105, 19781418052, 19753031668, 19724004027, 19694332128, 19664012846, 19633042926, 19601419022, 19569137669, 19536195279,
  19502588149, 19468312407, 19433364181, 19397739299, 19361433428, 19324442065, 19286760524, 19248383925, 19209307184, 19169524992,
  19129031808, 19087821835, 19045889067, 19003227115, 18959829267, 18915688459, 18870797240, 18825147731, 18778731584, 18731539924,
  18683563312, 18634791599, 18585213871, 18534818331, 18483592144, 18431521245, 18378590060, 18324781156, 18270074715, 18214446897,
  18158434714, 18102036462, 18045250409, 17988074815, 17930569519, 17872761766, 17814557136, 17755953826, 17696945747, 17637535325,
  17577720700, 17517499991, 17456871299, 17395828315, 17334373491, 17272504867, 17210220460, 17147518269, 17084391749, 17020834269,
  16956852873, 16892454687, 16827619099, 16762339251, 16696631691, 16630489526, 16563915296, 16496930691, 16429499935, 16361615884,
  16293281030, 16224502800, 16155268989, 16085577167, 16015424865, 15944809607, 15873728872, 15802185214, 15730176085, 15657693731,
  15584735496, 15511303968, 15437396458, 15363020887, 15288163872, 15212806427, 15136956490, 15060611178, 14983861183, 14906532202,
  14828704518, 14750375117, 14671540942, 14592198896, 14512345837, 14431978580, 14351093896, 14269682606, 14187747294, 14105284589,
  14022291071, 13938763268, 13854697657, 13770084473, 13684926284, 13599219405, 13512960107, 13426144578, 13338762491, 13250816402,
  13162302342, 13073216252, 12983554019, 12893311463, 12802484337, 12711068320, 12619052092, 12526438122, 12433221867, 12339398704,
  12244963927, 12149912749, 12054328071, 11958278266, 11861581989, 11764248848, 11666258557, 11567605610, 11468299788, 11368319997,
  11267660437, 11166410218, 11064468141, 10961828018, 10858483566, 10754428340, 10649655777, 10544159191, 10437948873, 10331000651,
  10223307396, 10114861783, 10005674358, 9895719432, 9784989205, 9673494375, 9561207995, 9448179248, 9334361263, 9219725775,
  9104263766, 8987965947, 8870822810, 8752845452, 8634002948, 8514285004, 8393681066, 8272180238, 8149793817, 8026487773,
  7902250234, 7777068995, 7650965780, 7523911420, 7395840514, 7266793590, 7136744154, 7005655071, 6873552177, 6740375287,
  6606159801, 6470831297, 6334410949, 6196869937, 6058187406, 5918347415, 5777325656, 5635096616, 5491641359, 5346936210,
  5200956626, 5053678837, 4905070482, 4755127472, 4603794419, 4451039433, 4296828890, 4141126984, 3983895443, 3825094402,
  3664680213, 3502607348, 3338826355, 3173295662, 3005943266, 2836707209, 2665520285, 2492308766, 2316991728, 2139480468,
  1959676101, 1777472675, 1592738619, 1405332370, 1215091058, 1021824075, 825307467, 625267426, 421368591, 213183334,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 520 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 390 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 94235016 94965520 1000000 tailC_130_1024 390 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 250185926140 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    250185926140 * 730504 ^ 80 ≤ 4 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 4 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 520, (runPrimalTours 520 130 1024 80 (gsInitList180 520)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 520) (b := 130) (epsP := 1024) (s_sub_b := 390) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 94235016) (bp := 94965520) (p := 730504) (q := 1000000)
    (D := 1000000000) (A := 250185926140) (B := 4) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 520 170 44000 7 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 350) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 520 171 44000 1 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 349) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 520 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 348) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 520 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 348) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 520 172 44000 23 c171_out = c172_out := by
  have ha0 : runPrimalTours 520 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 520 172 44000 23 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 520 172 44000 t c171_out) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 520 172 44000 14 9 c171_out).trans
        ((congrArg (runPrimalTours 520 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 520 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 520 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 155253290 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 520 W14_D_FIN W14_EPS_172 (runCone 520 w14OuterCone c172_out) = 155253290 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 155253290 D24 (1021977 * 1021977) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 520 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 520 520 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 520 520 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 520, (gsSchedUQ24_180 520 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 520 w14OuterStages = (runPrimalTours 520 172 W14_EPS_172 23 (runPrimalTours 520 171 W14_EPS_172 1 (runPrimalTours 520 170 W14_EPS_172 7 (runPrimalTours 520 130 W14_EPS_PRE 80 (gsInitList180 520))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 520 w14OuterStages = (runPrimalTours 520 172 44000 23 (runPrimalTours 520 171 44000 1 (runPrimalTours 520 170 44000 7 (runPrimalTours 520 130 1024 80 (gsInitList180 520))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 520, (runPrimalTours 520 170 44000 7 (runPrimalTours 520 130 1024 80 (gsInitList180 520))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h_stage0_le r hr
  have h2 : ∀ r ≤ 520, (runPrimalTours 520 171 44000 1 (runPrimalTours 520 170 44000 7 (runPrimalTours 520 130 1024 80 (gsInitList180 520)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 520 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 520) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 520) (le_refl 520)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 520) (le_refl 520)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 155253290 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 520 W14_D_FIN W14_EPS_172
            (runCone 520 w14OuterCone (gsSchedUQ24_180 520 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 520 W14_D_FIN W14_EPS_172 (runCone 520 w14OuterCone c172_out) := hmono_n
      _ = 155253290 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((155253290 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1021977 * 1021977 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
