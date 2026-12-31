import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 499` Hermite Multiplier (`gamma = 850157 / 10000 = 85.015700`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 170x6 -> 171x1 -> 172x25` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `149076286` (`gamma_exact = 85.014305 <= 85.015700`).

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
def W14_GAMMA_NUM : Nat := 850157
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 170 6 W14_EPS_172
  , .primal 171 1 W14_EPS_172
  , .primal 172 25 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨172, 172, W14_EPS_172⟩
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
[0, 1257892224, 2510732672, 3758521344, 5001258240, 6238943360, 7471576704, 8699158272, 9921688064, 11139166080,
  12351592320, 13558966784, 14761289472, 15958560384, 17150779520, 18337946880, 19520062464, 20697126272, 21869138304, 23036098560,
  24198007040, 25354863744, 26506668672, 27653421824, 28795123200, 29931772800, 31063370624, 32189916672, 33311410944, 34427853440,
  35539244160, 36645583104, 37746870272, 38843105664, 39934289280, 41020421120, 42101501184, 43177529472, 44248505984, 45314430720,
  46375303680, 47431124864, 48481894272, 49527611904, 50568277760, 51603891840, 52634454144, 53659964672, 54680423424, 55695830400,
  56706185600, 57711489024, 58711740672, 59706940544, 60697088640, 61682184960, 62662229504, 63637222272, 64607163264, 65572052480,
  66531889920, 67486675584, 68436409472, 69381091584, 70320721920, 71255300480, 72184827264, 73109302272, 74028725504, 74943096960,
  75852416640, 76756684544, 77655900672, 78550065024, 79439177600, 80323238400, 81202247424, 82076204672, 82945110144, 83808963840,
  84667765760, 85521515904, 86370214272, 87213860864, 88052455680, 88885998720, 89714489984, 90537929472, 91356317184, 92169653120,
  92977937280, 93781169664, 94579350272, 95372479104, 96160556160, 96943581440, 97721554944, 98494476672, 99262346624, 100025164800,
  100782931200, 101535645824, 102283308672, 103025919744, 103763479040, 104495986560, 105223442304, 105945846272, 106663198464, 107375498880,
  108082747520, 108784944384, 109482089472, 110174182784, 110861224320, 111543214080, 112220152064, 112892038272, 113558872704, 114220655360,
  114877386240, 115529065344, 116175692672, 116817268224, 117453792000, 118085264000, 118711684224, 119333052672, 119949369344, 120560634240,
  121166847360, 121768008704, 122364118272, 122955176064, 123541182080, 124122136320, 124698038784, 125268889472, 125834688384, 126395435520,
  126951130880, 127501774464, 128047366272, 128587906304, 129123394560, 129653831040, 130179215744, 130699548672, 131214829824, 131725059200,
  132230236800, 132730362624, 133225436672, 133715458944, 134200429440, 134680348160, 135155215104, 135625030272, 136089793664, 136549505280,
  137004165120, 137453773184, 137898329472, 138337833984, 138772286720, 139201687680, 139626036864, 140045334272, 140459579904, 140868773760,
  141272915840, 141672006144, 142066044672, 142455031424, 142838966400, 143217849600, 143591681024, 143960460672, 144324188544, 144682864640,
  145036488960, 145385061504, 145728582272, 146067051264, 146400468480, 146728833920, 147052147584, 147370409472, 147683619584, 147991777920,
  148294884480, 148592939264, 148885942272, 149173893504, 149456792960, 149734640640, 150007436544, 150275180672, 150537873024, 150795513600,
  151048102400, 151295639424, 151538124672, 151775558144, 152007939840, 152235269760, 152457547904, 152674774272, 152886948864, 153094071680,
  153296142720, 153493161984, 153685129472, 153872045184, 154053909120, 154230721280, 154402481664, 154569190272, 154730847104, 154887452160,
  155039005440, 155185506944, 155326956672, 155463354624, 155594700800, 155720995200, 155842237824, 155958428672, 156069567744, 156175655040,
  156276690560, 156372674304, 156463606272, 156549486464, 156630314880, 156706091520, 156776816384, 156842489472, 156903110784, 156958680320,
  157009198080, 157054664064, 157095078272, 157130440704, 157160751360, 157186010240, 157206217344, 157221372672, 157231476224, 157236528000,
  157236528000, 157231476224, 157221372672, 157206217344, 157186010240, 157160751360, 157130440704, 157095078272, 157054664064, 157009198080,
  156958680320, 156903110784, 156842489472, 156776816384, 156706091520, 156630314880, 156549486464, 156463606272, 156372674304, 156276690560,
  156175655040, 156069567744, 155958428672, 155842237824, 155720995200, 155594700800, 155463354624, 155326956672, 155185506944, 155039005440,
  154887452160, 154730847104, 154569190272, 154402481664, 154230721280, 154053909120, 153872045184, 153685129472, 153493161984, 153296142720,
  153094071680, 152886948864, 152674774272, 152457547904, 152235269760, 152007939840, 151775558144, 151538124672, 151295639424, 151048102400,
  150795513600, 150537873024, 150275180672, 150007436544, 149734640640, 149456792960, 149173893504, 148885942272, 148592939264, 148294884480,
  147991777920, 147683619584, 147370409472, 147052147584, 146728833920, 146400468480, 146067051264, 145728582272, 145385061504, 145036488960,
  144682864640, 144324188544, 143960460672, 143591681024, 143217849600, 142838966400, 142455031424, 142066044672, 141672006144, 141272915840,
  140868773760, 140459579904, 140045334272, 139626036864, 139201687680, 138772286720, 138337833984, 137898329472, 137453773184, 137004165120,
  136549505280, 136089793664, 135625030272, 135155215104, 134680348160, 134200429440, 133715458944, 133225436672, 132730362624, 132230236800,
  131725059200, 131214829824, 130699548672, 130179215744, 129653831040, 129123394560, 128587906304, 128047366272, 127501774464, 126951130880,
  126395435520, 125834688384, 125268889472, 124698038784, 124122136320, 123541182080, 122955176064, 122364118272, 121768008704, 121166847360,
  120560634240, 119949369344, 119333052672, 118711684224, 118085264000, 117453792000, 116817268224, 116175692672, 115529065344, 114877386240,
  114220655360, 113558872704, 112892038272, 112220152064, 111543214080, 110861224320, 110174182784, 109482089472, 108784944384, 108082747520,
  107375498880, 106663198464, 105945846272, 105223442304, 104495986560, 103763479040, 103025919744, 102283308672, 101535645824, 100782931200,
  100025164800, 99262346624, 98494476672, 97721554944, 96943581440, 96160556160, 95372479104, 94579350272, 93781169664, 92977937280,
  92169653120, 91356317184, 90537929472, 89714489984, 88885998720, 88052455680, 87213860864, 86370214272, 85521515904, 84667765760,
  83808963840, 82945110144, 82076204672, 81202247424, 80323238400, 79439177600, 78550065024, 77655900672, 76756684544, 75852416640,
  74943096960, 74028725504, 73109302272, 72184827264, 71255300480, 70320721920, 69381091584, 68436409472, 67486675584, 66531889920,
  65572052480, 64607163264, 63637222272, 62662229504, 61682184960, 60697088640, 59706940544, 58711740672, 57711489024, 56706185600,
  55695830400, 54680423424, 53659964672, 52634454144, 51603891840, 50568277760, 49527611904, 48481894272, 47431124864, 46375303680,
  45314430720, 44248505984, 43177529472, 42101501184, 41020421120, 39934289280, 38843105664, 37746870272, 36645583104, 35539244160,
  34427853440, 33311410944, 32189916672, 31063370624, 29931772800, 28795123200, 27653421824, 26506668672, 25354863744, 24198007040,
  23036098560, 21869138304, 20697126272, 19520062464, 18337946880, 17150779520, 15958560384, 14761289472, 13558966784, 12351592320,
  11139166080, 9921688064, 8699158272, 7471576704, 6238943360, 5001258240, 3758521344, 2510732672, 1257892224, 0]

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
[0, 180304465, 359889206, 538754202, 716899433, 894324879, 1071030523, 1247016346, 1422282331, 1596828463,
  1770654726, 1943761106, 2116147591, 2287814168, 2458760827, 2628987558, 2798494353, 2967281205, 3135348108, 3302695058,
  3469322052, 3635229088, 3800416166, 3964883286, 4128630452, 4291657667, 4453964937, 4615552269, 4776419672, 4936567156,
  5095994733, 5254702416, 5412690220, 5569958160, 5726506255, 5882334523, 6037442985, 6191831663, 6345500580, 6498449760,
  6650679230, 6802189016, 6952979147, 7103049652, 7252400562, 7401031909, 7548943725, 7696136043, 7842608898, 7988362325,
  8133396361, 8277711042, 8421306406, 8564182491, 8706339335, 8847776978, 8988495458, 9128494816, 9267775091, 9406336323,
  9544178552, 9681301818, 9817706161, 9953391620, 10088358234, 10222606041, 10356135079, 10488945385, 10621036996, 10752409946,
  10883064270, 11013000000, 11142217169, 11270715806, 11398495939, 11525557595, 11651900799, 11777525573, 11902431937, 12026619908,
  12150089502, 12272840731, 12394873604, 12516188128, 12636784304, 12756662132, 12875821607, 12994262720, 13111985457, 13228989801,
  13345275729, 13460843214, 13575692222, 13689822714, 13803234646, 13915927967, 14027902619, 14139158537, 14249695648, 14359513873,
  14468613124, 14576993303, 14684654305, 14791596013, 14897818301, 15003321032, 15108104057, 15212167214, 15315510329, 15418133213,
  15520035663, 15621217458, 15721678359, 15821418146, 15920436618, 16018733590, 16116308893, 16213162375, 16309293899, 16404703349,
  16499390620, 16593355621, 16686598276, 16779118523, 16870916313, 16961991611, 17052344395, 17141974655, 17230882392, 17319067621,
  17406530367, 17493270665, 17579288562, 17664584115, 17749157391, 17833008465, 17916137422, 17998544356, 18080229370, 18161192572,
  18241434081, 18320954021, 18399752524, 18477829728, 18555185778, 18631820825, 18707735024, 18782928536, 18857401527, 18931154167,
  19004186630, 19076499095, 19148091743, 19218964763, 19289118358, 19358552730, 19427268085, 19495264628, 19562542565, 19629102102,
  19694943445, 19760066800, 19824472376, 19888160381, 19951131021, 20013384499, 20074921016, 20135740770, 20195843955, 20255230763,
  20313901382, 20371855994, 20429094777, 20485617905, 20541425546, 20596517862, 20650895009, 20704557137, 20757504392, 20809736913,
  20861254832, 20912058271, 20962147343, 21011522152, 21060182794, 21108129353, 21155361904, 21201880510, 21247685222, 21292776080,
  21337153112, 21380816332, 21423765741, 21466001327, 21507523065, 21548330911, 21588424808, 21627804681, 21666470439, 21704421973,
  21741659156, 21778181843, 21813989867, 21849083042, 21883461161, 21917123995, 21950071293, 21982302779, 22013818152, 22044617088,
  22074699234, 22104064210, 22132711609, 22160640992, 22187851892, 22214343808, 22240116206, 22265168517, 22289500135, 22313110416,
  22335998674, 22358164183, 22379606171, 22400323822, 22420316270, 22439582598, 22458121835, 22475932953, 22493014862, 22509366409,
  22524986371, 22539873453, 22554026280, 22567443392, 22580123239, 22592064169, 22603264421, 22613722114, 22623435231, 22632401602,
  22640618883, 22648084519, 22654800634, 22660769395, 22665992850, 22670472885, 22674211434, 22677210392, 22679472338, 22680998490,
  22681790675, 22681850682, 22681180263, 22679781133, 22677654969, 22674803412, 22671228064, 22666930444, 22661912081, 22656174465,
  22649719048, 22642547245, 22634660433, 22626059903, 22616746956, 22606722854, 22595988821, 22584546043, 22572395617, 22559538651,
  22545976215, 22531709338, 22516739010, 22501066182, 22484691764, 22467616627, 22449841547, 22431367314, 22412194677, 22392324343,
  22371756978, 22350493206, 22328534283, 22305881983, 22282536671, 22258498782, 22233768593, 22208346335, 22182232314, 22155426671,
  22127929501, 22099741585, 22070862918, 22041293448, 22011033075, 21980081651, 21948438978, 21916104808, 21883078975, 21849361127,
  21814950862, 21779847723, 21744051339, 21707561143, 21670376513, 21632496915, 21593921610, 21554650245, 21514682109, 21474016278,
  21432651766, 21390587524, 21347822438, 21304355488, 21260185423, 21215310924, 21169730600, 21123442987, 21076446720, 21028740183,
  20980321680, 20931189436, 20881341855, 20830777131, 20779492967, 20727487397, 20674758266, 20621303149, 20567119841, 20512205689,
  20456558334, 20400174863, 20343052548, 20285188460, 20226579534, 20167222604, 20107114344, 20046251256, 19984629723, 19922245976,
  19859096085, 19795175969, 19730481328, 19665007866, 19598750893, 19531705511, 19463866601, 19395228809, 19325786529, 19255533890,
  19184464733, 19112572597, 19039850690, 18966291954, 18891888832, 18816633351, 18740517082, 18663531097, 18585665916, 18506911450,
  18427256930, 18346690859, 18265200819, 18182773404, 18099394063, 18015046899, 17929714427, 17843377204, 17756013387, 17667598066,
  17578101543, 17488129371, 17397689474, 17306768472, 17215347380, 17123434140, 17031025872, 16938213271, 16844822036, 16750932453,
  16656541511, 16561646156, 16466243294, 16370329786, 16273902451, 16176958062, 16079487445, 15981493186, 15882971918, 15783920223,
  15684334635, 15584211633, 15483541456, 15382326676, 15280563611, 15178248536, 15075377643, 14971940610, 14867939996, 14763371837,
  14658232077, 14552516608, 14446221255, 14339341774, 14231873850, 14123806168, 14015141201, 13905874411, 13796001180, 13685516807,
  13574416511, 13462783198, 13350685246, 13237941316, 13124561021, 13010524082, 12895824999, 12780473559, 12664448674, 12547744550,
  12430450305, 12312464745, 12193781690, 12074394864, 11954297830, 11833484032, 11711946792, 11589696408, 11466708718, 11342976600,
  11218492738, 11093267686, 10967275765, 10840509184, 10712978652, 10584657231, 10455594114, 10325742442, 10195073960, 10063579661,
  9931250269, 9798076287, 9664068825, 9529196971, 9393450445, 9256818705, 9119290872, 8980878257, 8841546845, 8701284781,
  8560079876, 8417953872, 8274877618, 8130785733, 7985718764, 7839650238, 7692543041, 7544423033, 7395230053, 7244999525,
  7093657053, 6941223839, 6787671091, 6632977986, 6477128615, 6320098704, 6161862775, 6002401932, 5841692540, 5679710100,
  5516430886, 5351822589, 5185881171, 5018551302, 4849801154, 4679597167, 4507903608, 4334682282, 4159893410, 3983493436,
  3805436935, 3625674568, 3444164889, 3260836034, 3075626204, 2888468371, 2699289014, 2508007443, 2314535232, 2118773821,
  1920617648, 1719935619, 1516586770, 1310408997, 1101212716, 888775405, 672825404, 453030934, 228971530, 0]

private def eVec130 : List Nat :=
[0, 9373392, 18713196, 28019135, 37290933, 46528318, 55731021, 64898773, 74031310, 83128370,
  92189693, 101215021, 110204100, 119156677, 128072503, 136951330, 145792914, 154597013, 163363388, 172091800,
  180782016, 189433805, 198046936, 206621182, 215156321, 223652129, 232108388, 240524881, 248901394, 257237716,
  265533637, 273788952, 282003456, 290176947, 298309228, 306400101, 314449373, 322456853, 330422351, 338345682,
  346226661, 354065108, 361860843, 369613690, 377323476, 384990028, 392613179, 400192760, 407728610, 415220565,
  422668467, 430072158, 437431486, 444746297, 452016442, 459241774, 466422149, 473557423, 480647458, 487692115,
  494691259, 501644758, 508552480, 515414297, 522230083, 528999715, 535723072, 542400033, 549030483, 555614307,
  562151392, 568641629, 575084909, 581481127, 587830180, 594131966, 600386387, 606593345, 612752746, 618864497,
  624928508, 630944691, 636912959, 642833229, 648705418, 654529448, 660305239, 666032716, 671711806, 677342437,
  682924540, 688458046, 693942891, 699379010, 704766343, 710104829, 715394410, 720635032, 725826640, 730969182,
  736062608, 741106871, 746101923, 751047721, 755944223, 760791386, 765589173, 770337547, 775036472, 779685915,
  784285845, 788836230, 793337044, 797788261, 802189861, 806541824, 810844136, 815096786, 819299763, 823453064,
  827556684, 831610626, 835614891, 839569486, 843474421, 847329707, 851135358, 854891392, 858597830, 862254693,
  865862006, 869419799, 872928100, 876386943, 879796363, 883156397, 886467085, 889728470, 892940596, 896103509,
  899217258, 902281895, 905297473, 908264046, 911181673, 914050413, 916870326, 919641477, 922363930, 925037752,
  927663013, 930239783, 932768135, 935248142, 937679882, 940063431, 942398869, 944686277, 946925737, 949117334,
  951261153, 953357282, 955405809, 957406825, 959360420, 961266689, 963125725, 964937623, 966702482, 968420399,
  970091475, 971715809, 973293504, 974824663, 976309390, 977747792, 979139975, 980486046, 981786115, 983040291,
  984248686, 985411411, 986528579, 987600305, 988626703, 989607888, 990543979, 991435091, 992281344, 993082857,
  993839750, 994552143, 995220159, 995843920, 996423549, 996959170, 997450908, 997898887, 998303234, 998664076,
  998981539, 999255751, 999486842, 999674940, 999820174, 999922675, 999982573, 1000000000, 999975087, 999907967,
  999798772, 999647636, 999454691, 999220072, 998943914, 998626350, 998267517, 997867550, 997426585, 996944757,
  996422204, 995859063, 995255470, 994611564, 993927481, 993203361, 992439341, 991635560, 990792156, 989909269,
  988987038, 988025602, 987025100, 985985673, 984907461, 983790603, 982635240, 981441511, 980209558, 978939522,
  977631541, 976285758, 974902463, 973481945, 972024490, 970530382, 968999903, 967433333, 965830950, 964193028,
  962519842, 960811663, 959068759, 957291399, 955479846, 953634364, 951755214, 949842656, 947896945, 945918337,
  943907085, 941863440, 939787652, 937679967, 935540631, 933369888, 931167979, 928935143, 926671619, 924377642,
  922053448, 919699268, 917315333, 914901872, 912459112, 909987278, 907486595, 904957283, 902399564, 899813655,
  897199774, 894558136, 891888954, 889192440, 886468805, 883718257, 880941002, 878137247, 875307196, 872451050,
  869569010, 866661276, 863728045, 860769513, 857785875, 854777325, 851744052, 848686249, 845604103, 842497802,
  839367532, 836213477, 833035819, 829834741, 826610423, 823363043, 820092779, 816799807, 813484301, 810146435,
  806786381, 803404310, 800000390, 796574791, 793127678, 789659217, 786169573, 782658908, 779127385, 775575163,
  772002401, 768409259, 764795892, 761162456, 757509105, 753835993, 750143272, 746431092, 742699604, 738948955,
  735179294, 731390765, 727583516, 723757688, 719913427, 716050872, 712170165, 708271446, 704354853, 700420524,
  696468594, 692499200, 688512476, 684508555, 680487570, 676449651, 672394928, 668323532, 664235591, 660131231,
  656010579, 651873760, 647720899, 643552119, 639367543, 635167291, 630951485, 626720245, 622473688, 618211933,
  613935097, 609643296, 605336644, 601015257, 596679246, 592328726, 587963808, 583584601, 579191217, 574783764,
  570362351, 565940938, 561519525, 557098112, 552676699, 548255286, 543833873, 539412460, 534991047, 530569634,
  526148221, 521726808, 517305395, 512883982, 508462569, 504041156, 499619743, 495198330, 490776917, 486355504,
  481934091, 477512678, 473091265, 468669852, 464248439, 459827026, 455405613, 450984200, 446562787, 442141374,
  437719961, 433298548, 428877135, 424455722, 420034309, 415612896, 411191483, 406770070, 402348657, 397927244,
  393505831, 389084418, 384663005, 380241592, 375820179, 371398766, 366977353, 362555940, 358134527, 353713114,
  349291701, 344870288, 340448875, 336027462, 331606049, 327184636, 322763222, 318341808, 313920394, 309498980,
  305077566, 300656152, 296234738, 291813324, 287391910, 282970496, 278549082, 274127668, 269706254, 265284840,
  260863426, 256442012, 252020598, 247599184, 243177770, 238756356, 234334942, 229913528, 225492114, 221070700,
  216649286, 212227872, 207806458, 203385044, 198963630, 194542216, 190120802, 185699388, 181277974, 176856560,
  172435146, 168013732, 163592318, 159170904, 154749490, 150328076, 145906662, 141485248, 137063834, 132642420,
  128221006, 123799592, 119378178, 114956764, 110535350, 106113936, 101692522, 97271108, 92849694, 88428280,
  84006866, 79585452, 75164038, 70742624, 66321210, 61899796, 57478382, 53056968, 48635554, 44214140,
  39792726, 35371312, 30949898, 26528484, 22107070, 17685656, 13264242, 8842828, 4421414, 0]

private def u130 : List Nat :=
[0, 180304466, 359889207, 538754203, 716899434, 894324880, 1071030524, 1247016347, 1422282332, 1596828464,
  1770654727, 1943761107, 2116147592, 2287814169, 2458760828, 2628987559, 2798494354, 2967281206, 3135348109, 3302695059,
  3469322053, 3635229089, 3800416167, 3964883287, 4128630453, 4291657668, 4453964938, 4615552270, 4776419673, 4936567157,
  5095994734, 5254702417, 5412690221, 5569958161, 5726506256, 5882334524, 6037442986, 6191831664, 6345500581, 6498449761,
  6650679231, 6802189017, 6952979148, 7103049653, 7252400563, 7401031910, 7548943726, 7696136044, 7842608899, 7988362326,
  8133396362, 8277711043, 8421306407, 8564182492, 8706339336, 8847776979, 8988495459, 9128494817, 9267775092, 9406336324,
  9544178553, 9681301819, 9817706162, 9953391621, 10088358235, 10222606042, 10356135080, 10488945386, 10621036997, 10752409947,
  10883064271, 11013000001, 11142217170, 11270715807, 11398495940, 11525557596, 11651900800, 11777525574, 11902431938, 12026619909,
  12150089503, 12272840732, 12394873605, 12516188129, 12636784305, 12756662133, 12875821608, 12994262721, 13111985458, 13228989802,
  13345275730, 13460843215, 13575692223, 13689822715, 13803234647, 13915927968, 14027902620, 14139158538, 14249695649, 14359513874,
  14468613125, 14576993304, 14684654306, 14791596014, 14897818302, 15003321033, 15108104058, 15212167215, 15315510330, 15418133214,
  15520035664, 15621217459, 15721678360, 15821418147, 15920436619, 16018733591, 16116308894, 16213162376, 16309293900, 16404703350,
  16499390621, 16593355622, 16686598277, 16779118524, 16870916314, 16961991612, 17052344396, 17141974656, 17230882393, 17319067622,
  17406530368, 17493270666, 17579288563, 17664584116, 17749157392, 17833008466, 17916137423, 17998544357, 18080229371, 18161192573,
  18241434082, 18320954022, 18399752525, 18477829729, 18555185779, 18631820826, 18707735025, 18782928537, 18857401528, 18931154168,
  19004186631, 19076499096, 19148091744, 19218964764, 19289118359, 19358552731, 19427268086, 19495264629, 19562542566, 19629102103,
  19694943446, 19760066801, 19824472377, 19888160382, 19951131022, 20013384500, 20074921017, 20135740771, 20195843956, 20255230764,
  20313901383, 20371855995, 20429094778, 20485617906, 20541425547, 20596517863, 20650895010, 20704557138, 20757504393, 20809736914,
  20861254833, 20912058272, 20962147344, 21011522153, 21060182795, 21108129354, 21155361905, 21201880511, 21247685223, 21292776081,
  21337153113, 21380816333, 21423765742, 21466001328, 21507523066, 21548330912, 21588424809, 21627804682, 21666470440, 21704421974,
  21741659157, 21778181844, 21813989868, 21849083043, 21883461162, 21917123996, 21950071294, 21982302780, 22013818153, 22044617089,
  22074699235, 22104064211, 22132711610, 22160640993, 22187851893, 22214343809, 22240116207, 22265168518, 22289500136, 22313110417,
  22335998675, 22358164184, 22379606172, 22400323823, 22420316271, 22439582599, 22458121836, 22475932954, 22493014863, 22509366410,
  22524986372, 22539873454, 22554026281, 22567443393, 22580123240, 22592064170, 22603264422, 22613722115, 22623435232, 22632401603,
  22640618884, 22648084520, 22654800635, 22660769396, 22665992851, 22670472886, 22674211435, 22677210393, 22679472339, 22680998491,
  22681790676, 22681850683, 22681180264, 22679781134, 22677654970, 22674803413, 22671228065, 22666930445, 22661912082, 22656174466,
  22649719049, 22642547246, 22634660434, 22626059904, 22616746957, 22606722855, 22595988822, 22584546044, 22572395618, 22559538652,
  22545976216, 22531709339, 22516739011, 22501066183, 22484691765, 22467616628, 22449841548, 22431367315, 22412194678, 22392324344,
  22371756979, 22350493207, 22328534284, 22305881984, 22282536672, 22258498783, 22233768594, 22208346336, 22182232315, 22155426672,
  22127929502, 22099741586, 22070862919, 22041293449, 22011033076, 21980081652, 21948438979, 21916104809, 21883078976, 21849361128,
  21814950863, 21779847724, 21744051340, 21707561144, 21670376514, 21632496916, 21593921611, 21554650246, 21514682110, 21474016279,
  21432651767, 21390587525, 21347822439, 21304355489, 21260185424, 21215310925, 21169730601, 21123442988, 21076446721, 21028740184,
  20980321681, 20931189437, 20881341856, 20830777132, 20779492968, 20727487398, 20674758267, 20621303150, 20567119842, 20512205690,
  20456558335, 20400174864, 20343052549, 20285188461, 20226579535, 20167222605, 20107114345, 20046251257, 19984629724, 19922245977,
  19859096086, 19795175970, 19730481329, 19665007867, 19598750894, 19531705512, 19463866602, 19395228810, 19325786530, 19255533891,
  19184464734, 19112572598, 19039850691, 18966291955, 18891888833, 18816633352, 18740517083, 18663531098, 18585665917, 18506911451,
  18427256931, 18346690860, 18265200820, 18182773405, 18099394064, 18015046900, 17929714428, 17843377205, 17756013388, 17667598067,
  17578101544, 17488129372, 17397689475, 17306768473, 17215347381, 17123434141, 17031025873, 16938213272, 16844822037, 16750932454,
  16656541512, 16561646157, 16466243295, 16370329787, 16273902452, 16176958063, 16079487446, 15981493187, 15882971919, 15783920224,
  15684334636, 15584211634, 15483541457, 15382326677, 15280563612, 15178248537, 15075377644, 14971940611, 14867939997, 14763371838,
  14658232078, 14552516609, 14446221256, 14339341775, 14231873851, 14123806169, 14015141202, 13905874412, 13796001181, 13685516808,
  13574416512, 13462783199, 13350685247, 13237941317, 13124561022, 13010524083, 12895825000, 12780473560, 12664448675, 12547744551,
  12430450306, 12312464746, 12193781691, 12074394865, 11954297831, 11833484033, 11711946793, 11589696409, 11466708719, 11342976601,
  11218492739, 11093267687, 10967275766, 10840509185, 10712978653, 10584657232, 10455594115, 10325742443, 10195073961, 10063579662,
  9931250270, 9798076288, 9664068826, 9529196972, 9393450446, 9256818706, 9119290873, 8980878258, 8841546846, 8701284782,
  8560079877, 8417953873, 8274877619, 8130785734, 7985718765, 7839650239, 7692543042, 7544423034, 7395230054, 7244999526,
  7093657054, 6941223840, 6787671092, 6632977987, 6477128616, 6320098705, 6161862776, 6002401933, 5841692541, 5679710101,
  5516430887, 5351822590, 5185881172, 5018551303, 4849801155, 4679597168, 4507903609, 4334682283, 4159893411, 3983493437,
  3805436936, 3625674569, 3444164890, 3260836035, 3075626205, 2888468372, 2699289015, 2508007444, 2314535233, 2118773822,
  1920617649, 1719935620, 1516586771, 1310408998, 1101212717, 888775406, 672825405, 453030935, 228971531, 0]

private def c170_out : List Nat :=
[0, 151625020, 302644715, 453058993, 602867770, 752070969, 900668520, 1048660361, 1196046438, 1342826703,
  1489001114, 1634569637, 1779532245, 1923888916, 2067639634, 2210784391, 2353323183, 2495256014, 2636582893, 2777303835,
  2917418860, 3056927993, 3195831266, 3334128713, 3471820375, 3608906297, 3745386527, 3881261119, 4016530131, 4151193625,
  4285251667, 4418704326, 4551551675, 4683793791, 4815430755, 4946462651, 5076889565, 5206711587, 5335928810, 5464541331,
  5592549248, 5719952662, 5846751675, 5972946393, 6098536922, 6223523372, 6347905853, 6471684478, 6594859361, 6717430617,
  6839398363, 6960762717, 7081523798, 7201681725, 7321236619, 7440188600, 7558537789, 7676284308, 7793428279, 7909969824,
  8025909064, 8141246120, 8255981113, 8370114163, 8483645390, 8596574913, 8708902850, 8820629317, 8931754430, 9042278303,
  9152201048, 9261522776, 9370243595, 9478363616, 9585882952, 9692801714, 9799120009, 9904837942, 10009955615, 10114473126,
  10218390569, 10321708035, 10424425614, 10526543392, 10628061450, 10728979865, 10829298708, 10929018047, 11028137944, 11126658456,
  11224579635, 11321901528, 11418624174, 11514747609, 11610271861, 11705196953, 11799522901, 11893249714, 11986377397, 12078905947,
  12170835355, 12262165603, 12352896666, 12443028510, 12532561093, 12621494366, 12709828269, 12797562734, 12884697683, 12971233029,
  13057168675, 13142504514, 13227240428, 13311376290, 13394911961, 13477847290, 13560182115, 13641916261, 13723049541, 13803581755,
  13883512690, 13962842120, 14041569803, 14119695485, 14197218894, 14274139745, 14350457736, 14426172550, 14501283850, 14575791284,
  14649694481, 14722993051, 14795686584, 14867774651, 14939256801, 15010132563, 15080401443, 15150062922, 15219116458, 15287561483,
  15355397402, 15422623593, 15489239404, 15555244154, 15620637130, 15685417585, 15749584737, 15813137767, 15876075816, 15938397986,
  16000103332, 16061190864, 16121659541, 16181508268, 16240735893, 16299341199, 16357322902, 16414679641, 16471409972, 16527512354,
  16582985139, 16637826547, 16692038011, 16745620945, 16798577107, 16850908404, 16902616178, 16953701751, 17004166402, 17054011417,
  17103238063, 17151847589, 17199841226, 17247220159, 17293985581, 17340138667, 17385680573, 17430612437, 17474935352, 17518650364,
  17561758556, 17604261045, 17646158822, 17687452830, 17728144105, 17768233636, 17807722421, 17846611580, 17884902015, 17922594582,
  17959690147, 17996189612, 18032093805, 18067403533, 18102119584, 18136242727, 18169773711, 18202713297, 18235062226, 18266821188,
  18297990854, 18328571907, 18358565009, 18387970866, 18416790100, 18445023218, 18472670770, 18499733288, 18526211832, 18552106431,
  18577417587, 18602145781, 18626291472, 18649855100, 18672837082, 18695237815, 18717057675, 18738296981, 18758956065, 18779035238,
  18798534789, 18817454985, 18835796070, 18853558229, 18870741663, 18887346547, 18903373036, 18918821260, 18933691287, 18947983202,
  18961697064, 18974832908, 18987390745, 18999370562, 19010772320, 19021595956, 19031841339, 19041508355, 19050596863, 19059106696,
  19067037661, 19074389536, 19081162590, 19087357492, 19092973839, 19098011289, 19102469381, 19106347626, 19109645594, 19112362733,
  19114498462, 19116052726, 19117024876, 19117414230, 19117220073, 19116441657, 19115078198, 19113128879, 19110592948, 19107469515,
  19103757654, 19099456400, 19094564856, 19089081980, 19083006690, 19076337973, 19069074663, 19061215892, 19052760519, 19043707245,
  19034054725, 19023801568, 19012946334, 19001487658, 18989424000, 18976753770, 18963475323, 18949586962, 18935087065, 18919973820,
  18904245355, 18887899738, 18870935176, 18853349715, 18835141028, 18816307039, 18796845529, 18776754074, 18756030417, 18734671958,
  18712676322, 18690040710, 18666762464, 18642838772, 18618266716, 18593043301, 18567165407, 18540629783, 18513433084, 18485571847,
  18457042484, 18427841288, 18397964385, 18367407899, 18336167651, 18304239298, 18271618326, 18238300036, 18204279533, 18169551714,
  18134111252, 18097952581, 18061069879, 18023457112, 17985107858, 17946015370, 17906172544, 17865571884, 17824205462, 17782064876,
  17739141191, 17695424902, 17650905784, 17605572842, 17559414185, 17512416873, 17464566724, 17415848028, 17366243196, 17315732225,
  17264291046, 17212462066, 17160243545, 17107695322, 17054844643, 17001597087, 16947950851, 16893899846, 16839446497, 16784588945,
  16729325310, 16673653691, 16617567781, 16561070031, 16504158480, 16446831147, 16389086030, 16330916583, 16272316177, 16213291854,
  16153850741, 16093972227, 16033649453, 15972898966, 15911713875, 15850096719, 15788069187, 15725595504, 15662668526, 15599290745,
  15535469588, 15471192850, 15406458101, 15341262873, 15275604688, 15209481026, 15142894442, 15075842386, 15008317105, 14940315943,
  14871841488, 14802891052, 14733472554, 14663572613, 14593172241, 14522279378, 14450891139, 14379098218, 14306726311, 14233855701,
  14160483373, 14086606272, 14012221299, 13937325313, 13861915129, 13785987518, 13709533301, 13632555063, 13555049432, 13477012987,
  13398442258, 13319333721, 13239677610, 13159476495, 13078726690, 12997424466, 12915566010, 12833140997, 12750151982, 12666594996,
  12582465980, 12497760821, 12412475339, 12326605286, 12240146342, 12153087188, 12065430292, 11977171111, 11888305021, 11798827317,
  11708733212, 11618105607, 11527012875, 11435273672, 11342897604, 11249864386, 11156168513, 11061819765, 10966797047, 10871094560,
  10774801414, 10677816410, 10580133360, 10481745981, 10382647828, 10282832338, 10182292826, 10081039581, 9979048433, 9876312252,
  9772823712, 9668593360, 9563595507, 9457822353, 9351284597, 9243955291, 9135883617, 9027022706, 8917344291, 8806839356,
  8695498611, 8583312547, 8470292262, 8356406832, 8241645962, 8125999097, 8009455343, 7892025996, 7773677026, 7654396561,
  7534172395, 7413026253, 7290928967, 7167815134, 7043725283, 6918632921, 6792500911, 6665355090, 6537135274, 6407876862,
  6277505432, 6146042158, 6013458219, 5879732762, 5744849844, 5608785159, 5471513192, 5333015008, 5193266932, 5052244422,
  4909923706, 4766272424, 4621286487, 4474910508, 4327112596, 4177859127, 4027114295, 3874839828, 3720995860, 3565538744,
  3408422952, 3249599033, 3089025414, 2926630091, 2762351108, 2596121257, 2427866812, 2257506847, 2084952661, 1910105367,
  1732859015, 1553082032, 1370632856, 1185348618, 997038708, 805479174, 610396206, 411454444, 208226260, 0]

private def c171_out : List Nat :=
[0, 150808253, 301015251, 450620915, 599625174, 748027964, 895829229, 1043028918, 1189626989, 1335623404,
  1481018134, 1625811155, 1770002449, 1913592005, 2056579816, 2198965883, 2340750211, 2481932813, 2622513707, 2762492915,
  2901870464, 3040646387, 3178820721, 3316393507, 3453364792, 3589734626, 3725503063, 3860670162, 3995235985, 4129200598,
  4262564071, 4395326477, 4527487893, 4659048399, 4790008079, 4920367019, 5050125308, 5179283037, 5307840303, 5435797202,
  5563153834, 5689910299, 5816066701, 5941623146, 6066579740, 6190936592, 6314693813, 6437851514, 6560409807, 6682368807,
  6803728629, 6924489389, 7044651204, 7164214190, 7283178465, 7401544148, 7519311356, 7636480207, 7753050819, 7869023310,
  7984397798, 8099174399, 8213353229, 8326934404, 8439918039, 8552304247, 8664093140, 8775284829, 8885879424, 8995877032,
  9105277759, 9214081709, 9322288987, 9429899701, 9536913957, 9643331857, 9749153501, 9854378985, 9959008402, 10063041840,
  10166479385, 10269321122, 10371567130, 10473217485, 10574272258, 10674731516, 10774595319, 10873863724, 10972536782, 11070614539,
  11168097035, 11264984304, 11361276375, 11456973271, 11552075008, 11646581596, 11740493039, 11833809334, 11926530473, 12018656440,
  12110187211, 12201122755, 12291463031, 12381207992, 12470357581, 12558911732, 12646870371, 12734233413, 12821000766, 12907172326,
  12992747979, 13077727601, 13162111058, 13245898206, 13329088887, 13411682933, 13493680162, 13575080382, 13655883386, 13736088954,
  13815696855, 13894706840, 13973118649, 14050932004, 14128146614, 14204762171, 14280778352, 14356194814, 14431011199, 14505227130,
  14578842212, 14651856029, 14724268146, 14796078107, 14867285436, 14937889632, 15007890172, 15077286508, 15146078067, 15214264250,
  15281844429, 15348817948, 15415184121, 15480942230, 15546091524, 15610631217, 15674560486, 15737878469, 15800584262, 15862676918,
  15924155444, 15985018795, 16045265875, 16104895528, 16163906536, 16222297612, 16280067394, 16337214437, 16393737200, 16449634034,
  16504903161, 16559545983, 16613563885, 16666958593, 16719731983, 16771885367, 16823420040, 16874337253, 16924638264, 16974324313,
  17023396621, 17071856391, 17119704783, 17166942964, 17213572082, 17259593267, 17305007632, 17349816244, 17394020125, 17437620332,
  17480617958, 17523013969, 17564809285, 17606004918, 17646601834, 17686601007, 17726003532, 17764810290, 17803022114, 17840639847,
  17877664370, 17914096488, 17949936987, 17985186633, 18019846175, 18053916342, 18087397873, 18120291488, 18152597858, 18184317634,
  18215451479, 18246000036, 18275963990, 18305343945, 18334140389, 18362353855, 18389984855, 18417034428, 18443502589, 18469389821,
  18494696588, 18519423333, 18543570477, 18567138421, 18590127546, 18612538210, 18634370717, 18655625384, 18676302505, 18696402354,
  18715925182, 18734871218, 18753240633, 18771033613, 18788250319, 18804890891, 18820955445, 18836444037, 18851356736, 18865693589,
  18879454618, 18892639822, 18905249174, 18917282623, 18928740093, 18939621442, 18949926544, 18959655247, 18968807372, 18977382715,
  18985381043, 18992802611, 18999648072, 19005917015, 19011609086, 19016723817, 19021260708, 19025219320, 19028599094, 19031399440,
  19033620292, 19035260992, 19036320852, 19036799149, 19036695127, 19036007997, 19034736935, 19032881182, 19030439842, 19027411983,
  19023796634, 19019592893, 19014799713, 19009416007, 19003440757, 18996872793, 18989711240, 18981954954, 18973602632, 18964652926,
  18955104442, 18944955739, 18934205448, 18922852027, 18910893884, 18898329374, 18885156799, 18871374535, 18856980770, 18841973632,
  18826351190, 18810111650, 18793253059, 18775773092, 18757669676, 18738940593, 18719583423, 18699595910, 18678975460, 18657719700,
  18635825837, 18613291217, 18590113034, 18566288375, 18541814253, 18516687554, 18490905035, 18464463360, 18437359075, 18409588601,
  18381148243, 18352034137, 18322242418, 18291768919, 18260609313, 18228759099, 18196213595, 18162967922, 18129016996, 18094355507,
  18058977911, 18022878407, 17986050984, 17948489246, 17910186471, 17871135585, 17831329122, 17790759188, 17749417417, 17707294912,
  17664382209, 17620669130, 17576144729, 17530797171, 17484613576, 17437579829, 17389680297, 17340897477, 17291211468, 17240598323,
  17189599108, 17138212092, 17086435535, 17034329276, 16981920561, 16929114969, 16875910697, 16822301656, 16768290271, 16713874683,
  16659053012, 16603823357, 16548179411, 16492123625, 16435654038, 16378768669, 16321465516, 16263738033, 16205579591, 16146997232,
  16087998083, 16028561533, 15968680723, 15908372200, 15847629073, 15786453881, 15724868314, 15662836595, 15600351581, 15537415764,
  15474036571, 15410201797, 15345909013, 15281155749, 15215939528, 15150257830, 15084113210, 15017503118, 14950419801, 14882860604,
  14814828113, 14746319641, 14677343107, 14607885130, 14537926722, 14467475823, 14396529548, 14325178591, 14253248648, 14180820002,
  14107889638, 14034454501, 13960511492, 13886057470, 13811089251, 13735603604, 13659591352, 13583055078, 13505991411, 13428396930,
  13350268165, 13271601592, 13192387446, 13112628295, 13032320454, 12951460194, 12870043702, 12788060653, 12705513602, 12622398580,
  12538711528, 12454448333, 12369604815, 12284176726, 12198159746, 12111542556, 12024327624, 11936510407, 11848086281, 11759050541,
  11669398400, 11579212760, 11488561992, 11397264753, 11305330649, 11212739396, 11119485487, 11025578703, 10930997950, 10835737428,
  10739886247, 10643343207, 10546102121, 10448156706, 10349500517, 10250126991, 10150029443, 10049218162, 9947668978, 9845374761,
  9742328186, 9638539798, 9533983909, 9428652719, 9322556927, 9215669585, 9108039875, 8999620928, 8890384477, 8780321506,
  8669422725, 8557678625, 8445100304, 8331656838, 8217337932, 8102133031, 7986031241, 7869043858, 7751136852, 7632298351,
  7512516149, 7391811971, 7270156649, 7147484780, 7023836894, 6899186496, 6773496450, 6646792593, 6519014741, 6390198293,
  6260268827, 6129247517, 5997105542, 5863822049, 5729381096, 5593758375, 5456928372, 5318872153, 5179566042, 5038985496,
  4897106744, 4753897427, 4609353455, 4463419440, 4316063492, 4167251987, 4016949119, 3865116616, 3711714613, 3556699462,
  3400025634, 3241643679, 3081512024, 2919558665, 2755721646, 2589933759, 2422121278, 2252203277, 2080091055, 1905685726,
  1728881338, 1549546319, 1367539108, 1182696834, 994828888, 803711318, 609070314, 410570516, 207784296, 0]

private def c172_m0 : List Nat :=
[0, 149076720, 297559211, 445447451, 592741424, 739441119, 885546532, 1031057664, 1175974523, 1320297120,
  1464025473, 1607159605, 1749699543, 1891645321, 2032996978, 2173754557, 2313918105, 2453487675, 2592463323, 2730845110,
  2868633099, 3005827360, 3142427963, 3278434985, 3413848503, 3548668601, 3682895363, 3816528878, 3949569237, 4082016534,
  4213870867, 4345132336, 4475801043, 4605877092, 4735360589, 4864251645, 4992550372, 5120256881, 5247371287, 5373893706,
  5499824255, 5625163052, 5749910218, 5874065873, 5997630140, 6120603141, 6242985000, 6364775840, 6485975787, 6606584965,
  6726603499, 6846031514, 6964869135, 7083116486, 7200773693, 7317840879, 7434318167, 7550205680, 7665503540, 7780211867,
  7894330782, 8007860403, 8120800846, 8233152228, 8344914662, 8456088260, 8566673133, 8676669388, 8786077131, 8894896469,
  9003127511, 9110770364, 9217825130, 9324291910, 9430170799, 9535461891, 9640165274, 9744281033, 9847809251, 9950750008,
  10053103378, 10154869431, 10256048231, 10356639837, 10456644304, 10556061682, 10654892013, 10753135336, 10850791682, 10947861077,
  11044343541, 11140239088, 11235547724, 11330269449, 11424404258, 11517952139, 11610913072, 11703287029, 11795073975, 11886273866,
  11976886650, 12066912266, 12156350644, 12245201706, 12333465363, 12421141518, 12508230063, 12594730879, 12680643839, 12765968803,
  12850705623, 12934854136, 13018414170, 13101385539, 13183768045, 13265561477, 13346765612, 13427380212, 13507405026, 13586839788,
  13665684217, 13743938017, 13821600876, 13898672467, 13975152444, 14051040444, 14126336087, 14201038973, 14275148684, 14348664781,
  14421586806, 14493914278, 14565646695, 14636783531, 14707324237, 14777268237, 14846614929, 14915363685, 14983513848, 15051064730,
  15118015613, 15184365747, 15250114345, 15315260585, 15379803607, 15443742508, 15507076344, 15569804124, 15631924808, 15693437303,
  15754340459, 15814633063, 15874313836, 15933381424, 15991834390, 16049671205, 16106890233, 16163489708, 16219470998, 16274835453,
  16329584404, 16383719165, 16437241390, 16490152881, 16542454882, 16594148619, 16645235275, 16695716040, 16745592087, 16794864570,
  16843534627, 16891603351, 16939071844, 16985941191, 17032212457, 17077886690, 17122964894, 17167448030, 17211337092, 17254633111,
  17297336992, 17339449594, 17380971869, 17421904722, 17462249067, 17502005941, 17541176165, 17579760514, 17617759774, 17655174769,
  17692006246, 17728254936, 17763921549, 17799006778, 17833511297, 17867435791, 17900780926, 17933547319, 17965735568, 17997346282,
  18028380052, 18058837511, 18088719211, 18118025589, 18146757127, 18174914287, 18202498056, 18229508401, 18255945756, 18281810536,
  18307103136, 18331823928, 18355973267, 18379551485, 18402558895, 18424995753, 18446862330, 18468158876, 18488885618, 18509042763,
  18528630496, 18547648943, 18566098246, 18583978524, 18601289873, 18618032367, 18634206020, 18649810860, 18664846891, 18679314095,
  18693212429, 18706541827, 18719302198, 18731493426, 18743115330, 18754167746, 18764650483, 18774563324, 18783906027, 18792678323,
  18800880426, 18808512947, 18815575439, 18822067514, 18827988667, 18833338365, 18838116135, 18842321383, 18845953486, 18849012342,
  18851497262, 18853407523, 18854742372, 18855501022, 18855682653, 18855286409, 18854311501, 18852757003, 18850621954, 18847905354,
  18844606271, 18840723630, 18836256316, 18831203283, 18825563334, 18819335566, 18812518807, 18805111729, 18797112959, 18788521077,
  18779334617, 18769552186, 18759172219, 18748193100, 18736613161, 18724430681, 18711644015, 18698251328, 18684250728, 18669640263,
  18654418118, 18638582320, 18622130526, 18605060643, 18587370437, 18569057469, 18550119465, 18530553816, 18510358132, 18489529605,
  18468065566, 18445963195, 18423219567, 18399831680, 18375796409, 18351110499, 18325770603, 18299773257, 18273114874, 18245791749,
  18217800012, 18189135790, 18159794911, 18129773042, 18099065680, 18067668139, 18035575539, 18002782796, 17969284602, 17935075415,
  17900149437, 17864500663, 17828122704, 17791008849, 17753152033, 17714544805, 17675179287, 17635047130, 17594139459, 17552446835,
  17509959109, 17466665367, 17422553813, 17377611610, 17331824694, 17285177492, 17237652570, 17189230110, 17139886272, 17090158069,
  17040043797, 16989541724, 16938650110, 16887428794, 16835905022, 16783984372, 16731665042, 16678940944, 16625814502, 16572283857,
  16518347128, 16464002416, 16409243413, 16354072570, 16298487926, 16242487499, 16186069288, 16129226748, 16071953249, 16014255833,
  15956141627, 15897590020, 15838594153, 15779170573, 15719312389, 15659022140, 15598321515, 15537174739, 15475574668, 15413523794,
  15351029544, 15288079713, 15224671871, 15160803550, 15096472272, 15031675517, 14966415840, 14900690691, 14834492317, 14767818062,
  14700670514, 14633046984, 14564955393, 14496382358, 14427308893, 14357742936, 14287681604, 14217215589, 14146170588, 14074626885,
  14002581464, 13930031270, 13856973204, 13783404125, 13709320848, 13634720144, 13559592834, 13483941503, 13407762779, 13331053241,
  13253809418, 13176027788, 13097698584, 13018824376, 12939401478, 12859426160, 12778894611, 12697796505, 12616134396, 12533904317,
  12451102207, 12367723954, 12283765379, 12199222233, 12114090196, 12028357949, 11942027960, 11855095686, 11767556503, 11679405706,
  11590638508, 11501337810, 11411571985, 11321159688, 11230110527, 11138404216, 11046035249, 10953013407, 10859317596, 10764942016,
  10669975777, 10574317680, 10477961537, 10380901065, 10283129819, 10184641236, 10085428631, 9985502293, 9884838052, 9783428777,
  9681267144, 9578363699, 9474692753, 9370246506, 9265035657, 9159033257, 9052288490, 8944754486, 8836402978, 8727224949,
  8617211110, 8506351953, 8394658575, 8282100052, 8168666089, 8054346131, 7939129284, 7823026843, 7706004780, 7588051222,
  7469153963, 7349334728, 7228564348, 7106777422, 6984014478, 6860249023, 6735443920, 6609625006, 6482732097, 6354800591,
  6225756068, 6095619701, 5964362669, 5831964118, 5698408107, 5563670328, 5427725268, 5290553991, 5152132822, 5012437219,
  4871443410, 4729119035, 4585460005, 4440410932, 4293939927, 4146013364, 3996595439, 3845647878, 3693130817, 3539000608,
  3383211723, 3225714711, 3066467999, 2905399583, 2742447507, 2577544563, 2410617025, 2241583967, 2070356688, 1896836301,
  1720916855, 1542466779, 1361344510, 1177387178, 990404175, 800171547, 606415486, 408800631, 206899354, 0]

private def c172_out : List Nat :=
[0, 149076287, 297558347, 445446158, 592739704, 739438975, 885543966, 1031054678, 1175971118, 1320293299,
  1464021238, 1607154958, 1749694487, 1891639858, 2032991109, 2173748285, 2313911432, 2453480603, 2592455855, 2730837247,
  2868624845, 3005818716, 3142418932, 3278425568, 3413838704, 3548658421, 3682884805, 3816517944, 3949557929, 4082004855,
  4213858819, 4345119921, 4475788263, 4605863949, 4735347086, 4864237785, 4992536156, 5120242312, 5247356368, 5373878438,
  5499808641, 5625147095, 5749893920, 5874049237, 5997613167, 6120585834, 6242967361, 6364757872, 6485957492, 6606566345,
  6726584556, 6846012251, 6964849554, 7083096590, 7200753484, 7317820359, 7434297339, 7550184546, 7665482103, 7780190130,
  7894308746, 8007838070, 8120778220, 8233129311, 8344891456, 8456064768, 8566649357, 8676645330, 8786052794, 8894871855,
  9003102623, 9110745204, 9217799701, 9324266214, 9430144839, 9535435668, 9640138791, 9744254292, 9847782255, 9950722759,
  10053075878, 10154841682, 10256020236, 10356611599, 10456615825, 10556032964, 10654863059, 10753106148, 10850762263, 10947831429,
  11044313667, 11140208989, 11235517403, 11330238909, 11424373501, 11517921167, 11610881887, 11703255634, 11795042372, 11886242058,
  11976854639, 12066880054, 12156318234, 12245169101, 12333432565, 12421108529, 12508196885, 12594697515, 12680610291, 12765935074,
  12850671715, 12934820051, 13018379910, 13101351107, 13183733443, 13265526708, 13346730678, 13427345116, 13507369770, 13586804374,
  13665648647, 13743902294, 13821565003, 13898636445, 13975116275, 14051004131, 14126299632, 14201002379, 14275111953, 14348627915,
  14421549807, 14493877149, 14565609438, 14636746149, 14707286731, 14777230610, 14846577183, 14915325823, 14983475871, 15051026641,
  15117977415, 15184327441, 15250075934, 15315222071, 15379764992, 15443703795, 15507037535, 15569765221, 15631885813, 15693398218,
  15754301286, 15814593805, 15874274495, 15933342002, 15991794890, 16049631629, 16106850583, 16163449987, 16219431208, 16274795596,
  16329544482, 16383679180, 16437201344, 16490112777, 16542414722, 16594108404, 16645195007, 16695675721, 16745551719, 16794824156,
  16843494169, 16891562851, 16939031304, 16985900612, 17032171841, 17077846040, 17122924212, 17167407317, 17211296350, 17254592342,
  17297296198, 17339408777, 17380931031, 17421863865, 17462208193, 17501965052, 17541135263, 17579719601, 17617718851, 17655133838,
  17691965309, 17728213995, 17763880606, 17798965835, 17833470356, 17867394853, 17900739993, 17933506392, 17965694649, 17997305373,
  18028339155, 18058796627, 18088678342, 18117984737, 18146716293, 18174873473, 18202457263, 18229467631, 18255905011, 18281769818,
  18307062446, 18331783268, 18355932638, 18379510889, 18402518333, 18424955227, 18446821842, 18468118427, 18488845210, 18509002397,
  18528590173, 18547608666, 18566058016, 18583938342, 18601249741, 18617992287, 18634165993, 18649770887, 18664806974, 18679274235,
  18693172628, 18706502086, 18719262518, 18731453809, 18743075778, 18754128259, 18764611063, 18774523972, 18783866744, 18792639111,
  18800841286, 18808473881, 18815536448, 18822028599, 18827949830, 18833299607, 18838077457, 18842282787, 18845914973, 18848973913,
  18851458918, 18853369266, 18854704203, 18855462943, 18855644664, 18855248512, 18854273697, 18852719294, 18850584340, 18847867837,
  18844568852, 18840686310, 18836219097, 18831166166, 18825526320, 18819298656, 18812482002, 18805075030, 18797076367, 18788484594,
  18779298244, 18769515924, 18759136069, 18748157063, 18736577238, 18724394873, 18711608323, 18698215753, 18684215272, 18669604927,
  18654382903, 18638547227, 18622095556, 18605025797, 18587335715, 18569022873, 18550084996, 18530519475, 18510323920, 18489495523,
  18468031615, 18445929376, 18423185881, 18399798128, 18375762992, 18351077218, 18325737459, 18299740251, 18273082007, 18245759022,
  18217767425, 18189103344, 18159762607, 18129740881, 18099033663, 18067636267, 18035543813, 18002751217, 17969253171, 17935044133,
  17900118305, 17864469682, 17828091875, 17790978172, 17753121510, 17714514437, 17675149074, 17635017073, 17594109559, 17552417093,
  17509929525, 17466635943, 17422524549, 17377582507, 17331795753, 17285148714, 17237623956, 17189201661, 17139857989, 17090129952,
  17040015845, 16989513937, 16938622488, 16887401337, 16835877730, 16783957246, 16731638082, 16678914149, 16625787872, 16572257392,
  16518320829, 16463976282, 16409217444, 16354046766, 16298462287, 16242462026, 16186043981, 16129201606, 16071928272, 16014231021,
  15956116980, 15897565538, 15838569836, 15779146421, 15719288402, 15658998318, 15598297859, 15537151248, 15475551342, 15413500633,
  15351006548, 15288056882, 15224649206, 15160781050, 15096449937, 15031653347, 14966393835, 14900668852, 14834470644, 14767796555,
  14700649172, 14633025808, 14564934382, 14496361513, 14427288213, 14357722422, 14287661255, 14217195406, 14146150571, 14074607033,
  14002561778, 13930011749, 13856953848, 13783384935, 13709301824, 13634701285, 13559574141, 13483922975, 13407744416, 13331035043,
  13253791386, 13176009921, 13097680883, 13018806840, 12939384107, 12859408955, 12778877571, 12697779630, 12616117687, 12533887773,
  12451085829, 12367707742, 12283749332, 12199206351, 12114074479, 12028342397, 11942012573, 11855080464, 11767541446, 11679390814,
  11590623781, 11501323249, 11411557589, 11321145458, 11230096462, 11138390317, 11046021516, 10952999840, 10859304195, 10764928781,
  10669962708, 10574304776, 10477948799, 10380888492, 10283117411, 10184628993, 10085416553, 9985490380, 9884826304, 9783417195,
  9681255728, 9578352448, 9474681667, 9370235585, 9265024901, 9159022667, 9052278065, 8944744226, 8836392883, 8727215020,
  8617201347, 8506342355, 8394649142, 8282090784, 8168656986, 8054337193, 7939120511, 7823018236, 7705996338, 7588042945,
  7469145852, 7349326782, 7228556568, 7106769808, 6984007030, 6860241740, 6735436802, 6609618053, 6482725309, 6354793969,
  6225749611, 6095613409, 5964356542, 5831958157, 5698402312, 5563664699, 5427719804, 5290548693, 5152127690, 5012432252,
  4871438608, 4729114399, 4585455535, 4440406628, 4293935788, 4146009391, 3996591631, 3845644236, 3693127341, 3538997298,
  3383208579, 3225711732, 3066465185, 2905396934, 2742445023, 2577542244, 2410614871, 2241581978, 2070354864, 1896834643,
  1720915363, 1542465452, 1361343349, 1177386183, 990403346, 800170884, 606414988, 408800299, 206899188, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 499 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 369 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 91667142 92377740 1000000 tailC_130_1024 369 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 232713040218 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    232713040218 * 710598 ^ 80 ≤ 1 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 499, (runPrimalTours 499 130 1024 80 (gsInitList180 499)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 499) (b := 130) (epsP := 1024) (s_sub_b := 369) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 91667142) (bp := 92377740) (p := 710598) (q := 1000000)
    (D := 1000000000) (A := 232713040218) (B := 1) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 499 170 44000 6 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 329) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 499 171 44000 1 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 328) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 499 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 327) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 499 172 44000 11 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 327) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 499 172 44000 25 c171_out = c172_out := by
  have ha0 : runPrimalTours 499 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 499 172 44000 25 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 499 172 44000 t c171_out) (show (25 : Nat) = 14 + 11 from rfl)).trans
      ((runPrimalTours_add 499 172 44000 14 11 c171_out).trans
        ((congrArg (runPrimalTours 499 172 44000 11) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 499 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 499 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 149076286 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 499 W14_D_FIN W14_EPS_172 (runCone 499 w14OuterCone c172_out) = 149076286 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 149076286 D24 (850157 * 850157) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 499 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 499 499 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 499 499 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 499, (gsSchedUQ24_180 499 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 499 w14OuterStages = (runPrimalTours 499 172 W14_EPS_172 25 (runPrimalTours 499 171 W14_EPS_172 1 (runPrimalTours 499 170 W14_EPS_172 6 (runPrimalTours 499 130 W14_EPS_PRE 80 (gsInitList180 499))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 499 w14OuterStages = (runPrimalTours 499 172 44000 25 (runPrimalTours 499 171 44000 1 (runPrimalTours 499 170 44000 6 (runPrimalTours 499 130 1024 80 (gsInitList180 499))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 499, (runPrimalTours 499 170 44000 6 (runPrimalTours 499 130 1024 80 (gsInitList180 499))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h_stage0_le r hr
  have h2 : ∀ r ≤ 499, (runPrimalTours 499 171 44000 1 (runPrimalTours 499 170 44000 6 (runPrimalTours 499 130 1024 80 (gsInitList180 499)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 25 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 499 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 499) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 499) (le_refl 499)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 499) (le_refl 499)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 149076286 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 499 W14_D_FIN W14_EPS_172
            (runCone 499 w14OuterCone (gsSchedUQ24_180 499 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 499 W14_D_FIN W14_EPS_172 (runCone 499 w14OuterCone c172_out) := hmono_n
      _ = 149076286 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((149076286 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((850157 * 850157 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
