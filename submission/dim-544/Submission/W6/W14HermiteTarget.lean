import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 544` Hermite Multiplier (`gamma = 1259607 / 10000 = 125.960700`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 170x5 -> 171x2 -> 172x24` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `162268103` (`gamma_exact = 125.960242 <= 125.960700`).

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
def W14_GAMMA_NUM : Nat := 1259607
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 170 5 W14_EPS_172
  , .primal 171 2 W14_EPS_172
  , .primal 172 24 W14_EPS_172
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
[0, 1371557184, 2738062592, 4099516224, 5455918080, 6807268160, 8153566464, 9494812992, 10831007744, 12162150720,
  13488241920, 14809281344, 16125268992, 17436204864, 18742088960, 20042921280, 21338701824, 22629430592, 23915107584, 25195732800,
  26471306240, 27741827904, 29007297792, 30267715904, 31523082240, 32773396800, 34018659584, 35258870592, 36494029824, 37724137280,
  38949192960, 40169196864, 41384148992, 42594049344, 43798897920, 44998694720, 46193439744, 47383132992, 48567774464, 49747364160,
  50921902080, 52091388224, 53255822592, 54415205184, 55569536000, 56718815040, 57863042304, 59002217792, 60136341504, 61265413440,
  62389433600, 63508401984, 64622318592, 65731183424, 66834996480, 67933757760, 69027467264, 70116124992, 71199730944, 72278285120,
  73351787520, 74420238144, 75483636992, 76541984064, 77595279360, 78643522880, 79686714624, 80724854592, 81757942784, 82785979200,
  83808963840, 84826896704, 85839777792, 86847607104, 87850384640, 88848110400, 89840784384, 90828406592, 91810977024, 92788495680,
  93760962560, 94728377664, 95690740992, 96648052544, 97600312320, 98547520320, 99489676544, 100426780992, 101358833664, 102285834560,
  103207783680, 104124681024, 105036526592, 105943320384, 106845062400, 107741752640, 108633391104, 109519977792, 110401512704, 111277995840,
  112149427200, 113015806784, 113877134592, 114733410624, 115584634880, 116430807360, 117271928064, 118107996992, 118939014144, 119764979520,
  120585893120, 121401754944, 122212564992, 123018323264, 123819029760, 124614684480, 125405287424, 126190838592, 126971337984, 127746785600,
  128517181440, 129282525504, 130042817792, 130798058304, 131548247040, 132293384000, 133033469184, 133768502592, 134498484224, 135223414080,
  135943292160, 136658118464, 137367892992, 138072615744, 138772286720, 139466905920, 140156473344, 140840988992, 141520452864, 142194864960,
  142864225280, 143528533824, 144187790592, 144841995584, 145491148800, 146135250240, 146774299904, 147408297792, 148037243904, 148661138240,
  149279980800, 149893771584, 150502510592, 151106197824, 151704833280, 152298416960, 152886948864, 153470428992, 154048857344, 154622233920,
  155190558720, 155753831744, 156312052992, 156865222464, 157413340160, 157956406080, 158494420224, 159027382592, 159555293184, 160078152000,
  160595959040, 161108714304, 161616417792, 162119069504, 162616669440, 163109217600, 163596713984, 164079158592, 164556551424, 165028892480,
  165496181760, 165958419264, 166415604992, 166867738944, 167314821120, 167756851520, 168193830144, 168625756992, 169052632064, 169474455360,
  169891226880, 170302946624, 170709614592, 171111230784, 171507795200, 171899307840, 172285768704, 172667177792, 173043535104, 173414840640,
  173781094400, 174142296384, 174498446592, 174849545024, 175195591680, 175536586560, 175872529664, 176203420992, 176529260544, 176850048320,
  177165784320, 177476468544, 177782100992, 178082681664, 178378210560, 178668687680, 178954113024, 179234486592, 179509808384, 179780078400,
  180045296640, 180305463104, 180560577792, 180810640704, 181055651840, 181295611200, 181530518784, 181760374592, 181985178624, 182204930880,
  182419631360, 182629280064, 182833876992, 183033422144, 183227915520, 183417357120, 183601746944, 183781084992, 183955371264, 184124605760,
  184288788480, 184447919424, 184601998592, 184751025984, 184895001600, 185033925440, 185167797504, 185296617792, 185420386304, 185539103040,
  185652768000, 185761381184, 185864942592, 185963452224, 186056910080, 186145316160, 186228670464, 186306972992, 186380223744, 186448422720,
  186511569920, 186569665344, 186622708992, 186670700864, 186713640960, 186751529280, 186784365824, 186812150592, 186834883584, 186852564800,
  186865194240, 186872771904, 186875297792, 186872771904, 186865194240, 186852564800, 186834883584, 186812150592, 186784365824, 186751529280,
  186713640960, 186670700864, 186622708992, 186569665344, 186511569920, 186448422720, 186380223744, 186306972992, 186228670464, 186145316160,
  186056910080, 185963452224, 185864942592, 185761381184, 185652768000, 185539103040, 185420386304, 185296617792, 185167797504, 185033925440,
  184895001600, 184751025984, 184601998592, 184447919424, 184288788480, 184124605760, 183955371264, 183781084992, 183601746944, 183417357120,
  183227915520, 183033422144, 182833876992, 182629280064, 182419631360, 182204930880, 181985178624, 181760374592, 181530518784, 181295611200,
  181055651840, 180810640704, 180560577792, 180305463104, 180045296640, 179780078400, 179509808384, 179234486592, 178954113024, 178668687680,
  178378210560, 178082681664, 177782100992, 177476468544, 177165784320, 176850048320, 176529260544, 176203420992, 175872529664, 175536586560,
  175195591680, 174849545024, 174498446592, 174142296384, 173781094400, 173414840640, 173043535104, 172667177792, 172285768704, 171899307840,
  171507795200, 171111230784, 170709614592, 170302946624, 169891226880, 169474455360, 169052632064, 168625756992, 168193830144, 167756851520,
  167314821120, 166867738944, 166415604992, 165958419264, 165496181760, 165028892480, 164556551424, 164079158592, 163596713984, 163109217600,
  162616669440, 162119069504, 161616417792, 161108714304, 160595959040, 160078152000, 159555293184, 159027382592, 158494420224, 157956406080,
  157413340160, 156865222464, 156312052992, 155753831744, 155190558720, 154622233920, 154048857344, 153470428992, 152886948864, 152298416960,
  151704833280, 151106197824, 150502510592, 149893771584, 149279980800, 148661138240, 148037243904, 147408297792, 146774299904, 146135250240,
  145491148800, 144841995584, 144187790592, 143528533824, 142864225280, 142194864960, 141520452864, 140840988992, 140156473344, 139466905920,
  138772286720, 138072615744, 137367892992, 136658118464, 135943292160, 135223414080, 134498484224, 133768502592, 133033469184, 132293384000,
  131548247040, 130798058304, 130042817792, 129282525504, 128517181440, 127746785600, 126971337984, 126190838592, 125405287424, 124614684480,
  123819029760, 123018323264, 122212564992, 121401754944, 120585893120, 119764979520, 118939014144, 118107996992, 117271928064, 116430807360,
  115584634880, 114733410624, 113877134592, 113015806784, 112149427200, 111277995840, 110401512704, 109519977792, 108633391104, 107741752640,
  106845062400, 105943320384, 105036526592, 104124681024, 103207783680, 102285834560, 101358833664, 100426780992, 99489676544, 98547520320,
  97600312320, 96648052544, 95690740992, 94728377664, 93760962560, 92788495680, 91810977024, 90828406592, 89840784384, 88848110400,
  87850384640, 86847607104, 85839777792, 84826896704, 83808963840, 82785979200, 81757942784, 80724854592, 79686714624, 78643522880,
  77595279360, 76541984064, 75483636992, 74420238144, 73351787520, 72278285120, 71199730944, 70116124992, 69027467264, 67933757760,
  66834996480, 65731183424, 64622318592, 63508401984, 62389433600, 61265413440, 60136341504, 59002217792, 57863042304, 56718815040,
  55569536000, 54415205184, 53255822592, 52091388224, 50921902080, 49747364160, 48567774464, 47383132992, 46193439744, 44998694720,
  43798897920, 42594049344, 41384148992, 40169196864, 38949192960, 37724137280, 36494029824, 35258870592, 34018659584, 32773396800,
  31523082240, 30267715904, 29007297792, 27741827904, 26471306240, 25195732800, 23915107584, 22629430592, 21338701824, 20042921280,
  18742088960, 17436204864, 16125268992, 14809281344, 13488241920, 12162150720, 10831007744, 9494812992, 8153566464, 6807268160,
  5455918080, 4099516224, 2738062592, 1371557184, 0]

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
[0, 196393571, 392067775, 587022619, 781258110, 974774256, 1167571065, 1359648543, 1551006696, 1741645531,
  1931565054, 2120765270, 2309246184, 2497007800, 2684050122, 2870373154, 3055976897, 3240861354, 3425026525, 3608472410,
  3791199008, 3973206317, 4154494334, 4335063054, 4514912472, 4694042580, 4872453370, 5050144832, 5227116953, 5403369720,
  5578903118, 5753717130, 5927811739, 6101186926, 6273842672, 6445778957, 6616995759, 6787493057, 6957270830, 7126329055,
  7294667709, 7462286771, 7629186217, 7795366026, 7960826175, 8125566642, 8289587406, 8452888446, 8615469741, 8777331271,
  8938473017, 9098894960, 9258597082, 9417579367, 9575841798, 9733384360, 9890207039, 10046309823, 10201692699, 10356355657,
  10510298687, 10663521781, 10816024932, 10967808134, 11118871383, 11269214676, 11418838011, 11567741388, 11715924808, 11863388273,
  12010131788, 12156155358, 12301458990, 12446042693, 12589906477, 12733050353, 12875474335, 13017178438, 13158162677, 13298427071,
  13437971638, 13576796399, 13714901376, 13852286592, 13988952072, 14124897841, 14260123927, 14394630357, 14528417162, 14661484371,
  14793832017, 14925460132, 15056368749, 15186557903, 15316027630, 15444777965, 15572808945, 15700120608, 15826712992, 15952586135,
  16077740077, 16202174857, 16325890514, 16448887088, 16571164620, 16692723149, 16813562715, 16933683357, 17053085115, 17171768028,
  17289732134, 17406977471, 17523504076, 17639311986, 17754401235, 17868771858, 17982423888, 18095357356, 18207572292, 18319068724,
  18429846679, 18539906182, 18649247255, 18757869918, 18865774189, 18972960083, 19079427612, 19185176785, 19290207608, 19394520084,
  19498114211, 19600989985, 19703147397, 19804586434, 19905307078, 20005309306, 20104593090, 20203158397, 20301005189, 20398133420,
  20494543040, 20590233991, 20685206208, 20779459619, 20872994144, 20965809694, 21057906173, 21149283474, 21239941481, 21329880068,
  21419099098, 21507598422, 21595377878, 21682437292, 21768776476, 21854395225, 21939293319, 22023470519, 22106926606, 22189661377,
  22271674648, 22352966250, 22433536031, 22513383854, 22592509603, 22670913173, 22748594473, 22825553427, 22901789973, 22977304062,
  23052095659, 23126164742, 23199511301, 23272135338, 23344036866, 23415215911, 23485672508, 23555406705, 23624418558, 23692708133,
  23760275506, 23827120763, 23893243997, 23958645310, 24023324812, 24087282620, 24150518859, 24213033661, 24274827165, 24335899515,
  24396250861, 24455881359, 24514791171, 24572980461, 24630449400, 24687198163, 24743226927, 24798535874, 24853125193, 24906995087,
  24960145759, 25012577413, 25064290255, 25115284491, 25165560327, 25215117970, 25263957624, 25312079499, 25359483803, 25406170742,
  25452140519, 25497393335, 25541929388, 25585748873, 25628851981, 25671238899, 25712909810, 25753864892, 25794104319, 25833628259,
  25872436874, 25910530320, 25947908748, 25984572303, 26020521124, 26055755342, 26090275080, 26124080451, 26157171559, 26189548500,
  26221211359, 26252160209, 26282395114, 26311916125, 26340723283, 26368816614, 26396196134, 26422861842, 26448813727, 26474051764,
  26498575909, 26522386105, 26545482278, 26567864335, 26589532169, 26610485651, 26630724637, 26650248960, 26669058434, 26687152853,
  26704531987, 26721195584, 26737143369, 26752375042, 26766890277, 26780688722, 26793769998, 26806133696, 26817779378, 26828706577,
  26838914792, 26848403490, 26857172101, 26865220019, 26872546599, 26879151156, 26885032964, 26890191252, 26894625202, 26898333949,
  26901316576, 26903572112, 26905099529, 26905897738, 26905965585, 26905301847, 26903905228, 26901774354, 26898907766, 26895303912,
  26890961141, 26885877693, 26880051685, 26873481101, 26866163771, 26858097351, 26849279287, 26839711701, 26829396761, 26818336515,
  26806532850, 26793987698, 26780702955, 26766681200, 26751923651, 26736432135, 26720208441, 26703254322, 26685571491, 26667161627,
  26648026369, 26628167320, 26607586000, 26586283936, 26564262619, 26541523502, 26518067999, 26493897487, 26469013256, 26443416608,
  26417108805, 26390091072, 26362364594, 26333930468, 26304789802, 26274943665, 26244393087, 26213139058, 26181182529, 26148524410,
  26115165572, 26081106791, 26046348858, 26010892520, 25974738485, 25937887419, 25900339946, 25862097323, 25823161323, 25783532310,
  25743210720, 25702196830, 25660490872, 25618093151, 25575003808, 25531222938, 25486751321, 25441588953, 25395735782, 25349191708,
  25301956583, 25254030209, 25205412338, 25156102804, 25106101256, 25055407290, 25004020451, 24951940366, 24899166469, 24845698138,
  24791534839, 24736675834, 24681120769, 24624868932, 24567919400, 24510271188, 24451923246, 24392874460, 24333123809, 24272670043,
  24211511843, 24149647818, 24087076505, 24023796538, 23959806300, 23895104097, 23829688152, 23763556871, 23696708446, 23629140581,
  23560851310, 23491838478, 23422099661, 23351632652, 23280434800, 23208503745, 23135836574, 23062430558, 22988282770, 22913390143,
  22837749513, 22761357552, 22684210763, 22606305530, 22527638082, 22448204491, 22368000674, 22287022333, 22205265170, 22122724496,
  22039395413, 21955272803, 21870351311, 21784625330, 21698088991, 21610736134, 21522560297, 21433554689, 21343712252, 21253025429,
  21161486247, 21069086278, 20975816593, 20881667711, 20786629544, 20690691324, 20593841552, 20496067812, 20397356696, 20297693654,
  20197062790, 20095446617, 19992825694, 19889178176, 19784479154, 19678698930, 19572443058, 19465719460, 19358514757, 19250809964,
  19142613024, 19033921055, 18924824753, 18815149817, 18704976534, 18594301891, 18483122836, 18371436273, 18259239065, 18146528029,
  18033299940, 17919545622, 17805267663, 17690462694, 17575127299, 17459258010, 17342851307, 17225897429, 17108398948, 16990352182,
  16871753407, 16752598813, 16632878079, 16512593764, 16391741904, 16270318443, 16148319274, 16025740220, 15902577039, 15778825414,
  15654474031, 15529525364, 15403974874, 15277817942, 15151049868, 15023665871, 14895748857, 14767367204, 14638339574, 14508675579,
  14378354940, 14247372156, 14115737015, 13983428429, 13850440605, 13716862659, 13582593399, 13447626644, 13311956118, 13175575383,
  13038477884, 12900656943, 12762122858, 12622851467, 12482835648, 12342068085, 12200559333, 12058283711, 11915233430, 11771419198,
  11626814077, 11481467260, 11335331887, 11188379704, 11040601705, 10891988612, 10742530929, 10592239766, 10441084212, 10289053985,
  10136138545, 9982327011, 9827630695, 9672015582, 9515469817, 9357981211, 9199571506, 9040211552, 8879835966, 8718485296,
  8556133070, 8392742173, 8228338464, 8062861783, 7896347554, 7728721382, 7560004467, 7390168018, 7219191213, 7047058141,
  6873744529, 6699224900, 6523480356, 6346487263, 6168221122, 5988658208, 5807766210, 5625541092, 5441927523, 5256893674,
  5070405986, 4882428726, 4692923700, 4501851127, 4309167452, 4114827250, 3918781182, 3720987802, 3521375246, 3319881716,
  3116440183, 2910977125, 2703411853, 2493655941, 2281610829, 2067170955, 1850205226, 1630572676, 1408111203, 1182631221,
  953910209, 721676507, 485598336, 245255231, 0]

private def eVec130 : List Nat :=
[0, 8334415, 16643846, 24928076, 33186886, 41420063, 49627391, 57808658, 65963655, 74092170,
  82193997, 90268929, 98316762, 106337291, 114330316, 122295636, 130233053, 138142369, 146023388, 153875918,
  161699765, 169494737, 177260647, 184997305, 192704525, 200382123, 208029914, 215647718, 223235353, 230792641,
  238319404, 245815468, 253280657, 260714800, 268117725, 275489262, 282829245, 290137507, 297413882, 304658210,
  311870327, 319050074, 326197294, 333311829, 340393526, 347442230, 354457791, 361440058, 368388884, 375304122,
  382185628, 389033257, 395846869, 402626324, 409371484, 416082212, 422758373, 429399836, 436006467, 442578138,
  449114721, 455616088, 462082116, 468512682, 474907664, 481266943, 487590401, 493877921, 500129390, 506344694,
  512523721, 518666363, 524772512, 530842061, 536874907, 542870945, 548830075, 554752197, 560637214, 566485029,
  572295548, 578068677, 583804325, 589502403, 595162822, 600785497, 606370341, 611917273, 617426210, 622897072,
  628329781, 633724261, 639080435, 644398231, 649677576, 654918399, 660120632, 665284208, 670409060, 675495124,
  680542338, 685550640, 690519971, 695450272, 700341487, 705193560, 710006438, 714780070, 719514403, 724209389,
  728864981, 733481131, 738057795, 742594930, 747092494, 751550447, 755968748, 760347361, 764686250, 768985379,
  773244715, 777464226, 781643882, 785783652, 789883510, 793943428, 797963382, 801943347, 805883300, 809783222,
  813643090, 817462888, 821242597, 824982202, 828681688, 832341041, 835960249, 839539301, 843078187, 846576899,
  850035430, 853453773, 856831924, 860169878, 863467635, 866725191, 869942548, 873119706, 876256668, 879353437,
  882410017, 885426414, 888402635, 891338688, 894234582, 897090327, 899905935, 902681416, 905416787, 908112063,
  910767264, 913382410, 915957524, 918492631, 920987758, 923442934, 925858189, 928233556, 930569070, 932864767,
  935120685, 937336865, 939513346, 941650174, 943747393, 945805050, 947823193, 949801872, 951741139, 953641046,
  955501648, 957323002, 959105164, 960848194, 962552151, 964217099, 965843099, 967430216, 968978516, 970488067,
  971958936, 973391192, 974784907, 976140153, 977457003, 978735531, 979975812, 981177923, 982341942, 983467946,
  984556017, 985606235, 986618681, 987593439, 988530591, 989430223, 990292419, 991117268, 991904855, 992655269,
  993368600, 994044936, 994684369, 995286991, 995852893, 996382168, 996874911, 997331215, 997751177, 998134891,
  998482455, 998793965, 999069520, 999309218, 999513158, 999681440, 999814164, 999911431, 999973342, 1000000000,
  999991507, 999947965, 999869478, 999756151, 999608088, 999425393, 999208172, 998956530, 998670574, 998350411,
  997996146, 997607889, 997185746, 996729825, 996240235, 995717084, 995160482, 994570538, 993947362, 993291063,
  992601752, 991879540, 991124536, 990336852, 989516599, 988663889, 987778834, 986861544, 985912133, 984930712,
  983917393, 982872291, 981795516, 980687182, 979547402, 978376290, 977173957, 975940518, 974676087, 973380776,
  972054700, 970697972, 969310706, 967893015, 966445015, 964966818, 963458539, 961920291, 960352189, 958754348,
  957126880, 955469900, 953783523, 952067862, 950323031, 948549144, 946746316, 944914769, 943054724, 941166400,
  939250015, 937305785, 935333923, 933334643, 931308155, 929254668, 927174390, 925067528, 922934286, 920774866,
  918589470, 916378299, 914141549, 911879418, 909592102, 907279793, 904942685, 902580967, 900194830, 897784460,
  895350046, 892891770, 890409818, 887904370, 885375609, 882823712, 880248859, 877651225, 875030986, 872388317,
  869723388, 867036372, 864327439, 861596757, 858844493, 856070813, 853275883, 850459865, 847622923, 844765216,
  841886904, 838988146, 836069100, 833129921, 830170764, 827191784, 824193131, 821174958, 818137416, 815080652,
  812004814, 808910050, 805796506, 802664324, 799513650, 796344624, 793157389, 789952084, 786728849, 783487821,
  780229137, 776952933, 773659343, 770348503, 767020543, 763675596, 760313792, 756935262, 753540134, 750128535,
  746700592, 743256432, 739796178, 736319954, 732827884, 729320089, 725796690, 722257807, 718703560, 715134066,
  711549443, 707949808, 704335275, 700705959, 697061974, 693403433, 689730447, 686043129, 682341587, 678625933,
  674896273, 671152716, 667395369, 663624338, 659839728, 656041643, 652230187, 648405464, 644567575, 640716621,
  636852703, 632975920, 629086372, 625184157, 621269372, 617342114, 613402479, 609450561, 605486456, 601510258,
  597522059, 593521951, 589510027, 585486376, 581451090, 577404258, 573345969, 569276310, 565195369, 561103234,
  556999989, 552885721, 548760515, 544624454, 540477622, 536320102, 532162582, 528005062, 523847542, 519690022,
  515532502, 511374982, 507217462, 503059942, 498902422, 494744902, 490587382, 486429862, 482272342, 478114822,
  473957302, 469799782, 465642262, 461484742, 457327222, 453169702, 449012182, 444854662, 440697142, 436539622,
  432382102, 428224582, 424067062, 419909542, 415752022, 411594502, 407436982, 403279462, 399121942, 394964422,
  390806902, 386649382, 382491862, 378334342, 374176822, 370019302, 365861782, 361704262, 357546742, 353389222,
  349231702, 345074182, 340916662, 336759142, 332601622, 328444102, 324286582, 320129062, 315971542, 311814022,
  307656502, 303498982, 299341462, 295183942, 291026422, 286868902, 282711382, 278553862, 274396342, 270238822,
  266081302, 261923782, 257766262, 253608742, 249451222, 245293702, 241136182, 236978662, 232821142, 228663622,
  224506102, 220348582, 216191062, 212033542, 207876022, 203718502, 199560982, 195403462, 191245942, 187088422,
  182930902, 178773382, 174615862, 170458342, 166300822, 162143302, 157985782, 153828262, 149670742, 145513222,
  141355702, 137198182, 133040662, 128883142, 124725622, 120568102, 116410582, 112253062, 108095542, 103938022,
  99780502, 95622982, 91465462, 87307941, 83150420, 78992899, 74835378, 70677857, 66520336, 62362815,
  58205294, 54047773, 49890252, 45732731, 41575210, 37417689, 33260168, 29102647, 24945126, 20787605,
  16630084, 12472563, 8315042, 4157521, 0]

private def u130 : List Nat :=
[0, 196393572, 392067776, 587022620, 781258112, 974774258, 1167571067, 1359648545, 1551006699, 1741645534,
  1931565057, 2120765273, 2309246188, 2497007804, 2684050126, 2870373158, 3055976902, 3240861359, 3425026530, 3608472415,
  3791199014, 3973206323, 4154494340, 4335063060, 4514912478, 4694042587, 4872453377, 5050144839, 5227116960, 5403369728,
  5578903126, 5753717138, 5927811747, 6101186935, 6273842681, 6445778966, 6616995768, 6787493066, 6957270840, 7126329065,
  7294667719, 7462286781, 7629186228, 7795366037, 7960826186, 8125566653, 8289587417, 8452888458, 8615469753, 8777331283,
  8938473029, 9098894973, 9258597095, 9417579380, 9575841811, 9733384373, 9890207053, 10046309837, 10201692713, 10356355671,
  10510298701, 10663521796, 10816024947, 10967808149, 11118871398, 11269214691, 11418838027, 11567741404, 11715924824, 11863388289,
  12010131804, 12156155375, 12301459007, 12446042710, 12589906494, 12733050370, 12875474353, 13017178456, 13158162695, 13298427089,
  13437971656, 13576796417, 13714901395, 13852286611, 13988952091, 14124897860, 14260123946, 14394630376, 14528417182, 14661484391,
  14793832037, 14925460152, 15056368769, 15186557923, 15316027651, 15444777986, 15572808966, 15700120629, 15826713013, 15952586156,
  16077740099, 16202174879, 16325890536, 16448887110, 16571164642, 16692723171, 16813562738, 16933683380, 17053085138, 17171768051,
  17289732157, 17406977494, 17523504099, 17639312010, 17754401259, 17868771882, 17982423912, 18095357380, 18207572316, 18319068748,
  18429846703, 18539906207, 18649247280, 18757869943, 18865774214, 18972960108, 19079427637, 19185176810, 19290207633, 19394520110,
  19498114237, 19600990011, 19703147423, 19804586460, 19905307104, 20005309332, 20104593116, 20203158424, 20301005216, 20398133447,
  20494543067, 20590234018, 20685206235, 20779459646, 20872994171, 20965809721, 21057906200, 21149283502, 21239941509, 21329880096,
  21419099126, 21507598450, 21595377906, 21682437320, 21768776504, 21854395253, 21939293347, 22023470547, 22106926635, 22189661406,
  22271674677, 22352966279, 22433536060, 22513383883, 22592509632, 22670913202, 22748594502, 22825553456, 22901790002, 22977304091,
  23052095688, 23126164772, 23199511331, 23272135368, 23344036896, 23415215941, 23485672538, 23555406735, 23624418588, 23692708163,
  23760275536, 23827120793, 23893244027, 23958645340, 24023324842, 24087282650, 24150518889, 24213033691, 24274827196, 24335899546,
  24396250892, 24455881390, 24514791202, 24572980492, 24630449431, 24687198194, 24743226958, 24798535905, 24853125224, 24906995118,
  24960145790, 25012577444, 25064290286, 25115284522, 25165560358, 25215118001, 25263957655, 25312079530, 25359483834, 25406170773,
  25452140550, 25497393366, 25541929419, 25585748904, 25628852012, 25671238930, 25712909841, 25753864923, 25794104350, 25833628290,
  25872436905, 25910530351, 25947908779, 25984572334, 26020521155, 26055755373, 26090275111, 26124080482, 26157171590, 26189548531,
  26221211390, 26252160240, 26282395145, 26311916156, 26340723314, 26368816645, 26396196165, 26422861873, 26448813758, 26474051795,
  26498575940, 26522386136, 26545482309, 26567864366, 26589532200, 26610485682, 26630724668, 26650248991, 26669058465, 26687152884,
  26704532018, 26721195615, 26737143400, 26752375073, 26766890308, 26780688753, 26793770029, 26806133727, 26817779409, 26828706608,
  26838914823, 26848403521, 26857172132, 26865220050, 26872546630, 26879151187, 26885032995, 26890191283, 26894625233, 26898333980,
  26901316607, 26903572143, 26905099560, 26905897769, 26905965615, 26905301877, 26903905258, 26901774384, 26898907796, 26895303942,
  26890961171, 26885877723, 26880051715, 26873481131, 26866163801, 26858097381, 26849279317, 26839711731, 26829396791, 26818336545,
  26806532880, 26793987728, 26780702984, 26766681229, 26751923680, 26736432164, 26720208470, 26703254351, 26685571520, 26667161656,
  26648026398, 26628167349, 26607586029, 26586283965, 26564262648, 26541523531, 26518068028, 26493897515, 26469013284, 26443416636,
  26417108833, 26390091100, 26362364622, 26333930496, 26304789830, 26274943693, 26244393115, 26213139086, 26181182557, 26148524438,
  26115165599, 26081106818, 26046348885, 26010892547, 25974738512, 25937887446, 25900339973, 25862097350, 25823161350, 25783532337,
  25743210747, 25702196857, 25660490898, 25618093177, 25575003834, 25531222964, 25486751347, 25441588979, 25395735808, 25349191734,
  25301956609, 25254030235, 25205412363, 25156102829, 25106101281, 25055407315, 25004020476, 24951940391, 24899166494, 24845698163,
  24791534864, 24736675859, 24681120793, 24624868956, 24567919424, 24510271212, 24451923270, 24392874484, 24333123833, 24272670067,
  24211511867, 24149647842, 24087076528, 24023796561, 23959806323, 23895104120, 23829688175, 23763556894, 23696708469, 23629140604,
  23560851333, 23491838500, 23422099683, 23351632674, 23280434822, 23208503767, 23135836596, 23062430580, 22988282792, 22913390165,
  22837749534, 22761357573, 22684210784, 22606305551, 22527638103, 22448204512, 22368000695, 22287022354, 22205265190, 22122724516,
  22039395433, 21955272823, 21870351331, 21784625350, 21698089011, 21610736154, 21522560317, 21433554708, 21343712271, 21253025448,
  21161486266, 21069086297, 20975816612, 20881667730, 20786629563, 20690691342, 20593841570, 20496067830, 20397356714, 20297693672,
  20197062808, 20095446635, 19992825712, 19889178193, 19784479171, 19678698947, 19572443075, 19465719477, 19358514774, 19250809981,
  19142613040, 19033921071, 18924824769, 18815149833, 18704976550, 18594301907, 18483122852, 18371436289, 18259239080, 18146528044,
  18033299955, 17919545637, 17805267678, 17690462709, 17575127314, 17459258025, 17342851321, 17225897443, 17108398962, 16990352196,
  16871753421, 16752598827, 16632878093, 16512593778, 16391741917, 16270318456, 16148319287, 16025740233, 15902577052, 15778825427,
  15654474044, 15529525376, 15403974886, 15277817954, 15151049880, 15023665883, 14895748869, 14767367216, 14638339586, 14508675590,
  14378354951, 14247372167, 14115737026, 13983428440, 13850440616, 13716862670, 13582593410, 13447626654, 13311956128, 13175575393,
  13038477894, 12900656953, 12762122868, 12622851477, 12482835658, 12342068094, 12200559342, 12058283720, 11915233439, 11771419207,
  11626814086, 11481467269, 11335331895, 11188379712, 11040601713, 10891988620, 10742530937, 10592239774, 10441084220, 10289053993,
  10136138552, 9982327018, 9827630702, 9672015589, 9515469824, 9357981218, 9199571513, 9040211559, 8879835972, 8718485302,
  8556133076, 8392742179, 8228338470, 8062861789, 7896347560, 7728721388, 7560004472, 7390168023, 7219191218, 7047058146,
  6873744534, 6699224905, 6523480361, 6346487267, 6168221126, 5988658212, 5807766214, 5625541096, 5441927527, 5256893678,
  5070405990, 4882428729, 4692923703, 4501851130, 4309167455, 4114827253, 3918781185, 3720987805, 3521375249, 3319881718,
  3116440185, 2910977127, 2703411855, 2493655943, 2281610831, 2067170957, 1850205228, 1630572677, 1408111204, 1182631222,
  953910210, 721676508, 485598337, 245255232, 0]

private def c170_out : List Nat :=
[0, 167631338, 334650914, 501058639, 666854425, 832038181, 996609815, 1160569234, 1323916343, 1486651046,
  1648773244, 1810282837, 1971179722, 2131463795, 2291134949, 2450193075, 2608638061, 2766469793, 2923688153, 3080293021,
  3236284273, 3391661782, 3546425417, 3700575045, 3854110527, 4007031720, 4159338478, 4311030649, 4462108077, 4612570600,
  4762418050, 4911650255, 5060267035, 5208268205, 5355653571, 5502422933, 5648576082, 5794112800, 5939032879, 6083336123,
  6227022347, 6370091379, 6512543056, 6654377227, 6795593747, 6936192483, 7076173308, 7215536107, 7354280771, 7492407201,
  7629915305, 7766805000, 7903076211, 8038728871, 8173762920, 8308178305, 8441974980, 8575152908, 8707712058, 8839652405,
  8970973932, 9101676627, 9231760486, 9361225511, 9490071711, 9618299100, 9745907698, 9872897531, 9999268630, 10125021031,
  10250154775, 10374669909, 10498566483, 10621844554, 10744504182, 10866545431, 10987968371, 11108773074, 11228959618, 11348528084,
  11467478557, 11585811126, 11703525882, 11820622920, 11937102341, 12052964246, 12168208739, 12282835928, 12396845921, 12510238831,
  12623014772, 12735173861, 12846716216, 12957641958, 13067951209, 13177644092, 13286720734, 13395181260, 13503025799, 13610254479,
  13716867431, 13822864784, 13928246670, 14033013221, 14137164568, 14240700844, 14343622181, 14445928710, 14547620564, 14648697874,
  14749160771, 14849009386, 14948243848, 15046864285, 15144870824, 15242263592, 15339042713, 15435208310, 15530760507, 15625699433,
  15720025213, 15813737970, 15906837824, 15999324892, 16091199289, 16182461125, 16273110507, 16363147542, 16452572333, 16541384978,
  16629585571, 16717174202, 16804150956, 16890515913, 16976269148, 17061410732, 17145940730, 17229859200, 17313166197, 17395861769,
  17477945958, 17559418800, 17640280324, 17720530554, 17800169509, 17879197199, 17957613627, 18035418789, 18112612671, 18189195254,
  18265166508, 18340526396, 18415274871, 18489411878, 18562937351, 18635851215, 18708153386, 18779843768, 18850922255, 18921388733,
  18991243073, 19060485135, 19129114769, 19197131810, 19264536083, 19331327397, 19397505549, 19463070322, 19528021485, 19592358791,
  19656081979, 19719190771, 19781684874, 19843563976, 19904827750, 19965475849, 20025507907, 20084923540, 20143722344, 20201903894,
  20259467743, 20316413422, 20372740438, 20428448275, 20483536389, 20538004212, 20591851148, 20645076570, 20697679823, 20749660220,
  20801017040, 20851749528, 20901856890, 20951338295, 21000192870, 21048419697, 21096017812, 21142986201, 21189323796, 21235029471,
  21280102036, 21324540234, 21368342731, 21411508109, 21454034855, 21495921348, 21537165835, 21577769811, 21617734753, 21657062480,
  21695754961, 21733813598, 21771239775, 21808034831, 21844200112, 21879736944, 21914646636, 21948930477, 21982589711, 22015625590,
  22048039347, 22079832195, 22111005329, 22141559899, 22171497008, 22200817794, 22229523432, 22257614967, 22285093398, 22311959815,
  22338215262, 22363860792, 22388897578, 22413326576, 22437148696, 22460364855, 22482976010, 22504983040, 22526386805, 22547188144,
  22567387878, 22586986807, 22605985742, 22624385475, 22642186747, 22659390279, 22675996803, 22692007031, 22707421717, 22722241532,
  22736467032, 22750098816, 22763137463, 22775584080, 22787438745, 22798702006, 22809374391, 22819456406, 22828948537, 22837851247,
  22846164979, 22853890154, 22861027136, 22867576303, 22873538010, 22878912590, 22883700354, 22887901591, 22891516529, 22894545412,
  22896988459, 22898845867, 22900117809, 22900804396, 22900905754, 22900421984, 22899353163, 22897699344, 22895460554, 22892636795,
  22889228045, 22885234214, 22880655227, 22875490984, 22869741357, 22863406192, 22856485308, 22848979011, 22840888010, 22832211940,
  22822950498, 22813103261, 22802669776, 22791649652, 22780042376, 22767847402, 22755064713, 22741693696, 22727733706, 22713184065,
  22698044060, 22682312944, 22665989935, 22649074316, 22631565233, 22613461794, 22594763070, 22575468199, 22555576173, 22535085944,
  22513996533, 22492306809, 22470015936, 22447122808, 22423626158, 22399524675, 22374817000, 22349501726, 22323577520, 22297042875,
  22269896233, 22242135981, 22213760454, 22184768061, 22155157021, 22124925494, 22094071578, 22062593512, 22030489372, 21997756861,
  21964393934, 21930398402, 21895767871, 21860500112, 21824592557, 21788042859, 21750848249, 21713006097, 21674513621, 21635367931,
  21595566061, 21555104919, 21513981282, 21472191833, 21429733137, 21386601634, 21342793645, 21298305323, 21253132819, 21207271980,
  21160718491, 21113467865, 21065515430, 21016856316, 20967485447, 20917397522, 20866587001, 20815048087, 20762774773, 20709760663,
  20655999033, 20601482806, 20546204510, 20490156244, 20433329629, 20375715755, 20317305140, 20258087586, 20198052120, 20137186876,
  20075478938, 20012914147, 19949476818, 19885149384, 19819911867, 19753740220, 19687180772, 19620231783, 19552953092, 19485371944,
  19417393919, 19349017214, 19280235740, 19211051923, 19141463903, 19071469799, 19001067712, 18930251333, 18859023114, 18787381095,
  18715323293, 18642847707, 18569947792, 18496616917, 18422862126, 18348690545, 18274081562, 18199028319, 18123547364, 18047631804,
  17971284179, 17894526179, 17817322028, 17739664582, 17661556333, 17583004708, 17503997502, 17424532285, 17344606588, 17264217935,
  17183363805, 17102046752, 17020264228, 16938008479, 16855276849, 16772071926, 16688391021, 16604242055, 16519611645, 16434480805,
  16348857473, 16262738766, 16176215376, 16089113000, 16001511921, 15913409125, 15824801555, 15735686114, 15646059660, 15555919008,
  15465260929, 15374076244, 15282367537, 15190131437, 15097364524, 15004063326, 14910224320, 14815837741, 14720906157, 14625425883,
  14529393190, 14432804266, 14335648784, 14237929300, 14139641845, 14040782360, 13941346732, 13841330781, 13740730260, 13639540848,
  13537751225, 13435363860, 13332374210, 13228777652, 13124569480, 13019744907, 12914386834, 12808563634, 12702093962, 12594987425,
  12487223739, 12378797397, 12269718180, 12159964994, 12049532039, 11938508425, 11826792953, 11714379435, 11601261588, 11487432967,
  11372887009, 11257617028, 11141633315, 11024911698, 10907445048, 10789226040, 10670265220, 10550536898, 10430033276, 10308765051,
  10186705276, 10063903134, 9940311754, 9815902871, 9690667467, 9564596253, 9437679721, 9309928968, 9181313069, 9051821730,
  8921444397, 8790170174, 8658010358, 8524930919, 8390919985, 8255965351, 8120088741, 7983260986, 7845416685, 7706596366,
  7566773535, 7425911057, 7284034768, 7141084483, 6997095602, 6851993703, 6705799960, 6558485552, 6410029626, 6260416240,
  6109621086, 5957618651, 5804389999, 5649911455, 5494158476, 5337107292, 5178725542, 5019009137, 4857902689, 4695374308,
  4531390370, 4365915069, 4198910133, 4030335697, 3860148113, 3688301853, 3514747465, 3339443377, 3162317586, 2983308134,
  2802347815, 2619362901, 2434272468, 2246987813, 2057410051, 1865433230, 1670925779, 1473746135, 1273731428, 1070691050,
  864401047, 654587611, 440915381, 222956729, 0]

private def c171_out : List Nat :=
[0, 164717679, 328835285, 492352774, 655270100, 817587216, 979304072, 1140420616, 1300936794, 1460852549,
  1620167823, 1778882554, 1936996677, 2094510125, 2251422829, 2407734714, 2563445704, 2718555719, 2873064675, 3026972484,
  3180279055, 3332984292, 3485088094, 3636590357, 3787490972, 3937789824, 4087486792, 4236581752, 4385074571, 4532965112,
  4680253231, 4826938776, 4973021589, 5118501502, 5263378340, 5407651919, 5551322063, 5694388606, 5836851394, 5978710285,
  6119965145, 6260615849, 6400662280, 6540104330, 6678941898, 6817174892, 6954803227, 7091826826, 7228245619, 7364059544,
  7499268546, 7633872577, 7767871595, 7901265566, 8034054461, 8166238259, 8297816944, 8428790506, 8559158942, 8688922254,
  8818080449, 8946633543, 9074581555, 9201924511, 9328662440, 9454795377, 9580323362, 9705246439, 9829564657, 9953278069,
  10076386733, 10198890709, 10320790063, 10442084864, 10562775185, 10682861102, 10802342695, 10921220047, 11039493246, 11157162380,
  11274227542, 11390688826, 11506546333, 11621800164, 11736450420, 11850497207, 11963940631, 12076780802, 12189017830, 12300651828,
  12411682911, 12522111193, 12631936792, 12741159826, 12849780414, 12957798676, 13065214733, 13172028707, 13278240719, 13383850892,
  13488859348, 13593266210, 13697071600, 13800275641, 13902878455, 14004880163, 14106280887, 14207080747, 14307279862, 14406878351,
  14505876331, 14604273918, 14702071226, 14799268368, 14895865455, 14991862597, 15087259904, 15182057490, 15276255465, 15369853938,
  15462853013, 15555252792, 15647053374, 15738254853, 15828857321, 15918860867, 16008265578, 16097071535, 16185278815, 16272887490,
  16359897628, 16446309291, 16532122536, 16617337416, 16701953977, 16785972260, 16869392300, 16952214127, 17034437763, 17116063225,
  17197090523, 17277519662, 17357350640, 17436583448, 17515218070, 17593254480, 17670692646, 17747532527, 17823774074, 17899417228,
  17974461923, 18048908081, 18122755617, 18196004435, 18268654429, 18340705483, 18412157471, 18483010256, 18553263688, 18622917607,
  18691971841, 18760426204, 18828280498, 18895534513, 18962188024, 19028240792, 19093692565, 19158543075, 19222792039, 19286439158,
  19349484117, 19411926584, 19473766209, 19535002625, 19595635446, 19655664266, 19715088659, 19773908180, 19832122361, 19889730713,
  19946732722, 20003127851, 20058915538, 20114095193, 20168666200, 20222627913, 20275979658, 20328720727, 20380850382, 20432367847,
  20483272312, 20533562926, 20583238798, 20632298994, 20680742532, 20728568382, 20775775459, 20822362622, 20868328666, 20913672319,
  20958392234, 21002486980, 21045955032, 21088794758, 21131004396, 21172585373, 21213539097, 21253866958, 21293570688, 21332652169,
  21371112718, 21408953635, 21446176177, 21482781607, 21518771170, 21554146092, 21588907583, 21623056807, 21656594936, 21689523123,
  21721842505, 21753554198, 21784659274, 21815158761, 21845053721, 21874345252, 21903034325, 21931121865, 21958608889, 21985496367,
  22011785278, 22037476723, 22062571587, 22087070707, 22110974931, 22134285146, 22157002161, 22179126766, 22200659733, 22221601814,
  22241953743, 22261716264, 22280890102, 22299475932, 22317474409, 22334886201, 22351711955, 22367952361, 22383608026, 22398679444,
  22413167151, 22427071663, 22440394025, 22453134255, 22465292841, 22476870251, 22487866931, 22498283307, 22508119785, 22517376749,
  22526054561, 22534153530, 22541673975, 22548616196, 22554980470, 22560767052, 22565976176, 22570608016, 22574662761, 22578140577,
  22581041608, 22583365974, 22585113733, 22586284960, 22586879705, 22586897993, 22586339827, 22585205184, 22583494016, 22581206251,
  22578341751, 22574900394, 22570882030, 22566286485, 22561113557, 22555363018, 22549035127, 22542130539, 22534648846, 22526589699,
  22517952632, 22508737149, 22498942815, 22488569074, 22477615339, 22466081547, 22453967044, 22441271145, 22427993130, 22414132247,
  22399687710, 22384658698, 22369044455, 22352844088, 22336056668, 22318681228, 22300716869, 22282162546, 22263017176, 22243279743,
  22222949081, 22202024318, 22180504313, 22158387766, 22135673332, 22112359620, 22088445191, 22063928679, 22038808546, 22013083202,
  21986751006, 21959810261, 21932259347, 21904096455, 21875319716, 21845927201, 21815917119, 21785287519, 21754036080, 21722160731,
  21689659257, 21656529241, 21622768429, 21588374229, 21553344272, 21517675767, 21481366063, 21444412356, 21406811736, 21368561218,
  21329657692, 21290097916, 21249878557, 21208996163, 21167447158, 21125227849, 21082334375, 21038762873, 20994509180, 20949568969,
  20903937743, 20857610822, 20810583329, 20762850183, 20714406076, 20665245466, 20615362555, 20564751334, 20513405409, 20461318061,
  20408482217, 20354890415, 20300534762, 20245406894, 20189497917, 20132798369, 20075298074, 20016986088, 19957850578, 19897878667,
  19837056242, 19775367671, 19712795454, 19649319692, 19584916440, 19520127119, 19454949997, 19389383334, 19323486969, 19257288147,
  19190692448, 19123698069, 19056298921, 18988497430, 18920291736, 18851679958, 18782660197, 18713226144, 18643380251, 18573120558,
  18502445082, 18431351822, 18359834233, 18287885684, 18215513219, 18142723964, 18069497307, 17995826390, 17921727761, 17847194527,
  17772229228, 17696853554, 17621031729, 17544756609, 17468030686, 17390861387, 17313236507, 17235153616, 17156610246, 17077603919,
  16998132115, 16918197388, 16837797190, 16756923767, 16675574463, 16593751866, 16511453287, 16428686647, 16345438563, 16261690049,
  16177449043, 16092712662, 16007571598, 15921851548, 15835632796, 15748912326, 15661687082, 15573953967, 15485709839, 15396951513,
  15307675760, 15217873401, 15127547020, 15036693246, 14945308659, 14853389787, 14760933107, 14667928854, 14574379596, 14480281648,
  14385631281, 14290424683, 14194651527, 14098314369, 14001409241, 13903932082, 13805878780, 13707245155, 13608026960, 13508219874,
  13407812577, 13306807538, 13205200214, 13102985982, 13000160136, 12896717889, 12792742142, 12688301268, 12583213922, 12477489712,
  12371108352, 12264064336, 12156367445, 12047996585, 11938945956, 11829304668, 11718971522, 11607940330, 11496204809, 11383758514,
  11270594882, 11156707227, 11042105840, 10926766549, 10810682225, 10693845543, 10576267049, 10457921054, 10338799758, 10218913859,
  10098236410, 9976816594, 9854607540, 9731580983, 9607727905, 9483039017, 9357504811, 9231136384, 9103902811, 8975793798,
  8846798791, 8716906894, 8586129404, 8454432291, 8321803683, 8188231375, 8053737091, 7918291662, 7781829687, 7644391694,
  7505951190, 7366471038, 7225977075, 7084409116, 6941802561, 6798082988, 6653271571, 6507339490, 6360265890, 6212034830,
  6062622002, 5912001893, 5760155567, 5607059349, 5452688696, 5297019838, 5140020414, 4981686335, 4821962213, 4660816158,
  4498214546, 4334121571, 4168498961, 4001306851, 3832501593, 3662037659, 3489865597, 3315943835, 3140200370, 2962573244,
  2782995251, 2601392663, 2417684556, 2231782227, 2043586791, 1852992296, 1659867171, 1464069853, 1265437472, 1063779420,
  858871743, 650440633, 438150729, 221574403, 0]

private def c172_m0 : List Nat :=
[0, 162270347, 323949881, 485038586, 645536443, 805443430, 964759523, 1123484694, 1281618913, 1439162147,
  1596114359, 1752475508, 1908245550, 2063424438, 2218012121, 2372008543, 2525413644, 2678227359, 2830449620, 2982080353,
  3133119480, 3283566916, 3433422572, 3582686352, 3731358154, 3879437871, 4026925388, 4173820582, 4320123324, 4465833476,
  4610950891, 4755475413, 4899406896, 5042745200, 5185490196, 5327641763, 5469199789, 5610164174, 5750534826, 5890311661,
  6029494601, 6168083576, 6306078524, 6443479390, 6580286124, 6716498685, 6852117038, 6987141153, 7121571008, 7255406588,
  7388647881, 7521294884, 7653347597, 7784806028, 7915670189, 8045940097, 8175615775, 8304697251, 8433184558, 8561077735,
  8688376825, 8815081876, 8941192940, 9066710073, 9191633336, 9315962793, 9439698512, 9562840566, 9685389029, 9807343980,
  9928705501, 10049473678, 10169648599, 10289230355, 10408219041, 10526614754, 10644417594, 10761627663, 10878245065, 10994269906,
  11109702298, 11224542352, 11338790179, 11452445894, 11565509613, 11677981453, 11789861533, 11901149973, 12011846894, 12121952417,
  12231466666, 12340389764, 12448721835, 12556463003, 12663613393, 12770173130, 12876142340, 12981521147, 13086309676, 13190508051,
  13294116397, 13397134836, 13499563491, 13601402484, 13702651936, 13803311967, 13903382695, 14002864237, 14101756709, 14200060224,
  14297774895, 14394900831, 14491438141, 14587386931, 14682747307, 14777519378, 14871703251, 14965299029, 15058306812, 15150726696,
  15242558773, 15333803133, 15424459860, 15514529038, 15604010746, 15692905058, 15781212044, 15868931769, 15956064292, 16042609668,
  16128567945, 16213939167, 16298723372, 16382920592, 16466530853, 16549554174, 16631990569, 16713840045, 16795102602, 16875778234,
  16955866929, 17035368668, 17114283423, 17192611158, 17270351830, 17347505386, 17424071766, 17500050900, 17575442710, 17650247107,
  17724463993, 17798093260, 17871134791, 17943588457, 18015454119, 18086731628, 18157420823, 18227521530, 18297033564, 18365956727,
  18434290808, 18502035583, 18569190816, 18635756254, 18701731632, 18767116669, 18831911069, 18896114520, 18959726695, 19022747247,
  19085175815, 19147012017, 19208255455, 19268905710, 19328962343, 19388424896, 19447292888, 19505565817, 19563243158, 19620324360,
  19676808848, 19732696021, 19787985250, 19842675878, 19896767217, 19950258550, 20003149125, 20055438157, 20107124823, 20158208263,
  20208687575, 20258561815, 20307829991, 20356491063, 20404543938, 20451987466, 20498820435, 20545041566, 20590649504, 20635642813,
  20680019963, 20723779318, 20766919113, 20809440716, 20851345476, 20892634725, 20933309776, 20973372284, 21012824051, 21051666321,
  21089900320, 21127527230, 21164548242, 21200964529, 21236777246, 21271987529, 21306596473, 21340605179, 21374014731, 21406826196,
  21439040621, 21470659011, 21501682326, 21532111560, 21561947745, 21591191785, 21619844540, 21647906961, 21675379954, 21702264433,
  21728561434, 21754271779, 21779396243, 21803935611, 21827890708, 21851262281, 21874051061, 21896257758, 21917883065, 21938927656,
  21959392216, 21979277411, 21998583858, 22017312155, 22035462911, 22053036717, 22070034206, 22086455930, 22102302327, 22117573878,
  22132271046, 22146394817, 22159945158, 22172922504, 22185327270, 22197159849, 22208420616, 22219109924, 22229228106, 22238775474,
  22247752285, 22256158810, 22263995298, 22271261977, 22277959054, 22284086713, 22289645082, 22294634301, 22299054490, 22302905745,
  22306188140, 22308901689, 22311046420, 22312622337, 22313629422, 22314067632, 22313936901, 22313237138, 22311968228, 22310129990,
  22307722258, 22304744842, 22301197526, 22297080067, 22292392196, 22287134128, 22281306473, 22274908785, 22267940675, 22260401639,
  22252291144, 22243608716, 22234353762, 22224525658, 22214124303, 22203149007, 22191599048, 22179473673, 22166772095, 22153493493,
  22139637012, 22125201863, 22110187120, 22094591821, 22078414967, 22061655626, 22044312723, 22026385143, 22007871840, 21988771617,
  21969083571, 21948806530, 21927939166, 21906480106, 21884427930, 21861781173, 21838538441, 21814698168, 21790258740, 21765218488,
  21739575692, 21713328705, 21686475694, 21659014766, 21630943970, 21602261490, 21572965353, 21543053217, 21512522988, 21481372432,
  21449599111, 21417200751, 21384174742, 21350518694, 21316229800, 21281305391, 21245742646, 21209538640, 21172690372, 21135194717,
  21097048419, 21058248132, 21018790392, 20978671612, 20937888087, 20896435946, 20854311316, 20811510026, 20768027743, 20723859964,
  20679002003, 20633448980, 20587195811, 20540237188, 20492567568, 20444181155, 20395071943, 20345233543, 20294659243, 20243341980,
  20191274302, 20138448330, 20084855716, 20030487586, 19975334500, 19919386308, 19862632098, 19805060073, 19746657396, 19687410004,
  19627302322, 19566316918, 19504433973, 19441629648, 19378440958, 19314866198, 19250903637, 19186551535, 19121869731, 19056885471,
  18991504334, 18925724517, 18859539931, 18792953001, 18725961868, 18658564652, 18590759452, 18522539961, 18453908630, 18384863498,
  18315402584, 18245523886, 18175220858, 18104486871, 18033328967, 17961754273, 17889742178, 17817285823, 17744401755, 17671083083,
  17597332346, 17523171234, 17448563971, 17373503412, 17297992050, 17222037312, 17145626993, 17068758664, 16991429855, 16913638089,
  16835380846, 16756660681, 16677475045, 16597816184, 16517681442, 16437073406, 16355989389, 16274437310, 16192403788, 16109869835,
  16026843391, 15943321571, 15859395069, 15774889581, 15689885390, 15604379482, 15518368800, 15431850246, 15344820680, 15257276916,
  15169215724, 15080627927, 14991516108, 14901876896, 14811706870, 14721002560, 14629760442, 14537970751, 14445636055, 14352752669,
  14259316864, 14165324827, 14070766233, 13975643637, 13879953070, 13783690473, 13686851733, 13589432670, 13491429036, 13392836511,
  13293643776, 13193853299, 13093460537, 12992460866, 12890849581, 12788621895, 12685860710, 12582634397, 12478761613, 12374251964,
  12269085166, 12163255712, 12056773383, 11949617085, 11841781018, 11733354292, 11624235707, 11514419077, 11403898117, 11292666383,
  11180717312, 11068044219, 10954657393, 10840532664, 10725662902, 10610040782, 10493676850, 10376545416, 10258638681, 10139967344,
  10020504457, 9900299202, 9779304710, 9657492714, 9534854198, 9411379872, 9287060227, 9161906361, 9035887350, 8908992899,
  8781212453, 8652535118, 8522972190, 8392489639, 8261075593, 8128717847, 7995438125, 7861207258, 7725959845, 7589736414,
  7452510471, 7314244881, 7174965479, 7034612082, 6893220089, 6750715078, 6607118223, 6462400703, 6316541665, 6169525167,
  6021326901, 5871921353, 5721289589, 5569407933, 5416251842, 5261797545, 5106012683, 4948893166, 4790383606, 4630452113,
  4469065063, 4306186650, 4141778602, 3975801054, 3808210358, 3638960986, 3468003486, 3295296286, 3120767382, 2944354818,
  2765991386, 2585603360, 2403109814, 2218422047, 2031441173, 1842061240, 1650150676, 1455567920, 1258150101, 1057706611,
  854013496, 646796947, 435721605, 220359841, 0]

private def c172_out : List Nat :=
[0, 162268114, 323945424, 485031914, 645527565, 805432355, 964746260, 1123469253, 1281601303, 1439142377,
  1596092438, 1752451446, 1908219357, 2063396123, 2217981693, 2371976012, 2525379019, 2678190651, 2830410838, 2982039507,
  3133076579, 3283521970, 3433375591, 3582637346, 3731307133, 3879384845, 4026870366, 4173763575, 4320064342, 4465772529,
  4610887989, 4755410567, 4899340115, 5042676495, 5185419577, 5327569240, 5469125372, 5610087874, 5750456653, 5890231625,
  6029412713, 6167999847, 6305992964, 6443392009, 6580196933, 6716407695, 6852024259, 6987046596, 7121474684, 7255308507,
  7388548054, 7521193321, 7653244309, 7784701026, 7915563483, 8045831698, 8175505694, 8304585499, 8433071146, 8560962673,
  8688260124, 8814963547, 8941072994, 9066588521, 9191510189, 9315838062, 9439572208, 9562712700, 9685259612, 9807213023,
  9928573015, 10049339674, 10169513088, 10289093348, 10408080549, 10526474788, 10644276165, 10761484782, 10878100743, 10994124155,
  11109555129, 11224393775, 11338640206, 11452294536, 11565356881, 11677827358, 11789706086, 11900993185, 12011688776, 12121792980,
  12231305921, 12340227722, 12448558507, 12556298400, 12663447527, 12770006012, 12875973980, 12981351557, 13086138867, 13190336034,
  13293943183, 13396960436, 13499387917, 13601225747, 13702474047, 13803132936, 13903202533, 14002682956, 14101574319, 14199876737,
  14297590322, 14394715183, 14491251429, 14587199165, 14682558499, 14777329539, 14871512392, 14965107161, 15058113946, 15150532843,
  15242363944, 15333607339, 15424263112, 15514331347, 15603812123, 15692705514, 15781011590, 15868730416, 15955862051, 16042406549,
  16128363959, 16213734325, 16298517685, 16382714071, 16466323509, 16549346018, 16631781611, 16713630296, 16794892072, 16875566935,
  16955654872, 17035155863, 17114069881, 17192396890, 17270136846, 17347289697, 17423855383, 17499833834, 17575224971, 17650028705,
  17724244939, 17797873565, 17870914465, 17943367511, 18015232564, 18086509474, 18157198080, 18227298209, 18296809675, 18365732281,
  18434065815, 18501810054, 18568964761, 18635529684, 18701504557, 18766889100, 18831683016, 18895885994, 18959497705, 19022517804,
  19084945929, 19146781699, 19208024714, 19268674556, 19328730787, 19388192948, 19447060558, 19505333116, 19563010095, 19620090946,
  19676575093, 19732461935, 19787750843, 19842441160, 19896532198, 19950023240, 20002913534, 20055202295, 20106888700, 20157971889,
  20208450960, 20258324968, 20307592922, 20356253782, 20404306455, 20451749791, 20498582577, 20544803534, 20590411309, 20635404464,
  20679781470, 20723540691, 20766680362, 20809201850, 20851106504, 20892395657, 20933070622, 20973133052, 21012584751, 21051426962,
  21089660911, 21127287781, 21164308762, 21200725027, 21236537730, 21271748009, 21306356957, 21340365676, 21373775250, 21406586745,
  21438801210, 21470419648, 21501443019, 21531872318, 21561708576, 21590952698, 21619605543, 21647668062, 21675141161, 21702025755,
  21728322879, 21754033355, 21779157958, 21803697474, 21827652726, 21851024463, 21873813414, 21896020290, 21917645784, 21938690570,
  21959155332, 21979040737, 21998347401, 22017075923, 22035226912, 22052800958, 22069798695, 22086220674, 22102067333, 22117339154,
  22132036599, 22146160654, 22159711287, 22172688932, 22185094003, 22196926895, 22208187981, 22218877616, 22228996131, 22238543839,
  22247520997, 22255927876, 22263764725, 22271031772, 22277729223, 22283857263, 22289416019, 22294405633, 22298826223, 22302677886,
  22305960695, 22308674664, 22310819821, 22312396171, 22313403695, 22313842351, 22313712072, 22313012767, 22311744321, 22309906553,
  22307499298, 22304522365, 22300975538, 22296858574, 22292171204, 22286913643, 22281086501, 22274689332, 22267721746, 22260183240,
  22252073280, 22243391393, 22234136986, 22224309435, 22213908638, 22202933906, 22191384517, 22179259717, 22166558719, 22153280703,
  22139424814, 22124990262, 22109976121, 22094381430, 22078205189, 22061446467, 22044104188, 22026177237, 22007664568, 21988564985,
  21968877583, 21948601192, 21927734483, 21906276082, 21884224571, 21861578483, 21838336425, 21814496832, 21790058088, 21765018525,
  21739376422, 21713130134, 21686277826, 21658817607, 21630747524, 21602065762, 21572770348, 21542858939, 21512329442, 21481179622,
  21449407041, 21417009426, 21383984166, 21350328873, 21316040738, 21281117092, 21245555115, 21209351881, 21172504389, 21135009514,
  21096864001, 21058064504, 21018607558, 20978489575, 20937706852, 20896255517, 20854131698, 20811331223, 20767849759, 20723682802,
  20678825668, 20633273476, 20587021141, 20540063356, 20492394579, 20444009012, 20394900650, 20345063104, 20294489662, 20243173261,
  20191106449, 20138281347, 20084689607, 20030322354, 19975170149, 19919222842, 19862469521, 19804898388, 19746496607, 19687250114,
  19627143336, 19566158839, 19504276805, 19441473393, 19378285617, 19314711771, 19250750124, 19186398936, 19121718046, 19056734700,
  18991354477, 18925575574, 18859391902, 18792805886, 18725815667, 18658419365, 18590615079, 18522396502, 18453766085, 18384721867,
  18315261867, 18245384083, 18175081969, 18104348896, 18033191906, 17961618126, 17889606945, 17817151504, 17744268350, 17670950592,
  17597200769, 17523040570, 17448434220, 17373374575, 17297864127, 17221910303, 17145500898, 17068633482, 16991305587, 16913514735,
  16835258406, 16756539155, 16677354432, 16597696484, 16517562655, 16436955533, 16355872430, 16274321265, 16192288657, 16109755618,
  16026730088, 15943209182, 15859283594, 15774779020, 15689775743, 15604270748, 15518260980, 15431743340, 15344714687, 15257171836,
  15169111558, 15080524674, 14991413769, 14901775471, 14811606359, 14720902963, 14629661759, 14537872981, 14445539199, 14352656727,
  14259221836, 14165230713, 14070673033, 13975551351, 13879861698, 13783600015, 13686762189, 13589344040, 13491341320, 13392749709,
  13293557888, 13193768325, 13093376477, 12992377720, 12890767349, 12788540577, 12685780305, 12582554906, 12478683036, 12374174301,
  12269008416, 12163179875, 12056698460, 11949543075, 11841707921, 11733282108, 11624164437, 11514348720, 11403828674, 11292597854,
  11180649697, 11067977518, 10954591606, 10840467791, 10725598943, 10609977736, 10493614717, 10376484197, 10258578376, 10139907953,
  10020445980, 9900241639, 9779248061, 9657436979, 9534799376, 9411325964, 9287007233, 9161854281, 9035836184, 8908942647,
  8781163115, 8652486694, 8522924680, 8392443043, 8261029911, 8128673078, 7995394269, 7861164316, 7725917816, 7589695298,
  7452470269, 7314205592, 7174927104, 7034574621, 6893183542, 6750679445, 6607083504, 6462366898, 6316508774, 6169493189,
  6021295837, 5871891203, 5721260352, 5569379609, 5416224432, 5261771049, 5105987100, 4948868496, 4790359850, 4630429271,
  4469043135, 4306165636, 4141758502, 3975781867, 3808192084, 3638943625, 3467987039, 3295280753, 3120752763, 2944341113,
  2765978595, 2585591483, 2403098851, 2218411998, 2031432037, 1842053018, 1650143368, 1455561525, 1258144620, 1057702043,
  854009842, 646794207, 435719778, 220358927, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 544 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 414 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 96876807 97627790 1000000 tailC_130_1024 414 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 270907098966 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    270907098966 * 750983 ^ 80 ≤ 31 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 31 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 544, (runPrimalTours 544 130 1024 80 (gsInitList180 544)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 544) (b := 130) (epsP := 1024) (s_sub_b := 414) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 96876807) (bp := 97627790) (p := 750983) (q := 1000000)
    (D := 1000000000) (A := 270907098966) (B := 31) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 544 170 44000 5 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 374) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 544 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 373) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 544 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 372) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 544 172 44000 10 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 372) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 544 172 44000 24 c171_out = c172_out := by
  have ha0 : runPrimalTours 544 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 544 172 44000 24 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 544 172 44000 t c171_out) (show (24 : Nat) = 14 + 10 from rfl)).trans
      ((runPrimalTours_add 544 172 44000 14 10 c171_out).trans
        ((congrArg (runPrimalTours 544 172 44000 10) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 544 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 544 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 162268103 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 544 W14_D_FIN W14_EPS_172 (runCone 544 w14OuterCone c172_out) = 162268103 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 162268103 D24 (1259607 * 1259607) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 544 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 544 544 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 544 544 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 544, (gsSchedUQ24_180 544 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 544 w14OuterStages = (runPrimalTours 544 172 W14_EPS_172 24 (runPrimalTours 544 171 W14_EPS_172 2 (runPrimalTours 544 170 W14_EPS_172 5 (runPrimalTours 544 130 W14_EPS_PRE 80 (gsInitList180 544))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 544 w14OuterStages = (runPrimalTours 544 172 44000 24 (runPrimalTours 544 171 44000 2 (runPrimalTours 544 170 44000 5 (runPrimalTours 544 130 1024 80 (gsInitList180 544))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 544, (runPrimalTours 544 170 44000 5 (runPrimalTours 544 130 1024 80 (gsInitList180 544))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h_stage0_le r hr
  have h2 : ∀ r ≤ 544, (runPrimalTours 544 171 44000 2 (runPrimalTours 544 170 44000 5 (runPrimalTours 544 130 1024 80 (gsInitList180 544)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 24 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 544 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 544) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 544) (le_refl 544)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 544) (le_refl 544)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 162268103 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 544 W14_D_FIN W14_EPS_172
            (runCone 544 w14OuterCone (gsSchedUQ24_180 544 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 544 W14_D_FIN W14_EPS_172 (runCone 544 w14OuterCone c172_out) := hmono_n
      _ = 162268103 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((162268103 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1259607 * 1259607 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
