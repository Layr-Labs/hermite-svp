import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 648` Hermite Multiplier (`gamma = 3125760 / 10000 = 312.576000`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 170x8 -> 171x4 -> 172x16` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `192765077` (`gamma_exact = 312.575791 <= 312.576000`).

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
def W14_GAMMA_NUM : Nat := 3125760
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 170 8 W14_EPS_172
  , .primal 171 4 W14_EPS_172
  , .primal 172 16 W14_EPS_172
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
[0, 1634249536, 3263447296, 4887593280, 6506687488, 8120729920, 9729720576, 11333659456, 12932546560, 14526381888,
  16115165440, 17698897216, 19277577216, 20851205440, 22419781888, 23983306560, 25541779456, 27095200576, 28643569920, 30186887488,
  31725153280, 33258367296, 34786529536, 36309640000, 37827698688, 39340705600, 40848660736, 42351564096, 43849415680, 45342215488,
  46829963520, 48312659776, 49790304256, 51262896960, 52730437888, 54192927040, 55650364416, 57102750016, 58550083840, 59992365888,
  61429596160, 62861774656, 64288901376, 65710976320, 67127999488, 68539970880, 69946890496, 71348758336, 72745574400, 74137338688,
  75524051200, 76905711936, 78282320896, 79653878080, 81020383488, 82381837120, 83738238976, 85089589056, 86435887360, 87777133888,
  89113328640, 90444471616, 91770562816, 93091602240, 94407589888, 95718525760, 97024409856, 98325242176, 99621022720, 100911751488,
  102197428480, 103478053696, 104753627136, 106024148800, 107289618688, 108550036800, 109805403136, 111055717696, 112300980480, 113541191488,
  114776350720, 116006458176, 117231513856, 118451517760, 119666469888, 120876370240, 122081218816, 123281015616, 124475760640, 125665453888,
  126850095360, 128029685056, 129204222976, 130373709120, 131538143488, 132697526080, 133851856896, 135001135936, 136145363200, 137284538688,
  138418662400, 139547734336, 140671754496, 141790722880, 142904639488, 144013504320, 145117317376, 146216078656, 147309788160, 148398445888,
  149482051840, 150560606016, 151634108416, 152702559040, 153765957888, 154824304960, 155877600256, 156925843776, 157969035520, 159007175488,
  160040263680, 161068300096, 162091284736, 163109217600, 164122098688, 165129928000, 166132705536, 167130431296, 168123105280, 169110727488,
  170093297920, 171070816576, 172043283456, 173010698560, 173973061888, 174930373440, 175882633216, 176829841216, 177771997440, 178709101888,
  179641154560, 180568155456, 181490104576, 182407001920, 183318847488, 184225641280, 185127383296, 186024073536, 186915712000, 187802298688,
  188683833600, 189560316736, 190431748096, 191298127680, 192159455488, 193015731520, 193866955776, 194713128256, 195554248960, 196390317888,
  197221335040, 198047300416, 198868214016, 199684075840, 200494885888, 201300644160, 202101350656, 202897005376, 203687608320, 204473159488,
  205253658880, 206029106496, 206799502336, 207564846400, 208325138688, 209080379200, 209830567936, 210575704896, 211315790080, 212050823488,
  212780805120, 213505734976, 214225613056, 214940439360, 215650213888, 216354936640, 217054607616, 217749226816, 218438794240, 219123309888,
  219802773760, 220477185856, 221146546176, 221810854720, 222470111488, 223124316480, 223773469696, 224417571136, 225056620800, 225690618688,
  226319564800, 226943459136, 227562301696, 228176092480, 228784831488, 229388518720, 229987154176, 230580737856, 231169269760, 231752749888,
  232331178240, 232904554816, 233472879616, 234036152640, 234594373888, 235147543360, 235695661056, 236238726976, 236776741120, 237309703488,
  237837614080, 238360472896, 238878279936, 239391035200, 239898738688, 240401390400, 240898990336, 241391538496, 241879034880, 242361479488,
  242838872320, 243311213376, 243778502656, 244240740160, 244697925888, 245150059840, 245597142016, 246039172416, 246476151040, 246908077888,
  247334952960, 247756776256, 248173547776, 248585267520, 248991935488, 249393551680, 249790116096, 250181628736, 250568089600, 250949498688,
  251325856000, 251697161536, 252063415296, 252424617280, 252780767488, 253131865920, 253477912576, 253818907456, 254154850560, 254485741888,
  254811581440, 255132369216, 255448105216, 255758789440, 256064421888, 256365002560, 256660531456, 256951008576, 257236433920, 257516807488,
  257792129280, 258062399296, 258327617536, 258587784000, 258842898688, 259092961600, 259337972736, 259577932096, 259812839680, 260042695488,
  260267499520, 260487251776, 260701952256, 260911600960, 261116197888, 261315743040, 261510236416, 261699678016, 261884067840, 262063405888,
  262237692160, 262406926656, 262571109376, 262730240320, 262884319488, 263033346880, 263177322496, 263316246336, 263450118400, 263578938688,
  263702707200, 263821423936, 263935088896, 264043702080, 264147263488, 264245773120, 264339230976, 264427637056, 264510991360, 264589293888,
  264662544640, 264730743616, 264793890816, 264851986240, 264905029888, 264953021760, 264995961856, 265033850176, 265066686720, 265094471488,
  265117204480, 265134885696, 265147515136, 265155092800, 265157618688, 265155092800, 265147515136, 265134885696, 265117204480, 265094471488,
  265066686720, 265033850176, 264995961856, 264953021760, 264905029888, 264851986240, 264793890816, 264730743616, 264662544640, 264589293888,
  264510991360, 264427637056, 264339230976, 264245773120, 264147263488, 264043702080, 263935088896, 263821423936, 263702707200, 263578938688,
  263450118400, 263316246336, 263177322496, 263033346880, 262884319488, 262730240320, 262571109376, 262406926656, 262237692160, 262063405888,
  261884067840, 261699678016, 261510236416, 261315743040, 261116197888, 260911600960, 260701952256, 260487251776, 260267499520, 260042695488,
  259812839680, 259577932096, 259337972736, 259092961600, 258842898688, 258587784000, 258327617536, 258062399296, 257792129280, 257516807488,
  257236433920, 256951008576, 256660531456, 256365002560, 256064421888, 255758789440, 255448105216, 255132369216, 254811581440, 254485741888,
  254154850560, 253818907456, 253477912576, 253131865920, 252780767488, 252424617280, 252063415296, 251697161536, 251325856000, 250949498688,
  250568089600, 250181628736, 249790116096, 249393551680, 248991935488, 248585267520, 248173547776, 247756776256, 247334952960, 246908077888,
  246476151040, 246039172416, 245597142016, 245150059840, 244697925888, 244240740160, 243778502656, 243311213376, 242838872320, 242361479488,
  241879034880, 241391538496, 240898990336, 240401390400, 239898738688, 239391035200, 238878279936, 238360472896, 237837614080, 237309703488,
  236776741120, 236238726976, 235695661056, 235147543360, 234594373888, 234036152640, 233472879616, 232904554816, 232331178240, 231752749888,
  231169269760, 230580737856, 229987154176, 229388518720, 228784831488, 228176092480, 227562301696, 226943459136, 226319564800, 225690618688,
  225056620800, 224417571136, 223773469696, 223124316480, 222470111488, 221810854720, 221146546176, 220477185856, 219802773760, 219123309888,
  218438794240, 217749226816, 217054607616, 216354936640, 215650213888, 214940439360, 214225613056, 213505734976, 212780805120, 212050823488,
  211315790080, 210575704896, 209830567936, 209080379200, 208325138688, 207564846400, 206799502336, 206029106496, 205253658880, 204473159488,
  203687608320, 202897005376, 202101350656, 201300644160, 200494885888, 199684075840, 198868214016, 198047300416, 197221335040, 196390317888,
  195554248960, 194713128256, 193866955776, 193015731520, 192159455488, 191298127680, 190431748096, 189560316736, 188683833600, 187802298688,
  186915712000, 186024073536, 185127383296, 184225641280, 183318847488, 182407001920, 181490104576, 180568155456, 179641154560, 178709101888,
  177771997440, 176829841216, 175882633216, 174930373440, 173973061888, 173010698560, 172043283456, 171070816576, 170093297920, 169110727488,
  168123105280, 167130431296, 166132705536, 165129928000, 164122098688, 163109217600, 162091284736, 161068300096, 160040263680, 159007175488,
  157969035520, 156925843776, 155877600256, 154824304960, 153765957888, 152702559040, 151634108416, 150560606016, 149482051840, 148398445888,
  147309788160, 146216078656, 145117317376, 144013504320, 142904639488, 141790722880, 140671754496, 139547734336, 138418662400, 137284538688,
  136145363200, 135001135936, 133851856896, 132697526080, 131538143488, 130373709120, 129204222976, 128029685056, 126850095360, 125665453888,
  124475760640, 123281015616, 122081218816, 120876370240, 119666469888, 118451517760, 117231513856, 116006458176, 114776350720, 113541191488,
  112300980480, 111055717696, 109805403136, 108550036800, 107289618688, 106024148800, 104753627136, 103478053696, 102197428480, 100911751488,
  99621022720, 98325242176, 97024409856, 95718525760, 94407589888, 93091602240, 91770562816, 90444471616, 89113328640, 87777133888,
  86435887360, 85089589056, 83738238976, 82381837120, 81020383488, 79653878080, 78282320896, 76905711936, 75524051200, 74137338688,
  72745574400, 71348758336, 69946890496, 68539970880, 67127999488, 65710976320, 64288901376, 62861774656, 61429596160, 59992365888,
  58550083840, 57102750016, 55650364416, 54192927040, 52730437888, 51262896960, 49790304256, 48312659776, 46829963520, 45342215488,
  43849415680, 42351564096, 40848660736, 39340705600, 37827698688, 36309640000, 34786529536, 33258367296, 31725153280, 30186887488,
  28643569920, 27095200576, 25541779456, 23983306560, 22419781888, 20851205440, 19277577216, 17698897216, 16115165440, 14526381888,
  12932546560, 11333659456, 9729720576, 8120729920, 6506687488, 4887593280, 3263447296, 1634249536, 0]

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
[0, 233640387, 466561302, 698762745, 930244717, 1161007219, 1391050252, 1620373816, 1848977912, 2076862539,
  2304027698, 2530473389, 2756199611, 2981206364, 3205493648, 3429061461, 3651909803, 3874038673, 4095448069, 4316137990,
  4536108434, 4755359399, 4973890884, 5191702887, 5408795405, 5625168436, 5840821978, 6055756028, 6269970583, 6483465641,
  6696241199, 6908297254, 7119633803, 7330250843, 7540148370, 7749326382, 7957784875, 8165523846, 8372543292, 8578843209,
  8784423594, 8989284444, 9193425756, 9396847526, 9599549751, 9801532428, 10002795554, 10203339126, 10403163141, 10602267597,
  10800652490, 10998317818, 11195263579, 11391489771, 11586996391, 11781783437, 11975850908, 12169198802, 12361827117, 12553735853,
  12744925008, 12935394581, 13125144572, 13314174981, 13502485807, 13690077051, 13876948713, 14063100794, 14248533294, 14433246215,
  14617239559, 14800513326, 14983067519, 15164902141, 15346017193, 15526412679, 15706088602, 15885044965, 16063281772, 16240799026,
  16417596732, 16593674895, 16769033519, 16943672609, 17117592171, 17290792210, 17463272732, 17635033742, 17806075248, 17976397255,
  18145999771, 18314882802, 18483046356, 18650490439, 18817215059, 18983220224, 19148505941, 19313072219, 19476919065, 19640046487,
  19802454493, 19964143092, 20125112291, 20285362098, 20444892522, 20603703570, 20761795251, 20919167572, 21075820540, 21231754163,
  21386968449, 21541463404, 21695239034, 21848295346, 22000632346, 22152250039, 22303148430, 22453327523, 22602787322, 22751527830,
  22899549050, 23046850984, 23193433632, 23339296994, 23484441069, 23628865855, 23772571349, 23915557546, 24057824441, 24199372026,
  24340200293, 24480309232, 24619698830, 24758369074, 24896319949, 25033551438, 25170063524, 25305856188, 25440929411, 25575283173,
  25708917452, 25841832227, 25974027477, 26105503179, 26236259310, 26366295849, 26495612772, 26624210058, 26752087684, 26879245628,
  27005683869, 27131402386, 27256401158, 27380680165, 27504239388, 27627078808, 27749198407, 27870598169, 27991278077, 28111238116,
  28230478272, 28348998533, 28466798886, 28583879321, 28700239828, 28815880399, 28930801027, 29045001706, 29158482432, 29271243202,
  29383284014, 29494604868, 29605205765, 29715086707, 29824247699, 29932688746, 30040409855, 30147411035, 30253692296, 30359253649,
  30464095108, 30568216688, 30671618404, 30774300275, 30876262319, 30977504557, 31078027011, 31177829704, 31276912661, 31375275907,
  31472919470, 31569843377, 31666047659, 31761532345, 31856297468, 31950343060, 32043669154, 32136275785, 32228162989, 32319330801,
  32409779258, 32499508398, 32588518259, 32676808879, 32764380298, 32851232555, 32937365689, 33022779740, 33107474749, 33191450755,
  33274707798, 33357245917, 33439065152, 33520165542, 33600547125, 33680209939, 33759154021, 33837379408, 33914886134, 33991674234,
  34067743741, 34143094686, 34217727099, 34291641008, 34364836440, 34437313420, 34509071970, 34580112110, 34650433858, 34720037229,
  34788922235, 34857088885, 34924537185, 34991267138, 35057278742, 35122571993, 35187146882, 35251003396, 35314141517, 35376561222,
  35438262483, 35499245267, 35559509536, 35619055244, 35677882341, 35735990769, 35793380463, 35850051351, 35906003353, 35961236380,
  36015750336, 36069545114, 36122620598, 36174976662, 36226613169, 36277529970, 36327726903, 36377203794, 36425960455, 36473996681,
  36521312252, 36567906929, 36613780493, 36658932741, 36703363489, 36747072568, 36790059826, 36832325126, 36873868352, 36914689399,
  36954788176, 36994164607, 37032818630, 37070750196, 37107959270, 37144445830, 37180209866, 37215251380, 37249570385, 37283166907,
  37316040981, 37348192655, 37379621985, 37410329037, 37440313887, 37469576621, 37498117332, 37525936122, 37553033101, 37579408386,
  37605062102, 37629994381, 37654205362, 37677695188, 37700464011, 37722511986, 37743839275, 37764446042, 37784332458, 37803498698,
  37821944939, 37839671363, 37856678159, 37872965530, 37888533678, 37903382809, 37917513128, 37930924841, 37943618154, 37955593274,
  37966850405, 37977389757, 37987211538, 37996315954, 38004703208, 38012373501, 38019327031, 38025563993, 38031084578, 38035888973,
  38039977361, 38043349920, 38046006824, 38047948241, 38049174333, 38049685256, 38049481161, 38048562193, 38046928491, 38044580186,
  38041517401, 38037740249, 38033248834, 38028043252, 38022123588, 38015489915, 38008142297, 38000080785, 37991305420, 37981816228,
  37971613225, 37960696410, 37949065772, 37936721286, 37923662908, 37909890581, 37895404231, 37880203765, 37864289076, 37847660035,
  37830316498, 37812258298, 37793485249, 37773997145, 37753793756, 37732874830, 37711240092, 37688889242, 37665821954, 37642037876,
  37617536629, 37592317804, 37566380963, 37539725639, 37512351331, 37484257506, 37455443594, 37425908989, 37395653046, 37364675080,
  37332974365, 37300550130, 37267401557, 37233527781, 37198927885, 37163600898, 37127545792, 37090761478, 37053246801, 37015000540,
  36976021398, 36936308001, 36895858890, 36854672513, 36812747219, 36770081248, 36726672717, 36682519610, 36637619757, 36591970814,
  36545570227, 36498420118, 36450522655, 36401879886, 36352493698, 36302366023, 36251498757, 36199894479, 36147554407, 36094480368,
  36040674151, 35986137509, 35930872155, 35874879768, 35818161987, 35760720415, 35702556572, 35643671985, 35584068145, 35523746505,
  35462708479, 35400955444, 35338488690, 35275309519, 35211419193, 35146818937, 35081509936, 35015493287, 34948770098, 34881341438,
  34813208337, 34744371785, 34674832733, 34604592091, 34533650730, 34462009426, 34389668969, 34316630108, 34242893550, 34168459961,
  34093329965, 34017504819, 33940986296, 33863774760, 33785870647, 33707274234, 33627985753, 33548005509, 33467333643, 33385970250,
  33303916110, 33221171219, 33137735525, 33053608928, 32968791280, 32883282383, 32797081989, 32710189932, 32622605861, 32534329372,
  32445360010, 32355697402, 32265340982, 32174290128, 32082544306, 31990102778, 31896965190, 31803130830, 31708598775, 31613368039,
  31517437574, 31420806264, 31323473090, 31225436801, 31126696078, 31027249530, 30927095694, 30826233204, 30724660443, 30622375717,
  30519377249, 30415663445, 30311232497, 30206082109, 30100210315, 29993614960, 29886293620, 29778244088, 29669463713, 29559950135,
  29449700441, 29338711902, 29226981591, 29114506441, 29001283288, 28887308804, 28772579492, 28657091736, 28540841765, 28423825651,
  28306039311, 28187478447, 28068138761, 27948015564, 27827103958, 27705398825, 27582894810, 27459586306, 27335467444, 27210532064,
  27084773704, 26958185573, 26830760613, 26702491267, 26573369562, 26443387070, 26312534862, 26180803457, 26048182767, 25914662024,
  25780229729, 25644873466, 25508579827, 25371334262, 25233120875, 25093922179, 24953718733, 24812488692, 24670207147, 24526844400,
  24383006005, 24238699884, 24093912658, 23948625342, 23802845879, 23656571387, 23509892562, 23362635103, 23214879297, 23066622131,
  22917860553, 22768591467, 22618811736, 22468518177, 22317707565, 22166370724, 22014510242, 21862122750, 21709204832, 21555753020,
  21401763794, 21247227393, 21092146389, 20936517100, 20780335802, 20623598685, 20466295428, 20308428590, 20149994207, 19990988223,
  19831406531, 19671244954, 19510499250, 19349165102, 19187231196, 19024700006, 18861566993, 18697827538, 18533476941, 18368510421,
  18203010884, 18037046708, 17870436555, 17703190037, 17535286875, 17366721568, 17197503904, 17027612795, 16857042448, 16685881979,
  16514030196, 16341480918, 16168227869, 15994264611, 15819584589, 15644181125, 15468064517, 15291210603, 15113612261, 14935262175,
  14756170899, 14576312754, 14395679950, 14214283195, 14032095551, 13849166210, 13665448314, 13480913608, 13295553086, 13109357470,
  12922317264, 12734443578, 12545705501, 12356092751, 12165594788, 11974200731, 11781921892, 11588724256, 11394595968, 11199524839,
  11003532611, 10806590134, 10608632025, 10409698832, 10209764083, 10008790663, 9806804431, 9603745227, 9399648475, 9194439780,
  8988140342, 8780721370, 8572162042, 8362446447, 8151550312, 7939448160, 7726121093, 7511545477, 7295696813, 7078551376,
  6860076855, 6640269214, 6419073122, 6196456750, 5972386539, 5746826756, 5519739207, 5291084111, 5060817913, 4828895188,
  4595266597, 4359890694, 4122695615, 3883619561, 3642595505, 3399549924, 3154402129, 2907063694, 2657436059, 2405413662,
  2150865410, 1893650337, 1633606341, 1370543836, 1104240301, 834424076, 560763382, 282837754, 0]

private def eVec130 : List Nat :=
[0, 6614271, 13214673, 19801075, 26373345, 32931350, 39474961, 46004047, 52518479, 59018128,
  65502865, 71972563, 78427095, 84866334, 91290156, 97698434, 104091044, 110467862, 116828766, 123173632,
  129502339, 135814765, 142110790, 148390294, 154653157, 160899261, 167128488, 173340719, 179535840, 185713733,
  191874284, 198017377, 204142898, 210250734, 216340773, 222412901, 228467009, 234502984, 240520718, 246520100,
  252501023, 258463377, 264407056, 270331953, 276237961, 282124977, 287992895, 293841610, 299671021, 305481025,
  311271518, 317042402, 322793574, 328524936, 334236388, 339927831, 345599169, 351250304, 356881140, 362491582,
  368081533, 373650902, 379199593, 384727514, 390234573, 395720679, 401185742, 406629670, 412052376, 417453770,
  422833765, 428192273, 433529209, 438844486, 444138020, 449409727, 454659522, 459887324, 465093050, 470276618,
  475437949, 480576962, 485693577, 490787717, 495859304, 500908260, 505934509, 510937976, 515918585, 520876263,
  525810936, 530722531, 535610975, 540476199, 545318130, 550136700, 554931838, 559703477, 564451549, 569175986,
  573876723, 578553693, 583206832, 587836075, 592441359, 597022622, 601579800, 606112834, 610621661, 615106222,
  619566458, 624002311, 628413722, 632800634, 637162991, 641500738, 645813818, 650102179, 654365765, 658604525,
  662818406, 667007356, 671171325, 675310263, 679424120, 683512847, 687576396, 691614720, 695627772, 699615506,
  703577878, 707514841, 711426353, 715312370, 719172849, 723007748, 726817027, 730600645, 734358562, 738090738,
  741797137, 745477719, 749132448, 752761288, 756364203, 759941159, 763492120, 767017055, 770515930, 773988713,
  777435373, 780855880, 784250204, 787618316, 790960187, 794275790, 797565099, 800828086, 804064727, 807274996,
  810458871, 813616327, 816747343, 819851896, 822929965, 825981531, 829006573, 832005072, 834977011, 837922372,
  840841138, 843733294, 846598823, 849437712, 852249946, 855035513, 857794399, 860526594, 863232085, 865910864,
  868562919, 871188243, 873786826, 876358662, 878903743, 881422064, 883913618, 886378402, 888816410, 891227640,
  893612088, 895969754, 898300634, 900604728, 902882037, 905132561, 907356301, 909553258, 911723437, 913866838,
  915983468, 918073329, 920136427, 922172768, 924182359, 926165205, 928121315, 930050698, 931953361, 933829314,
  935678568, 937501133, 939297021, 941066243, 942808811, 944524740, 946214042, 947876732, 949512825, 951122336,
  952705281, 954261677, 955791541, 957294890, 958771743, 960222119, 961646037, 963043516, 964414578, 965759243,
  967077533, 968369469, 969635075, 970874374, 972087388, 973274143, 974434663, 975568973, 976677098, 977759065,
  978814901, 979844632, 980848287, 981825892, 982777478, 983703072, 984602705, 985476406, 986324206, 987146135,
  987942225, 988712509, 989457017, 990175783, 990868840, 991536221, 992177960, 992794093, 993384652, 993949675,
  994489196, 995003251, 995491878, 995955114, 996392998, 996805570, 997192871, 997554942, 997891826, 998203565,
  998490204, 998751788, 998988362, 999199973, 999386668, 999548494, 999685502, 999797739, 999885256, 999948104,
  999986335, 1000000000, 999989152, 999953846, 999894134, 999810072, 999701714, 999569118, 999412338, 999231433,
  999026460, 998797477, 998544542, 998267716, 997967056, 997642625, 997294482, 996922688, 996527306, 996108396,
  995666022, 995200247, 994711134, 994198746, 993663148, 993104404, 992522580, 991917740, 991289951, 990639278,
  989965787, 989269545, 988550620, 987809079, 987044988, 986258417, 985449433, 984618105, 983764502, 982888692,
  981990745, 981070731, 980128719, 979164779, 978178982, 977171398, 976142097, 975091151, 974018631, 972924607,
  971809151, 970672335, 969514231, 968334911, 967134446, 965912908, 964670371, 963406907, 962122588, 960817487,
  959491677, 958145230, 956778221, 955390722, 953982806, 952554547, 951106018, 949637293, 948148445, 946639548,
  945110675, 943561901, 941993299, 940404943, 938796906, 937169264, 935522089, 933855455, 932169437, 930464109,
  928739544, 926995816, 925233001, 923451170, 921650399, 919830762, 917992332, 916135183, 914259390, 912365026,
  910452165, 908520880, 906571246, 904603337, 902617225, 900612985, 898590690, 896550414, 894492230, 892416211,
  890322431, 888210963, 886081880, 883935256, 881771162, 879589673, 877390861, 875174798, 872941558, 870691213,
  868423835, 866139556, 863838505, 861520811, 859186603, 856836007, 854469150, 852086156, 849687150, 847272255,
  844841593, 842395285, 839933452, 837456214, 834963688, 832455992, 829933243, 827395557, 824843049, 822275832,
  819694020, 817097726, 814487059, 811862132, 809223054, 806569933, 803902878, 801221995, 798527392, 795819174,
  793097445, 790362309, 787613870, 784852229, 782077489, 779289751, 776489113, 773675676, 770849537, 768010795,
  765159547, 762295888, 759419915, 756531721, 753631401, 750719048, 747794755, 744858614, 741910715, 738951150,
  735980007, 732997376, 730003346, 726998003, 723981436, 720953730, 717914971, 714865244, 711804633, 708733223,
  705651096, 702558335, 699455021, 696341235, 693217059, 690082572, 686937854, 683782982, 680618036, 677443093,
  674258229, 671063521, 667859045, 664644876, 661421088, 658187755, 654944951, 651692749, 648431221, 645160438,
  641880473, 638591395, 635293274, 631986181, 628670184, 625345351, 622011751, 618669451, 615318518, 611959019,
  608591019, 605214584, 601829778, 598436666, 595035312, 591625779, 588208130, 584782429, 581348735, 577907112,
  574457619, 571000319, 567535269, 564062531, 560582164, 557094225, 553598774, 550095868, 546585564, 543067920,
  539542991, 536010835, 532471505, 528925059, 525371549, 521811032, 518243560, 514669187, 511087966, 507499950,
  503905191, 500303742, 496695652, 493080975, 489459759, 485832056, 482197915, 478557386, 474910519, 471257362,
  467604205, 463951048, 460297891, 456644734, 452991577, 449338420, 445685263, 442032106, 438378949, 434725792,
  431072635, 427419478, 423766321, 420113164, 416460007, 412806850, 409153693, 405500536, 401847379, 398194222,
  394541064, 390887906, 387234748, 383581590, 379928432, 376275274, 372622116, 368968958, 365315800, 361662642,
  358009484, 354356326, 350703168, 347050010, 343396852, 339743694, 336090536, 332437378, 328784220, 325131062,
  321477904, 317824746, 314171588, 310518430, 306865272, 303212114, 299558956, 295905798, 292252640, 288599482,
  284946324, 281293166, 277640008, 273986850, 270333692, 266680534, 263027376, 259374218, 255721060, 252067902,
  248414744, 244761586, 241108428, 237455270, 233802112, 230148954, 226495796, 222842638, 219189480, 215536322,
  211883164, 208230006, 204576848, 200923690, 197270532, 193617374, 189964216, 186311058, 182657900, 179004742,
  175351584, 171698426, 168045268, 164392110, 160738952, 157085794, 153432636, 149779478, 146126320, 142473162,
  138820004, 135166846, 131513688, 127860530, 124207372, 120554214, 116901056, 113247898, 109594740, 105941582,
  102288424, 98635266, 94982108, 91328950, 87675792, 84022634, 80369476, 76716318, 73063160, 69410002,
  65756844, 62103686, 58450528, 54797370, 51144212, 47491054, 43837896, 40184738, 36531580, 32878422,
  29225264, 25572106, 21918948, 18265790, 14612632, 10959474, 7306316, 3653158, 0]

private def u130 : List Nat :=
[0, 233640388, 466561303, 698762746, 930244718, 1161007220, 1391050253, 1620373817, 1848977913, 2076862540,
  2304027699, 2530473391, 2756199613, 2981206366, 3205493650, 3429061463, 3651909805, 3874038675, 4095448071, 4316137992,
  4536108436, 4755359401, 4973890886, 5191702890, 5408795408, 5625168439, 5840821981, 6055756031, 6269970586, 6483465644,
  6696241202, 6908297257, 7119633806, 7330250846, 7540148374, 7749326386, 7957784879, 8165523850, 8372543296, 8578843213,
  8784423598, 8989284448, 9193425760, 9396847530, 9599549755, 9801532432, 10002795559, 10203339131, 10403163146, 10602267602,
  10800652495, 10998317823, 11195263584, 11391489776, 11586996396, 11781783442, 11975850913, 12169198807, 12361827122, 12553735859,
  12744925014, 12935394587, 13125144578, 13314174987, 13502485813, 13690077057, 13876948719, 14063100800, 14248533300, 14433246221,
  14617239565, 14800513332, 14983067526, 15164902148, 15346017200, 15526412686, 15706088609, 15885044972, 16063281779, 16240799033,
  16417596739, 16593674902, 16769033526, 16943672616, 17117592178, 17290792218, 17463272740, 17635033750, 17806075256, 17976397263,
  18145999779, 18314882810, 18483046364, 18650490447, 18817215067, 18983220232, 19148505949, 19313072227, 19476919073, 19640046495,
  19802454502, 19964143101, 20125112300, 20285362107, 20444892531, 20603703579, 20761795260, 20919167581, 21075820549, 21231754172,
  21386968458, 21541463413, 21695239043, 21848295355, 22000632355, 22152250048, 22303148440, 22453327533, 22602787332, 22751527840,
  22899549060, 23046850994, 23193433642, 23339297004, 23484441079, 23628865865, 23772571359, 23915557556, 24057824451, 24199372036,
  24340200303, 24480309242, 24619698840, 24758369085, 24896319960, 25033551449, 25170063535, 25305856199, 25440929422, 25575283184,
  25708917463, 25841832238, 25974027488, 26105503190, 26236259321, 26366295860, 26495612783, 26624210069, 26752087695, 26879245639,
  27005683880, 27131402397, 27256401169, 27380680177, 27504239400, 27627078820, 27749198419, 27870598181, 27991278089, 28111238128,
  28230478284, 28348998545, 28466798898, 28583879333, 28700239840, 28815880411, 28930801039, 29045001718, 29158482444, 29271243214,
  29383284026, 29494604880, 29605205777, 29715086719, 29824247711, 29932688758, 30040409868, 30147411048, 30253692309, 30359253662,
  30464095121, 30568216701, 30671618417, 30774300288, 30876262332, 30977504570, 31078027024, 31177829717, 31276912674, 31375275920,
  31472919483, 31569843390, 31666047672, 31761532358, 31856297481, 31950343073, 32043669167, 32136275798, 32228163002, 32319330814,
  32409779271, 32499508411, 32588518272, 32676808892, 32764380311, 32851232568, 32937365702, 33022779754, 33107474763, 33191450769,
  33274707812, 33357245931, 33439065166, 33520165556, 33600547139, 33680209953, 33759154035, 33837379422, 33914886148, 33991674248,
  34067743755, 34143094700, 34217727113, 34291641022, 34364836454, 34437313434, 34509071984, 34580112124, 34650433872, 34720037243,
  34788922249, 34857088899, 34924537199, 34991267152, 35057278756, 35122572007, 35187146896, 35251003410, 35314141531, 35376561236,
  35438262497, 35499245281, 35559509550, 35619055258, 35677882355, 35735990783, 35793380477, 35850051365, 35906003367, 35961236394,
  36015750350, 36069545128, 36122620612, 36174976676, 36226613183, 36277529984, 36327726917, 36377203808, 36425960469, 36473996695,
  36521312266, 36567906943, 36613780507, 36658932755, 36703363503, 36747072582, 36790059840, 36832325140, 36873868366, 36914689413,
  36954788190, 36994164621, 37032818644, 37070750210, 37107959284, 37144445844, 37180209880, 37215251394, 37249570399, 37283166921,
  37316040995, 37348192669, 37379621999, 37410329051, 37440313901, 37469576635, 37498117346, 37525936136, 37553033115, 37579408400,
  37605062116, 37629994395, 37654205376, 37677695202, 37700464025, 37722512000, 37743839289, 37764446056, 37784332472, 37803498712,
  37821944953, 37839671377, 37856678173, 37872965544, 37888533692, 37903382823, 37917513142, 37930924855, 37943618168, 37955593288,
  37966850419, 37977389771, 37987211552, 37996315968, 38004703222, 38012373515, 38019327045, 38025564007, 38031084592, 38035888987,
  38039977375, 38043349934, 38046006838, 38047948255, 38049174347, 38049685270, 38049481175, 38048562207, 38046928505, 38044580200,
  38041517415, 38037740263, 38033248848, 38028043266, 38022123602, 38015489929, 38008142311, 38000080799, 37991305434, 37981816242,
  37971613239, 37960696424, 37949065786, 37936721300, 37923662922, 37909890595, 37895404245, 37880203779, 37864289090, 37847660049,
  37830316512, 37812258312, 37793485263, 37773997159, 37753793770, 37732874844, 37711240106, 37688889256, 37665821968, 37642037890,
  37617536643, 37592317817, 37566380976, 37539725652, 37512351344, 37484257519, 37455443607, 37425909002, 37395653059, 37364675093,
  37332974378, 37300550143, 37267401570, 37233527794, 37198927898, 37163600911, 37127545805, 37090761491, 37053246814, 37015000553,
  36976021411, 36936308014, 36895858903, 36854672526, 36812747232, 36770081261, 36726672730, 36682519623, 36637619770, 36591970827,
  36545570240, 36498420131, 36450522668, 36401879899, 36352493711, 36302366035, 36251498769, 36199894491, 36147554419, 36094480380,
  36040674163, 35986137521, 35930872167, 35874879780, 35818161999, 35760720427, 35702556584, 35643671997, 35584068157, 35523746517,
  35462708491, 35400955456, 35338488702, 35275309531, 35211419205, 35146818949, 35081509948, 35015493299, 34948770110, 34881341450,
  34813208349, 34744371797, 34674832745, 34604592102, 34533650741, 34462009437, 34389668980, 34316630119, 34242893561, 34168459972,
  34093329976, 34017504830, 33940986307, 33863774771, 33785870658, 33707274245, 33627985764, 33548005520, 33467333654, 33385970261,
  33303916121, 33221171230, 33137735536, 33053608939, 32968791291, 32883282394, 32797082000, 32710189943, 32622605871, 32534329382,
  32445360020, 32355697412, 32265340992, 32174290138, 32082544316, 31990102788, 31896965200, 31803130840, 31708598785, 31613368049,
  31517437584, 31420806274, 31323473100, 31225436811, 31126696088, 31027249540, 30927095704, 30826233214, 30724660453, 30622375727,
  30519377258, 30415663454, 30311232506, 30206082118, 30100210324, 29993614969, 29886293629, 29778244097, 29669463722, 29559950144,
  29449700450, 29338711911, 29226981600, 29114506450, 29001283297, 28887308813, 28772579501, 28657091745, 28540841774, 28423825660,
  28306039320, 28187478455, 28068138769, 27948015572, 27827103966, 27705398833, 27582894818, 27459586314, 27335467452, 27210532072,
  27084773712, 26958185581, 26830760621, 26702491275, 26573369570, 26443387078, 26312534870, 26180803465, 26048182775, 25914662032,
  25780229737, 25644873474, 25508579834, 25371334269, 25233120882, 25093922186, 24953718740, 24812488699, 24670207154, 24526844407,
  24383006012, 24238699891, 24093912665, 23948625349, 23802845886, 23656571394, 23509892569, 23362635110, 23214879304, 23066622138,
  22917860560, 22768591473, 22618811742, 22468518183, 22317707571, 22166370730, 22014510248, 21862122756, 21709204838, 21555753026,
  21401763800, 21247227399, 21092146395, 20936517106, 20780335808, 20623598691, 20466295434, 20308428596, 20149994213, 19990988229,
  19831406537, 19671244959, 19510499255, 19349165107, 19187231201, 19024700011, 18861566998, 18697827543, 18533476946, 18368510426,
  18203010889, 18037046713, 17870436560, 17703190042, 17535286880, 17366721573, 17197503909, 17027612800, 16857042453, 16685881984,
  16514030200, 16341480922, 16168227873, 15994264615, 15819584593, 15644181129, 15468064521, 15291210607, 15113612265, 14935262179,
  14756170903, 14576312758, 14395679954, 14214283199, 14032095555, 13849166214, 13665448318, 13480913612, 13295553090, 13109357474,
  12922317267, 12734443581, 12545705504, 12356092754, 12165594791, 11974200734, 11781921895, 11588724259, 11394595971, 11199524842,
  11003532614, 10806590137, 10608632028, 10409698835, 10209764086, 10008790666, 9806804434, 9603745230, 9399648478, 9194439782,
  8988140344, 8780721372, 8572162044, 8362446449, 8151550314, 7939448162, 7726121095, 7511545479, 7295696815, 7078551378,
  6860076857, 6640269216, 6419073124, 6196456752, 5972386541, 5746826758, 5519739209, 5291084113, 5060817915, 4828895189,
  4595266598, 4359890695, 4122695616, 3883619562, 3642595506, 3399549925, 3154402130, 2907063695, 2657436060, 2405413663,
  2150865411, 1893650338, 1633606342, 1370543837, 1104240302, 834424077, 560763383, 282837755, 0]

private def c170_out : List Nat :=
[0, 197598472, 394590987, 590977477, 786757873, 981932108, 1176500116, 1370461831, 1563817189, 1756566126,
  1948708579, 2140244487, 2331173788, 2521496423, 2711212334, 2900321462, 3088823751, 3276719145, 3464007589, 3650689030,
  3836763415, 4022230693, 4207090813, 4391343726, 4574989384, 4758027740, 4940458748, 5122282363, 5303498541, 5484107240,
  5664108418, 5843502035, 6022288051, 6200466429, 6378037131, 6555000122, 6731355366, 6907102830, 7082242481, 7256774288,
  7430698220, 7604014248, 7776722343, 7948822478, 8120314627, 8291198765, 8461474867, 8631142911, 8800202874, 8968654735,
  9136498474, 9303734071, 9470361509, 9636380769, 9801791836, 9966594693, 10130789327, 10294375723, 10457353869, 10619723752,
  10781485361, 10942638686, 11103183717, 11263120446, 11422448863, 11581168962, 11739280735, 11896784177, 12053679281, 12209966042,
  12365644456, 12520714519, 12675176226, 12829029575, 12982274562, 13134911185, 13286939442, 13438359330, 13589170848, 13739373994,
  13888968766, 14037955163, 14186333184, 14334102827, 14481264090, 14627816972, 14773761471, 14919097585, 15063825312, 15207944650,
  15351455595, 15494358144, 15636652293, 15778338037, 15919415372, 16059884292, 16199744790, 16338996859, 16477640491, 16615675676,
  16753102405, 16889920666, 17026130447, 17161731734, 17296724512, 17431108764, 17564884473, 17698051619, 17830610181, 17962560136,
  18093901459, 18224634123, 18354758099, 18484273356, 18613179860, 18741477576, 18869166465, 18996246487, 19122717597, 19248579749,
  19373832893, 19498476976, 19622511942, 19745937731, 19868754280, 19990961521, 20112559383, 20233547790, 20353926662, 20473695914,
  20592855457, 20711405196, 20829345031, 20946674856, 21063394560, 21179504024, 21295003123, 21409891725, 21524169691, 21637836874,
  21750893117, 21863338254, 21975172130, 22086394598, 22197005523, 22307004782, 22416392261, 22525167856, 22633331469, 22740883013,
  22847822407, 22954149579, 23059864465, 23164967008, 23269457160, 23373334879, 23476600131, 23579252888, 23681293131, 23782720846,
  23883536025, 23983738669, 24083328784, 24182306381, 24280671478, 24378424099, 24475564273, 24572092038, 24668007435, 24763310510,
  24858001316, 24952079910, 25045546353, 25138400712, 25230643058, 25322273466, 25413292016, 25503698791, 25593493878, 25682677370,
  25771249361, 25859209950, 25946559240, 26033297336, 26119424348, 26204940388, 26289845570, 26374140012, 26457823836, 26540897165,
  26623360125, 26705212843, 26786455448, 26867088072, 26947110848, 27026523912, 27105327400, 27183521451, 27261106204, 27338081799,
  27414448378, 27490206084, 27565355060, 27639895450, 27713827399, 27787151051, 27859866551, 27931974044, 28003473674, 28074365587,
  28144649926, 28214326836, 28283396459, 28351858939, 28419714416, 28486963031, 28553604924, 28619640232, 28685069091, 28749891637,
  28814108002, 28877718317, 28940722714, 29003121328, 29064914292, 29126101736, 29186683786, 29246660564, 29306032191, 29364798783,
  29422960452, 29480517309, 29537469461, 29593817011, 29649560056, 29704698689, 29759232999, 29813163068, 29866488975, 29919210791,
  29971328584, 30022842415, 30073752339, 30124058405, 30173760655, 30222859127, 30271353849, 30319244846, 30366532136, 30413215730,
  30459295629, 30504771828, 30549644312, 30593913060, 30637578041, 30680639216, 30723096535, 30764949940, 30806199363, 30846844727,
  30886885943, 30926322913, 30965155528, 31003383668, 31041007201, 31078025984, 31114439861, 31150248663, 31185452209, 31220050303,
  31254042738, 31287429291, 31320209725, 31352383788, 31383951212, 31414911713, 31445264991, 31475010729, 31504148591, 31532678224,
  31560599256, 31587911295, 31614613929, 31640706725, 31666189229, 31691060963, 31715321427, 31738970096, 31762006419, 31784429818,
  31806239687, 31827435392, 31848016268, 31867981619, 31887330715, 31906062791, 31924177044, 31941672632, 31958548672, 31974804237,
  31990438353, 32005449995, 32019838084, 32033601484, 32046738995, 32059249348, 32071131198, 32082383117, 32093003580, 32102990955,
  32112343477, 32121062599, 32129149756, 32136606726, 32143435437, 32149637249, 32155213506, 32160165506, 32164494554, 32168201937,
  32171288923, 32173756762, 32175606659, 32176839826, 32177457457, 32177460727, 32176850792, 32175628763, 32173795706, 32171352721,
  32168300945, 32164641385, 32160375004, 32155502855, 32150025945, 32143945290, 32137262027, 32129977077, 32122091312, 32113605615,
  32104520907, 32094838032, 32084557814, 32073681058, 32062208550, 32050141056, 32037479353, 32024224198, 32010376299, 31995936343,
  31980905028, 31965283034, 31949071081, 31932269808, 31914879738, 31896901437, 31878335452, 31859182859, 31839443702, 31819118499,
  31798207746, 31776711918, 31754631469, 31731966832, 31708718418, 31684886618, 31660471766, 31635474209, 31609894273, 31583732261,
  31556988454, 31529663110, 31501756430, 31473268627, 31444199892, 31414550393, 31384320274, 31353509618, 31322118522, 31290147059,
  31257595279, 31224463206, 31190750840, 31156458155, 31121585102, 31086131563, 31050097437, 31013482596, 30976286887, 30938510128,
  30900152112, 30861213119, 30821693831, 30781593859, 30740912872, 30699650422, 30657806032, 30615379284, 30572369640, 30528776529,
  30484599910, 30439839145, 30394493564, 30348562464, 30302045108, 30254940725, 30207248509, 30158967720, 30110097479, 30060636872,
  30010584945, 29959940813, 29908703445, 29856871769, 29804444785, 29751421337, 29697800568, 29643581348, 29588762389, 29533342357,
  29477319872, 29420693504, 29363461899, 29305623528, 29247176810, 29188120112, 29128451747, 29068170103, 29007273378, 28945759711,
  28883627179, 28820874000, 28757498230, 28693497551, 28628869898, 28563613061, 28497724627, 28431202347, 28364043632, 28296246116,
  28227807010, 28158723665, 28088993279, 28018612943, 27947579671, 27875890353, 27803541746, 27730530516, 27656853208, 27582506243,
  27507485924, 27431788385, 27355409759, 27278345875, 27200592400, 27122144829, 27042998471, 26963148440, 26882589642, 26801316757,
  26719324229, 26636606243, 26553156774, 26468969409, 26384037409, 26298353678, 26211910728, 26124700640, 26036715020, 25947944940,
  25858380903, 25768012694, 25676829323, 25584818909, 25491968519, 25398263979, 25303689587, 25208227761, 25111858507, 25014557762,
  24916869216, 24818791129, 24720383340, 24621673095, 24522565972, 24423060169, 24323149598, 24222836683, 24122119565, 24020996363,
  23919465178, 23817519701, 23715162384, 23612391267, 23509204367, 23405599683, 23301570670, 23197110697, 23092226808, 22986926129,
  22881188048, 22775005708, 22668395655, 22561350998, 22453874275, 22345987177, 22237653928, 22128867384, 22019630037, 21909949314,
  21799813010, 21689218695, 21578163901, 21466646150, 21354662922, 21242216771, 21129305149, 21015920302, 20902059574, 20787725553,
  20672915550, 20557637486, 20441877978, 20325618040, 20208865610, 20091617805, 19973965317, 19855733843, 19737003667, 19617771773,
  19498035106, 19377790567, 19257035015, 19135765265, 19013978088, 18891664305, 18768826501, 18645461303, 18521565292, 18397134996,
  18272166892, 18146651215, 18020590533, 17893981161, 17766819370, 17639101348, 17510816768, 17381968186, 17252551634, 17122563051,
  16991998325, 16860853276, 16729123657, 16596805147, 16463886426, 16330369964, 16196251217, 16061525561, 15926188291, 15790234620,
  15653747449, 15516795151, 15379196381, 15240960747, 15102067963, 14962512523, 14822304208, 14681421924, 14539859871, 14397707159,
  14254862589, 14111319973, 13967073028, 13822115309, 13676440253, 13530041174, 13382928363, 13235077648, 13086481900, 12937133794,
  12787043876, 12636186457, 12484553737, 12332156414, 12178967541, 12025036301, 11870315823, 11714777842, 11558413340, 11401213028,
  11243167398, 11084287547, 10924542550, 10763922114, 10602415683, 10440012362, 10276723448, 10112514911, 9947374879, 9781291147,
  9614285439, 9446328586, 9277355187, 9107405770, 8936453842, 8764462266, 8591456879, 8417377496, 8242259517, 8066028521,
  7888705680, 7710262175, 7530677151, 7349934667, 7168010415, 6984878882, 6800521132, 6614913490, 6428031413, 6239851131,
  6050340283, 5859494780, 5667259234, 5473601755, 5278488719, 5081884321, 4883750287, 4684046753, 4482730071, 4279754713,
  4075071227, 3868638042, 3660383153, 3450244603, 3238155186, 3024041174, 2807821643, 2589407891, 2368701031, 2145595112,
  1919958563, 1691649821, 1460506016, 1226336540, 988917439, 747974905, 503173577, 254085827, 0]

private def c171_out : List Nat :=
[0, 194597279, 388597200, 581999735, 774804855, 967012533, 1158622743, 1349635459, 1540050655, 1729868307,
  1919088391, 2107710883, 2295735762, 2483163005, 2669992592, 2856224503, 3041858718, 3226895219, 3411333987, 3595175006,
  3778418260, 3961063733, 4143111411, 4324561280, 4505413328, 4685667542, 4865323911, 5044382424, 5222843072, 5400705846,
  5577970738, 5754637741, 5930706849, 6106178056, 6281051358, 6455326751, 6629004232, 6802083798, 6974565448, 7146449181,
  7317734997, 7488422897, 7658512883, 7828004957, 7996899122, 8165195381, 8332893739, 8499994202, 8666496774, 8832401463,
  8997708275, 9162417218, 9326528300, 9490041531, 9652956920, 9815274477, 9976994213, 10138116139, 10298640267, 10458566609,
  10617895177, 10776625985, 10934759046, 11092294375, 11249231985, 11405571891, 11561314108, 11716458651, 11871005535, 12024954775,
  12178306388, 12331060388, 12483216792, 12634775615, 12785736873, 12936100582, 13085866758, 13235035416, 13383606571, 13531580238,
  13678956432, 13825735168, 13971916460, 14117500321, 14262486765, 14406875805, 14550667453, 14693861720, 14836458617, 14978458155,
  15119860342, 15260665188, 15400872699, 15540482883, 15679495745, 15817911289, 15955729519, 16092950437, 16229574043, 16365600337,
  16501029317, 16635860979, 16770095317, 16903732324, 17036771992, 17169214310, 17301059264, 17432306840, 17562957021, 17693009788,
  17822465119, 17951322990, 18079583374, 18207246241, 18334311560, 18460779294, 18586649406, 18711921854, 18836596593, 18960673574,
  19084152745, 19207034050, 19329317429, 19451002818, 19572090148, 19692579346, 19812470333, 19931763027, 20050457340, 20168553177,
  20286050439, 20402949020, 20519248808, 20634949684, 20750051522, 20864554188, 20978457540, 21091761427, 21204465689, 21316570175,
  21428074743, 21538979260, 21649283603, 21758987662, 21868091334, 21976594524, 22084497146, 22191799122, 22298500380, 22404600856,
  22510100494, 22614999245, 22719297066, 22822993922, 22926089784, 23028584630, 23130478445, 23231771218, 23332462946, 23432553632,
  23532043284, 23630931916, 23729219547, 23826906202, 23923991911, 24020476711, 24116360643, 24211643753, 24306326091, 24400407713,
  24493888678, 24586769051, 24679048899, 24770728293, 24861807309, 24952286027, 25042164530, 25131442904, 25220121238, 25308199626,
  25395678164, 25482556951, 25568836090, 25654515685, 25739595843, 25824076673, 25907958291, 25991240810, 26073924346, 26156009018,
  26237494945, 26318382249, 26398671054, 26478361484, 26557453665, 26635947724, 26713843790, 26791141991, 26867842457, 26943945318,
  27019450705, 27094358750, 27168669584, 27242383338, 27315500144, 27388020133, 27459943436, 27531270184, 27602000506, 27672134532,
  27741672390, 27810614207, 27878960110, 27946710224, 28013864673, 28080423578, 28146387060, 28211755238, 28276528228, 28340706145,
  28404289104, 28467277223, 28529670617, 28591469400, 28652673680, 28713283562, 28773299149, 28832720539, 28891547826, 28949781103,
  29007420459, 29064465979, 29120917741, 29176775821, 29232040287, 29286711204, 29340788631, 29394272622, 29447163225, 29499460481,
  29551164427, 29602275092, 29652792500, 29702716668, 29752047606, 29800785320, 29848929807, 29896481058, 29943439056, 29989803775,
  30035575182, 30080753235, 30125337884, 30169329069, 30212726722, 30255530764, 30297741108, 30339357656, 30380380301, 30420808924,
  30460643396, 30499883578, 30538529319, 30576580455, 30614036810, 30650898197, 30687164414, 30722835247, 30757910469, 30792389837,
  30826273095, 30859559972, 30892250180, 30924343417, 30955839364, 30986737684, 31017038024, 31046740011, 31075843255, 31104347345,
  31132251851, 31159556322, 31186260286, 31212363248, 31237864689, 31262764067, 31287060814, 31310754335, 31333844008, 31356329182,
  31378209176, 31399483277, 31420150740, 31440210784, 31459662592, 31478505307, 31496738032, 31514359826, 31531369700, 31547766618,
  31563549488, 31578717162, 31593268429, 31607202010, 31620516550, 31633210611, 31645282661, 31656731061, 31667554041, 31677753000,
  31687329320, 31696284365, 31704619839, 31712337597, 31719438930, 31725925112, 31731797372, 31737056949, 31741705061, 31745742909,
  31749171677, 31751992503, 31754206535, 31755814900, 31756818710, 31757219056, 31757016986, 31756213503, 31754809645, 31752806485,
  31750204971, 31747006003, 31743210574, 31738819630, 31733834128, 31728255144, 31722083540, 31715320131, 31707965741, 31700021234,
  31691487396, 31682364995, 31672654780, 31662357482, 31651473811, 31640004490, 31627950221, 31615311658, 31602089434, 31588284196,
  31573896569, 31558927221, 31543376739, 31527245595, 31510534305, 31493243364, 31475373795, 31456925597, 31437899237, 31418295161,
  31398113797, 31377355550, 31356020806, 31334109929, 31311623262, 31288561093, 31264923723, 31240711431, 31215924475, 31190563092,
  31164627496, 31138117842, 31111034301, 31083377019, 31055146122, 31026341711, 30996963827, 30967012525, 30936487837, 30905389771,
  30873718310, 30841473415, 30808655020, 30775263035, 30741297304, 30706757687, 30671644018, 30635956105, 30599693730, 30562856647,
  30525445097, 30487459719, 30448900089, 30409765841, 30370056491, 30329771528, 30288910500, 30247472835, 30205457929, 30162865704,
  30119695490, 30075946585, 30031618255, 29986709731, 29941220211, 29895148859, 29848494903, 29801257435, 29753435511, 29705028149,
  29656034434, 29606453307, 29556283669, 29505524491, 29454174591, 29402233082, 29349698808, 29296570456, 29242846666, 29188526032,
  29133607101, 29078088494, 29021968658, 28965245989, 28907918832, 28849985477, 28791444289, 28732293446, 28672531065, 28612155204,
  28551164059, 28489555665, 28427327688, 28364478043, 28301004503, 28236904637, 28172176179, 28106816524, 28040823289, 27974193671,
  27906925006, 27839014478, 27770459165, 27701256069, 27631402067, 27560893906, 27489728240, 27417901604, 27345410412, 27272250957,
  27198419367, 27123911767, 27048723982, 26972851674, 26896290334, 26819035270, 26741081593, 26662424211, 26583057805, 26502976822,
  26422175451, 26340647674, 26258387085, 26175386953, 26091640195, 26007139338, 25921876478, 25835843240, 25749030719, 25661429443,
  25573029225, 25483819111, 25393787258, 25302920777, 25211205545, 25118625921, 25025164394, 24930801054, 24835511946, 24739836769,
  24643773791, 24547321272, 24450539051, 24353454374, 24255972819, 24158092584, 24059807581, 23961120234, 23862028684, 23762531050,
  23662625433, 23562305524, 23461573775, 23360428226, 23258866894, 23156887778, 23054484333, 22951649928, 22848391607, 22744716496,
  22640603983, 22536047211, 22431062726, 22325643637, 22219792482, 22113530952, 22006823271, 21899662295, 21792050516, 21683995361,
  21575484625, 21466515878, 21357086652, 21247194469, 21136836809, 21026016226, 20914730172, 20802970893, 20690735733, 20578027280,
  20464842845, 20351190349, 20237056409, 20122422039, 20007295177, 19891672940, 19775646020, 19659040114, 19541935506, 19424329180,
  19306218081, 19187599110, 19068469126, 18948824944, 18828663335, 18707975120, 18586762884, 18465023254, 18342752811, 18219948083,
  18096605547, 17972715438, 17848280324, 17723296520, 17597760297, 17471667843, 17345008831, 17217785817, 17089994833, 16961631818,
  16832692660, 16703173179, 16573069128, 16442376186, 16311083033, 16179192139, 16046698960, 15913598872, 15779887170, 15645559067,
  15510697464, 15375370734, 15239397532, 15102787466, 14965520250, 14827590378, 14689007631, 14549750915, 14409814430, 14269287286,
  14128068284, 13986151236, 13843529859, 13700197708, 13556148220, 13411374709, 13265887466, 13119662319, 12972692139, 12824969601,
  12676505251, 12527273400, 12377266248, 12226494493, 12074931188, 11922625516, 11769530606, 11615618193, 11460879259, 11305304515,
  11148884453, 10991630170, 10833510741, 10674515873, 10514635010, 10353857257, 10192193911, 10029610942, 9866096478, 9701638314,
  9536258174, 9369926889, 9202579058, 9034255209, 8864928849, 8694562841, 8523183022, 8350729207, 8177236796, 8002631368,
  7826934095, 7650116158, 7472156702, 7293039786, 7112741102, 6931235137, 6748502955, 6564520881, 6379264372, 6192709658,
  6004824378, 5815604443, 5624994465, 5432962555, 5239475087, 5044496257, 4847987791, 4649909825, 4450218711, 4248868921,
  4045811003, 3841003386, 3634374065, 3425861083, 3215397234, 3002908790, 2788314827, 2571526643, 2352445351, 2130965000,
  1906954019, 1680270845, 1450752608, 1218208700, 982415167, 743098201, 499922441, 252460259, 0]

private def c172_m0 : List Nat :=
[0, 192777101, 384962103, 576554997, 767555776, 957964433, 1147780962, 1337005356, 1525637610, 1713677720,
  1901125682, 2087981492, 2274245147, 2459916645, 2644995985, 2829483166, 3013378187, 3196681050, 3379391755, 3561510304,
  3743036700, 3923970947, 4104313048, 4284063008, 4463220832, 4641786526, 4819760097, 4997141552, 5173930900, 5350128149,
  5525733309, 5700746390, 5875167402, 6048996357, 6222233267, 6394878145, 6566931004, 6738391859, 6909260723, 7079537613,
  7249222543, 7418315531, 7586816593, 7754725747, 7922043011, 8088768403, 8254901942, 8420443649, 8585393543, 8749751645,
  8913517975, 9076692556, 9239275409, 9401266557, 9562666023, 9723473830, 9883690001, 10043314560, 10202347532, 10360788940,
  10518638810, 10675897166, 10832564033, 10988639436, 11144123401, 11299015952, 11453317116, 11607026917, 11760145381, 11912672533,
  12064608398, 12215953002, 12366706369, 12516868524, 12666439491, 12815419294, 12963807957, 13111605503, 13258811956, 13405427337,
  13551451669, 13696884972, 13841727268, 13985978576, 14129638916, 14272708306, 14415186763, 14557074304, 14698370945, 14839076701,
  14979191585, 15118715609, 15257648785, 15395991123, 15533742631, 15670903317, 15807473186, 15943452242, 16078840487, 16213637922,
  16347844546, 16481460356, 16614485347, 16746919511, 16878762840, 17010015322, 17140676942, 17270747685, 17400227531, 17529116459,
  17657414445, 17785121461, 17912237476, 18038762458, 18164696369, 18290039169, 18414790814, 18538951256, 18662520444, 18785498323,
  18907884832, 19029679907, 19150883480, 19271495476, 19391515817, 19510944419, 19629781192, 19748026040, 19865678862, 19982739550,
  20099207989, 20215084057, 20330367624, 20445058552, 20559156695, 20672661897, 20785574010, 20897892897, 21009618427, 21120750479,
  21231288941, 21341233714, 21450584705, 21559341830, 21667505012, 21775074181, 21882049274, 21988430236, 22094217018, 22199409578,
  22304007881, 22408011899, 22511421608, 22614236993, 22716458044, 22818084755, 22919117128, 23019555171, 23119398895, 23218648319,
  23317303464, 23415364359, 23512831037, 23609703537, 23705981902, 23801666180, 23896756423, 23991252687, 24085155033, 24178463526,
  24271178233, 24363299227, 24454826582, 24545760378, 24636100697, 24725847624, 24815001247, 24903561658, 24991528951, 25078903224,
  25165684577, 25251873111, 25337468932, 25422472145, 25506882862, 25590701193, 25673927251, 25756561150, 25838603006, 25920052937,
  26000911061, 26081177498, 26160852369, 26239935796, 26318427902, 26396328811, 26473638647, 26550357534, 26626485597, 26702022961,
  26776969751, 26851326093, 26925092111, 26998267930, 27070853673, 27142849464, 27214255426, 27285071681, 27355298349, 27424935550,
  27493983403, 27562442025, 27630311532, 27697592038, 27764283654, 27830386491, 27895900657, 27960826258, 28025163401, 28088912195,
  28152072746, 28214645158, 28276629530, 28338025959, 28398834538, 28459055356, 28518688497, 28577734045, 28636192079, 28694062674,
  28751345900, 28808041821, 28864150497, 28919671982, 28974606325, 29028953571, 29082713757, 29135886915, 29188473071, 29240472245,
  29291884450, 29342709693, 29392947974, 29442599288, 29491663623, 29540140960, 29588031271, 29635334521, 29682050665, 29728179652,
  29773721421, 29818675903, 29863043019, 29906822681, 29950014791, 29992619241, 30034635914, 30076064680, 30116905402, 30157157931,
  30196822104, 30235897749, 30274384680, 30312282700, 30349591598, 30386311150, 30422441120, 30457981255, 30492931290, 30527290945,
  30561059923, 30594237913, 30626824586, 30658819598, 30690222586, 30721033170, 30751250950, 30780875508, 30809906406, 30838343185,
  30866185365, 30893432443, 30920083894, 30946139168, 30971597690, 30996458859, 31020722046, 31044386594, 31067451816, 31089916993,
  31111781375, 31133044177, 31153704576, 31173761711, 31193214681, 31212062541, 31230304301, 31247938920, 31264965306, 31281382308,
  31297188714, 31312383245, 31326964548, 31340931185, 31354281627, 31367014238, 31379127254, 31390622042, 31401499951, 31411762314,
  31421410444, 31430445996, 31438870773, 31446686018, 31453892957, 31460492774, 31466486659, 31471875785, 31476661307, 31480844363,
  31484426046, 31487407458, 31489789684, 31491573790, 31492760824, 31493351791, 31493347650, 31492749397, 31491558063, 31489774553,
  31487399727, 31484434536, 31480879885, 31476736690, 31472005987, 31466688597, 31460785296, 31454296870, 31447224142, 31439567861,
  31431328757, 31422507541, 31413104906, 31403121526, 31392558086, 31381415253, 31369693643, 31357393855, 31344516498, 31331062164,
  31317031485, 31302425013, 31287243186, 31271486486, 31255155376, 31238250842, 31220772851, 31202721839, 31184098220, 31164902388,
  31145134717, 31124795561, 31103885253, 31082404106, 31060352376, 31037730335, 31014538231, 30990776293, 30966444728, 30941543721,
  30916073398, 30890033902, 30863425351, 30836247842, 30808501449, 30780186185, 30751302079, 30721849136, 30691827337, 30661236640,
  30630076979, 30598348262, 30566050375, 30533183137, 30499746383, 30465739922, 30431163538, 30396016989, 30360300006, 30324012803,
  30287155992, 30249729126, 30211731816, 30173163558, 30134023819, 30094312126, 30054027886, 30013170475, 29971739792, 29929735147,
  29887155819, 29844001054, 29800270065, 29755962032, 29711076100, 29665611480, 29619567246, 29572942436, 29525736051, 29477947160,
  29429574687, 29380617517, 29331074605, 29280944754, 29230227060, 29178920353, 29127023304, 29074534540, 29021452642, 28967776143,
  28913503651, 28858633600, 28803164375, 28747094309, 28690421680, 28633144843, 28575261963, 28516771149, 28457670449, 28397958048,
  28337631973, 28276689881, 28215129679, 28152949133, 28090145804, 28026717419, 27962661368, 27897975262, 27832656293, 27766701793,
  27700108941, 27632874812, 27564996404, 27496470593, 27427294123, 27357463648, 27286975704, 27215826704, 27144012943, 27071530551,
  26998375655, 26924544083, 26850031503, 26774833411, 26698945123, 26622361757, 26545078230, 26467089234, 26388389227, 26308972412,
  26228832783, 26147963952, 26066359207, 25984011484, 25900913331, 25817056871, 25732433755, 25647035108, 25560851491, 25473872755,
  25386087987, 25297485390, 25208052128, 25117774137, 25026635843, 24934619813, 24841706229, 24747871251, 24653651908, 24559046496,
  24464053283, 24368670529, 24272958073, 24176943161, 24080531371, 23983720901, 23886505662, 23788888080, 23690866295, 23592438426,
  23493602574, 23394352430, 23294690446, 23194614662, 23094123095, 22993213744, 22891880064, 22790115424, 22687926868, 22585321522,
  22482278774, 22378791766, 22274877046, 22170527721, 22065746331, 21960554566, 21854916650, 21748825439, 21642283425, 21535298035,
  21427857064, 21319958082, 21211598621, 21102776203, 20993488308, 20883737490, 20773521201, 20662831687, 20551666292, 20440027604,
  20327912934, 20215330203, 20102266028, 19988701423, 19874644326, 19760091854, 19645134699, 19529598558, 19413563715, 19297027154,
  19179985819, 19062436613, 18944376394, 18825801977, 18706710133, 18587091683, 18466949211, 18346279346, 18225078668, 18103343705,
  17981070934, 17858250590, 17734885241, 17610971202, 17486504744, 17361482055, 17235892808, 17109739559, 16983018340, 16855725090,
  16727855697, 16599405981, 16470371695, 16340748518, 16210525130, 16079704000, 15948280585, 15816250262, 15683608325, 15550349987,
  15416558149, 15282301184, 15147397747, 15011857446, 14875659995, 14738799888, 14601286906, 14463099955, 14324233235, 14184775856,
  14044626619, 13903779336, 13762227724, 13619965338, 13476985615, 13333281869, 13188864391, 13043709009, 12897808594, 12751155821,
  12603761236, 12455599150, 12306661763, 12156959773, 12006466233, 11855230326, 11703205181, 11550362533, 11396693364, 11242188385,
  11086838088, 10930653570, 10773603906, 10615678802, 10456867704, 10297159716, 10136566135, 9975052931, 9812608232, 9649219833,
  9484909458, 9319647938, 9153369872, 8986115788, 8817859193, 8648562950, 8478252896, 8306868846, 8134446200, 7960910536,
  7786283028, 7610534856, 7433645165, 7255598014, 7076369095, 6895932895, 6714270478, 6531358169, 6347171425, 6161686476,
  5974870961, 5786720791, 5597180578, 5406218432, 5213800729, 5019891663, 4824452962, 4627444761, 4428823412, 4228543387,
  4026555234, 3822817381, 3617257825, 3409814608, 3200420524, 2989001845, 2775477647, 2559759228, 2341747701, 2121337115,
  1898395899, 1672782490, 1444334018, 1212859875, 978136107, 739888906, 497782911, 251390494, 0]

private def c172_out : List Nat :=
[0, 192769737, 384947395, 576532967, 767526445, 957927822, 1147737091, 1336954247, 1525579285, 1713612200,
  1901052988, 2087901646, 2274158171, 2459822562, 2644894816, 2829374934, 3013262915, 3196558760, 3379262470, 3561374047,
  3742893494, 3923820814, 4104156011, 4283899090, 4463050057, 4641608917, 4819575678, 4996950347, 5173732932, 5349923442,
  5525521886, 5700528275, 5874942620, 6048764932, 6221995224, 6394633508, 6566679798, 6738134107, 6908996451, 7079266845,
  7248945305, 7418031847, 7586526488, 7754429246, 7921740139, 8088459186, 8254586406, 8420121819, 8585065444, 8749417303,
  8913177417, 9076345807, 9238922495, 9400907504, 9562300857, 9723102577, 9883312688, 10042931213, 10201958177, 10360393604,
  10518237519, 10675489947, 10832150912, 10988220441, 11143698558, 11298585289, 11452880659, 11606584693, 11759697418, 11912218858,
  12064149039, 12215487985, 12366235722, 12516392274, 12665957666, 12814931922, 12963315065, 13111107119, 13258308107, 13404918052,
  13550936975, 13696364898, 13841201841, 13985447824, 14129102867, 14272166988, 14414640205, 14556522535, 14697813993, 14838514594,
  14978624351, 15118143277, 15257071384, 15395408681, 15533155177, 15670310879, 15806875793, 15942849923, 16078233271, 16213025838,
  16347227623, 16480838622, 16613858831, 16746288243, 16878126848, 17009374635, 17140031590, 17270097697, 17399572937, 17528457288,
  17656750726, 17784453223, 17911564749, 18038085271, 18164014751, 18289353150, 18414100423, 18538256523, 18661821399, 18784794995,
  18907177251, 19028968103, 19150167482, 19270775314, 19390791520, 19510216017, 19629048715, 19747289518, 19864938325, 19981995028,
  20098459511, 20214331653, 20329611324, 20444298386, 20558392693, 20671894089, 20784802426, 20897117566, 21008839380, 21119967746,
  21230502552, 21340443699, 21449791094, 21558544653, 21666704299, 21774269962, 21881241579, 21987619095, 22093402461, 22198591636,
  22303186584, 22407187276, 22510593690, 22613405810, 22715623626, 22817247133, 22918276332, 23018711230, 23118551840, 23217798179,
  23316450270, 23414508141, 23511971825, 23608841360, 23705116791, 23800798165, 23895885534, 23990378954, 24084278486, 24177584194,
  24270296147, 24362414416, 24453939076, 24544870207, 24635207890, 24724952211, 24814103259, 24902661125, 24990625902, 25077997689,
  25164776585, 25250962693, 25336556116, 25421556961, 25505965340, 25589781363, 25673005142, 25755636792, 25837676428, 25919124168,
  25999980131, 26080244436, 26159917205, 26238998560, 26317488623, 26395387518, 26472695369, 26549412300, 26625538436, 26701073903,
  26776018825, 26850373327, 26924137534, 26997311571, 27069895562, 27141889630, 27213293897, 27284108486, 27354333517, 27423969110,
  27493015383, 27561472454, 27629340438, 27696619449, 27763309600, 27829411000, 27894923757, 27959847978, 28024183768, 28087931238,
  28151090493, 28213661637, 28275644770, 28337039988, 28397847384, 28458067046, 28517699060, 28576743509, 28635200472, 28693070023,
  28750352233, 28807047166, 28863154881, 28918675433, 28973608871, 29027955238, 29081714573, 29134886907, 29187472266, 29239470671,
  29290882134, 29341706662, 29391944256, 29441594910, 29490658612, 29539135342, 29587025073, 29634327770, 29681043388, 29727171876,
  29772713173, 29817667209, 29862033905, 29905813173, 29949004916, 29991609026, 30033625384, 30075053863, 30115894323, 30156146616,
  30195810580, 30234886041, 30273372815, 30311270703, 30348579495, 30385298967, 30421428882, 30456968989, 30491919021, 30526278698,
  30560047724, 30593225787, 30625812559, 30657807695, 30689210832, 30720021590, 30750239569, 30779864351, 30808895498, 30837332551,
  30865175030, 30892422432, 30919074232, 30945129879, 30970588799, 30995450390, 31019714024, 31043379043, 31066444760, 31088910457,
  31110775384, 31132038754, 31152699745, 31172757497, 31192211108, 31211059633, 31229302081, 31246937412, 31263964533, 31280382294,
  31296189483, 31311384821, 31325966953, 31339934443, 31353285762, 31366019273, 31378133212, 31389628946, 31400507824, 31410771179,
  31420420324, 31429456913, 31437882749, 31445699076, 31452907119, 31459508062, 31465503095, 31470893391, 31475680104, 31479864372,
  31483447289, 31486429957, 31488813459, 31490598862, 31491787214, 31492379520, 31492376739, 31491779866, 31490589933, 31488807844,
  31486434459, 31483470729, 31479917560, 31475775866, 31471046683, 31465730833, 31459829092, 31453342245, 31446271116, 31438616453,
  31430378986, 31421559426, 31412158465, 31402176778, 31391615050, 31380473947, 31368754085, 31356456063, 31343580491, 31330127959,
  31316099101, 31301494468, 31286314498, 31270559672, 31254230453, 31237327828, 31219851764, 31201802695, 31183181036, 31163987182,
  31144221506, 31123884362, 31102976082, 31081496979, 31059447311, 31036827347, 31013637337, 30989877510, 30965548072, 30940649207,
  30915181043, 30889143721, 30862537360, 30835362057, 30807617885, 30779304858, 30750423005, 30720972330, 30690952814, 30660364415,
  30629207067, 30597480679, 30565185135, 30532320255, 30498885873, 30464881799, 30430307817, 30395163684, 30359449132, 30323164375,
  30286310023, 30248885630, 30210890808, 30172325052, 30133187829, 30093478665, 30053196968, 30012342114, 29970914001, 29928911940,
  29886335209, 29843183054, 29799454689, 29755149293, 29710266011, 29664804054, 29618762495, 29572140373, 29524936689, 29477150512,
  29428780766, 29379826336, 29330286176, 29280159089, 29229444172, 29178140254, 29126246006, 29073760055, 29020680982, 28967007321,
  28912737678, 28857870488, 28802404136, 28746336954, 28689667221, 28632393292, 28574513332, 28516025449, 28456927691, 28397218244,
  28336895134, 28275956018, 28214398803, 28152221255, 28089420936, 28025995572, 27961942553, 27897259489, 27831943573, 27765992136,
  27699402358, 27632171313, 27564296000, 27495773294, 27426599940, 27356772592, 27286287785, 27215141931, 27143331327, 27070852102,
  26997700383, 26923871998, 26849362615, 26774167730, 26698282658, 26621702518, 26544422227, 26466436476, 26387739724, 26308326173,
  26228189818, 26147324270, 26065722817, 25983378395, 25900283553, 25816430413, 25731810626, 25646415317, 25560235048, 25473259669,
  25385478266, 25296879043, 25207449164, 25117174564, 25026039670, 24934027049, 24841116883, 24747285331, 24653069415, 24558467429,
  24463477642, 24368098314, 24272389284, 24176377798, 24079969435, 23983162392, 23885950580, 23788336424, 23690318065, 23591893623,
  23493061197, 23393814480, 23294155923, 23194083565, 23093595425, 22992689501, 22891359247, 22789598034, 22687412904, 22584810984,
  22481771663, 22378288082, 22274376788, 22170030890, 22065252927, 21960064588, 21854430098, 21748342313, 21641803725, 21534821761,
  21427384216, 21319488660, 21211132625, 21102313633, 20993029164, 20883281773, 20773068910, 20662382822, 20551220853, 20439585591,
  20327474348, 20214895043, 20101834295, 19988273116, 19874219446, 19759670400, 19644716672, 19529183958, 19413152541, 19296619406,
  19179581498, 19062035718, 18943978925, 18825407934, 18706319516, 18586704492, 18466565447, 18345899009, 18224701757, 18102970221,
  17980700877, 17857883959, 17734522037, 17610611425, 17486148394, 17361129131, 17235543311, 17109393489, 16982675696, 16855385873,
  16727519907, 16599073618, 16470042758, 16340423007, 16210203046, 16079385343, 15947965355, 15815938458, 15683299947, 15550045035,
  15416256623, 15282003084, 15147103074, 15011566199, 14875372174, 14738515494, 14601005939, 14462822414, 14323959120, 14184505167,
  14044359356, 13903515499, 13761967313, 13619708353, 13476732056, 13333031737, 13188617685, 13043465730, 12897568742, 12750919395,
  12603528236, 12455369576, 12306435615, 12156737052, 12006246939, 11855014458, 11702992740, 11550153518, 11396487776, 11241986224,
  11086639353, 10930458261, 10773412024, 10615490347, 10456682675, 10296978114, 10136387960, 9974878183, 9812436911, 9649051938,
  9484744989, 9319486896, 9153212256, 8985961598, 8817708429, 8648415612, 8478108984, 8306728361, 8134309142, 7960776905,
  7786152824, 7610408078, 7433521814, 7255478089, 7076252597, 6895819823, 6714160832, 6531251949, 6347068632, 6161587109,
  5974775020, 5786628276, 5597091490, 5406132771, 5213718495, 5019812856, 4824377582, 4627372807, 4428754884, 4228478285,
  4026493559, 3822759133, 3617203003, 3409763213, 3200372555, 2988957303, 2775436531, 2559721538, 2341713437, 2121306278,
  1898368488, 1672758505, 1444313460, 1212842743, 978122402, 739878627, 497776058, 251387067, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 648 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 518 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 105557733 106376010 1000000 tailC_130_1024 518 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 369929738052 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    369929738052 * 818277 ^ 120 ≤ 14 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 14 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 648, (runPrimalTours 648 130 1024 120 (gsInitList180 648)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 648) (b := 130) (epsP := 1024) (s_sub_b := 518) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 105557733) (bp := 106376010) (p := 818277) (q := 1000000)
    (D := 1000000000) (A := 369929738052) (B := 14) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 648 170 44000 8 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 478) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 648 171 44000 4 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 477) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 648 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 476) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 648 172 44000 2 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 476) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 648 172 44000 16 c171_out = c172_out := by
  have ha0 : runPrimalTours 648 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 648 172 44000 16 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 648 172 44000 t c171_out) (show (16 : Nat) = 14 + 2 from rfl)).trans
      ((runPrimalTours_add 648 172 44000 14 2 c171_out).trans
        ((congrArg (runPrimalTours 648 172 44000 2) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 648 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 648 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 192765077 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 648 W14_D_FIN W14_EPS_172 (runCone 648 w14OuterCone c172_out) = 192765077 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 192765077 D24 (3125760 * 3125760) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 648 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 648 648 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 648 648 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 648, (gsSchedUQ24_180 648 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 648 w14OuterStages = (runPrimalTours 648 172 W14_EPS_172 16 (runPrimalTours 648 171 W14_EPS_172 4 (runPrimalTours 648 170 W14_EPS_172 8 (runPrimalTours 648 130 W14_EPS_PRE 120 (gsInitList180 648))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 648 w14OuterStages = (runPrimalTours 648 172 44000 16 (runPrimalTours 648 171 44000 4 (runPrimalTours 648 170 44000 8 (runPrimalTours 648 130 1024 120 (gsInitList180 648))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 648, (runPrimalTours 648 170 44000 8 (runPrimalTours 648 130 1024 120 (gsInitList180 648))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 8 h_stage0_le r hr
  have h2 : ∀ r ≤ 648, (runPrimalTours 648 171 44000 4 (runPrimalTours 648 170 44000 8 (runPrimalTours 648 130 1024 120 (gsInitList180 648)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 16 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 648 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 648) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 648) (le_refl 648)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 648) (le_refl 648)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 192765077 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 648 W14_D_FIN W14_EPS_172
            (runCone 648 w14OuterCone (gsSchedUQ24_180 648 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 648 W14_D_FIN W14_EPS_172 (runCone 648 w14OuterCone c172_out) := hmono_n
      _ = 192765077 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((192765077 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((3125760 * 3125760 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
