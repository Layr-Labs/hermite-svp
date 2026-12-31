import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 624` Hermite Multiplier (`gamma = 2532670 / 10000 = 253.267000`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 170x7 -> 171x3 -> 172x18` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `185705128` (`gamma_exact = 253.266956 <= 253.267000`).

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
def W14_GAMMA_NUM : Nat := 2532670
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 170 7 W14_EPS_172
  , .primal 171 3 W14_EPS_172
  , .primal 172 18 W14_EPS_172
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
[0, 1573628224, 3142204672, 4705729344, 6264202240, 7817623360, 9365992704, 10909310272, 12447576064, 13980790080,
  15508952320, 17032062784, 18550121472, 20063128384, 21571083520, 23073986880, 24571838464, 26064638272, 27552386304, 29035082560,
  30512727040, 31985319744, 33452860672, 34915349824, 36372787200, 37825172800, 39272506624, 40714788672, 42152018944, 43584197440,
  45011324160, 46433399104, 47850422272, 49262393664, 50669313280, 52071181120, 53467997184, 54859761472, 56246473984, 57628134720,
  59004743680, 60376300864, 61742806272, 63104259904, 64460661760, 65812011840, 67158310144, 68499556672, 69835751424, 71166894400,
  72492985600, 73814025024, 75130012672, 76440948544, 77746832640, 79047664960, 80343445504, 81634174272, 82919851264, 84200476480,
  85476049920, 86746571584, 88012041472, 89272459584, 90527825920, 91778140480, 93023403264, 94263614272, 95498773504, 96728880960,
  97953936640, 99173940544, 100388892672, 101598793024, 102803641600, 104003438400, 105198183424, 106387876672, 107572518144, 108752107840,
  109926645760, 111096131904, 112260566272, 113419948864, 114574279680, 115723558720, 116867785984, 118006961472, 119141085184, 120270157120,
  121394177280, 122513145664, 123627062272, 124735927104, 125839740160, 126938501440, 128032210944, 129120868672, 130204474624, 131283028800,
  132356531200, 133424981824, 134488380672, 135546727744, 136600023040, 137648266560, 138691458304, 139729598272, 140762686464, 141790722880,
  142813707520, 143831640384, 144844521472, 145852350784, 146855128320, 147852854080, 148845528064, 149833150272, 150815720704, 151793239360,
  152765706240, 153733121344, 154695484672, 155652796224, 156605056000, 157552264000, 158494420224, 159431524672, 160363577344, 161290578240,
  162212527360, 163129424704, 164041270272, 164948064064, 165849806080, 166746496320, 167638134784, 168524721472, 169406256384, 170282739520,
  171154170880, 172020550464, 172881878272, 173738154304, 174589378560, 175435551040, 176276671744, 177112740672, 177943757824, 178769723200,
  179590636800, 180406498624, 181217308672, 182023066944, 182823773440, 183619428160, 184410031104, 185195582272, 185976081664, 186751529280,
  187521925120, 188287269184, 189047561472, 189802801984, 190552990720, 191298127680, 192038212864, 192773246272, 193503227904, 194228157760,
  194948035840, 195662862144, 196372636672, 197077359424, 197777030400, 198471649600, 199161217024, 199845732672, 200525196544, 201199608640,
  201868968960, 202533277504, 203192534272, 203846739264, 204495892480, 205139993920, 205779043584, 206413041472, 207041987584, 207665881920,
  208284724480, 208898515264, 209507254272, 210110941504, 210709576960, 211303160640, 211891692544, 212475172672, 213053601024, 213626977600,
  214195302400, 214758575424, 215316796672, 215869966144, 216418083840, 216961149760, 217499163904, 218032126272, 218560036864, 219082895680,
  219600702720, 220113457984, 220621161472, 221123813184, 221621413120, 222113961280, 222601457664, 223083902272, 223561295104, 224033636160,
  224500925440, 224963162944, 225420348672, 225872482624, 226319564800, 226761595200, 227198573824, 227630500672, 228057375744, 228479199040,
  228895970560, 229307690304, 229714358272, 230115974464, 230512538880, 230904051520, 231290512384, 231671921472, 232048278784, 232419584320,
  232785838080, 233147040064, 233503190272, 233854288704, 234200335360, 234541330240, 234877273344, 235208164672, 235534004224, 235854792000,
  236170528000, 236481212224, 236786844672, 237087425344, 237382954240, 237673431360, 237958856704, 238239230272, 238514552064, 238784822080,
  239050040320, 239310206784, 239565321472, 239815384384, 240060395520, 240300354880, 240535262464, 240765118272, 240989922304, 241209674560,
  241424375040, 241634023744, 241838620672, 242038165824, 242232659200, 242422100800, 242606490624, 242785828672, 242960114944, 243129349440,
  243293532160, 243452663104, 243606742272, 243755769664, 243899745280, 244038669120, 244172541184, 244301361472, 244425129984, 244543846720,
  244657511680, 244766124864, 244869686272, 244968195904, 245061653760, 245150059840, 245233414144, 245311716672, 245384967424, 245453166400,
  245516313600, 245574409024, 245627452672, 245675444544, 245718384640, 245756272960, 245789109504, 245816894272, 245839627264, 245857308480,
  245869937920, 245877515584, 245880041472, 245877515584, 245869937920, 245857308480, 245839627264, 245816894272, 245789109504, 245756272960,
  245718384640, 245675444544, 245627452672, 245574409024, 245516313600, 245453166400, 245384967424, 245311716672, 245233414144, 245150059840,
  245061653760, 244968195904, 244869686272, 244766124864, 244657511680, 244543846720, 244425129984, 244301361472, 244172541184, 244038669120,
  243899745280, 243755769664, 243606742272, 243452663104, 243293532160, 243129349440, 242960114944, 242785828672, 242606490624, 242422100800,
  242232659200, 242038165824, 241838620672, 241634023744, 241424375040, 241209674560, 240989922304, 240765118272, 240535262464, 240300354880,
  240060395520, 239815384384, 239565321472, 239310206784, 239050040320, 238784822080, 238514552064, 238239230272, 237958856704, 237673431360,
  237382954240, 237087425344, 236786844672, 236481212224, 236170528000, 235854792000, 235534004224, 235208164672, 234877273344, 234541330240,
  234200335360, 233854288704, 233503190272, 233147040064, 232785838080, 232419584320, 232048278784, 231671921472, 231290512384, 230904051520,
  230512538880, 230115974464, 229714358272, 229307690304, 228895970560, 228479199040, 228057375744, 227630500672, 227198573824, 226761595200,
  226319564800, 225872482624, 225420348672, 224963162944, 224500925440, 224033636160, 223561295104, 223083902272, 222601457664, 222113961280,
  221621413120, 221123813184, 220621161472, 220113457984, 219600702720, 219082895680, 218560036864, 218032126272, 217499163904, 216961149760,
  216418083840, 215869966144, 215316796672, 214758575424, 214195302400, 213626977600, 213053601024, 212475172672, 211891692544, 211303160640,
  210709576960, 210110941504, 209507254272, 208898515264, 208284724480, 207665881920, 207041987584, 206413041472, 205779043584, 205139993920,
  204495892480, 203846739264, 203192534272, 202533277504, 201868968960, 201199608640, 200525196544, 199845732672, 199161217024, 198471649600,
  197777030400, 197077359424, 196372636672, 195662862144, 194948035840, 194228157760, 193503227904, 192773246272, 192038212864, 191298127680,
  190552990720, 189802801984, 189047561472, 188287269184, 187521925120, 186751529280, 185976081664, 185195582272, 184410031104, 183619428160,
  182823773440, 182023066944, 181217308672, 180406498624, 179590636800, 178769723200, 177943757824, 177112740672, 176276671744, 175435551040,
  174589378560, 173738154304, 172881878272, 172020550464, 171154170880, 170282739520, 169406256384, 168524721472, 167638134784, 166746496320,
  165849806080, 164948064064, 164041270272, 163129424704, 162212527360, 161290578240, 160363577344, 159431524672, 158494420224, 157552264000,
  156605056000, 155652796224, 154695484672, 153733121344, 152765706240, 151793239360, 150815720704, 149833150272, 148845528064, 147852854080,
  146855128320, 145852350784, 144844521472, 143831640384, 142813707520, 141790722880, 140762686464, 139729598272, 138691458304, 137648266560,
  136600023040, 135546727744, 134488380672, 133424981824, 132356531200, 131283028800, 130204474624, 129120868672, 128032210944, 126938501440,
  125839740160, 124735927104, 123627062272, 122513145664, 121394177280, 120270157120, 119141085184, 118006961472, 116867785984, 115723558720,
  114574279680, 113419948864, 112260566272, 111096131904, 109926645760, 108752107840, 107572518144, 106387876672, 105198183424, 104003438400,
  102803641600, 101598793024, 100388892672, 99173940544, 97953936640, 96728880960, 95498773504, 94263614272, 93023403264, 91778140480,
  90527825920, 89272459584, 88012041472, 86746571584, 85476049920, 84200476480, 82919851264, 81634174272, 80343445504, 79047664960,
  77746832640, 76440948544, 75130012672, 73814025024, 72492985600, 71166894400, 69835751424, 68499556672, 67158310144, 65812011840,
  64460661760, 63104259904, 61742806272, 60376300864, 59004743680, 57628134720, 56246473984, 54859761472, 53467997184, 52071181120,
  50669313280, 49262393664, 47850422272, 46433399104, 45011324160, 43584197440, 42152018944, 40714788672, 39272506624, 37825172800,
  36372787200, 34915349824, 33452860672, 31985319744, 30512727040, 29035082560, 27552386304, 26064638272, 24571838464, 23073986880,
  21571083520, 20063128384, 18550121472, 17032062784, 15508952320, 13980790080, 12447576064, 10909310272, 9365992704, 7817623360,
  6264202240, 4705729344, 3142204672, 1573628224, 0]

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
[0, 225040973, 449362456, 672964447, 895846944, 1118009944, 1339453443, 1560177439, 1780181929, 1999466910,
  2218032379, 2435878332, 2653004766, 2869411678, 3085099065, 3300066923, 3514315250, 3727844041, 3940653294, 4152743005,
  4364113171, 4574763789, 4784694856, 4993906370, 5202398327, 5410170724, 5617223559, 5823556829, 6029170531, 6234064664,
  6438239225, 6641694213, 6844429625, 7046445460, 7247741717, 7448318394, 7648175490, 7847313005, 8045730938, 8243429288,
  8440408056, 8636667241, 8832206845, 9027026867, 9221127309, 9414508172, 9607169457, 9799111166, 9990333301, 10180835864,
  10370618858, 10559682285, 10748026149, 10935650453, 11122555201, 11308740397, 11494206045, 11678952149, 11862978714, 12046285745,
  12228873248, 12410741228, 12591889691, 12772318643, 12952028090, 13131018039, 13309288496, 13486839468, 13663670963, 13839782988,
  14015175550, 14189848656, 14363802315, 14537036534, 14709551321, 14881346684, 15052422632, 15222779172, 15392416312, 15561334061,
  15729532426, 15897011416, 16063771038, 16229811300, 16395132210, 16559733775, 16723616002, 16886778898, 17049222470, 17210946723,
  17371951664, 17532237298, 17691803630, 17850650664, 18008778405, 18166186855, 18322876017, 18478845892, 18634096481, 18788627784,
  18942439800, 19095532527, 19247905962, 19399560100, 19550494936, 19700710463, 19850206672, 19998983552, 20147041092, 20294379277,
  20440998093, 20586897524, 20732077552, 20876538158, 21020279322, 21163301025, 21305603246, 21447185963, 21588049154, 21728192797,
  21867616870, 22006321350, 22144306215, 22281571442, 22418117009, 22553942895, 22689049078, 22823435536, 22957102249, 23090049197,
  23222276361, 23353783722, 23484571262, 23614638965, 23743986814, 23872614795, 24000522893, 24127711095, 24254179390, 24379927766,
  24504956215, 24629264728, 24752853298, 24875721919, 24997870587, 25119299298, 25240008051, 25359996846, 25479265684, 25597814567,
  25715643500, 25832752488, 25949141538, 26064810659, 26179759861, 26293989156, 26407498557, 26520288078, 26632357736, 26743707548,
  26854337534, 26964247714, 27073438109, 27181908743, 27289659641, 27396690828, 27503002332, 27608594181, 27713466404, 27817619032,
  27921052096, 28023765629, 28125759665, 28227034238, 28327589383, 28427425136, 28526541535, 28624938616, 28722616418, 28819574980,
  28915814340, 29011334538, 29106135613, 29200217606, 29293580556, 29386224503, 29478149487, 29569355548, 29659842725, 29749611056,
  29838660581, 29926991337, 30014603361, 30101496689, 30187671357, 30273127398, 30357864846, 30441883732, 30525184086, 30607765937,
  30689629311, 30770774232, 30851200723, 30930908804, 31009898493, 31088169805, 31165722752, 31242557343, 31318673584, 31394071478,
  31468751024, 31542712217, 31615955047, 31688479502, 31760285564, 31831373210, 31901742412, 31971393138, 32040325348, 32108538998,
  32176034036, 32242810405, 32308868040, 32374206869, 32438826812, 32502727780, 32565909677, 32628372396, 32690115822, 32751139828,
  32811444276, 32871029018, 32929893893, 32988038726, 33045463328, 33102167495, 33158151007, 33213413626, 33267955131, 33321775320,
  33374874009, 33427251029, 33478906228, 33529839469, 33580050637, 33629539626, 33678306345, 33726350718, 33773672682, 33820272190,
  33866149206, 33911303707, 33955735684, 33999445139, 34042432086, 34084696549, 34126238565, 34167058180, 34207155451, 34246530445,
  34285183237, 34323113912, 34360322564, 34396809295, 34432574215, 34467617442, 34501939100, 34535539321, 34568418243, 34600576011,
  34632012775, 34662728692, 34692723922, 34721998631, 34750552989, 34778387170, 34805501352, 34831895717, 34857570455, 34882525767,
  34906761857, 34930278929, 34953077190, 34975156844, 34996518099, 35017161160, 35037086232, 35056293525, 35074783247, 35092555604,
  35109610800, 35125949035, 35141570507, 35156475410, 35170663936, 35184136272, 35196892602, 35208933103, 35220257949, 35230867307,
  35240761340, 35249940205, 35258404051, 35266153024, 35273187263, 35279506899, 35285112055, 35290002844, 35294179371, 35297641730,
  35300390007, 35302424276, 35303744600, 35304351030, 35304243606, 35303422356, 35301887294, 35299638421, 35296675725, 35292999180,
  35288608744, 35283504358, 35277685949, 35271153425, 35263906677, 35255945578, 35247269982, 35237879723, 35227774616, 35216954453,
  35205419005, 35193168020, 35180201223, 35166518314, 35152118967, 35137002830, 35121169524, 35104618640, 35087349741, 35069362358,
  35050655992, 35031230108, 35011084137, 34990217473, 34968629471, 34946319447, 34923286673, 34899530379, 34875049747, 34849843912,
  34823911958, 34797252913, 34769865748, 34741749375, 34712902640, 34683324320, 34653013119, 34621967663, 34590186493, 34557668057,
  34524410705, 34490412675, 34455672086, 34420186920, 34383955009, 34346974008, 34309241362, 34270759194, 34231529673, 34191554846,
  34150836599, 34109376865, 34067177540, 34024241203, 33980569073, 33936162976, 33891024701, 33845156000, 33798558588, 33751234142,
  33703184302, 33654410671, 33604914769, 33554698124, 33503762226, 33452108527, 33399738442, 33346653348, 33292854536, 33238343306,
  33183120922, 33127188607, 33070547547, 33013198839, 32955143591, 32896382872, 32836917712, 32776749101, 32715877990, 32654305290,
  32592031870, 32529058508, 32465385993, 32401015073, 32335946457, 32270180810, 32203718755, 32136561550, 32068710968, 32000167373,
  31930931202, 31861002730, 31790382190, 31719069887, 31647065962, 31574370510, 31500984311, 31426907361, 31352139608, 31276680953,
  31200531246, 31123690290, 31046157838, 30967933722, 30889017592, 30809409045, 30729107624, 30648112957, 30566424479, 30484041567,
  30400963686, 30317190099, 30232720452, 30147554033, 30061689919, 29975127125, 29887864601, 29799901233, 29711236000, 29621867653,
  29531794871, 29441016264, 29349530369, 29257335820, 29164431001, 29070814216, 28976483690, 28881437827, 28785674820, 28689192374,
  28591988521, 28494061107, 28395407708, 28296026118, 28195913684, 28095068047, 27993486294, 27891165697, 27788103327, 27684296118,
  27579740906, 27474434363, 27368372992, 27261553177, 27153971148, 27045622975, 26936504576, 26826611653, 26715939908, 26604484653,
  26492240989, 26379203797, 26265367723, 26150727160, 26035276239, 25919008800, 25801918381, 25683998191, 25565241172, 25445639768,
  25325186004, 25203871453, 25081687186, 24958623722, 24834670973, 24709818171, 24584053818, 24457365496, 24329739798, 24201162175,
  24071616729, 23941085974, 23809550469, 23676988370, 23543374766, 23408679961, 23273509507, 23137871327, 23001752042, 22865132668,
  22728021146, 22590414595, 22452403711, 22313814193, 22174726328, 22035137103, 21895043466, 21754442322, 21613330532, 21471704915,
  21329562244, 21186893344, 21043700803, 20899981253, 20755731276, 20610947405, 20465626121, 20319757661, 20173344598, 20026383251,
  19878869894, 19730800719, 19582165403, 19432966507, 19283200066, 19132862024, 18981948273, 18830454638, 18678376875, 18525710669,
  18372444705, 18218581456, 18064116384, 17909044870, 17753362215, 17597063636, 17440232040, 17282935805, 17124993593, 16966415016,
  16807179795, 16647282430, 16486732708, 16325509541, 16163607135, 16001114607, 15837930765, 15674049428, 15509464320, 15344169004,
  15178156923, 15011421401, 14843972735, 14675786762, 14506856361, 14337174216, 14166750882, 13995560679, 13823595816, 13650867002,
  13477347299, 13303085900, 13128035946, 12952169181, 12775476600, 12597948925, 12419576660, 12240370915, 12060300779, 11879355971,
  11697525949, 11514799834, 11331188936, 11146659242, 10961198896, 10774795709, 10587471422, 10399196886, 10209906718, 10019641467,
  9828374659, 9636069180, 9442750889, 9248359626, 9052930815, 8856390061, 8658758565, 8460007535, 8260116148, 8059068495,
  7856840302, 7653406091, 7448746966, 7242839292, 7035658569, 6827181073, 6617374493, 6406234793, 6193706642, 5979758211,
  5764355942, 5547464101, 5329044493, 5109057338, 4887459082, 4664204298, 4439243649, 4212535687, 3984008550, 3753600438,
  3521244323, 3286866684, 3050386831, 2811716338, 2570756644, 2327402189, 2081521878, 1832974747, 1581598692, 1327204128,
  1069568535, 808420251, 543427499, 274169812, 0]

private def eVec130 : List Nat :=
[0, 6947326, 13878919, 20794631, 27694314, 34577823, 41445010, 48295730, 55129841, 61947197,
  68747656, 75531076, 82297315, 89046234, 95777692, 102491550, 109187670, 115865915, 122526148, 129168234,
  135792036, 142397421, 148984256, 155552407, 162101743, 168632132, 175143445, 181635552, 188108324, 194561634,
  200995353, 207409357, 213803519, 220177715, 226531820, 232865713, 239179271, 245472372, 251744895, 257996722,
  264227733, 270437810, 276626836, 282794694, 288941269, 295066446, 301170111, 307252151, 313312453, 319350907,
  325367401, 331361825, 337334072, 343284032, 349211598, 355116665, 360999125, 366858875, 372695811, 378509829,
  384300828, 390068705, 395813361, 401534695, 407232609, 412907005, 418557785, 424184853, 429788115, 435367474,
  440922837, 446454111, 451961205, 457444026, 462902485, 468336492, 473745957, 479130794, 484490915, 489826233,
  495136664, 500422123, 505682526, 510917790, 516127833, 521312575, 526471934, 531605832, 536714189, 541796928,
  546853971, 551885243, 556890669, 561870173, 566823682, 571751123, 576652425, 581527515, 586376325, 591198783,
  595994822, 600764373, 605507370, 610223747, 614913437, 619576376, 624212501, 628821749, 633404057, 637959364,
  642487609, 646988734, 651462678, 655909385, 660328797, 664720857, 669085510, 673422702, 677732378, 682014486,
  686268974, 690495790, 694694884, 698866207, 703009710, 707125345, 711213066, 715272826, 719304579, 723308283,
  727283893, 731231367, 735150663, 739041740, 742904559, 746739080, 750545265, 754323077, 758072480, 761793437,
  765485914, 769149878, 772785294, 776392132, 779970359, 783519946, 787040863, 790533081, 793996572, 797431310,
  800837269, 804214422, 807562746, 810882218, 814172814, 817434512, 820667293, 823871135, 827046019, 830191927,
  833308840, 836396743, 839455620, 842485454, 845486232, 848457940, 851400566, 854314097, 857198523, 860053833,
  862880018, 865677068, 868444977, 871183736, 873893340, 876573784, 879225062, 881847170, 884440105, 887003865,
  889538448, 892043854, 894520081, 896967131, 899385005, 901773705, 904133235, 906463596, 908764795, 911036835,
  913279723, 915493465, 917678069, 919833541, 921959892, 924057129, 926125264, 928164306, 930174268, 932155162,
  934106999, 936029794, 937923560, 939788313, 941624068, 943430840, 945208647, 946957507, 948677436, 950368454,
  952030580, 953663834, 955268237, 956843809, 958390573, 959908551, 961397765, 962858240, 964290000, 965693068,
  967067472, 968413237, 969730388, 971018954, 972278962, 973510440, 974713417, 975887922, 977033986, 978151638,
  979240909, 980301832, 981334437, 982338758, 983314828, 984262680, 985182347, 986073866, 986937271, 987772599,
  988579889, 989359179, 990110508, 990833920, 991529454, 992197155, 992837067, 993449235, 994033704, 994590522,
  995119737, 995621397, 996095552, 996542253, 996961550, 997353497, 997718146, 998055551, 998365766, 998648848,
  998904851, 999133834, 999335853, 999510967, 999659236, 999780718, 999875474, 999943565, 999985053, 1000000000,
  999988469, 999950524, 999886228, 999795647, 999678845, 999535889, 999366844, 999171778, 998950759, 998703853,
  998431129, 998132657, 997808504, 997458743, 997083441, 996682671, 996256503, 995805009, 995328261, 994826330,
  994299291, 993747215, 993170176, 992568247, 991941504, 991290021, 990613871, 989913131, 989187875, 988438180,
  987664121, 986865775, 986043217, 985196526, 984325777, 983431048, 982512417, 981569962, 980603759, 979613889,
  978600427, 977563455, 976503049, 975419289, 974312255, 973182025, 972028678, 970852295, 969652955, 968430738,
  967185724, 965917993, 964627625, 963314700, 961979300, 960621504, 959241393, 957839048, 956414549, 954967978,
  953499415, 952008942, 950496639, 948962588, 947406869, 945829564, 944230754, 942610520, 940968944, 939306106,
  937622089, 935916972, 934190839, 932443769, 930675845, 928887147, 927077757, 925247755, 923397224, 921526245,
  919634898, 917723264, 915791426, 913839463, 911867456, 909875488, 907863637, 905831986, 903780615, 901709605,
  899619036, 897508988, 895379543, 893230780, 891062780, 888875623, 886669389, 884444225, 882200276, 879937686,
  877656600, 875357160, 873039506, 870703778, 868350117, 865978660, 863589543, 861182902, 858758873, 856317589,
  853859183, 851383786, 848891530, 846382543, 843856955, 841314893, 838756484, 836181854, 833591127, 830984428,
  828361879, 825723602, 823069718, 820400348, 817715609, 815015622, 812300502, 809570366, 806825330, 804065508,
  801291015, 798501962, 795698462, 792880626, 790048565, 787202387, 784342202, 781468117, 778580239, 775678674,
  772763527, 769834904, 766892906, 763937639, 760969202, 757987699, 754993229, 751985892, 748965787, 745933012,
  742887665, 739829842, 736759640, 733677154, 730582477, 727475704, 724356929, 721226242, 718083737, 714929503,
  711763631, 708586211, 705397331, 702197080, 698985545, 695762812, 692528968, 689284099, 686028289, 682761623,
  679484183, 676196053, 672897315, 669588051, 666268341, 662938266, 659597905, 656247339, 652886645, 649515901,
  646135184, 642744571, 639344139, 635933963, 632514118, 629084677, 625645716, 622197307, 618739523, 615272435,
  611796117, 608310638, 604816069, 601312480, 597799940, 594278519, 590748284, 587209304, 583661645, 580105374,
  576540558, 572967262, 569385552, 565795493, 562197147, 558590580, 554975855, 551353034, 547722179, 544083353,
  540436616, 536782030, 533119654, 529449550, 525771776, 522086390, 518393453, 514693022, 510985154, 507269907,
  503547337, 499817502, 496080456, 492336255, 488584954, 484826609, 481068264, 477309919, 473551574, 469793229,
  466034884, 462276539, 458518194, 454759849, 451001504, 447243159, 443484814, 439726469, 435968124, 432209779,
  428451434, 424693089, 420934744, 417176399, 413418054, 409659709, 405901364, 402143019, 398384674, 394626329,
  390867984, 387109638, 383351292, 379592946, 375834600, 372076254, 368317908, 364559562, 360801216, 357042870,
  353284524, 349526178, 345767832, 342009486, 338251140, 334492794, 330734448, 326976102, 323217756, 319459410,
  315701064, 311942718, 308184372, 304426026, 300667680, 296909334, 293150988, 289392642, 285634296, 281875950,
  278117604, 274359258, 270600912, 266842566, 263084220, 259325874, 255567528, 251809182, 248050836, 244292490,
  240534144, 236775798, 233017452, 229259106, 225500760, 221742414, 217984068, 214225722, 210467376, 206709030,
  202950684, 199192338, 195433992, 191675646, 187917300, 184158954, 180400608, 176642262, 172883916, 169125570,
  165367224, 161608878, 157850532, 154092186, 150333840, 146575494, 142817148, 139058802, 135300456, 131542110,
  127783764, 124025418, 120267072, 116508726, 112750380, 108992034, 105233688, 101475342, 97716996, 93958650,
  90200304, 86441958, 82683612, 78925266, 75166920, 71408574, 67650228, 63891882, 60133536, 56375190,
  52616844, 48858498, 45100152, 41341806, 37583460, 33825114, 30066768, 26308422, 22550076, 18791730,
  15033384, 11275038, 7516692, 3758346, 0]

private def u130 : List Nat :=
[0, 225040974, 449362457, 672964448, 895846945, 1118009945, 1339453444, 1560177440, 1780181930, 1999466911,
  2218032380, 2435878333, 2653004767, 2869411679, 3085099066, 3300066924, 3514315251, 3727844042, 3940653295, 4152743006,
  4364113172, 4574763790, 4784694857, 4993906371, 5202398328, 5410170725, 5617223560, 5823556830, 6029170532, 6234064665,
  6438239226, 6641694214, 6844429626, 7046445461, 7247741718, 7448318395, 7648175491, 7847313006, 8045730939, 8243429289,
  8440408057, 8636667242, 8832206846, 9027026868, 9221127310, 9414508173, 9607169458, 9799111167, 9990333302, 10180835865,
  10370618859, 10559682286, 10748026150, 10935650454, 11122555202, 11308740398, 11494206046, 11678952150, 11862978715, 12046285746,
  12228873249, 12410741229, 12591889692, 12772318644, 12952028091, 13131018040, 13309288497, 13486839469, 13663670964, 13839782989,
  14015175551, 14189848657, 14363802316, 14537036535, 14709551322, 14881346685, 15052422633, 15222779173, 15392416313, 15561334062,
  15729532427, 15897011418, 16063771040, 16229811302, 16395132212, 16559733777, 16723616004, 16886778900, 17049222472, 17210946725,
  17371951666, 17532237300, 17691803632, 17850650666, 18008778407, 18166186857, 18322876019, 18478845894, 18634096483, 18788627786,
  18942439802, 19095532529, 19247905964, 19399560102, 19550494938, 19700710465, 19850206674, 19998983554, 20147041094, 20294379279,
  20440998095, 20586897526, 20732077554, 20876538160, 21020279324, 21163301027, 21305603248, 21447185965, 21588049156, 21728192799,
  21867616872, 22006321352, 22144306217, 22281571444, 22418117011, 22553942897, 22689049080, 22823435538, 22957102251, 23090049199,
  23222276363, 23353783724, 23484571264, 23614638967, 23743986816, 23872614797, 24000522895, 24127711097, 24254179392, 24379927768,
  24504956217, 24629264730, 24752853300, 24875721921, 24997870589, 25119299300, 25240008053, 25359996848, 25479265686, 25597814569,
  25715643502, 25832752490, 25949141540, 26064810661, 26179759863, 26293989158, 26407498559, 26520288080, 26632357738, 26743707550,
  26854337536, 26964247716, 27073438111, 27181908745, 27289659643, 27396690830, 27503002334, 27608594183, 27713466406, 27817619034,
  27921052098, 28023765631, 28125759667, 28227034240, 28327589385, 28427425138, 28526541537, 28624938618, 28722616420, 28819574982,
  28915814342, 29011334540, 29106135615, 29200217608, 29293580558, 29386224505, 29478149489, 29569355550, 29659842727, 29749611058,
  29838660583, 29926991339, 30014603363, 30101496691, 30187671359, 30273127400, 30357864848, 30441883734, 30525184088, 30607765939,
  30689629313, 30770774234, 30851200725, 30930908806, 31009898495, 31088169807, 31165722754, 31242557345, 31318673586, 31394071480,
  31468751026, 31542712219, 31615955049, 31688479504, 31760285566, 31831373212, 31901742414, 31971393140, 32040325350, 32108539000,
  32176034038, 32242810407, 32308868042, 32374206871, 32438826814, 32502727782, 32565909679, 32628372398, 32690115824, 32751139830,
  32811444278, 32871029020, 32929893895, 32988038728, 33045463330, 33102167497, 33158151009, 33213413628, 33267955133, 33321775322,
  33374874011, 33427251031, 33478906230, 33529839471, 33580050639, 33629539628, 33678306347, 33726350720, 33773672684, 33820272192,
  33866149208, 33911303709, 33955735686, 33999445141, 34042432088, 34084696551, 34126238567, 34167058182, 34207155453, 34246530447,
  34285183239, 34323113914, 34360322566, 34396809297, 34432574217, 34467617444, 34501939102, 34535539323, 34568418245, 34600576013,
  34632012777, 34662728694, 34692723924, 34721998633, 34750552991, 34778387172, 34805501354, 34831895719, 34857570457, 34882525769,
  34906761859, 34930278931, 34953077192, 34975156846, 34996518101, 35017161162, 35037086234, 35056293527, 35074783249, 35092555606,
  35109610802, 35125949037, 35141570509, 35156475412, 35170663938, 35184136274, 35196892604, 35208933105, 35220257951, 35230867309,
  35240761342, 35249940207, 35258404053, 35266153026, 35273187265, 35279506901, 35285112057, 35290002846, 35294179373, 35297641732,
  35300390009, 35302424278, 35303744602, 35304351032, 35304243608, 35303422358, 35301887296, 35299638423, 35296675727, 35292999182,
  35288608746, 35283504360, 35277685951, 35271153427, 35263906679, 35255945580, 35247269984, 35237879725, 35227774618, 35216954455,
  35205419007, 35193168022, 35180201225, 35166518316, 35152118969, 35137002832, 35121169526, 35104618642, 35087349743, 35069362360,
  35050655994, 35031230110, 35011084139, 34990217475, 34968629473, 34946319449, 34923286675, 34899530381, 34875049749, 34849843914,
  34823911960, 34797252915, 34769865750, 34741749377, 34712902642, 34683324322, 34653013121, 34621967665, 34590186495, 34557668059,
  34524410707, 34490412677, 34455672088, 34420186922, 34383955011, 34346974010, 34309241364, 34270759196, 34231529675, 34191554848,
  34150836601, 34109376867, 34067177542, 34024241205, 33980569075, 33936162978, 33891024703, 33845156002, 33798558590, 33751234144,
  33703184304, 33654410673, 33604914771, 33554698126, 33503762228, 33452108529, 33399738444, 33346653350, 33292854538, 33238343308,
  33183120924, 33127188609, 33070547549, 33013198841, 32955143593, 32896382874, 32836917714, 32776749103, 32715877992, 32654305292,
  32592031872, 32529058510, 32465385995, 32401015075, 32335946459, 32270180812, 32203718757, 32136561552, 32068710970, 32000167375,
  31930931204, 31861002732, 31790382192, 31719069889, 31647065964, 31574370512, 31500984313, 31426907363, 31352139610, 31276680955,
  31200531248, 31123690292, 31046157840, 30967933724, 30889017594, 30809409047, 30729107626, 30648112959, 30566424481, 30484041569,
  30400963688, 30317190101, 30232720454, 30147554035, 30061689921, 29975127127, 29887864603, 29799901235, 29711236002, 29621867655,
  29531794873, 29441016266, 29349530371, 29257335822, 29164431003, 29070814218, 28976483692, 28881437829, 28785674822, 28689192376,
  28591988523, 28494061109, 28395407710, 28296026120, 28195913686, 28095068049, 27993486296, 27891165699, 27788103329, 27684296120,
  27579740908, 27474434365, 27368372994, 27261553179, 27153971150, 27045622977, 26936504578, 26826611655, 26715939910, 26604484655,
  26492240991, 26379203799, 26265367725, 26150727162, 26035276241, 25919008802, 25801918383, 25683998193, 25565241174, 25445639770,
  25325186006, 25203871455, 25081687188, 24958623724, 24834670975, 24709818173, 24584053820, 24457365498, 24329739800, 24201162177,
  24071616731, 23941085975, 23809550470, 23676988371, 23543374767, 23408679962, 23273509508, 23137871328, 23001752043, 22865132669,
  22728021147, 22590414596, 22452403712, 22313814194, 22174726329, 22035137104, 21895043467, 21754442323, 21613330533, 21471704916,
  21329562245, 21186893345, 21043700804, 20899981254, 20755731277, 20610947406, 20465626122, 20319757662, 20173344599, 20026383252,
  19878869895, 19730800720, 19582165404, 19432966508, 19283200067, 19132862025, 18981948274, 18830454639, 18678376876, 18525710670,
  18372444706, 18218581457, 18064116385, 17909044871, 17753362216, 17597063637, 17440232041, 17282935806, 17124993594, 16966415017,
  16807179796, 16647282431, 16486732709, 16325509542, 16163607136, 16001114608, 15837930766, 15674049429, 15509464321, 15344169005,
  15178156924, 15011421402, 14843972736, 14675786763, 14506856362, 14337174217, 14166750883, 13995560680, 13823595817, 13650867003,
  13477347300, 13303085901, 13128035947, 12952169182, 12775476601, 12597948926, 12419576661, 12240370916, 12060300780, 11879355972,
  11697525950, 11514799835, 11331188937, 11146659243, 10961198897, 10774795710, 10587471423, 10399196887, 10209906719, 10019641468,
  9828374660, 9636069181, 9442750890, 9248359627, 9052930816, 8856390062, 8658758566, 8460007536, 8260116149, 8059068496,
  7856840303, 7653406092, 7448746967, 7242839293, 7035658570, 6827181074, 6617374494, 6406234794, 6193706643, 5979758212,
  5764355943, 5547464102, 5329044494, 5109057339, 4887459083, 4664204299, 4439243650, 4212535688, 3984008551, 3753600439,
  3521244324, 3286866685, 3050386832, 2811716339, 2570756645, 2327402190, 2081521879, 1832974748, 1581598693, 1327204129,
  1069568536, 808420252, 543427500, 274169813, 0]

private def c170_out : List Nat :=
[0, 190951349, 381294471, 571029301, 760155775, 948673830, 1136583404, 1323884437, 1510576870, 1696660644,
  1882135703, 2067001992, 2251259456, 2434908042, 2617947698, 2800378374, 2982200020, 3163412589, 3344016033, 3524010306,
  3703395363, 3882171162, 4060337659, 4237894814, 4414842586, 4591180936, 4766909827, 4942029221, 5116539083, 5290439378,
  5463730072, 5636411133, 5808482529, 5979944229, 6150796204, 6321038425, 6490670865, 6659693497, 6828106294, 6995909232,
  7163102287, 7329685435, 7495658653, 7661021920, 7825775214, 7989918515, 8153451803, 8316375058, 8478688262, 8640391397,
  8801484445, 8961967388, 9121840210, 9281102894, 9439755424, 9597797784, 9755229959, 9912051933, 10068263690, 10223865216,
  10378856496, 10533237514, 10687008255, 10840168704, 10992718846, 11144658665, 11295988145, 11446707270, 11596816023, 11746314388,
  11895202347, 12043479881, 12191146972, 12338203601, 12484649748, 12630485391, 12775710509, 12920325078, 13064329075, 13207722475,
  13350505251, 13492677375, 13634238819, 13775189552, 13915529542, 14055258755, 14194377155, 14332884705, 14470781366, 14608067096,
  14744741852, 14880805588, 15016258255, 15151099802, 15285330176, 15418949320, 15551957175, 15684353679, 15816138766, 15947312367,
  16077874409, 16207824815, 16337163506, 16465890397, 16594005399, 16721508418, 16848399357, 16974678112, 17100344575, 17225398632,
  17349840163, 17473669041, 17596885134, 17719488302, 17841478398, 17962855266, 18083618743, 18203768656, 18323304841, 18442227145,
  18560535425, 18678229553, 18795309407, 18911774877, 19027625859, 19142862258, 19257483989, 19371490974, 19484883143, 19597660434,
  19709822792, 19821370171, 19932302532, 20042619842, 20152322077, 20261409218, 20369881254, 20477738180, 20584979998, 20691606716,
  20797618348, 20903014913, 21007796438, 21111962956, 21215514505, 21318451129, 21420772876, 21522479800, 21623571961, 21724049422,
  21823912251, 21923160521, 22021794309, 22119813697, 22217218770, 22314009617, 22410186332, 22505749011, 22600697756, 22695032670,
  22788753862, 22881861442, 22974355523, 23066236221, 23157503659, 23248157958, 23338199242, 23427627638, 23516443275, 23604646284,
  23692236798, 23779214952, 23865580883, 23951334728, 24036476627, 24121006720, 24204925149, 24288232057, 24370927588, 24453011886,
  24534485095, 24615347361, 24695598830, 24775239647, 24854269958, 24932689908, 25010499643, 25087699308, 25164289046, 25240269002,
  25315639318, 25390400136, 25464551597, 25538093840, 25611027003, 25683351223, 25755066634, 25826173369, 25896671562, 25966561350,
  26035842867, 26104516245, 26172581613, 26240039096, 26306888816, 26373130891, 26438765436, 26503792565, 26568212387, 26632025007,
  26695230526, 26757829039, 26819820637, 26881205406, 26941983427, 27002154775, 27061719520, 27120677726, 27179029451, 27236774748,
  27293913662, 27350446234, 27406372496, 27461692476, 27516406195, 27570513666, 27624014896, 27676909882, 27729198614, 27780881073,
  27831957233, 27882427057, 27932290501, 27981547510, 28030198019, 28078241956, 28125679235, 28172509762, 28218733433, 28264350132,
  28309359730, 28353762089, 28397557056, 28440744467, 28483324146, 28525295901, 28566659529, 28607414811, 28647561515, 28687099393,
  28726028181, 28764347601, 28802057356, 28839157134, 28875646604, 28911525417, 28946793206, 28981449584, 29015494143, 29048926455,
  29081746070, 29113952517, 29145545299, 29176523896, 29206887761, 29236636322, 29265768979, 29294285102, 29322184030, 29349465073,
  29376127506, 29402170568, 29427593462, 29452395351, 29476575357, 29500132558, 29523065985, 29545374618, 29567057384, 29588113152,
  29608540727, 29628338845, 29647506167, 29666041269, 29683942633, 29701208631, 29717837503, 29733830717, 29749189720, 29763916303,
  29778012408, 29791479408, 29804318659, 29816531473, 29828119168, 29839083043, 29849424379, 29859144438, 29868244438, 29876725603,
  29884589140, 29891836236, 29898468059, 29904485733, 29909890335, 29914682978, 29918864810, 29922436852, 29925400076, 29927755549,
  29929504288, 29930647321, 29931185797, 29931120648, 29930452758, 29929183021, 29927312370, 29924841659, 29921771723, 29918103379,
  29913837424, 29908974634, 29903515798, 29897461683, 29890813008, 29883570471, 29875734781, 29867306627, 29858286741, 29848675771,
  29838474251, 29827682758, 29816301848, 29804332608, 29791775093, 29778629830, 29764897325, 29750578063, 29735672508, 29720181102,
  29704104268, 29687442405, 29670195857, 29652364981, 29633950111, 29614951561, 29595369621, 29575204559, 29554456584, 29533125920,
  29511212766, 29488717299, 29465639673, 29441979979, 29417738324, 29392914790, 29367509435, 29341522292, 29314953370, 29287802652,
  29260070097, 29231755597, 29202859059, 29173380363, 29143319364, 29112675890, 29081449741, 29049641206, 29017250975, 28984278667,
  28950723960, 28916586414, 28881865560, 28846560988, 28810672168, 28774198537, 28737140061, 28699496111, 28661266025, 28622449107,
  28583044628, 28543051825, 28502469899, 28461298118, 28419535611, 28377181470, 28334234749, 28290694571, 28246559912, 28201829708,
  28156502965, 28110578536, 28064055569, 28016932943, 27969209376, 27920883542, 27871954067, 27822419529, 27772278580, 27721529698,
  27670171310, 27618201789, 27565619454, 27512422701, 27458609734, 27404178699, 27349127680, 27293454901, 27237158424, 27180235938,
  27122685385, 27064504562, 27005691061, 26946242639, 26886156715, 26825430928, 26764062496, 26702048776, 26639386971, 26576074180,
  26512107422, 26447483594, 26382199458, 26316251686, 26249636829, 26182351315, 26114391452, 26045753380, 25976433238, 25906426861,
  25835729921, 25764337919, 25692246170, 25619449793, 25545943700, 25471722576, 25396780871, 25321112776, 25244712272, 25167572951,
  25089688078, 25011050563, 24931652924, 24851487248, 24770545144, 24688817692, 24606295398, 24522968053, 24438824673, 24353853381,
  24268041250, 24181374110, 24093836264, 24005410136, 23916075736, 23825809007, 23735154477, 23644110406, 23552736633, 23461060404,
  23368987298, 23276515512, 23183638957, 23090360058, 22996676956, 22902587771, 22808090602, 22713179142, 22617855842, 22522118741,
  22425965858, 22329395191, 22232400194, 22134974238, 22037124365, 21938857702, 21840153638, 21741005314, 21641429277, 21541418636,
  21440975930, 21340122848, 21238823615, 21137071087, 21034867756, 20932221049, 20829118761, 20725558462, 20621537684, 20517053949,
  20412104737, 20306692603, 20200814997, 20094464166, 19987637454, 19880337449, 19772561462, 19664317414, 19555591923, 19446366001,
  19336647587, 19226433798, 19115815327, 19004617870, 18892921710, 18780723832, 18668021181, 18554810658, 18441089122, 18326853388,
  18212100227, 18096820460, 17981016672, 17864685491, 17747823496, 17630427217, 17512493130, 17394011469, 17274984804, 17155409449,
  17035281675, 16914597669, 16793347106, 16671532541, 16549150005, 16426195438, 16302664728, 16178553696, 16053858093, 15928573599,
  15802688895, 15676206449, 15549121718, 15421430078, 15293126824, 15164207169, 15034754014, 14904835732, 14774270979, 14643069361,
  14511210593, 14378689169, 14245514871, 14111666603, 13977138566, 13842019870, 13706209316, 13569700716, 13432487787, 13294564084,
  13155923044, 13016557982, 12876479187, 12735662489, 12594100757, 12451786667, 12308730765, 12164907362, 12020308658, 11874945352,
  11728790496, 11581893272, 11434206811, 11285702846, 11136372360, 10986206064, 10835194450, 10683348615, 10530637635, 10377051215,
  10222578800, 10067209496, 9910954599, 9753780079, 9595674064, 9436624348, 9276652656, 9115729819, 8953790436, 8790875035,
  8626957123, 8461999563, 8296028192, 8128982826, 7960898864, 7791701884, 7621413060, 7450003571, 7277452564, 7103744096,
  6928853860, 6752756343, 6575432609, 6396858983, 6217010923, 6035864657, 5853387825, 5669576338, 5484374809, 5297751347,
  5109672328, 4920101946, 4729001929, 4536332411, 4342049745, 4146108403, 3948458934, 3749059765, 3547838892, 3344734359,
  3139678958, 2932598963, 2723413448, 2512033712, 2298360868, 2082288966, 1863686433, 1642411707, 1418301919, 1191166459,
  960781375, 726872857, 489105545, 247051811, 0]

private def c171_out : List Nat :=
[0, 187965409, 375331904, 562099461, 748268059, 933837677, 1118808295, 1303179893, 1486952453, 1670125958,
  1852700391, 2034675736, 2216051978, 2396829103, 2577007098, 2756585950, 2935565648, 3113946182, 3291727541, 3468909716,
  3645492699, 3821476482, 3996861058, 4171646422, 4345832568, 4519419491, 4692407187, 4864795653, 5036584887, 5207774887,
  5378365651, 5548357180, 5717749473, 5886542531, 6054736355, 6222330947, 6389326309, 6555722445, 6721519357, 6886717050,
  7051315527, 7215314793, 7378714853, 7541515712, 7703717376, 7865319850, 8026323140, 8186727252, 8346532193, 8505737969,
  8664344586, 8822352050, 8979760368, 9136569546, 9292779591, 9448390508, 9603402304, 9757814983, 9911628552, 10064843015,
  10217458377, 10369474641, 10520891812, 10671709892, 10821928884, 10971548790, 11120569611, 11268991347, 11416813998, 11564037562,
  11710662037, 11856687419, 12002113703, 12146940884, 12291168955, 12434797907, 12577827730, 12720258414, 12862089945, 13003322309,
  13143955490, 13283989469, 13423424227, 13562259742, 13700495989, 13838132942, 13975170573, 14111608851, 14247447742, 14382687209,
  14517327214, 14651367715, 14784808667, 14917650022, 15049891729, 15181533732, 15312575973, 15443018390, 15572860917, 15702103484,
  15830746015, 15958788432, 16086230651, 16213072583, 16339314134, 16464955204, 16589995688, 16714435475, 16838274448, 16961512481,
  17084149444, 17206185197, 17327619593, 17448452476, 17568683681, 17688313051, 17807340440, 17925765710, 18043588734, 18160809397,
  18277427593, 18393443222, 18508856194, 18623666426, 18737873843, 18851478377, 18964479969, 19076878566, 19188674122, 19299866598,
  19410455962, 19520442190, 19629825263, 19738605168, 19846781898, 19954355454, 20061325842, 20167693073, 20273457164, 20378618137,
  20483176021, 20587130850, 20690482664, 20793231507, 20895377427, 20996920478, 21097860718, 21198198210, 21297933019, 21397065217,
  21495594878, 21593522080, 21690846905, 21787569438, 21883689768, 21979207988, 22074124193, 22168438482, 22262150956, 22355261720,
  22447770881, 22539678547, 22630984833, 22721689853, 22811793723, 22901296561, 22990198488, 23078499625, 23166200095, 23253300024,
  23339799538, 23425698765, 23510997833, 23595696872, 23679796012, 23763295384, 23846195120, 23928495352, 24010196212, 24091297833,
  24171800347, 24251703887, 24331008585, 24409714573, 24487821981, 24565330941, 24642241582, 24718554033, 24794268422, 24869384875,
  24943903518, 25017824475, 25091147867, 25163873815, 25236002438, 25307533852, 25378468174, 25448805524, 25518546020, 25587689776,
  25656236904, 25724187511, 25791541701, 25858299576, 25924461231, 25990026762, 26054996261, 26119369814, 26183147503, 26246329405,
  26308915592, 26370906131, 26432301084, 26493100507, 26553304450, 26612912959, 26671926072, 26730343822, 26788166236, 26845393334,
  26902025128, 26958061627, 27013502832, 27068348737, 27122599328, 27176254582, 27229314469, 27281778950, 27333647979, 27384921499,
  27435599445, 27485681742, 27535168306, 27584059042, 27632353847, 27680052605, 27727155191, 27773661470, 27819571293, 27864884500,
  27909600920, 27953720368, 27997242647, 28040167546, 28082494842, 28124224296, 28165355655, 28205888652, 28245823003, 28285158410,
  28323894557, 28362031112, 28399567725, 28436504028, 28472839633, 28508574135, 28543707107, 28578238102, 28612166652, 28645492267,
  28678214432, 28710332608, 28741846231, 28772754711, 28803057430, 28832753741, 28861842967, 28890324399, 28918197297, 28945460884,
  28972114346, 28998156832, 29023587448, 29048405258, 29072609277, 29096198473, 29119171759, 29141527991, 29163265963, 29184384399,
  29204881949, 29224757180, 29244008564, 29262634466, 29280633121, 29298005939, 29314754312, 29330879613, 29346383559, 29361268014,
  29375534280, 29389183641, 29402217337, 29414636616, 29426442707, 29437636822, 29448220153, 29458193849, 29467559067, 29476316946,
  29484468606, 29492015148, 29498957630, 29505297064, 29511034498, 29516171015, 29520707571, 29524645077, 29527984534, 29530726899,
  29532873136, 29534424332, 29535381357, 29535745036, 29535516202, 29534695727, 29533284406, 29531283017, 29528692317, 29525513045,
  29521745921, 29517391676, 29512451021, 29506924618, 29500813110, 29494117150, 29486837373, 29478974455, 29470528992, 29461501463,
  29451892393, 29441702285, 29430932170, 29419582055, 29407652415, 29395143705, 29382056359, 29368390792, 29354147396, 29339326543,
  29323928585, 29307953817, 29291402547, 29274275063, 29256571630, 29238292492, 29219437870, 29200007928, 29180002843, 29159422770,
  29138267840, 29116538163, 29094233786, 29071354772, 29047901160, 29023872965, 28999270178, 28974092766, 28948340670, 28922013807,
  28895112028, 28867635200, 28839583164, 28810955734, 28781752698, 28751973818, 28721619342, 28690689915, 28659185119, 28627104595,
  28594447866, 28561214427, 28527403833, 28493015517, 28458048883, 28422503858, 28386379779, 28349675950, 28312391642, 28274526094,
  28236078509, 28197048058, 28157433974, 28117235356, 28076451265, 28035080726, 27993122829, 27950576522, 27907440711, 27863714372,
  27819396330, 27774485704, 27728981343, 27682881939, 27636186139, 27588892542, 27540999701, 27492506242, 27443410618, 27393711230,
  27343406428, 27292494508, 27240973841, 27188842609, 27136098936, 27082740884, 27028766654, 26974174288, 26918961455, 26863126077,
  26806665931, 26749578591, 26691861796, 26633512947, 26574529666, 26514909155, 26454648754, 26393745653, 26332196934, 26269999604,
  26207150545, 26143646508, 26079484153, 26014660020, 25949170526, 25883011971, 25816180486, 25748672201, 25680482946, 25611608387,
  25542044020, 25471785157, 25400826915, 25329164205, 25256791713, 25183703890, 25109894930, 25035358819, 24960089155, 24884079213,
  24807321913, 24729809786, 24651534933, 24572488983, 24492663035, 24412047621, 24330632559, 24248406898, 24165358799, 24081475378,
  23996742516, 23911144576, 23824664050, 23737281033, 23648971575, 23560276047, 23471192718, 23381719848, 23291917276, 23201812248,
  23111310343, 23020409757, 22929104403, 22837396705, 22745284804, 22652766819, 22559840851, 22466500592, 22372748493, 22278582593,
  22184000911, 22089001445, 21993577649, 21897722894, 21801444222, 21704748760, 21607615897, 21510038774, 21412033938, 21313594498,
  21214722993, 21115441112, 21015713080, 20915531753, 20814899623, 20713824117, 20612293030, 20510303932, 20407854355, 20304941821,
  20201563810, 20097722877, 19993416472, 19888636842, 19783381331, 19677652527, 19571447741, 19464774894, 19357620603, 19249965882,
  19141818669, 19033176081, 18924128811, 18814502555, 18704377596, 18593750919, 18482619469, 18370980147, 18258829812, 18146165279,
  18032983319, 17919274753, 17805042166, 17690282186, 17574991392, 17459166313, 17342803427, 17225892967, 17108437503, 16990433349,
  16871876776, 16752763971, 16633084609, 16512841245, 16392029910, 16270646544, 16148687035, 16026147204, 15903022802, 15779309509,
  15654996006, 15530084761, 15404571231, 15278450792, 15151718739, 15024370285, 14896488331, 14768141250, 14639147697, 14509517280,
  14379229713, 14248279490, 14116676393, 13984399326, 13851442490, 13717894995, 13583655642, 13448718243, 13313076515, 13176724013,
  13039654174, 12901860313, 12763352719, 12624107222, 12484116691, 12343373802, 12201889101, 12059636899, 11916609396, 11772817291,
  11628233635, 11482907612, 11336792352, 11189859588, 11042100303, 10893505208, 10744064795, 10593790161, 10442650382, 10290635163,
  10137733949, 9983935846, 9829252149, 9673648830, 9517114016, 9359635501, 9201235010, 9041883374, 8881515192, 8720170992,
  8557824281, 8394437922, 8230037752, 8064563587, 7898050826, 7730425047, 7561707424, 7391869136, 7220889330, 7048752063,
  6875433028, 6700906712, 6525154179, 6348151754, 6169874895, 5990299830, 5809394199, 5627153913, 5443523585, 5258471324,
  5071963506, 4883964325, 4694435508, 4503337191, 4310625726, 4116255585, 3920177317, 3722349349, 3522699677, 3321166345,
  3117682145, 2912173351, 2704559037, 2494750502, 2282648859, 2068148158, 1851116826, 1631413301, 1408874713, 1183310454,
  954496571, 722159254, 485963143, 245480610, 0]

private def c172_m0 : List Nat :=
[0, 185716105, 370840097, 555371984, 739311774, 922659475, 1105415098, 1287578652, 1469150148, 1650129597,
  1830517011, 2010312404, 2189515788, 2368127178, 2546146588, 2723574033, 2900409530, 3076653094, 3252304743, 3427364494,
  3601832365, 3775708375, 3948992542, 4121684887, 4293785429, 4465294189, 4636211189, 4806536449, 4976269992, 5145411840,
  5313962016, 5481920543, 5649287445, 5816062745, 5982246467, 6147838636, 6312839277, 6477248414, 6641066072, 6804292277,
  6966927053, 7128970426, 7290422421, 7451283064, 7611552380, 7771230394, 7930317132, 8088812618, 8246716877, 8404029934,
  8560751813, 8716882539, 8872422135, 9027370624, 9181728029, 9335494373, 9488669677, 9641253963, 9793247251, 9944649561,
  10095460913, 10245681325, 10395310814, 10544349397, 10692797090, 10840653908, 10987919864, 11134594970, 11280679238, 11426172677,
  11571075296, 11715387103, 11859108102, 12002238298, 12144777693, 12286726288, 12428084082, 12568851071, 12709027251, 12848612614,
  12987607151, 13126010851, 13263823700, 13401045681, 13537676775, 13673716960, 13809166212, 13944024504, 14078291805, 14211968082,
  14345053298, 14477547413, 14609450382, 14740762158, 14871482690, 15001611921, 15131149792, 15260096239, 15388451193, 15516214580,
  15643386321, 15769966332, 15895954524, 16021350801, 16146155061, 16270367196, 16393987092, 16517014626, 16639449668, 16761292081,
  16882541718, 17003198423, 17123262049, 17242732457, 17361609518, 17479893110, 17597583122, 17714679453, 17831182012, 17947090714,
  18062405482, 18177126246, 18291252943, 18404785518, 18517723922, 18630068114, 18741818058, 18852973725, 18963535093, 19073502146,
  19182874873, 19291653270, 19399837338, 19507427084, 19614422521, 19720823666, 19826630542, 19931843176, 20036461602, 20140485858,
  20243915989, 20346752041, 20448994067, 20550642123, 20651696270, 20752156572, 20852023097, 20951295917, 21049975108, 21148060748,
  21245552919, 21342451707, 21438757200, 21534469490, 21629588670, 21724114838, 21818048095, 21911388542, 22004136283, 22096291425,
  22187854079, 22278824356, 22369202369, 22458988231, 22548182059, 22636783969, 22724794081, 22812212514, 22899039390, 22985274830,
  23070918958, 23155971896, 23240433769, 23324304702, 23407584819, 23490274245, 23572373106, 23653881526, 23734799630, 23815127543,
  23894865389, 23974013291, 24052571371, 24130539752, 24207918554, 24284707898, 24360907902, 24436518683, 24511540356, 24585973035,
  24659816833, 24733071860, 24805738223, 24877816029, 24949305384, 25020206398, 25090519177, 25160243825, 25229380441, 25297929122,
  25365889960, 25433263044, 25500048459, 25566246289, 25631856613, 25696879505, 25761315035, 25825163268, 25888424263, 25951098075,
  26013184752, 26074684339, 26135596873, 26195922387, 26255660906, 26314812450, 26373377033, 26431354661, 26488745335, 26545549049,
  26601765792, 26657395543, 26712438275, 26766893953, 26820762533, 26874043963, 26926738182, 26978845121, 27030364701, 27081296833,
  27131641420, 27181398355, 27230567519, 27279148784, 27327142012, 27374547053, 27421363746, 27467591917, 27513231382, 27558281942,
  27602743387, 27646615493, 27689898023, 27732590725, 27774693334, 27816205569, 27857127134, 27897457717, 27937196991, 27976344610,
  28014900212, 28052863416, 28090233823, 28127011014, 28163194551, 28198783976, 28233778808, 28268178545, 28301982661, 28335190607,
  28367801807, 28399815660, 28431231538, 28462048783, 28492266708, 28521884595, 28550901693, 28579317217, 28607130344, 28634340214,
  28660945925, 28686946532, 28712341045, 28737128423, 28761307574, 28784877347, 28807836531, 28830183846, 28851917938, 28873037370,
  28893540613, 28913426032, 28932691861, 28951339468, 28969370202, 28986785395, 29003586362, 29019774756, 29035352381, 29050320480,
  29064680279, 29078432961, 29091579717, 29104121719, 29116060123, 29127396066, 29138130642, 29148264952, 29157800081, 29166737096,
  29175077044, 29182820930, 29189969714, 29196524391, 29202485992, 29207855422, 29212633541, 29216821300, 29220419605, 29223429371,
  29225851634, 29227687215, 29228936890, 29229601444, 29229681702, 29229178412, 29228092304, 29226424089, 29224174459, 29221344089,
  29217933664, 29213943850, 29209375264, 29204228504, 29198504181, 29192202884, 29185325247, 29177871822, 29169843047, 29161239404,
  29152061354, 29142309885, 29131984964, 29121087026, 29109616485, 29097573735, 29084959151, 29071773086, 29058015874, 29043687826,
  29028789200, 29013320267, 28997281276, 28980672455, 28963494011, 28945746128, 28927428934, 28908542570, 28889087156, 28869062788,
  28848469540, 28827307425, 28805576472, 28783276686, 28760408048, 28736970516, 28712964023, 28688388479, 28663243768, 28637529710,
  28611246139, 28584392865, 28556969672, 28528976318, 28500412533, 28471278532, 28441574927, 28411301270, 28380457173, 28349042132,
  28317055613, 28284497144, 28251366131, 28217661951, 28183384502, 28148533095, 28113107008, 28077105487, 28040527746, 28003372964,
  27965640286, 27927328923, 27888437949, 27848966403, 27808913285, 27768277664, 27727058465, 27685254573, 27642864941, 27599888374,
  27556323967, 27512170550, 27467426794, 27422091326, 27376162727, 27329639530, 27282520343, 27234803600, 27186487687, 27137570935,
  27088051623, 27037928106, 26987198550, 26935861062, 26883913691, 26831354622, 26778181881, 26724393127, 26669986266, 26614959063,
  26559309080, 26503034044, 26446131345, 26388598594, 26330432983, 26271631843, 26212192354, 26152111590, 26091386550, 26030014109,
  25967991012, 25905313913, 25841979348, 25777983729, 25713323352, 25647994346, 25581992839, 25515314659, 25447955473, 25379910778,
  25311175888, 25241745924, 25171615801, 25100780211, 25029233613, 24956970209, 24883983994, 24810268579, 24735817252, 24660622949,
  24584678220, 24507975185, 24430505497, 24352260280, 24273230096, 24193404795, 24112773464, 24031324306, 23949044485, 23865919937,
  23781935089, 23697072507, 23611312373, 23524630848, 23437564958, 23350112998, 23262273237, 23174043935, 23085484931, 22996623471,
  22907365134, 22817708117, 22727646331, 22637182201, 22546313868, 22455039452, 22363357052, 22271260361, 22178751830, 22085829498,
  21992491384, 21898735486, 21804555258, 21709944071, 21614908967, 21519457073, 21423567778, 21327234223, 21230472955, 21133277083,
  21035649146, 20937610834, 20839126371, 20740188612, 20640800050, 20540968112, 20440680593, 20339935064, 20238729055, 20137060089,
  20034925646, 19932328281, 19829265445, 19725729384, 19621717442, 19517232206, 19412270989, 19306841710, 19200930988, 19094519835,
  18987616191, 18880217171, 18772413469, 18664030781, 18555149390, 18445766282, 18335878400, 18225482646, 18114575880, 18003154916,
  17891216524, 17778751527, 17665762508, 17552246096, 17438198870, 17323617360, 17208498042, 17092831151, 16976619255, 16859858669,
  16742545664, 16624676427, 16506240633, 16387240837, 16267673070, 16147533273, 16026817333, 15905521070, 15783640236, 15661170511,
  15538100576, 15414432899, 15290162937, 15165286066, 15039797581, 14913692695, 14787054310, 14659950797, 14532200813, 14403813964,
  14274769966, 14145063312, 14014703783, 13883670285, 13751957018, 13619653092, 13486657307, 13352963477, 13218565317, 13083456383,
  12947630112, 12811079819, 12673815793, 12535813864, 12397066902, 12257567582, 12117326450, 11976317816, 11834533881, 11691985344,
  11548645257, 11404562802, 11259691110, 11114001914, 10967486198, 10820134672, 10671937827, 10522906761, 10373010550, 10222238899,
  10070581253, 9918026718, 9764586590, 9610226839, 9454935593, 9298700647, 9141543725, 8983435658, 8824311045, 8664210414,
  8503107271, 8340964481, 8177807879, 8013577282, 7848308089, 7681925878, 7514451823, 7345857103, 7176120865, 7005227167,
  6833151701, 6659868953, 6485359989, 6309601133, 6132567842, 5954236345, 5774574283, 5593577566, 5411190806, 5227382113,
  5042117863, 4855362250, 4667077002, 4477222254, 4285754358, 4092627786, 3897793086, 3701208686, 3502802582, 3302512818,
  3100272186, 2896006960, 2689636214, 2481071247, 2270213173, 2056956040, 1841168276, 1622708320, 1401413301, 1177092611,
  949522296, 718428547, 483476005, 244237041, 0]

private def c172_out : List Nat :=
[0, 185706860, 370821636, 555344335, 739274965, 922613535, 1105360055, 1287514535, 1469076986, 1650047420,
  1830425849, 2010212285, 2189406743, 2368009236, 2546019779, 2723438388, 2900265078, 3076499866, 3252142769, 3427193805,
  3601652992, 3775520349, 3948795895, 4121479649, 4293571632, 4465071865, 4635980369, 4806297165, 4976022276, 5145155724,
  5313697532, 5481647724, 5649006323, 5815773353, 5981948838, 6147532803, 6312525272, 6476926271, 6640735824, 6803953957,
  6966580695, 7128616064, 7290060089, 7450912795, 7611174208, 7770844353, 7929923256, 8088410942, 8246307435, 8403612760,
  8560326942, 8716450005, 8871981973, 9026922869, 9181272716, 9335031537, 9488199354, 9640776188, 9792762059, 9944156988,
  10094960994, 10245174096, 10394796311, 10543827656, 10692268147, 10840117798, 10987376623, 11134044635, 11280121845, 11425608263,
  11570503897, 11714808755, 11858522843, 12001646164, 12144178721, 12286120515, 12427471544, 12568231806, 12708401296, 12847980006,
  12986967927, 13125365048, 13263171355, 13400386832, 13537011459, 13673045215, 13808488076, 13943340015, 14077601001, 14211271000,
  14344349976, 14476837888, 14608734693, 14740040343, 14870754786, 15000877967, 15130409827, 15259350301, 15387699320, 15515456810,
  15642622693, 15769196885, 15895179296, 16020569830, 16145368386, 16269574856, 16393189125, 16516211071, 16638640564, 16760477467,
  16881721632, 17002372904, 17122431136, 17241896190, 17360767935, 17479046250, 17596731024, 17713822157, 17830319557, 17946223139,
  18061532826, 18176248548, 18290370243, 18403897855, 18516831336, 18629170643, 18740915742, 18852066603, 18962623204, 19072585529,
  19181953568, 19290727316, 19398906775, 19506491951, 19613482857, 19719879511, 19825681935, 19930890157, 20035504210, 20139524133,
  20242949969, 20345781766, 20448019577, 20549663457, 20650713467, 20751169672, 20851032139, 20950300940, 21048976151, 21147057851,
  21244546121, 21341441047, 21437742718, 21533451224, 21628566660, 21723089124, 21817018715, 21910355535, 22003099689, 22095251283,
  22186810428, 22277777235, 22368151816, 22457934285, 22547124759, 22635723354, 22723730190, 22811145386, 22897969063, 22984201344,
  23069842351, 23154892207, 23239351036, 23323218963, 23406496113, 23489182611, 23571278582, 23652784151, 23733699442, 23814024581,
  23893759691, 23972904895, 24051460316, 24129426075, 24206802294, 24283589092, 24359786588, 24435394899, 24510414141, 24584844427,
  24658685869, 24731938577, 24804602660, 24876678223, 24948165373, 25019064219, 25089374868, 25159097423, 25228231984, 25296778646,
  25364737503, 25432108643, 25498892151, 25565088111, 25630696602, 25695717698, 25760151469, 25823997980, 25887257290, 25949929453,
  26012014518, 26073512530, 26134423526, 26194747537, 26254484590, 26313634705, 26372197894, 26430174165, 26487563517, 26544365946,
  26600581439, 26656209977, 26711251532, 26765706068, 26819573542, 26872853901, 26925547085, 26977653024, 27029171640, 27080102843,
  27130446537, 27180202613, 27229370954, 27277951431, 27325943905, 27373348228, 27420164237, 27466391759, 27512030609, 27557080589,
  27601541488, 27645413083, 27688695136, 27731387396, 27773489597, 27815001458, 27855922683, 27896252960, 27935991962, 27975139343,
  28013694740, 28051657773, 28089028042, 28125805129, 28161988596, 28197577983, 28232572811, 28266972577, 28300776756, 28333984797,
  28366596126, 28398610140, 28430026212, 28460843684, 28491061868, 28520680047, 28549697469, 28578113349, 28605926865, 28633137156,
  28659743320, 28685744412, 28711139442, 28735927369, 28760107101, 28783677487, 28806637315, 28828985305, 28850720104, 28871840275,
  28892344288, 28912230508, 28931497169, 28950145639, 28968177267, 28985593385, 29002395307, 29018584686, 29034163326, 29049132470,
  29063493343, 29077247129, 29090395018, 29102938183, 29114877779, 29126214942, 29136950767, 29147086355, 29156622791, 29165561140,
  29173902451, 29181647728, 29188797930, 29195354053, 29201317127, 29206688057, 29211467703, 29215657016, 29219256902, 29222268275,
  29224692171, 29226529412, 29227780773, 29228447040, 29228529036, 29228027510, 29226943191, 29225276790, 29223029000, 29220200495,
  29216791960, 29212804061, 29208237414, 29203092618, 29197370283, 29191070999, 29184195399, 29176744035, 29168717344, 29160115808,
  29150939890, 29141190576, 29130867833, 29119972096, 29108503779, 29096463277, 29083850963, 29070667191, 29056912294, 29042586583,
  29027690316, 29012223764, 28996187176, 28979580780, 28962404782, 28944659368, 28926344664, 28907460812, 28888007930, 28867986115,
  28847395441, 28826235921, 28804507584, 28782210434, 28759344453, 28735909598, 28711905802, 28687332975, 28662191001, 28636479700,
  28610198906, 28583348429, 28555928052, 28527937533, 28499376603, 28470245477, 28440544765, 28410274020, 28379432854, 28348020763,
  28316037213, 28283481731, 28250353723, 28216652566, 28182378159, 28147529811, 28112106802, 28076108377, 28039533749, 28002382098,
  27964652569, 27926344373, 27887456583, 27847988238, 27807938339, 27767305954, 27726090007, 27684289384, 27641903038, 27598929773,
  27555368685, 27511218603, 27466478199, 27421146099, 27375220884, 27328701088, 27281585317, 27233872007, 27185559542, 27136646254,
  27087130422, 27037010400, 26986284354, 26934950392, 26883006562, 26830451049, 26777281880, 26723496712, 26669093452, 26614069865,
  26558423513, 26502152123, 26445253085, 26387724009, 26329562087, 26270764651, 26211328879, 26151251847, 26090530553, 26029161872,
  25967142550, 25904469239, 25841138475, 25777146671, 25712490123, 25647164959, 25581167308, 25514492997, 25447137693, 25379096894,
  25310365913, 25240939871, 25170813683, 25099982041, 25028439403, 24956179972, 24883197743, 24809486327, 24735039011, 24659848732,
  24583908039, 24507209053, 24429743425, 24351502281, 24272476181, 24192654977, 24112027755, 24030582718, 23948307030, 23865186627,
  23781205935, 23696347521, 23610591567, 23523914232, 23436852533, 23349404764, 23261569194, 23173344083, 23084789270, 22995932001,
  22906677855, 22817025029, 22726967434, 22636507495, 22545643353, 22454373128, 22362694919, 22270602419, 22178098079, 22085179938,
  21991846015, 21898094308, 21803918271, 21709311275, 21614280362, 21518832659, 21422947555, 21326618191, 21229861114, 21132669433,
  21035045687, 20937011565, 20838531292, 20739597724, 20640213353, 20540385606, 20440102278, 20339360939, 20238159121, 20136494346,
  20034364094, 19931770920, 19828712274, 19725180403, 19621172651, 19516691606, 19411734580, 19306309492, 19200402961, 19093995999,
  18987096546, 18879701717, 18771902206, 18663523709, 18554646509, 18445267591, 18335383900, 18224992337, 18114089761, 18002672987,
  17890738786, 17778277979, 17665293151, 17551780930, 17437737895, 17323160576, 17208045449, 17092382748, 16976175043, 16859418648,
  16742109834, 16624244788, 16505813185, 16386817580, 16267254004, 16147118397, 16026406647, 15905114575, 15783237932, 15660772398,
  15537706654, 15414043168, 15289777397, 15164904717, 15039420423, 14913319728, 14786685533, 14659586211, 14531840418, 14403457760,
  14274417952, 14144715488, 14014360150, 13883330842, 13751621765, 13619322029, 13486330435, 13352640795, 13218246826, 13083142083,
  12947320003, 12810773901, 12673514066, 12535516328, 12396773556, 12257278426, 12117041484, 11976037041, 11834257297, 11691712951,
  11548377055, 11404298791, 11259431290, 11113746285, 10967234759, 10819887424, 10671694770, 10522667895, 10372775875, 10222008415,
  10070354960, 9917804616, 9764368679, 9610013119, 9454726064, 9298495308, 9141342576, 8983238699, 8824118276, 8664021835,
  8502922883, 8340784283, 8177631872, 8013405466, 7848140464, 7681762444, 7514292580, 7345702051, 7175970004, 7005080496,
  6833009220, 6659730663, 6485225889, 6309471223, 6132442123, 5954114817, 5774456945, 5593464418, 5411081849, 5227277347,
  5042017288, 4855265866, 4666984809, 4477134251, 4285670545, 4092548163, 3897717654, 3701137445, 3502735532, 3302449959,
  3100213518, 2895952483, 2689585928, 2481025152, 2270171268, 2056918326, 1841134753, 1622678987, 1401388159, 1177071659,
  949505535, 718415977, 483467625, 244232851, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 624 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 494 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 103883442 104688740 1000000 tailC_130_1024 494 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 345752735911 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    345752735911 * 805298 ^ 120 ≤ 2 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 624, (runPrimalTours 624 130 1024 120 (gsInitList180 624)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 624) (b := 130) (epsP := 1024) (s_sub_b := 494) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 103883442) (bp := 104688740) (p := 805298) (q := 1000000)
    (D := 1000000000) (A := 345752735911) (B := 2) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 624 170 44000 7 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 454) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 624 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 453) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 624 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 452) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 624 172 44000 4 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 452) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 624 172 44000 18 c171_out = c172_out := by
  have ha0 : runPrimalTours 624 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 624 172 44000 18 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 624 172 44000 t c171_out) (show (18 : Nat) = 14 + 4 from rfl)).trans
      ((runPrimalTours_add 624 172 44000 14 4 c171_out).trans
        ((congrArg (runPrimalTours 624 172 44000 4) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 624 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 624 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 185705128 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 624 W14_D_FIN W14_EPS_172 (runCone 624 w14OuterCone c172_out) = 185705128 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 185705128 D24 (2532670 * 2532670) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 624 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 624 624 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 624 624 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 624, (gsSchedUQ24_180 624 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 624 w14OuterStages = (runPrimalTours 624 172 W14_EPS_172 18 (runPrimalTours 624 171 W14_EPS_172 3 (runPrimalTours 624 170 W14_EPS_172 7 (runPrimalTours 624 130 W14_EPS_PRE 120 (gsInitList180 624))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 624 w14OuterStages = (runPrimalTours 624 172 44000 18 (runPrimalTours 624 171 44000 3 (runPrimalTours 624 170 44000 7 (runPrimalTours 624 130 1024 120 (gsInitList180 624))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 624, (runPrimalTours 624 170 44000 7 (runPrimalTours 624 130 1024 120 (gsInitList180 624))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h_stage0_le r hr
  have h2 : ∀ r ≤ 624, (runPrimalTours 624 171 44000 3 (runPrimalTours 624 170 44000 7 (runPrimalTours 624 130 1024 120 (gsInitList180 624)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 18 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 624 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 624) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 624) (le_refl 624)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 624) (le_refl 624)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 185705128 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 624 W14_D_FIN W14_EPS_172
            (runCone 624 w14OuterCone (gsSchedUQ24_180 624 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 624 W14_D_FIN W14_EPS_172 (runCone 624 w14OuterCone c172_out) := hmono_n
      _ = 185705128 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((185705128 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2532670 * 2532670 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
