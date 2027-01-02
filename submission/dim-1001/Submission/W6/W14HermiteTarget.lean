import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 1001` Hermite Multiplier (`gamma = 72740005 / 10000 = 7274.000500`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 170x23 -> 171x4` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `298367832` (`gamma_exact = 7273.946855 <= 7274.000500`).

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
def W14_GAMMA_NUM : Nat := 72740005
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 170 23 W14_EPS_172
  , .primal 171 4 W14_EPS_172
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
[0, 2525888000, 5046724224, 7562508672, 10073241344, 12578922240, 15079551360, 17575128704, 20065654272, 22551128064,
  25031550080, 27506920320, 29977238784, 32442505472, 34902720384, 37357883520, 39807994880, 42253054464, 44693062272, 47128018304,
  49557922560, 51982775040, 54402575744, 56817324672, 59227021824, 61631667200, 64031260800, 66425802624, 68815292672, 71199730944,
  73579117440, 75953452160, 78322735104, 80686966272, 83046145664, 85400273280, 87749349120, 90093373184, 92432345472, 94766265984,
  97095134720, 99418951680, 101737716864, 104051430272, 106360091904, 108663701760, 110962259840, 113255766144, 115544220672, 117827623424,
  120105974400, 122379273600, 124647521024, 126910716672, 129168860544, 131421952640, 133669992960, 135912981504, 138150918272, 140383803264,
  142611636480, 144834417920, 147052147584, 149264825472, 151472451584, 153675025920, 155872548480, 158065019264, 160252438272, 162434805504,
  164612120960, 166784384640, 168951596544, 171113756672, 173270865024, 175422921600, 177569926400, 179711879424, 181848780672, 183980630144,
  186107427840, 188229173760, 190345867904, 192457510272, 194564100864, 196665639680, 198762126720, 200853561984, 202939945472, 205021277184,
  207097557120, 209168785280, 211234961664, 213296086272, 215352159104, 217403180160, 219449149440, 221490066944, 223525932672, 225556746624,
  227582508800, 229603219200, 231618877824, 233629484672, 235635039744, 237635543040, 239630994560, 241621394304, 243606742272, 245587038464,
  247562282880, 249532475520, 251497616384, 253457705472, 255412742784, 257362728320, 259307662080, 261247544064, 263182374272, 265112152704,
  267036879360, 268956554240, 270871177344, 272780748672, 274685268224, 276584736000, 278479152000, 280368516224, 282252828672, 284132089344,
  286006298240, 287875455360, 289739560704, 291598614272, 293452616064, 295301566080, 297145464320, 298984310784, 300818105472, 302646848384,
  304470539520, 306289178880, 308102766464, 309911302272, 311714786304, 313513218560, 315306599040, 317094927744, 318878204672, 320656429824,
  322429603200, 324197724800, 325960794624, 327718812672, 329471778944, 331219693440, 332962556160, 334700367104, 336433126272, 338160833664,
  339883489280, 341601093120, 343313645184, 345021145472, 346723593984, 348420990720, 350113335680, 351800628864, 353482870272, 355160059904,
  356832197760, 358499283840, 360161318144, 361818300672, 363470231424, 365117110400, 366758937600, 368395713024, 370027436672, 371654108544,
  373275728640, 374892296960, 376503813504, 378110278272, 379711691264, 381308052480, 382899361920, 384485619584, 386066825472, 387642979584,
  389214081920, 390780132480, 392341131264, 393897078272, 395447973504, 396993816960, 398534608640, 400070348544, 401601036672, 403126673024,
  404647257600, 406162790400, 407673271424, 409178700672, 410679078144, 412174403840, 413664677760, 415149899904, 416630070272, 418105188864,
  419575255680, 421040270720, 422500233984, 423955145472, 425405005184, 426849813120, 428289569280, 429724273664, 431153926272, 432578527104,
  433998076160, 435412573440, 436822018944, 438226412672, 439625754624, 441020044800, 442409283200, 443793469824, 445172604672, 446546687744,
  447915719040, 449279698560, 450638626304, 451992502272, 453341326464, 454685098880, 456023819520, 457357488384, 458686105472, 460009670784,
  461328184320, 462641646080, 463950056064, 465253414272, 466551720704, 467844975360, 469133178240, 470416329344, 471694428672, 472967476224,
  474235472000, 475498416000, 476756308224, 478009148672, 479256937344, 480499674240, 481737359360, 482969992704, 484197574272, 485420104064,
  486637582080, 487850008320, 489057382784, 490259705472, 491456976384, 492649195520, 493836362880, 495018478464, 496195542272, 497367554304,
  498534514560, 499696423040, 500853279744, 502005084672, 503151837824, 504293539200, 505430188800, 506561786624, 507688332672, 508809826944,
  509926269440, 511037660160, 512143999104, 513245286272, 514341521664, 515432705280, 516518837120, 517599917184, 518675945472, 519746921984,
  520812846720, 521873719680, 522929540864, 523980310272, 525026027904, 526066693760, 527102307840, 528132870144, 529158380672, 530178839424,
  531194246400, 532204601600, 533209905024, 534210156672, 535205356544, 536195504640, 537180600960, 538160645504, 539135638272, 540105579264,
  541070468480, 542030305920, 542985091584, 543934825472, 544879507584, 545819137920, 546753716480, 547683243264, 548607718272, 549527141504,
  550441512960, 551350832640, 552255100544, 553154316672, 554048481024, 554937593600, 555821654400, 556700663424, 557574620672, 558443526144,
  559307379840, 560166181760, 561019931904, 561868630272, 562712276864, 563550871680, 564384414720, 565212905984, 566036345472, 566854733184,
  567668069120, 568476353280, 569279585664, 570077766272, 570870895104, 571658972160, 572441997440, 573219970944, 573992892672, 574760762624,
  575523580800, 576281347200, 577034061824, 577781724672, 578524335744, 579261895040, 579994402560, 580721858304, 581444262272, 582161614464,
  582873914880, 583581163520, 584283360384, 584980505472, 585672598784, 586359640320, 587041630080, 587718568064, 588390454272, 589057288704,
  589719071360, 590375802240, 591027481344, 591674108672, 592315684224, 592952208000, 593583680000, 594210100224, 594831468672, 595447785344,
  596059050240, 596665263360, 597266424704, 597862534272, 598453592064, 599039598080, 599620552320, 600196454784, 600767305472, 601333104384,
  601893851520, 602449546880, 603000190464, 603545782272, 604086322304, 604621810560, 605152247040, 605677631744, 606197964672, 606713245824,
  607223475200, 607728652800, 608228778624, 608723852672, 609213874944, 609698845440, 610178764160, 610653631104, 611123446272, 611588209664,
  612047921280, 612502581120, 612952189184, 613396745472, 613836249984, 614270702720, 614700103680, 615124452864, 615543750272, 615957995904,
  616367189760, 616771331840, 617170422144, 617564460672, 617953447424, 618337382400, 618716265600, 619090097024, 619458876672, 619822604544,
  620181280640, 620534904960, 620883477504, 621226998272, 621565467264, 621898884480, 622227249920, 622550563584, 622868825472, 623182035584,
  623490193920, 623793300480, 624091355264, 624384358272, 624672309504, 624955208960, 625233056640, 625505852544, 625773596672, 626036289024,
  626293929600, 626546518400, 626794055424, 627036540672, 627273974144, 627506355840, 627733685760, 627955963904, 628173190272, 628385364864,
  628592487680, 628794558720, 628991577984, 629183545472, 629370461184, 629552325120, 629729137280, 629900897664, 630067606272, 630229263104,
  630385868160, 630537421440, 630683922944, 630825372672, 630961770624, 631093116800, 631219411200, 631340653824, 631456844672, 631567983744,
  631674071040, 631775106560, 631871090304, 631962022272, 632047902464, 632128730880, 632204507520, 632275232384, 632340905472, 632401526784,
  632457096320, 632507614080, 632553080064, 632593494272, 632628856704, 632659167360, 632684426240, 632704633344, 632719788672, 632729892224,
  632734944000, 632734944000, 632729892224, 632719788672, 632704633344, 632684426240, 632659167360, 632628856704, 632593494272, 632553080064,
  632507614080, 632457096320, 632401526784, 632340905472, 632275232384, 632204507520, 632128730880, 632047902464, 631962022272, 631871090304,
  631775106560, 631674071040, 631567983744, 631456844672, 631340653824, 631219411200, 631093116800, 630961770624, 630825372672, 630683922944,
  630537421440, 630385868160, 630229263104, 630067606272, 629900897664, 629729137280, 629552325120, 629370461184, 629183545472, 628991577984,
  628794558720, 628592487680, 628385364864, 628173190272, 627955963904, 627733685760, 627506355840, 627273974144, 627036540672, 626794055424,
  626546518400, 626293929600, 626036289024, 625773596672, 625505852544, 625233056640, 624955208960, 624672309504, 624384358272, 624091355264,
  623793300480, 623490193920, 623182035584, 622868825472, 622550563584, 622227249920, 621898884480, 621565467264, 621226998272, 620883477504,
  620534904960, 620181280640, 619822604544, 619458876672, 619090097024, 618716265600, 618337382400, 617953447424, 617564460672, 617170422144,
  616771331840, 616367189760, 615957995904, 615543750272, 615124452864, 614700103680, 614270702720, 613836249984, 613396745472, 612952189184,
  612502581120, 612047921280, 611588209664, 611123446272, 610653631104, 610178764160, 609698845440, 609213874944, 608723852672, 608228778624,
  607728652800, 607223475200, 606713245824, 606197964672, 605677631744, 605152247040, 604621810560, 604086322304, 603545782272, 603000190464,
  602449546880, 601893851520, 601333104384, 600767305472, 600196454784, 599620552320, 599039598080, 598453592064, 597862534272, 597266424704,
  596665263360, 596059050240, 595447785344, 594831468672, 594210100224, 593583680000, 592952208000, 592315684224, 591674108672, 591027481344,
  590375802240, 589719071360, 589057288704, 588390454272, 587718568064, 587041630080, 586359640320, 585672598784, 584980505472, 584283360384,
  583581163520, 582873914880, 582161614464, 581444262272, 580721858304, 579994402560, 579261895040, 578524335744, 577781724672, 577034061824,
  576281347200, 575523580800, 574760762624, 573992892672, 573219970944, 572441997440, 571658972160, 570870895104, 570077766272, 569279585664,
  568476353280, 567668069120, 566854733184, 566036345472, 565212905984, 564384414720, 563550871680, 562712276864, 561868630272, 561019931904,
  560166181760, 559307379840, 558443526144, 557574620672, 556700663424, 555821654400, 554937593600, 554048481024, 553154316672, 552255100544,
  551350832640, 550441512960, 549527141504, 548607718272, 547683243264, 546753716480, 545819137920, 544879507584, 543934825472, 542985091584,
  542030305920, 541070468480, 540105579264, 539135638272, 538160645504, 537180600960, 536195504640, 535205356544, 534210156672, 533209905024,
  532204601600, 531194246400, 530178839424, 529158380672, 528132870144, 527102307840, 526066693760, 525026027904, 523980310272, 522929540864,
  521873719680, 520812846720, 519746921984, 518675945472, 517599917184, 516518837120, 515432705280, 514341521664, 513245286272, 512143999104,
  511037660160, 509926269440, 508809826944, 507688332672, 506561786624, 505430188800, 504293539200, 503151837824, 502005084672, 500853279744,
  499696423040, 498534514560, 497367554304, 496195542272, 495018478464, 493836362880, 492649195520, 491456976384, 490259705472, 489057382784,
  487850008320, 486637582080, 485420104064, 484197574272, 482969992704, 481737359360, 480499674240, 479256937344, 478009148672, 476756308224,
  475498416000, 474235472000, 472967476224, 471694428672, 470416329344, 469133178240, 467844975360, 466551720704, 465253414272, 463950056064,
  462641646080, 461328184320, 460009670784, 458686105472, 457357488384, 456023819520, 454685098880, 453341326464, 451992502272, 450638626304,
  449279698560, 447915719040, 446546687744, 445172604672, 443793469824, 442409283200, 441020044800, 439625754624, 438226412672, 436822018944,
  435412573440, 433998076160, 432578527104, 431153926272, 429724273664, 428289569280, 426849813120, 425405005184, 423955145472, 422500233984,
  421040270720, 419575255680, 418105188864, 416630070272, 415149899904, 413664677760, 412174403840, 410679078144, 409178700672, 407673271424,
  406162790400, 404647257600, 403126673024, 401601036672, 400070348544, 398534608640, 396993816960, 395447973504, 393897078272, 392341131264,
  390780132480, 389214081920, 387642979584, 386066825472, 384485619584, 382899361920, 381308052480, 379711691264, 378110278272, 376503813504,
  374892296960, 373275728640, 371654108544, 370027436672, 368395713024, 366758937600, 365117110400, 363470231424, 361818300672, 360161318144,
  358499283840, 356832197760, 355160059904, 353482870272, 351800628864, 350113335680, 348420990720, 346723593984, 345021145472, 343313645184,
  341601093120, 339883489280, 338160833664, 336433126272, 334700367104, 332962556160, 331219693440, 329471778944, 327718812672, 325960794624,
  324197724800, 322429603200, 320656429824, 318878204672, 317094927744, 315306599040, 313513218560, 311714786304, 309911302272, 308102766464,
  306289178880, 304470539520, 302646848384, 300818105472, 298984310784, 297145464320, 295301566080, 293452616064, 291598614272, 289739560704,
  287875455360, 286006298240, 284132089344, 282252828672, 280368516224, 278479152000, 276584736000, 274685268224, 272780748672, 270871177344,
  268956554240, 267036879360, 265112152704, 263182374272, 261247544064, 259307662080, 257362728320, 255412742784, 253457705472, 251497616384,
  249532475520, 247562282880, 245587038464, 243606742272, 241621394304, 239630994560, 237635543040, 235635039744, 233629484672, 231618877824,
  229603219200, 227582508800, 225556746624, 223525932672, 221490066944, 219449149440, 217403180160, 215352159104, 213296086272, 211234961664,
  209168785280, 207097557120, 205021277184, 202939945472, 200853561984, 198762126720, 196665639680, 194564100864, 192457510272, 190345867904,
  188229173760, 186107427840, 183980630144, 181848780672, 179711879424, 177569926400, 175422921600, 173270865024, 171113756672, 168951596544,
  166784384640, 164612120960, 162434805504, 160252438272, 158065019264, 155872548480, 153675025920, 151472451584, 149264825472, 147052147584,
  144834417920, 142611636480, 140383803264, 138150918272, 135912981504, 133669992960, 131421952640, 129168860544, 126910716672, 124647521024,
  122379273600, 120105974400, 117827623424, 115544220672, 113255766144, 110962259840, 108663701760, 106360091904, 104051430272, 101737716864,
  99418951680, 97095134720, 94766265984, 92432345472, 90093373184, 87749349120, 85400273280, 83046145664, 80686966272, 78322735104,
  75953452160, 73579117440, 71199730944, 68815292672, 66425802624, 64031260800, 61631667200, 59227021824, 56817324672, 54402575744,
  51982775040, 49557922560, 47128018304, 44693062272, 42253054464, 39807994880, 37357883520, 34902720384, 32442505472, 29977238784,
  27506920320, 25031550080, 22551128064, 20065654272, 17575128704, 15079551360, 12578922240, 10073241344, 7562508672, 5046724224,
  2525888000, 0]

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

private def sStar130 : List Nat :=
[0, 360322527, 719925549, 1078809066, 1436973078, 1794417585, 2151142587, 2507148084, 2862434076, 3217000563,
  3570847545, 3923975022, 4276382994, 4628071461, 4979040423, 5329289880, 5678819832, 6027630279, 6375721221, 6723092658,
  7069744590, 7415677017, 7760889939, 8105383356, 8449157268, 8792211675, 9134546577, 9476161974, 9817057866, 10157234253,
  10496691135, 10835428513, 11173446386, 11510744754, 11847323617, 12183182975, 12518322828, 12852743176, 13186444019, 13519425357,
  13851687190, 14183229519, 14514052343, 14844155662, 15173539476, 15502203785, 15830148589, 16157373888, 16483879682, 16809665971,
  17134732755, 17459080034, 17782707808, 18105616077, 18427804841, 18749274100, 19070023854, 19390054103, 19709364847, 20027956086,
  20345827820, 20662980049, 20979412772, 21295125990, 21610119703, 21924393911, 22237948614, 22550783812, 22862899504, 23174295691,
  23484972373, 23794929550, 24104167221, 24412685387, 24720484048, 25027563203, 25333922853, 25639562997, 25944483636, 26248684770,
  26552166398, 26854928521, 27156971138, 27458294250, 27758897856, 28058781957, 28357946552, 28656391642, 28954117226, 29251123305,
  29547409878, 29842976946, 30137824508, 30431952565, 30725361116, 31018050162, 31310019702, 31601269737, 31891800267, 32181611291,
  32470702810, 32759074823, 33046727331, 33333660333, 33619873830, 33905367822, 34190142308, 34474197289, 34757532765, 35040148736,
  35322045202, 35603222162, 35883679617, 36163417567, 36442436012, 36720734952, 36998314387, 37275174317, 37551314742, 37826735663,
  38101437079, 38375418990, 38648681396, 38921224298, 39193047695, 39464151587, 39734535975, 40004200858, 40273146237, 40541372112,
  40808878482, 41075665348, 41341732710, 41607080567, 41871708920, 42135617769, 42398807114, 42661276954, 42923027290, 43184058122,
  43444369450, 43703961274, 43962833594, 44220986410, 44478419722, 44735133530, 44991127834, 45246402634, 45500957929, 45754793720,
  46007910007, 46260306790, 46511984069, 46762941844, 47013180115, 47262698881, 47511498143, 47759577901, 48006938154, 48253578903,
  48499500147, 48744701887, 48989184122, 49232946852, 49475990077, 49718313797, 49959918013, 50200802723, 50440967928, 50680413628,
  50919139823, 51157146512, 51394433696, 51631001374, 51866849547, 52101978214, 52336387375, 52570077030, 52803047179, 53035297822,
  53266828959, 53497640589, 53727732713, 53957105330, 54185758441, 54413692045, 54640906142, 54867400732, 55093175815, 55318231391,
  55542567460, 55766184022, 55989081077, 56211258624, 56432716664, 56653455197, 56873474222, 57092773740, 57311353750, 57529214253,
  57746355248, 57962776736, 58178478716, 58393461189, 58607724154, 58821267612, 59034091562, 59246196005, 59457580941, 59668246370,
  59878192291, 60087418705, 60295925613, 60503713014, 60710780908, 60917129296, 61122758177, 61327667552, 61531857421, 61735327784,
  61938078642, 62140109994, 62341421841, 62542014183, 62741887020, 62941040353, 63139474181, 63337188505, 63534183326, 63730458643,
  63926014457, 64120850768, 64314967576, 64508364882, 64701042686, 64893000988, 65084239788, 65274759087, 65464558884, 65653639181,
  65841999977, 66029641272, 66216563067, 66402765362, 66588248157, 66773011452, 66957055248, 67140379544, 67322984341, 67504869639,
  67686035437, 67866481736, 68046208536, 68225215837, 68403503639, 68581071942, 68757920746, 68934050051, 69109459856, 69284150162,
  69458120968, 69631372274, 69803904080, 69975716386, 70146809192, 70317182497, 70486836301, 70655770604, 70823985405, 70991480704,
  71158256501, 71324312795, 71489649586, 71654266873, 71818164656, 71981342934, 72143801707, 72305540975, 72466560737, 72626860992,
  72786441740, 72945302981, 73103444713, 73260866937, 73417569651, 73573552856, 73728816550, 73883360733, 74037185405, 74190290565,
  74342676212, 74494342346, 74645288966, 74795516072, 74945023664, 75093811741, 75241880302, 75389229347, 75535858876, 75681768888,
  75826959383, 75971430360, 76115181820, 76258213761, 76400526184, 76542119089, 76682992475, 76823146342, 76962580691, 77101295521,
  77239290832, 77376566624, 77513122898, 77648959653, 77784076890, 77918474609, 78052152810, 78185111494, 78317350661, 78448870311,
  78579670445, 78709751064, 78839112168, 78967753758, 79095675835, 79222878400, 79349361453, 79475124996, 79600169029, 79724493553,
  79848098570, 79970984080, 80093150085, 80214596586, 80335323584, 80455331081, 80574619078, 80693187576, 80811036577, 80928166082,
  81044576093, 81160266611, 81275237638, 81389489176, 81503021225, 81615833788, 81727926866, 81839300460, 81949954572, 82059889204,
  82169104357, 82277600032, 82385376231, 82492432955, 82598770205, 82704387983, 82809286289, 82913465124, 83016924489, 83119664385,
  83221684812, 83322985770, 83423567260, 83523429282, 83622571836, 83720994921, 83818698537, 83915682683, 84011947359, 84107492564,
  84202318296, 84296424555, 84389811338, 84482478645, 84574426473, 84665654821, 84756163686, 84845953067, 84935022961, 85023373366,
  85111004279, 85197915697, 85284107618, 85369580039, 85454332957, 85538366369, 85621680271, 85704274661, 85786149536, 85867304892,
  85947740726, 86027457034, 86106453814, 86184731062, 86262288775, 86339126949, 86415245582, 86490644670, 86565324210, 86639284199,
  86712524634, 86785045512, 86856846830, 86927928586, 86998290777, 87067933401, 87136856455, 87205059938, 87272543847, 87339308180,
  87405352936, 87470678114, 87535283712, 87599169730, 87662336166, 87724783020, 87786510292, 87847517981, 87907806088, 87967374613,
  88026223557, 88084352920, 88141762704, 88198452910, 88254423540, 88309674596, 88364206080, 88418017995, 88471110344, 88523483129,
  88575136355, 88626070024, 88676284141, 88725778710, 88774553735, 88822609222, 88869945175, 88916561599, 88962458500, 89007635884,
  89052093757, 89095832125, 89138850995, 89181150374, 89222730268, 89263590684, 89303731630, 89343153113, 89381855141, 89419837721,
  89457100861, 89493644570, 89529468855, 89564573724, 89598959185, 89632625247, 89665571917, 89697799204, 89729307115, 89760095658,
  89790164842, 89819514673, 89848145159, 89876056307, 89903248124, 89929720617, 89955473792, 89980507655, 90004822211, 90028417465,
  90051293421, 90073450083, 90094887454, 90115605537, 90135604333, 90154883843, 90173444068, 90191285006, 90208406655, 90224809011,
  90240492071, 90255455829, 90269700277, 90283225407, 90296031208, 90308117669, 90319484776, 90330132514, 90340060866, 90349269815,
  90357759342, 90365529428, 90372580052, 90378911194, 90384522832, 90389414944, 90393587508, 90397040502, 90399773903, 90401787689,
  90403081838, 90403656327, 90403511134, 90402646238, 90401061618, 90398757253, 90395733123, 90391989208, 90387525491, 90382341953,
  90376438577, 90369815348, 90362472250, 90354409269, 90345626393, 90336123609, 90325900907, 90314958277, 90303295711, 90290913202,
  90277810744, 90263988333, 90249445966, 90234183641, 90218201358, 90201499117, 90184076922, 90165934776, 90147072685, 90127490656,
  90107188698, 90086166821, 90064425037, 90041963359, 90018781802, 89994880381, 89970259115, 89944918022, 89918857123, 89892076440,
  89864575996, 89836355815, 89807415924, 89777756349, 89747377119, 89716278263, 89684459812, 89651921798, 89618664253, 89584687210,
  89549990704, 89514574770, 89478439445, 89441584765, 89404010768, 89365717492, 89326704975, 89286973257, 89246522376, 89205352373,
  89163463287, 89120855158, 89077528026, 89033481931, 88988716913, 88943233011, 88897030264, 88850108710, 88802468387, 88754109332,
  88705031582, 88655235171, 88604720134, 88553486503, 88501534311, 88448863587, 88395474359, 88341366654, 88286540497, 88230995910,
  88174732913, 88117751523, 88060051756, 88001633624, 87942497136, 87882642299, 87822069114, 87760777581, 87698767695, 87636039447,
  87572592823, 87508427806, 87443544373, 87377942497, 87311622144, 87244583275, 87176825846, 87108349806, 87039155097, 86969241654,
  86898609404, 86827258268, 86755188158, 86682398976, 86608890617, 86534662964, 86459715891, 86384049261, 86307662925, 86230556721,
  86152730475, 86074183998, 85994917087, 85914929521, 85834221061, 85752791487, 85670640598, 85587768209, 85504174151, 85419858272,
  85334820435, 85249060524, 85162578434, 85075374074, 84987447368, 84898798254, 84809426683, 84719332620, 84628516043, 84536976942,
  84444715318, 84351731186, 84258024571, 84163595508, 84068444044, 83972570236, 83875974151, 83778655864, 83680615460, 83581853033,
  83482368686, 83382162527, 83281234675, 83179585254, 83077214396, 82974122239, 82870308928, 82765774614, 82660519452, 82554543603,
  82447847233, 82340430512, 82232293614, 82123436718, 82013860005, 81903563664, 81792547898, 81680812909, 81568358903, 81455186085,
  81341294661, 81226684837, 81111356819, 80995310813, 80878547028, 80761065672, 80642866951, 80523951068, 80404318224, 80283968617,
  80162902441, 80041119888, 79918621146, 79795406397, 79671475819, 79546829586, 79421467866, 79295390821, 79168598607, 79041091374,
  78912869268, 78783932428, 78654280986, 78523915064, 78392834775, 78261040223, 78128531504, 77995308702, 77861371892, 77726721137,
  77591356488, 77455277985, 77318485656, 77180979515, 77042759563, 76903825788, 76764178165, 76623816650, 76482741186, 76340951698,
  76198448095, 76055230268, 75911298090, 75766651416, 75621290079, 75475213893, 75328422651, 75180916124, 75032694061, 74883756186,
  74734102198, 74583731773, 74432644558, 74280840173, 74128318211, 73975078233, 73821119772, 73666442327, 73511045364, 73354928314,
  73198090571, 73040531491, 72882250388, 72723246536, 72563519163, 72403067453, 72241890540, 72079987507, 71917357383, 71753999140,
  71589911688, 71425093874, 71259544475, 71093262196, 70926245662, 70758493413, 70590003899, 70420775468, 70250806359, 70080094691,
  69908638447, 69736435457, 69563483377, 69389779652, 69215326406, 69040125806, 68864179900, 68687490574, 68510059762, 68331889359,
  68152981944, 67973338735, 67792961559, 67611852205, 67430012425, 67247443934, 67064148409, 66880127491, 66695382782, 66509915801,
  66323728077, 66136821100, 65949196322, 65760855158, 65571798985, 65382029094, 65191546786, 65000353323, 64808449929, 64615837790,
  64422518003, 64228491676, 64033759879, 63838323641, 63642183952, 63445341763, 63247797984, 63049553486, 62850609045, 62650965451,
  62450623453, 62249583758, 62047847032, 61845413899, 61642285615, 61438463954, 61233949281, 61028742031, 60822842481, 60616250862,
  60408967480, 60200992476, 59992325945, 59782968668, 59572920640, 59362181809, 59150752075, 58938631290, 58725819256, 58512315725,
  58298120531, 58083233322, 57867653696, 57651381196, 57434415451, 57216755894, 56998401903, 56779352944, 56559608278, 56339167552,
  56118030055, 55896194863, 55673660990, 55450427387, 55226492940, 55001856629, 54776517203, 54550473343, 54323723658, 54096266684,
  53868101056, 53639225158, 53409637294, 53179335689, 52948318747, 52716584662, 52484131137, 52250956206, 52017057714, 51782433236,
  51547080567, 51310997054, 51074180338, 50836627506, 50598335830, 50359302381, 50119524094, 49878997803, 49637720182, 49395687733,
  49152896839, 48909343731, 48665024479, 48419935002, 48174071000, 47927428177, 47680001843, 47431787100, 47182778829, 46932971676,
  46682360035, 46430938035, 46178699517, 45925638020, 45671746752, 45417018655, 45161446172, 44905021330, 44647735701, 44389580355,
  44130545813, 43870621986, 43609798105, 43348062673, 43085403272, 42821806496, 42557257794, 42291741269, 42025239436, 41757732852,
  41489199674, 41219614992, 40948949108, 40677807575, 40406198317, 40134107954, 39861517501, 39588434900, 39314857271, 39040875309,
  38766314713, 38491255769, 38215695466, 37939630750, 37663058527, 37385975658, 37108378962, 36830265212, 36551625234, 36272461614,
  35992770985, 35712549929, 35431794980, 35150502617, 34868663079, 34586278938, 34303346512, 34019862076, 33735821822, 33451215428,
  33166045453, 32880307933, 32593998812, 32307113982, 32019649268, 31731600426, 31442963141, 31153726098, 30863891770, 30573455620,
  30282413028, 29990759294, 29698489637, 29405686963, 29112419650, 28818506359, 28523956703, 28228750403, 27932881959, 27636361158,
  27339166912, 27041293427, 26742829821, 26443674900, 26143822484, 25843266297, 25541999902, 25240016743, 24937310142, 24633890397,
  24329733346, 24024831867, 23719178644, 23412784231, 23105622949, 22797687007, 22488987114, 22179496332, 21869263854, 21558242821,
  21246404978, 20933741319, 20620242566, 20305899223, 19990722400, 19674681185, 19357765298, 19039964197, 18721267003, 18401685027,
  18081184254, 17759752829, 17437378563, 17114083198, 16789837584, 16464576338, 16138340008, 15811102122, 15482825564, 15153536195,
  14823173854, 14491773965, 14159262132, 13825659557, 13490937448, 13155074982, 12818056250, 12479856978, 12140451688, 11799821484,
  11457942731, 11114790930, 10770342355, 10424564697, 10077453918, 9728954688, 9379035179, 9027661831, 8674798911, 8320408224,
  7964449991, 7606880656, 7247654794, 6886723066, 6524044026, 6159545810, 5793166619, 5424839425, 5054490707, 4682039775,
  4307398203, 3930467431, 3551141897, 3169290507, 2784772297, 2397425163, 2007059521, 1613452849, 1216333487, 815369656,
  410140891, 0]

private def eVec130 : List Nat :=
[0, 3851136, 7698928, 11543340, 15384336, 19221881, 23055939, 26886475, 30713453, 34536839,
  38356597, 42172691, 45985087, 49793750, 53598645, 57399736, 61196990, 64990371, 68779845, 72565377,
  76346932, 80124476, 83897976, 87667395, 91432700, 95193858, 98950833, 102703592, 106452101, 110196325,
  113936232, 117671786, 121402956, 125129706, 128852004, 132569816, 136283108, 139991848, 143696001, 147395536,
  151090418, 154780615, 158466094, 162146821, 165822765, 169493892, 173160170, 176821566, 180478048, 184129584,
  187776140, 191417685, 195054186, 198685612, 202311930, 205933109, 209549116, 213159920, 216765490, 220365792,
  223960797, 227550472, 231134787, 234713709, 238287208, 241855252, 245417811, 248974853, 252526347, 256072263,
  259612570, 263147238, 266676235, 270199531, 273717097, 277228900, 280734912, 284235103, 287729441, 291217898,
  294700442, 298177045, 301647677, 305112308, 308570908, 312023448, 315469899, 318910231, 322344416, 325772423,
  329194224, 332609790, 336019093, 339422103, 342818791, 346209130, 349593090, 352970643, 356341761, 359706416,
  363064579, 366416222, 369761318, 373099838, 376431755, 379757041, 383075668, 386387609, 389692836, 392991323,
  396283041, 399567964, 402846064, 406117315, 409381689, 412639161, 415889702, 419133288, 422369890, 425599483,
  428822040, 432037535, 435245942, 438447235, 441641387, 444828374, 448008169, 451180746, 454346081, 457504147,
  460654918, 463798371, 466934479, 470063218, 473184562, 476298487, 479404967, 482503979, 485595496, 488679496,
  491755952, 494824842, 497886141, 500939824, 503985868, 507024248, 510054941, 513077923, 516093171, 519100660,
  522100367, 525092270, 528076344, 531052566, 534020914, 536981364, 539933894, 542878481, 545815101, 548743734,
  551664355, 554576943, 557481475, 560377929, 563266284, 566146517, 569018606, 571882529, 574738265, 577585792,
  580425089, 583256135, 586078907, 588893386, 591699549, 594497376, 597286846, 600067938, 602840632, 605604907,
  608360742, 611108117, 613847013, 616577408, 619299282, 622012617, 624717391, 627413585, 630101180, 632780156,
  635450493, 638112172, 640765175, 643409481, 646045072, 648671929, 651290033, 653899365, 656499907, 659091640,
  661674546, 664248606, 666813803, 669370118, 671917533, 674456031, 676985593, 679506202, 682017841, 684520491,
  687014136, 689498759, 691974341, 694440867, 696898319, 699346680, 701785934, 704216064, 706637053, 709048886,
  711451545, 713845015, 716229279, 718604323, 720970128, 723326681, 725673965, 728011964, 730340664, 732660049,
  734970104, 737270812, 739562161, 741844134, 744116717, 746379895, 748633653, 750877978, 753112854, 755338267,
  757554203, 759760649, 761957590, 764145012, 766322901, 768491245, 770650029, 772799240, 774938864, 777068889,
  779189302, 781300089, 783401237, 785492734, 787574567, 789646723, 791709191, 793761957, 795805010, 797838337,
  799861926, 801875766, 803879844, 805874149, 807858670, 809833394, 811798311, 813753408, 815698676, 817634103,
  819559678, 821475390, 823381229, 825277183, 827163243, 829039397, 830905637, 832761950, 834608328, 836444761,
  838271238, 840087749, 841894286, 843690839, 845477398, 847253953, 849020496, 850777018, 852523509, 854259961,
  855986365, 857702712, 859408994, 861105202, 862791327, 864467363, 866133299, 867789130, 869434845, 871070439,
  872695903, 874311229, 875916410, 877511438, 879096307, 880671009, 882235538, 883789885, 885334045, 886868011,
  888391775, 889905333, 891408676, 892901799, 894384696, 895857360, 897319786, 898771968, 900213900, 901645576,
  903066991, 904478140, 905879017, 907269616, 908649933, 910019963, 911379701, 912729143, 914068282, 915397116,
  916715639, 918023846, 919321735, 920609301, 921886539, 923153446, 924410018, 925656251, 926892141, 928117686,
  929332882, 930537725, 931732212, 932916340, 934090107, 935253509, 936406543, 937549208, 938681500, 939803417,
  940914957, 942016117, 943106896, 944187290, 945257300, 946316921, 947366154, 948404996, 949433446, 950451502,
  951459164, 952456429, 953443298, 954419768, 955385840, 956341512, 957286783, 958221654, 959146123, 960060191,
  960963857, 961857120, 962739982, 963612442, 964474500, 965326156, 966167412, 966998266, 967818721, 968628776,
  969428433, 970217692, 970996555, 971765022, 972523094, 973270774, 974008062, 974734960, 975451469, 976157592,
  976853329, 977538684, 978213658, 978878253, 979532472, 980176316, 980809789, 981432892, 982045629, 982648002,
  983240014, 983821668, 984392966, 984953914, 985504512, 986044766, 986574678, 987094251, 987603490, 988102399,
  988590981, 989069239, 989537179, 989994805, 990442120, 990879129, 991305837, 991722247, 992128366, 992524197,
  992909746, 993285017, 993650015, 994004746, 994349215, 994683427, 995007389, 995321104, 995624580, 995917821,
  996200834, 996473625, 996736199, 996988564, 997230724, 997462687, 997684459, 997896046, 998097456, 998288695,
  998469769, 998640686, 998801453, 998952076, 999092564, 999222923, 999343161, 999453286, 999553304, 999643224,
  999723054, 999792801, 999852473, 999902078, 999941626, 999971123, 999990578, 1000000000, 999999397, 999988778,
  999968152, 999937527, 999896912, 999846316, 999785749, 999715219, 999634736, 999544310, 999443948, 999333662,
  999213461, 999083354, 998943352, 998793463, 998633699, 998464068, 998284582, 998095251, 997896084, 997687092,
  997468286, 997239677, 997001274, 996753089, 996495133, 996227415, 995949948, 995662743, 995365810, 995059161,
  994742806, 994416759, 994081029, 993735629, 993380570, 993015864, 992641523, 992257559, 991863984, 991460809,
  991048047, 990625711, 990193813, 989752365, 989301379, 988840869, 988370847, 987891326, 987402319, 986903839,
  986395898, 985878511, 985351690, 984815449, 984269801, 983714760, 983150339, 982576553, 981993414, 981400936,
  980799135, 980188023, 979567616, 978937926, 978298969, 977650759, 976993310, 976326638, 975650756, 974965679,
  974271423, 973568002, 972855431, 972133726, 971402901, 970662971, 969913953, 969155861, 968388712, 967612520,
  966827301, 966033071, 965229846, 964417642, 963596475, 962766360, 961927314, 961079354, 960222495, 959356753,
  958482147, 957598690, 956706402, 955805297, 954895393, 953976706, 953049254, 952113054, 951168122, 950214475,
  949252132, 948281108, 947301421, 946313089, 945316129, 944310558, 943296395, 942273656, 941242360, 940202524,
  939154166, 938097303, 937031955, 935958138, 934875871, 933785172, 932686059, 931578550, 930462664, 929338419,
  928205833, 927064925, 925915714, 924758217, 923592454, 922418443, 921236203, 920045752, 918847110, 917640296,
  916425327, 915202224, 913971005, 912731689, 911484295, 910228843, 908965352, 907693840, 906414327, 905126833,
  903831377, 902527978, 901216656, 899897429, 898570318, 897235343, 895892522, 894541875, 893183422, 891817183,
  890443177, 889061425, 887671945, 886274758, 884869884, 883457342, 882037153, 880609336, 879173914, 877730905,
  876280330, 874822212, 873356569, 871883425, 870402799, 868914712, 867419188, 865916246, 864405909, 862888199,
  861363136, 859830744, 858291045, 856744059, 855189811, 853628321, 852059613, 850483709, 848900631, 847310403,
  845713046, 844108584, 842497040, 840878436, 839252796, 837620143, 835980499, 834333889, 832680334, 831019860,
  829352488, 827678242, 825997147, 824309224, 822614499, 820912994, 819204733, 817489739, 815768038, 814039651,
  812304604, 810562919, 808814621, 807059733, 805298279, 803530284, 801755771, 799974764, 798187288, 796393365,
  794593020, 792786277, 790973161, 789153694, 787327901, 785495807, 783657434, 781812808, 779961952, 778104891,
  776241648, 774372247, 772496712, 770615068, 768727339, 766833547, 764933719, 763027877, 761116045, 759198248,
  757274509, 755344852, 753409302, 751467882, 749520615, 747567527, 745608641, 743643980, 741673568, 739697430,
  737715588, 735728067, 733734891, 731736082, 729731665, 727721663, 725706100, 723685000, 721658385, 719626280,
  717588707, 715545691, 713497254, 711443420, 709384212, 707319653, 705249768, 703174578, 701094107, 699008378,
  696917414, 694821238, 692719873, 690613342, 688501669, 686384874, 684262983, 682136016, 680003997, 677866949,
  675724894, 673577854, 671425852, 669268911, 667107053, 664940301, 662768675, 660592200, 658410896, 656224786,
  654033892, 651838237, 649637841, 647432728, 645222932, 643008491, 640789440, 638565814, 636337649, 634104980,
  631867840, 629626266, 627380289, 625129946, 622875269, 620616291, 618353045, 616085565, 613813883, 611538031,
  609258042, 606973947, 604685778, 602393565, 600097341, 597797136, 595492981, 593184906, 590872941, 588557116,
  586237461, 583914005, 581586778, 579255808, 576921125, 574582757, 572240732, 569895078, 567545824, 565192996,
  562836623, 560476732, 558113350, 555746503, 553376219, 551002523, 548625443, 546245003, 543861231, 541474150,
  539083788, 536690169, 534293319, 531893261, 529490021, 527083624, 524674093, 522261453, 519845727, 517426940,
  515005114, 512580274, 510152442, 507721642, 505287895, 502851226, 500411656, 497969208, 495523904, 493075766,
  490624815, 488171074, 485714563, 483255304, 480793319, 478328628, 475861251, 473391211, 470918526, 468443218,
  465965307, 463484812, 461001754, 458516152, 456028025, 453537394, 451044278, 448548695, 446050665, 443550206,
  441047338, 438542078, 436034445, 433524457, 431012133, 428497490, 425980546, 423461319, 420939827, 418416087,
  415890115, 413361931, 410831549, 408298988, 405764264, 403227393, 400688393, 398147280, 395604069, 393058777,
  390511420, 387962014, 385410575, 382857118, 380301658, 377744212, 375184795, 372623420, 370060105, 367494863,
  364927710, 362358660, 359787728, 357214927, 354640274, 352063781, 349485463, 346905334, 344323409, 341739700,
  339154221, 336566987, 333978011, 331389035, 328800059, 326211083, 323622107, 321033131, 318444155, 315855179,
  313266203, 310677227, 308088251, 305499275, 302910299, 300321323, 297732347, 295143371, 292554395, 289965419,
  287376443, 284787467, 282198491, 279609515, 277020539, 274431562, 271842585, 269253608, 266664631, 264075654,
  261486677, 258897700, 256308723, 253719746, 251130769, 248541792, 245952815, 243363838, 240774861, 238185884,
  235596907, 233007930, 230418953, 227829976, 225240999, 222652022, 220063045, 217474068, 214885091, 212296114,
  209707137, 207118160, 204529183, 201940206, 199351229, 196762252, 194173275, 191584298, 188995321, 186406344,
  183817367, 181228390, 178639413, 176050436, 173461459, 170872482, 168283505, 165694528, 163105551, 160516574,
  157927597, 155338620, 152749643, 150160666, 147571689, 144982712, 142393735, 139804758, 137215781, 134626804,
  132037827, 129448850, 126859873, 124270896, 121681919, 119092942, 116503965, 113914988, 111326011, 108737034,
  106148057, 103559080, 100970103, 98381126, 95792149, 93203172, 90614195, 88025218, 85436241, 82847264,
  80258287, 77669310, 75080333, 72491356, 69902379, 67313402, 64724425, 62135448, 59546471, 56957494,
  54368517, 51779540, 49190563, 46601586, 44012609, 41423632, 38834655, 36245678, 33656701, 31067724,
  28478747, 25889770, 23300793, 20711816, 18122839, 15533862, 12944885, 10355908, 7766931, 5177954,
  2588977, 0]

private def u130 : List Nat :=
[0, 360322528, 719925550, 1078809067, 1436973079, 1794417586, 2151142588, 2507148085, 2862434077, 3217000564,
  3570847546, 3923975023, 4276382995, 4628071462, 4979040424, 5329289881, 5678819833, 6027630280, 6375721222, 6723092659,
  7069744591, 7415677018, 7760889941, 8105383358, 8449157270, 8792211677, 9134546579, 9476161976, 9817057868, 10157234255,
  10496691137, 10835428515, 11173446388, 11510744756, 11847323619, 12183182977, 12518322830, 12852743178, 13186444021, 13519425359,
  13851687192, 14183229521, 14514052345, 14844155664, 15173539478, 15502203788, 15830148592, 16157373891, 16483879685, 16809665974,
  17134732758, 17459080037, 17782707811, 18105616080, 18427804844, 18749274103, 19070023857, 19390054106, 19709364850, 20027956089,
  20345827823, 20662980052, 20979412775, 21295125993, 21610119706, 21924393914, 22237948617, 22550783815, 22862899508, 23174295695,
  23484972377, 23794929554, 24104167225, 24412685391, 24720484052, 25027563207, 25333922857, 25639563001, 25944483640, 26248684774,
  26552166402, 26854928525, 27156971142, 27458294254, 27758897860, 28058781961, 28357946556, 28656391646, 28954117230, 29251123309,
  29547409882, 29842976950, 30137824513, 30431952570, 30725361121, 31018050167, 31310019707, 31601269742, 31891800272, 32181611296,
  32470702815, 32759074828, 33046727336, 33333660338, 33619873835, 33905367827, 34190142313, 34474197294, 34757532770, 35040148741,
  35322045207, 35603222167, 35883679622, 36163417572, 36442436017, 36720734957, 36998314392, 37275174323, 37551314748, 37826735669,
  38101437085, 38375418996, 38648681402, 38921224304, 39193047701, 39464151593, 39734535981, 40004200864, 40273146243, 40541372118,
  40808878488, 41075665354, 41341732716, 41607080573, 41871708926, 42135617775, 42398807120, 42661276960, 42923027296, 43184058128,
  43444369456, 43703961280, 43962833600, 44220986417, 44478419729, 44735133537, 44991127841, 45246402641, 45500957936, 45754793727,
  46007910014, 46260306797, 46511984076, 46762941851, 47013180122, 47262698888, 47511498150, 47759577908, 48006938161, 48253578910,
  48499500154, 48744701894, 48989184129, 49232946859, 49475990084, 49718313804, 49959918020, 50200802730, 50440967935, 50680413635,
  50919139830, 51157146519, 51394433704, 51631001382, 51866849555, 52101978222, 52336387383, 52570077038, 52803047187, 53035297830,
  53266828967, 53497640597, 53727732721, 53957105338, 54185758449, 54413692053, 54640906150, 54867400740, 55093175823, 55318231399,
  55542567468, 55766184030, 55989081085, 56211258632, 56432716672, 56653455205, 56873474230, 57092773748, 57311353758, 57529214261,
  57746355256, 57962776744, 58178478725, 58393461198, 58607724163, 58821267621, 59034091571, 59246196014, 59457580950, 59668246379,
  59878192300, 60087418714, 60295925622, 60503713023, 60710780917, 60917129305, 61122758186, 61327667561, 61531857430, 61735327793,
  61938078651, 62140110003, 62341421850, 62542014192, 62741887029, 62941040362, 63139474190, 63337188514, 63534183335, 63730458652,
  63926014466, 64120850777, 64314967585, 64508364891, 64701042695, 64893000997, 65084239797, 65274759097, 65464558894, 65653639191,
  65841999987, 66029641282, 66216563077, 66402765372, 66588248167, 66773011462, 66957055258, 67140379554, 67322984351, 67504869649,
  67686035447, 67866481746, 68046208546, 68225215847, 68403503649, 68581071952, 68757920756, 68934050061, 69109459866, 69284150172,
  69458120978, 69631372284, 69803904090, 69975716396, 70146809202, 70317182507, 70486836311, 70655770614, 70823985415, 70991480714,
  71158256511, 71324312805, 71489649596, 71654266883, 71818164666, 71981342944, 72143801717, 72305540985, 72466560748, 72626861003,
  72786441751, 72945302992, 73103444724, 73260866948, 73417569662, 73573552867, 73728816561, 73883360744, 74037185416, 74190290576,
  74342676223, 74494342357, 74645288977, 74795516083, 74945023675, 75093811752, 75241880313, 75389229358, 75535858887, 75681768899,
  75826959394, 75971430371, 76115181831, 76258213772, 76400526195, 76542119100, 76682992486, 76823146353, 76962580702, 77101295532,
  77239290843, 77376566635, 77513122909, 77648959664, 77784076901, 77918474620, 78052152821, 78185111505, 78317350672, 78448870322,
  78579670456, 78709751075, 78839112179, 78967753769, 79095675846, 79222878411, 79349361464, 79475125007, 79600169040, 79724493564,
  79848098582, 79970984092, 80093150097, 80214596598, 80335323596, 80455331093, 80574619090, 80693187588, 80811036589, 80928166094,
  81044576105, 81160266623, 81275237650, 81389489188, 81503021237, 81615833800, 81727926878, 81839300472, 81949954584, 82059889216,
  82169104369, 82277600044, 82385376243, 82492432967, 82598770217, 82704387995, 82809286301, 82913465136, 83016924501, 83119664397,
  83221684824, 83322985782, 83423567272, 83523429294, 83622571848, 83720994933, 83818698549, 83915682695, 84011947371, 84107492576,
  84202318308, 84296424567, 84389811350, 84482478657, 84574426485, 84665654833, 84756163698, 84845953079, 84935022973, 85023373378,
  85111004291, 85197915709, 85284107630, 85369580051, 85454332969, 85538366381, 85621680283, 85704274673, 85786149548, 85867304904,
  85947740738, 86027457046, 86106453826, 86184731074, 86262288787, 86339126961, 86415245594, 86490644682, 86565324222, 86639284211,
  86712524646, 86785045524, 86856846842, 86927928598, 86998290789, 87067933413, 87136856467, 87205059950, 87272543859, 87339308192,
  87405352948, 87470678126, 87535283724, 87599169742, 87662336178, 87724783032, 87786510304, 87847517993, 87907806100, 87967374625,
  88026223569, 88084352932, 88141762716, 88198452922, 88254423552, 88309674608, 88364206092, 88418018007, 88471110356, 88523483141,
  88575136367, 88626070036, 88676284153, 88725778722, 88774553747, 88822609234, 88869945187, 88916561611, 88962458512, 89007635896,
  89052093769, 89095832137, 89138851007, 89181150386, 89222730280, 89263590696, 89303731642, 89343153125, 89381855153, 89419837733,
  89457100873, 89493644582, 89529468867, 89564573736, 89598959197, 89632625259, 89665571929, 89697799216, 89729307127, 89760095670,
  89790164854, 89819514685, 89848145171, 89876056319, 89903248136, 89929720629, 89955473804, 89980507667, 90004822223, 90028417477,
  90051293433, 90073450095, 90094887466, 90115605549, 90135604345, 90154883855, 90173444080, 90191285018, 90208406667, 90224809023,
  90240492083, 90255455841, 90269700289, 90283225419, 90296031220, 90308117681, 90319484788, 90330132526, 90340060878, 90349269827,
  90357759354, 90365529440, 90372580064, 90378911206, 90384522844, 90389414956, 90393587520, 90397040514, 90399773915, 90401787701,
  90403081850, 90403656339, 90403511146, 90402646250, 90401061630, 90398757265, 90395733135, 90391989220, 90387525503, 90382341965,
  90376438589, 90369815360, 90362472262, 90354409281, 90345626405, 90336123621, 90325900919, 90314958289, 90303295723, 90290913214,
  90277810756, 90263988345, 90249445978, 90234183653, 90218201370, 90201499129, 90184076934, 90165934788, 90147072697, 90127490668,
  90107188710, 90086166833, 90064425049, 90041963371, 90018781814, 89994880393, 89970259127, 89944918034, 89918857135, 89892076452,
  89864576008, 89836355827, 89807415936, 89777756361, 89747377131, 89716278275, 89684459824, 89651921810, 89618664265, 89584687222,
  89549990716, 89514574782, 89478439457, 89441584777, 89404010780, 89365717504, 89326704987, 89286973269, 89246522388, 89205352385,
  89163463299, 89120855170, 89077528038, 89033481943, 88988716925, 88943233023, 88897030276, 88850108722, 88802468399, 88754109344,
  88705031594, 88655235183, 88604720146, 88553486515, 88501534323, 88448863599, 88395474371, 88341366666, 88286540509, 88230995922,
  88174732925, 88117751535, 88060051768, 88001633636, 87942497148, 87882642311, 87822069126, 87760777593, 87698767707, 87636039459,
  87572592834, 87508427817, 87443544384, 87377942508, 87311622155, 87244583286, 87176825857, 87108349817, 87039155108, 86969241665,
  86898609415, 86827258279, 86755188169, 86682398987, 86608890628, 86534662975, 86459715902, 86384049272, 86307662936, 86230556732,
  86152730486, 86074184009, 85994917098, 85914929532, 85834221072, 85752791498, 85670640609, 85587768220, 85504174162, 85419858283,
  85334820446, 85249060535, 85162578445, 85075374085, 84987447379, 84898798265, 84809426694, 84719332631, 84628516054, 84536976953,
  84444715329, 84351731197, 84258024582, 84163595519, 84068444055, 83972570247, 83875974162, 83778655875, 83680615471, 83581853044,
  83482368697, 83382162538, 83281234686, 83179585265, 83077214407, 82974122250, 82870308939, 82765774625, 82660519462, 82554543613,
  82447847243, 82340430522, 82232293624, 82123436728, 82013860015, 81903563674, 81792547908, 81680812919, 81568358913, 81455186095,
  81341294671, 81226684847, 81111356829, 80995310823, 80878547038, 80761065682, 80642866961, 80523951078, 80404318234, 80283968627,
  80162902451, 80041119898, 79918621156, 79795406407, 79671475829, 79546829596, 79421467876, 79295390831, 79168598617, 79041091384,
  78912869278, 78783932438, 78654280996, 78523915074, 78392834785, 78261040233, 78128531514, 77995308712, 77861371902, 77726721147,
  77591356498, 77455277995, 77318485666, 77180979525, 77042759572, 76903825797, 76764178174, 76623816659, 76482741195, 76340951707,
  76198448104, 76055230277, 75911298099, 75766651425, 75621290088, 75475213902, 75328422660, 75180916133, 75032694070, 74883756195,
  74734102207, 74583731782, 74432644567, 74280840182, 74128318220, 73975078242, 73821119781, 73666442336, 73511045373, 73354928323,
  73198090580, 73040531500, 72882250397, 72723246545, 72563519172, 72403067462, 72241890549, 72079987516, 71917357392, 71753999149,
  71589911697, 71425093883, 71259544484, 71093262205, 70926245671, 70758493421, 70590003907, 70420775476, 70250806367, 70080094699,
  69908638455, 69736435465, 69563483385, 69389779660, 69215326414, 69040125814, 68864179908, 68687490582, 68510059770, 68331889367,
  68152981952, 67973338743, 67792961567, 67611852213, 67430012433, 67247443942, 67064148417, 66880127499, 66695382790, 66509915809,
  66323728085, 66136821108, 65949196330, 65760855166, 65571798993, 65382029102, 65191546794, 65000353331, 64808449937, 64615837798,
  64422518011, 64228491684, 64033759886, 63838323648, 63642183959, 63445341770, 63247797991, 63049553493, 62850609052, 62650965458,
  62450623460, 62249583765, 62047847039, 61845413906, 61642285622, 61438463961, 61233949288, 61028742038, 60822842488, 60616250869,
  60408967487, 60200992483, 59992325952, 59782968675, 59572920647, 59362181816, 59150752082, 58938631297, 58725819263, 58512315732,
  58298120538, 58083233329, 57867653703, 57651381203, 57434415458, 57216755901, 56998401910, 56779352950, 56559608284, 56339167558,
  56118030061, 55896194869, 55673660996, 55450427393, 55226492946, 55001856635, 54776517209, 54550473349, 54323723664, 54096266690,
  53868101062, 53639225164, 53409637300, 53179335695, 52948318753, 52716584668, 52484131143, 52250956212, 52017057720, 51782433242,
  51547080573, 51310997060, 51074180344, 50836627512, 50598335836, 50359302387, 50119524100, 49878997809, 49637720188, 49395687739,
  49152896844, 48909343736, 48665024484, 48419935007, 48174071005, 47927428182, 47680001848, 47431787105, 47182778834, 46932971681,
  46682360040, 46430938040, 46178699522, 45925638025, 45671746757, 45417018660, 45161446177, 44905021335, 44647735706, 44389580360,
  44130545818, 43870621991, 43609798110, 43348062678, 43085403277, 42821806501, 42557257799, 42291741274, 42025239441, 41757732857,
  41489199679, 41219614997, 40948949113, 40677807579, 40406198321, 40134107958, 39861517505, 39588434904, 39314857275, 39040875313,
  38766314717, 38491255773, 38215695470, 37939630754, 37663058531, 37385975662, 37108378966, 36830265216, 36551625238, 36272461618,
  35992770989, 35712549933, 35431794984, 35150502621, 34868663083, 34586278942, 34303346516, 34019862080, 33735821826, 33451215432,
  33166045457, 32880307937, 32593998816, 32307113986, 32019649272, 31731600429, 31442963144, 31153726101, 30863891773, 30573455623,
  30282413031, 29990759297, 29698489640, 29405686966, 29112419653, 28818506362, 28523956706, 28228750406, 27932881962, 27636361161,
  27339166915, 27041293430, 26742829824, 26443674903, 26143822487, 25843266300, 25541999905, 25240016746, 24937310145, 24633890400,
  24329733349, 24024831870, 23719178647, 23412784234, 23105622952, 22797687010, 22488987117, 22179496334, 21869263856, 21558242823,
  21246404980, 20933741321, 20620242568, 20305899225, 19990722402, 19674681187, 19357765300, 19039964199, 18721267005, 18401685029,
  18081184256, 17759752831, 17437378565, 17114083200, 16789837586, 16464576340, 16138340010, 15811102124, 15482825566, 15153536197,
  14823173856, 14491773967, 14159262134, 13825659559, 13490937450, 13155074984, 12818056252, 12479856980, 12140451690, 11799821485,
  11457942732, 11114790931, 10770342356, 10424564698, 10077453919, 9728954689, 9379035180, 9027661832, 8674798912, 8320408225,
  7964449992, 7606880657, 7247654795, 6886723067, 6524044027, 6159545811, 5793166620, 5424839426, 5054490708, 4682039776,
  4307398204, 3930467432, 3551141898, 3169290508, 2784772298, 2397425164, 2007059522, 1613452850, 1216333488, 815369657,
  410140892, 0]

private def c170_m0 : List Nat :=
[0, 308243066, 615879189, 922908290, 1229330289, 1535145107, 1840352664, 2144952881, 2448945680, 2752330981,
  3055108706, 3357278777, 3658841116, 3959795644, 4260142284, 4559880959, 4859011590, 5157534101, 5455448415, 5752754455,
  6049452144, 6345541406, 6641022164, 6935894343, 7230157867, 7523812660, 7816858646, 8109295750, 8401123898, 8692343014,
  8982953023, 9272953852, 9562345425, 9851127669, 10139300510, 10426863874, 10713817688, 11000161878, 11285896371, 11571021094,
  11855535975, 12139440941, 12422735920, 12705420839, 12987495627, 13268960212, 13549814523, 13830058488, 14109692036, 14388715097,
  14667127599, 14944929473, 15222120648, 15498701054, 15774670621, 16050029280, 16324776961, 16598913595, 16872439113, 17145353447,
  17417656528, 17689348288, 17960428658, 18230897571, 18500754959, 18770000755, 19038634892, 19306657302, 19574067919, 19840866677,
  20107053509, 20372628349, 20637591132, 20901941791, 21165680262, 21428806480, 21691320379, 21953221895, 22214510964, 22475187521,
  22735251503, 22994702846, 23253541487, 23511767362, 23769380409, 24026380564, 24282767766, 24538541952, 24793703061, 25048251030,
  25302185799, 25555507306, 25808215490, 26060310291, 26311791648, 26562659501, 26812913790, 27062554456, 27311581439, 27559994681,
  27807794122, 28054979704, 28301551368, 28547509057, 28792852713, 29037582278, 29281697695, 29525198907, 29768085857, 30010358489,
  30252016747, 30493060575, 30733489917, 30973304718, 31212504923, 31451090477, 31689061326, 31926417415, 32163158690, 32399285098,
  32634796585, 32869693098, 33103974584, 33337640991, 33570692266, 33803128357, 34034949212, 34266154780, 34496745009, 34726719849,
  34956079248, 35184823156, 35412951523, 35640464299, 35867361435, 36093642881, 36319308587, 36544358505, 36768792587, 36992610783,
  37215813046, 37438399328, 37660369581, 37881723758, 38102461812, 38322583696, 38542089363, 38760978767, 38979251861, 39196908600,
  39413948938, 39630372829, 39846180228, 40061371090, 40275945370, 40489903024, 40703244007, 40915968275, 41128075784, 41339566490,
  41550440349, 41760697318, 41970337353, 42179360412, 42387766451, 42595555428, 42802727300, 43009282024, 43215219558, 43420539861,
  43625242890, 43829328603, 44032796959, 44235647917, 44437881435, 44639497472, 44840495988, 45040876941, 45240640291, 45439785998,
  45638314022, 45836224322, 46033516859, 46230191593, 46426248485, 46621687495, 46816508584, 47010711714, 47204296846, 47397263941,
  47589612961, 47781343868, 47972456624, 48162951192, 48352827534, 48542085613, 48730725393, 48918746836, 49106149906, 49292934567,
  49479100783, 49664648518, 49849577736, 50033888402, 50217580482, 50400653940, 50583108742, 50764944854, 50946162242, 51126760873,
  51306740713, 51486101729, 51664843888, 51842967158, 52020471506, 52197356901, 52373623311, 52549270705, 52724299052, 52898708321,
  53072498483, 53245669507, 53418221363, 53590154022, 53761467456, 53932161635, 54102236532, 54271692118, 54440528366, 54608745249,
  54776342740, 54943320812, 55109679439, 55275418596, 55440538257, 55605038397, 55768918991, 55932180015, 56094821446, 56256843259,
  56418245432, 56579027942, 56739190766, 56898733883, 57057657271, 57215960909, 57373644776, 57530708851, 57687153115, 57842977548,
  57998182131, 58152766845, 58306731672, 58460076594, 58612801593, 58764906652, 58916391754, 59067256883, 59217502023, 59367127158,
  59516132273, 59664517353, 59812282384, 59959427351, 60105952241, 60251857041, 60397141738, 60541806319, 60685850773, 60829275087,
  60972079250, 61114263251, 61255827079, 61396770724, 61537094176, 61676797426, 61815880464, 61954343281, 62092185868, 62229408217,
  62366010320, 62501992169, 62637353757, 62772095077, 62906216122, 63039716885, 63172597360, 63304857540, 63436497420, 63567516995,
  63697916258, 63827695205, 63956853831, 64085392130, 64213310099, 64340607732, 64467285026, 64593341976, 64718778577, 64843594826,
  64967790719, 65091366252, 65214321421, 65336656223, 65458370653, 65579464708, 65699938384, 65819791677, 65939024583, 66057637098,
  66175629218, 66293000938, 66409752254, 66525883161, 66641393654, 66756283728, 66870553377, 66984202596, 67097231378, 67209639717,
  67321427606, 67432595037, 67543142002, 67653068493, 67762374501, 67871060015, 67979125026, 68086569522, 68193393492, 68299596924,
  68405179806, 68510142125, 68614483869, 68718205025, 68821305580, 68923785520, 69025644833, 69126883505, 69227501523, 69327498874,
  69426875545, 69525631524, 69623766797, 69721281353, 69818175179, 69914448264, 70010100596, 70105132164, 70199542958, 70293332967,
  70386502182, 70479050593, 70570978192, 70662284971, 70752970922, 70843036039, 70932480315, 71021303744, 71109506322, 71197088045,
  71284048909, 71370388911, 71456108050, 71541206324, 71625683733, 71709540277, 71792775958, 71875390778, 71957384739, 72038757846,
  72119510103, 72199641516, 72279152091, 72358041836, 72436310759, 72513958869, 72590986177, 72667392694, 72743178431, 72818343402,
  72892887621, 72966811102, 73040113861, 73112795916, 73184857283, 73256297982, 73327118032, 73397317454, 73466896269, 73535854500,
  73604192170, 73671909303, 73739005925, 73805482061, 73871337739, 73936572987, 74001187833, 74065182307, 74128556440, 74191310263,
  74253443808, 74314957108, 74375850198, 74436123111, 74495775884, 74554808552, 74613221153, 74671013724, 74728186303, 74784738930,
  74840671645, 74895984488, 74950677501, 75004750725, 75058204203, 75111037978, 75163252094, 75214846595, 75265821526, 75316176932,
  75365912858, 75415029351, 75463526456, 75511404221, 75558662693, 75605301919, 75651321946, 75696722823, 75741504597, 75785667316,
  75829211028, 75872135782, 75914441625, 75956128606, 75997196772, 76037646172, 76077476853, 76116688862, 76155282247, 76193257054,
  76230613330, 76267351121, 76303470472, 76338971429, 76373854035, 76408118334, 76441764370, 76474792184, 76507201817, 76538993310,
  76570166703, 76600722033, 76630659338, 76659978654, 76688680016, 76716763456, 76744229007, 76771076700, 76797306563, 76822918623,
  76847912906, 76872289435, 76896048232, 76919189317, 76941712707, 76963618417, 76984906460, 77005576846, 77025629583, 77045064676,
  77063882128, 77082081937, 77099664100, 77116628610, 77132975457, 77148704626, 77163816101, 77178309859, 77192185876, 77205444121,
  77218084561, 77230107157, 77241511866, 77252298639, 77262467422, 77272018156, 77280950776, 77289265210, 77296961381, 77304039204,
  77310498587, 77316339430, 77321561625, 77326165055, 77330149595, 77333515127, 77336261544, 77338388749, 77339896659, 77340785198,
  77341054299, 77340703903, 77339733960, 77338144427, 77335935269, 77333106460, 77329657980, 77325589818, 77320901968, 77315594433,
  77309667222, 77303120351, 77295953842, 77288167724, 77279762033, 77270736810, 77261092102, 77250827962, 77239944448, 77228441626,
  77216319566, 77203578345, 77190218043, 77176238747, 77161640548, 77146423541, 77130587826, 77114133508, 77097060695, 77079369500,
  77061060039, 77042132433, 77022586805, 77002423284, 76981642000, 76960243088, 76938226686, 76915592935, 76892341979, 76868473964,
  76843989038, 76818887356, 76793169071, 76766834339, 76739883319, 76712316171, 76684133056, 76655334139, 76625919585, 76595889560,
  76565244233, 76533983773, 76502108349, 76469618133, 76436513297, 76402794014, 76368460456, 76333512796, 76297951208, 76261775865,
  76224986941, 76187584608, 76149569040, 76110940409, 76071698886, 76031844642, 75991377847, 75950298671, 75908607281, 75866303843,
  75823388523, 75779861483, 75735722885, 75690972889, 75645611652, 75599639332, 75553056092, 75505862089, 75458057479, 75409642415,
  75360617045, 75310981514, 75260735965, 75209880534, 75158415358, 75106340569, 75053656295, 75000362658, 74946459776, 74891947762,
  74836826723, 74781096761, 74724757973, 74667810450, 74610254277, 74552089533, 74493316291, 74433934617, 74373944572, 74313346208,
  74252139573, 74190324708, 74127901646, 74064870413, 74001231025, 73936983491, 73872127812, 73806663980, 73740591978, 73673911778,
  73606623345, 73538726632, 73470221584, 73401108135, 73331386208, 73261055715, 73190116558, 73118568627, 73046411799, 72973645940,
  72900270902, 72826286525, 72751692635, 72676489044, 72600675551, 72524251938, 72447217974, 72369573412, 72291317988, 72212451422,
  72132973417, 72052883657, 71972181809, 71890867520, 71808940419, 71726400112, 71643246186, 71559478207, 71475095716, 71390098232,
  71304485249, 71218256235, 71131410631, 71043947850, 70955867276, 70867168263, 70777850134, 70687912176, 70597353643, 70506173751,
  70414371676, 70321946552, 70228897471, 70135223476, 70040923560, 69945996662, 69850441663, 69754257381, 69657442565, 69559995887,
  69461915935, 69363201202, 69263850073, 69163860800, 69063234856, 68961973695, 68860079114, 68757553059, 68654396911, 68550612031,
  68446199736, 68341161350, 68235498178, 68129211507, 68022302605, 67914772695, 67806623007, 67697854753, 67588469126, 67478467299,
  67367850402, 67256619517, 67144775763, 67032320292, 66919254131, 66805578258, 66691293744, 66576401612, 66460902896, 66344798749,
  66228090108, 66110777863, 65992862913, 65874346194, 65755228567, 65635510873, 65515193932, 65394278546, 65272765497, 65150655578,
  65027949562, 64904648172, 64780752110, 64656262091, 64531178808, 64405502998, 64279235314, 64152376295, 64024926521, 63896886554,
  63768257485, 63639039374, 63509232752, 63378838129, 63247855995, 63116286819, 62984131047, 62851389106, 62718061400, 62584148277,
  62449650098, 62314567202, 62178899907, 62042648507, 61905813275, 61768394423, 61630392179, 61491806747, 61352638309, 61212887021,
  61072552980, 60931636295, 60790137053, 60648055316, 60505391122, 60362144482, 60218315385, 60073903792, 59928909600, 59783332719,
  59637173034, 59490430403, 59343104658, 59195195602, 59046703529, 58897629132, 58747972034, 58597731916, 58446908343, 58295500848,
  58143509026, 57990932349, 57837770259, 57684022725, 57529689122, 57374768790, 57219261038, 57063165140, 56906480337, 56749205833,
  56591340899, 56432884667, 56273836233, 56114194655, 55953959059, 55793128424, 55631701689, 55469677864, 55307055804, 55143834662,
  54980013319, 54815590497, 54650564872, 54484935073, 54318699682, 54151857354, 53984406570, 53816345760, 53647673300, 53478387513,
  53308486797, 53137969359, 52966833348, 52795076852, 52622698097, 52449695148, 52276065698, 52101807690, 51926918925, 51751396997,
  51575239668, 51398444357, 51221008708, 51042929940, 50864205414, 50684832336, 50504807807, 50324128850, 50142792363, 49960795112,
  49778133771, 49594804894, 49410804911, 49226130133, 49040776703, 48854740762, 48668018148, 48480604535, 48292495427, 48103686142,
  47914171800, 47723947317, 47533007381, 47341346444, 47148958699, 46955838129, 46761978329, 46567372566, 46372013754, 46175894412,
  45979006629, 45781342018, 45582891659, 45383646063, 45183595021, 44982727552, 44781031782, 44578494786, 44375102396, 44170838918,
  43965686777, 43759625987, 43552632492, 43345251196, 43137480359, 42929379820, 42720976825, 42512176952, 42302978399, 42093375078,
  41883369413, 41672959545, 41462143593, 41250919658, 41039281432, 40827231365, 40614767498, 40401887848, 40188590414, 39974868651,
  39760715929, 39546139290, 39331145861, 39115715031, 38899839941, 38683537138, 38466799731, 38249630258, 38032050410, 37814024411,
  37595545117, 37376615020, 37157241547, 36937412493, 36717125428, 36496377884, 36275167383, 36053491405, 35831352504, 35608748132,
  35385670535, 35162117057, 34938090286, 34713587533, 34488616719, 34263164461, 34037211773, 33810766593, 33583826038, 33356480800,
  33128556576, 32900133650, 32671209006, 32441779589, 32211842300, 31981393998, 31750431498, 31518951571, 31286945038, 31054414484,
  30821356537, 30587767776, 30353644730, 30118983877, 29883775450, 29648022018, 29411719897, 29174865356, 28937454584, 28699477254,
  28460935922, 28221826620, 27982145287, 27741887811, 27501050013, 27259627644, 27017616384, 26775004914, 26531795702, 26287984205,
  26043565799, 25798535779, 25552889358, 25306709437, 25060064389, 24812772869, 24564844485, 24316258951, 24067010761, 23817109696,
  23566534662, 23315279859, 23063434397, 22810897077, 22557661711, 22303722016, 22049071547, 21793703741, 21537611912, 21280806351,
  21023262887, 20764974389, 20505933533, 20246150865, 19985600696, 19724275226, 19462185154, 19199303531, 18935679541, 18671266314,
  18406035583, 18139978331, 17873085269, 17605346889, 17336774288, 17067336542, 16797023356, 16525824175, 16253728104, 15980746440,
  15706845154, 15432012373, 15156235891, 14879537433, 14601887830, 14323221681, 14043579514, 13762934836, 13481250510, 13198552373,
  12914780241, 12629969512, 12344045766, 12057030175, 11768893920, 11479616146, 11189180912, 10897563910, 10604739627, 10310689127,
  10015388735, 9718813909, 9420940877, 9121737279, 8821199026, 8519270730, 8215920502, 7911114716, 7604817568, 7296990784,
  6987594500, 6676585068, 6363916960, 6049540725, 5733414790, 5415467151, 5095635852, 4773853685, 4450046924, 4124134643,
  3796028141, 3465628531, 3132829862, 2797500563, 2459499071, 2118662516, 1774800290, 1427688439, 1077053155, 722559077,
  363778577, 0]

private def c170_out : List Nat :=
[0, 301669848, 602740207, 903211055, 1203082370, 1502354130, 1801026314, 2099098900, 2396571866, 2693445190,
  2989718851, 3285392827, 3580467097, 3874941640, 4168816434, 4462091457, 4754766689, 5046842108, 5338317692, 5629193421,
  5919469274, 6209145229, 6498221265, 6786697362, 7074573498, 7361849653, 7648525806, 7934601936, 8220078022, 8504954043,
  8789229979, 9072905809, 9355981513, 9638457070, 9920332460, 10201607662, 10482282656, 10762357421, 11041831938, 11320706186,
  11598980144, 11876653793, 12153727113, 12430200083, 12706072684, 12981344895, 13256016697, 13530088070, 13803558994, 14076429449,
  14348699416, 14620368875, 14891437806, 15161906190, 15431774007, 15701041238, 15969707864, 16237773865, 16505239223, 16772103918,
  17038367930, 17304031241, 17569093832, 17833555684, 18097416778, 18360677095, 18623336616, 18885395323, 19146853197, 19407710219,
  19667966371, 19927621635, 20186675992, 20445129424, 20702981913, 20960233441, 21216883989, 21472933540, 21728382075, 21983229577,
  22237476028, 22491121410, 22744165706, 22996608898, 23248450968, 23499691900, 23750331676, 24000370278, 24249807690, 24498643894,
  24746878874, 24994512612, 25241545092, 25487976297, 25733806211, 25979034817, 26223662098, 26467688038, 26711112621, 26953935830,
  27196157650, 27437778064, 27678797057, 27919214612, 28159030714, 28398245348, 28636858497, 28874870147, 29112280282, 29349088886,
  29585295945, 29820901443, 30055905366, 30290307698, 30524108425, 30757307532, 30989905005, 31221900829, 31453294989, 31684087472,
  31914278263, 32143867348, 32372854713, 32601240343, 32829024226, 33056206347, 33282786693, 33508765250, 33734142005, 33958916944,
  34183090054, 34406661322, 34629630735, 34851998279, 35073763942, 35294927711, 35515489573, 35735449516, 35954807526, 36173563592,
  36391717700, 36609269839, 36826219996, 37042568159, 37258314315, 37473458453, 37688000560, 37901940624, 38115278634, 38328014577,
  38540148442, 38751680216, 38962609888, 39172937447, 39382662880, 39591786176, 39800307323, 40008226309, 40215543123, 40422257753,
  40628370188, 40833880416, 41038788425, 41243094203, 41446797739, 41649899022, 41852398039, 42054294779, 42255589230, 42456281381,
  42656371219, 42855858733, 43054743912, 43253026743, 43450707215, 43647785316, 43844261034, 44040134358, 44235405275, 44430073774,
  44624139843, 44817603470, 45010464643, 45202723351, 45394379582, 45585433324, 45775884565, 45965733293, 46154979496, 46343623163,
  46531664282, 46719102842, 46905938830, 47092172235, 47277803045, 47462831249, 47647256835, 47831079792, 48014300108, 48196917772,
  48378932773, 48560345099, 48741154739, 48921361682, 49100965916, 49279967431, 49458366216, 49636162260, 49813355552, 49989946082,
  50165933838, 50341318811, 50516100990, 50690280365, 50863856925, 51036830661, 51209201563, 51380969620, 51552134824, 51722697164,
  51892656632, 52062013218, 52230766912, 52398917706, 52566465591, 52733410559, 52899752600, 53065491707, 53230627871, 53395161084,
  53559091339, 53722418627, 53885142941, 54047264274, 54208782619, 54369697968, 54530010315, 54689719654, 54848825977, 55007329279,
  55165229554, 55322526795, 55479220997, 55635312155, 55790800264, 55945685318, 56099967313, 56253646244, 56406722106, 56559194896,
  56711064609, 56862331242, 57012994791, 57163055253, 57312512624, 57461366902, 57609618084, 57757266167, 57904311149, 58050753029,
  58196591804, 58341827472, 58486460032, 58630489483, 58773915824, 58916739053, 59058959170, 59200576175, 59341590067, 59482000847,
  59621808514, 59761013068, 59899614510, 60037612840, 60175008059, 60311800168, 60447989168, 60583575061, 60718557847, 60852937528,
  60986714106, 61119887582, 61252457958, 61384425236, 61515789418, 61646550506, 61776708502, 61906263408, 62035215227, 62163563961,
  62291309613, 62418452184, 62544991677, 62670928095, 62796261440, 62920991714, 63045118920, 63168643060, 63291564136, 63413882150,
  63535597105, 63656709002, 63777217843, 63897123630, 64016426364, 64135126046, 64253222677, 64370716259, 64487606791, 64603894274,
  64719578708, 64834660093, 64949138428, 65063013712, 65176285944, 65288955122, 65401021243, 65512484305, 65623344304, 65733601236,
  65843255096, 65952305880, 66060753582, 66168598195, 66275839711, 66382478123, 66488513421, 66593945596, 66698774637, 66803000534,
  66906623275, 67009642848, 67112059241, 67213872441, 67315082435, 67415689210, 67515692753, 67615093050, 67713890087, 67812083850,
  67909674325, 68006661498, 68103045355, 68198825883, 68294003067, 68388576894, 68482547351, 68575914424, 68668678100, 68760838367,
  68852395212, 68943348622, 69033698586, 69123445093, 69212588132, 69301127692, 69389063762, 69476396334, 69563125398, 69649250945,
  69734772968, 69819691459, 69904006411, 69987717818, 70070825674, 70153329974, 70235230713, 70316527888, 70397221496, 70477311535,
  70556798002, 70635680897, 70713960220, 70791635971, 70868708151, 70945176762, 71021041807, 71096303290, 71170961215, 71245015586,
  71318466410, 71391313693, 71463557442, 71535197666, 71606234373, 71676667574, 71746497278, 71815723497, 71884346243, 71952365528,
  72019781366, 72086593771, 72152802758, 72218408343, 72283410543, 72347809374, 72411604855, 72474797004, 72537385841, 72599371385,
  72660753657, 72721532679, 72781708472, 72841281059, 72900250464, 72958616710, 73016379821, 73073539823, 73130096741, 73186050602,
  73241401432, 73296149259, 73350294110, 73403836014, 73456774999, 73509111094, 73560844330, 73611974736, 73662502342, 73712427179,
  73761749278, 73810468670, 73858585386, 73906099458, 73953010918, 73999319798, 74045026130, 74090129945, 74134631276, 74178530155,
  74221826613, 74264520683, 74306612396, 74348101783, 74388988876, 74429273706, 74468956304, 74508036699, 74546514922, 74584391002,
  74621664968, 74658336848, 74694406670, 74729874461, 74764740247, 74799004053, 74832665905, 74865725825, 74898183837, 74930039962,
  74961294221, 74991946633, 75021997216, 75051445987, 75080292961, 75108538152, 75136181573, 75163223234, 75189663144, 75215501311,
  75240737740, 75265372434, 75289405395, 75312836621, 75335666110, 75357893856, 75379519851, 75400544085, 75420966545, 75440787214,
  75460006074, 75478623102, 75496638274, 75514051561, 75530862931, 75547072348, 75562679773, 75577685163, 75592088470, 75605889642,
  75619088623, 75631685353, 75643679765, 75655071788, 75665861346, 75676048357, 75685632733, 75694614380, 75702993196, 75710769074,
  75717941899, 75724511548, 75730477889, 75735840783, 75740600079, 75744755637, 75748307325, 75751255023, 75753598622, 75755338022,
  75756473130, 75757003863, 75756930145, 75756251908, 75754969091, 75753081641, 75750589512, 75747492666, 75743791071, 75739484703,
  75734573544, 75729057582, 75722936812, 75716211235, 75708880859, 75700945697, 75692405768, 75683261096, 75673511712, 75663157651,
  75652198955, 75640635671, 75628467851, 75615695552, 75602318835, 75588337766, 75573752415, 75558562856, 75542769168, 75526371432,
  75509369735, 75491764167, 75473554820, 75454741792, 75435325183, 75415305095, 75394681636, 75373454916, 75351625046, 75329192141,
  75306156317, 75282517698, 75258276404, 75233432560, 75207986292, 75181937728, 75155286997, 75128034231, 75100179562, 75071723125,
  75042665054, 75013005486, 74982744558, 74951882408, 74920419175, 74888354999, 74855690019, 74822424374, 74788558205, 74754091651,
  74719024853, 74683357950, 74647091081, 74610224384, 74572757998, 74534692059, 74496026704, 74456762067, 74416898282, 74376435482,
  74335373797, 74293713356, 74251454287, 74208596714, 74165140761, 74121086552, 74076434214, 74031183871, 73985335645, 73938889653,
  73891846009, 73844204824, 73795966204, 73747130253, 73697697072, 73647666759, 73597039407, 73545815103, 73493993931, 73441575968,
  73388561286, 73334949954, 73280742033, 73225937579, 73170536642, 73114539267, 73057945492, 73000755348, 72942968860, 72884586046,
  72825606918, 72766031483, 72705859739, 72645091677, 72583727279, 72521766518, 72459209360, 72396055762, 72332305672, 72267959028,
  72203015759, 72137475784, 72071339013, 72004605344, 71937274666, 71869346856, 71800821782, 71731699298, 71661979247, 71591661459,
  71520745752, 71449231931, 71377119787, 71304409099, 71231099629, 71157191126, 71082683323, 71007575939, 70931868675, 70855561217,
  70778653233, 70701144373, 70623034269, 70544322534, 70465008762, 70385092525, 70304573376, 70223450845, 70141724441, 70059393647,
  69976457923, 69892916703, 69808769393, 69724015373, 69638653993, 69552684573, 69466106401, 69378918731, 69291120783, 69202711738,
  69113690739, 69024056887, 68933809238, 68842946803, 68751468541, 68659373357, 68566660099, 68473327551, 68379374428, 68284799370,
  68189600931, 68093777571, 67997327641, 67900249360, 67802544143, 67704213387, 67605258832, 67505682368, 67405485319, 67304668990,
  67203234643, 67101183546, 66998516950, 66895236087, 66791342170, 66686836369, 66581719860, 66475993801, 66369659333, 66262717576,
  66155169607, 66047016457, 65938259192, 65828898914, 65718936597, 65608373169, 65497209650, 65385447014, 65273086243, 65160128442,
  65046574498, 64932425251, 64817681552, 64702344289, 64586414274, 64469892299, 64352779138, 64235075546, 64116782257, 63997900017,
  63878429552, 63758371539, 63637726634, 63516495506, 63394678804, 63272277218, 63149291357, 63025721715, 62901568828, 62776833213,
  62651515917, 62525616957, 62399136820, 62272075974, 62144434865, 62016213919, 61887413541, 61758034115, 61628076004, 61497539513,
  61366424963, 61234732651, 61102462854, 60969615825, 60836191797, 60702190943, 60567613450, 60432459482, 60296729181, 60160422665,
  60023539991, 59886081230, 59748046430, 59609435615, 59470248784, 59330485911, 59190146947, 59049231816, 58907740377, 58765672503,
  58623028043, 58479806818, 58336008623, 58191633227, 58046680886, 57901152258, 57755046930, 57608364549, 57461104643, 57313266711,
  57164850313, 57015854888, 56866279842, 56716125111, 56565390035, 56414073922, 56262176046, 56109695649, 55956631937, 55802984083,
  55648751324, 55493932761, 55338527456, 55182534436, 55025952794, 54868781478, 54711019396, 54552665526, 54393718692, 54234178015,
  54074042346, 53913310377, 53751980753, 53590052073, 53427522888, 53264391824, 53100657332, 52936317812, 52771371611, 52605817022,
  52439652415, 52272875968, 52105485801, 51937479973, 51768856682, 51599613965, 51429749487, 51259261163, 51088146766, 50916403863,
  50744030188, 50571023133, 50397380315, 50223098926, 50048176300, 49872609617, 49696395951, 49519532299, 49342015533, 49163842393,
  48985009527, 48805513463, 48625350606, 48444517242, 48263009488, 48080823460, 47897954971, 47714399671, 47530153039, 47345210368,
  47159566755, 46973217090, 46786156038, 46598378026, 46409877224, 46220647592, 46030682701, 45839975795, 45648519764, 45456307104,
  45263329881, 45069579686, 44875047576, 44679724039, 44483598844, 44286660988, 44088898575, 43890298657, 43690847044, 43490528021,
  43289323992, 43087214948, 42884176812, 42680750875, 42476935397, 42272790217, 42068342581, 41863498067, 41658254873, 41452606911,
  41246556605, 41040102096, 40833241503, 40625972927, 40418290060, 40210195353, 40001686845, 39792762554, 39583420479, 39373654075,
  39163456712, 38952835432, 38741797362, 38530321891, 38318402160, 38106054716, 37893272668, 37680058555, 37466434066, 37252363426,
  37037839491, 36822864753, 36607446639, 36391572944, 36175241238, 35958449053, 35741193911, 35523473292, 35305289751, 35086640738,
  34867518500, 34647920381, 34427848969, 34207301575, 33986286120, 33764789221, 33542791892, 33320302071, 33097316875, 32873926996,
  32649958131, 32425490564, 32200521279, 31975047221, 31749065291, 31522572348, 31295565207, 31068040639, 30839989465, 30611414270,
  30382311682, 30152678280, 29922510593, 29691805099, 29460552031, 29228753959, 28996407197, 28763508015, 28530052602, 28296030632,
  28061444659, 27826290716, 27590564742, 27354262625, 27117380186, 26879913176, 26641857275, 26403201164, 26163947311, 25924091173,
  25683628126, 25442553465, 25200862403, 24958637841, 24715948152, 24472611991, 24228638966, 23984008791, 23738715960, 23492770254,
  23246150579, 22998851135, 22750961032, 22502379071, 22253099064, 22003114728, 21752419618, 21501007171, 21248870702, 20996020500,
  20742432395, 20488099256, 20233013759, 19977186450, 19720591640, 19463221529, 19205086816, 18946160552, 18686491921, 18426034053,
  18164758681, 17902656788, 17639719085, 17375936064, 17111318822, 16845836435, 16579478608, 16312234786, 16044094075, 15775067770,
  15505121843, 15234244421, 14962423298, 14689680199, 14415985955, 14141275165, 13865588357, 13588899038, 13311170071, 13032427293,
  12752610520, 12471755151, 12189786764, 11906726533, 11622545637, 11337223222, 11050743347, 10763081704, 10474212780, 10184117639,
  9892772606, 9600153139, 9306235466, 9010987227, 8714404333, 8416431396, 8117036527, 7816186100, 7513844311, 7209972886,
  6904531961, 6597477888, 6288765139, 5978344263, 5666173687, 5352181407, 5036305467, 4718478659, 4398627257, 4076670335,
  3752519192, 3426074941, 3097231631, 2765857691, 2431811558, 2094930362, 1755023495, 1411867003, 1065187078, 714648359,
  359823218, 0]

private def c171_out : List Nat :=
[0, 300036226, 599476017, 898319356, 1196566225, 1494216607, 1791270485, 2087727842, 2383588660, 2678852922,
  2973520611, 3267591710, 3561066202, 3853944070, 4146225297, 4437909866, 4728997760, 5019488962, 5309383455, 5598681222,
  5887382246, 6175486511, 6462994000, 6749904696, 7036218582, 7321935642, 7607055859, 7891579217, 8175505699, 8458835288,
  8741567968, 9023703722, 9305242534, 9586184388, 9866529267, 10146277155, 10425428035, 10703981891, 10981938707, 11259298467,
  11536061154, 11812226753, 12087795247, 12362766620, 12637140856, 12910917939, 13184097853, 13456680582, 13728666110, 14000054422,
  14270845501, 14541039332, 14810635898, 15079635185, 15348037176, 15615841856, 15883049209, 16149659220, 16415671873, 16681087153,
  16945905044, 17210125531, 17473748598, 17736774230, 17999202412, 18261033129, 18522266366, 18782902107, 19042940338, 19302381043,
  19561224208, 19819469818, 20077117857, 20334168311, 20590621166, 20846476406, 21101734017, 21356393985, 21610456295, 21863920932,
  22116787882, 22369057131, 22620728664, 22871802468, 23122278528, 23372156830, 23621437360, 23870120104, 24118205048, 24365692179,
  24612581482, 24858872944, 25104566551, 25349662290, 25594160148, 25838060110, 26081362164, 26324066296, 26566172493, 26807680742,
  27048591030, 27288903344, 27528617671, 27767733998, 28006252313, 28244172602, 28481494854, 28718219055, 28954345193, 29189873256,
  29424803231, 29659135107, 29892868871, 30126004511, 30358542014, 30590481369, 30821822565, 31052565589, 31282710429, 31512257074,
  31741205513, 31969555734, 32197307725, 32424461475, 32651016973, 32876974208, 33102333168, 33327093843, 33551256221, 33774820292,
  33997786044, 34220153467, 34441922550, 34663093282, 34883665653, 35103639652, 35323015268, 35541792491, 35759971311, 35977551717,
  36194533698, 36410917245, 36626702347, 36841888994, 37056477176, 37270466883, 37483858104, 37696650829, 37908845048, 38120440752,
  38331437930, 38541836572, 38751636667, 38960838206, 39169441179, 39377445575, 39584851385, 39791658598, 39997867204, 40203477193,
  40408488555, 40612901280, 40816715357, 41019930776, 41222547526, 41424565598, 41625984981, 41826805664, 42027027637, 42226650889,
  42425675410, 42624101190, 42821928218, 43019156483, 43215785974, 43411816681, 43607248593, 43802081700, 43996315991, 44189951455,
  44382988081, 44575425858, 44767264776, 44958504824, 45149145991, 45339188266, 45528631638, 45717476096, 45905721630, 46093368229,
  46280415882, 46466864578, 46652714307, 46837965058, 47022616820, 47206669582, 47390123334, 47572978065, 47755233764, 47936890421,
  48117948026, 48298406568, 48478266036, 48657526421, 48836187712, 49014249899, 49191712971, 49368576919, 49544841733, 49720507403,
  49895573919, 50070041271, 50243909450, 50417178446, 50589848250, 50761918853, 50933390245, 51104262418, 51274535362, 51444209068,
  51613283528, 51781758733, 51949634675, 52116911345, 52283588736, 52449666839, 52615145646, 52780025150, 52944305343, 53107986217,
  53271067765, 53433549980, 53595432855, 53756716383, 53917400558, 54077485373, 54236970822, 54395856898, 54554143596, 54711830910,
  54868918834, 55025407363, 55181296491, 55336586214, 55491276526, 55645367423, 55798858900, 55951750953, 56104043578, 56255736770,
  56406830526, 56557324843, 56707219717, 56856515144, 57005211122, 57153307647, 57300804717, 57447702330, 57594000483, 57739699174,
  57884798401, 58029298162, 58173198455, 58316499279, 58459200633, 58601302515, 58742804925, 58883707861, 59024011323, 59163715310,
  59302819822, 59441324858, 59579230419, 59716536504, 59853243113, 59989350247, 60124857905, 60259766088, 60394074797, 60527784032,
  60660893793, 60793404081, 60925314897, 61056626242, 61187338116, 61317450521, 61446963457, 61575876925, 61704190926, 61831905460,
  61959020528, 62085536131, 62211452270, 62336768945, 62461486157, 62585603906, 62709122193, 62832041018, 62954360380, 63076080280,
  63197200717, 63317721691, 63437643200, 63556965244, 63675687822, 63793810932, 63911334572, 64028258739, 64144583432, 64260308647,
  64375434381, 64489960630, 64603887390, 64717214655, 64829942421, 64942070682, 65053599431, 65164528661, 65274858364, 65384588531,
  65493719153, 65602250220, 65710181721, 65817513644, 65924245977, 66030378707, 66135911820, 66240845303, 66345179141, 66448913319,
  66552047822, 66654582635, 66756517743, 66857853129, 66958588778, 67058724673, 67158260799, 67257197139, 67355533677, 67453270397,
  67550407283, 67646944320, 67742881491, 67838218781, 67932956175, 68027093658, 68120631215, 68213568831, 68305906492, 68397644185,
  68488781896, 68579319612, 68669257321, 68758595010, 68847332668, 68935470284, 69023007848, 69109945349, 69196282778, 69282020127,
  69367157386, 69451694549, 69535631608, 69618968557, 69701705390, 69783842103, 69865378691, 69946315150, 70026651477, 70106387670,
  70185523728, 70264059650, 70341995436, 70419331086, 70496066602, 70572201986, 70647737241, 70722672371, 70797007380, 70870742274,
  70943877058, 71016411739, 71088346325, 71159680824, 71230415245, 71300549598, 71370083893, 71439018142, 71507352357, 71575086550,
  71642220735, 71708754926, 71774689138, 71840023386, 71904757687, 71968892057, 72032426515, 72095361078, 72157695766, 72219430598,
  72280565594, 72341100775, 72401036162, 72460371778, 72519107644, 72577243784, 72634780221, 72691716980, 72748054085, 72803791562,
  72858929436, 72913467733, 72967406480, 73020745703, 73073485430, 73125625689, 73177166507, 73228107912, 73278449933, 73328192598,
  73377335937, 73425879978, 73473824750, 73521170282, 73567916604, 73614063745, 73659611733, 73704560598, 73748910369, 73792661074,
  73835812742, 73878365402, 73920319081, 73961673807, 74002429607, 74042586509, 74082144538, 74121103721, 74159464083, 74197225649,
  74234388442, 74270952486, 74306917804, 74342284417, 74377052345, 74411221609, 74444792227, 74477764216, 74510137593, 74541912373,
  74573088570, 74603666196, 74633645263, 74663025779, 74691807753, 74719991190, 74747576095, 74774562471, 74800950318, 74826739634,
  74851930416, 74876522658, 74900516351, 74923911485, 74946708046, 74968906019, 74990505385, 75011506122, 75031908206, 75051711609,
  75070916300, 75089522245, 75107529405, 75124937738, 75141747199, 75157957738, 75173569301, 75188581830, 75202995261, 75216809527,
  75230024554, 75242640264, 75254656573, 75266073392, 75276890624, 75287108167, 75296725911, 75305743740, 75314161529, 75321979146,
  75329196449, 75335813288, 75341829521, 75347245015, 75352059646, 75356273301, 75359885878, 75362897283, 75365307431, 75367116244,
  75368323651, 75368929590, 75368934006, 75368336851, 75367138084, 75365337671, 75362935585, 75359931805, 75356326317, 75352119114,
  75347310194, 75341899561, 75335887225, 75329273203, 75322057516, 75314240190, 75305821258, 75296800758, 75287178734, 75276955235,
  75266130313, 75254704026, 75242676437, 75230047612, 75216817623, 75202986544, 75188554453, 75173521433, 75157887570, 75141652954,
  75124817678, 75107381838, 75089345534, 75070708868, 75051471946, 75031634877, 75011197772, 74990160743, 74968523907, 74946287384,
  74923451295, 74900015761, 74875980907, 74851346858, 74826113742, 74800281689, 74773850828, 74746821291, 74719193211, 74690966722,
  74662141958, 74632719054, 74602698147, 74572079372, 74540862866, 74509048766, 74476637209, 74443628331, 74410022268, 74375819157,
  74341019133, 74305622331, 74269628886, 74233038930, 74195852596, 74158070015, 74119691317, 74080716631, 74041146083, 74000979798,
  73960217899, 73918860507, 73876907742, 73834359723, 73791216573, 73747478411, 73703145355, 73658217518, 73612695009, 73566577935,
  73519866399, 73472560498, 73424660330, 73376165988, 73327077560, 73277395130, 73227118776, 73176248571, 73124784583, 73072726876,
  73020075507, 72966830527, 72912991982, 72858559912, 72803534351, 72747915325, 72691702856, 72634896957, 72577497636, 72519504896,
  72460918730, 72401739124, 72341966057, 72281599498, 72220639409, 72159085743, 72096938443, 72034197444, 71970862671, 71906934040,
  71842411456, 71777294815, 71711584001, 71645278889, 71578379342, 71510885211, 71442796337, 71374112546, 71304833653, 71234959461,
  71164489757, 71093424317, 71021762902, 70949505258, 70876651116, 70803200192, 70729152185, 70654506780, 70579263642, 70503422420,
  70426982745, 70349944228, 70272306462, 70194069018, 70115231449, 70035793284, 69955754031, 69875113175, 69793870174, 69712024463,
  69629575449, 69546522513, 69462865006, 69378602249, 69293733532, 69208258111, 69122175208, 69035484007, 68948183655, 68860273255,
  68771751869, 68682618511, 68592872146, 68502511684, 68411535979, 68319943822, 68227733936, 68134904968, 68041455482, 67947383948,
  67852688728, 67757368054, 67661423327, 67564855927, 67467667218, 67369858906, 67271432845, 67172390327, 67072732625, 66972460970,
  66871576599, 66770080732, 66667974570, 66565259296, 66461936049, 66358005976, 66253470207, 66148329851, 66042586001, 65936239705,
  65829291966, 65721743822, 65613596346, 65504850486, 65395507143, 65285567310, 65175031933, 65063901969, 64952178494, 64839862371,
  64726954414, 64613455448, 64499366337, 64384687867, 64269420807, 64153565905, 64037123892, 63920095480, 63802481390, 63684282326,
  63565498941, 63446131869, 63326181755, 63205649226, 63084534950, 62962839514, 62840563391, 62717707095, 62594271123, 62470256498,
  62345663218, 62220491751, 62094742544, 61968416024, 61841512596, 61714032647, 61585976540, 61457344619, 61328137172, 61198354500,
  61067996882, 60937064577, 60805557821, 60673476829, 60540821756, 60407592772, 60273790025, 60139413639, 60004463717, 59868940299,
  59732843441, 59596173174, 59458929507, 59321112424, 59182721884, 59043757823, 58904220150, 58764108710, 58623423363, 58482163942,
  58340330256, 58197922086, 58054939188, 57911381802, 57767250568, 57622545061, 57477264915, 57331409647, 57184978746, 57037971760,
  56890388117, 56742227213, 56593488970, 56444172719, 56294277757, 56143803350, 55992748730, 55841113095, 55688895609, 55536095500,
  55382711861, 55228743747, 55074190176, 54919050234, 54763322861, 54607006959, 54450101499, 54292605299, 54134517472, 53975836863,
  53816562157, 53656691995, 53496224972, 53335159635, 53173494604, 53011228327, 52848359200, 52684885568, 52520805721, 52356118025,
  52190820656, 52024911733, 51858389313, 51691251593, 51523496608, 51355122023, 51186125754, 51016505574, 50846259052, 50675383922,
  50503877579, 50331737641, 50158961304, 49985545905, 49811488628, 49636786550, 49461436674, 49285435877, 49108780905, 48931468413,
  48753494937, 48574856890, 48395550566, 48215572092, 48034917593, 47853582894, 47671563658, 47488855376, 47305453355, 47121352708,
  46936548341, 46751034937, 46564806942, 46377858545, 46190183728, 46001776085, 45812628886, 45622735048, 45432087097, 45240677130,
  45048496772, 44855537118, 44661788696, 44467241319, 44271884033, 44075704994, 43878691315, 43680828872, 43482102024, 43282493260,
  43081982671, 42880546302, 42678723864, 42476513625, 42273913845, 42070984363, 41867752425, 41664123609, 41460096113, 41255663849,
  41050829241, 40845590430, 40639945535, 40433892657, 40227425487, 40020546477, 39813253667, 39605545074, 39397418697, 39188867991,
  38979886326, 38770480744, 38560658372, 38350398599, 38139694566, 37928562820, 37716996470, 37504998054, 37292589263, 37079734321,
  36866426084, 36652667044, 36438464628, 36223806631, 36008690623, 35793114136, 35577074692, 35360569771, 35143601927, 34926168612,
  34708262072, 34489879651, 34271023937, 34051692241, 33831892484, 33611611283, 33390829652, 33169555529, 32947786031, 32725611850,
  32502858683, 32279606814, 32055853227, 31831594867, 31606828635, 31381551390, 31155759947, 30929451077, 30702615601, 30475256104,
  30247369214, 30018951510, 29789999521, 29560509725, 29330472355, 29099889980, 28868758916, 28637075432, 28404835717, 28172029444,
  27938659169, 27704720924, 27470210648, 27235124229, 26999457488, 26763206176, 26526365973, 26288925560, 26050887405, 25812246965,
  25572999616, 25333140653, 25092665289, 24851656425, 24610182434, 24368061971, 24125304644, 23881890167, 23637813034, 23393083026,
  23147679049, 22901595303, 22654920898, 22407554635, 22159490326, 21910721688, 21661242276, 21411045527, 21160124755, 20908490251,
  20656117844, 20403000403, 20149130604, 19894518993, 19639139881, 19382985468, 19126066452, 18868355886, 18609902953, 18350660783,
  18090601109, 17829714914, 17567992909, 17305425586, 17042024042, 16777757353, 16512615224, 16246587100, 15979662086, 15711851479,
  15443121250, 15173459525, 14902854100, 14631326699, 14358848153, 14085353061, 13810881951, 13535408330, 13258895061, 12981367981,
  12702766905, 12423127233, 12142374544, 11860530010, 11577564812, 11293458095, 11008193918, 10721747973, 10434094747, 10145215304,
  9855085969, 9563682199, 9270980224, 8976947683, 8681580487, 8384823248, 8086644077, 7787009348, 7485883257, 7183227530,
  6879002303, 6573163928, 6265666877, 5956461699, 5645506821, 5332730239, 5018069997, 4701458887, 4382823183, 4062081959,
  3739146514, 3413917961, 3086290349, 2756132107, 2423301672, 2087636174, 1748945005, 1407004211, 1061539984, 712216963,
  358607520, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 1001 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 871 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118698447 119618590 1000000 tailC_130_1024 871 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 817213559256 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    817213559256 * 920143 ^ 300 ≤ 12 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 12 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 1001, (runPrimalTours 1001 130 1024 300 (gsInitList180 1001)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 1001) (b := 130) (epsP := 1024) (s_sub_b := 871) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118698447) (bp := 119618590) (p := 920143) (q := 1000000)
    (D := 1000000000) (A := 817213559256) (B := 12) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 1001 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 831) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 1001 170 44000 9 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 831) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 1001 170 44000 23 u130 = c170_out := by
  have ha0 : runPrimalTours 1001 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 1001 170 44000 23 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 1001 170 44000 t u130) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 1001 170 44000 14 9 u130).trans
        ((congrArg (runPrimalTours 1001 170 44000 9) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 1001 171 44000 4 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 830) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 1001 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 1001 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 298367832 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 1001 W14_D_FIN W14_EPS_172 (runCone 1001 w14OuterCone c171_out) = 298367832 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 298367832 D24 (72740005 * 72740005) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 1001 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 1001 1001 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 1001 1001 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 1001, (gsSchedUQ24_180 1001 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 1001 w14OuterStages = (runPrimalTours 1001 171 W14_EPS_172 4 (runPrimalTours 1001 170 W14_EPS_172 23 (runPrimalTours 1001 130 W14_EPS_PRE 300 (gsInitList180 1001)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 1001 w14OuterStages = (runPrimalTours 1001 171 44000 4 (runPrimalTours 1001 170 44000 23 (runPrimalTours 1001 130 1024 300 (gsInitList180 1001)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 1001, (runPrimalTours 1001 170 44000 23 (runPrimalTours 1001 130 1024 300 (gsInitList180 1001))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 1001 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 1001) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 1001) (le_refl 1001)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 1001) (le_refl 1001)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 298367832 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 1001 W14_D_FIN W14_EPS_172
            (runCone 1001 w14OuterCone (gsSchedUQ24_180 1001 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 1001 W14_D_FIN W14_EPS_172 (runCone 1001 w14OuterCone c171_out) := hmono_n
      _ = 298367832 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((298367832 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((72740005 * 72740005 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
