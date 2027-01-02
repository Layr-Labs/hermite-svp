import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 975` Hermite Multiplier (`gamma = 57346994 / 10000 = 5734.699400`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 170x21 -> 171x6` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `290389805` (`gamma_exact = 5734.699248 <= 5734.699400`).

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
def W14_GAMMA_NUM : Nat := 57346994
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 170 21 W14_EPS_172
  , .primal 171 6 W14_EPS_172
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
[0, 2460214912, 4915378048, 7365489408, 9810548992, 12250556800, 14685512832, 17115417088, 19540269568, 21960070272,
  24374819200, 26784516352, 29189161728, 31588755328, 33983297152, 36372787200, 38757225472, 41136611968, 43510946688, 45880229632,
  48244460800, 50603640192, 52957767808, 55306843648, 57650867712, 59989840000, 62323760512, 64652629248, 66976446208, 69295211392,
  71608924800, 73917586432, 76221196288, 78519754368, 80813260672, 83101715200, 85385117952, 87663468928, 89936768128, 92205015552,
  94468211200, 96726355072, 98979447168, 101227487488, 103470476032, 105708412800, 107941297792, 110169131008, 112391912448, 114609642112,
  116822320000, 119029946112, 121232520448, 123430043008, 125622513792, 127809932800, 129992300032, 132169615488, 134341879168, 136509091072,
  138671251200, 140828359552, 142980416128, 145127420928, 147269373952, 149406275200, 151538124672, 153664922368, 155786668288, 157903362432,
  160015004800, 162121595392, 164223134208, 166319621248, 168411056512, 170497440000, 172578771712, 174655051648, 176726279808, 178792456192,
  180853580800, 182909653632, 184960674688, 187006643968, 189047561472, 191083427200, 193114241152, 195140003328, 197160713728, 199176372352,
  201186979200, 203192534272, 205193037568, 207188489088, 209178888832, 211164236800, 213144532992, 215119777408, 217089970048, 219055110912,
  221015200000, 222970237312, 224920222848, 226865156608, 228805038592, 230739868800, 232669647232, 234594373888, 236514048768, 238428671872,
  240338243200, 242242762752, 244142230528, 246036646528, 247926010752, 249810323200, 251689583872, 253563792768, 255432949888, 257297055232,
  259156108800, 261010110592, 262859060608, 264702958848, 266541805312, 268375600000, 270204342912, 272028034048, 273846673408, 275660260992,
  277468796800, 279272280832, 281070713088, 282864093568, 284652422272, 286435699200, 288213924352, 289987097728, 291755219328, 293518289152,
  295276307200, 297029273472, 298777187968, 300520050688, 302257861632, 303990620800, 305718328192, 307440983808, 309158587648, 310871139712,
  312578640000, 314281088512, 315978485248, 317670830208, 319358123392, 321040364800, 322717554432, 324389692288, 326056778368, 327718812672,
  329375795200, 331027725952, 332674604928, 334316432128, 335953207552, 337584931200, 339211603072, 340833223168, 342449791488, 344061308032,
  345667772800, 347269185792, 348865547008, 350456856448, 352043114112, 353624320000, 355200474112, 356771576448, 358337627008, 359898625792,
  361454572800, 363005468032, 364551311488, 366092103168, 367627843072, 369158531200, 370684167552, 372204752128, 373720284928, 375230765952,
  376736195200, 378236572672, 379731898368, 381222172288, 382707394432, 384187564800, 385662683392, 387132750208, 388597765248, 390057728512,
  391512640000, 392962499712, 394407307648, 395847063808, 397281768192, 398711420800, 400136021632, 401555570688, 402970067968, 404379513472,
  405783907200, 407183249152, 408577539328, 409966777728, 411350964352, 412730099200, 414104182272, 415473213568, 416837193088, 418196120832,
  419549996800, 420898820992, 422242593408, 423581314048, 424914982912, 426243600000, 427567165312, 428885678848, 430199140608, 431507550592,
  432810908800, 434109215232, 435402469888, 436690672768, 437973823872, 439251923200, 440524970752, 441792966528, 443055910528, 444313802752,
  445566643200, 446814431872, 448057168768, 449294853888, 450527487232, 451755068800, 452977598592, 454195076608, 455407502848, 456614877312,
  457817200000, 459014470912, 460206690048, 461393857408, 462575972992, 463753036800, 464925048832, 466092009088, 467253917568, 468410774272,
  469562579200, 470709332352, 471851033728, 472987683328, 474119281152, 475245827200, 476367321472, 477483763968, 478595154688, 479701493632,
  480802780800, 481899016192, 482990199808, 484076331648, 485157411712, 486233440000, 487304416512, 488370341248, 489431214208, 490487035392,
  491537804800, 492583522432, 493624188288, 494659802368, 495690364672, 496715875200, 497736333952, 498751740928, 499762096128, 500767399552,
  501767651200, 502762851072, 503752999168, 504738095488, 505718140032, 506693132800, 507663073792, 508627963008, 509587800448, 510542586112,
  511492320000, 512437002112, 513376632448, 514311211008, 515240737792, 516165212800, 517084636032, 517999007488, 518908327168, 519812595072,
  520711811200, 521605975552, 522495088128, 523379148928, 524258157952, 525132115200, 526001020672, 526864874368, 527723676288, 528577426432,
  529426124800, 530269771392, 531108366208, 531941909248, 532770400512, 533593840000, 534412227712, 535225563648, 536033847808, 536837080192,
  537635260800, 538428389632, 539216466688, 539999491968, 540777465472, 541550387200, 542318257152, 543081075328, 543838841728, 544591556352,
  545339219200, 546081830272, 546819389568, 547551897088, 548279352832, 549001756800, 549719108992, 550431409408, 551138658048, 551840854912,
  552538000000, 553230093312, 553917134848, 554599124608, 555276062592, 555947948800, 556614783232, 557276565888, 557933296768, 558584975872,
  559231603200, 559873178752, 560509702528, 561141174528, 561767594752, 562388963200, 563005279872, 563616544768, 564222757888, 564823919232,
  565420028800, 566011086592, 566597092608, 567178046848, 567753949312, 568324800000, 568890598912, 569451346048, 570007041408, 570557684992,
  571103276800, 571643816832, 572179305088, 572709741568, 573235126272, 573755459200, 574270740352, 574780969728, 575286147328, 575786273152,
  576281347200, 576771369472, 577256339968, 577736258688, 578211125632, 578680940800, 579145704192, 579605415808, 580060075648, 580509683712,
  580954240000, 581393744512, 581828197248, 582257598208, 582681947392, 583101244800, 583515490432, 583924684288, 584328826368, 584727916672,
  585121955200, 585510941952, 585894876928, 586273760128, 586647591552, 587016371200, 587380099072, 587738775168, 588092399488, 588440972032,
  588784492800, 589122961792, 589456379008, 589784744448, 590108058112, 590426320000, 590739530112, 591047688448, 591350795008, 591648849792,
  591941852800, 592229804032, 592512703488, 592790551168, 593063347072, 593331091200, 593593783552, 593851424128, 594104012928, 594351549952,
  594594035200, 594831468672, 595063850368, 595291180288, 595513458432, 595730684800, 595942859392, 596149982208, 596352053248, 596549072512,
  596741040000, 596927955712, 597109819648, 597286631808, 597458392192, 597625100800, 597786757632, 597943362688, 598094915968, 598241417472,
  598382867200, 598519265152, 598650611328, 598776905728, 598898148352, 599014339200, 599125478272, 599231565568, 599332601088, 599428584832,
  599519516800, 599605396992, 599686225408, 599762002048, 599832726912, 599898400000, 599959021312, 600014590848, 600065108608, 600110574592,
  600150988800, 600186351232, 600216661888, 600241920768, 600262127872, 600277283200, 600287386752, 600292438528, 600292438528, 600287386752,
  600277283200, 600262127872, 600241920768, 600216661888, 600186351232, 600150988800, 600110574592, 600065108608, 600014590848, 599959021312,
  599898400000, 599832726912, 599762002048, 599686225408, 599605396992, 599519516800, 599428584832, 599332601088, 599231565568, 599125478272,
  599014339200, 598898148352, 598776905728, 598650611328, 598519265152, 598382867200, 598241417472, 598094915968, 597943362688, 597786757632,
  597625100800, 597458392192, 597286631808, 597109819648, 596927955712, 596741040000, 596549072512, 596352053248, 596149982208, 595942859392,
  595730684800, 595513458432, 595291180288, 595063850368, 594831468672, 594594035200, 594351549952, 594104012928, 593851424128, 593593783552,
  593331091200, 593063347072, 592790551168, 592512703488, 592229804032, 591941852800, 591648849792, 591350795008, 591047688448, 590739530112,
  590426320000, 590108058112, 589784744448, 589456379008, 589122961792, 588784492800, 588440972032, 588092399488, 587738775168, 587380099072,
  587016371200, 586647591552, 586273760128, 585894876928, 585510941952, 585121955200, 584727916672, 584328826368, 583924684288, 583515490432,
  583101244800, 582681947392, 582257598208, 581828197248, 581393744512, 580954240000, 580509683712, 580060075648, 579605415808, 579145704192,
  578680940800, 578211125632, 577736258688, 577256339968, 576771369472, 576281347200, 575786273152, 575286147328, 574780969728, 574270740352,
  573755459200, 573235126272, 572709741568, 572179305088, 571643816832, 571103276800, 570557684992, 570007041408, 569451346048, 568890598912,
  568324800000, 567753949312, 567178046848, 566597092608, 566011086592, 565420028800, 564823919232, 564222757888, 563616544768, 563005279872,
  562388963200, 561767594752, 561141174528, 560509702528, 559873178752, 559231603200, 558584975872, 557933296768, 557276565888, 556614783232,
  555947948800, 555276062592, 554599124608, 553917134848, 553230093312, 552538000000, 551840854912, 551138658048, 550431409408, 549719108992,
  549001756800, 548279352832, 547551897088, 546819389568, 546081830272, 545339219200, 544591556352, 543838841728, 543081075328, 542318257152,
  541550387200, 540777465472, 539999491968, 539216466688, 538428389632, 537635260800, 536837080192, 536033847808, 535225563648, 534412227712,
  533593840000, 532770400512, 531941909248, 531108366208, 530269771392, 529426124800, 528577426432, 527723676288, 526864874368, 526001020672,
  525132115200, 524258157952, 523379148928, 522495088128, 521605975552, 520711811200, 519812595072, 518908327168, 517999007488, 517084636032,
  516165212800, 515240737792, 514311211008, 513376632448, 512437002112, 511492320000, 510542586112, 509587800448, 508627963008, 507663073792,
  506693132800, 505718140032, 504738095488, 503752999168, 502762851072, 501767651200, 500767399552, 499762096128, 498751740928, 497736333952,
  496715875200, 495690364672, 494659802368, 493624188288, 492583522432, 491537804800, 490487035392, 489431214208, 488370341248, 487304416512,
  486233440000, 485157411712, 484076331648, 482990199808, 481899016192, 480802780800, 479701493632, 478595154688, 477483763968, 476367321472,
  475245827200, 474119281152, 472987683328, 471851033728, 470709332352, 469562579200, 468410774272, 467253917568, 466092009088, 464925048832,
  463753036800, 462575972992, 461393857408, 460206690048, 459014470912, 457817200000, 456614877312, 455407502848, 454195076608, 452977598592,
  451755068800, 450527487232, 449294853888, 448057168768, 446814431872, 445566643200, 444313802752, 443055910528, 441792966528, 440524970752,
  439251923200, 437973823872, 436690672768, 435402469888, 434109215232, 432810908800, 431507550592, 430199140608, 428885678848, 427567165312,
  426243600000, 424914982912, 423581314048, 422242593408, 420898820992, 419549996800, 418196120832, 416837193088, 415473213568, 414104182272,
  412730099200, 411350964352, 409966777728, 408577539328, 407183249152, 405783907200, 404379513472, 402970067968, 401555570688, 400136021632,
  398711420800, 397281768192, 395847063808, 394407307648, 392962499712, 391512640000, 390057728512, 388597765248, 387132750208, 385662683392,
  384187564800, 382707394432, 381222172288, 379731898368, 378236572672, 376736195200, 375230765952, 373720284928, 372204752128, 370684167552,
  369158531200, 367627843072, 366092103168, 364551311488, 363005468032, 361454572800, 359898625792, 358337627008, 356771576448, 355200474112,
  353624320000, 352043114112, 350456856448, 348865547008, 347269185792, 345667772800, 344061308032, 342449791488, 340833223168, 339211603072,
  337584931200, 335953207552, 334316432128, 332674604928, 331027725952, 329375795200, 327718812672, 326056778368, 324389692288, 322717554432,
  321040364800, 319358123392, 317670830208, 315978485248, 314281088512, 312578640000, 310871139712, 309158587648, 307440983808, 305718328192,
  303990620800, 302257861632, 300520050688, 298777187968, 297029273472, 295276307200, 293518289152, 291755219328, 289987097728, 288213924352,
  286435699200, 284652422272, 282864093568, 281070713088, 279272280832, 277468796800, 275660260992, 273846673408, 272028034048, 270204342912,
  268375600000, 266541805312, 264702958848, 262859060608, 261010110592, 259156108800, 257297055232, 255432949888, 253563792768, 251689583872,
  249810323200, 247926010752, 246036646528, 244142230528, 242242762752, 240338243200, 238428671872, 236514048768, 234594373888, 232669647232,
  230739868800, 228805038592, 226865156608, 224920222848, 222970237312, 221015200000, 219055110912, 217089970048, 215119777408, 213144532992,
  211164236800, 209178888832, 207188489088, 205193037568, 203192534272, 201186979200, 199176372352, 197160713728, 195140003328, 193114241152,
  191083427200, 189047561472, 187006643968, 184960674688, 182909653632, 180853580800, 178792456192, 176726279808, 174655051648, 172578771712,
  170497440000, 168411056512, 166319621248, 164223134208, 162121595392, 160015004800, 157903362432, 155786668288, 153664922368, 151538124672,
  149406275200, 147269373952, 145127420928, 142980416128, 140828359552, 138671251200, 136509091072, 134341879168, 132169615488, 129992300032,
  127809932800, 125622513792, 123430043008, 121232520448, 119029946112, 116822320000, 114609642112, 112391912448, 110169131008, 107941297792,
  105708412800, 103470476032, 101227487488, 98979447168, 96726355072, 94468211200, 92205015552, 89936768128, 87663468928, 85385117952,
  83101715200, 80813260672, 78519754368, 76221196288, 73917586432, 71608924800, 69295211392, 66976446208, 64652629248, 62323760512,
  59989840000, 57650867712, 55306843648, 52957767808, 50603640192, 48244460800, 45880229632, 43510946688, 41136611968, 38757225472,
  36372787200, 33983297152, 31588755328, 29189161728, 26784516352, 24374819200, 21960070272, 19540269568, 17115417088, 14685512832,
  12250556800, 9810548992, 7365489408, 4915378048, 2460214912, 0]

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
[0, 350984163, 701248821, 1050793974, 1399619622, 1747725765, 2095112404, 2441779538, 2787727167, 3132955291,
  3477463910, 3821253024, 4164322633, 4506672737, 4848303336, 5189214430, 5529406019, 5868878104, 6207630684, 6545663759,
  6882977329, 7219571394, 7555445954, 7890601009, 8225036559, 8558752604, 8891749144, 9224026179, 9555583709, 9886421734,
  10216540254, 10545939269, 10874618779, 11202578784, 11529819284, 11856340278, 12182141767, 12507223751, 12831586230, 13155229204,
  13478152673, 13800356636, 14121841094, 14442606047, 14762651495, 15081977437, 15400583874, 15718470806, 16035638232, 16352086153,
  16667814569, 16982823479, 17297112884, 17610682784, 17923533178, 18235664067, 18547075450, 18857767328, 19167739700, 19476992567,
  19785525928, 20093339784, 20400434134, 20706808979, 21012464318, 21317400152, 21621616480, 21925113303, 22227890620, 22529948432,
  22831286738, 23131905539, 23431804834, 23730984624, 24029444909, 24327185688, 24624206962, 24920508730, 25216090993, 25510953751,
  25805097003, 26098520750, 26391224992, 26683209729, 26974474960, 27265020686, 27554846907, 27843953623, 28132340834, 28420008540,
  28706956741, 28993185437, 29278694628, 29563484314, 29847554496, 30130905173, 30413536345, 30695448012, 30976640175, 31257112833,
  31536865987, 31815899636, 32094213781, 32371808421, 32648683557, 32924839189, 33200275316, 33474991939, 33748989058, 34022266673,
  34294824783, 34566663389, 34837782491, 35108182089, 35377862183, 35646822773, 35915063859, 36182585441, 36449387519, 36715470093,
  36980833163, 37245476728, 37509400789, 37772605346, 38035090399, 38296855948, 38557901993, 38818228534, 39077835570, 39336723102,
  39594891130, 39852339653, 40109068672, 40365078186, 40620368196, 40874938701, 41128789702, 41381921198, 41634333189, 41886025675,
  42136998656, 42387252132, 42636786103, 42885600569, 43133695530, 43381070985, 43627726935, 43873663379, 44118880318, 44363377751,
  44607155678, 44850214099, 45092553014, 45334172423, 45575072326, 45815252722, 46054713612, 46293454995, 46531476872, 46768779242,
  47005362105, 47241225461, 47476369310, 47710793652, 47944498487, 48177483815, 48409749636, 48641295949, 48872122755, 49102230053,
  49331617844, 49560286128, 49788234904, 50015464173, 50241973934, 50467764187, 50692834933, 50917186171, 51140817902, 51363730126,
  51585922842, 51807396051, 52028149753, 52248183947, 52467498634, 52686093814, 52903969487, 53121125654, 53337562314, 53553279467,
  53768277114, 53982555255, 54196113890, 54408953019, 54621072642, 54832472760, 55043153373, 55253114481, 55462356084, 55670878183,
  55878680777, 56085763867, 56292127454, 56497771537, 56702696117, 56906901194, 57110386768, 57313152840, 57515199409, 57716526477,
  57917134043, 58117022107, 58316190670, 58514639732, 58712369294, 58909379355, 59105669916, 59301240977, 59496092538, 59690224599,
  59883637161, 60076330223, 60268303786, 60459557849, 60650092413, 60839907478, 61029003044, 61217379111, 61405035679, 61591972748,
  61778190318, 61963688388, 62148466959, 62332526031, 62515865603, 62698485675, 62880386247, 63061567319, 63242028891, 63421770962,
  63600793532, 63779096600, 63956680167, 64133544232, 64309688794, 64485113854, 64659819410, 64833805463, 65007072012, 65179619056,
  65351446595, 65522554629, 65692943157, 65862612178, 66031561692, 66199791698, 66367302196, 66534093185, 66700164665, 66865516635,
  67030149095, 67194062044, 67357255481, 67519729406, 67681483819, 67842518719, 68002834105, 68162429977, 68321306334, 68479463176,
  68636900503, 68793618314, 68949616608, 69104895386, 69259454647, 69413294390, 69566414615, 69718815322, 69870496511, 70021458182,
  70171700334, 70321222967, 70470026081, 70618109677, 70765473754, 70912118312, 71058043351, 71203248872, 71347734875, 71491501360,
  71634548327, 71776875777, 71918483710, 72059372126, 72199541026, 72338990411, 72477720281, 72615730637, 72753021480, 72889592811,
  73025444630, 73160576938, 73294989737, 73428683027, 73561656809, 73693911085, 73825445856, 73956261123, 74086356887, 74215733150,
  74344389913, 74472327177, 74599544944, 74726043215, 74851821992, 74976881276, 75101221069, 75224841372, 75347742187, 75469923516,
  75591385360, 75712127720, 75832150598, 75951453996, 76070037915, 76187902356, 76305047321, 76421472811, 76537178827, 76652165370,
  76766432442, 76879980043, 76992808174, 77104916835, 77216306028, 77326975752, 77436926008, 77546156796, 77654668115, 77762459966,
  77869532348, 77975885260, 78081518702, 78186432672, 78290627170, 78394102194, 78496857743, 78598893815, 78700210409, 78800807523,
  78900685154, 78999843301, 79098281961, 79196001131, 79293000809, 79389280993, 79484841680, 79579682866, 79673804549, 79767206726,
  79859889394, 79951852550, 80043096190, 80133620311, 80223424910, 80312509984, 80400875529, 80488521543, 80575448021, 80661654961,
  80747142359, 80831910212, 80915958518, 80999287273, 81081896474, 81163786118, 81244956202, 81325406724, 81405137681, 81484149071,
  81562440891, 81640013139, 81716865814, 81792998913, 81868412435, 81943106379, 82017080743, 82090335526, 82162870728, 82234686348,
  82305782385, 82376158840, 82445815713, 82514753004, 82582970713, 82650468842, 82717247392, 82783306364, 82848645760, 82913265582,
  82977165832, 83040346513, 83102807627, 83164549178, 83225571169, 83285873604, 83345456487, 83404319822, 83462463613, 83519887865,
  83576592583, 83632577773, 83687843440, 83742389590, 83796216229, 83849323363, 83901710999, 83953379143, 84004327803, 84054556985,
  84104066697, 84152856946, 84200927739, 84248279085, 84294910991, 84340823465, 84386016515, 84430490150, 84474244377, 84517279204,
  84559594640, 84601190692, 84642067369, 84682224678, 84721662627, 84760381224, 84798380476, 84835660390, 84872220973, 84908062232,
  84943184173, 84977586801, 85011270122, 85044234141, 85076478863, 85108004291, 85138810428, 85168897277, 85198264839, 85226913115,
  85254842105, 85282051808, 85308542222, 85334313344, 85359365170, 85383697693, 85407310907, 85430204803, 85452379370, 85473834597,
  85494570469, 85514586972, 85533884090, 85552461805, 85570320098, 85587458950, 85603878340, 85619578248, 85634558652, 85648819530,
  85662360860, 85675182620, 85687284787, 85698667339, 85709330253, 85719273507, 85728497080, 85737000950, 85744785095, 85751849495,
  85758194130, 85763818981, 85768724029, 85772909256, 85776374646, 85779120182, 85781145850, 85782451635, 85783037524, 85782903506,
  85782049569, 85780475705, 85778181905, 85775168162, 85771434470, 85766980825, 85761807223, 85755913663, 85749300145, 85741966670,
  85733913240, 85725139860, 85715646535, 85705433272, 85694500080, 85682846969, 85670473951, 85657381039, 85643568247, 85629035592,
  85613783091, 85597810764, 85581118631, 85563706713, 85545575034, 85526723619, 85507152493, 85486861684, 85465851220, 85444121130,
  85421671445, 85398502196, 85374613416, 85350005139, 85324677399, 85298630231, 85271863671, 85244377757, 85216172525, 85187248014,
  85157604263, 85127241310, 85096159195, 85064357957, 85031837637, 84998598274, 84964639908, 84929962579, 84894566327, 84858451191,
  84821617209, 84784064421, 84745792864, 84706802575, 84667093590, 84626665945, 84585519673, 84543654808, 84501071381, 84457769422,
  84413748960, 84369010021, 84323552629, 84277376807, 84230482575, 84182869951, 84134538950, 84085489584, 84035721862, 83985235790,
  83934031371, 83882108604, 83829467484, 83776108002, 83722030144, 83667233893, 83611719226, 83555486115, 83498534528, 83440864425,
  83382475762, 83323368487, 83263542543, 83202997865, 83141734381, 83079752011, 83017050666, 82953630250, 82889490656, 82824631769,
  82759053462, 82692755597, 82625738026, 82558000588, 82489543108, 82420365397, 82350467251, 82279848450, 82208508756, 82136447948,
  82063665824, 81990162200, 81915936907, 81840989793, 81765320721, 81688929576, 81611816252, 81533980658, 81455422718, 81376142369,
  81296139564, 81215414267, 81133966455, 81051796119, 80968903261, 80885287895, 80800950045, 80715889748, 80630107050, 80543602008,
  80456374689, 80368425168, 80279753530, 80190359869, 80100244287, 80009406894, 79917847808, 79825567153, 79732565061, 79638841670,
  79544397125, 79449231576, 79353345180, 79256738097, 79159410493, 79061362538, 78962594406, 78863106275, 78762898327, 78661970752,
  78560323751, 78457957528, 78354872287, 78251068235, 78146545576, 78041304518, 77935345266, 77828668025, 77721273005, 77613160414,
  77504330458, 77394783341, 77284519263, 77173538422, 77061841012, 76949427225, 76836297248, 76722451265, 76607889453, 76492611986,
  76376619031, 76259910751, 76142487303, 76024348836, 75905495496, 75785927422, 75665644745, 75544647588, 75422936064, 75300510278,
  75177370324, 75053516288, 74928948244, 74803666255, 74677670372, 74550960635, 74423537072, 74295399697, 74166548511, 74036983502,
  73906704644, 73775711895, 73644005196, 73511584474, 73378449637, 73244600576, 73110037164, 72974759255, 72838766683, 72702059263,
  72564636787, 72426499026, 72287645728, 72148076618, 72007791396, 71866789736, 71725071287, 71582635668, 71439482471, 71295611259,
  71151021563, 71005712884, 70859684687, 70712936403, 70565467426, 70417277111, 70268364774, 70118729687, 69968371080, 69817288135,
  69665479987, 69512945720, 69359684362, 69205694884, 69050976198, 68895527150, 68739346517, 68582433003, 68424785234, 68266401751,
  68107281002, 67947421337, 67786820994, 67625478092, 67463390613, 67300556389, 67136973075, 66972638116, 66807553635, 66641721801,
  66475144661, 66307824101, 66139762054, 65970960416, 65801421766, 65631147323, 65460138913, 65288398325, 65115927311, 64942727586,
  64768800827, 64594148674, 64418772730, 64242674515, 64065855557, 63888317346, 63710061334, 63531088936, 63351401529, 63171000404,
  62989886861, 62808062164, 62625527536, 62442284163, 62258333142, 62073675581, 61888312549, 61702245076, 61515474152, 61328000728,
  61139825715, 60950949982, 60761374307, 60571099479, 60380126246, 60188455317, 59996087357, 59803022989, 59609263471, 59414810576,
  59219664668, 59023826184, 58827295399, 58630072546, 58432157930, 58233551692, 58034253927, 57834265415, 57633586152, 57432216086,
  57230155118, 57027403098, 56823959829, 56619825064, 56414998635, 56209480192, 56003269332, 55796365598, 55588768618, 55380477827,
  55171492602, 54961812408, 54751436508, 54540364548, 54328595816, 54116129389, 53902964282, 53689099445, 53474533764, 53259266218,
  53043295558, 52826620463, 52609239543, 52391151335, 52172354473, 51952847341, 51732628243, 51511695404, 51290047228, 51067681908,
  50844597149, 50620790983, 50396261256, 50171005544, 49945021641, 49718306894, 49490858944, 49262674878, 49033751968, 48804087285,
  48573677763, 48342520238, 48110611382, 47877947698, 47644525570, 47410341228, 47175390742, 46939670030, 46703174794, 46465900736,
  46227843168, 45988997191, 45749357686, 45508919299, 45267676423, 45025623189, 44782753437, 44539060705, 44294538202, 44049178870,
  43802975153, 43555919076, 43308002212, 43059215632, 42809549855, 42558994793, 42307539678, 42055173012, 41801882377, 41547654366,
  41292474430, 41036326671, 40779193603, 40521055785, 40261891373, 40001675456, 39740378338, 39478605571, 39216365078, 38953643480,
  38690421793, 38426707958, 38162499094, 37897885897, 37632694066, 37367003888, 37100812350, 36834116400, 36566912943, 36299198840,
  36030970910, 35762225926, 35492954713, 35223159859, 34952837996, 34681985706, 34410599522, 34138675925, 33866205152, 33593189776,
  33319626116, 33045510446, 32770838958, 32495601329, 32219800120, 31943431366, 31666491011, 31388974947, 31110878999, 30832198923,
  30552930404, 30273062127, 29992596565, 29711529180, 29429855353, 29147570385, 28864669493, 28581235584, 28297337036, 28012792511,
  27727611621, 27441774087, 27155274409, 26868122374, 26580296894, 26291792175, 26002697334, 25712911179, 25422427529, 25131240108,
  24839342479, 24546728085, 24253390250, 23959339271, 23664550985, 23369018271, 23072733813, 22775708166, 22477915650, 22179348474,
  21880017347, 21579895331, 21279031619, 20977379352, 20674910274, 20371615380, 20067485392, 19762510814, 19456702756, 19150030307,
  18842483186, 18534050851, 18224722423, 17914509212, 17603377205, 17291314546, 16978309046, 16664382446, 16349505597, 16033613116,
  15716745552, 15398876431, 15079968639, 14760048035, 14439054459, 14117023335, 13793880268, 13469646459, 13144293116, 12817799416,
  12490149450, 12161318944, 11831282420, 11500020982, 11167510995, 10833727959, 10498648150, 10162239257, 9824497244, 9485366780,
  9144816036, 8802811454, 8459317300, 8114295379, 7767705911, 7419505342, 7069648245, 6718085283, 6364775008, 6009645558,
  5652635133, 5293676705, 4932696753, 4569614587, 4204341781, 3836779774, 3466823006, 3094340382, 2719190938, 2341212570,
  1960215693, 1575977787, 1188227190, 796632125, 400772125, 0]

private def eVec130 : List Nat :=
[0, 3974712, 7945783, 11913176, 15876851, 19836771, 23792896, 27745189, 31693611, 35638123,
  39578688, 43515268, 47447824, 51376319, 55300715, 59220974, 63137058, 67048930, 70956552, 74859887,
  78758898, 82653546, 86543796, 90429609, 94310949, 98187779, 102060062, 105927760, 109790838, 113649259,
  117502986, 121351983, 125196213, 129035640, 132870227, 136699939, 140524740, 144344593, 148159463, 151969314,
  155774110, 159573816, 163368395, 167157813, 170942034, 174721023, 178494745, 182263164, 186026245, 189783954,
  193536256, 197283116, 201024499, 204760371, 208490697, 212215442, 215934574, 219648056, 223355856, 227057938,
  230754270, 234444817, 238129546, 241808423, 245481414, 249148485, 252809604, 256464737, 260113851, 263756913,
  267393889, 271024747, 274649455, 278267978, 281880285, 285486343, 289086120, 292679583, 296266700, 299847438,
  303421767, 306989653, 310551065, 314105971, 317654340, 321196139, 324731338, 328259905, 331781809, 335297018,
  338805502, 342307228, 345802168, 349290289, 352771562, 356245954, 359713437, 363173980, 366627551, 370074122,
  373513662, 376946141, 380371529, 383789797, 387200914, 390604851, 394001579, 397391068, 400773289, 404148214,
  407515811, 410876054, 414228913, 417574359, 420912363, 424242898, 427565934, 430881444, 434189398, 437489770,
  440782530, 444067651, 447345106, 450614866, 453876904, 457131193, 460377704, 463616411, 466847287, 470070305,
  473285437, 476492657, 479691938, 482883253, 486066576, 489241881, 492409141, 495568330, 498719422, 501862391,
  504997211, 508123856, 511242301, 514352521, 517454489, 520548180, 523633570, 526710632, 529779343, 532839677,
  535891610, 538935117, 541970173, 544996753, 548014835, 551024393, 554025403, 557017841, 560001684, 562976908,
  565943488, 568901403, 571850627, 574791138, 577722913, 580645928, 583560161, 586465589, 589362189, 592249938,
  595128814, 597998795, 600859857, 603711980, 606555141, 609389318, 612214489, 615030633, 617837727, 620635752,
  623424684, 626204503, 628975188, 631736718, 634489071, 637232228, 639966167, 642690868, 645406310, 648112474,
  650809338, 653496883, 656175089, 658843936, 661503405, 664153475, 666794127, 669425342, 672047100, 674659383,
  677262172, 679855446, 682439189, 685013380, 687578002, 690133036, 692678463, 695214266, 697740427, 700256926,
  702763748, 705260873, 707748284, 710225964, 712693896, 715152061, 717600444, 720039026, 722467791, 724886723,
  727295804, 729695019, 732084350, 734463781, 736833297, 739192880, 741542516, 743882188, 746211880, 748531578,
  750841265, 753140926, 755430547, 757710111, 759979604, 762239011, 764488317, 766727508, 768956569, 771175485,
  773384243, 775582829, 777771227, 779949425, 782117409, 784275165, 786422678, 788559937, 790686928, 792803636,
  794910051, 797006157, 799091944, 801167397, 803232504, 805287253, 807331632, 809365628, 811389230, 813402424,
  815405200, 817397546, 819379449, 821350899, 823311885, 825262394, 827202415, 829131939, 831050953, 832959448,
  834857412, 836744835, 838621706, 840488016, 842343753, 844188909, 846023473, 847847435, 849660785, 851463515,
  853255615, 855037074, 856807885, 858568038, 860317524, 862056334, 863784460, 865501892, 867208624, 868904645,
  870589948, 872264525, 873928368, 875581469, 877223820, 878855414, 880476243, 882086300, 883685577, 885274067,
  886851764, 888418660, 889974749, 891520024, 893054478, 894578105, 896090899, 897592854, 899083963, 900564221,
  902033621, 903492159, 904939828, 906376623, 907802539, 909217571, 910621712, 912014960, 913397307, 914768751,
  916129286, 917478908, 918817612, 920145394, 921462250, 922768175, 924063167, 925347222, 926620334, 927882502,
  929133721, 930373989, 931603302, 932821656, 934029050, 935225480, 936410944, 937585438, 938748961, 939901509,
  941043082, 942173676, 943293290, 944401921, 945499569, 946586230, 947661905, 948726590, 949780286, 950822990,
  951854702, 952875421, 953885145, 954883875, 955871609, 956848347, 957814089, 958768834, 959712582, 960645334,
  961567089, 962477847, 963377609, 964266375, 965144146, 966010922, 966866704, 967711494, 968545291, 969368098,
  970179915, 970980744, 971770586, 972549443, 973317317, 974074209, 974820121, 975555056, 976279015, 976992002,
  977694017, 978385064, 979065145, 979734264, 980392422, 981039623, 981675871, 982301167, 982915516, 983518921,
  984111385, 984692913, 985263507, 985823172, 986371912, 986909730, 987436632, 987952621, 988457702, 988951880,
  989435158, 989907542, 990369037, 990819648, 991259380, 991688238, 992106227, 992513353, 992909621, 993295038,
  993669608, 994033339, 994386235, 994728303, 995059549, 995379979, 995689601, 995988419, 996276442, 996553676,
  996820127, 997075803, 997320711, 997554858, 997778251, 997990898, 998192806, 998383983, 998564436, 998734173,
  998893203, 999041533, 999179172, 999306127, 999422408, 999528022, 999622978, 999707284, 999780951, 999843985,
  999896397, 999938195, 999969389, 999989987, 1000000000, 999999436, 999988306, 999966618, 999934383, 999891611,
  999838311, 999774493, 999700169, 999615347, 999520038, 999414253, 999298003, 999171297, 999034147, 998886563,
  998728556, 998560138, 998381320, 998192112, 997992526, 997782574, 997562266, 997331615, 997090632, 996839329,
  996577718, 996305811, 996023619, 995731156, 995428434, 995115464, 994792259, 994458833, 994115197, 993761365,
  993397349, 993023162, 992638818, 992244329, 991839710, 991424973, 991000132, 990565200, 990120192, 989665121,
  989200001, 988724845, 988239669, 987744487, 987239312, 986724159, 986199042, 985663977, 985118978, 984564060,
  983999237, 983424525, 982839939, 982245494, 981641205, 981027088, 980403158, 979769431, 979125922, 978472647,
  977809623, 977136864, 976454388, 975762210, 975060347, 974348814, 973627629, 972896807, 972156366, 971406322,
  970646692, 969877492, 969098740, 968310453, 967512648, 966705341, 965888551, 965062295, 964226590, 963381453,
  962526903, 961662957, 960789632, 959906948, 959014920, 958113569, 957202911, 956282965, 955353750, 954415282,
  953467582, 952510667, 951544556, 950569267, 949584820, 948591232, 947588523, 946576712, 945555818, 944525859,
  943486855, 942438825, 941381788, 940315764, 939240771, 938156830, 937063959, 935962179, 934851508, 933731967,
  932603576, 931466353, 930320319, 929165494, 928001898, 926829551, 925648472, 924458682, 923260201, 922053050,
  920837248, 919612816, 918379774, 917138143, 915887943, 914629194, 913361918, 912086135, 910801865, 909509129,
  908207948, 906898342, 905580333, 904253941, 902919187, 901576093, 900224678, 898864965, 897496973, 896120725,
  894736242, 893343545, 891942656, 890533596, 889116388, 887691055, 886257617, 884816098, 883366520, 881908906,
  880443278, 878969660, 877488075, 875998546, 874501095, 872995747, 871482525, 869961453, 868432553, 866895851,
  865351371, 863799135, 862239168, 860671494, 859096139, 857513125, 855922477, 854324221, 852718380, 851104979,
  849484043, 847855596, 846219664, 844576272, 842925444, 841267205, 839601581, 837928597, 836248278, 834560649,
  832865735, 831163562, 829454155, 827737539, 826013741, 824282785, 822544697, 820799503, 819047228, 817287897,
  815521537, 813748173, 811967830, 810180535, 808386313, 806585190, 804777192, 802962343, 801140671, 799312201,
  797476958, 795634968, 793786258, 791930853, 790068779, 788200061, 786324725, 784442798, 782554305, 780659271,
  778757723, 776849686, 774935186, 773014249, 771086900, 769153165, 767213070, 765266641, 763313903, 761354881,
  759389602, 757418091, 755440374, 753456476, 751466422, 749470238, 747467950, 745459583, 743445163, 741424714,
  739398262, 737365833, 735327452, 733283143, 731232933, 729176845, 727114907, 725047141, 722973575, 720894232,
  718809137, 716718316, 714621794, 712519594, 710411743, 708298264, 706179182, 704054523, 701924311, 699788569,
  697647324, 695500598, 693348417, 691190806, 689027787, 686859386, 684685627, 682506533, 680322130, 678132440,
  675937489, 673737299, 671531895, 669321301, 667105540, 664884636, 662658613, 660427493, 658191318, 655950124,
  653703952, 651452839, 649196823, 646935942, 644670233, 642399734, 640124481, 637844511, 635559860, 633270565,
  630976660, 628678182, 626375166, 624067645, 621755656, 619439233, 617118409, 614793219, 612463695, 610129872,
  607791783, 605449459, 603102935, 600752242, 598397412, 596038477, 593675468, 591308418, 588937357, 586562315,
  584183324, 581800414, 579413615, 577022957, 574628470, 572230182, 569828124, 567422325, 565012812, 562599616,
  560182763, 557762282, 555338202, 552910549, 550479351, 548044636, 545606430, 543164761, 540719655, 538271138,
  535819237, 533363978, 530905387, 528443488, 525978308, 523509873, 521038206, 518563333, 516085278, 513604066,
  511119722, 508632268, 506141730, 503648131, 501151495, 498651844, 496149202, 493643593, 491135038, 488623561,
  486109184, 483591929, 481071819, 478548875, 476023119, 473494574, 470963259, 468429197, 465892409, 463352916,
  460810738, 458265896, 455718411, 453168303, 450615593, 448060299, 445502443, 442942043, 440379120, 437813692,
  435245779, 432675401, 430102576, 427527322, 424949660, 422369606, 419787180, 417202400, 414615283, 412025849,
  409434114, 406840096, 404243814, 401645284, 399044523, 396441550, 393836380, 391229031, 388619519, 386007862,
  383394075, 380778175, 378160179, 375540102, 372917960, 370293770, 367667547, 365039306, 362409064, 359776835,
  357142635, 354506479, 351868382, 349228359, 346586425, 343942595, 341296883, 338651171, 336005459, 333359747,
  330714035, 328068323, 325422611, 322776899, 320131187, 317485475, 314839763, 312194051, 309548339, 306902627,
  304256915, 301611203, 298965491, 296319779, 293674067, 291028355, 288382643, 285736931, 283091219, 280445507,
  277799795, 275154083, 272508371, 269862659, 267216947, 264571235, 261925523, 259279811, 256634099, 253988387,
  251342675, 248696963, 246051251, 243405539, 240759827, 238114115, 235468403, 232822691, 230176979, 227531267,
  224885555, 222239843, 219594131, 216948419, 214302707, 211656995, 209011283, 206365571, 203719859, 201074147,
  198428435, 195782723, 193137011, 190491299, 187845587, 185199875, 182554163, 179908451, 177262739, 174617027,
  171971315, 169325603, 166679891, 164034179, 161388467, 158742755, 156097043, 153451331, 150805619, 148159907,
  145514195, 142868483, 140222771, 137577059, 134931347, 132285635, 129639923, 126994211, 124348499, 121702787,
  119057075, 116411363, 113765651, 111119939, 108474227, 105828515, 103182803, 100537091, 97891379, 95245667,
  92599955, 89954242, 87308529, 84662816, 82017103, 79371390, 76725677, 74079964, 71434251, 68788538,
  66142825, 63497112, 60851399, 58205686, 55559973, 52914260, 50268547, 47622834, 44977121, 42331408,
  39685695, 37039982, 34394269, 31748556, 29102843, 26457130, 23811417, 21165704, 18519991, 15874278,
  13228565, 10582852, 7937139, 5291426, 2645713, 0]

private def u130 : List Nat :=
[0, 350984164, 701248822, 1050793975, 1399619623, 1747725766, 2095112405, 2441779539, 2787727168, 3132955292,
  3477463911, 3821253025, 4164322634, 4506672738, 4848303337, 5189214431, 5529406020, 5868878105, 6207630685, 6545663760,
  6882977330, 7219571395, 7555445955, 7890601010, 8225036560, 8558752605, 8891749145, 9224026180, 9555583710, 9886421735,
  10216540255, 10545939270, 10874618780, 11202578785, 11529819285, 11856340279, 12182141768, 12507223752, 12831586231, 13155229205,
  13478152674, 13800356637, 14121841095, 14442606048, 14762651496, 15081977438, 15400583875, 15718470807, 16035638233, 16352086154,
  16667814570, 16982823480, 17297112885, 17610682785, 17923533179, 18235664068, 18547075451, 18857767329, 19167739701, 19476992568,
  19785525929, 20093339785, 20400434135, 20706808980, 21012464319, 21317400153, 21621616481, 21925113304, 22227890621, 22529948433,
  22831286739, 23131905540, 23431804835, 23730984625, 24029444910, 24327185689, 24624206963, 24920508731, 25216090994, 25510953752,
  25805097004, 26098520751, 26391224993, 26683209730, 26974474961, 27265020687, 27554846908, 27843953624, 28132340835, 28420008542,
  28706956743, 28993185439, 29278694630, 29563484316, 29847554498, 30130905175, 30413536347, 30695448014, 30976640177, 31257112835,
  31536865989, 31815899638, 32094213783, 32371808423, 32648683559, 32924839191, 33200275318, 33474991941, 33748989060, 34022266675,
  34294824785, 34566663391, 34837782493, 35108182091, 35377862185, 35646822775, 35915063861, 36182585443, 36449387521, 36715470095,
  36980833165, 37245476730, 37509400791, 37772605348, 38035090401, 38296855950, 38557901995, 38818228536, 39077835572, 39336723104,
  39594891132, 39852339655, 40109068674, 40365078188, 40620368198, 40874938703, 41128789704, 41381921200, 41634333191, 41886025677,
  42136998658, 42387252134, 42636786105, 42885600571, 43133695532, 43381070987, 43627726937, 43873663381, 44118880320, 44363377753,
  44607155680, 44850214101, 45092553016, 45334172425, 45575072328, 45815252724, 46054713614, 46293454997, 46531476874, 46768779244,
  47005362107, 47241225463, 47476369312, 47710793654, 47944498489, 48177483817, 48409749638, 48641295951, 48872122757, 49102230055,
  49331617846, 49560286130, 49788234906, 50015464175, 50241973936, 50467764189, 50692834935, 50917186173, 51140817904, 51363730128,
  51585922844, 51807396053, 52028149755, 52248183949, 52467498636, 52686093816, 52903969489, 53121125656, 53337562316, 53553279469,
  53768277116, 53982555257, 54196113892, 54408953021, 54621072644, 54832472762, 55043153376, 55253114484, 55462356087, 55670878186,
  55878680780, 56085763870, 56292127457, 56497771540, 56702696120, 56906901197, 57110386771, 57313152843, 57515199412, 57716526480,
  57917134046, 58117022110, 58316190673, 58514639735, 58712369297, 58909379358, 59105669919, 59301240980, 59496092541, 59690224602,
  59883637164, 60076330226, 60268303789, 60459557852, 60650092416, 60839907481, 61029003047, 61217379114, 61405035682, 61591972751,
  61778190321, 61963688391, 62148466962, 62332526034, 62515865606, 62698485678, 62880386250, 63061567322, 63242028894, 63421770965,
  63600793535, 63779096603, 63956680170, 64133544235, 64309688797, 64485113857, 64659819413, 64833805466, 65007072015, 65179619059,
  65351446598, 65522554632, 65692943160, 65862612181, 66031561695, 66199791701, 66367302199, 66534093188, 66700164668, 66865516638,
  67030149098, 67194062047, 67357255484, 67519729409, 67681483822, 67842518722, 68002834108, 68162429980, 68321306337, 68479463179,
  68636900506, 68793618317, 68949616611, 69104895389, 69259454650, 69413294393, 69566414618, 69718815325, 69870496514, 70021458185,
  70171700337, 70321222970, 70470026084, 70618109680, 70765473757, 70912118315, 71058043354, 71203248875, 71347734878, 71491501363,
  71634548330, 71776875780, 71918483713, 72059372129, 72199541029, 72338990414, 72477720284, 72615730640, 72753021483, 72889592814,
  73025444633, 73160576941, 73294989740, 73428683030, 73561656812, 73693911088, 73825445859, 73956261126, 74086356890, 74215733153,
  74344389916, 74472327180, 74599544947, 74726043218, 74851821995, 74976881279, 75101221072, 75224841375, 75347742190, 75469923519,
  75591385363, 75712127723, 75832150601, 75951453999, 76070037918, 76187902359, 76305047324, 76421472814, 76537178830, 76652165373,
  76766432445, 76879980046, 76992808177, 77104916838, 77216306031, 77326975755, 77436926011, 77546156799, 77654668118, 77762459969,
  77869532351, 77975885263, 78081518705, 78186432675, 78290627173, 78394102197, 78496857746, 78598893818, 78700210412, 78800807526,
  78900685157, 78999843304, 79098281964, 79196001134, 79293000812, 79389280996, 79484841683, 79579682869, 79673804552, 79767206729,
  79859889397, 79951852553, 80043096193, 80133620314, 80223424913, 80312509987, 80400875532, 80488521546, 80575448024, 80661654964,
  80747142362, 80831910215, 80915958521, 80999287276, 81081896477, 81163786121, 81244956205, 81325406727, 81405137684, 81484149074,
  81562440894, 81640013142, 81716865817, 81792998916, 81868412438, 81943106382, 82017080746, 82090335529, 82162870731, 82234686351,
  82305782388, 82376158843, 82445815716, 82514753007, 82582970716, 82650468845, 82717247395, 82783306367, 82848645763, 82913265585,
  82977165835, 83040346516, 83102807630, 83164549181, 83225571172, 83285873607, 83345456490, 83404319825, 83462463616, 83519887868,
  83576592586, 83632577776, 83687843443, 83742389593, 83796216232, 83849323366, 83901711002, 83953379146, 84004327806, 84054556988,
  84104066700, 84152856949, 84200927742, 84248279088, 84294910994, 84340823468, 84386016518, 84430490153, 84474244380, 84517279207,
  84559594643, 84601190695, 84642067372, 84682224681, 84721662630, 84760381227, 84798380479, 84835660393, 84872220976, 84908062235,
  84943184176, 84977586804, 85011270125, 85044234144, 85076478866, 85108004294, 85138810431, 85168897280, 85198264842, 85226913118,
  85254842108, 85282051811, 85308542225, 85334313347, 85359365173, 85383697696, 85407310910, 85430204806, 85452379373, 85473834600,
  85494570472, 85514586975, 85533884093, 85552461808, 85570320101, 85587458953, 85603878343, 85619578251, 85634558655, 85648819533,
  85662360863, 85675182623, 85687284790, 85698667342, 85709330256, 85719273510, 85728497083, 85737000953, 85744785098, 85751849498,
  85758194133, 85763818984, 85768724032, 85772909259, 85776374649, 85779120185, 85781145853, 85782451638, 85783037527, 85782903509,
  85782049572, 85780475708, 85778181908, 85775168165, 85771434473, 85766980828, 85761807226, 85755913666, 85749300148, 85741966673,
  85733913243, 85725139863, 85715646538, 85705433275, 85694500083, 85682846972, 85670473954, 85657381042, 85643568250, 85629035595,
  85613783094, 85597810767, 85581118634, 85563706716, 85545575037, 85526723622, 85507152496, 85486861687, 85465851223, 85444121133,
  85421671448, 85398502199, 85374613419, 85350005142, 85324677402, 85298630234, 85271863674, 85244377760, 85216172528, 85187248017,
  85157604266, 85127241313, 85096159198, 85064357960, 85031837640, 84998598277, 84964639911, 84929962582, 84894566330, 84858451194,
  84821617212, 84784064424, 84745792867, 84706802578, 84667093593, 84626665948, 84585519676, 84543654811, 84501071384, 84457769425,
  84413748963, 84369010024, 84323552632, 84277376810, 84230482578, 84182869954, 84134538953, 84085489587, 84035721865, 83985235793,
  83934031374, 83882108607, 83829467487, 83776108005, 83722030147, 83667233896, 83611719229, 83555486118, 83498534531, 83440864428,
  83382475765, 83323368490, 83263542546, 83202997868, 83141734384, 83079752014, 83017050669, 82953630253, 82889490659, 82824631772,
  82759053465, 82692755600, 82625738029, 82558000591, 82489543111, 82420365400, 82350467254, 82279848453, 82208508759, 82136447951,
  82063665827, 81990162203, 81915936910, 81840989796, 81765320724, 81688929579, 81611816255, 81533980661, 81455422721, 81376142372,
  81296139567, 81215414270, 81133966458, 81051796122, 80968903264, 80885287898, 80800950048, 80715889751, 80630107053, 80543602011,
  80456374692, 80368425171, 80279753533, 80190359872, 80100244290, 80009406897, 79917847811, 79825567156, 79732565064, 79638841673,
  79544397128, 79449231579, 79353345183, 79256738100, 79159410496, 79061362541, 78962594409, 78863106278, 78762898330, 78661970755,
  78560323754, 78457957531, 78354872290, 78251068238, 78146545579, 78041304521, 77935345269, 77828668028, 77721273008, 77613160417,
  77504330461, 77394783344, 77284519266, 77173538425, 77061841015, 76949427228, 76836297251, 76722451268, 76607889456, 76492611989,
  76376619034, 76259910754, 76142487306, 76024348839, 75905495499, 75785927425, 75665644748, 75544647591, 75422936067, 75300510281,
  75177370327, 75053516291, 74928948247, 74803666258, 74677670375, 74550960638, 74423537075, 74295399700, 74166548514, 74036983505,
  73906704647, 73775711898, 73644005199, 73511584477, 73378449640, 73244600579, 73110037167, 72974759258, 72838766686, 72702059266,
  72564636790, 72426499029, 72287645731, 72148076621, 72007791399, 71866789739, 71725071290, 71582635671, 71439482474, 71295611262,
  71151021566, 71005712887, 70859684690, 70712936406, 70565467429, 70417277114, 70268364777, 70118729690, 69968371083, 69817288138,
  69665479990, 69512945723, 69359684365, 69205694887, 69050976201, 68895527153, 68739346520, 68582433006, 68424785237, 68266401754,
  68107281005, 67947421340, 67786820997, 67625478095, 67463390616, 67300556391, 67136973077, 66972638118, 66807553637, 66641721803,
  66475144663, 66307824103, 66139762056, 65970960418, 65801421768, 65631147325, 65460138915, 65288398327, 65115927313, 64942727588,
  64768800829, 64594148676, 64418772732, 64242674517, 64065855559, 63888317348, 63710061336, 63531088938, 63351401531, 63171000406,
  62989886863, 62808062166, 62625527538, 62442284165, 62258333144, 62073675583, 61888312551, 61702245078, 61515474154, 61328000730,
  61139825717, 60950949984, 60761374309, 60571099481, 60380126248, 60188455319, 59996087359, 59803022991, 59609263473, 59414810578,
  59219664670, 59023826186, 58827295401, 58630072548, 58432157932, 58233551694, 58034253929, 57834265417, 57633586154, 57432216088,
  57230155120, 57027403100, 56823959831, 56619825066, 56414998637, 56209480194, 56003269334, 55796365600, 55588768620, 55380477829,
  55171492604, 54961812410, 54751436510, 54540364550, 54328595818, 54116129391, 53902964284, 53689099447, 53474533766, 53259266220,
  53043295560, 52826620465, 52609239545, 52391151337, 52172354475, 51952847343, 51732628245, 51511695406, 51290047230, 51067681910,
  50844597151, 50620790985, 50396261258, 50171005546, 49945021643, 49718306896, 49490858946, 49262674880, 49033751970, 48804087287,
  48573677765, 48342520240, 48110611384, 47877947700, 47644525572, 47410341230, 47175390744, 46939670032, 46703174796, 46465900738,
  46227843170, 45988997193, 45749357688, 45508919301, 45267676425, 45025623191, 44782753439, 44539060707, 44294538204, 44049178872,
  43802975155, 43555919078, 43308002214, 43059215634, 42809549857, 42558994795, 42307539680, 42055173014, 41801882379, 41547654368,
  41292474432, 41036326673, 40779193605, 40521055787, 40261891375, 40001675458, 39740378340, 39478605573, 39216365080, 38953643482,
  38690421794, 38426707959, 38162499095, 37897885898, 37632694067, 37367003889, 37100812351, 36834116401, 36566912944, 36299198841,
  36030970911, 35762225927, 35492954714, 35223159860, 34952837997, 34681985707, 34410599523, 34138675926, 33866205153, 33593189777,
  33319626117, 33045510447, 32770838959, 32495601330, 32219800121, 31943431367, 31666491012, 31388974948, 31110879000, 30832198924,
  30552930405, 30273062128, 29992596566, 29711529181, 29429855354, 29147570386, 28864669494, 28581235585, 28297337037, 28012792512,
  27727611622, 27441774088, 27155274410, 26868122375, 26580296895, 26291792176, 26002697335, 25712911180, 25422427530, 25131240109,
  24839342480, 24546728086, 24253390251, 23959339272, 23664550986, 23369018272, 23072733814, 22775708167, 22477915651, 22179348475,
  21880017348, 21579895332, 21279031620, 20977379353, 20674910275, 20371615381, 20067485393, 19762510815, 19456702757, 19150030308,
  18842483187, 18534050852, 18224722424, 17914509213, 17603377206, 17291314547, 16978309047, 16664382447, 16349505598, 16033613117,
  15716745553, 15398876432, 15079968640, 14760048036, 14439054460, 14117023336, 13793880269, 13469646460, 13144293117, 12817799417,
  12490149451, 12161318945, 11831282421, 11500020983, 11167510996, 10833727960, 10498648151, 10162239258, 9824497245, 9485366781,
  9144816037, 8802811455, 8459317301, 8114295380, 7767705912, 7419505343, 7069648246, 6718085284, 6364775009, 6009645559,
  5652635134, 5293676706, 4932696754, 4569614588, 4204341782, 3836779775, 3466823007, 3094340383, 2719190939, 2341212571,
  1960215694, 1575977788, 1188227191, 796632126, 400772126, 0]

private def c170_m0 : List Nat :=
[0, 299427406, 598248591, 896463481, 1194072002, 1491074081, 1787469645, 2083258620, 2378440933, 2673016512,
  2966985283, 3260347175, 3553102115, 3845250031, 4136790851, 4427724503, 4718050915, 5007770017, 5296881737, 5585386004,
  5873282747, 6160571896, 6447253380, 6733327129, 7018793073, 7303651142, 7587901266, 7871543376, 8154577403, 8437003277,
  8718820930, 9000030293, 9280631298, 9560623876, 9840007959, 10118783479, 10396950369, 10674508561, 10951457988, 11227798583,
  11503530279, 11778653009, 12053166707, 12327071307, 12600366743, 12873052949, 13145129859, 13416597408, 13687455531, 13957704163,
  14227343240, 14496372697, 14764792469, 15032602493, 15299802705, 15566393041, 15832373438, 16097743833, 16362504163, 16626654365,
  16890194377, 17153124137, 17415443583, 17677152653, 17938251285, 18198739419, 18458616993, 18717883947, 18976540220, 19234585752,
  19492020482, 19748844351, 20005057300, 20260659269, 20515650199, 20770030032, 21023798708, 21276956170, 21529502359, 21781437218,
  22032760689, 22283472715, 22533573239, 22783062204, 23031939553, 23280205230, 23527859179, 23774901345, 24021331672, 24267150104,
  24512356587, 24756951066, 25000933486, 25244303793, 25487061933, 25729207853, 25970741499, 26211662818, 26451971757, 26691668263,
  26930752284, 27169223767, 27407082661, 27644328914, 27880962475, 28116983292, 28352391315, 28587186492, 28821368774, 29054938110,
  29287894451, 29520237746, 29751967946, 29983085003, 30213588867, 30443479489, 30672756821, 30901420815, 31129471423, 31356908596,
  31583732288, 31809942451, 32035539038, 32260522002, 32484891296, 32708646874, 32931788690, 33154316697, 33376230850, 33597531103,
  33818217411, 34038289728, 34257748009, 34476592209, 34694822284, 34912438188, 35129439878, 35345827309, 35561600437, 35776759218,
  35991303608, 36205233564, 36418549042, 36631249999, 36843336392, 37054808178, 37265665314, 37475907757, 37685535465, 37894548395,
  38102946505, 38310729753, 38517898098, 38724451497, 38930389909, 39135713293, 39340421608, 39544514812, 39747992865, 39950855726,
  40153103354, 40354735709, 40555752752, 40756154442, 40955940739, 41155111604, 41353666998, 41551606881, 41748931215, 41945639960,
  42141733079, 42337210533, 42532072284, 42726318294, 42919948525, 43112962941, 43305361504, 43497144177, 43688310924, 43878861708,
  44068796493, 44258115243, 44446817923, 44634904497, 44822374930, 45009229188, 45195467235, 45381089038, 45566094563, 45750483776,
  45934256644, 46117413133, 46299953211, 46481876846, 46663184005, 46843874657, 47023948770, 47203406313, 47382247255, 47560471565,
  47738079214, 47915070171, 48091444407, 48267201893, 48442342600, 48616866500, 48790773564, 48964063765, 49136737075, 49308793468,
  49480232916, 49651055394, 49821260875, 49990849334, 50159820746, 50328175085, 50495912328, 50663032450, 50829535428, 50995421238,
  51160689858, 51325341265, 51489375436, 51652792351, 51815591987, 51977774324, 52139339341, 52300287018, 52460617335, 52620330273,
  52779425812, 52937903935, 53095764622, 53253007856, 53409633620, 53565641896, 53721032667, 53875805918, 54029961632, 54183499793,
  54336420387, 54488723398, 54640408812, 54791476615, 54941926793, 55091759333, 55240974221, 55389571445, 55537550992, 55684912851,
  55831657009, 55977783455, 56123292178, 56268183167, 56412456412, 56556111902, 56699149628, 56841569580, 56983371748, 57124556123,
  57265122697, 57405071461, 57544402406, 57683115524, 57821210807, 57958688247, 58095547837, 58231789569, 58367413436, 58502419431,
  58636807547, 58770577777, 58903730114, 59036264552, 59168181084, 59299479703, 59430160403, 59560223177, 59689668019, 59818494922,
  59946703880, 60074294886, 60201267933, 60327623015, 60453360124, 60578479253, 60702980395, 60826863543, 60950128689, 61072775825,
  61194804942, 61316216032, 61437009086, 61557184094, 61676741047, 61795679934, 61914000744, 62031703466, 62148788088, 62265254597,
  62381102980, 62496333223, 62610945312, 62724939232, 62838314967, 62951072503, 63063211824, 63174732914, 63285635756, 63395920335,
  63505586635, 63614634639, 63723064332, 63830875697, 63938068718, 64044643380, 64150599667, 64255937564, 64360657055, 64464758126,
  64568240762, 64671104949, 64773350674, 64874977923, 64975986683, 65076376942, 65176148689, 65275301912, 65373836601, 65471752745,
  65569050335, 65665729363, 65761789820, 65857231700, 65952054995, 66046259700, 66139845809, 66232813318, 66325162224, 66416892524,
  66508004215, 66598497297, 66688371769, 66777627632, 66866264888, 66954283539, 67041683588, 67128465039, 67214627897, 67300172168,
  67385097859, 67469404978, 67553093533, 67636163535, 67718614993, 67800447920, 67881662327, 67962258229, 68042235639, 68121594573,
  68200335047, 68278457079, 68355960686, 68432845888, 68509112704, 68584761155, 68659791263, 68734203051, 68807996542, 68881171761,
  68953728733, 69025667485, 69096988043, 69167690435, 69237774691, 69307240839, 69376088910, 69444318935, 69511930946, 69578924976,
  69645301058, 69711059226, 69776199516, 69840721963, 69904626603, 69967913473, 70030582611, 70092634055, 70154067845, 70214884019,
  70275082618, 70334663683, 70393627254, 70451973373, 70509702082, 70566813424, 70623307441, 70679184176, 70734443673, 70789085976,
  70843111128, 70896519173, 70949310156, 71001484121, 71053041112, 71103981174, 71154304351, 71204010688, 71253100229, 71301573018,
  71349429099, 71396668516, 71443291312, 71489297530, 71534687213, 71579460403, 71623617142, 71667157471, 71710081431, 71752389061,
  71794080401, 71835155489, 71875614363, 71915457059, 71954683613, 71993294059, 72031288431, 72068666761, 72105429080, 72141575417,
  72177105801, 72212020259, 72246318815, 72280001493, 72313068314, 72345519298, 72377354463, 72408573825, 72439177397, 72469165191,
  72498537215, 72527293476, 72555433978, 72582958722, 72609867707, 72636160928, 72661838378, 72686900046, 72711345917, 72735175974,
  72758390195, 72780988555, 72802971025, 72824337571, 72845088156, 72865222736, 72884741265, 72903643690, 72921929954, 72939599993,
  72956653739, 72973091116, 72988912042, 73004116429, 73018704180, 73032675193, 73046029355, 73058766546, 73070886636, 73082389503,
  73093275037, 73103543137, 73113193715, 73122226692, 73130641996, 73138439565, 73145619345, 73152181289, 73158125358, 73163451521,
  73168159755, 73172250044, 73175722379, 73178576758, 73180813186, 73182431675, 73183432243, 73183814915, 73183579722, 73182726701,
  73181255896, 73179167355, 73176461132, 73173137288, 73169195890, 73164637010, 73159460724, 73153667115, 73147256269, 73140228277,
  73132583236, 73124321245, 73115442408, 73105946834, 73095834635, 73085105927, 73073760830, 73061799468, 73049221967, 73036028457,
  73022219072, 73007793948, 72992753225, 72977097045, 72960825552, 72943938896, 72926437226, 72908320694, 72889589454, 72870243661,
  72850283473, 72829709050, 72808520552, 72786718142, 72764301983, 72741272241, 72717629081, 72693372669, 72668503174, 72643020763,
  72616925605, 72590217868, 72562897721, 72534965334, 72506420876, 72477264515, 72447496420, 72417116758, 72386125697, 72354523403,
  72322310042, 72289485778, 72256050775, 72222005195, 72187349198, 72152082943, 72116206588, 72079720287, 72042624193, 72004918461,
  71966603248, 71927678707, 71888144990, 71848002245, 71807250617, 71765890246, 71723921269, 71681343820, 71638158030, 71594364028,
  71549961936, 71504951873, 71459333952, 71413108281, 71366274963, 71318834097, 71270785775, 71222130083, 71172867102, 71122996907,
  71072519566, 71021435141, 70969743688, 70917445256, 70864539888, 70811027621, 70756908483, 70702182496, 70646849672, 70590910016,
  70534363524, 70477210184, 70419449974, 70361082863, 70302108811, 70242527767, 70182339672, 70121544455, 70060142035, 69998132320,
  69935515208, 69872290584, 69808458321, 69744018281, 69678970312, 69613314249, 69547049915, 69480177117, 69412695650, 69344605292,
  69275905808, 69206596946, 69136678438, 69066150000, 68995011331, 68923262111, 68850902003, 68777930650, 68704347675, 68630152682,
  68555345254, 68479924952, 68403891313, 68327243852, 68249982059, 68172105397, 68093613304, 68014505189, 67934780432, 67854438383,
  67773478360, 67691899647, 67609701494, 67526883112, 67443443673, 67359382309, 67274698106, 67189390103, 67103457290, 67016898602,
  66929712916, 66841899046, 66753455736, 66664381655, 66574675388, 66484335423, 66393360141, 66301747791, 66209499839, 66116617732,
  66023103261, 65928958367, 65834184424, 65738782786, 65642754766, 65546101681, 65448824830, 65350925493, 65252404933, 65153264366,
  65053505018, 64953128094, 64852134781, 64750526247, 64648303615, 64545467962, 64442020401, 64337962080, 64233294018, 64128017189,
  64022132657, 63915641441, 63808544568, 63700843187, 63592538230, 63483630580, 63374121131, 63264010815, 63153300486, 63041990980,
  62930083112, 62817577679, 62704475458, 62590777237, 62476483783, 62361595814, 62246114028, 62130039134, 62013371820, 61896112819,
  61778262779, 61659822232, 61540791756, 61421171906, 61300963769, 61180167400, 61058783325, 60936812050, 60814254060, 60691109819,
  60567379769, 60443064332, 60318163907, 60192678838, 60066609481, 59939956171, 59812719221, 59684898921, 59556495539, 59427509284,
  59297940378, 59167789021, 59037055390, 58905739638, 58773841857, 58641362153, 58508300608, 58374657279, 58240432200, 58105625379,
  57970236799, 57834266419, 57697714130, 57560579839, 57422863427, 57284564748, 57145683629, 57006219870, 56866173761, 56725545991,
  56584336179, 56442544002, 56300169021, 56157210766, 56013668827, 55869542673, 55724831742, 55579536000, 55433654817, 55287187530,
  55140133444, 54992491830, 54844261924, 54695442928, 54546034109, 54396034595, 54245443479, 54094259815, 53942482725, 53790111185,
  53637144132, 53483580570, 53329419352, 53174659627, 53019300274, 52863340010, 52706777508, 52549611395, 52391840248, 52233462720,
  52074477288, 51914882379, 51754676366, 51593857568, 51432424380, 51270375006, 51107707592, 50944420223, 50780511121, 50615978349,
  50450819596, 50285032803, 50118615767, 49951566080, 49783881500, 49615559443, 49446597551, 49276993039, 49106743266, 48935845434,
  48764296642, 48592093909, 48419234131, 48245714071, 48071530400, 47896679670, 47721158307, 47544962620, 47368088749, 47190532832,
  47012290705, 46833358039, 46653730335, 46473402908, 46292370877, 46110629154, 45928172424, 45744995137, 45561091483, 45376455442,
  45191080607, 45004960244, 44818087262, 44630454179, 44442053080, 44252875576, 44062912746, 43872155097, 43680592418, 43488213726,
  43295007144, 43100959744, 42906057357, 42710284285, 42513622952, 42316053369, 42117551478, 41918661786, 41719382553, 41519773618,
  41319862226, 41119553957, 40918847008, 40717735290, 40516221228, 40314302963, 40111978615, 39909246283, 39706099660, 39502541197,
  39298568934, 39094180888, 38889375058, 38684144899, 38478483780, 38272398745, 38065896920, 37858957693, 37651574206, 37443763007,
  37235517203, 37026839334, 36817751090, 36608216695, 36398229005, 36187790511, 35976908642, 35765571192, 35553775731, 35341519790,
  35128800892, 34915616518, 34701969221, 34487856453, 34273270460, 34058208586, 33842673419, 33626662270, 33410183060, 33193222406,
  32975761321, 32757807745, 32539358794, 32320505160, 32101072540, 31881141217, 31660708177, 31439770363, 31218324678, 30996367980,
  30773897084, 30550908760, 30327393831, 30103354880, 29878788536, 29653691378, 29428059936, 29201890686, 28975173863, 28747912035,
  28520101517, 28291738580, 28062819412, 27833333686, 27603283958, 27372666259, 27141476530, 26909710658, 26677364463, 26444433698,
  26210914041, 25976794174, 25742076565, 25506756671, 25270829868, 25034291451, 24797136634, 24559448317, 24321294873, 24082494957,
  23843058176, 23602964246, 23362207660, 23120798199, 22878714769, 22635951570, 22392597712, 22148551996, 21903808234, 21658360142,
  21412201277, 21165325074, 20917724849, 20669410891, 20420359030, 20170562136, 19920012884, 19668721820, 19416663254, 19163829387,
  18910230918, 18655840899, 18400708512, 18144786888, 17888047760, 17630482112, 17372080654, 17112833878, 16852752881, 16591806738,
  16329985155, 16067277577, 15803673110, 15539183050, 15273773367, 15007432189, 14740147311, 14471940457, 14202782458, 13932607913,
  13661457350, 13389304275, 13116111553, 12841905019, 12566624490, 12290305365, 12012873222, 11734349235, 11454704583, 11173918413,
  10891974783, 10608849385, 10324516706, 10038957810, 9752149022, 9464065799, 9174684371, 8883972377, 8591925728, 8298489036,
  8003630411, 7707316229, 7409510684, 7110175504, 6809270824, 6506752996, 6202576492, 5896691860, 5589057528, 5279601493,
  4968261797, 4654971233, 4339656075, 4022235397, 3702620498, 3380712492, 3056405427, 2729567731, 2400057843, 2067712892,
  1732342270, 1393722023, 1051578343, 705575869, 355286973, 0]

private def c170_out : List Nat :=
[0, 294211598, 587823221, 880834843, 1173246438, 1465057981, 1756269446, 2046880808, 2336892041, 2626303120,
  2915114019, 3203324713, 3490935177, 3777945386, 4064355314, 4350164937, 4635374229, 4919983166, 5203991722, 5487399873,
  5770207594, 6052414860, 6334021646, 6615027928, 6895433681, 7175238881, 7454443504, 7733047525, 8011050920, 8288453664,
  8565255734, 8841457105, 9117057753, 9392057655, 9666456786, 9940255123, 10213452642, 10486049319, 10758045131, 11029440054,
  11300234065, 11570427140, 11840019256, 12109010390, 12377400519, 12645189619, 12912377668, 13178964642, 13444950519, 13710335276,
  13975118891, 14239301341, 14502882603, 14765862655, 15028241475, 15290019040, 15551195328, 15811770317, 16071743986, 16331116312,
  16589887273, 16848056848, 17105625015, 17362591753, 17618957040, 17874720855, 18129883177, 18384443985, 18638403257, 18891760973,
  19144517112, 19396671653, 19648224575, 19899175858, 20149525481, 20399273425, 20648419669, 20896964192, 21144906975, 21392247998,
  21638987241, 21885124685, 22130660309, 22375594095, 22619926023, 22863656073, 23106784227, 23349310465, 23591234769, 23832557120,
  24073277499, 24313395887, 24552912266, 24791826617, 25030138922, 25267849163, 25504957322, 25741463381, 25977367322, 26212669127,
  26447368779, 26681466260, 26914961553, 27147854640, 27380145504, 27611834128, 27842920494, 28073404586, 28303286387, 28532565881,
  28761243050, 28989317878, 29216790349, 29443660446, 29669928153, 29895593453, 30120656331, 30345116770, 30568974755, 30792230270,
  31014883298, 31236933824, 31458381833, 31679227308, 31899470235, 32119110597, 32338148379, 32556583566, 32774416142, 32991646093,
  33208273402, 33424298055, 33639720036, 33854539330, 34068755922, 34282369796, 34495380938, 34707789332, 34919594963, 35130797816,
  35341397876, 35551395128, 35760789556, 35969581145, 36177769881, 36385355748, 36592338731, 36798718814, 37004495983, 37209670223,
  37414241518, 37618209853, 37821575213, 38024337583, 38226496948, 38428053293, 38629006603, 38829356862, 39029104056, 39228248170,
  39426789188, 39624727096, 39822061879, 40018793521, 40214922008, 40410447325, 40605369457, 40799688390, 40993404108, 41186516597,
  41379025843, 41570931831, 41762234546, 41952933974, 42143030101, 42332522912, 42521412393, 42709698530, 42897381309, 43084460716,
  43270936738, 43456809360, 43642078569, 43826744351, 44010806693, 44194265581, 44377121002, 44559372944, 44741021393, 44922066336,
  45102507761, 45282345655, 45461580006, 45640210801, 45818238029, 45995661677, 46172481733, 46348698186, 46524311025, 46699320238,
  46873725814, 47047527742, 47220726011, 47393320610, 47565311529, 47736698758, 47907482287, 48077662106, 48247238205, 48416210575,
  48584579207, 48752344091, 48919505219, 49086062582, 49252016171, 49417365978, 49582111996, 49746254216, 49909792631, 50072727233,
  50235058016, 50396784972, 50557908095, 50718427378, 50878342815, 51037654400, 51196362127, 51354465991, 51511965986, 51668862107,
  51825154350, 51980842709, 52135927180, 52290407759, 52444284442, 52597557225, 52750226105, 52902291078, 53053752141, 53204609291,
  53354862526, 53504511843, 53653557239, 53801998713, 53949836262, 54097069885, 54243699581, 54389725348, 54535147184, 54679965089,
  54824179062, 54967789102, 55110795209, 55253197382, 55394995621, 55536189926, 55676780297, 55816766735, 55956149239, 56094927810,
  56233102448, 56370673153, 56507639927, 56644002769, 56779761681, 56914916663, 57049467716, 57183414841, 57316758039, 57449497310,
  57581632656, 57713164076, 57844091572, 57974415144, 58104134793, 58233250519, 58361762322, 58489670202, 58616974160, 58743674195,
  58869770307, 58995262495, 59120150759, 59244435097, 59368115508, 59491191990, 59613664542, 59735533160, 59856797843, 59977458587,
  60097515388, 60216968242, 60335817145, 60454062091, 60571703074, 60688740089, 60805173128, 60921002183, 61036227246, 61150848307,
  61264865356, 61378278383, 61491087376, 61603292323, 61714893211, 61825890028, 61936282760, 62046071393, 62155255914, 62263836308,
  62371812560, 62479184656, 62585952581, 62692116321, 62797675860, 62902631184, 63006982278, 63110729126, 63213871715, 63316410029,
  63418344055, 63519673778, 63620399185, 63720520261, 63820036994, 63918949371, 64017257379, 64114961006, 64212060240, 64308555070,
  64404445485, 64499731474, 64594413028, 64688490138, 64781962795, 64874830991, 64967094718, 65058753969, 65149808739, 65240259021,
  65330104811, 65419346104, 65507982897, 65596015186, 65683442970, 65770266247, 65856485017, 65942099279, 66027109034, 66111514284,
  66195315031, 66278511279, 66361103031, 66443090291, 66524473066, 66605251361, 66685425184, 66764994542, 66843959444, 66922319899,
  67000075917, 67077227510, 67153774689, 67229717466, 67305055855, 67379789870, 67453919526, 67527444838, 67600365823, 67672682497,
  67744394879, 67815502987, 67886006840, 67955906458, 68025201862, 68093893073, 68161980113, 68229463005, 68296341772, 68362616438,
  68428287027, 68493353564, 68557816075, 68621674586, 68684929124, 68747579716, 68809626390, 68871069175, 68931908099, 68992143192,
  69051774484, 69110802004, 69169225783, 69227045852, 69284262242, 69340874985, 69396884112, 69452289655, 69507091645, 69561290115,
  69614885098, 69667876625, 69720264729, 69772049442, 69823230797, 69873808825, 69923783559, 69973155030, 70021923270, 70070088311,
  70117650183, 70164608917, 70210964544, 70256717093, 70301866594, 70346413075, 70390356565, 70433697091, 70476434680, 70518569357,
  70560101148, 70601030077, 70641356167, 70681079440, 70720199918, 70758717620, 70796632565, 70833944771, 70870654253, 70906761026,
  70942265103, 70977166495, 71011465212, 71045161262, 71078254651, 71110745383, 71142633460, 71173918882, 71204601646, 71234681748,
  71264159180, 71293033933, 71321305994, 71348975348, 71376041977, 71402505859, 71428366971, 71453625284, 71478280767, 71502333386,
  71525783102, 71548629872, 71570873650, 71592514385, 71613552022, 71633986500, 71653817755, 71673045716, 71691670308, 71709691450,
  71727109054, 71743923027, 71760133270, 71775739675, 71790742129, 71805140509, 71818934685, 71832124517, 71844709857, 71856690565,
  71868066511, 71878837575, 71889003650, 71898564636, 71907520442, 71915870986, 71923616193, 71930755995, 71937290334, 71943219157,
  71948542420, 71953260086, 71957372124, 71960878511, 71963779230, 71966074272, 71967763632, 71968847312, 71969325322, 71969197676,
  71968464394, 71967125502, 71965181032, 71962631020, 71959475511, 71955714553, 71951348199, 71946376506, 71940799538, 71934617362,
  71927830050, 71920437677, 71912440324, 71903838073, 71894631013, 71884819235, 71874402834, 71863381908, 71851756558, 71839526890,
  71826693012, 71813255035, 71799213073, 71784567241, 71769317659, 71753464450, 71737007738, 71719947649, 71702284310, 71684017851,
  71665148403, 71645676099, 71625601073, 71604923461, 71583643401, 71561761030, 71539276487, 71516189912, 71492501446, 71468211229,
  71443319403, 71417826110, 71391731491, 71365035688, 71337738843, 71309841097, 71281342591, 71252243465, 71222543859, 71192243912,
  71161343761, 71129843544, 71097743396, 71065043451, 71031743842, 70997844700, 70963346153, 70928248329, 70892551353, 70856255351,
  70819360452, 70781866782, 70743774464, 70705083617, 70665794358, 70625906799, 70585421049, 70544337213, 70502655394, 70460375692,
  70417498202, 70374023013, 70329950210, 70285279873, 70240012077, 70194146890, 70147684377, 70100624596, 70052967599, 70004713432,
  69955862135, 69906413741, 69856368277, 69805725763, 69754486215, 69702649640, 69650216038, 69597185401, 69543557714, 69489332953,
  69434511085, 69379092069, 69323075855, 69266462383, 69209251583, 69151443378, 69093037678, 69034034385, 68974433388, 68914234567,
  68853437792, 68792042919, 68730049792, 68667458245, 68604268096, 68540479153, 68476091209, 68411104044, 68345517423, 68279331097,
  68212544801, 68145158255, 68077171163, 68008583213, 67939394075, 67869603400, 67799210823, 67728215959, 67656618403, 67584417729,
  67511613493, 67438205227, 67364192441, 67289574621, 67214351228, 67138521698, 67062085441, 66985041837, 66907390238, 66829129967,
  66750260313, 66670780532, 66590689846, 66509987438, 66428672454, 66346743996, 66264201122, 66181042845, 66097268126, 66012875873,
  65927864935, 65842234098, 65755982079, 65669107519, 65581608975, 65493484908, 65404733672, 65315353488, 65225345774, 65134711931,
  65043453702, 64951572980, 64859071093, 64765949350, 64672209016, 64577851362, 64482877643, 64387289094, 64291086931, 64194272327,
  64096846462, 63998810497, 63900165576, 63800912823, 63701053317, 63600588093, 63499518220, 63397844803, 63295568819, 63192691200,
  63089212968, 62985135100, 62880458582, 62775184521, 62669313808, 62562847286, 62455785809, 62348130267, 62239881476, 62131040231,
  62021607308, 61911583464, 61800969438, 61689765977, 61577973812, 61465593621, 61352626064, 61239071812, 61124931516, 61010205871,
  60894895487, 60779000861, 60662522532, 60545461020, 60427817374, 60309591614, 60190784230, 60071395692, 59951426449, 59830876930,
  59709747542, 59588038671, 59465750683, 59342883886, 59219438603, 59095415134, 58970813758, 58845634731, 58719878288, 58593544604,
  58466633869, 58339146250, 58211081891, 58082440912, 57953223373, 57823429347, 57693058885, 57562112012, 57430588730, 57298489016,
  57165812822, 57032560076, 56898730638, 56764324384, 56629341164, 56493780802, 56357643096, 56220927815, 56083635219, 55945765968,
  55807319651, 55668295917, 55528694296, 55388514290, 55247755460, 55106417247, 54964499061, 54822000838, 54678921921, 54535261619,
  54391019210, 54246193936, 54100785006, 53954791595, 53808212942, 53661048150, 53513296284, 53364956371, 53216027507, 53066508642,
  52916398685, 52765696616, 52614401262, 52462511746, 52310026920, 52156945478, 52003266067, 51848987288, 51694107694, 51538625912,
  51382540395, 51225849545, 51068551712, 50910645189, 50752128348, 50592999370, 50433256376, 50272897426, 50111920721, 49950324299,
  49788105827, 49625263221, 49461794257, 49297696503, 49132967694, 48967605225, 48801606713, 48634969353, 48467690481, 48299767278,
  48131196819, 47961976103, 47792102003, 47621571261, 47450380527, 47278526331, 47106005079, 46932813058, 46758946387, 46584401183,
  46409173262, 46233258275, 46056651701, 45879348836, 45701344778, 45522634419, 45343212424, 45163073223, 44982210987, 44800619677,
  44618292866, 44435223799, 44251405367, 44066830069, 43881489972, 43695376667, 43508481214, 43320794101, 43132305099, 42943003206,
  42752876528, 42561912117, 42370095787, 42177411822, 41983842627, 41789368196, 41593964453, 41398172909, 41201991824, 41005481037,
  40808667793, 40611457672, 40413848871, 40215835301, 40017419388, 39818599272, 39619373072, 39419738889, 39219690414, 39019230099,
  38818355984, 38617066086, 38415358404, 38213226393, 38010663422, 37807676535, 37604272858, 37400431779, 37196146440, 36991433389,
  36786285733, 36580706012, 36374715916, 36168279669, 35961390127, 35754049781, 35546266060, 35338026758, 35129329445, 34920171652,
  34710550902, 34500464676, 34289915527, 34078900907, 33867413062, 33655449336, 33443012317, 33230099316, 33016718254, 32802855748,
  32588492812, 32373637384, 32158286581, 31942531095, 31726196623, 31509363448, 31292028556, 31074188890, 30855841353, 30636982803,
  30417610055, 30197719879, 29977303098, 29756362295, 29534894099, 29312895089, 29090361795, 28867290693, 28643672018, 28419508338,
  28194795968, 27969531179, 27743710159, 27517322581, 27290371001, 27062851450, 26834759869, 26606092145, 26376844098, 26147011481,
  25916589973, 25685568254, 25453948793, 25221727047, 24988898392, 24755458123, 24521401454, 24286811285, 24051755989, 23816054221,
  23579715588, 23342719806, 23105061368, 22866750055, 22627764773, 22388099722, 22147844012, 21906896444, 21665250830, 21422900887,
  21179840170, 20936062116, 20691560039, 20446344230, 20200390517, 19953691771, 19706240667, 19458047751, 19209087333, 18959351614,
  18708851293, 18457559422, 18205525184, 17952701708, 17699060729, 17444593229, 17189289919, 16933141291, 16676158442, 16418310447,
  16159587012, 15899977583, 15639471264, 15378079352, 15115767817, 14852524787, 14588338057, 14323229351, 14057169500, 13790093103,
  13522040688, 13252985761, 12982891187, 12711782801, 12439600420, 12166379443, 11892045448, 11616619609, 11340073105, 11062385083,
  10783539601, 10503512351, 10222277820, 9939817072, 9656106432, 9371121357, 9084838077, 8797224231, 8508275730, 8217937186,
  7926176709, 7632960675, 7338253278, 7042016246, 6744209714, 6444790034, 6143711678, 5840925194, 5536389010, 5230031123,
  4921789575, 4611597159, 4299380149, 3985057620, 3668540869, 3349731011, 3028522094, 2704782547, 2378370807, 2049124004,
  1716851530, 1381329431, 1042283899, 699379573, 352188825, 0]

private def c171_out : List Nat :=
[0, 291862069, 583128085, 873798033, 1163871898, 1453349666, 1742231322, 2030516851, 2318206239, 2605299471,
  2891796533, 3177697409, 3463002086, 3747710548, 4031822782, 4315338772, 4598258505, 4880581966, 5162309140, 5443440013,
  5723974571, 6003912799, 6283254684, 6562000210, 6840149364, 7117702132, 7394658499, 7671018451, 7946781974, 8221949054,
  8496519677, 8770493829, 9043871495, 9316652662, 9588837317, 9860425445, 10131417032, 10401812065, 10671610530, 10940812413,
  11209417700, 11477426378, 11744838433, 12011653852, 12277872621, 12543494727, 12808520156, 13072948895, 13336780931, 13600016250,
  13862654840, 14124696687, 14386141778, 14646990099, 14907241638, 15166896382, 15425954318, 15684415434, 15942279716, 16199547152,
  16456217729, 16712291434, 16967768255, 17222648179, 17476931194, 17730617288, 17983706448, 18236198662, 18488093918, 18739392203,
  18990093506, 19240197814, 19489705116, 19738615400, 19986928654, 20234644866, 20481764025, 20728286119, 20974211136, 21219539065,
  21464269895, 21708403614, 21951940211, 22194879675, 22437221995, 22678967160, 22920115159, 23160665980, 23400619613, 23639976048,
  23878735273, 24116897278, 24354462052, 24591429585, 24827799866, 25063572885, 25298748632, 25533327096, 25767308267, 26000692136,
  26233478692, 26465667925, 26697259825, 26928254382, 27158651586, 27388451428, 27617653898, 27846258986, 28074266683, 28301676979,
  28528489864, 28754705329, 28980323365, 29205343962, 29429767111, 29653592802, 29876821027, 30099451776, 30321485039, 30542920808,
  30763759073, 30983999825, 31203643055, 31422688754, 31641136912, 31858987520, 32076240570, 32292896051, 32508953955, 32724414272,
  32939276994, 33153542110, 33367209612, 33580279490, 33792751735, 34004626337, 34215903287, 34426582575, 34636664192, 34846148129,
  35055034375, 35263322921, 35471013758, 35678106875, 35884602263, 36090499912, 36295799813, 36500501955, 36704606329, 36908112924,
  37111021731, 37313332740, 37515045941, 37716161324, 37916678878, 38116598594, 38315920462, 38514644471, 38712770612, 38910298874,
  39107229248, 39303561723, 39499296289, 39694432937, 39888971656, 40082912436, 40276255267, 40469000139, 40661147043, 40852695968,
  41043646904, 41233999842, 41423754771, 41612911682, 41801470566, 41989431412, 42176794211, 42363558953, 42549725629, 42735294230,
  42920264746, 43104637168, 43288411487, 43471587693, 43654165778, 43836145733, 44017527548, 44198311216, 44378496727, 44558084073,
  44737073246, 44915464237, 45093257039, 45270451643, 45447048041, 45623046226, 45798446190, 45973247925, 46147451424, 46321056680,
  46494063686, 46666472435, 46838282920, 47009495134, 47180109071, 47350124725, 47519542090, 47688361159, 47856581927, 48024204388,
  48191228537, 48357654368, 48523481877, 48688711058, 48853341907, 49017374419, 49180808590, 49343644415, 49505881890, 49667521012,
  49828561777, 49989004181, 50148848222, 50308093896, 50466741200, 50624790131, 50782240687, 50939092866, 51095346666, 51251002084,
  51406059119, 51560517769, 51714378032, 51867639908, 52020303395, 52172368492, 52323835199, 52474703515, 52624973440, 52774644973,
  52923718114, 53072192863, 53220069221, 53367347188, 53514026764, 53660107950, 53805590747, 53950475155, 54094761176, 54238448811,
  54381538060, 54524028925, 54665921408, 54807215510, 54947911232, 55088008576, 55227507544, 55366408137, 55504710357, 55642414206,
  55779519686, 55916026798, 56051935544, 56187245926, 56321957946, 56456071605, 56589586905, 56722503847, 56854822433, 56986542664,
  57117664542, 57248188067, 57378113241, 57507440064, 57636168536, 57764298659, 57891830432, 58018763855, 58145098928, 58270835650,
  58395974020, 58520514037, 58644455699, 58767799004, 58890543950, 59012690534, 59134238752, 59255188601, 59375540076, 59495293171,
  59614447882, 59733004202, 59850962124, 59968321640, 60085082742, 60201245421, 60316809666, 60431775467, 60546142812, 60659911689,
  60773082086, 60885653989, 60997627385, 61109002260, 61219778600, 61329956390, 61439535616, 61548516262, 61656898314, 61764681756,
  61871866573, 61978452750, 62084440271, 62189829121, 62294619285, 62398810748, 62502403495, 62605397511, 62707792782, 62809589293,
  62910787031, 63011385981, 63111386130, 63210787465, 63309589974, 63407793644, 63505398463, 63602404420, 63698811504, 63794619705,
  63889829013, 63984439418, 64078450912, 64171863486, 64264677133, 64356891846, 64448507618, 64539524444, 64629942319, 64719761238,
  64808981197, 64897602193, 64985624224, 65073047288, 65159871384, 65246096512, 65331722672, 65416749866, 65501178095, 65585007362,
  65668237671, 65750869025, 65832901430, 65914334891, 65995169414, 66075405007, 66155041677, 66234079433, 66312518285, 66390358242,
  66467599316, 66544241518, 66620284860, 66695729355, 66770575017, 66844821861, 66918469902, 66991519155, 67063969637, 67135821365,
  67207074357, 67277728631, 67347784207, 67417241104, 67486099342, 67554358943, 67622019928, 67689082318, 67755546137, 67821411407,
  67886678153, 67951346398, 68015416168, 68078887487, 68141760381, 68204034876, 68265710999, 68326788776, 68387268235, 68447149403,
  68506432308, 68565116979, 68623203443, 68680691729, 68737581866, 68793873882, 68849567807, 68904663669, 68959161497, 69013061321,
  69066363169, 69119067070, 69171173052, 69222681145, 69273591376, 69323903774, 69373618366, 69422735180, 69471254243, 69519175581,
  69566499221, 69613225188, 69659353507, 69704884202, 69749817297, 69794152815, 69837890778, 69881031207, 69923574123, 69965519544,
  70006867489, 70047617975, 70087771018, 70127326632, 70166284831, 70204645627, 70242409030, 70279575049, 70316143691, 70352114962,
  70387488866, 70422265404, 70456444577, 70490026382, 70523010815, 70555397869, 70587187536, 70618379804, 70648974659, 70678972084,
  70708372061, 70737174566, 70765379575, 70792987059, 70819996986, 70846409321, 70872224026, 70897441057, 70922060368, 70946081909,
  70969505624, 70992331455, 71014559337, 71036189202, 71057220975, 71077654578, 71097489925, 71116726926, 71135365484, 71153405496,
  71170846851, 71187689432, 71203933113, 71219577761, 71234623234, 71249069379, 71262916054, 71276163126, 71288810469, 71300857968,
  71312305521, 71323153033, 71333400418, 71343047596, 71352094496, 71360541054, 71368387213, 71375632924, 71382278145, 71388322841,
  71393766983, 71398610550, 71402853525, 71406495900, 71409537672, 71411978843, 71413819422, 71415059424, 71415698869, 71415737782,
  71415176194, 71414014141, 71412251665, 71409888813, 71406925637, 71403362193, 71399198541, 71394434747, 71389070880, 71383107012,
  71376543221, 71369379587, 71361616195, 71353253132, 71344290490, 71334728363, 71324566849, 71313806049, 71302446066, 71290487007,
  71277928982, 71264772101, 71251016479, 71236662234, 71221709484, 71206158350, 71190008953, 71173261418, 71155915870, 71137972436,
  71119431244, 71100292424, 71080556107, 71060222424, 71039291508, 71017763492, 70995638510, 70972916696, 70949598184, 70925683108,
  70901171604, 70876063806, 70850359848, 70824059864, 70797163987, 70769672350, 70741585085, 70712902323, 70683624195, 70653750829,
  70623282353, 70592218893, 70560560573, 70528307516, 70495459843, 70462017673, 70427981123, 70393350310, 70358125354, 70322306373,
  70285893482, 70248886791, 70211286408, 70173092437, 70134304978, 70094924127, 70054949979, 70014382625, 69973222150, 69931468635,
  69889122157, 69846182786, 69802650588, 69758525624, 69713807949, 69668497612, 69622594656, 69576099119, 69529011032, 69481330419,
  69433057299, 69384191683, 69334733577, 69284682981, 69234039886, 69182804275, 69130976125, 69078555402, 69025542066, 68971936067,
  68917737347, 68862945837, 68807561461, 68751584131, 68695013751, 68637850213, 68580093399, 68521743182, 68462799422, 68403261969,
  68343130659, 68282405318, 68221085757, 68159171776, 68096663161, 68033559686, 67969861108, 67905567170, 67840677602, 67775192117,
  67709110412, 67642432168, 67575157050, 67507284703, 67438814755, 67369746816, 67300080475, 67229815302, 67158950846, 67087486634,
  67015422172, 66942756941, 66869490399, 66795621977, 66721151080, 66646077086, 66570399344, 66494117172, 66417229857, 66339736654,
  66261636782, 66182929423, 66103613720, 66023688775, 65943153647, 65862007347, 65780248838, 65697877028, 65614890768, 65531288847,
  65447069984, 65362232825, 65276775931, 65190697770, 65103996701, 65016670955, 64928721926, 64840150992, 64750959511, 64661149184,
  64570721862, 64479678832, 64388021363, 64295750681, 64202868019, 64109374592, 64015271598, 63920560215, 63825241578, 63729316830,
  63632787096, 63535653482, 63437917076, 63339578922, 63240640019, 63141101400, 63040964136, 62940229170, 62838897398, 62736969810,
  62634447349, 62531330966, 62427621735, 62323320514, 62218428114, 62112945356, 62006873099, 61900212126, 61792963202, 61685127073,
  61576704464, 61467696084, 61358102651, 61247924864, 61137163373, 61025818809, 60913891814, 60801383010, 60688293062, 60574622553,
  60460371952, 60345541772, 60230132504, 60114145169, 59997579761, 59880436745, 59762716564, 59644419641, 59525546380, 59406097162,
  59286072348, 59165472279, 59044297239, 58922547526, 58800223417, 58677325166, 58553853007, 58429807150, 58305187749, 58179994970,
  58054228958, 57927889834, 57800977697, 57673492585, 57545434550, 57416803622, 57287599805, 57157823080, 57027473404, 56896550709,
  56765054902, 56632985825, 56500343335, 56367127263, 56233337413, 56098973565, 55964035471, 55828523369, 55692437895, 55555778622,
  55418545182, 55280737089, 55142353828, 55003394945, 54863859865, 54723747982, 54583059216, 54441792893, 54299948310, 54157524728,
  54014521378, 53870937455, 53726772120, 53582024599, 53436693981, 53290779320, 53144279631, 52997193997, 52849521357, 52701260609,
  52552410722, 52402970511, 52252939088, 52102315294, 51951097813, 51799285284, 51646876298, 51493869400, 51340263208, 51186056167,
  51031246672, 50875833065, 50719813633, 50563186740, 50405950561, 50248103211, 50089642746, 49930567360, 49770875086, 49610563588,
  49449630778, 49288074428, 49125892104, 48963081538, 48799640123, 48635565475, 48470854788, 48305505397, 48139514483, 47972879122,
  47805596314, 47637662935, 47469075728, 47299831347, 47129926325, 46959357073, 46788119883, 46616210881, 46443626190, 46270361632,
  46096412868, 45921775387, 45746444496, 45570415304, 45393682716, 45216241412, 45038085837, 44859210179, 44679608417, 44499274144,
  44318200627, 44136380782, 43953807133, 43770471775, 43586366331, 43401481895, 43215808992, 43029337434, 42842056265, 42653953641,
  42465016671, 42275231230, 42084581676, 41893050496, 41700617778, 41507259567, 41313515286, 41119383204, 40924861581, 40730010256,
  40534856475, 40339305817, 40143356479, 39947002372, 39750245921, 39553085267, 39355518530, 39157543809, 38959154797, 38760353945,
  38561139292, 38361508857, 38161460638, 37960988089, 37760084581, 37558757156, 37357012941, 37154831325, 36952205449, 36749151860,
  36545663667, 36341743409, 36137412775, 35932635990, 35727405910, 35521725027, 35315600768, 35109020928, 34901983077, 34694484747,
  34486523460, 34278096696, 34069207010, 33859851852, 33650023469, 33439719205, 33228941648, 33017688110, 32805966510, 32593763467,
  32381059993, 32167864028, 31954172687, 31740076664, 31525401655, 31310227943, 31094552513, 30878372310, 30661684235, 30444485147,
  30226771861, 30008541148, 29789783829, 29570502489, 29350693756, 29130354209, 28909480378, 28688068739, 28466109526, 28243605309,
  28020552402, 27796947076, 27572785518, 27348057403, 27122765286, 26896905198, 26670473080, 26443464819, 26215876235, 25987703080,
  25758941034, 25529578778, 25299618780, 25069056497, 24837887305, 24606106499, 24373709292, 24140778585, 23907382751, 23673340446,
  23438661276, 23203324956, 22967325980, 22730674130, 22493348310, 22255342721, 22016746473, 21777458367, 21537472215, 21296781734,
  21055380479, 20813261887, 20570419273, 20326862926, 20082568676, 19837529393, 19591737751, 19345204297, 19097903342, 18849827086,
  18600986228, 18351353820, 18100979044, 17849815031, 17597833514, 17345025476, 17091381629, 16836892463, 16581569076, 16325380544,
  16068316572, 15810366605, 15551519749, 15291787300, 15031135228, 14769551661, 14507024393, 14243575149, 13979174761, 13713757826,
  13447364873, 13179969409, 12911534297, 12642085374, 12371562456, 12100000942, 11827326410, 11553560034, 11278672993, 11002644434,
  10725458414, 10447090627, 10167515558, 9886714272, 9604663094, 9321337482, 9036713664, 8750759280, 8463470241, 8174791160,
  7884690146, 7593133575, 7300085641, 7005508072, 6709361002, 6411600784, 6112181890, 5811054869, 5508178148, 5203479723,
  4896897638, 4588364685, 4277807138, 3965144071, 3650286783, 3333136387, 3013586933, 2691506848, 2366754570, 2039167230,
  1708554218, 1374691582, 1037305512, 696060648, 350529362, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 975 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 845 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118161549 119077530 1000000 tailC_130_1024 845 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 778407479194 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    778407479194 * 915981 ^ 300 ≤ 3 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 3 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 975, (runPrimalTours 975 130 1024 300 (gsInitList180 975)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 975) (b := 130) (epsP := 1024) (s_sub_b := 845) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118161549) (bp := 119077530) (p := 915981) (q := 1000000)
    (D := 1000000000) (A := 778407479194) (B := 3) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 975 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 805) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 975 170 44000 7 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 805) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 975 170 44000 21 u130 = c170_out := by
  have ha0 : runPrimalTours 975 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 975 170 44000 21 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 975 170 44000 t u130) (show (21 : Nat) = 14 + 7 from rfl)).trans
      ((runPrimalTours_add 975 170 44000 14 7 u130).trans
        ((congrArg (runPrimalTours 975 170 44000 7) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 975 171 44000 6 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 804) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 975 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 975 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 290389805 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 975 W14_D_FIN W14_EPS_172 (runCone 975 w14OuterCone c171_out) = 290389805 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 290389805 D24 (57346994 * 57346994) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 975 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 975 975 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 975 975 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 975, (gsSchedUQ24_180 975 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 975 w14OuterStages = (runPrimalTours 975 171 W14_EPS_172 6 (runPrimalTours 975 170 W14_EPS_172 21 (runPrimalTours 975 130 W14_EPS_PRE 300 (gsInitList180 975)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 975 w14OuterStages = (runPrimalTours 975 171 44000 6 (runPrimalTours 975 170 44000 21 (runPrimalTours 975 130 1024 300 (gsInitList180 975)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 975, (runPrimalTours 975 170 44000 21 (runPrimalTours 975 130 1024 300 (gsInitList180 975))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 21 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 975 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 975) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 975) (le_refl 975)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 975) (le_refl 975)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 290389805 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 975 W14_D_FIN W14_EPS_172
            (runCone 975 w14OuterCone (gsSchedUQ24_180 975 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 975 W14_D_FIN W14_EPS_172 (runCone 975 w14OuterCone c171_out) := hmono_n
      _ = 290389805 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((290389805 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((57346994 * 57346994 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
