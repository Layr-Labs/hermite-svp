import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 959` Hermite Multiplier (`gamma = 49596996 / 10000 = 4959.699600`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 170x20 -> 171x7` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `285518032` (`gamma_exact = 4959.699520 <= 4959.699600`).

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
def W14_GAMMA_NUM : Nat := 49596996
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 170 20 W14_EPS_172
  , .primal 171 7 W14_EPS_172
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
[0, 2419800704, 4834549632, 7244246784, 9648892160, 12048485760, 14443027584, 16832517632, 19216955904, 21596342400,
  23970677120, 26339960064, 28704191232, 31063370624, 33417498240, 35766574080, 38110598144, 40449570432, 42783490944, 45112359680,
  47436176640, 49754941824, 52068655232, 54377316864, 56680926720, 58979484800, 61272991104, 63561445632, 65844848384, 68123199360,
  70396498560, 72664745984, 74927941632, 77186085504, 79439177600, 81687217920, 83930206464, 86168143232, 88401028224, 90628861440,
  92851642880, 95069372544, 97282050432, 99489676544, 101692250880, 103889773440, 106082244224, 108269663232, 110452030464, 112629345920,
  114801609600, 116968821504, 119130981632, 121288089984, 123440146560, 125587151360, 127729104384, 129866005632, 131997855104, 134124652800,
  136246398720, 138363092864, 140474735232, 142581325824, 144682864640, 146779351680, 148870786944, 150957170432, 153038502144, 155114782080,
  157186010240, 159252186624, 161313311232, 163369384064, 165420405120, 167466374400, 169507291904, 171543157632, 173573971584, 175599733760,
  177620444160, 179636102784, 181646709632, 183652264704, 185652768000, 187648219520, 189638619264, 191623967232, 193604263424, 195579507840,
  197549700480, 199514841344, 201474930432, 203429967744, 205379953280, 207324887040, 209264769024, 211199599232, 213129377664, 215054104320,
  216973779200, 218888402304, 220797973632, 222702493184, 224601960960, 226496376960, 228385741184, 230270053632, 232149314304, 234023523200,
  235892680320, 237756785664, 239615839232, 241469841024, 243318791040, 245162689280, 247001535744, 248835330432, 250664073344, 252487764480,
  254306403840, 256119991424, 257928527232, 259732011264, 261530443520, 263323824000, 265112152704, 266895429632, 268673654784, 270446828160,
  272214949760, 273978019584, 275736037632, 277489003904, 279236918400, 280979781120, 282717592064, 284450351232, 286178058624, 287900714240,
  289618318080, 291330870144, 293038370432, 294740818944, 296438215680, 298130560640, 299817853824, 301500095232, 303177284864, 304849422720,
  306516508800, 308178543104, 309835525632, 311487456384, 313134335360, 314776162560, 316412937984, 318044661632, 319671333504, 321292953600,
  322909521920, 324521038464, 326127503232, 327728916224, 329325277440, 330916586880, 332502844544, 334084050432, 335660204544, 337231306880,
  338797357440, 340358356224, 341914303232, 343465198464, 345011041920, 346551833600, 348087573504, 349618261632, 351143897984, 352664482560,
  354180015360, 355690496384, 357195925632, 358696303104, 360191628800, 361681902720, 363167124864, 364647295232, 366122413824, 367592480640,
  369057495680, 370517458944, 371972370432, 373422230144, 374867038080, 376306794240, 377741498624, 379171151232, 380595752064, 382015301120,
  383429798400, 384839243904, 386243637632, 387642979584, 389037269760, 390426508160, 391810694784, 393189829632, 394563912704, 395932944000,
  397296923520, 398655851264, 400009727232, 401358551424, 402702323840, 404041044480, 405374713344, 406703330432, 408026895744, 409345409280,
  410658871040, 411967281024, 413270639232, 414568945664, 415862200320, 417150403200, 418433554304, 419711653632, 420984701184, 422252696960,
  423515640960, 424773533184, 426026373632, 427274162304, 428516899200, 429754584320, 430987217664, 432214799232, 433437329024, 434654807040,
  435867233280, 437074607744, 438276930432, 439474201344, 440666420480, 441853587840, 443035703424, 444212767232, 445384779264, 446551739520,
  447713648000, 448870504704, 450022309632, 451169062784, 452310764160, 453447413760, 454579011584, 455705557632, 456827051904, 457943494400,
  459054885120, 460161224064, 461262511232, 462358746624, 463449930240, 464536062080, 465617142144, 466693170432, 467764146944, 468830071680,
  469890944640, 470946765824, 471997535232, 473043252864, 474083918720, 475119532800, 476150095104, 477175605632, 478196064384, 479211471360,
  480221826560, 481227129984, 482227381632, 483222581504, 484212729600, 485197825920, 486177870464, 487152863232, 488122804224, 489087693440,
  490047530880, 491002316544, 491952050432, 492896732544, 493836362880, 494770941440, 495700468224, 496624943232, 497544366464, 498458737920,
  499368057600, 500272325504, 501171541632, 502065705984, 502954818560, 503838879360, 504717888384, 505591845632, 506460751104, 507324604800,
  508183406720, 509037156864, 509885855232, 510729501824, 511568096640, 512401639680, 513230130944, 514053570432, 514871958144, 515685294080,
  516493578240, 517296810624, 518094991232, 518888120064, 519676197120, 520459222400, 521237195904, 522010117632, 522777987584, 523540805760,
  524298572160, 525051286784, 525798949632, 526541560704, 527279120000, 528011627520, 528739083264, 529461487232, 530178839424, 530891139840,
  531598388480, 532300585344, 532997730432, 533689823744, 534376865280, 535058855040, 535735793024, 536407679232, 537074513664, 537736296320,
  538393027200, 539044706304, 539691333632, 540332909184, 540969432960, 541600904960, 542227325184, 542848693632, 543465010304, 544076275200,
  544682488320, 545283649664, 545879759232, 546470817024, 547056823040, 547637777280, 548213679744, 548784530432, 549350329344, 549911076480,
  550466771840, 551017415424, 551563007232, 552103547264, 552639035520, 553169472000, 553694856704, 554215189632, 554730470784, 555240700160,
  555745877760, 556246003584, 556741077632, 557231099904, 557716070400, 558195989120, 558670856064, 559140671232, 559605434624, 560065146240,
  560519806080, 560969414144, 561413970432, 561853474944, 562287927680, 562717328640, 563141677824, 563560975232, 563975220864, 564384414720,
  564788556800, 565187647104, 565581685632, 565970672384, 566354607360, 566733490560, 567107321984, 567476101632, 567839829504, 568198505600,
  568552129920, 568900702464, 569244223232, 569582692224, 569916109440, 570244474880, 570567788544, 570886050432, 571199260544, 571507418880,
  571810525440, 572108580224, 572401583232, 572689534464, 572972433920, 573250281600, 573523077504, 573790821632, 574053513984, 574311154560,
  574563743360, 574811280384, 575053765632, 575291199104, 575523580800, 575750910720, 575973188864, 576190415232, 576402589824, 576609712640,
  576811783680, 577008802944, 577200770432, 577387686144, 577569550080, 577746362240, 577918122624, 578084831232, 578246488064, 578403093120,
  578554646400, 578701147904, 578842597632, 578978995584, 579110341760, 579236636160, 579357878784, 579474069632, 579585208704, 579691296000,
  579792331520, 579888315264, 579979247232, 580065127424, 580145955840, 580221732480, 580292457344, 580358130432, 580418751744, 580474321280,
  580524839040, 580570305024, 580610719232, 580646081664, 580676392320, 580701651200, 580721858304, 580737013632, 580747117184, 580752168960,
  580752168960, 580747117184, 580737013632, 580721858304, 580701651200, 580676392320, 580646081664, 580610719232, 580570305024, 580524839040,
  580474321280, 580418751744, 580358130432, 580292457344, 580221732480, 580145955840, 580065127424, 579979247232, 579888315264, 579792331520,
  579691296000, 579585208704, 579474069632, 579357878784, 579236636160, 579110341760, 578978995584, 578842597632, 578701147904, 578554646400,
  578403093120, 578246488064, 578084831232, 577918122624, 577746362240, 577569550080, 577387686144, 577200770432, 577008802944, 576811783680,
  576609712640, 576402589824, 576190415232, 575973188864, 575750910720, 575523580800, 575291199104, 575053765632, 574811280384, 574563743360,
  574311154560, 574053513984, 573790821632, 573523077504, 573250281600, 572972433920, 572689534464, 572401583232, 572108580224, 571810525440,
  571507418880, 571199260544, 570886050432, 570567788544, 570244474880, 569916109440, 569582692224, 569244223232, 568900702464, 568552129920,
  568198505600, 567839829504, 567476101632, 567107321984, 566733490560, 566354607360, 565970672384, 565581685632, 565187647104, 564788556800,
  564384414720, 563975220864, 563560975232, 563141677824, 562717328640, 562287927680, 561853474944, 561413970432, 560969414144, 560519806080,
  560065146240, 559605434624, 559140671232, 558670856064, 558195989120, 557716070400, 557231099904, 556741077632, 556246003584, 555745877760,
  555240700160, 554730470784, 554215189632, 553694856704, 553169472000, 552639035520, 552103547264, 551563007232, 551017415424, 550466771840,
  549911076480, 549350329344, 548784530432, 548213679744, 547637777280, 547056823040, 546470817024, 545879759232, 545283649664, 544682488320,
  544076275200, 543465010304, 542848693632, 542227325184, 541600904960, 540969432960, 540332909184, 539691333632, 539044706304, 538393027200,
  537736296320, 537074513664, 536407679232, 535735793024, 535058855040, 534376865280, 533689823744, 532997730432, 532300585344, 531598388480,
  530891139840, 530178839424, 529461487232, 528739083264, 528011627520, 527279120000, 526541560704, 525798949632, 525051286784, 524298572160,
  523540805760, 522777987584, 522010117632, 521237195904, 520459222400, 519676197120, 518888120064, 518094991232, 517296810624, 516493578240,
  515685294080, 514871958144, 514053570432, 513230130944, 512401639680, 511568096640, 510729501824, 509885855232, 509037156864, 508183406720,
  507324604800, 506460751104, 505591845632, 504717888384, 503838879360, 502954818560, 502065705984, 501171541632, 500272325504, 499368057600,
  498458737920, 497544366464, 496624943232, 495700468224, 494770941440, 493836362880, 492896732544, 491952050432, 491002316544, 490047530880,
  489087693440, 488122804224, 487152863232, 486177870464, 485197825920, 484212729600, 483222581504, 482227381632, 481227129984, 480221826560,
  479211471360, 478196064384, 477175605632, 476150095104, 475119532800, 474083918720, 473043252864, 471997535232, 470946765824, 469890944640,
  468830071680, 467764146944, 466693170432, 465617142144, 464536062080, 463449930240, 462358746624, 461262511232, 460161224064, 459054885120,
  457943494400, 456827051904, 455705557632, 454579011584, 453447413760, 452310764160, 451169062784, 450022309632, 448870504704, 447713648000,
  446551739520, 445384779264, 444212767232, 443035703424, 441853587840, 440666420480, 439474201344, 438276930432, 437074607744, 435867233280,
  434654807040, 433437329024, 432214799232, 430987217664, 429754584320, 428516899200, 427274162304, 426026373632, 424773533184, 423515640960,
  422252696960, 420984701184, 419711653632, 418433554304, 417150403200, 415862200320, 414568945664, 413270639232, 411967281024, 410658871040,
  409345409280, 408026895744, 406703330432, 405374713344, 404041044480, 402702323840, 401358551424, 400009727232, 398655851264, 397296923520,
  395932944000, 394563912704, 393189829632, 391810694784, 390426508160, 389037269760, 387642979584, 386243637632, 384839243904, 383429798400,
  382015301120, 380595752064, 379171151232, 377741498624, 376306794240, 374867038080, 373422230144, 371972370432, 370517458944, 369057495680,
  367592480640, 366122413824, 364647295232, 363167124864, 361681902720, 360191628800, 358696303104, 357195925632, 355690496384, 354180015360,
  352664482560, 351143897984, 349618261632, 348087573504, 346551833600, 345011041920, 343465198464, 341914303232, 340358356224, 338797357440,
  337231306880, 335660204544, 334084050432, 332502844544, 330916586880, 329325277440, 327728916224, 326127503232, 324521038464, 322909521920,
  321292953600, 319671333504, 318044661632, 316412937984, 314776162560, 313134335360, 311487456384, 309835525632, 308178543104, 306516508800,
  304849422720, 303177284864, 301500095232, 299817853824, 298130560640, 296438215680, 294740818944, 293038370432, 291330870144, 289618318080,
  287900714240, 286178058624, 284450351232, 282717592064, 280979781120, 279236918400, 277489003904, 275736037632, 273978019584, 272214949760,
  270446828160, 268673654784, 266895429632, 265112152704, 263323824000, 261530443520, 259732011264, 257928527232, 256119991424, 254306403840,
  252487764480, 250664073344, 248835330432, 247001535744, 245162689280, 243318791040, 241469841024, 239615839232, 237756785664, 235892680320,
  234023523200, 232149314304, 230270053632, 228385741184, 226496376960, 224601960960, 222702493184, 220797973632, 218888402304, 216973779200,
  215054104320, 213129377664, 211199599232, 209264769024, 207324887040, 205379953280, 203429967744, 201474930432, 199514841344, 197549700480,
  195579507840, 193604263424, 191623967232, 189638619264, 187648219520, 185652768000, 183652264704, 181646709632, 179636102784, 177620444160,
  175599733760, 173573971584, 171543157632, 169507291904, 167466374400, 165420405120, 163369384064, 161313311232, 159252186624, 157186010240,
  155114782080, 153038502144, 150957170432, 148870786944, 146779351680, 144682864640, 142581325824, 140474735232, 138363092864, 136246398720,
  134124652800, 131997855104, 129866005632, 127729104384, 125587151360, 123440146560, 121288089984, 119130981632, 116968821504, 114801609600,
  112629345920, 110452030464, 108269663232, 106082244224, 103889773440, 101692250880, 99489676544, 97282050432, 95069372544, 92851642880,
  90628861440, 88401028224, 86168143232, 83930206464, 81687217920, 79439177600, 77186085504, 74927941632, 72664745984, 70396498560,
  68123199360, 65844848384, 63561445632, 61272991104, 58979484800, 56680926720, 54377316864, 52068655232, 49754941824, 47436176640,
  45112359680, 42783490944, 40449570432, 38110598144, 35766574080, 33417498240, 31063370624, 28704191232, 26339960064, 23970677120,
  21596342400, 19216955904, 16832517632, 14443027584, 12048485760, 9648892160, 7244246784, 4834549632, 2419800704, 0]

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
[0, 345237889, 689756273, 1033555152, 1376634526, 1718994395, 2060634759, 2401555618, 2741756972, 3081238821,
  3420001165, 3758044004, 4095367338, 4431971167, 4767855491, 5103020310, 5437465624, 5771191433, 6104197737, 6436484535,
  6768051828, 7098899616, 7429027899, 7758436677, 8087125950, 8415095717, 8742345979, 9068876736, 9394687988, 9719779734,
  10044151975, 10367804711, 10690737941, 11012951666, 11334445886, 11655220600, 11975275809, 12294611513, 12613227711, 12931124404,
  13248301591, 13564759273, 13880497449, 14195516120, 14509815285, 14823394945, 15136255099, 15448395748, 15759816891, 16070518529,
  16380500661, 16689763288, 16998306409, 17306130025, 17613234135, 17919618740, 18225283839, 18530229433, 18834455521, 19137962104,
  19440749182, 19742816754, 20044164821, 20344793383, 20644702439, 20943891990, 21242362036, 21540112577, 21837143612, 22133455142,
  22429047167, 22723919687, 23018072702, 23311506212, 23604220217, 23896214717, 24187489712, 24478045202, 24767881188, 25056997669,
  25345394645, 25633072116, 25920030083, 26206268545, 26491787503, 26776586956, 27060666905, 27344027349, 27626668289, 27908589725,
  28189791656, 28470274083, 28750037006, 29029080425, 29307404339, 29585008749, 29861893655, 30138059057, 30413504955, 30688231349,
  30962238239, 31235525625, 31508093507, 31779941885, 32051070758, 32321480127, 32591169992, 32860140353, 33128391210, 33395922563,
  33662734412, 33928826757, 34194199597, 34458852933, 34722786765, 34986001092, 35248495915, 35510271233, 35771327047, 36031663356,
  36291280161, 36550177461, 36808355256, 37065813546, 37322552331, 37578571611, 37833871386, 38088451656, 38342312421, 38595453680,
  38847875434, 39099577682, 39350560425, 39600823662, 39850367393, 40099191618, 40347296337, 40594681550, 40841347256, 41087293456,
  41332520150, 41577027337, 41820815017, 42063883191, 42306231858, 42547861018, 42788770671, 43028960817, 43268431456, 43507182588,
  43745214212, 43982526329, 44219118939, 44454992041, 44690145636, 44924579723, 45158294303, 45391289375, 45623564940, 45855120997,
  46085957547, 46316074589, 46545472124, 46774150152, 47002108672, 47229347685, 47455867191, 47681667189, 47906747680, 48131108664,
  48354750141, 48577672112, 48799874576, 49021357533, 49242120984, 49462164929, 49681489368, 49900094301, 50117979728, 50335145650,
  50551592067, 50767318979, 50982326386, 51196614289, 51410182687, 51623031581, 51835160972, 52046570859, 52257261243, 52467232124,
  52676483502, 52885015378, 53092827751, 53299920623, 53506293993, 53711947861, 53916882228, 54121097094, 54324592460, 54527368325,
  54729424690, 54930761555, 55131378920, 55331276785, 55530455150, 55728914016, 55926653383, 56123673250, 56319973618, 56515554487,
  56710415857, 56904557728, 57097980100, 57290682973, 57482666347, 57673930221, 57864474596, 58054299472, 58243404848, 58431790724,
  58619457100, 58806403976, 58992631351, 59178139226, 59362927600, 59546996472, 59730345843, 59912975712, 60094886078, 60276076942,
  60456548302, 60636300159, 60815332512, 60993645360, 61171238703, 61348112541, 61524266873, 61699701698, 61874417016, 62048412826,
  62221689128, 62394245921, 62566083205, 62737200979, 62907599243, 63077277996, 63246237237, 63414476966, 63581997183, 63748797887,
  63914879077, 64080240753, 64244882914, 64408805560, 64572008691, 64734492306, 64896256404, 65057300986, 65217626050, 65377231597,
  65536117626, 65694284137, 65851731130, 66008458605, 66164466561, 66319754998, 66474323916, 66628173316, 66781303197, 66933713559,
  67085404402, 67236375727, 67386627534, 67536159823, 67684972594, 67833065848, 67980439585, 68127093805, 68273028509, 68418243698,
  68562739372, 68706515532, 68849572179, 68991909314, 69133526937, 69274425049, 69414603652, 69554062746, 69692802332, 69830822412,
  69968122987, 70104704058, 70240565626, 70375707693, 70510130260, 70643833328, 70776816899, 70909080974, 71040625555, 71171450643,
  71301556240, 71430942347, 71559608966, 71687556099, 71814783747, 71941291911, 72067080593, 72192149795, 72316499518, 72440129763,
  72563040532, 72685231826, 72806703646, 72927455993, 73047488869, 73166802274, 73285396209, 73403270674, 73520425671, 73636861199,
  73752577259, 73867573851, 73981850974, 74095408629, 74208246815, 74320365531, 74431764777, 74542444551, 74652404853, 74761645681,
  74870167034, 74977968910, 75085051308, 75191414225, 75297057660, 75401981611, 75506186075, 75609671049, 75712436531, 75814482519,
  75915809010, 76016416000, 76116303487, 76215471468, 76313919940, 76411648900, 76508658344, 76604948269, 76700518672, 76795369550,
  76889500899, 76982912717, 77075604999, 77167577743, 77258830945, 77349364602, 77439178712, 77528273271, 77616648276, 77704303724,
  77791239612, 77877455938, 77962952699, 78047729893, 78131787517, 78215125569, 78297744048, 78379642951, 78460822277, 78541282025,
  78621022193, 78700042780, 78778343786, 78855925210, 78932787051, 79008929310, 79084351987, 79159055082, 79233038595, 79306302528,
  79378846882, 79450671658, 79521776858, 79592162484, 79661828538, 79730775023, 79799001941, 79866509296, 79933297091, 79999365330,
  80064714017, 80129343156, 80193252751, 80256442807, 80318913329, 80380664323, 80441695794, 80502007748, 80561600191, 80620473129,
  80678626569, 80736060517, 80792774980, 80848769966, 80904045482, 80958601535, 81012438132, 81065555282, 81117952992, 81169631270,
  81220590124, 81270829563, 81320349594, 81369150225, 81417231465, 81464593321, 81511235802, 81557158915, 81602362668, 81646847069,
  81690612125, 81733657843, 81775984230, 81817591293, 81858479037, 81898647469, 81938096594, 81976826417, 82014836942, 82052128174,
  82088700115, 82124552768, 82159686134, 82194100214, 82227795008, 82260770515, 82293026733, 82324563659, 82355381289, 82385479616,
  82414858634, 82443518334, 82471458705, 82498679736, 82525181412, 82550963719, 82576026641, 82600370160, 82623994257, 82646898912,
  82669084106, 82690549818, 82711296026, 82731322708, 82750629842, 82769217406, 82787085377, 82804233733, 82820662451, 82836371509,
  82851360886, 82865630560, 82879180509, 82892010713, 82904121152, 82915511807, 82926182659, 82936133690, 82945364884, 82953876224,
  82961667696, 82968739285, 82975090978, 82980722764, 82985634631, 82989826571, 82993298575, 82996050636, 82998082748, 82999394907,
  82999987109, 82999859353, 82999011639, 82997443968, 82995156342, 82992148766, 82988421245, 82983973786, 82978806398, 82972919091,
  82966311877, 82958984769, 82950937781, 82942170930, 82932684233, 82922477710, 82911551381, 82899905267, 82887539392, 82874453781,
  82860648459, 82846123454, 82830878794, 82814914508, 82798230627, 82780827182, 82762704206, 82743861733, 82724299797, 82704018433,
  82683017677, 82661297567, 82638858139, 82615699432, 82591821485, 82567224336, 82541908025, 82515872591, 82489118075, 82461644516,
  82433451954, 82404540429, 82374909981, 82344560649, 82313492471, 82281705487, 82249199734, 82215975249, 82182032068, 82147370227,
  82111989759, 82075890698, 82039073075, 82001536920, 81963282262, 81924309127, 81884617539, 81844207521, 81803079093, 81761232273,
  81718667076, 81675383514, 81631381596, 81586661328, 81541222713, 81495065750, 81448190434, 81400596755, 81352284701, 81303254254,
  81253505391, 81203038084, 81151852301, 81099948002, 81047325143, 80993983672, 80939923532, 80885144658, 80829646978, 80773430412,
  80716494871, 80658840259, 80600466469, 80541373386, 80481560883, 80421028822, 80359777055, 80297805421, 80235113745, 80171701838,
  80107569496, 80042716499, 79977142609, 79910847605, 79843831285, 79776093465, 79707633976, 79638452666, 79568549398, 79497924057,
  79426576537, 79354506747, 79281714611, 79208200066, 79133963065, 79059003572, 78983321564, 78906917032, 78829789978, 78751940416,
  78673368370, 78594073877, 78514056983, 78433317745, 78351856230, 78269672513, 78186766679, 78103138822, 78018789044, 77933717455,
  77847924173, 77761409322, 77674173034, 77586215447, 77497536706, 77408136961, 77318016369, 77227175090, 77135613290, 77043331139,
  76950328811, 76856606484, 76762164340, 76667002569, 76571121372, 76474520953, 76377201516, 76279163268, 76180406413, 76080931159,
  75980737711, 75879826274, 75778197058, 75675850271, 75572786119, 75469004806, 75364506532, 75259291495, 75153359889, 75046711906,
  74939347733, 74831267554, 74722471546, 74612959883, 74502732732, 74391790256, 74280132612, 74167759949, 74054672413, 73940870143,
  73826353270, 73711121917, 73595176197, 73478516215, 73361142065, 73243053833, 73124251593, 73004735408, 72884505329, 72763561396,
  72641903637, 72519532066, 72396446684, 72272647479, 72148134425, 72022907480, 71896966585, 71770311667, 71642942634, 71514859377,
  71386061769, 71256549664, 71126322896, 70995381280, 70863724608, 70731352651, 70598265157, 70464461851, 70329942433, 70194706577,
  70058753931, 69922084116, 69784696723, 69646591315, 69507767423, 69368224548, 69227962155, 69086979675, 68945276502, 68802851991,
  68659705458, 68515836175, 68371243372, 68225926231, 68079883887, 67933115424, 67785619870, 67637396196, 67488443314, 67338760070,
  67188345241, 67037197531, 66885315566, 66732697887, 66579342942, 66425249081, 66270414542, 66114837444, 65958515769, 65801447349,
  65643629839, 65485060684, 65325742007, 65165675977, 65004864641, 64843309885, 64681013642, 64517977808, 64354204962, 64189696323,
  64024453717, 63858478933, 63691773723, 63524339802, 63356178847, 63187292498, 63017682358, 62847349947, 62676296793, 62504524386,
  62332034178, 62158827584, 61984905981, 61810270660, 61634922921, 61458864028, 61282095204, 61104617635, 60926432418, 60747540661,
  60567943433, 60387641764, 60206636644, 60024929024, 59842519815, 59659409886, 59475600015, 59291090991, 59105883562, 58919978437,
  58733376281, 58546077717, 58358084003, 58169396912, 57980016808, 57789944128, 57599179147, 57407722098, 57215573286, 57022732852,
  56829200891, 56634978183, 56440064724, 56244460462, 56048165298, 55851179082, 55653501617, 55455132656, 55256072031, 55056319392,
  54855874336, 54654736406, 54452905230, 54250380243, 54047160822, 53843246432, 53638636336, 53433330180, 53227327252, 53020626629,
  52813227326, 52605128293, 52396328416, 52186826674, 51976621818, 51765712527, 51554097411, 51341775007, 51128743949, 50915002621,
  50700549327, 50485382292, 50269499920, 50052900404, 49835581449, 49617541087, 49398777164, 49179287256, 48959069157, 48738120214,
  48516438068, 48294019806, 48070862700, 47846963821, 47622320103, 47396928382, 47170785330, 46943887450, 46716231126, 46487812588,
  46258627906, 46028672998, 45797943566, 45566435312, 45334143548, 45101063375, 44867189674, 44632517091, 44397040019, 44160752589,
  43923648641, 43685721713, 43446965014, 43207371486, 42966933573, 42725643300, 42483492240, 42240471464, 41996571491, 41751782233,
  41506092922, 41259492060, 41011967229, 40763505022, 40514090890, 40263708935, 40012341671, 39759969657, 39506571049, 39252120936,
  38996589622, 38740582659, 38484107970, 38227152176, 37969696293, 37711748262, 37453305202, 37194457809, 36935031782, 36675107408,
  36414681674, 36153751528, 35892313875, 35630365576, 35367903450, 35104924270, 34841418861, 34577389811, 34312833752, 34047747266,
  33782126886, 33515969093, 33249264124, 32982014552, 32714216696, 32445866830, 32176961146, 31907489321, 31637453916, 31366850966,
  31095676415, 30823926155, 30551596011, 30278681739, 30005179024, 29731076551, 29456376793, 29181075212, 28905167189, 28628648025,
  28351512937, 28073844832, 27795712088, 27516933367, 27237518281, 26957446551, 26676712677, 26395326446, 26113266770, 25830527855,
  25547198818, 25263178467, 24978460621, 24693039004, 24406907179, 24120058589, 23832486558, 23544201383, 23255178901, 22965411991,
  22674893337, 22383633494, 22091606782, 21798805410, 21505240087, 21210883875, 20915785967, 20619899504, 20323196230, 20025667140,
  19727302956, 19428094182, 19128051928, 18827145283, 18525363966, 18222697435, 17919134811, 17614687404, 17309321201, 17003024346,
  16695784650, 16387623854, 16078512809, 15768386132, 15457284372, 15145181055, 14832039067, 14517884267, 14202656495, 13886391175,
  13569013912, 13250545907, 12930958368, 12610230472, 12288346310, 11965281608, 11641010888, 11315515254, 10988771071, 10660753839,
  10331439834, 10000796745, 9668820536, 9335455876, 9000670936, 8664432158, 8326703808, 7987447691, 7646624027, 7304189262,
  6960097969, 6614300811, 6266756340, 5917392694, 5566148073, 5212955449, 4857741301, 4500424939, 4140917937, 3779121734,
  3414930770, 3048213950, 2678830310, 2306617746, 1931386673, 1552914571, 1170929778, 785100517, 395006321, 0]

private def eVec130 : List Nat :=
[0, 4054701, 8105563, 12152544, 16195605, 20234705, 24269802, 28300858, 32327831, 36350682,
  40369370, 44383856, 48394099, 52400059, 56401697, 60398973, 64391848, 68380282, 72364234, 76343668,
  80318541, 84288817, 88254455, 92215417, 96171664, 100123156, 104069855, 108011723, 111948721, 115880810,
  119807952, 123730109, 127647242, 131559314, 135466286, 139368121, 143264780, 147156226, 151042422, 154923329,
  158798910, 162669128, 166533945, 170393325, 174247231, 178095624, 181938469, 185775728, 189607365, 193433343,
  197253626, 201068178, 204876961, 208679940, 212477078, 216268340, 220053690, 223833091, 227606509, 231373906,
  235135249, 238890501, 242639627, 246382591, 250119360, 253849897, 257574167, 261292137, 265003770, 268709033,
  272407891, 276100310, 279786254, 283465691, 287138585, 290804903, 294464610, 298117674, 301764061, 305403735,
  309036666, 312662817, 316282158, 319894654, 323500272, 327098979, 330690743, 334275531, 337853309, 341424046,
  344987709, 348544266, 352093684, 355635932, 359170977, 362698788, 366219332, 369732578, 373238495, 376737050,
  380228213, 383711953, 387188238, 390657037, 394118319, 397572054, 401018211, 404456759, 407887668, 411310908,
  414726447, 418134257, 421534307, 424926567, 428311007, 431687598, 435056311, 438417115, 441769981, 445114880,
  448451784, 451780663, 455101488, 458414230, 461718861, 465015353, 468303676, 471583803, 474855705, 478119354,
  481374723, 484621784, 487860508, 491090868, 494312838, 497526388, 500731493, 503928125, 507116256, 510295861,
  513466912, 516629383, 519783247, 522928478, 526065049, 529192934, 532312108, 535422544, 538524216, 541617099,
  544701167, 547776395, 550842757, 553900229, 556948784, 559988399, 563019047, 566040706, 569053349, 572056952,
  575051492, 578036943, 581013282, 583980484, 586938527, 589887385, 592827036, 595757455, 598678620, 601590507,
  604493094, 607386356, 610270271, 613144817, 616009971, 618865709, 621712011, 624548853, 627376214, 630194070,
  633002402, 635801186, 638590400, 641370025, 644140037, 646900417, 649651142, 652392191, 655123545, 657845181,
  660557079, 663259220, 665951581, 668634144, 671306888, 673969792, 676622838, 679266005, 681899273, 684522624,
  687136037, 689739494, 692332975, 694916462, 697489935, 700053375, 702606764, 705150084, 707683317, 710206443,
  712719445, 715222304, 717715004, 720197526, 722669852, 725131966, 727583849, 730025485, 732456856, 734877945,
  737288737, 739689213, 742079357, 744459154, 746828586, 749187637, 751536291, 753874533, 756202347, 758519716,
  760826625, 763123059, 765409003, 767684441, 769949359, 772203741, 774447572, 776680839, 778903526, 781115619,
  783317104, 785507966, 787688192, 789857768, 792016680, 794164915, 796302458, 798429297, 800545418, 802650809,
  804745455, 806829346, 808902466, 810964805, 813016350, 815057088, 817087007, 819106096, 821114341, 823111732,
  825098257, 827073903, 829038661, 830992518, 832935463, 834867486, 836788574, 838698719, 840597909, 842486133,
  844363381, 846229643, 848084909, 849929169, 851762412, 853584630, 855395813, 857195950, 858985034, 860763054,
  862530002, 864285868, 866030644, 867764321, 869486891, 871198345, 872898675, 874587872, 876265929, 877932838,
  879588590, 881233179, 882866597, 884488836, 886099890, 887699750, 889288410, 890865864, 892432104, 893987123,
  895530916, 897063476, 898584796, 900094871, 901593695, 903081261, 904557565, 906022600, 907476361, 908918842,
  910350039, 911769947, 913178559, 914575873, 915961882, 917336583, 918699971, 920052041, 921392789, 922722212,
  924040306, 925347065, 926642488, 927926570, 929199309, 930460699, 931710739, 932949426, 934176756, 935392727,
  936597336, 937790580, 938972457, 940142965, 941302102, 942449865, 943586253, 944711263, 945824895, 946927147,
  948018016, 949097503, 950165605, 951222322, 952267653, 953301597, 954324154, 955335322, 956335102, 957323493,
  958300494, 959266107, 960220331, 961163166, 962094613, 963014672, 963923343, 964820628, 965706527, 966581042,
  967444172, 968295921, 969136287, 969965275, 970782884, 971589117, 972383975, 973167460, 973939575, 974700322,
  975449703, 976187720, 976914376, 977629674, 978333617, 979026207, 979707448, 980377342, 981035893, 981683105,
  982318981, 982943525, 983556740, 984158631, 984749201, 985328455, 985896397, 986453031, 986998362, 987532395,
  988055134, 988566584, 989066751, 989555638, 990033252, 990499599, 990954682, 991398509, 991831084, 992252414,
  992662504, 993061361, 993448991, 993825400, 994190594, 994544581, 994887366, 995218956, 995539359, 995848582,
  996146631, 996433513, 996709237, 996973809, 997227238, 997469530, 997700693, 997920737, 998129667, 998327494,
  998514224, 998689867, 998854430, 999007923, 999150354, 999281731, 999402064, 999511363, 999609634, 999696889,
  999773137, 999838386, 999892647, 999935929, 999968242, 999989596, 1000000000, 999999465, 999988002, 999965619,
  999932328, 999888140, 999833064, 999767112, 999690295, 999602622, 999504106, 999394757, 999274587, 999143607,
  999001828, 998849262, 998685921, 998511816, 998326959, 998131363, 997925038, 997707999, 997480256, 997241822,
  996992710, 996732932, 996462502, 996181431, 995889734, 995587422, 995274510, 994951010, 994616936, 994272301,
  993917119, 993551404, 993175170, 992788430, 992391199, 991983490, 991565319, 991136699, 990697644, 990248171,
  989788292, 989318024, 988837381, 988346377, 987845029, 987333351, 986811359, 986279068, 985736494, 985183652,
  984620558, 984047229, 983463679, 982869926, 982265984, 981651871, 981027604, 980393197, 979748668, 979094034,
  978429312, 977754517, 977069668, 976374781, 975669874, 974954963, 974230067, 973495201, 972750385, 971995635,
  971230970, 970456407, 969671964, 968877659, 968073510, 967259536, 966435754, 965602182, 964758840, 963905746,
  963042918, 962170376, 961288137, 960396220, 959494646, 958583432, 957662597, 956732161, 955792144, 954842563,
  953883440, 952914792, 951936641, 950949004, 949951903, 948945356, 947929385, 946904007, 945869244, 944825116,
  943771642, 942708843, 941636739, 940555350, 939464697, 938364800, 937255679, 936137356, 935009851, 933873183,
  932727376, 931572448, 930408420, 929235315, 928053152, 926861953, 925661739, 924452530, 923234349, 922007215,
  920771152, 919526179, 918272318, 917009592, 915738020, 914457625, 913168428, 911870451, 910563716, 909248243,
  907924056, 906591175, 905249623, 903899422, 902540593, 901173159, 899797142, 898412566, 897019453, 895617826,
  894207708, 892789122, 891362093, 889926643, 888482796, 887030576, 885570007, 884101113, 882623918, 881138447,
  879644724, 878142774, 876632621, 875114290, 873587806, 872053194, 870510480, 868959687, 867400842, 865833970,
  864259097, 862676247, 861085447, 859486723, 857880099, 856265602, 854643258, 853013093, 851375132, 849729402,
  848075930, 846414741, 844745861, 843069317, 841385135, 839693343, 837993965, 836287029, 834572561, 832850589,
  831121137, 829384234, 827639906, 825888179, 824129080, 822362637, 820588876, 818807823, 817019506, 815223952,
  813421187, 811611238, 809794132, 807969897, 806138558, 804300143, 802454680, 800602194, 798742713, 796876264,
  795002873, 793122569, 791235377, 789341324, 787440438, 785532745, 783618273, 781697048, 779769097, 777834447,
  775893125, 773945158, 771990572, 770029395, 768061653, 766087373, 764106581, 762119305, 760125571, 758125405,
  756118835, 754105887, 752086587, 750060963, 748029040, 745990845, 743946405, 741895746, 739838894, 737775876,
  735706717, 733631445, 731550085, 729462664, 727369207, 725269742, 723164293, 721052887, 718935550, 716812307,
  714683185, 712548210, 710407406, 708260801, 706108419, 703950286, 701786427, 699616869, 697441637, 695260755,
  693074250, 690882146, 688684470, 686481245, 684272498, 682058252, 679838534, 677613369, 675382780, 673146793,
  670905432, 668658723, 666406706, 664149423, 661886913, 659619218, 657346376, 655068428, 652785412, 650497368,
  648204335, 645906350, 643603452, 641295679, 638983068, 636665657, 634343481, 632016579, 629684986, 627348738,
  625007872, 622662422, 620312424, 617957914, 615598925, 613235492, 610867649, 608495431, 606118870, 603738001,
  601352856, 598963469, 596569871, 594172096, 591770176, 589364141, 586954025, 584539858, 582121672, 579699497,
  577273365, 574843305, 572409348, 569971524, 567529862, 565084392, 562635144, 560182146, 557725427, 555265017,
  552800942, 550333232, 547861915, 545387018, 542908568, 540426594, 537941121, 535452178, 532959791, 530463986,
  527964789, 525462227, 522956326, 520447110, 517934607, 515418841, 512899836, 510377619, 507852213, 505323644,
  502791935, 500257111, 497719196, 495178213, 492634187, 490087139, 487537095, 484984076, 482428106, 479869208,
  477307403, 474742714, 472175164, 469604775, 467031567, 464455564, 461876786, 459295255, 456710992, 454124018,
  451534354, 448942020, 446347038, 443749427, 441149207, 438546400, 435941024, 433333099, 430722645, 428109682,
  425494229, 422876305, 420255928, 417633119, 415007895, 412380275, 409750277, 407117921, 404483223, 401846202,
  399206876, 396565263, 393921380, 391275244, 388626874, 385976285, 383323496, 380668523, 378011383, 375352092,
  372690668, 370027126, 367361483, 364693755, 362023958, 359352108, 356678221, 354002312, 351324397, 348644492,
  345962612, 343280732, 340598852, 337916972, 335235092, 332553212, 329871332, 327189452, 324507572, 321825692,
  319143812, 316461932, 313780052, 311098172, 308416292, 305734412, 303052532, 300370652, 297688772, 295006892,
  292325012, 289643132, 286961252, 284279372, 281597492, 278915612, 276233732, 273551852, 270869972, 268188092,
  265506212, 262824332, 260142452, 257460572, 254778692, 252096812, 249414932, 246733052, 244051171, 241369290,
  238687409, 236005528, 233323647, 230641766, 227959885, 225278004, 222596123, 219914242, 217232361, 214550480,
  211868599, 209186718, 206504837, 203822956, 201141075, 198459194, 195777313, 193095432, 190413551, 187731670,
  185049789, 182367908, 179686027, 177004146, 174322265, 171640384, 168958503, 166276622, 163594741, 160912860,
  158230979, 155549098, 152867217, 150185336, 147503455, 144821574, 142139693, 139457812, 136775931, 134094050,
  131412169, 128730288, 126048407, 123366526, 120684645, 118002764, 115320883, 112639002, 109957121, 107275240,
  104593359, 101911478, 99229597, 96547716, 93865835, 91183954, 88502073, 85820192, 83138311, 80456430,
  77774549, 75092668, 72410787, 69728906, 67047025, 64365144, 61683263, 59001382, 56319501, 53637620,
  50955739, 48273858, 45591977, 42910096, 40228215, 37546334, 34864453, 32182572, 29500691, 26818810,
  24136929, 21455048, 18773167, 16091286, 13409405, 10727524, 8045643, 5363762, 2681881, 0]

private def u130 : List Nat :=
[0, 345237890, 689756274, 1033555153, 1376634527, 1718994396, 2060634760, 2401555619, 2741756973, 3081238822,
  3420001166, 3758044005, 4095367339, 4431971168, 4767855492, 5103020311, 5437465625, 5771191434, 6104197738, 6436484536,
  6768051829, 7098899617, 7429027900, 7758436678, 8087125951, 8415095718, 8742345980, 9068876737, 9394687989, 9719779735,
  10044151976, 10367804712, 10690737942, 11012951667, 11334445887, 11655220601, 11975275810, 12294611514, 12613227712, 12931124405,
  13248301592, 13564759274, 13880497450, 14195516121, 14509815286, 14823394946, 15136255100, 15448395749, 15759816892, 16070518530,
  16380500662, 16689763289, 16998306410, 17306130026, 17613234136, 17919618741, 18225283840, 18530229434, 18834455522, 19137962105,
  19440749183, 19742816755, 20044164822, 20344793384, 20644702440, 20943891991, 21242362037, 21540112578, 21837143613, 22133455143,
  22429047168, 22723919688, 23018072703, 23311506213, 23604220218, 23896214718, 24187489713, 24478045203, 24767881189, 25056997670,
  25345394646, 25633072117, 25920030084, 26206268546, 26491787504, 26776586957, 27060666906, 27344027350, 27626668290, 27908589726,
  28189791657, 28470274084, 28750037007, 29029080426, 29307404340, 29585008750, 29861893656, 30138059058, 30413504956, 30688231350,
  30962238240, 31235525626, 31508093508, 31779941886, 32051070759, 32321480128, 32591169993, 32860140354, 33128391211, 33395922564,
  33662734413, 33928826758, 34194199598, 34458852934, 34722786766, 34986001093, 35248495916, 35510271234, 35771327048, 36031663357,
  36291280162, 36550177462, 36808355257, 37065813547, 37322552332, 37578571612, 37833871387, 38088451657, 38342312422, 38595453681,
  38847875435, 39099577683, 39350560426, 39600823663, 39850367394, 40099191619, 40347296339, 40594681552, 40841347258, 41087293458,
  41332520152, 41577027339, 41820815019, 42063883193, 42306231860, 42547861020, 42788770673, 43028960819, 43268431458, 43507182590,
  43745214214, 43982526331, 44219118941, 44454992043, 44690145638, 44924579725, 45158294305, 45391289377, 45623564942, 45855120999,
  46085957549, 46316074591, 46545472126, 46774150154, 47002108674, 47229347687, 47455867193, 47681667191, 47906747682, 48131108666,
  48354750143, 48577672114, 48799874578, 49021357535, 49242120986, 49462164931, 49681489370, 49900094303, 50117979730, 50335145652,
  50551592069, 50767318981, 50982326388, 51196614291, 51410182689, 51623031583, 51835160974, 52046570861, 52257261245, 52467232126,
  52676483504, 52885015380, 53092827753, 53299920625, 53506293995, 53711947863, 53916882230, 54121097096, 54324592462, 54527368327,
  54729424692, 54930761557, 55131378922, 55331276787, 55530455152, 55728914018, 55926653385, 56123673252, 56319973620, 56515554489,
  56710415859, 56904557730, 57097980102, 57290682975, 57482666349, 57673930223, 57864474598, 58054299474, 58243404850, 58431790726,
  58619457102, 58806403978, 58992631353, 59178139228, 59362927602, 59546996474, 59730345845, 59912975714, 60094886080, 60276076944,
  60456548304, 60636300161, 60815332514, 60993645362, 61171238705, 61348112543, 61524266875, 61699701700, 61874417018, 62048412828,
  62221689130, 62394245923, 62566083207, 62737200981, 62907599245, 63077277998, 63246237239, 63414476968, 63581997185, 63748797889,
  63914879079, 64080240755, 64244882916, 64408805562, 64572008693, 64734492308, 64896256406, 65057300988, 65217626052, 65377231599,
  65536117628, 65694284139, 65851731132, 66008458607, 66164466563, 66319755000, 66474323918, 66628173318, 66781303199, 66933713561,
  67085404404, 67236375729, 67386627536, 67536159825, 67684972596, 67833065850, 67980439587, 68127093807, 68273028511, 68418243700,
  68562739374, 68706515534, 68849572181, 68991909316, 69133526939, 69274425051, 69414603654, 69554062748, 69692802334, 69830822414,
  69968122989, 70104704060, 70240565628, 70375707695, 70510130262, 70643833330, 70776816901, 70909080976, 71040625557, 71171450645,
  71301556242, 71430942349, 71559608968, 71687556101, 71814783749, 71941291913, 72067080595, 72192149797, 72316499520, 72440129765,
  72563040534, 72685231828, 72806703648, 72927455995, 73047488871, 73166802276, 73285396211, 73403270676, 73520425673, 73636861201,
  73752577261, 73867573853, 73981850976, 74095408631, 74208246817, 74320365533, 74431764779, 74542444553, 74652404855, 74761645683,
  74870167036, 74977968912, 75085051310, 75191414227, 75297057662, 75401981613, 75506186077, 75609671051, 75712436533, 75814482521,
  75915809012, 76016416002, 76116303489, 76215471470, 76313919942, 76411648902, 76508658346, 76604948271, 76700518674, 76795369552,
  76889500901, 76982912719, 77075605001, 77167577745, 77258830947, 77349364604, 77439178714, 77528273273, 77616648278, 77704303726,
  77791239614, 77877455940, 77962952701, 78047729895, 78131787519, 78215125571, 78297744050, 78379642953, 78460822279, 78541282027,
  78621022195, 78700042782, 78778343788, 78855925212, 78932787053, 79008929312, 79084351989, 79159055084, 79233038597, 79306302530,
  79378846884, 79450671660, 79521776860, 79592162486, 79661828540, 79730775025, 79799001943, 79866509298, 79933297093, 79999365332,
  80064714019, 80129343158, 80193252753, 80256442809, 80318913331, 80380664325, 80441695796, 80502007750, 80561600193, 80620473131,
  80678626571, 80736060519, 80792774982, 80848769968, 80904045484, 80958601537, 81012438134, 81065555284, 81117952994, 81169631272,
  81220590126, 81270829565, 81320349596, 81369150227, 81417231467, 81464593323, 81511235804, 81557158917, 81602362670, 81646847071,
  81690612127, 81733657845, 81775984232, 81817591295, 81858479039, 81898647471, 81938096596, 81976826419, 82014836944, 82052128176,
  82088700117, 82124552770, 82159686136, 82194100216, 82227795010, 82260770517, 82293026735, 82324563661, 82355381291, 82385479618,
  82414858636, 82443518336, 82471458707, 82498679738, 82525181414, 82550963721, 82576026643, 82600370162, 82623994259, 82646898914,
  82669084108, 82690549820, 82711296028, 82731322710, 82750629844, 82769217408, 82787085379, 82804233735, 82820662453, 82836371511,
  82851360888, 82865630562, 82879180511, 82892010715, 82904121154, 82915511809, 82926182661, 82936133692, 82945364886, 82953876226,
  82961667698, 82968739287, 82975090980, 82980722766, 82985634633, 82989826573, 82993298577, 82996050638, 82998082750, 82999394909,
  82999987111, 82999859355, 82999011641, 82997443970, 82995156344, 82992148768, 82988421247, 82983973788, 82978806400, 82972919093,
  82966311879, 82958984771, 82950937783, 82942170932, 82932684235, 82922477712, 82911551383, 82899905269, 82887539394, 82874453783,
  82860648461, 82846123456, 82830878796, 82814914510, 82798230629, 82780827184, 82762704208, 82743861735, 82724299799, 82704018435,
  82683017679, 82661297569, 82638858141, 82615699434, 82591821487, 82567224338, 82541908027, 82515872593, 82489118077, 82461644518,
  82433451956, 82404540431, 82374909983, 82344560651, 82313492473, 82281705489, 82249199736, 82215975251, 82182032070, 82147370229,
  82111989761, 82075890700, 82039073077, 82001536922, 81963282264, 81924309129, 81884617541, 81844207523, 81803079095, 81761232275,
  81718667078, 81675383516, 81631381598, 81586661330, 81541222715, 81495065752, 81448190436, 81400596757, 81352284703, 81303254256,
  81253505393, 81203038086, 81151852303, 81099948004, 81047325145, 80993983674, 80939923534, 80885144660, 80829646980, 80773430414,
  80716494873, 80658840261, 80600466471, 80541373388, 80481560885, 80421028824, 80359777057, 80297805423, 80235113747, 80171701840,
  80107569498, 80042716501, 79977142611, 79910847607, 79843831287, 79776093467, 79707633978, 79638452668, 79568549400, 79497924059,
  79426576539, 79354506749, 79281714613, 79208200068, 79133963067, 79059003574, 78983321566, 78906917034, 78829789980, 78751940418,
  78673368372, 78594073879, 78514056985, 78433317747, 78351856232, 78269672515, 78186766681, 78103138824, 78018789046, 77933717457,
  77847924175, 77761409324, 77674173036, 77586215449, 77497536708, 77408136963, 77318016371, 77227175092, 77135613292, 77043331141,
  76950328813, 76856606486, 76762164342, 76667002571, 76571121374, 76474520955, 76377201518, 76279163270, 76180406415, 76080931161,
  75980737713, 75879826276, 75778197060, 75675850273, 75572786121, 75469004808, 75364506534, 75259291497, 75153359891, 75046711908,
  74939347735, 74831267556, 74722471548, 74612959885, 74502732734, 74391790258, 74280132614, 74167759951, 74054672415, 73940870145,
  73826353272, 73711121919, 73595176199, 73478516217, 73361142067, 73243053835, 73124251595, 73004735410, 72884505331, 72763561398,
  72641903639, 72519532068, 72396446686, 72272647481, 72148134427, 72022907482, 71896966587, 71770311669, 71642942636, 71514859379,
  71386061771, 71256549666, 71126322898, 70995381282, 70863724610, 70731352653, 70598265159, 70464461853, 70329942435, 70194706579,
  70058753933, 69922084118, 69784696725, 69646591317, 69507767425, 69368224550, 69227962157, 69086979677, 68945276504, 68802851993,
  68659705460, 68515836177, 68371243374, 68225926233, 68079883889, 67933115426, 67785619872, 67637396198, 67488443316, 67338760072,
  67188345243, 67037197533, 66885315568, 66732697889, 66579342944, 66425249083, 66270414544, 66114837446, 65958515771, 65801447351,
  65643629841, 65485060686, 65325742009, 65165675979, 65004864643, 64843309887, 64681013644, 64517977810, 64354204964, 64189696325,
  64024453719, 63858478935, 63691773725, 63524339804, 63356178849, 63187292500, 63017682360, 62847349949, 62676296795, 62504524388,
  62332034180, 62158827586, 61984905983, 61810270662, 61634922923, 61458864030, 61282095206, 61104617637, 60926432420, 60747540663,
  60567943435, 60387641766, 60206636646, 60024929026, 59842519817, 59659409888, 59475600017, 59291090993, 59105883564, 58919978439,
  58733376283, 58546077719, 58358084005, 58169396914, 57980016810, 57789944130, 57599179149, 57407722100, 57215573288, 57022732854,
  56829200893, 56634978185, 56440064726, 56244460464, 56048165300, 55851179084, 55653501619, 55455132658, 55256072033, 55056319394,
  54855874338, 54654736408, 54452905232, 54250380245, 54047160824, 53843246434, 53638636338, 53433330182, 53227327254, 53020626631,
  52813227328, 52605128295, 52396328417, 52186826675, 51976621819, 51765712528, 51554097412, 51341775008, 51128743950, 50915002622,
  50700549328, 50485382293, 50269499921, 50052900405, 49835581450, 49617541088, 49398777165, 49179287257, 48959069158, 48738120215,
  48516438069, 48294019807, 48070862701, 47846963822, 47622320104, 47396928383, 47170785331, 46943887451, 46716231127, 46487812589,
  46258627907, 46028672999, 45797943567, 45566435313, 45334143549, 45101063376, 44867189675, 44632517092, 44397040020, 44160752590,
  43923648642, 43685721714, 43446965015, 43207371487, 42966933574, 42725643301, 42483492241, 42240471465, 41996571492, 41751782234,
  41506092923, 41259492061, 41011967230, 40763505023, 40514090891, 40263708936, 40012341672, 39759969658, 39506571050, 39252120937,
  38996589623, 38740582660, 38484107971, 38227152177, 37969696294, 37711748263, 37453305203, 37194457810, 36935031783, 36675107409,
  36414681675, 36153751529, 35892313876, 35630365577, 35367903451, 35104924271, 34841418862, 34577389812, 34312833753, 34047747267,
  33782126887, 33515969094, 33249264125, 32982014553, 32714216697, 32445866831, 32176961147, 31907489322, 31637453917, 31366850967,
  31095676416, 30823926156, 30551596012, 30278681740, 30005179025, 29731076552, 29456376794, 29181075213, 28905167190, 28628648026,
  28351512938, 28073844833, 27795712089, 27516933368, 27237518282, 26957446552, 26676712678, 26395326447, 26113266771, 25830527856,
  25547198819, 25263178468, 24978460622, 24693039005, 24406907180, 24120058590, 23832486559, 23544201384, 23255178902, 22965411992,
  22674893338, 22383633495, 22091606783, 21798805411, 21505240088, 21210883876, 20915785968, 20619899505, 20323196231, 20025667141,
  19727302957, 19428094183, 19128051929, 18827145284, 18525363967, 18222697436, 17919134812, 17614687405, 17309321202, 17003024347,
  16695784651, 16387623855, 16078512810, 15768386133, 15457284373, 15145181056, 14832039068, 14517884268, 14202656496, 13886391176,
  13569013913, 13250545908, 12930958369, 12610230473, 12288346311, 11965281609, 11641010889, 11315515255, 10988771072, 10660753840,
  10331439835, 10000796746, 9668820537, 9335455877, 9000670937, 8664432159, 8326703809, 7987447692, 7646624028, 7304189263,
  6960097970, 6614300812, 6266756341, 5917392695, 5566148074, 5212955450, 4857741302, 4500424940, 4140917938, 3779121735,
  3414930771, 3048213951, 2678830311, 2306617747, 1931386674, 1552914572, 1170929779, 785100518, 395006322, 0]

private def c170_m0 : List Nat :=
[0, 294033571, 587461373, 880283337, 1172499392, 1464109468, 1755113496, 2045511406, 2335303129, 2624488595,
  2913067736, 3201040483, 3488406767, 3775166520, 4061319674, 4346866160, 4631805911, 4916138859, 5199864937, 5482984077,
  5765496212, 6047401275, 6328699200, 6609389920, 6889473369, 7168949480, 7447818188, 7726079427, 8003733132, 8280779237,
  8557217677, 8833048387, 9108271303, 9382886360, 9656893494, 9930292640, 10203083735, 10475266716, 10746841518, 11017808079,
  11288166336, 11557916226, 11827057686, 12095590654, 12363515068, 12630830866, 12897537987, 13163636369, 13429125950, 13694006670,
  13958278468, 14221941284, 14484995057, 14747439727, 15009275235, 15270501520, 15531118524, 15791126187, 16050524451, 16309313257,
  16567492546, 16825062260, 17082022341, 17338372732, 17594113375, 17849244213, 18103765189, 18357676247, 18610977329, 18863668380,
  19115749344, 19367220165, 19618080787, 19868331155, 20117971214, 20367000910, 20615420188, 20863228994, 21110427273, 21357014972,
  21602992038, 21848358417, 22093114056, 22337258902, 22580792903, 22823716006, 23066028160, 23307729313, 23548819413, 23789298409,
  24029166249, 24268422883, 24507068261, 24745102332, 24982525046, 25219336353, 25455536203, 25691124547, 25926101336, 26160466521,
  26394220053, 26627361884, 26859891965, 27091810248, 27323116686, 27553811230, 27783893834, 28013364450, 28242223031, 28470469531,
  28698103902, 28925126099, 29151536075, 29377333784, 29602519180, 29827092218, 30051052852, 30274401037, 30497136727, 30719259878,
  30940770444, 31161668381, 31381953644, 31601626189, 31820685972, 32039132949, 32256967075, 32474188307, 32690796601, 32906791914,
  33122174202, 33336943422, 33551099531, 33764642486, 33977572245, 34189888765, 34401592003, 34612681917, 34823158465, 35033021605,
  35242271295, 35450907494, 35658930160, 35866339252, 36073134728, 36279316548, 36484884671, 36689839056, 36894179663, 37097906452,
  37301019382, 37503518414, 37705403508, 37906674625, 38107331726, 38307374771, 38506803722, 38705618540, 38903819187, 39101405624,
  39298377814, 39494735719, 39690479302, 39885608525, 40080123352, 40274023746, 40467309670, 40659981089, 40852037966, 41043480266,
  41234307953, 41424520992, 41614119349, 41803102989, 41991471877, 42179225980, 42366365264, 42552889696, 42738799242, 42924093870,
  43108773548, 43292838243, 43476287924, 43659122559, 43841342117, 44022946567, 44203935878, 44384310021, 44564068965, 44743212682,
  44921741142, 45099654316, 45276952176, 45453634694, 45629701842, 45805153592, 45979989918, 46154210793, 46327816191, 46500806086,
  46673180452, 46844939264, 47016082498, 47186610129, 47356522133, 47525818486, 47694499165, 47862564147, 48030013410, 48196846932,
  48363064690, 48528666664, 48693652832, 48858023174, 49021777669, 49184916298, 49347439041, 49509345880, 49670636795, 49831311768,
  49991370781, 50150813817, 50309640858, 50467851887, 50625446888, 50782425845, 50938788742, 51094535563, 51249666294, 51404180920,
  51558079426, 51711361798, 51864028023, 52016078087, 52167511977, 52318329680, 52468531183, 52618116475, 52767085544, 52915438378,
  53063174966, 53210295296, 53356799358, 53502687142, 53647958637, 53792613833, 53936652720, 54080075289, 54222881530, 54365071434,
  54506644992, 54647602195, 54787943034, 54927667500, 55066775586, 55205267283, 55343142582, 55480401476, 55617043956, 55753070014,
  55888479642, 56023272832, 56157449577, 56291009868, 56423953697, 56556281055, 56687991935, 56819086328, 56949564226, 57079425620,
  57208670501, 57337298860, 57465310687, 57592705974, 57719484710, 57845646885, 57971192488, 58096121508, 58220433934, 58344129754,
  58467208955, 58589671525, 58711517449, 58832746714, 58953359304, 59073355204, 59192734398, 59311496869, 59429642601, 59547171577,
  59664083779, 59780379190, 59896057792, 60011119567, 60125564498, 60239392566, 60352603754, 60465198044, 60577175418, 60688535859,
  60799279349, 60909405871, 61018915409, 61127807946, 61236083465, 61343741951, 61450783389, 61557207763, 61663015059, 61768205262,
  61872778360, 61976734339, 62080073186, 62182794890, 62284899440, 62386386825, 62487257036, 62587510063, 62687145898, 62786164533,
  62884565961, 62982350175, 63079517171, 63176066943, 63271999488, 63367314803, 63462012886, 63556093735, 63649557350, 63742403731,
  63834632880, 63926244799, 64017239491, 64107616960, 64197377210, 64286520248, 64375046081, 64462954716, 64550246162, 64636920429,
  64722977527, 64808417467, 64893240262, 64977445925, 65061034471, 65144005914, 65226360271, 65308097559, 65389217796, 65469721000,
  65549607191, 65628876391, 65707528620, 65785563901, 65862982257, 65939783713, 66015968293, 66091536024, 66166486932, 66240821044,
  66314538389, 66387638996, 66460122895, 66531990116, 66603240690, 66673874650, 66743892029, 66813292860, 66882077177, 66950245015,
  67017796410, 67084731398, 67151050016, 67216752301, 67281838292, 67346308026, 67410161543, 67473398882, 67536020083, 67598025186,
  67659414231, 67720187260, 67780344314, 67839885434, 67898810662, 67957120040, 68014813610, 68071891415, 68128353496, 68184199896,
  68239430656, 68294045820, 68348045429, 68401429525, 68454198149, 68506351344, 68557889150, 68608811609, 68659118760, 68708810644,
  68757887301, 68806348769, 68854195087, 68901426292, 68948042421, 68994043510, 69039429595, 69084200710, 69128356888, 69171898162,
  69214824563, 69257136120, 69298832863, 69339914818, 69380382012, 69420234469, 69459472211, 69498095260, 69536103635, 69573497354,
  69610276432, 69646440882, 69681990716, 69716925943, 69751246569, 69784952599, 69818044034, 69850520874, 69882383114, 69913630747,
  69944263764, 69974282151, 70003685892, 70032474967, 70060649352, 70088209020, 70115153939, 70141484073, 70167199381, 70192299820,
  70216785339, 70240655884, 70263911394, 70286551804, 70308577043, 70329987033, 70350781690, 70370960923, 70390524634, 70409472717,
  70427805058, 70445521534, 70462622012, 70479106369, 70494974491, 70510226276, 70524861633, 70538880481, 70552282746, 70565068363,
  70577237275, 70588789432, 70599724794, 70610043328, 70619745007, 70628829813, 70637297734, 70645148767, 70652382913, 70659000183,
  70665000592, 70670384162, 70675150921, 70679300905, 70682834154, 70685750713, 70688050636, 70689733979, 70690800808, 70691251191,
  70691085203, 70690302923, 70688904435, 70686889828, 70684259195, 70681012633, 70677150245, 70672672135, 70667578414, 70661869195,
  70655544595, 70648604735, 70641049738, 70632879733, 70624094850, 70614695224, 70604680991, 70594052290, 70582809263, 70570952057,
  70558480819, 70545395698, 70531696845, 70517384413, 70502458557, 70486919434, 70470767202, 70454002021, 70436624052, 70418633457,
  70400030399, 70380815041, 70360987549, 70340548088, 70319496824, 70297833923, 70275559551, 70252673875, 70229177061, 70205069275,
  70180350683, 70155021449, 70129081739, 70102531716, 70075371543, 70047601382, 70019221394, 69990231738, 69960632571, 69930424050,
  69899606329, 69868179561, 69836143896, 69803499486, 69770246485, 69736385044, 69701915312, 69666837434, 69631151552, 69594857804,
  69557956325, 69520447245, 69482330693, 69443606794, 69404275669, 69364337434, 69323792199, 69282640069, 69240881145, 69198515523,
  69155543292, 69111964536, 69067779333, 69022987755, 68977589868, 68931585732, 68884975399, 68837758915, 68789936322, 68741507653,
  68692472934, 68642832184, 68592585412, 68541732621, 68490273804, 68438208947, 68385538025, 68332261004, 68278377841, 68223888484,
  68168792870, 68113090926, 68056782568, 67999867702, 67942346223, 67884218013, 67825482944, 67766140874, 67706191648, 67645635100,
  67584471048, 67522699299, 67460319643, 67397331858, 67333735704, 67269530928, 67204717259, 67139294411, 67073262080, 67006619944,
  66939367662, 66871504875, 66803031205, 66733946252, 66664249596, 66593940796, 66523019387, 66451484881, 66379336765, 66306574501,
  66233197523, 66159205239, 66084597025, 66009372229, 65933530167, 65857070120, 65779991335, 65702293022, 65623974350, 65545034448,
  65465472400, 65385287243, 65304477963, 65223043494, 65140982710, 65058294422, 64974977373, 64891030229, 64806451572, 64721239888,
  64635393556, 64548910822, 64461793148, 64374041977, 64285659097, 64196646445, 64107005390, 64016737284, 63925843434, 63834325155,
  63742183742, 63649420471, 63556036601, 63462033345, 63367411924, 63272173541, 63176319378, 63079850601, 62982768329, 62885073635,
  62786767628, 62687851453, 62588326126, 62488192617, 62387451987, 62286105251, 62184153433, 62081597679, 61978438916, 61874678025,
  61770315896, 61665353458, 61559791562, 61453631041, 61346872707, 61239517353, 61131565753, 61023018691, 60913876932, 60804141190,
  60693812160, 60582890548, 60471377040, 60359272364, 60246577166, 60133291975, 60019417366, 59904953891, 59789902634, 59674263646,
  59558037452, 59441224554, 59323825434, 59205840553, 59087270350, 58968115244, 58848375632, 58728051855, 58607144266, 58485653197,
  58363578958, 58240921837, 58117682099, 57993859949, 57869455608, 57744469273, 57618901118, 57492751294, 57366019889, 57238707007,
  57110812727, 56982337104, 56853280169, 56723641928, 56593422361, 56462621424, 56331239006, 56199275012, 56066729320, 55933601781,
  55799892220, 55665600435, 55530726713, 55395271741, 55259235135, 55122616570, 54985415604, 54847631765, 54709264641, 54570313699,
  54430778374, 54290658629, 54149953833, 54008663320, 53866786393, 53724322321, 53581270337, 53437629641, 53293399497, 53148579033,
  53003167338, 52857163464, 52710566531, 52563375513, 52415589344, 52267207028, 52118227415, 51968649651, 51818472613, 51667695016,
  51516315532, 51364332784, 51211745349, 51058551877, 50904750843, 50750340671, 50595319733, 50439686346, 50283438904, 50126575608,
  49969094602, 49810993969, 49652271930, 49492926545, 49332955501, 49172356738, 49011128051, 48849267029, 48686771429, 48523638666,
  48359866378, 48195451780, 48030392228, 47864684924, 47698326963, 47531315364, 47363647020, 47195318693, 47026327052, 46856668646,
  46686339901, 46515337124, 46343656452, 46171294023, 45998245670, 45824507063, 45650073701, 45474940898, 45299103770, 45122557228,
  44945295956, 44767314402, 44588606754, 44409166992, 44228988706, 44048065160, 43866389262, 43683953528, 43500750042, 43316770414,
  43132005720, 42946446466, 42760082440, 42572902657, 42384895239, 42196047256, 42006344537, 41815771384, 41624310219, 41431941051,
  41238639820, 41044950788, 40850872215, 40656463940, 40461753209, 40266645601, 40071139313, 39875228256, 39678914855, 39482197251,
  39285073564, 39087541893, 38889595931, 38691238129, 38492466526, 38293279141, 38093673972, 37893644473, 37693184015, 37492299640,
  37290998475, 37089259909, 36887077083, 36684466544, 36481421401, 36277944193, 36074056609, 35869722874, 35664935844, 35459698011,
  35254016802, 35047880012, 34841285211, 34634229931, 34426711694, 34218727980, 34010281344, 33801369236, 33591983903, 33382122689,
  33171788182, 32960977694, 32749699144, 32537939151, 32325678727, 32112925812, 31899677521, 31686024548, 31471792589, 31257061927,
  31041829547, 30826092394, 30609847369, 30393091331, 30175821095, 29958033432, 29739719164, 29520880874, 29301515191, 29081618694,
  28861187913, 28640219324, 28418703162, 28196641995, 27974032138, 27750869862, 27527151354, 27302866289, 27078017222, 26852600184,
  26626611116, 26400045905, 26172900371, 25945170266, 25716851270, 25487932064, 25258415116, 25028295883, 24797569741, 24566231985,
  24334277828, 24101790171, 23868837387, 23635238132, 23401002012, 23166108742, 22930552817, 22694344017, 22457461248, 22219898709,
  21981745512, 21742900456, 21503357354, 21263109923, 21022151718, 20780476176, 20538076612, 20294963315, 20051112115, 19806515882,
  19561167291, 19315076887, 19068218982, 18820585776, 18572187968, 18322998610, 18073066884, 17822345921, 17570807454, 17318442467,
  17065241670, 16811195554, 16556315217, 16300569735, 16043948813, 15786441896, 15528038090, 15268748691, 15008539669, 14747399152,
  14485314934, 14222308740, 13958351402, 13693377517, 13427427615, 13160475201, 12892483139, 12623477266, 12353397398, 12082278934,
  11810047452, 11536724126, 11262280135, 10986694626, 10709951657, 10432026920, 10152894901, 9872536666, 9590928539, 9308045977,
  9023865209, 8738353876, 8451507887, 8163271856, 7873613892, 7582500371, 7289895487, 6995760968, 6700056949, 6402739782,
  6103763938, 5803079967, 5500646296, 5196390921, 4890251886, 4582161983, 4272047486, 3959827469, 3645413231, 3328705886,
  3009599482, 2687962447, 2363653220, 2036508930, 1706338968, 1372919382, 1035976362, 695174548, 350086312, 0]

private def c170_out : List Nat :=
[0, 289558468, 578516714, 866874709, 1154632426, 1441789837, 1728346915, 2014303632, 2299659961, 2584415874,
  2868571345, 3152126346, 3435080850, 3717434830, 3999188259, 4280341111, 4560893358, 4840844974, 5120195932, 5398946206,
  5677095769, 5954644594, 6231592656, 6507939927, 6783686382, 7058831995, 7333376740, 7607320590, 7880663520, 8153405504,
  8425546516, 8697086531, 8968025523, 9238363467, 9508100337, 9777236108, 10045770755, 10313704252, 10581036575, 10847767699,
  11113897599, 11379426250, 11644353628, 11908679708, 12172404466, 12435527877, 12698049917, 12959970562, 13221289788, 13482007571,
  13742123887, 14001638712, 14260552023, 14518863796, 14776574008, 15033682636, 15290189656, 15546095045, 15801398781, 16056100840,
  16310201199, 16563699836, 16816596729, 17068891854, 17320585190, 17571676714, 17822166404, 18072054239, 18321340196, 18570024254,
  18818106391, 19065586585, 19312464815, 19558741059, 19804415297, 20049487507, 20293957669, 20537825761, 20781091763, 21023755654,
  21265817414, 21507277022, 21748134458, 21988389702, 22228042733, 22467093532, 22705542079, 22943388354, 23180632338, 23417274011,
  23653313353, 23888750346, 24123584970, 24357817206, 24591447035, 24824474438, 25056899396, 25288721891, 25519941903, 25750559415,
  25980574408, 26209986864, 26438796764, 26667004090, 26894608824, 27121610948, 27348010444, 27573807295, 27799001482, 28023592988,
  28247581795, 28470967885, 28693751241, 28915931845, 29137509680, 29358484728, 29578856972, 29798626394, 30017792977, 30236356704,
  30454317557, 30671675519, 30888430573, 31104582701, 31320131886, 31535078111, 31749421358, 31963161611, 32176298852, 32388833063,
  32600764228, 32812092329, 33022817349, 33232939271, 33442458078, 33651373752, 33859686277, 34067395635, 34274501809, 34481004782,
  34686904537, 34892201056, 35096894323, 35300984321, 35504471032, 35707354440, 35909634528, 36111311279, 36312384676, 36512854702,
  36712721340, 36911984574, 37110644387, 37308700763, 37506153685, 37703003136, 37899249101, 38094891562, 38289930504, 38484365911,
  38678197766, 38871426053, 39064050757, 39256071862, 39447489352, 39638303211, 39828513424, 40018119976, 40207122851, 40395522035,
  40583317512, 40770509267, 40957097286, 41143081554, 41328462057, 41513238780, 41697411709, 41880980830, 42063946129, 42246307593,
  42428065208, 42609218961, 42789768838, 42969714827, 43149056915, 43327795089, 43505929336, 43683459645, 43860386003, 44036708398,
  44212426819, 44387541254, 44562051692, 44735958122, 44909260533, 45081958914, 45254053255, 45425543546, 45596429776, 45766711936,
  45936390016, 46105464007, 46273933900, 46441799686, 46609061356, 46775718902, 46941772316, 47107221590, 47272066716, 47436307686,
  47599944493, 47762977130, 47925405591, 48087229868, 48248449956, 48409065848, 48569077539, 48728485023, 48887288294, 49045487347,
  49203082178, 49360072781, 49516459153, 49672241288, 49827419183, 49981992834, 50135962237, 50289327389, 50442088287, 50594244927,
  50745797307, 50896745424, 51047089276, 51196828860, 51345964174, 51494495216, 51642421985, 51789744479, 51936462696, 52082576635,
  52228086295, 52372991674, 52517292772, 52660989588, 52804082121, 52946570371, 53088454337, 53229734018, 53370409414, 53510480524,
  53649947349, 53788809887, 53927068139, 54064722104, 54201771782, 54338217172, 54474058274, 54609295087, 54743927611, 54877955846,
  55011379790, 55144199443, 55276414803, 55408025869, 55539032640, 55669435114, 55799233290, 55928427165, 56057016737, 56185002003,
  56312382961, 56439159607, 56565331937, 56690899947, 56815863632, 56940222988, 57063978009, 57187128689, 57309675021, 57431616997,
  57552954610, 57673687851, 57793816711, 57913341180, 58032261246, 58150576898, 58268288123, 58385394909, 58501897242, 58617795109,
  58733088495, 58847777386, 58961861767, 59075341623, 59188216938, 59300487698, 59412153886, 59523215487, 59633672486, 59743524866,
  59852772613, 59961415710, 60069454143, 60176887896, 60283716954, 60389941302, 60495560926, 60600575811, 60704985944, 60808791311,
  60911991898, 61014587693, 61116578684, 61217964858, 61318746204, 61418922711, 61518494369, 61617461168, 61715823099, 61813580153,
  61910732322, 62007279598, 62103221975, 62198559446, 62293292006, 62387419650, 62480942375, 62573860176, 62666173051, 62757880998,
  62848984016, 62939482104, 63029375263, 63118663494, 63207346799, 63295425180, 63382898641, 63469767186, 63556030820, 63641689548,
  63726743378, 63811192317, 63895036373, 63978275555, 64060909873, 64142939337, 64224363959, 64305183751, 64385398726, 64465008898,
  64544014281, 64622414890, 64700210742, 64777401853, 64853988241, 64929969924, 65005346921, 65080119251, 65154286935, 65227849994,
  65300808450, 65373162325, 65444911642, 65516056425, 65586596698, 65656532486, 65725863814, 65794590708, 65862713195, 65930231303,
  65997145058, 66063454490, 66129159626, 66194260496, 66258757130, 66322649558, 66385937810, 66448621916, 66510701908, 66572177817,
  66633049674, 66693317512, 66752981362, 66812041256, 66870497227, 66928349306, 66985597526, 67042241919, 67098282518, 67153719354,
  67208552460, 67262781867, 67316407607, 67369429712, 67421848212, 67473663138, 67524874521, 67575482390, 67625486775, 67674887704,
  67723685206, 67771879308, 67819470037, 67866457419, 67912841479, 67958622242, 68003799730, 68048373966, 68092344972, 68135712767,
  68178477370, 68220638799, 68262197069, 68303152196, 68343504192, 68383253069, 68422398837, 68460941504, 68498881075, 68536217556,
  68572950948, 68609081252, 68644608465, 68679532582, 68713853597, 68747571500, 68780686279, 68813197919, 68845106402, 68876411706,
  68907113808, 68937212680, 68966708292, 68995600608, 69023889591, 69051575198, 69078657383, 69105136095, 69131011279, 69156282876,
  69180950820, 69205015042, 69228475467, 69251332013, 69273584594, 69295233117, 69316277482, 69336717583, 69356553306, 69375784529,
  69394411122, 69412432947, 69429849855, 69446661706, 69462868370, 69478469729, 69493465674, 69507856108, 69521640939, 69534820086,
  69547393474, 69559361036, 69570722713, 69581478454, 69591628215, 69601171959, 69610109656, 69618441283, 69626166825, 69633286271,
  69639799618, 69645706869, 69651008034, 69655703127, 69659792170, 69663275188, 69666152214, 69668423285, 69670088446, 69671147746,
  69671601238, 69671448981, 69670691039, 69669327479, 69667358374, 69664783800, 69661603837, 69657818570, 69653428087, 69648432480,
  69642831845, 69636626281, 69629815889, 69622400776, 69614381050, 69605756824, 69596528211, 69586695329, 69576258297, 69565217240,
  69553572281, 69541323547, 69528471167, 69515015271, 69500955990, 69486293459, 69471027813, 69455159188, 69438687722, 69421613554,
  69403936823, 69385657671, 69366776238, 69347292666, 69327207098, 69306519675, 69285230541, 69263339838, 69240847708, 69217754294,
  69194059737, 69169764178, 69144867758, 69119370616, 69093272892, 69066574723, 69039276245, 69011377593, 68982878901, 68953780300,
  68924081921, 68893783891, 68862886336, 68831389384, 68799293163, 68766597801, 68733303422, 68699410146, 68664918090, 68629827368,
  68594138089, 68557850359, 68520964282, 68483479959, 68445397485, 68406716951, 68367438443, 68327562041, 68287087821, 68246015853,
  68204346202, 68162078927, 68119214080, 68075751709, 68031691855, 67987034552, 67941779827, 67895927702, 67849478193, 67802431308,
  67754787048, 67706545407, 67657706370, 67608269913, 67558236005, 67507604606, 67456375666, 67404549127, 67352124920, 67299102968,
  67245483183, 67191265466, 67136449709, 67081035792, 67025023586, 66968412947, 66911203722, 66853395744, 66794988834, 66735982799,
  66676377434, 66616172519, 66555367821, 66493963091, 66431958065, 66369352465, 66306145995, 66242338344, 66177929182, 66112918163,
  66047304922, 65981089074, 65914270216, 65846847924, 65778821753, 65710191236, 65640955885, 65571115186, 65500668602, 65429615569,
  65357955498, 65285687770, 65212811739, 65139326727, 65065232025, 64990526891, 64915210546, 64839282176, 64762740926, 64685585899,
  64607816156, 64529430709, 64450428520, 64370808498, 64290569494, 64209710294, 64128229616, 64046126102, 63963398310, 63880044703,
  63796063634, 63711453326, 63626215199, 63540350654, 63453861437, 63366749443, 63279016001, 63190662422, 63101689972, 63012099925,
  62921893537, 62831072044, 62739636664, 62647588572, 62554928949, 62461658958, 62367779744, 62273292433, 62178198106, 62082497799,
  61986192582, 61889283563, 61791771720, 61693657985, 61594943384, 61495628894, 61395715503, 61295204319, 61194096235, 61092392095,
  60990092754, 60887199104, 60783711962, 60679632125, 60574960370, 60469697457, 60363844124, 60257401121, 60150369179, 60042748979,
  59934541182, 59825746460, 59716365465, 59606398893, 59495847357, 59384711354, 59272991425, 59160688090, 59047802402, 58934334379,
  58820284514, 58705653278, 58590441122, 58474648476, 58358275748, 58241323325, 58123791574, 58005680805, 57886991342, 57767723486,
  57647877517, 57527453693, 57406452250, 57284873364, 57162717227, 57039984006, 56916673846, 56792786869, 56668323136, 56543282721,
  56417665676, 56291472027, 56164701778, 56037354906, 55909431365, 55780931083, 55651853922, 55522199759, 55391968446, 55261159807,
  55129773641, 54997809719, 54865268301, 54732150048, 54598454551, 54464181459, 54329330304, 54193900588, 54057891875, 53921303605,
  53784135189, 53646386566, 53508057078, 53369146036, 53229652718, 53089576368, 52948916197, 52807671379, 52665841155, 52523424628,
  52380420864, 52236828892, 52092647809, 51947876565, 51802514071, 51656559307, 51510011101, 51362868577, 51215130589, 51066795830,
  50917862949, 50768330548, 50618197181, 50467461476, 50316121886, 50164176815, 50011624612, 49858463573, 49704692070, 49550308284,
  49395310338, 49239696293, 49083464350, 48926612549, 48769138556, 48611040290, 48452315526, 48292961833, 48132976948, 47972358266,
  47811103405, 47649209561, 47486674070, 47323494114, 47159666769, 46995189035, 46830057786, 46664269765, 46497821622, 46330709888,
  46162930969, 45994481154, 45825356562, 45655553312, 45485067219, 45313893935, 45142028941, 44969467533, 44796204809, 44622235662,
  44447554759, 44272156530, 44096035146, 43919184569, 43741598373, 43563269804, 43384191754, 43204356721, 43023756774, 42842383504,
  42660227972, 42477280667, 42293531360, 42108969051, 41923581844, 41737356795, 41550279716, 41362334893, 41173504731, 40983769225,
  40793104299, 40602051572, 40410609304, 40218837334, 40026762908, 39834291605, 39641421622, 39448146870, 39254469774, 39060388475,
  38865901093, 38671005727, 38475696070, 38279974573, 38083839275, 37887288195, 37690319331, 37492926137, 37295101984, 37096853914,
  36898189054, 36699086793, 36499540272, 36299566038, 36099157200, 35898316297, 35697065018, 35495367588, 35293216863, 35090615335,
  34887570431, 34684069946, 34480111450, 34275692475, 34070810543, 33865463134, 33659652803, 33453377000, 33246627972, 33039403063,
  32831704861, 32623530677, 32414888432, 32205764744, 31996140625, 31786024014, 31575412028, 31364395360, 31152799706, 30940705349,
  30728109274, 30515008426, 30301399706, 30087279973, 29872646042, 29657494684, 29441816720, 29225614735, 29008885357, 28791625165,
  28573830689, 28355498405, 28136618547, 27917193685, 27697220133, 27476694162, 27255611959, 27033963199, 26811750437, 26588969704,
  26365616940, 26141688033, 25917178804, 25692085004, 25466402313, 25240119412, 25013238769, 24785755841, 24557666004, 24328964553,
  24099646701, 23869795349, 23639478870, 23408515920, 23176916105, 22944659140, 22711739519, 22478167024, 22243920559, 22008994325,
  21773477432, 21537268681, 21300361884, 21062750758, 20824428858, 20585389621, 20345626362, 20105149370, 19863934475, 19621974546,
  19379262259, 19135808160, 18891586560, 18646589659, 18400828156, 18154275103, 17906979682, 17658895024, 17409992862, 17160264179,
  16909699687, 16658289876, 16406045844, 16152936667, 15898952050, 15644081438, 15388313937, 15131660843, 14874088126, 14615583914,
  14356136001, 14095766112, 13834445078, 13572107498, 13308793900, 13044477791, 12779122034, 12512752466, 12245308903, 11976826744,
  11707231567, 11436544546, 11164736860, 10891787656, 10617680991, 10342392558, 10065896844, 9788174913, 9509203090, 9228956833,
  8947412370, 8664537341, 8380327657, 8094727931, 7807706272, 7519229056, 7229260477, 6937762263, 6644694548, 6350013685,
  6053674146, 5755626480, 5455829114, 5154210044, 4850707314, 4545253716, 4237775524, 3928191812, 3616413879, 3302342838,
  2985872739, 2666872009, 2345199086, 2020691101, 1693157444, 1362374163, 1028067448, 689901939, 347450008, 0]

private def c171_out : List Nat :=
[0, 286881964, 573168070, 858858305, 1143952656, 1428451109, 1712353652, 1995660271, 2278370953, 2560485685,
  2842004453, 3122927245, 3403254048, 3682984849, 3962119635, 4240658392, 4518601108, 4795947771, 5072698367, 5348852884,
  5624411308, 5899373628, 6173739830, 6447509902, 6720683831, 6993261605, 7265243211, 7536628636, 7807417869, 8077610896,
  8347207706, 8616208286, 8884612624, 9152420708, 9419632525, 9686248063, 9952267311, 10217690256, 10482516886, 10746747190,
  11010381155, 11273418770, 11535860023, 11797704902, 12058953395, 12319605491, 12579661179, 12839120447, 13097983283, 13356249676,
  13613919615, 13870993089, 14127470086, 14383350595, 14638634605, 14893322105, 15147413084, 15400907532, 15653805437, 15906106789,
  16157811577, 16408919790, 16659431418, 16909346450, 17158664876, 17407386686, 17655511869, 17903040415, 18149972313, 18396307554,
  18642046128, 18887188024, 19131733233, 19375681745, 19619033550, 19861788639, 20103947001, 20345508628, 20586473509, 20826841635,
  21066612997, 21305787586, 21544365392, 21782346406, 22019730618, 22256518020, 22492708603, 22728302357, 22963299274, 23197699345,
  23431502561, 23664708913, 23897318393, 24129330991, 24360746699, 24591565509, 24821787412, 25051412399, 25280440462, 25508871592,
  25736705781, 25963943021, 26190583303, 26416626619, 26642072960, 26866922318, 27091174685, 27314830052, 27537888411, 27760349753,
  27982214070, 28203481354, 28424151596, 28644224788, 28863700922, 29082579989, 29300861980, 29518546887, 29735634701, 29952125414,
  30168019016, 30383315500, 30598014856, 30812117076, 31025622150, 31238530070, 31450840827, 31662554412, 31873670816, 32084190031,
  32294112047, 32503436854, 32712164444, 32920294808, 33127827936, 33334763819, 33541102448, 33746843814, 33951987907, 34156534718,
  34360484238, 34563836457, 34766591366, 34968748955, 35170309216, 35371272138, 35571637713, 35771405931, 35970576783, 36169150259,
  36367126350, 36564505047, 36761286340, 36957470220, 37153056678, 37348045705, 37542437292, 37736231429, 37929428107, 38122027318,
  38314029052, 38505433301, 38696240055, 38886449306, 39076061045, 39265075264, 39453491953, 39641311105, 39828532711, 40015156763,
  40201183252, 40386612170, 40571443510, 40755677263, 40939313422, 41122351979, 41304792926, 41486636256, 41667881961, 41848530035,
  42028580470, 42208033259, 42386888395, 42565145872, 42742805683, 42919867822, 43096332283, 43272199059, 43447468145, 43622139535,
  43796213223, 43969689204, 44142567472, 44314848022, 44486530849, 44657615949, 44828103317, 44997992948, 45167284838, 45335978983,
  45504075379, 45671574023, 45838474910, 46004778038, 46170483403, 46335591002, 46500100832, 46664012891, 46827327176, 46990043685,
  47152162416, 47313683366, 47474606534, 47634931919, 47794659519, 47953789333, 48112321360, 48270255598, 48427592048, 48584330708,
  48740471579, 48896014660, 49050959951, 49205307452, 49359057163, 49512209085, 49664763218, 49816719563, 49968078121, 50118838892,
  50269001878, 50418567080, 50567534499, 50715904137, 50863675995, 51010850075, 51157426378, 51303404906, 51448785661, 51593568645,
  51737753859, 51881341306, 52024330988, 52166722906, 52308517063, 52449713461, 52590312101, 52730312986, 52869716117, 53008521497,
  53146729127, 53284339009, 53421351145, 53557765536, 53693582183, 53828801088, 53963422252, 54097445676, 54230871361, 54363699307,
  54495929515, 54627561984, 54758596715, 54889033707, 55018872959, 55148114470, 55276758238, 55404804262, 55532252539, 55659103066,
  55785355840, 55911010858, 56036068115, 56160527606, 56284389325, 56407653267, 56530319424, 56652387789, 56773858353, 56894731107,
  57015006042, 57134683146, 57253762408, 57372243816, 57490127357, 57607413018, 57724100786, 57840190647, 57955682587, 58070576591,
  58184872645, 58298570734, 58411670842, 58524172955, 58636077057, 58747383132, 58858091166, 58968201143, 59077713048, 59186626866,
  59294942582, 59402660181, 59509779648, 59616300969, 59722224130, 59827549117, 59932275917, 60036404516, 60139934902, 60242867063,
  60345200986, 60446936660, 60548074074, 60648613218, 60748554081, 60847896655, 60946640930, 61044786898, 61142334551, 61239283882,
  61335634884, 61431387551, 61526541878, 61621097861, 61715055495, 61808414778, 61901175706, 61993338278, 62084902493, 62175868350,
  62266235849, 62356004991, 62445175778, 62533748212, 62621722297, 62709098036, 62795875434, 62882054497, 62967635230, 63052617641,
  63137001737, 63220787526, 63303975018, 63386564222, 63468555149, 63549947810, 63630742217, 63710938383, 63790536321, 63869536045,
  63947937570, 64025740912, 64102946087, 64179553111, 64255562002, 64330972778, 64405785458, 64480000061, 64553616608, 64626635118,
  64699055613, 64770878114, 64842102644, 64912729225, 64982757880, 65052188634, 65121021510, 65189256534, 65256893731, 65323933126,
  65390374745, 65456218615, 65521464762, 65586113214, 65650163998, 65713617141, 65776472672, 65838730618, 65900391008, 65961453870,
  66021919232, 66081787123, 66141057571, 66199730605, 66257806253, 66315284543, 66372165504, 66428449163, 66484135549, 66539224689,
  66593716610, 66647611339, 66700908902, 66753609326, 66805712636, 66857218857, 66908128013, 66958440128, 67008155225, 67057273327,
  67105794455, 67153718629, 67201045869, 67247776194, 67293909621, 67339446167, 67384385847, 67428728676, 67472474665, 67515623827,
  67558176170, 67600131704, 67641490434, 67682252366, 67722417503, 67761985846, 67800957394, 67839332144, 67877110092, 67914291230,
  67950875549, 67986863036, 68022253677, 68057047455, 68091244349, 68124844337, 68157847392, 68190253485, 68222062584, 68253274653,
  68283889652, 68313907538, 68343328264, 68372151778, 68400378025, 68428006945, 68455038473, 68481472539, 68507309069, 68532547983,
  68557189195, 68581232614, 68604678142, 68627525675, 68649775102, 68671426304, 68692479156, 68712933523, 68732789262, 68752046220,
  68770704254, 68788763229, 68806223020, 68823083511, 68839344598, 68855006186, 68870068187, 68884530521, 68898393116, 68911655907,
  68924318837, 68936381856, 68947844921, 68958707995, 68968971049, 68978634060, 68987697012, 68996159894, 69004022703, 69011285440,
  69017948113, 69024010736, 69029473328, 69034335913, 69038598521, 69042261187, 69045323953, 69047786864, 69049649971, 69050913329,
  69051576998, 69051641041, 69051105527, 69049970528, 69048236119, 69045902380, 69042969395, 69039437250, 69035306035, 69030575844,
  69025246773, 69019318922, 69012792394, 69005667295, 68997943732, 68989621816, 68980701659, 68971183379, 68961067093, 68950352920,
  68939040981, 68927131399, 68914624298, 68901519805, 68887818046, 68873519150, 68858623246, 68843130465, 68827040938, 68810354797,
  68793072175, 68775193205, 68756718020, 68737646753, 68717979538, 68697716508, 68676857796, 68655403535, 68633353857, 68610708893,
  68587468775, 68563633632, 68539203593, 68514178786, 68488559338, 68462345373, 68435537014, 68408134383, 68380137600, 68351546782,
  68322362045, 68292583506, 68262211283, 68231245493, 68199686249, 68167533661, 68134787835, 68101448873, 68067516875, 68032991936,
  67997874149, 67962163603, 67925860383, 67888964569, 67851476236, 67813395453, 67774722285, 67735456792, 67695599027, 67655149038,
  67614106867, 67572472551, 67530246119, 67487427595, 67444016995, 67400014330, 67355419605, 67310232818, 67264453959, 67218083010,
  67171119946, 67123564733, 67075417329, 67026677683, 66977345736, 66927421418, 66876904650, 66825795345, 66774093404, 66721798719,
  66668911170, 66615430629, 66561356955, 66506689996, 66451429588, 66395575555, 66339127707, 66282085843, 66224449748, 66166219193,
  66107393935, 66047973716, 65987958265, 65927347293, 65866140496, 65804337554, 65741938130, 65678941869, 65615348397, 65551157323,
  65486368234, 65420980700, 65354994268, 65288408465, 65221222795, 65153436738, 65085049749, 65016061260, 64946470674, 64876277368,
  64805480689, 64734079954, 64662074450, 64589463430, 64516246111, 64442421675, 64367989263, 64292947977, 64217296873, 64141034963,
  64064161207, 63986674512, 63908573729, 63829857644, 63750524977, 63670574371, 63590004387, 63508813490, 63427000040, 63344562265,
  63261501558, 63177819295, 63093516832, 63008595868, 62923058251, 62836905267, 62750138182, 62662758221, 62574766615, 62486164577,
  62396953302, 62307133967, 62216707706, 62125675659, 62034038948, 61941798679, 61848955937, 61755511765, 61661467159, 61566823152,
  61471580812, 61375741079, 61279304850, 61182273111, 61084646803, 60986426877, 60887614404, 60788210240, 60688215194, 60587630086,
  60486455774, 60384693039, 60282342643, 60179405331, 60075881827, 59971772837, 59867079078, 59761801248, 59655939995, 59549495947,
  59442469746, 59334862012, 59226673408, 59117904516, 59008555803, 58898627780, 58788120937, 58677036293, 58565373841, 58453134044,
  58340317344, 58226924162, 58112954900, 57998409939, 57883289638, 57767594335, 57651324314, 57534479871, 57417061281, 57299068798,
  57180502653, 57061363056, 56941650159, 56821364126, 56700505101, 56579073204, 56457068532, 56334491122, 56211341025, 56087618268,
  55963322855, 55838454766, 55713013956, 55587000355, 55460413870, 55333254341, 55205521623, 55077215546, 54948335914, 54818882504,
  54688855067, 54558253840, 54427079459, 54295331495, 54163009577, 54030113220, 53896641907, 53762595182, 53627972470, 53492773163,
  53356997179, 53220643845, 53083712454, 52946202269, 52808112517, 52669442393, 52530191057, 52390357733, 52249941510, 52108941440,
  51967356538, 51825185885, 51682428418, 51539083036, 51395148705, 51250624240, 51105508751, 50959801078, 50813499905, 50666603868,
  50519111558, 50371021519, 50222332368, 50073042550, 49923150457, 49772654430, 49621552756, 49469843798, 49317525729, 49164596664,
  49011054658, 48856897903, 48702124432, 48546731907, 48390718240, 48234081201, 48076818356, 47918927435, 47760405831, 47601251159,
  47441460612, 47281031523, 47119961073, 46958246337, 46795884314, 46632871878, 46469205773, 46304882650, 46139899043, 45974251361,
  45807935895, 45640948770, 45473286109, 45304943733, 45135917302, 44966202304, 44795794044, 44624687631, 44452877970, 44280359740,
  44107127384, 43933175090, 43758496835, 43583086212, 43406936488, 43230040577, 43052391002, 42873979858, 42694798767, 42514838822,
  42334090547, 42152543754, 41970187486, 41787009897, 41602998096, 41418137958, 41232413839, 41045808225, 40858301205, 40669868822,
  40481050369, 40291844115, 40102248320, 39912322823, 39722094870, 39531470040, 39340446529, 39149018250, 38957187627, 38764952801,
  38572311891, 38379262998, 38185799814, 37991924790, 37797635965, 37602931358, 37407808967, 37212262246, 37016284566, 36819882969,
  36623064582, 36425808794, 36228108746, 36029980985, 35831418620, 35632424190, 35433019384, 35233168427, 35032864175, 34832109120,
  34630910689, 34429256677, 34227144654, 34024572152, 33821536693, 33618035757, 33414071899, 33209642569, 33004740014, 32799361578,
  32593509849, 32387182138, 32180386366, 31973109150, 31765331504, 31557061366, 31348295853, 31139125658, 30929376477, 30719128593,
  30508378991, 30297124616, 30085362369, 29873089109, 29660301651, 29446996766, 29233165275, 29018809763, 28803926858, 28588513139,
  28372565136, 28156079325, 27939045940, 27721467551, 27503340472, 27284660974, 27065425244, 26845622957, 26625256668, 26404322408,
  26182816117, 25960733683, 25738070927, 25514823600, 25290987382, 25066550954, 24841516784, 24615880329, 24389636965, 24162781987,
  23935310608, 23707305729, 23478835723, 23249719246, 23019965904, 22789555412, 22558482264, 22326756242, 22094356250, 21861276489,
  21627606069, 21393243791, 21158183467, 20922418814, 20685943387, 20448750623, 20210833837, 19972203318, 19732834896, 19492721440,
  19251855626, 19010248000, 18767872873, 18524722445, 18280807415, 18036100834, 17790651886, 17544413701, 17297358012, 17049475802,
  16800757782, 16551194444, 16300796885, 16049534181, 15797396037, 15544371898, 15290450870, 15035644248, 14779918004, 14523260265,
  14265658825, 14007135409, 13747660848, 13487169741, 13225702616, 12963232980, 12699723696, 12435200601, 12169603511, 11902967825,
  11635219121, 11366378573, 11096417360, 10825314629, 10553054437, 10279612477, 10004963236, 9729087778, 9451962428, 9173562644,
  8893864654, 8612836098, 8330472887, 8046719634, 7761544448, 7474913705, 7186791599, 6897139858, 6605918616, 6313084226,
  6018591160, 5722389967, 5424439074, 5124666477, 4823010220, 4519403095, 4213771376, 3906034137, 3596102677, 3283878109,
  2969254483, 2652100226, 2332273776, 2009612263, 1683925079, 1354988271, 1022528029, 686208993, 345603535, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 959 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 829 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117810153 118723410 1000000 tailC_130_1024 829 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 754990390327 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    754990390327 * 913257 ^ 300 ≤ 2 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 959, (runPrimalTours 959 130 1024 300 (gsInitList180 959)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 959) (b := 130) (epsP := 1024) (s_sub_b := 829) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117810153) (bp := 118723410) (p := 913257) (q := 1000000)
    (D := 1000000000) (A := 754990390327) (B := 2) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 959 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 789) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 959 170 44000 6 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 789) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 959 170 44000 20 u130 = c170_out := by
  have ha0 : runPrimalTours 959 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 959 170 44000 20 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 959 170 44000 t u130) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 959 170 44000 14 6 u130).trans
        ((congrArg (runPrimalTours 959 170 44000 6) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 959 171 44000 7 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 788) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 959 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 959 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 285518032 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 959 W14_D_FIN W14_EPS_172 (runCone 959 w14OuterCone c171_out) = 285518032 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 285518032 D24 (49596996 * 49596996) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 959 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 959 959 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 959 959 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 959, (gsSchedUQ24_180 959 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 959 w14OuterStages = (runPrimalTours 959 171 W14_EPS_172 7 (runPrimalTours 959 170 W14_EPS_172 20 (runPrimalTours 959 130 W14_EPS_PRE 300 (gsInitList180 959)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 959 w14OuterStages = (runPrimalTours 959 171 44000 7 (runPrimalTours 959 170 44000 20 (runPrimalTours 959 130 1024 300 (gsInitList180 959)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 959, (runPrimalTours 959 170 44000 20 (runPrimalTours 959 130 1024 300 (gsInitList180 959))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 959 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 959) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 959) (le_refl 959)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 959) (le_refl 959)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 285518032 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 959 W14_D_FIN W14_EPS_172
            (runCone 959 w14OuterCone (gsSchedUQ24_180 959 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 959 W14_D_FIN W14_EPS_172 (runCone 959 w14OuterCone c171_out) := hmono_n
      _ = 285518032 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((285518032 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((49596996 * 49596996 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
