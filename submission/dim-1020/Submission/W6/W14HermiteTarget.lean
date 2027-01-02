import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 1020` Hermite Multiplier (`gamma = 86607335 / 10000 = 8660.733500`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x3 -> 170x21 -> 171x3` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `304223093` (`gamma_exact = 8660.733479 <= 8660.733500`).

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
def W14_GAMMA_NUM : Nat := 86607335
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 21 W14_EPS_172
  , .primal 171 3 W14_EPS_172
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
[0, 2573879872, 5142707968, 7706484288, 10265208832, 12818881600, 15367502592, 17911071808, 20449589248, 22983054912,
  25511468800, 28034830912, 30553141248, 33066399808, 35574606592, 38077761600, 40575864832, 43068916288, 45556915968, 48039863872,
  50517760000, 52990604352, 55458396928, 57921137728, 60378826752, 62831464000, 65279049472, 67721583168, 70159065088, 72591495232,
  75018873600, 77441200192, 79858475008, 82270698048, 84677869312, 87079988800, 89477056512, 91869072448, 94256036608, 96637948992,
  99014809600, 101386618432, 103753375488, 106115080768, 108471734272, 110823336000, 113169885952, 115511384128, 117847830528, 120179225152,
  122505568000, 124826859072, 127143098368, 129454285888, 131760421632, 134061505600, 136357537792, 138648518208, 140934446848, 143215323712,
  145491148800, 147761922112, 150027643648, 152288313408, 154543931392, 156794497600, 159040012032, 161280474688, 163515885568, 165746244672,
  167971552000, 170191807552, 172407011328, 174617163328, 176822263552, 179022312000, 181217308672, 183407253568, 185592146688, 187771988032,
  189946777600, 192116515392, 194281201408, 196440835648, 198595418112, 200744948800, 202889427712, 205028854848, 207163230208, 209292553792,
  211416825600, 213536045632, 215650213888, 217759330368, 219863395072, 221962408000, 224056369152, 226145278528, 228229136128, 230307941952,
  232381696000, 234450398272, 236514048768, 238572647488, 240626194432, 242674689600, 244718132992, 246756524608, 248789864448, 250818152512,
  252841388800, 254859573312, 256872706048, 258880787008, 260883816192, 262881793600, 264874719232, 266862593088, 268845415168, 270823185472,
  272795904000, 274763570752, 276726185728, 278683748928, 280636260352, 282583720000, 284526127872, 286463483968, 288395788288, 290323040832,
  292245241600, 294162390592, 296074487808, 297981533248, 299883526912, 301780468800, 303672358912, 305559197248, 307440983808, 309317718592,
  311189401600, 313056032832, 314917612288, 316774139968, 318625615872, 320472040000, 322313412352, 324149732928, 325981001728, 327807218752,
  329628384000, 331444497472, 333255559168, 335061569088, 336862527232, 338658433600, 340449288192, 342235091008, 344015842048, 345791541312,
  347562188800, 349327784512, 351088328448, 352843820608, 354594260992, 356339649600, 358079986432, 359815271488, 361545504768, 363270686272,
  364990816000, 366705893952, 368415920128, 370120894528, 371820817152, 373515688000, 375205507072, 376890274368, 378569989888, 380244653632,
  381914265600, 383578825792, 385238334208, 386892790848, 388542195712, 390186548800, 391825850112, 393460099648, 395089297408, 396713443392,
  398332537600, 399946580032, 401555570688, 403159509568, 404758396672, 406352232000, 407941015552, 409524747328, 411103427328, 412677055552,
  414245632000, 415809156672, 417367629568, 418921050688, 420469420032, 422012737600, 423551003392, 425084217408, 426612379648, 428135490112,
  429653548800, 431166555712, 432674510848, 434177414208, 435675265792, 437168065600, 438655813632, 440138509888, 441616154368, 443088747072,
  444556288000, 446018777152, 447476214528, 448928600128, 450375933952, 451818216000, 453255446272, 454687624768, 456114751488, 457536826432,
  458953849600, 460365820992, 461772740608, 463174608448, 464571424512, 465963188800, 467349901312, 468731562048, 470108171008, 471479728192,
  472846233600, 474207687232, 475564089088, 476915439168, 478261737472, 479602984000, 480939178752, 482270321728, 483596412928, 484917452352,
  486233440000, 487544375872, 488850259968, 490151092288, 491446872832, 492737601600, 494023278592, 495303903808, 496579477248, 497849998912,
  499115468800, 500375886912, 501631253248, 502881567808, 504126830592, 505367041600, 506602200832, 507832308288, 509057363968, 510277367872,
  511492320000, 512702220352, 513907068928, 515106865728, 516301610752, 517491304000, 518675945472, 519855535168, 521030073088, 522199559232,
  523363993600, 524523376192, 525677707008, 526826986048, 527971213312, 529110388800, 530244512512, 531373584448, 532497604608, 533616572992,
  534730489600, 535839354432, 536943167488, 538041928768, 539135638272, 540224296000, 541307901952, 542386456128, 543459958528, 544528409152,
  545591808000, 546650155072, 547703450368, 548751693888, 549794885632, 550833025600, 551866113792, 552894150208, 553917134848, 554935067712,
  555947948800, 556955778112, 557958555648, 558956281408, 559948955392, 560936577600, 561919148032, 562896666688, 563869133568, 564836548672,
  565798912000, 566756223552, 567708483328, 568655691328, 569597847552, 570534952000, 571467004672, 572394005568, 573315954688, 574232852032,
  575144697600, 576051491392, 576953233408, 577849923648, 578741562112, 579628148800, 580509683712, 581386166848, 582257598208, 583123977792,
  583985305600, 584841581632, 585692805888, 586538978368, 587380099072, 588216168000, 589047185152, 589873150528, 590694064128, 591509925952,
  592320736000, 593126494272, 593927200768, 594722855488, 595513458432, 596299009600, 597079508992, 597854956608, 598625352448, 599390696512,
  600150988800, 600906229312, 601656418048, 602401555008, 603141640192, 603876673600, 604606655232, 605331585088, 606051463168, 606766289472,
  607476064000, 608180786752, 608880457728, 609575076928, 610264644352, 610949160000, 611628623872, 612303035968, 612972396288, 613636704832,
  614295961600, 614950166592, 615599319808, 616243421248, 616882470912, 617516468800, 618145414912, 618769309248, 619388151808, 620001942592,
  620610681600, 621214368832, 621813004288, 622406587968, 622995119872, 623578600000, 624157028352, 624730404928, 625298729728, 625862002752,
  626420224000, 626973393472, 627521511168, 628064577088, 628602591232, 629135553600, 629663464192, 630186323008, 630704130048, 631216885312,
  631724588800, 632227240512, 632724840448, 633217388608, 633704884992, 634187329600, 634664722432, 635137063488, 635604352768, 636066590272,
  636523776000, 636975909952, 637422992128, 637865022528, 638302001152, 638733928000, 639160803072, 639582626368, 639999397888, 640411117632,
  640817785600, 641219401792, 641615966208, 642007478848, 642393939712, 642775348800, 643151706112, 643523011648, 643889265408, 644250467392,
  644606617600, 644957716032, 645303762688, 645644757568, 645980700672, 646311592000, 646637431552, 646958219328, 647273955328, 647584639552,
  647890272000, 648190852672, 648486381568, 648776858688, 649062284032, 649342657600, 649617979392, 649888249408, 650153467648, 650413634112,
  650668748800, 650918811712, 651163822848, 651403782208, 651638689792, 651868545600, 652093349632, 652313101888, 652527802368, 652737451072,
  652942048000, 653141593152, 653336086528, 653525528128, 653709917952, 653889256000, 654063542272, 654232776768, 654396959488, 654556090432,
  654710169600, 654859196992, 655003172608, 655142096448, 655275968512, 655404788800, 655528557312, 655647274048, 655760939008, 655869552192,
  655973113600, 656071623232, 656165081088, 656253487168, 656336841472, 656415144000, 656488394752, 656556593728, 656619740928, 656677836352,
  656730880000, 656778871872, 656821811968, 656859700288, 656892536832, 656920321600, 656943054592, 656960735808, 656973365248, 656980942912,
  656983468800, 656980942912, 656973365248, 656960735808, 656943054592, 656920321600, 656892536832, 656859700288, 656821811968, 656778871872,
  656730880000, 656677836352, 656619740928, 656556593728, 656488394752, 656415144000, 656336841472, 656253487168, 656165081088, 656071623232,
  655973113600, 655869552192, 655760939008, 655647274048, 655528557312, 655404788800, 655275968512, 655142096448, 655003172608, 654859196992,
  654710169600, 654556090432, 654396959488, 654232776768, 654063542272, 653889256000, 653709917952, 653525528128, 653336086528, 653141593152,
  652942048000, 652737451072, 652527802368, 652313101888, 652093349632, 651868545600, 651638689792, 651403782208, 651163822848, 650918811712,
  650668748800, 650413634112, 650153467648, 649888249408, 649617979392, 649342657600, 649062284032, 648776858688, 648486381568, 648190852672,
  647890272000, 647584639552, 647273955328, 646958219328, 646637431552, 646311592000, 645980700672, 645644757568, 645303762688, 644957716032,
  644606617600, 644250467392, 643889265408, 643523011648, 643151706112, 642775348800, 642393939712, 642007478848, 641615966208, 641219401792,
  640817785600, 640411117632, 639999397888, 639582626368, 639160803072, 638733928000, 638302001152, 637865022528, 637422992128, 636975909952,
  636523776000, 636066590272, 635604352768, 635137063488, 634664722432, 634187329600, 633704884992, 633217388608, 632724840448, 632227240512,
  631724588800, 631216885312, 630704130048, 630186323008, 629663464192, 629135553600, 628602591232, 628064577088, 627521511168, 626973393472,
  626420224000, 625862002752, 625298729728, 624730404928, 624157028352, 623578600000, 622995119872, 622406587968, 621813004288, 621214368832,
  620610681600, 620001942592, 619388151808, 618769309248, 618145414912, 617516468800, 616882470912, 616243421248, 615599319808, 614950166592,
  614295961600, 613636704832, 612972396288, 612303035968, 611628623872, 610949160000, 610264644352, 609575076928, 608880457728, 608180786752,
  607476064000, 606766289472, 606051463168, 605331585088, 604606655232, 603876673600, 603141640192, 602401555008, 601656418048, 600906229312,
  600150988800, 599390696512, 598625352448, 597854956608, 597079508992, 596299009600, 595513458432, 594722855488, 593927200768, 593126494272,
  592320736000, 591509925952, 590694064128, 589873150528, 589047185152, 588216168000, 587380099072, 586538978368, 585692805888, 584841581632,
  583985305600, 583123977792, 582257598208, 581386166848, 580509683712, 579628148800, 578741562112, 577849923648, 576953233408, 576051491392,
  575144697600, 574232852032, 573315954688, 572394005568, 571467004672, 570534952000, 569597847552, 568655691328, 567708483328, 566756223552,
  565798912000, 564836548672, 563869133568, 562896666688, 561919148032, 560936577600, 559948955392, 558956281408, 557958555648, 556955778112,
  555947948800, 554935067712, 553917134848, 552894150208, 551866113792, 550833025600, 549794885632, 548751693888, 547703450368, 546650155072,
  545591808000, 544528409152, 543459958528, 542386456128, 541307901952, 540224296000, 539135638272, 538041928768, 536943167488, 535839354432,
  534730489600, 533616572992, 532497604608, 531373584448, 530244512512, 529110388800, 527971213312, 526826986048, 525677707008, 524523376192,
  523363993600, 522199559232, 521030073088, 519855535168, 518675945472, 517491304000, 516301610752, 515106865728, 513907068928, 512702220352,
  511492320000, 510277367872, 509057363968, 507832308288, 506602200832, 505367041600, 504126830592, 502881567808, 501631253248, 500375886912,
  499115468800, 497849998912, 496579477248, 495303903808, 494023278592, 492737601600, 491446872832, 490151092288, 488850259968, 487544375872,
  486233440000, 484917452352, 483596412928, 482270321728, 480939178752, 479602984000, 478261737472, 476915439168, 475564089088, 474207687232,
  472846233600, 471479728192, 470108171008, 468731562048, 467349901312, 465963188800, 464571424512, 463174608448, 461772740608, 460365820992,
  458953849600, 457536826432, 456114751488, 454687624768, 453255446272, 451818216000, 450375933952, 448928600128, 447476214528, 446018777152,
  444556288000, 443088747072, 441616154368, 440138509888, 438655813632, 437168065600, 435675265792, 434177414208, 432674510848, 431166555712,
  429653548800, 428135490112, 426612379648, 425084217408, 423551003392, 422012737600, 420469420032, 418921050688, 417367629568, 415809156672,
  414245632000, 412677055552, 411103427328, 409524747328, 407941015552, 406352232000, 404758396672, 403159509568, 401555570688, 399946580032,
  398332537600, 396713443392, 395089297408, 393460099648, 391825850112, 390186548800, 388542195712, 386892790848, 385238334208, 383578825792,
  381914265600, 380244653632, 378569989888, 376890274368, 375205507072, 373515688000, 371820817152, 370120894528, 368415920128, 366705893952,
  364990816000, 363270686272, 361545504768, 359815271488, 358079986432, 356339649600, 354594260992, 352843820608, 351088328448, 349327784512,
  347562188800, 345791541312, 344015842048, 342235091008, 340449288192, 338658433600, 336862527232, 335061569088, 333255559168, 331444497472,
  329628384000, 327807218752, 325981001728, 324149732928, 322313412352, 320472040000, 318625615872, 316774139968, 314917612288, 313056032832,
  311189401600, 309317718592, 307440983808, 305559197248, 303672358912, 301780468800, 299883526912, 297981533248, 296074487808, 294162390592,
  292245241600, 290323040832, 288395788288, 286463483968, 284526127872, 282583720000, 280636260352, 278683748928, 276726185728, 274763570752,
  272795904000, 270823185472, 268845415168, 266862593088, 264874719232, 262881793600, 260883816192, 258880787008, 256872706048, 254859573312,
  252841388800, 250818152512, 248789864448, 246756524608, 244718132992, 242674689600, 240626194432, 238572647488, 236514048768, 234450398272,
  232381696000, 230307941952, 228229136128, 226145278528, 224056369152, 221962408000, 219863395072, 217759330368, 215650213888, 213536045632,
  211416825600, 209292553792, 207163230208, 205028854848, 202889427712, 200744948800, 198595418112, 196440835648, 194281201408, 192116515392,
  189946777600, 187771988032, 185592146688, 183407253568, 181217308672, 179022312000, 176822263552, 174617163328, 172407011328, 170191807552,
  167971552000, 165746244672, 163515885568, 161280474688, 159040012032, 156794497600, 154543931392, 152288313408, 150027643648, 147761922112,
  145491148800, 143215323712, 140934446848, 138648518208, 136357537792, 134061505600, 131760421632, 129454285888, 127143098368, 124826859072,
  122505568000, 120179225152, 117847830528, 115511384128, 113169885952, 110823336000, 108471734272, 106115080768, 103753375488, 101386618432,
  99014809600, 96637948992, 94256036608, 91869072448, 89477056512, 87079988800, 84677869312, 82270698048, 79858475008, 77441200192,
  75018873600, 72591495232, 70159065088, 67721583168, 65279049472, 62831464000, 60378826752, 57921137728, 55458396928, 52990604352,
  50517760000, 48039863872, 45556915968, 43068916288, 40575864832, 38077761600, 35574606592, 33066399808, 30553141248, 28034830912,
  25511468800, 22983054912, 20449589248, 17911071808, 15367502592, 12818881600, 10265208832, 7706484288, 5142707968, 2573879872,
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

private def sStar130 : List Nat :=
[0, 367147209, 733574913, 1099283112, 1464271806, 1828540995, 2192090678, 2554920856, 2917031529, 3278422697,
  3639094360, 3999046518, 4358279171, 4716792318, 5074585960, 5431660097, 5788014729, 6143649856, 6498565478, 6852761595,
  7206238207, 7558995314, 7911032916, 8262351012, 8612949603, 8962828689, 9311988270, 9660428346, 10008148917, 10355149983,
  10701431544, 11046993600, 11391836151, 11735959197, 12079362738, 12422046774, 12764011305, 13105256331, 13445781852, 13785587868,
  14124674379, 14463041385, 14800688886, 15137616882, 15473825373, 15809314360, 16144083842, 16478133819, 16811464291, 17144075258,
  17475966720, 17807138677, 18137591129, 18467324076, 18796337518, 19124631455, 19452205888, 19779060816, 20105196239, 20430612157,
  20755308570, 21079285478, 21402542881, 21725080779, 22046899172, 22367998060, 22688377443, 23008037321, 23326977694, 23645198562,
  23962699925, 24279481783, 24595544136, 24910886984, 25225510327, 25539414165, 25852598498, 26165063326, 26476808649, 26787834467,
  27098140780, 27407727588, 27716594891, 28024742689, 28332170981, 28638879768, 28944869050, 29250138827, 29554689099, 29858519865,
  30161631126, 30464022882, 30765695132, 31066647877, 31366881117, 31666394851, 31965189080, 32263263804, 32560619022, 32857254735,
  33153170942, 33448367644, 33742844840, 34036602531, 34329640716, 34621959396, 34913558570, 35204438239, 35494598402, 35784039060,
  36072760212, 36360761859, 36648044000, 36934606636, 37220449766, 37505573391, 37789977510, 38073662124, 38356627233, 38638872836,
  38920398934, 39201205526, 39481292613, 39760660195, 40039308271, 40317236842, 40594445908, 40870935468, 41146705523, 41421756073,
  41696087118, 41969698658, 42242590693, 42514763223, 42786216248, 43056949768, 43326963783, 43596258293, 43864833298, 44132688798,
  44399824793, 44666241284, 44931938270, 45196915751, 45461173728, 45724712200, 45987531168, 46249630631, 46511010590, 46771671045,
  47031611995, 47290833441, 47549335383, 47807117820, 48064180753, 48320524182, 48576148107, 48831052528, 49085237445, 49338702857,
  49591448765, 49843475169, 50094782069, 50345369465, 50595237357, 50844385745, 51092814629, 51340524009, 51587513885, 51833784257,
  52079335125, 52324166488, 52568278347, 52811670702, 53054343553, 53296296899, 53537530741, 53778045078, 54017839911, 54256915239,
  54495271063, 54732907382, 54969824197, 55206021507, 55441499312, 55676257612, 55910296407, 56143615697, 56376215482, 56608095761,
  56839256535, 57069697803, 57299419566, 57528421823, 57756704574, 57984267819, 58211111559, 58437235792, 58662640519, 58887325740,
  59111291455, 59334537663, 59557064365, 59778871560, 59999959248, 60220327430, 60439976105, 60658905273, 60877114934, 61094605088,
  61311375734, 61527426873, 61742758505, 61957370629, 62171263246, 62384436356, 62596889958, 62808624053, 63019638640, 63229933720,
  63439509292, 63648365356, 63856501913, 64063918963, 64270616505, 64476594540, 64681853067, 64886392087, 65090211600, 65293311606,
  65495692105, 65697353097, 65898294582, 66098516560, 66298019032, 66496801998, 66694865457, 66892209410, 67088833858, 67284738800,
  67479924237, 67674390168, 67868136594, 68061163516, 68253470933, 68445058846, 68635927255, 68826076160, 69015505562, 69204215460,
  69392205855, 69579476748, 69766028138, 69951860026, 70136972412, 70321365296, 70505038679, 70687992561, 70870226942, 71051741822,
  71232537202, 71412613081, 71591969460, 71770606339, 71948523719, 72125721599, 72302199980, 72477958861, 72652998243, 72827318126,
  73000918510, 73173799395, 73345960781, 73517402667, 73688125054, 73858127942, 74027411331, 74195975221, 74363819611, 74530944501,
  74697349892, 74863035783, 75028002174, 75192249064, 75355776453, 75518584341, 75680672728, 75842041613, 76002690996, 76162620877,
  76321831255, 76480322130, 76638093501, 76795145368, 76951477731, 77107090589, 77261983941, 77416157787, 77569612127, 77722346959,
  77874362284, 78025658101, 78176234409, 78326091208, 78475228497, 78623646275, 78771344542, 78918323298, 79064582542, 79210122273,
  79354942491, 79499043196, 79642424387, 79785086063, 79927028224, 80068250869, 80208753998, 80348537611, 80487601707, 80625946286,
  80763571348, 80900476892, 81036662918, 81172129426, 81306876415, 81440903886, 81574211838, 81706800271, 81838669185, 81969818580,
  82100248457, 82229958815, 82358949654, 82487220975, 82614772778, 82741605063, 82867717831, 82993111082, 83117784817, 83241739036,
  83364973739, 83487488928, 83609284603, 83730360765, 83850717414, 83970354552, 84089272179, 84207470296, 84324948905, 84441708006,
  84557747601, 84673067690, 84787668275, 84901549358, 85014710939, 85127153020, 85238875603, 85349878688, 85460162278, 85569726373,
  85678570976, 85786696088, 85894101710, 86000787844, 86106754491, 86212001653, 86316529332, 86420337529, 86523426245, 86625795482,
  86727445242, 86828375525, 86928586333, 87028077667, 87126849529, 87224901919, 87322234838, 87418848287, 87514742267, 87609916778,
  87704371821, 87798107395, 87891123501, 87983420139, 88074997308, 88165855008, 88255993239, 88345411999, 88434111288, 88522091105,
  88609351448, 88695892316, 88781713707, 88866815619, 88951198051, 89034861001, 89117804466, 89200028444, 89281532933, 89362317930,
  89442383433, 89521729438, 89600355943, 89678262945, 89755450441, 89831918428, 89907666902, 89982695861, 90057005301, 90130595219,
  90203465612, 90275616476, 90347047808, 90417759605, 90487751864, 90557024581, 90625577753, 90693411377, 90760525450, 90826919969,
  90892594931, 90957550334, 91021786174, 91085302449, 91148099157, 91210176296, 91271533863, 91332171856, 91392090274, 91451289115,
  91509768377, 91567528060, 91624568162, 91680888682, 91736489620, 91791370976, 91845532749, 91898974940, 91951697549, 92003700577,
  92054984025, 92105547893, 92155392184, 92204516898, 92252922038, 92300607607, 92347573606, 92393820039, 92439346909, 92484154219,
  92528241973, 92571610174, 92614258827, 92656187937, 92697397508, 92737887545, 92777658054, 92816709040, 92855040509, 92892652466,
  92929544919, 92965717873, 93001171336, 93035905314, 93069919815, 93103214845, 93135790412, 93167646524, 93198783188, 93229200413,
  93258898206, 93287876575, 93316135528, 93343675074, 93370495220, 93396595974, 93421977345, 93446639340, 93470581968, 93493805236,
  93516309151, 93538093721, 93559158954, 93579504856, 93599131433, 93618038692, 93636226639, 93653695279, 93670444617, 93686474657,
  93701785403, 93716376858, 93730249025, 93743401906, 93755835501, 93767549810, 93778544832, 93788820565, 93798377006, 93807214150,
  93815331992, 93822730524, 93829409738, 93835369624, 93840610169, 93845131360, 93848933182, 93852015618, 93854378651, 93856022262,
  93856946432, 93857151141, 93856636367, 93855402089, 93853448286, 93850774935, 93847382013, 93843269499, 93838437369, 93832885602,
  93826614175, 93819623066, 93811912254, 93803481718, 93794331437, 93784461391, 93773871561, 93762561928, 93750532474, 93737783183,
  93724314038, 93710125024, 93695216127, 93679587335, 93663238635, 93646170017, 93628381471, 93609872989, 93590644564, 93570696190,
  93550027863, 93528639580, 93506531339, 93483703140, 93460154984, 93435886873, 93410898812, 93385190806, 93358762862, 93331614989,
  93303747197, 93275159497, 93245851903, 93215824430, 93185077093, 93153609911, 93121422902, 93088516087, 93054889488, 93020543128,
  92985477032, 92949691225, 92913185735, 92875960589, 92838015818, 92799351451, 92759967521, 92719864060, 92679041101, 92637498679,
  92595236830, 92552255589, 92508554993, 92464135080, 92418995888, 92373137455, 92326559821, 92279263025, 92231247106, 92182512104,
  92133058060, 92082885013, 92031993003, 91980382069, 91928052251, 91875003588, 91821236118, 91766749879, 91711544908, 91655621242,
  91598978915, 91541617962, 91483538416, 91424740308, 91365223668, 91304988524, 91244034903, 91182362830, 91119972327, 91056863414,
  90993036109, 90928490427, 90863226380, 90797243977, 90730543224, 90663124124, 90594986675, 90526130873, 90456556709, 90386264170,
  90315253238, 90243523890, 90171076098, 90097909829, 90024025045, 89949421700, 89874099744, 89798059119, 89721299760, 89643821595,
  89565624544, 89486708518, 89407073421, 89326719146, 89245645577, 89163852588, 89081340042, 88998107790, 88914155670, 88829483508,
  88744091116, 88657978289, 88571144807, 88483590431, 88395314942, 88306318137, 88216599832, 88126159858, 88034998063, 87943114310,
  87850508483, 87757180477, 87663130201, 87568357579, 87472862549, 87376645062, 87279705083, 87182042590, 87083657573, 86984550034,
  86884719986, 86784167455, 86682892476, 86580895097, 86478175374, 86374733373, 86270569170, 86165682851, 86060074509, 85953744246,
  85846692172, 85738918404, 85630423067, 85521206293, 85411268221, 85300608995, 85189228765, 85077127687, 84964305923, 84850763637,
  84736501000, 84621518187, 84505815375, 84389392746, 84272250489, 84154388807, 84035807903, 83916507981, 83796489247, 83675751907,
  83554296167, 83432122234, 83309230312, 83185620611, 83061293339, 82936248702, 82810486903, 82684008143, 82556812620, 82428900529,
  82300272061, 82170927403, 82040866738, 81910090244, 81778598095, 81646390459, 81513467498, 81379829368, 81245476220, 81110408199,
  80974625444, 80838128086, 80700916248, 80562990043, 80424349575, 80284994940, 80144926223, 80004143497, 79862646826, 79720436261,
  79577511843, 79433873598, 79289521542, 79144455674, 78998675983, 78852182444, 78704975013, 78557053633, 78408418230, 78259068711,
  78109004969, 77958226875, 77806734285, 77654527032, 77501604930, 77347967773, 77193615331, 77038547352, 76882763561, 76726263658,
  76569047317, 76411114186, 76252463886, 76093096008, 75933010114, 75772205737, 75610682376, 75448439498, 75285476533, 75121792875,
  74957387879, 74792260860, 74626411092, 74459837804, 74292540178, 74124517349, 73955768400, 73786292360, 73616088201, 73445154834,
  73273491105, 73101095791, 72927967596, 72754105146, 72579506982, 72404171552, 72228097205, 72051282181, 71873724597, 71695422437,
  71516373531, 71336575535, 71156025895, 70974726733, 70792680217, 70609888395, 70426353154, 70242076426, 70057060107, 69871306776,
  69684817651, 69497594559, 69309639289, 69120953594, 68931539187, 68741397747, 68550530913, 68358940288, 68166627392, 67973593752,
  67779840859, 67585370166, 67390183087, 67194280999, 66997665192, 66800336968, 66602297589, 66403548280, 66204090226, 66003924524,
  65803052282, 65601474569, 65399192415, 65196206810, 64992518705, 64788129010, 64583038596, 64377248239, 64170758730, 63963570816,
  63755685205, 63547102563, 63337823514, 63127849315, 62917181739, 62705821150, 62493767984, 62281022518, 62067584984, 61853455687,
  61638634768, 61423122322, 61206919129, 60990025185, 60772440438, 60554164788, 60335198087, 60115540137, 59895190690, 59674149580,
  59452416456, 59229990914, 59006872499, 58783060838, 58558555365, 58333355458, 58107460583, 57880870002, 57653583361, 57425599948,
  57196918840, 56967539052, 56737459534, 56506679172, 56275196945, 56043011603, 55810121827, 55576526226, 55342223337, 55107211794,
  54871489980, 54635056201, 54397908680, 54160045823, 53921465822, 53682166381, 53442145534, 53201401126, 52959930733, 52717732148,
  52474802720, 52231140089, 51986741342, 51741603750, 51495724386, 51249100183, 51001727977, 50753604440, 50504726075, 50255089266,
  50004690242, 49753525075, 49501589682, 49248879765, 48995391026, 48741118776, 48486058117, 48230203931, 47973550863, 47716093306,
  47457825391, 47198740958, 46938833545, 46678096361, 46416522348, 46154103949, 45890833191, 45626701646, 45361700385, 45095819927,
  44829050184, 44561380388, 44292799040, 44023293724, 43752851032, 43481456414, 43209093974, 42935746225, 42661393726, 42386014632,
  42109584034, 41832072234, 41554084786, 41275629612, 40996693333, 40717256964, 40437328448, 40156904903, 39876077025, 39594670513,
  39312765654, 39030359435, 38747448804, 38464030665, 38180101881, 37895659269, 37610699604, 37325213710, 37039204175, 36752667630,
  36465600659, 36177999794, 35889861515, 35601176061, 35311946004, 35022167662, 34731837311, 34440951141, 34149498831, 33857482940,
  33564899504, 33271744467, 32978013722, 32683703092, 32388808335, 32093325134, 31797242175, 31500561932, 31203279866, 30905391358,
  30606891708, 30307776135, 30008127545, 29708014316, 29407255110, 29105859539, 28803807324, 28501092964, 28197726247, 27893686085,
  27588966685, 27283657163, 26977656327, 26670957996, 26363555894, 26055443583, 25746614508, 25437061991, 25126796330, 24815793363,
  24504045968, 24191546829, 23878306501, 23564299303, 23249517446, 22933971638, 22617634941, 22300556548, 21982689599, 21664005840,
  21344496265, 21024151596, 20702962337, 20380939598, 20058052468, 19734290665, 19409643649, 19084100539, 18757672647, 18430325958,
  18102048617, 17772828435, 17442687154, 17111595624, 16779488462, 16446406216, 16112322414, 15777199941, 15441064656, 15103856399,
  14765610594, 14426252846, 14085804355, 13744236330, 13401527949, 13057663301, 12712618113, 12366366908, 12018890788, 11670166119,
  11320168402, 10968873912, 10616250338, 10262293644, 9906948499, 9550183074, 9191963810, 8832254974, 8471018372, 8108214223,
  7743798972, 7377727194, 7009949550, 6640424594, 6269080462, 5895855356, 5520682247, 5143487613, 4764190765, 4382703277,
  3998926589, 3612755139, 3224057834, 2832693708, 2438500659, 2041289101, 1640836513, 1236871235, 829061488, 416986807,
  0]

private def eVec130 : List Nat :=
[0, 3765498, 7527848, 11287016, 15042969, 18795672, 22545093, 26291197, 30033952, 33773324,
  37509280, 41241787, 44970811, 48696320, 52418280, 56136659, 59851424, 63562541, 67269978, 70973703,
  74673682, 78369884, 82062275, 85750823, 89435497, 93116262, 96793088, 100465941, 104134791, 107799604,
  111460349, 115116994, 118769507, 122417857, 126062010, 129701937, 133337604, 136968981, 140596037, 144218739,
  147837057, 151450958, 155060413, 158665390, 162265857, 165861784, 169453141, 173039895, 176622016, 180199474,
  183772238, 187340278, 190903562, 194462060, 198015743, 201564580, 205108540, 208647593, 212181710, 215710860,
  219235014, 222754141, 226268212, 229777197, 233281067, 236779791, 240273341, 243761688, 247244800, 250722651,
  254195209, 257662447, 261124335, 264580844, 268031945, 271477610, 274917809, 278352515, 281781698, 285205330,
  288623382, 292035827, 295442636, 298843781, 302239234, 305628966, 309012949, 312391157, 315763561, 319130133,
  322490845, 325845671, 329194582, 332537551, 335874552, 339205556, 342530536, 345849466, 349162319, 352469066,
  355769683, 359064141, 362352415, 365634477, 368910301, 372179861, 375443131, 378700083, 381950692, 385194932,
  388432777, 391664201, 394889178, 398107682, 401319687, 404525168, 407724100, 410916457, 414102214, 417281344,
  420453825, 423619629, 426778732, 429931109, 433076736, 436215588, 439347639, 442472866, 445591244, 448702748,
  451807354, 454905038, 457995776, 461079544, 464156317, 467226072, 470288785, 473344433, 476392991, 479434437,
  482468746, 485495896, 488515862, 491528623, 494534154, 497532434, 500523438, 503507144, 506483530, 509452572,
  512414249, 515368537, 518315414, 521254859, 524186848, 527111360, 530028373, 532937864, 535839813, 538734196,
  541620993, 544500182, 547371742, 550235650, 553091887, 555940430, 558781258, 561614351, 564439688, 567257247,
  570067009, 572868951, 575663055, 578449298, 581227662, 583998126, 586760669, 589515271, 592261913, 595000574,
  597731235, 600453876, 603168477, 605875019, 608573483, 611263849, 613946097, 616620209, 619286166, 621943948,
  624593537, 627234914, 629868060, 632492957, 635109587, 637717930, 640317968, 642909684, 645493059, 648068076,
  650634715, 653192960, 655742793, 658284196, 660817151, 663341642, 665857650, 668365159, 670864151, 673354609,
  675836517, 678309857, 680774613, 683230768, 685678306, 688117209, 690547462, 692969049, 695381952, 697786157,
  700181647, 702568405, 704946418, 707315668, 709676140, 712027818, 714370688, 716704733, 719029939, 721346291,
  723653773, 725952371, 728242070, 730522855, 732794711, 735057624, 737311579, 739556563, 741792560, 744019558,
  746237541, 748446496, 750646409, 752837266, 755019054, 757191758, 759355367, 761509866, 763655242, 765791481,
  767918572, 770036500, 772145254, 774244820, 776335185, 778416338, 780488265, 782550955, 784604395, 786648572,
  788683476, 790709093, 792725412, 794732422, 796730110, 798718466, 800697477, 802667132, 804627420, 806578330,
  808519851, 810451971, 812374681, 814287969, 816191824, 818086236, 819971195, 821846690, 823712711, 825569247,
  827416289, 829253827, 831081851, 832900350, 834709316, 836508739, 838298609, 840078918, 841849655, 843610811,
  845362378, 847104347, 848836708, 850559453, 852272574, 853976061, 855669906, 857354101, 859028638, 860693508,
  862348704, 863994217, 865630039, 867256163, 868872581, 870479286, 872076270, 873663525, 875241045, 876808823,
  878366850, 879915120, 881453627, 882982364, 884501323, 886010499, 887509885, 888999474, 890479261, 891949238,
  893409401, 894859743, 896300258, 897730940, 899151784, 900562784, 901963935, 903355232, 904736668, 906108239,
  907469941, 908821767, 910163713, 911495774, 912817946, 914130224, 915432603, 916725080, 918007649, 919280307,
  920543050, 921795873, 923038774, 924271747, 925494789, 926707897, 927911068, 929104297, 930287582, 931460919,
  932624306, 933777739, 934921215, 936054733, 937178288, 938291878, 939395501, 940489155, 941572837, 942646545,
  943710276, 944764030, 945807803, 946841595, 947865403, 948879226, 949883062, 950876910, 951860769, 952834637,
  953798513, 954752396, 955696285, 956630180, 957554080, 958467983, 959371890, 960265800, 961149712, 962023627,
  962887544, 963741464, 964585385, 965419309, 966243235, 967057164, 967861096, 968655032, 969438972, 970212917,
  970976868, 971730826, 972474791, 973208765, 973932749, 974646744, 975350752, 976044773, 976728811, 977402865,
  978066938, 978721032, 979365149, 979999290, 980623458, 981237655, 981841884, 982436146, 983020444, 983594781,
  984159160, 984713583, 985258053, 985792573, 986317146, 986831776, 987336465, 987831217, 988316036, 988790924,
  989255886, 989710925, 990156044, 990591249, 991016543, 991431930, 991837414, 992232999, 992618690, 992994491,
  993360407, 993716443, 994062603, 994398892, 994725315, 995041876, 995348582, 995645437, 995932447, 996209617,
  996476952, 996734458, 996982140, 997220005, 997448058, 997666306, 997874753, 998073407, 998262273, 998441358,
  998610668, 998770210, 998919990, 999060015, 999190291, 999310826, 999421626, 999522698, 999614049, 999695688,
  999767620, 999829853, 999882395, 999925253, 999958434, 999981948, 999995800, 1000000000, 999994555, 999979473,
  999954762, 999920431, 999876488, 999822941, 999759798, 999687069, 999604762, 999512886, 999411449, 999300460,
  999179929, 999049864, 998910274, 998761170, 998602559, 998434452, 998256858, 998069786, 997873247, 997667249,
  997451803, 997226919, 996992606, 996748874, 996495734, 996233196, 995961270, 995679966, 995389296, 995089268,
  994779895, 994461186, 994133152, 993795804, 993449154, 993093211, 992727987, 992353494, 991969741, 991576742,
  991174506, 990763045, 990342371, 989912496, 989473430, 989025187, 988567777, 988101212, 987625505, 987140668,
  986646712, 986143650, 985631494, 985110257, 984579952, 984040589, 983492183, 982934747, 982368291, 981792831,
  981208378, 980614946, 980012548, 979401196, 978780906, 978151688, 977513558, 976866529, 976210613, 975545826,
  974872181, 974189691, 973498370, 972798233, 972089294, 971371567, 970645065, 969909804, 969165798, 968413061,
  967651608, 966881453, 966102612, 965315098, 964518927, 963714114, 962900674, 962078621, 961247972, 960408741,
  959560943, 958704595, 957839711, 956966306, 956084398, 955194000, 954295130, 953387802, 952472032, 951547838,
  950615234, 949674236, 948724862, 947767126, 946801045, 945826637, 944843916, 943852900, 942853605, 941846047,
  940830244, 939806212, 938773967, 937733527, 936684909, 935628129, 934563205, 933490154, 932408992, 931319737,
  930222406, 929117017, 928003586, 926882132, 925752671, 924615222, 923469801, 922316427, 921155117, 919985888,
  918808759, 917623748, 916430871, 915230148, 914021596, 912805233, 911581077, 910349147, 909109459, 907862034,
  906606888, 905344040, 904073508, 902795312, 901509468, 900215995, 898914913, 897606239, 896289992, 894966191,
  893634854, 892296000, 890949647, 889595814, 888234521, 886865785, 885489625, 884106062, 882715112, 881316795,
  879911131, 878498138, 877077834, 875650240, 874215374, 872773255, 871323904, 869867339, 868403579, 866932646,
  865454559, 863969338, 862477003, 860977574, 859471072, 857957517, 856436930, 854909331, 853374742, 851833183,
  850284675, 848729239, 847166897, 845597669, 844021577, 842438643, 840848887, 839252331, 837648998, 836038908,
  834422084, 832798546, 831168318, 829531421, 827887878, 826237709, 824580937, 822917585, 821247675, 819571228,
  817888268, 816198816, 814502895, 812800527, 811091736, 809376542, 807654970, 805927041, 804192778, 802452204,
  800705342, 798952213, 797192841, 795427249, 793655459, 791877493, 790093376, 788303129, 786506776, 784704339,
  782895841, 781081304, 779260753, 777434209, 775601696, 773763236, 771918852, 770068567, 768212404, 766350386,
  764482535, 762608875, 760729428, 758844218, 756953266, 755056596, 753154231, 751246193, 749332505, 747413191,
  745488271, 743557771, 741621711, 739680116, 737733006, 735780406, 733822338, 731858824, 729889887, 727915550,
  725935835, 723950764, 721960361, 719964646, 717963644, 715957376, 713945865, 711929133, 709907202, 707880094,
  705847833, 703810439, 701767935, 699720344, 697667687, 695609986, 693547263, 691479541, 689406841, 687329185,
  685246594, 683159092, 681066699, 678969437, 676867328, 674760393, 672648654, 670532133, 668410851, 666284829,
  664154089, 662018652, 659878539, 657733772, 655584372, 653430360, 651271756, 649108583, 646940861, 644768611,
  642591853, 640410610, 638224900, 636034760, 633840222, 631641321, 629438090, 627230563, 625018772, 622802751,
  620582532, 618358146, 616129628, 613897007, 611660315, 609419585, 607174847, 604926131, 602673469, 600416891,
  598156427, 595892106, 593623959, 591352015, 589076303, 586796852, 584513691, 582226848, 579936352, 577642231,
  575344512, 573043224, 570738394, 568430049, 566118215, 563802921, 561484193, 559162056, 556836537, 554507663,
  552175459, 549839950, 547501163, 545159122, 542813852, 540465378, 538113725, 535758917, 533400979, 531039935,
  528675808, 526308622, 523938400, 521565167, 519188946, 516809758, 514427627, 512042577, 509654628, 507263804,
  504870126, 502473617, 500074298, 497672191, 495267317, 492859699, 490449355, 488036309, 485620580, 483202189,
  480781157, 478357504, 475931249, 473502414, 471071018, 468637081, 466200621, 463761660, 461320215, 458876306,
  456429952, 453981172, 451529984, 449076407, 446620460, 444162160, 441701525, 439238574, 436773325, 434305794,
  431836000, 429363960, 426889692, 424413212, 421934537, 419453685, 416970672, 414485514, 411998229, 409508832,
  407017340, 404523769, 402028135, 399530454, 397030741, 394529013, 392025284, 389519570, 387011887, 384502249,
  381990671, 379477169, 376961757, 374444451, 371925263, 369404210, 366881305, 364356563, 361829997, 359301622,
  356771451, 354239500, 351705780, 349170306, 346633091, 344094149, 341553493, 339011136, 336467091, 333921372,
  331373990, 328824960, 326275930, 323726900, 321177870, 318628840, 316079810, 313530780, 310981750, 308432720,
  305883690, 303334660, 300785630, 298236600, 295687570, 293138540, 290589510, 288040480, 285491450, 282942420,
  280393390, 277844360, 275295330, 272746300, 270197270, 267648240, 265099210, 262550180, 260001150, 257452120,
  254903090, 252354060, 249805030, 247256000, 244706970, 242157940, 239608910, 237059880, 234510850, 231961820,
  229412790, 226863759, 224314728, 221765697, 219216666, 216667635, 214118604, 211569573, 209020542, 206471511,
  203922480, 201373449, 198824418, 196275387, 193726356, 191177325, 188628294, 186079263, 183530232, 180981201,
  178432170, 175883139, 173334108, 170785077, 168236046, 165687015, 163137984, 160588953, 158039922, 155490891,
  152941860, 150392829, 147843798, 145294767, 142745736, 140196705, 137647674, 135098643, 132549612, 130000581,
  127451550, 124902519, 122353488, 119804457, 117255426, 114706395, 112157364, 109608333, 107059302, 104510271,
  101961240, 99412209, 96863178, 94314147, 91765116, 89216085, 86667054, 84118023, 81568992, 79019961,
  76470930, 73921899, 71372868, 68823837, 66274806, 63725775, 61176744, 58627713, 56078682, 53529651,
  50980620, 48431589, 45882558, 43333527, 40784496, 38235465, 35686434, 33137403, 30588372, 28039341,
  25490310, 22941279, 20392248, 17843217, 15294186, 12745155, 10196124, 7647093, 5098062, 2549031,
  0]

private def u130 : List Nat :=
[0, 367147210, 733574914, 1099283113, 1464271807, 1828540996, 2192090679, 2554920857, 2917031530, 3278422699,
  3639094362, 3999046520, 4358279173, 4716792320, 5074585962, 5431660099, 5788014731, 6143649858, 6498565481, 6852761598,
  7206238210, 7558995317, 7911032919, 8262351015, 8612949606, 8962828692, 9311988274, 9660428350, 10008148921, 10355149987,
  10701431548, 11046993604, 11391836155, 11735959201, 12079362742, 12422046779, 12764011310, 13105256336, 13445781857, 13785587873,
  14124674384, 14463041390, 14800688891, 15137616887, 15473825379, 15809314366, 16144083848, 16478133825, 16811464297, 17144075264,
  17475966726, 17807138683, 18137591135, 18467324083, 18796337525, 19124631462, 19452205895, 19779060823, 20105196246, 20430612164,
  20755308577, 21079285485, 21402542889, 21725080787, 22046899180, 22367998068, 22688377451, 23008037329, 23326977702, 23645198570,
  23962699933, 24279481791, 24595544145, 24910886993, 25225510336, 25539414174, 25852598507, 26165063335, 26476808658, 26787834476,
  27098140789, 27407727598, 27716594901, 28024742699, 28332170991, 28638879778, 28944869060, 29250138837, 29554689109, 29858519875,
  30161631136, 30464022893, 30765695143, 31066647888, 31366881128, 31666394862, 31965189091, 32263263815, 32560619033, 32857254746,
  33153170954, 33448367656, 33742844852, 34036602543, 34329640728, 34621959408, 34913558582, 35204438251, 35494598414, 35784039072,
  36072760225, 36360761872, 36648044013, 36934606649, 37220449779, 37505573404, 37789977523, 38073662137, 38356627246, 38638872849,
  38920398948, 39201205540, 39481292627, 39760660209, 40039308285, 40317236856, 40594445922, 40870935482, 41146705537, 41421756087,
  41696087133, 41969698673, 42242590708, 42514763238, 42786216263, 43056949783, 43326963798, 43596258308, 43864833313, 44132688813,
  44399824808, 44666241300, 44931938286, 45196915767, 45461173744, 45724712216, 45987531184, 46249630647, 46511010606, 46771671061,
  47031612011, 47290833457, 47549335400, 47807117837, 48064180770, 48320524199, 48576148124, 48831052545, 49085237462, 49338702874,
  49591448782, 49843475186, 50094782086, 50345369483, 50595237375, 50844385763, 51092814647, 51340524027, 51587513903, 51833784275,
  52079335143, 52324166506, 52568278365, 52811670720, 53054343572, 53296296918, 53537530760, 53778045097, 54017839930, 54256915258,
  54495271082, 54732907401, 54969824216, 55206021526, 55441499331, 55676257631, 55910296427, 56143615717, 56376215502, 56608095781,
  56839256555, 57069697823, 57299419586, 57528421843, 57756704594, 57984267839, 58211111579, 58437235812, 58662640540, 58887325761,
  59111291476, 59334537684, 59557064386, 59778871581, 59999959269, 60220327451, 60439976126, 60658905294, 60877114955, 61094605109,
  61311375755, 61527426895, 61742758527, 61957370651, 62171263268, 62384436378, 62596889980, 62808624075, 63019638662, 63229933742,
  63439509314, 63648365378, 63856501935, 64063918985, 64270616527, 64476594563, 64681853090, 64886392110, 65090211623, 65293311629,
  65495692128, 65697353120, 65898294605, 66098516583, 66298019055, 66496802021, 66694865480, 66892209433, 67088833881, 67284738824,
  67479924261, 67674390192, 67868136618, 68061163540, 68253470957, 68445058870, 68635927279, 68826076184, 69015505586, 69204215484,
  69392205879, 69579476772, 69766028162, 69951860051, 70136972437, 70321365321, 70505038704, 70687992586, 70870226967, 71051741847,
  71232537227, 71412613106, 71591969485, 71770606364, 71948523744, 72125721624, 72302200005, 72477958886, 72652998268, 72827318152,
  73000918536, 73173799421, 73345960807, 73517402693, 73688125080, 73858127968, 74027411357, 74195975247, 74363819637, 74530944527,
  74697349918, 74863035809, 75028002200, 75192249090, 75355776479, 75518584367, 75680672754, 75842041640, 76002691023, 76162620904,
  76321831282, 76480322157, 76638093528, 76795145395, 76951477758, 77107090616, 77261983968, 77416157814, 77569612154, 77722346986,
  77874362311, 78025658128, 78176234436, 78326091235, 78475228524, 78623646302, 78771344570, 78918323326, 79064582570, 79210122301,
  79354942519, 79499043224, 79642424415, 79785086091, 79927028252, 80068250897, 80208754026, 80348537639, 80487601735, 80625946314,
  80763571376, 80900476920, 81036662946, 81172129454, 81306876443, 81440903914, 81574211866, 81706800300, 81838669214, 81969818609,
  82100248486, 82229958844, 82358949683, 82487221004, 82614772807, 82741605092, 82867717860, 82993111111, 83117784846, 83241739065,
  83364973768, 83487488957, 83609284632, 83730360794, 83850717443, 83970354581, 84089272208, 84207470325, 84324948934, 84441708035,
  84557747630, 84673067719, 84787668304, 84901549388, 85014710969, 85127153050, 85238875633, 85349878718, 85460162308, 85569726403,
  85678571006, 85786696118, 85894101740, 86000787874, 86106754521, 86212001683, 86316529362, 86420337559, 86523426275, 86625795512,
  86727445272, 86828375555, 86928586363, 87028077697, 87126849559, 87224901949, 87322234868, 87418848317, 87514742297, 87609916808,
  87704371851, 87798107425, 87891123531, 87983420169, 88074997338, 88165855038, 88255993270, 88345412030, 88434111319, 88522091136,
  88609351479, 88695892347, 88781713738, 88866815650, 88951198082, 89034861032, 89117804497, 89200028475, 89281532964, 89362317961,
  89442383464, 89521729469, 89600355974, 89678262976, 89755450472, 89831918459, 89907666933, 89982695892, 90057005332, 90130595250,
  90203465643, 90275616507, 90347047839, 90417759636, 90487751895, 90557024612, 90625577784, 90693411408, 90760525481, 90826920000,
  90892594962, 90957550365, 91021786205, 91085302480, 91148099188, 91210176327, 91271533894, 91332171887, 91392090305, 91451289146,
  91509768408, 91567528091, 91624568193, 91680888713, 91736489651, 91791371007, 91845532780, 91898974971, 91951697580, 92003700608,
  92054984056, 92105547924, 92155392215, 92204516929, 92252922069, 92300607638, 92347573637, 92393820070, 92439346940, 92484154250,
  92528242004, 92571610205, 92614258858, 92656187968, 92697397539, 92737887576, 92777658085, 92816709071, 92855040540, 92892652497,
  92929544950, 92965717904, 93001171367, 93035905345, 93069919846, 93103214876, 93135790443, 93167646555, 93198783219, 93229200444,
  93258898237, 93287876606, 93316135559, 93343675105, 93370495251, 93396596005, 93421977376, 93446639371, 93470581999, 93493805267,
  93516309182, 93538093752, 93559158985, 93579504887, 93599131464, 93618038723, 93636226670, 93653695310, 93670444648, 93686474688,
  93701785434, 93716376889, 93730249056, 93743401937, 93755835532, 93767549841, 93778544863, 93788820596, 93798377037, 93807214181,
  93815332023, 93822730555, 93829409769, 93835369655, 93840610200, 93845131391, 93848933213, 93852015649, 93854378682, 93856022293,
  93856946463, 93857151172, 93856636398, 93855402120, 93853448317, 93850774966, 93847382044, 93843269530, 93838437400, 93832885633,
  93826614206, 93819623097, 93811912285, 93803481749, 93794331468, 93784461422, 93773871592, 93762561959, 93750532505, 93737783214,
  93724314069, 93710125055, 93695216158, 93679587366, 93663238666, 93646170048, 93628381502, 93609873020, 93590644595, 93570696221,
  93550027894, 93528639611, 93506531370, 93483703171, 93460155015, 93435886904, 93410898843, 93385190837, 93358762893, 93331615020,
  93303747227, 93275159527, 93245851933, 93215824460, 93185077123, 93153609941, 93121422932, 93088516117, 93054889518, 93020543158,
  92985477062, 92949691255, 92913185765, 92875960619, 92838015848, 92799351481, 92759967551, 92719864090, 92679041131, 92637498709,
  92595236860, 92552255619, 92508555023, 92464135110, 92418995918, 92373137485, 92326559851, 92279263055, 92231247136, 92182512134,
  92133058090, 92082885043, 92031993033, 91980382099, 91928052281, 91875003618, 91821236147, 91766749908, 91711544937, 91655621271,
  91598978944, 91541617991, 91483538445, 91424740337, 91365223697, 91304988553, 91244034932, 91182362859, 91119972356, 91056863443,
  90993036138, 90928490456, 90863226409, 90797244006, 90730543253, 90663124153, 90594986704, 90526130902, 90456556738, 90386264199,
  90315253267, 90243523919, 90171076127, 90097909857, 90024025073, 89949421728, 89874099772, 89798059147, 89721299788, 89643821623,
  89565624572, 89486708546, 89407073449, 89326719174, 89245645605, 89163852616, 89081340070, 88998107818, 88914155698, 88829483536,
  88744091144, 88657978317, 88571144835, 88483590459, 88395314970, 88306318165, 88216599860, 88126159885, 88034998090, 87943114337,
  87850508510, 87757180504, 87663130228, 87568357606, 87472862576, 87376645089, 87279705110, 87182042617, 87083657600, 86984550061,
  86884720013, 86784167482, 86682892503, 86580895124, 86478175401, 86374733400, 86270569197, 86165682878, 86060074535, 85953744272,
  85846692198, 85738918430, 85630423093, 85521206319, 85411268247, 85300609021, 85189228791, 85077127713, 84964305949, 84850763663,
  84736501026, 84621518213, 84505815401, 84389392772, 84272250515, 84154388833, 84035807929, 83916508006, 83796489272, 83675751932,
  83554296192, 83432122259, 83309230337, 83185620636, 83061293364, 82936248727, 82810486928, 82684008168, 82556812645, 82428900554,
  82300272086, 82170927428, 82040866763, 81910090269, 81778598120, 81646390483, 81513467522, 81379829392, 81245476244, 81110408223,
  80974625468, 80838128110, 80700916272, 80562990067, 80424349599, 80284994964, 80144926247, 80004143521, 79862646850, 79720436285,
  79577511867, 79433873622, 79289521565, 79144455697, 78998676006, 78852182467, 78704975036, 78557053656, 78408418253, 78259068734,
  78109004992, 77958226898, 77806734308, 77654527055, 77501604953, 77347967796, 77193615354, 77038547375, 76882763584, 76726263680,
  76569047339, 76411114208, 76252463908, 76093096030, 75933010136, 75772205759, 75610682398, 75448439520, 75285476555, 75121792897,
  74957387901, 74792260882, 74626411114, 74459837826, 74292540199, 74124517370, 73955768421, 73786292381, 73616088222, 73445154855,
  73273491126, 73101095812, 72927967617, 72754105167, 72579507003, 72404171573, 72228097226, 72051282202, 71873724618, 71695422457,
  71516373551, 71336575555, 71156025915, 70974726753, 70792680237, 70609888415, 70426353174, 70242076446, 70057060127, 69871306796,
  69684817671, 69497594579, 69309639309, 69120953614, 68931539206, 68741397766, 68550530932, 68358940307, 68166627411, 67973593771,
  67779840878, 67585370185, 67390183106, 67194281018, 66997665211, 66800336987, 66602297608, 66403548299, 66204090244, 66003924542,
  65803052300, 65601474587, 65399192433, 65196206828, 64992518723, 64788129028, 64583038614, 64377248257, 64170758748, 63963570834,
  63755685223, 63547102581, 63337823531, 63127849332, 62917181756, 62705821167, 62493768001, 62281022535, 62067585001, 61853455704,
  61638634785, 61423122339, 61206919146, 60990025202, 60772440455, 60554164805, 60335198103, 60115540153, 59895190706, 59674149596,
  59452416472, 59229990930, 59006872515, 58783060854, 58558555381, 58333355474, 58107460599, 57880870018, 57653583377, 57425599963,
  57196918855, 56967539067, 56737459549, 56506679187, 56275196960, 56043011618, 55810121842, 55576526241, 55342223352, 55107211809,
  54871489995, 54635056216, 54397908694, 54160045837, 53921465836, 53682166395, 53442145548, 53201401140, 52959930747, 52717732162,
  52474802734, 52231140103, 51986741356, 51741603764, 51495724400, 51249100197, 51001727990, 50753604453, 50504726088, 50255089279,
  50004690255, 49753525088, 49501589695, 49248879778, 48995391039, 48741118789, 48486058130, 48230203944, 47973550875, 47716093318,
  47457825403, 47198740970, 46938833557, 46678096373, 46416522360, 46154103961, 45890833203, 45626701658, 45361700397, 45095819939,
  44829050196, 44561380399, 44292799051, 44023293735, 43752851043, 43481456425, 43209093985, 42935746236, 42661393737, 42386014643,
  42109584045, 41832072245, 41554084797, 41275629623, 40996693343, 40717256974, 40437328458, 40156904913, 39876077035, 39594670523,
  39312765664, 39030359445, 38747448814, 38464030675, 38180101891, 37895659279, 37610699614, 37325213719, 37039204184, 36752667639,
  36465600668, 36177999803, 35889861524, 35601176070, 35311946013, 35022167671, 34731837320, 34440951150, 34149498840, 33857482948,
  33564899512, 33271744475, 32978013730, 32683703100, 32388808343, 32093325142, 31797242183, 31500561940, 31203279874, 30905391366,
  30606891716, 30307776143, 30008127552, 29708014323, 29407255117, 29105859546, 28803807331, 28501092971, 28197726254, 27893686092,
  27588966692, 27283657170, 26977656334, 26670958003, 26363555901, 26055443589, 25746614514, 25437061997, 25126796336, 24815793369,
  24504045974, 24191546835, 23878306507, 23564299309, 23249517452, 22933971644, 22617634947, 22300556553, 21982689604, 21664005845,
  21344496270, 21024151601, 20702962342, 20380939603, 20058052473, 19734290670, 19409643654, 19084100544, 18757672652, 18430325963,
  18102048621, 17772828439, 17442687158, 17111595628, 16779488466, 16446406220, 16112322418, 15777199945, 15441064660, 15103856403,
  14765610598, 14426252850, 14085804359, 13744236333, 13401527952, 13057663304, 12712618116, 12366366911, 12018890791, 11670166122,
  11320168405, 10968873915, 10616250341, 10262293647, 9906948502, 9550183076, 9191963812, 8832254976, 8471018374, 8108214225,
  7743798974, 7377727196, 7009949552, 6640424596, 6269080464, 5895855358, 5520682249, 5143487615, 4764190766, 4382703278,
  3998926590, 3612755140, 3224057835, 2832693709, 2438500660, 2041289102, 1640836514, 1236871236, 829061489, 416986808,
  0]

private def c169_out : List Nat :=
[0, 345597982, 690560029, 1034885858, 1378575188, 1721627739, 2064043230, 2405821382, 2746961916, 3087464555,
  3427329021, 3766555038, 4105142330, 4443090621, 4780399637, 5117069105, 5453098751, 5788488303, 6123237489, 6457346038,
  6790813680, 7123640145, 7455825165, 7787368471, 8118269795, 8448528871, 8778145433, 9107119215, 9435449952, 9763137380,
  10090181236, 10416581257, 10742337181, 11067448747, 11391915694, 11715737763, 12038914693, 12361446227, 12683332106, 13004572074,
  13325165873, 13645113248, 13964413944, 14283067706, 14601074281, 14918433415, 15235144856, 15551208352, 15866623652, 16181390506,
  16495508664, 16808977877, 17121797897, 17433968475, 17745489365, 18056360321, 18366581097, 18676151448, 18985071130, 19293339899,
  19600957512, 19907923727, 20214238302, 20519900997, 20824911571, 21129269784, 21432975398, 21736028174, 22038427875, 22340174264,
  22641267104, 22941706160, 23241491197, 23540621981, 23839098278, 24136919856, 24434086482, 24730597924, 25026453952, 25321654335,
  25616198843, 25910087248, 26203319321, 26495894835, 26787813562, 27079075277, 27369679753, 27659626766, 27948916091, 28237547505,
  28525520784, 28812835706, 29099492049, 29385489592, 29670828115, 29955507398, 30239527222, 30522887368, 30805587618, 31087627756,
  31369007564, 31649726827, 31929785329, 32209182856, 32487919194, 32765994129, 33043407449, 33320158941, 33596248395, 33871675599,
  34146440343, 34420542418, 34693981615, 34966757725, 35238870541, 35510319856, 35781105464, 36051227159, 36320684736, 36589477990,
  36857606718, 37125070716, 37391869782, 37658003714, 37923472310, 38188275370, 38452412694, 38715884082, 38978689336, 39240828257,
  39502300647, 39763106310, 40023245049, 40282716668, 40541520973, 40799657768, 41057126860, 41313928055, 41570061161, 41825525985,
  42080322336, 42334450023, 42587908856, 42840698644, 43092819199, 43344270332, 43595051855, 43845163581, 44094605323, 44343376894,
  44591478109, 44838908783, 45085668731, 45331757769, 45577175714, 45821922384, 46065997596, 46309401168, 46552132919, 46794192669,
  47035580238, 47276295447, 47516338116, 47755708068, 47994405125, 48232429110, 48469779846, 48706457157, 48942460868, 49177790804,
  49412446790, 49646428653, 49879736219, 50112369316, 50344327772, 50575611415, 50806220075, 51036153580, 51265411761, 51493994449,
  51721901474, 51949132669, 52175687865, 52401566896, 52626769595, 52851295795, 53075145331, 53298318039, 53520813753, 53742632310,
  53963773546, 54184237299, 54404023406, 54623131706, 54841562037, 55059314239, 55276388151, 55492783614, 55708500469, 55923538557,
  56137897721, 56351577802, 56564578644, 56776900091, 56988541987, 57199504176, 57409786504, 57619388817, 57828310960, 58036552781,
  58244114127, 58450994846, 58657194787, 58862713798, 59067551729, 59271708431, 59475183753, 59677977547, 59880089665, 60081519958,
  60282268280, 60482334483, 60681718422, 60880419950, 61078438923, 61275775196, 61472428625, 61668399066, 61863686376, 62058290413,
  62252211034, 62445448098, 62638001464, 62829870992, 63021056542, 63211557974, 63401375149, 63590507929, 63778956175, 63966719751,
  64153798519, 64340192343, 64525901087, 64710924616, 64895262794, 65078915487, 65261882561, 65444163883, 65625759319, 65806668737,
  65986892004, 66166428989, 66345279561, 66523443589, 66700920942, 66877711491, 67053815106, 67229231658, 67403961019, 67578003060,
  67751357653, 67924024671, 68096003987, 68267295474, 68437899005, 68607814455, 68777041699, 68945580611, 69113431066, 69280592940,
  69447066108, 69612850447, 69777945834, 69942352146, 70106069260, 70269097053, 70431435404, 70593084192, 70754043295, 70914312592,
  71073891963, 71232781287, 71390980445, 71548489318, 71705307786, 71861435731, 72016873035, 72171619580, 72325675248, 72479039922,
  72631713486, 72783695823, 72934986817, 73085586353, 73235494316, 73384710591, 73533235064, 73681067620, 73828208147, 73974656531,
  74120412659, 74265476420, 74409847701, 74553526391, 74696512380, 74838805557, 74980405812, 75121313035, 75261527117, 75401047950,
  75539875425, 75678009435, 75815449872, 75952196630, 76088249602, 76223608683, 76358273767, 76492244750, 76625521527, 76758103994,
  76889992048, 77021185586, 77151684506, 77281488705, 77410598083, 77539012538, 77666731971, 77793756281, 77920085369, 78045719136,
  78170657484, 78294900315, 78418447532, 78541299038, 78663454736, 78784914531, 78905678327, 79025746030, 79145117545, 79263792778,
  79381771637, 79499054028, 79615639859, 79731529038, 79846721473, 79961217074, 80075015750, 80188117411, 80300521967, 80412229329,
  80523239409, 80633552118, 80743167368, 80852085072, 80960305143, 81067827494, 81174652038, 81280778690, 81386207364, 81490937975,
  81594970438, 81698304669, 81800940583, 81902878096, 82004117124, 82104657583, 82204499390, 82303642463, 82402086718, 82499832072,
  82596878443, 82693225748, 82788873905, 82883822831, 82978072444, 83071622662, 83164473403, 83256624584, 83348076122, 83438827935,
  83528879940, 83618232055, 83706884195, 83794836278, 83882088219, 83968639935, 84054491340, 84139642349, 84224092877, 84307842837,
  84390892144, 84473240710, 84554888448, 84635835272, 84716081094, 84795625828, 84874469386, 84952611680, 85030052624, 85106792131,
  85182830115, 85258166489, 85332801167, 85406734063, 85479965091, 85552494167, 85624321206, 85695446124, 85765868837, 85835589262,
  85904607317, 85972922920, 86040535990, 86107446446, 86173654208, 86239159197, 86303961335, 86368060543, 86431456745, 86494149865,
  86556139828, 86617426559, 86678009985, 86737890033, 86797066631, 86855539708, 86913309194, 86970375019, 87026737116, 87082395417,
  87137349857, 87191600369, 87245146890, 87297989356, 87350127705, 87401561876, 87452291808, 87502317442, 87551638719, 87600255582,
  87648167974, 87695375840, 87741879125, 87787677776, 87832771739, 87877160963, 87920845397, 87963824990, 88006099693, 88047669458,
  88088534236, 88128693981, 88168148646, 88206898186, 88244942555, 88282281710, 88318915607, 88354844203, 88390067455, 88424585322,
  88458397762, 88491504735, 88523906199, 88555602115, 88586592443, 88616877143, 88646456176, 88675329502, 88703497083, 88730958880,
  88757714854, 88783764966, 88809109177, 88833747448, 88857679740, 88880906014, 88903426229, 88925240345, 88946348322, 88966750118,
  88986445691, 89005434999, 89023717998, 89041294644, 89058164892, 89074328696, 89089786008, 89104536780, 89118580962, 89131918503,
  89144549349, 89156473447, 89167690739, 89178201168, 89188004673, 89197101192, 89205490661, 89213173011, 89220148174, 89226416076,
  89231976642, 89236829793, 89240975448, 89244413520, 89247143921, 89249166557, 89250481330, 89251088139, 89250986877, 89250177431,
  89248659685, 89246433515, 89243498792, 89239855380, 89235503135, 89230441907, 89224671536, 89218191876, 89211002795, 89203104178,
  89194495921, 89185177934, 89175150136, 89164412461, 89152964851, 89140807262, 89127939660, 89114362022, 89100074336, 89085076600,
  89069368822, 89052951021, 89035823225, 89017985472, 88999437810, 88980180295, 88960212994, 88939535981, 88918149340, 88896053162,
  88873247549, 88849732610, 88825508464, 88800575236, 88774933059, 88748582074, 88721522429, 88693754278, 88665277784, 88636093116,
  88606200448, 88575599962, 88544291846, 88512276294, 88479553506, 88446123688, 88411987050, 88377143810, 88341594190, 88305338417,
  88268376723, 88230709345, 88192336526, 88153258513, 88113475555, 88072987907, 88031795827, 87989899578, 87947299425, 87903995637,
  87859988487, 87815278250, 87769865205, 87723749633, 87676931819, 87629412049, 87581190613, 87532267801, 87482643906, 87432319224,
  87381294051, 87329568685, 87277143425, 87224018573, 87170194429, 87115671297, 87060449480, 87004529281, 86947911005, 86890594956,
  86832581439, 86773870757, 86714463215, 86654359116, 86593558763, 86532062459, 86469870507, 86406983216, 86343400893, 86279123843,
  86214152369, 86148486772, 86082127350, 86015074398, 85947328209, 85878889076, 85809757288, 85739933130, 85669416885, 85598208830,
  85526309239, 85453718381, 85380436522, 85306463922, 85231800837, 85156447517, 85080404208, 85003671151, 84926248579, 84848136721,
  84769335800, 84689846034, 84609667635, 84528800808, 84447245750, 84365002652, 84282071696, 84198453058, 84114146904, 84029153393,
  83943472674, 83857104887, 83770050165, 83682308630, 83593880393, 83504765557, 83414964214, 83324476446, 83233302322, 83141441901,
  83048895230, 82955662342, 82861743259, 82767137990, 82671846530, 82575868860, 82479204947, 82381854743, 82283818184, 82185095191,
  82085685669, 81985589505, 81884806569, 81783336712, 81681179768, 81578335549, 81474803849, 81370584441, 81265677075, 81160081480,
  81053797360, 80946824395, 80839162239, 80730810520, 80621768837, 80512036761, 80401613831, 80290499556, 80178693410, 80066194831,
  79953003221, 79839117942, 79724538314, 79609263613, 79493293066, 79376625851, 79259261091, 79141197850, 79022435129, 78902971858,
  78782806892, 78661938999, 78540366852, 78418089015, 78295103917, 78171413439, 78047019803, 77921925380, 77796131969, 77669641347,
  77542455244, 77414575394, 77286003511, 77156741287, 77026790392, 76896152450, 76764829090, 76632821919, 76500132523, 76366762466,
  76232713265, 76097986389, 75962583339, 75826505651, 75689754727, 75552331923, 75414238684, 75275476405, 75136046488, 74995950456,
  74855189610, 74713765201, 74571678489, 74428930769, 74285523256, 74141457145, 73996733608, 73851353795, 73705318836, 73558629868,
  73411288006, 73263294314, 73114649833, 72965355613, 72815412682, 72664822109, 72513584878, 72361701854, 72209173944, 72056002032,
  71902187535, 71747730829, 71592632763, 71436894164, 71280515835, 71123498556, 70965843084, 70807550152, 70648620471, 70489054693,
  70328853481, 70168017474, 70006547288, 69844443513, 69681706716, 69518337403, 69354336092, 69189703276, 69024439422, 68858544974,
  68692020310, 68524865822, 68357081876, 68188668812, 68019626943, 67849956556, 67679657911, 67508731241, 67337176711, 67164994499,
  66992184755, 66818747601, 66644683131, 66469991409, 66294672990, 66118728831, 65942158808, 65764962856, 65587140791, 65408692396,
  65229617514, 65049915865, 64869587134, 64688631538, 64507048691, 64324838175, 64141999536, 63958532285, 63774435897, 63589709811,
  63404353529, 63218366414, 63031747790, 62844496943, 62656613223, 62468095835, 62278943940, 62089156768, 61898733395, 61707673192,
  61515975257, 61323638527, 61130661891, 60937044190, 60742784215, 60547880831, 60352332725, 60156138532, 59959296833, 59761806152,
  59563665089, 59364872051, 59165425384, 58965323371, 58764564435, 58563146834, 58361068452, 58158327422, 57954921734, 57750849169,
  57546107674, 57340694852, 57134608530, 56927846108, 56720405125, 56512282965, 56303476905, 56093984142, 55883801747, 55672926657,
  55461355715, 55249085642, 55036113035, 54822434368, 54608045947, 54392944074, 54177124745, 53960583792, 53743316872, 53525319456,
  53306586815, 53087114013, 52866895884, 52645927024, 52424201768, 52201714238, 51978458166, 51754426953, 51529613642, 51304010881,
  51077610883, 50850405381, 50622385573, 50393542082, 50163864808, 49933342872, 49701964497, 49469716847, 49236585838, 49002555847,
  48767609361, 48531726439, 48294883049, 48057650118, 47820087485, 47582222395, 47343960428, 47105299781, 46866234365, 46626766606,
  46386894643, 46146616597, 45905930567, 45664830246, 45423318085, 45181392124, 44939050380, 44696290852, 44453106995, 44209492178,
  43965453445, 43720997922, 43476104997, 43230767812, 42985002915, 42738803413, 42492171846, 42245129904, 41997641811, 41749700423,
  41501308231, 41252472664, 41003181516, 40753432357, 40503222718, 40252550122, 40001412050, 39749811055, 39497744589, 39245204898,
  38992189326, 38738700461, 38484735614, 38230302706, 37975388354, 37719973571, 37464066297, 37207663648, 36950856316, 36693469998,
  36435584977, 36177198239, 35918306727, 35658907344, 35398996948, 35138572354, 34877630332, 34616161705, 34354169056, 34091649014,
  33828598158, 33565013018, 33300890070, 33036219549, 32771004023, 32505239807, 32238923172, 31972050306, 31704610882, 31436607456,
  31168036059, 30898892632, 30629173062, 30358873169, 30087988706, 29816515351, 29544441786, 29271770479, 28998496887, 28724616386,
  28450124271, 28175015756, 27899373741, 27623266599, 27346512985, 27069122506, 26791074878, 26512364594, 26233001435, 25952964307,
  25672247410, 25390939854, 25108940440, 24826242980, 24542841190, 24258728627, 23973898726, 23688344803, 23402077147, 23115071588,
  22827320996, 22538818046, 22249573284, 21959561020, 21668773455, 21377221288, 21084877571, 20791791486, 20497916164, 20203223338,
  19907703992, 19611348836, 19314148362, 19016113667, 18717213826, 18417438545, 18116777269, 17815219104, 17512775346, 17209411965,
  16905117089, 16599878513, 16293717961, 15986606264, 15678478021, 15369373760, 15059266987, 14748120567, 14435960335, 14122726108,
  13808453285, 13493067444, 13176589759, 12858991409, 12540251541, 12220354213, 11899275117, 11576988740, 11253476146, 10928713660,
  10602676739, 10275341613, 9946675921, 9616675574, 9285285184, 8952472861, 8618204981, 8282445738, 7945156860, 7606298482,
  7265826956, 6923696754, 6579858424, 6234270394, 5886860661, 5537567267, 5186323005, 4833054149, 4477679773, 4120111176,
  3760249472, 3397988709, 3033197315, 2665733729, 2295435080, 1922110760, 1545536815, 1165439437, 781483265, 393240671,
  0]

private def c170_m0 : List Nat :=
[0, 311472494, 622341056, 932605630, 1242266159, 1551322587, 1859774858, 2167622916, 2474866704, 2781506167,
  3087541249, 3392971895, 3697798049, 4002019656, 4305636661, 4608649009, 4911056645, 5212859514, 5514057562, 5814650734,
  6114638976, 6414022233, 6712800452, 7010973578, 7308541558, 7605504339, 7901861866, 8197614087, 8492760948, 8787302396,
  9081238378, 9374568841, 9667293733, 9959413001, 10250926592, 10541834455, 10832136537, 11121832786, 11410923150, 11699407577,
  11987286016, 12274558416, 12561224725, 12847284892, 13132738865, 13417586594, 13701828028, 13985463116, 14268491808, 14550914054,
  14832729803, 15113939005, 15394541610, 15674537569, 15953926831, 16232709347, 16510885068, 16788453944, 17065415927, 17341770967,
  17617519015, 17892660023, 18167193942, 18441120724, 18714440320, 18987152683, 19259257764, 19530755516, 19801645890, 20071928840,
  20341604318, 20610672276, 20879132668, 21146985446, 21414230564, 21680867975, 21946897633, 22212319492, 22477133505, 22741339626,
  23004937809, 23267928009, 23530310180, 23792084276, 24053250253, 24313808065, 24573757668, 24833099016, 25091832065, 25349956771,
  25607473090, 25864380977, 26120680388, 26376371280, 26631453609, 26885927332, 27139792405, 27393048786, 27645696431, 27897735298,
  28149165344, 28399986527, 28650198805, 28899802136, 29148796478, 29397181789, 29644958028, 29892125153, 30138683124, 30384631899,
  30629971438, 30874701700, 31118822645, 31362334233, 31605236423, 31847529176, 32089212453, 32330286213, 32570750418, 32810605029,
  33049850007, 33288485313, 33526510909, 33763926756, 34000732817, 34236929053, 34472515427, 34707491902, 34941858440, 35175615004,
  35408761558, 35641298064, 35873224486, 36104540788, 36335246934, 36565342888, 36794828615, 37023704078, 37251969243, 37479624074,
  37706668537, 37933102597, 38158926220, 38384139371, 38608742016, 38832734121, 39056115653, 39278886578, 39501046863, 39722596474,
  39943535379, 40163863545, 40383580940, 40602687531, 40821183286, 41039068173, 41256342160, 41473005216, 41689057309, 41904498408,
  42119328482, 42333547500, 42547155432, 42760152247, 42972537914, 43184312404, 43395475686, 43606027730, 43815968507, 44025297987,
  44234016141, 44442122939, 44649618352, 44856502351, 45062774908, 45268435993, 45473485578, 45677923635, 45881750135, 46084965050,
  46287568351, 46489560011, 46690940001, 46891708294, 47091864862, 47291409677, 47490342712, 47688663939, 47886373331, 48083470860,
  48279956499, 48475830221, 48671091999, 48865741807, 49059779617, 49253205403, 49446019138, 49638220795, 49829810348, 50020787771,
  50211153037, 50400906120, 50590046995, 50778575635, 50966492015, 51153796109, 51340487891, 51526567336, 51712034419, 51896889114,
  52081131397, 52264761242, 52447778625, 52630183521, 52811975906, 52993155755, 53173723044, 53353677749, 53533019846, 53711749312,
  53889866123, 54067370255, 54244261686, 54420540392, 54596206350, 54771259538, 54945699934, 55119527515, 55292742259, 55465344144,
  55637333148, 55808709250, 55979472429, 56149622664, 56319159934, 56488084219, 56656395498, 56824093751, 56991178958, 57157651100,
  57323510157, 57488756110, 57653388941, 57817408630, 57980815160, 58143608512, 58305788669, 58467355613, 58628309326, 58788649792,
  58948376994, 59107490916, 59265991541, 59423878854, 59581152839, 59737813481, 59893860764, 60049294675, 60204115199, 60358322321,
  60511916028, 60664896307, 60817263144, 60969016527, 61120156443, 61270682880, 61420595826, 61569895270, 61718581200, 61866653605,
  62014112475, 62160957799, 62307189567, 62452807770, 62597812399, 62742203444, 62885980897, 63029144749, 63171694992, 63313631619,
  63454954621, 63595663992, 63735759725, 63875241814, 64014110252, 64152365033, 64290006152, 64427033603, 64563447382, 64699247483,
  64834433902, 64969006635, 65102965678, 65236311027, 65369042679, 65501160631, 65632664879, 65763555422, 65893832256, 66023495380,
  66152544791, 66280980488, 66408802469, 66536010733, 66662605279, 66788586106, 66913953213, 67038706599, 67162846264, 67286372207,
  67409284429, 67531582929, 67653267707, 67774338763, 67894796097, 68014639710, 68133869602, 68252485773, 68370488223, 68487876953,
  68604651963, 68720813253, 68836360824, 68951294676, 69065614808, 69179321221, 69292413915, 69404892889, 69516758142, 69628009675,
  69738647486, 69848671574, 69958081937, 70066878574, 70175061482, 70282630659, 70389586103, 70495927810, 70601655776, 70706769997,
  70811270468, 70915157184, 71018430138, 71121089325, 71223134736, 71324566364, 71425384199, 71525588233, 71625178455, 71724154856,
  71822517425, 71920266151, 72017401023, 72113922029, 72209829158, 72305122399, 72399801739, 72493867167, 72587318672, 72680156241,
  72772379863, 72863989526, 72954985219, 73045366931, 73135134651, 73224288368, 73312828072, 73400753753, 73488065402, 73574763009,
  73660846565, 73746316062, 73831171492, 73915412848, 73999040123, 74082053311, 74164452406, 74246237403, 74327408297, 74407965085,
  74487907764, 74567236331, 74645950784, 74724051123, 74801537347, 74878409456, 74954667452, 75030311337, 75105341114, 75179756786,
  75253558358, 75326745834, 75399319221, 75471278526, 75542623757, 75613354922, 75683472031, 75752975093, 75821864121, 75890139126,
  75957800121, 76024847120, 76091280137, 76157099188, 76222304290, 76286895460, 76350872716, 76414236077, 76476985563, 76539121194,
  76600642992, 76661550980, 76721845181, 76781525619, 76840592318, 76899045305, 76956884606, 77014110248, 77070722260, 77126720670,
  77182105508, 77236876804, 77291034590, 77344578897, 77397509757, 77449827204, 77501531272, 77552621995, 77603099408, 77652963547,
  77702214449, 77750852150, 77798876688, 77846288102, 77893086430, 77939271711, 77984843985, 78029803292, 78074149672, 78117883167,
  78161003817, 78203511664, 78245406750, 78286689117, 78327358807, 78367415862, 78406860325, 78445692238, 78483911645, 78521518587,
  78558513108, 78594895250, 78630665056, 78665822567, 78700367826, 78734300875, 78767621756, 78800330510, 78832427177, 78863911798,
  78894784413, 78925045061, 78954693781, 78983730611, 79012155588, 79039968749, 79067170130, 79093759765, 79119737689, 79145103934,
  79169858531, 79194001511, 79217532904, 79240452737, 79262761037, 79284457829, 79305543136, 79326016980, 79345879381, 79365130358,
  79383769926, 79401798101, 79419214894, 79436020316, 79452214374, 79467797073, 79482768417, 79497128406, 79510877037, 79524014305,
  79536540201, 79548454714, 79559757829, 79570449528, 79580529789, 79589998587, 79598855892, 79607101671, 79614735886, 79621758495,
  79628169451, 79633968703, 79639156194, 79643731861, 79647695637, 79651047449, 79653787217, 79655914854, 79657430267, 79658333356,
  79658624012, 79658302119, 79657367551, 79655820174, 79653659862, 79650886498, 79647499977, 79643500205, 79638887098, 79633660580,
  79627820583, 79621367046, 79614299917, 79606619152, 79598324714, 79589416574, 79579894710, 79569759107, 79559009757, 79547646660,
  79535669820, 79523079250, 79509874968, 79496056999, 79481625373, 79466580127, 79450921303, 79434648949, 79417763118, 79400263871,
  79382151272, 79363425392, 79344086305, 79324134091, 79303568834, 79282390622, 79260599549, 79238195711, 79215179209, 79191550148,
  79167308637, 79142454788, 79116988717, 79090910543, 79064220388, 79036918378, 79009004643, 78980479313, 78951342523, 78921594409,
  78891235113, 78860264776, 78828683542, 78796491556, 78763688966, 78730275922, 78696252575, 78661619078, 78626375584, 78590522249,
  78554059230, 78516986683, 78479304767, 78441013641, 78402113465, 78362604398, 78322486601, 78281760234, 78240425457, 78198482431,
  78155931316, 78112772271, 78069005456, 78024631028, 77979649146, 77934059966, 77887863645, 77841060336, 77793650193, 77745633367,
  77697010008, 77647780264, 77597944281, 77547502204, 77496454177, 77444800348, 77392540862, 77339675862, 77286205486, 77232129869,
  77177449143, 77122163437, 77066272874, 77009777576, 76952677663, 76894973248, 76836664440, 76777751343, 76718234056, 76658112673,
  76597387283, 76536057968, 76474124806, 76411587868, 76348447219, 76284702919, 76220355020, 76155403568, 76089848603, 76023690159,
  75956928262, 75889562933, 75821594182, 75753022013, 75683846421, 75614067393, 75543684907, 75472698932, 75401109427, 75328916342,
  75256119618, 75182719185, 75108714963, 75034106862, 74958894780, 74883078606, 74806658215, 74729633471, 74652004225, 74573770316,
  74494931571, 74415487801, 74335438805, 74254784368, 74173524259, 74091658233, 74009186028, 73926107368, 73842421958, 73758129488,
  73673229629, 73587722033, 73501606334, 73414882147, 73327549065, 73239606661, 73151054487, 73061892071, 72972118918, 72881734509,
  72790738297, 72699129711, 72606908150, 72514072985, 72420623556, 72326559172, 72231879107, 72136582602, 72040668858, 71944137039,
  71846986266, 71749215616, 71650824119, 71551810755, 71452174450, 71351914071, 71251028423, 71149516241, 71047376185, 70944606829,
  70841206653, 70737174029, 70632507195, 70527207601, 70421276678, 70314716200, 70207528091, 70099713709, 69991274392, 69882211436,
  69772526142, 69662219793, 69551293654, 69439748971, 69327586945, 69214808785, 69101415682, 68987408806, 68872789311, 68757558304,
  68641716848, 68525266039, 68408207011, 68290540768, 68172268269, 68053390564, 67933908656, 67813823558, 67693136404, 67571848112,
  67449959551, 67327471600, 67204385177, 67080701123, 66956420258, 66831543385, 66706071287, 66580004726, 66453344477, 66326091293,
  66198245879, 66069808919, 65940781109, 65811163125, 65680955684, 65550159423, 65418774861, 65286802561, 65154243067, 65021097453,
  64887365761, 64753048504, 64618146176, 64482659249, 64346588174, 64209933382, 64072695282, 63934874261, 63796470650, 63657484794,
  63517917016, 63377767616, 63237036873, 63095725042, 62953832321, 62811358921, 62668305030, 62524670814, 62380456414, 62235661910,
  62090287397, 61944332945, 61797798602, 61650684389, 61502990303, 61354716317, 61205862379, 61056428368, 60906414181, 60755819688,
  60604644733, 60452889132, 60300552675, 60147635640, 59994138707, 59840061484, 59685403638, 59530164719, 59374344247, 59217941803,
  59060956845, 58903388801, 58745237627, 58586502683, 58427183297, 58267278764, 58106788345, 57945711266, 57784046720, 57621793964,
  57458952117, 57295520262, 57131497444, 56966882775, 56801675223, 56635873714, 56469477244, 56302484658, 56134895094, 55966707422,
  55797920351, 55628532546, 55458542623, 55287949152, 55116750776, 54944945964, 54772533134, 54599510651, 54425876825, 54251630042,
  54076768499, 53901290333, 53725193620, 53548476575, 53371137251, 53193173330, 53014582745, 52835363284, 52655512532, 52475028238,
  52293907811, 52112148884, 51929748665, 51746704505, 51563013599, 51378673036, 51193679830, 51008030868, 50821722906, 50634752607,
  50447116515, 50258811050, 50069832512, 49880177034, 49689840748, 49498819481, 49307108898, 49114704492, 48921601571, 48727795247,
  48533280425, 48338051783, 48142103764, 47945430551, 47748026118, 47549884050, 47350997606, 47151359688, 46950962808, 46749799045,
  46547860003, 46345136753, 46141619797, 45937298917, 45732163123, 45526200532, 45319398210, 45111741980, 44903216140, 44693803106,
  44483482883, 44272231406, 44060592128, 43848563309, 43636204788, 43423543811, 43210485957, 42997029423, 42783168120, 42568904473,
  42354236623, 42139162690, 41923680773, 41707784565, 41491476517, 41274754668, 41057617037, 40840061622, 40622081877, 40403671173,
  40184836552, 39965585141, 39745896329, 39525763257, 39305202472, 39084207083, 38862779629, 38640941799, 38418657818, 38195920542,
  37972732463, 37749101008, 37525013972, 37300468925, 37075463399, 36849994916, 36624060956, 36397664074, 36170801720, 35943466141,
  35715654681, 35487369928, 35258609194, 35029380398, 34799670159, 34569459489, 34338756328, 34107557791, 33875954572, 33643772367,
  33411091459, 33177908833, 32944221434, 32710026163, 32475319879, 32240099397, 32004361488, 31768096973, 31531308437, 31293992508,
  31056145765, 30817764738, 30578845903, 30339379494, 30099368081, 29858807978, 29617695456, 29376026702, 29133791391, 28890992078,
  28647624794, 28403685480, 28159170023, 27914074243, 27668393892, 27422124650, 27175255198, 26927788004, 26679718525, 26431042137,
  26181754135, 25931849732, 25681411829, 25430508799, 25178959298, 24926772932, 24673929416, 24420423245, 24166264199, 23911431183,
  23655918398, 23399814955, 23143019653, 22885526305, 22627328628, 22368420177, 22108794389, 21848444579, 21587381036, 21325579590,
  21063033111, 20799734273, 20535693623, 20270885472, 20005302020, 19738953966, 19471814362, 19203932390, 18935261181, 18665772468,
  18395457235, 18124306192, 17852309830, 17579479247, 17305783519, 17031212351, 16755755188, 16479401136, 16202161491, 15924002223,
  15644911460, 15364876996, 15083920556, 14802012972, 14519088841, 14235188692, 13950286032, 13664343724, 13377387605, 13089357491,
  12800288781, 12510107053, 12218833481, 11926439244, 11632903489, 11338210273, 11042335290, 10745253025, 10446944543, 10147386170,
  9846553362, 9544422348, 9240960768, 8936164533, 8629978256, 8322370046, 8013306279, 7702751149, 7390666384, 7077012118,
  6761744704, 6444818614, 6126184397, 5805800480, 5483594859, 5159505578, 4833465429, 4505400686, 4175230423, 3842865939,
  3508208347, 3171151697, 2831564416, 2489304942, 2144210406, 1796090198, 1444720366, 1089827100, 731075040, 368036558,
  0]

private def c170_out : List Nat :=
[0, 307353989, 614108557, 920263683, 1225819346, 1530775524, 1835132196, 2138889341, 2442046937, 2744604963,
  3046563399, 3347922223, 3648681414, 3948840951, 4248400813, 4547360979, 4845721429, 5143482142, 5440643097, 5737204273,
  6033165650, 6328527208, 6623288926, 6917450783, 7211012759, 7503974834, 7796336987, 8088099198, 8379261447, 8669823714,
  8959785979, 9249148221, 9537910421, 9826072558, 10113634613, 10400596566, 10686958397, 10972720086, 11257881613, 11542442959,
  11826404104, 12109765029, 12392525714, 12674686139, 12956246285, 13237206133, 13517565663, 13797324856, 14076483693, 14355042154,
  14633000220, 14910357872, 15187115091, 15463271858, 15738828154, 16013783959, 16288139255, 16561894024, 16835048246, 17107601902,
  17379554974, 17650907443, 17921659291, 18191810498, 18461361047, 18730310919, 18998660095, 19266408557, 19533556287, 19800103266,
  20066049476, 20331394899, 20596139517, 20860283312, 21123826266, 21386768360, 21649109577, 21910849899, 22171989309, 22432527788,
  22692465319, 22951801884, 23210537466, 23468672047, 23726205610, 23983138138, 24239469613, 24495200017, 24750329334, 25004857547,
  25258784638, 25512110591, 25764835388, 26016959013, 26268481449, 26519402679, 26769722687, 27019441456, 27268558969, 27517075211,
  27764990164, 28012303813, 28259016141, 28505127132, 28750636770, 28995545040, 29239851925, 29483557409, 29726661477, 29969164113,
  30211065302, 30452365028, 30693063276, 30933160030, 31172655275, 31411548996, 31649841178, 31887531806, 32124620866, 32361108342,
  32596994220, 32832278485, 33066961122, 33301042117, 33534521456, 33767399125, 33999675109, 34231349395, 34462421968, 34692892814,
  34922761920, 35152029272, 35380694857, 35608758661, 35836220670, 36063080871, 36289339251, 36514995797, 36740050496, 36964503335,
  37188354301, 37411603381, 37634250563, 37856295834, 38077739182, 38298580594, 38518820058, 38738457561, 38957493092, 39175926638,
  39393758188, 39610987730, 39827615252, 40043640742, 40259064188, 40473885579, 40688104904, 40901722151, 41114737309, 41327150367,
  41538961313, 41750170136, 41960776826, 42170781371, 42380183760, 42588983983, 42797182029, 43004777887, 43211771546, 43418162995,
  43623952224, 43829139223, 44033723980, 44237706486, 44441086729, 44643864700, 44846040387, 45047613781, 45248584870, 45448953645,
  45648720094, 45847884208, 46046445976, 46244405387, 46441762431, 46638517097, 46834669375, 47030219255, 47225166725, 47419511775,
  47613254395, 47806394574, 47998932301, 48190867566, 48382200358, 48572930667, 48763058481, 48952583790, 49141506584, 49329826851,
  49517544581, 49704659764, 49891172388, 50077082443, 50262389918, 50447094803, 50631197086, 50814696757, 50997593806, 51179888222,
  51361579994, 51542669111, 51723155563, 51903039339, 52082320429, 52260998823, 52439074510, 52616547479, 52793417720, 52969685223,
  53145349978, 53320411974, 53494871202, 53668727651, 53841981311, 54014632173, 54186680226, 54358125461, 54528967869, 54699207439,
  54868844163, 55037878030, 55206309032, 55374137160, 55541362404, 55707984756, 55874004206, 56039420746, 56204234368, 56368445063,
  56532052823, 56695057639, 56857459504, 57019258410, 57180454349, 57341047314, 57501037297, 57660424291, 57819208289, 57977389283,
  58134967268, 58291942236, 58448314182, 58604083099, 58759248980, 58913811821, 59067771615, 59221128357, 59373882042, 59526032664,
  59677580219, 59828524702, 59978866108, 60128604433, 60277739673, 60426271825, 60574200884, 60721526847, 60868249710, 61014369471,
  61159886127, 61304799674, 61449110111, 61592817435, 61735921644, 61878422737, 62020320711, 62161615565, 62302307298, 62442395909,
  62581881398, 62720763763, 62859043004, 62996719121, 63133792114, 63270261983, 63406128728, 63541392350, 63676052849, 63810110227,
  63943564484, 64076415622, 64208663642, 64340308545, 64471350333, 64601789008, 64731624572, 64860857028, 64989486377, 65117512622,
  65244935765, 65371755809, 65497972756, 65623586609, 65748597371, 65873005046, 65996809636, 66120011144, 66242609573, 66364604926,
  66485997206, 66606786417, 66726972562, 66846555643, 66965535664, 67083912628, 67201686538, 67318857397, 67435425208, 67551389973,
  67666751696, 67781510378, 67895666022, 68009218630, 68122168204, 68234514746, 68346258257, 68457398739, 68567936193, 68677870619,
  68787202018, 68895930389, 69004055732, 69111578047, 69218497332, 69324813586, 69430526806, 69535636990, 69640144134, 69744048234,
  69847349286, 69950047285, 70052142225, 70153634099, 70254522899, 70354808617, 70454491244, 70553570771, 70652047187, 70749920481,
  70847190642, 70943857658, 71039921517, 71135382207, 71230239715, 71324494028, 71418145133, 71511193017, 71603637667, 71695479069,
  71786717210, 71877352076, 71967383654, 72056811931, 72145636894, 72233858530, 72321476826, 72408491770, 72494903350, 72580711553,
  72665916368, 72750517784, 72834515789, 72917910374, 73000701528, 73082889242, 73164473506, 73245454312, 73325831652, 73405605518,
  73484775904, 73563342803, 73641306209, 73718666117, 73795422522, 73871575421, 73947124810, 74022070686, 74096413048, 74170151895,
  74243287226, 74315819041, 74387747341, 74459072128, 74529793404, 74599911173, 74669425438, 74738336204, 74806643477, 74874347262,
  74941447567, 75007944400, 75073837769, 75139127683, 75203814153, 75267897189, 75331376803, 75394253007, 75456525814, 75518195239,
  75579261296, 75639724000, 75699583368, 75758839416, 75817492162, 75875541624, 75932987821, 75989830773, 76046070501, 76101707025,
  76156740367, 76211170549, 76264997595, 76318221528, 76370842372, 76422860152, 76474274893, 76525086621, 76575295363, 76624901146,
  76673903997, 76722303945, 76770101018, 76817295246, 76863886657, 76909875282, 76955261151, 77000044294, 77044224743, 77087802529,
  77130777683, 77173150237, 77214920222, 77256087671, 77296652616, 77336615089, 77375975123, 77414732749, 77452888000, 77490440908,
  77527391506, 77563739825, 77599485897, 77634629753, 77669171425, 77703110944, 77736448340, 77769183643, 77801316883, 77832848089,
  77863777289, 77894104512, 77923829784, 77952953133, 77981474583, 78009394160, 78036711887, 78063427788, 78089541884, 78115054196,
  78139964743, 78164273544, 78187980616, 78211085974, 78233589633, 78255491605, 78276791901, 78297490530, 78317587499, 78337082815,
  78355976480, 78374268496, 78391958863, 78409047577, 78425534634, 78441420025, 78456703740, 78471385766, 78485466087, 78498944685,
  78511821537, 78524096619, 78535769902, 78546841354, 78557310940, 78567178621, 78576444353, 78585108090, 78593169779, 78600629364,
  78607486785, 78613741976, 78619394866, 78624445378, 78628893431, 78632738937, 78635981801, 78638621923, 78640659196, 78642093504,
  78642924724, 78643152725, 78642777367, 78641798500, 78640215984, 78638029687, 78635239488, 78631845280, 78627846961, 78623244440,
  78618037634, 78612226466, 78605810868, 78598790779, 78591166147, 78582936926, 78574103077, 78564664569, 78554621377, 78543973484,
  78532720878, 78520863554, 78508401513, 78495334762, 78481663315, 78467387190, 78452506412, 78437021012, 78420931025, 78404236493,
  78386937463, 78369033987, 78350526121, 78331413927, 78311697470, 78291376821, 78270452054, 78248923247, 78226790483, 78204053847,
  78180713429, 78156769323, 78132221625, 78107070435, 78081315856, 78054957995, 78027996962, 78000432868, 77972265828, 77943495959,
  77914123384, 77884148224, 77853570602, 77822390645, 77790608481, 77758224239, 77725238050, 77691650047, 77657460364, 77622669136,
  77587276500, 77551282592, 77514687550, 77477491514, 77439694622, 77401297014, 77362298829, 77322700208, 77282501290, 77241702215,
  77200303122, 77158304151, 77115705440, 77072507126, 77028709346, 76984312237, 76939315933, 76893720568, 76847526274, 76800733182,
  76753341420, 76705351116, 76656762395, 76607575380, 76557790195, 76507406966, 76456425818, 76404846872, 76352670245, 76299896052,
  76246524403, 76192555404, 76137989159, 76082825769, 76027065331, 75970707938, 75913753678, 75856202633, 75798054881, 75739310495,
  75679969542, 75620032084, 75559498176, 75498367869, 75436641206, 75374318226, 75311398960, 75247883432, 75183771661, 75119063659,
  75053759432, 74987858978, 74921362287, 74854269342, 74786580115, 74718294573, 74649412672, 74579934360, 74509859575, 74439188246,
  74367920291, 74296055620, 74223594132, 74150535715, 74076880246, 74002627592, 73927777608, 73852330136, 73776285007, 73699642037,
  73622401032, 73544561783, 73466124068, 73387087649, 73307452275, 73227217680, 73146383581, 73064949680, 72982915663, 72900281197,
  72817045932, 72733209500, 72648771513, 72563731565, 72478089229, 72391844057, 72304995579, 72217543303, 72129486713, 72040825269,
  71951558404, 71861685524, 71771206009, 71680119209, 71588424443, 71496120999, 71403208131, 71309685059, 71215550964, 71120804988,
  71025446232, 70929473753, 70832886560, 70735683613, 70637863817, 70539426020, 70440369005, 70340691487, 70240392105, 70139469414,
  70037921873, 69935747833, 69832945514, 69729516329, 69625461675, 69520783292, 69415483069, 69309562330, 69203022380, 69095864480,
  68988089899, 68879699886, 68770695673, 68661078472, 68550849453, 68440009792, 68328560647, 68216503157, 68103838443, 67990567581,
  67876691602, 67762211571, 67647128590, 67531443633, 67415157628, 67298271594, 67180786504, 67062703341, 66944023208, 66824746993,
  66704875536, 66584409686, 66463350332, 66341698285, 66219454338, 66096619263, 65973193814, 65849178726, 65724574745, 65599382596,
  65473602955, 65347236480, 65220283838, 65092745677, 64964622688, 64835915479, 64706624543, 64576750417, 64446293617, 64315255190,
  64183635152, 64051433991, 63918652173, 63785290145, 63651348333, 63516827141, 63381726952, 63246048129, 63109790978, 62972955818,
  62835542947, 62697552640, 62558985152, 62419840714, 62280119499, 62139821694, 61998947463, 61857496947, 61715470264, 61572867471,
  61429688639, 61285933815, 61141603023, 60996696262, 60851213506, 60705154704, 60558519782, 60411308597, 60263521023, 60115156908,
  59966216073, 59816698312, 59666603394, 59515931575, 59364683513, 59212858795, 59060457067, 58907477857, 58753920664, 58599785048,
  58445070446, 58289776266, 58133902442, 57977448315, 57820413192, 57662796347, 57504597021, 57345814421, 57186447720, 57026496154,
  56865958823, 56704834791, 56543123083, 56380822792, 56217932866, 56054452213, 55890379809, 55725714480, 55560455346, 55394601258,
  55228150907, 55061102939, 54893455952, 54725208497, 54556359199, 54386906510, 54216848829, 54046184504, 53874911826, 53703029166,
  53530534701, 53357426552, 53183702776, 53009361572, 52834400977, 52658818655, 52482612521, 52305780348, 52128319703, 51950228319,
  51771503589, 51592143129, 51412144132, 51231503930, 51050219704, 50868288527, 50685707396, 50502473183, 50318582628, 50134032378,
  49948818962, 49762938784, 49576388130, 49389163117, 49201259861, 49012674175, 48823401708, 48633437939, 48442778161, 48251417471,
  48059350759, 47866572689, 47673077689, 47478859928, 47283913366, 47088231573, 46891807794, 46694634918, 46496705442, 46298011432,
  46098544477, 45898295635, 45697255394, 45495413522, 45292759017, 45089279981, 44884963467, 44679795286, 44473759721, 44266839176,
  44059013643, 43850259044, 43641116644, 43431584703, 43221723060, 43011558961, 42800997985, 42590038328, 42378673903, 42166907134,
  41954736162, 41742159106, 41529174067, 41315774737, 41101963567, 40887738596, 40673097843, 40458039306, 40242556439, 40026642613,
  39810304870, 39593550337, 39376358403, 39158722209, 38940658302, 38722159791, 38503229215, 38283888263, 38064101160, 37843860762,
  37623169561, 37402034984, 37180444826, 36958396657, 36735888009, 36512916404, 36289479322, 36065579318, 35841213842, 35616375141,
  35391060559, 35165272684, 34939008827, 34712276909, 34485063547, 34257349755, 34029143471, 33800441812, 33571335471, 33341650144,
  33111466114, 32880780366, 32649589845, 32417891452, 32185682046, 31952958442, 31719717411, 31485949774, 31251658116, 31016839065,
  30781489200, 30545605050, 30309183093, 30072213562, 29834699027, 29596635802, 29358020158, 29118848282, 28879109849, 28638807414,
  28397937008, 28156494571, 27914475991, 27671877089, 27428693616, 27184921252, 26940548678, 26695578362, 26450005761, 26203826251,
  25957035127, 25709627602, 25461686577, 25213280425, 24964227802, 24714538314, 24464191676, 24213182382, 23961520214, 23709184076,
  23456168169, 23202561603, 22948263179, 22693266709, 22437565910, 22181154337, 21924025427, 21666172495, 21407605830, 21148301262,
  20888251660, 20627449700, 20365905928, 20103594655, 19840508081, 19576656905, 19312014178, 19046629084, 18780454753, 18513462918,
  18245644562, 17976990396, 17707490912, 17437157207, 17165958357, 16893884067, 16620923782, 16347066608, 16072323840, 15796661450,
  15520067565, 15242529979, 14964070417, 14684659710, 14404232457, 14122829186, 13840423404, 13556977974, 13272518733, 12986985497,
  12700413665, 12412728815, 12123952121, 11834054762, 11543015885, 11250819547, 10957441441, 10662856054, 10367044450, 10069982954,
  9771647024, 9472012888, 9171048186, 8868748829, 8565059430, 8259948098, 7953381209, 7645322957, 7335735070, 7024577682,
  6711807146, 6397377934, 6081240595, 5763353556, 5443644813, 5122052410, 4798509139, 4472941274, 4145267889, 3815400283,
  3483239569, 3148679797, 2811589394, 2471826798, 2129229139, 1783605809, 1434732855, 1082336467, 726081285, 365539681,
  0]

private def c171_out : List Nat :=
[0, 306043006, 611489243, 916338692, 1220591332, 1524247144, 1827306109, 2129768207, 2431633418, 2732901723,
  3033573103, 3333647538, 3633125008, 3932005495, 4230288979, 4527975441, 4825064862, 5121557223, 5417452505, 5712750689,
  6007451756, 6301555687, 6595062463, 6887972065, 7180284475, 7471999673, 7763117641, 8053638361, 8343561814, 8632887981,
  8921616843, 9209748383, 9497282581, 9784219420, 10070558881, 10356300945, 10641445595, 10925992812, 11209942578, 11493294875,
  11776049684, 12058206988, 12339766768, 12620729007, 12901093687, 13180860789, 13460030296, 13738602190, 14016576453, 14293953067,
  14570732015, 14846913279, 15122496841, 15397482684, 15671870790, 15945661141, 16218853720, 16491448510, 16763445493, 17034844652,
  17305645969, 17575849428, 17845455011, 18114462700, 18382872479, 18650684331, 18917898238, 19184514184, 19450532151, 19715952123,
  19980774082, 20244998012, 20508623896, 20771651718, 21034081461, 21295913108, 21557146642, 21817782047, 22077819306, 22337258403,
  22596099322, 22854342046, 23111986559, 23369032845, 23625480888, 23881330672, 24136582180, 24391235397, 24645290306, 24898746892,
  25151605139, 25403865031, 25655526552, 25906589687, 26157054420, 26406920736, 26656188619, 26904858054, 27152929026, 27400401519,
  27647275519, 27893551010, 28139227977, 28384306405, 28628786279, 28872667585, 29115950307, 29358634431, 29600719942, 29842206826,
  30083095069, 30323384656, 30563075572, 30802167804, 31040661337, 31278556157, 31515852251, 31752549604, 31988648202, 32224148032,
  32459049080, 32693351333, 32927054777, 33160159398, 33392665183, 33624572119, 33855880193, 34086589392, 34316699702, 34546211111,
  34775123606, 35003437174, 35231151802, 35458267478, 35684784189, 35910701923, 36136020668, 36360740411, 36584861140, 36808382843,
  37031305507, 37253629121, 37475353673, 37696479152, 37917005545, 38136932841, 38356261028, 38574990095, 38793120030, 39010650822,
  39227582460, 39443914933, 39659648229, 39874782337, 40089317247, 40303252947, 40516589427, 40729326675, 40941464681, 41153003434,
  41363942924, 41574283140, 41784024071, 41993165707, 42201708037, 42409651051, 42616994739, 42823739090, 43029884093, 43235429739,
  43440376017, 43644722916, 43848470427, 44051618539, 44254167241, 44456116524, 44657466377, 44858216790, 45058367752, 45257919253,
  45456871283, 45655223831, 45852976887, 46050130440, 46246684480, 46442638996, 46637993978, 46832749415, 47026905297, 47220461613,
  47413418352, 47605775504, 47797533058, 47988691003, 48179249329, 48369208025, 48558567080, 48747326483, 48935486223, 49123046290,
  49310006673, 49496367361, 49682128343, 49867289608, 50051851145, 50235812944, 50419174994, 50601937284, 50784099803, 50965662540,
  51146625484, 51326988625, 51506751952, 51685915454, 51864479121, 52042442942, 52219806906, 52396571003, 52572735222, 52748299552,
  52923263984, 53097628507, 53271393110, 53444557784, 53617122518, 53789087302, 53960452126, 54131216980, 54301381855, 54470946740,
  54639911626, 54808276504, 54976041364, 55143206196, 55309770992, 55475735742, 55641100437, 55805865068, 55970029627, 56133594105,
  56296558493, 56458922783, 56620686967, 56781851036, 56942414983, 57102378800, 57261742479, 57420506013, 57578669394, 57736232615,
  57893195669, 58049558550, 58205321250, 58360483763, 58515046083, 58669008203, 58822370117, 58975131820, 59127293306, 59278854569,
  59429815604, 59580176406, 59729936970, 59879097292, 60027657366, 60175617189, 60322976756, 60469736063, 60615895107, 60761453883,
  60906412389, 61050770621, 61194528576, 61337686252, 61480243645, 61622200754, 61763557576, 61904314109, 62044470351, 62184026300,
  62322981955, 62461337314, 62599092376, 62736247140, 62872801605, 63008755771, 63144109637, 63278863203, 63413016468, 63546569432,
  63679522096, 63811874459, 63943626522, 64074778286, 64205329751, 64335280917, 64464631786, 64593382358, 64721532634, 64849082616,
  64976032304, 65102381700, 65228130805, 65353279621, 65477828148, 65601776389, 65725124344, 65847872015, 65970019404, 66091566511,
  66212513339, 66332859888, 66452606160, 66571752156, 66690297877, 66808243324, 66925588499, 67042333402, 67158478033, 67274022393,
  67388966483, 67503310302, 67617053850, 67730197127, 67842740133, 67954682866, 68066025325, 68176767509, 68286909415, 68396451042,
  68505392386, 68613733445, 68721474215, 68828614691, 68935154869, 69041094744, 69146434310, 69251173561, 69355312489, 69458851086,
  69561789344, 69664127253, 69765864803, 69867001982, 69967538779, 70067475182, 70166811178, 70265546754, 70363681896, 70461216590,
  70558150822, 70654484577, 70750217840, 70845350596, 70939882829, 71033814525, 71127145668, 71219876242, 71312006232, 71403535622,
  71494464397, 71584792542, 71674520042, 71763646882, 71852173047, 71940098523, 72027423295, 72114147350, 72200270674, 72285793254,
  72370715077, 72455036131, 72538756403, 72621875882, 72704394558, 72786312419, 72867629456, 72948345659, 73028461019, 73107975528,
  73186889178, 73265201961, 73342913872, 73420024904, 73496535052, 73572444311, 73647752678, 73722460149, 73796566722, 73870072394,
  73942977165, 74015281034, 74086984002, 74158086069, 74228587237, 74298487509, 74367786888, 74436485377, 74504582982, 74572079708,
  74638975561, 74705270548, 74770964677, 74836057956, 74900550394, 74964442001, 75027732788, 75090422766, 75152511948, 75214000346,
  75274887973, 75335174844, 75394860973, 75453946376, 75512431070, 75570315071, 75627598397, 75684281066, 75740363096, 75795844507,
  75850725319, 75905005553, 75958685230, 76011764371, 76064242999, 76116121136, 76167398806, 76218076033, 76268152841, 76317629255,
  76366505300, 76414781002, 76462456386, 76509531480, 76556006310, 76601880903, 76647155286, 76691829487, 76735903533, 76779377453,
  76822251275, 76864525026, 76906198736, 76947272432, 76987746143, 77027619897, 77066893722, 77105567646, 77143641697, 77181115903,
  77217990291, 77254264888, 77289939722, 77325014819, 77359490205, 77393365905, 77426641945, 77459318349, 77491395140, 77522872343,
  77553749979, 77584028070, 77613706637, 77642785700, 77671265278, 77699145388, 77726426048, 77753107272, 77779189076, 77804671472,
  77829554472, 77853838086, 77877522323, 77900607190, 77923092692, 77944978833, 77966265614, 77986953036, 78007041096, 78026529789,
  78045419109, 78063709047, 78081399592, 78098490730, 78114982444, 78130874714, 78146167519, 78160860833, 78174954628, 78188448872,
  78201343530, 78213638563, 78225333929, 78236429581, 78246925469, 78256821539, 78266117731, 78274813982, 78282910223, 78290406380,
  78297302375, 78303598123, 78309293533, 78314388510, 78318882950, 78322776743, 78326069772, 78328761912, 78330853030, 78332342985,
  78333231625, 78333518808, 78333204400, 78332288278, 78330770327, 78328650446, 78325928541, 78322604526, 78318678322, 78314149860,
  78309019076, 78303285916, 78296950331, 78290012280, 78282471730, 78274328653, 78265583029, 78256234843, 78246284088, 78235730763,
  78224574872, 78212816425, 78200455439, 78187491935, 78173925941, 78159757489, 78144986617, 78129613370, 78113637796, 78097059949,
  78079879887, 78062097673, 78043713374, 78024727062, 78005138812, 77984948703, 77964156817, 77942763242, 77920768068, 77898171388,
  77874973300, 77851173903, 77826773301, 77801771600, 77776168910, 77749965343, 77723161012, 77695756034, 77667750530, 77639144622,
  77609938432, 77580132085, 77549725709, 77518719431, 77487113382, 77454907693, 77422102496, 77388697925, 77354694115, 77320091202,
  77284889321, 77249088610, 77212689206, 77175691246, 77138094868, 77099900211, 77061107411, 77021716607, 76981727936, 76941141534,
  76899957537, 76858176081, 76815797301, 76772821330, 76729248300, 76685078342, 76640311586, 76594948160, 76548988191, 76502431802,
  76455279117, 76407530255, 76359185338, 76310244490, 76260707832, 76210575482, 76159847554, 76108524160, 76056605408, 76004091401,
  75950982240, 75897278023, 75842978844, 75788084793, 75732595955, 75676512410, 75619834233, 75562561493, 75504694255, 75446232577,
  75387176513, 75327526110, 75267281410, 75206442447, 75145009250, 75082981842, 75020360237, 74957144446, 74893334472, 74828930311,
  74763931950, 74698339370, 74632152541, 74565371427, 74497995982, 74430026152, 74361461872, 74292303070, 74222549663, 74152201558,
  74081258652, 74009720831, 73937587971, 73864859938, 73791536585, 73717617753, 73643103271, 73567992955, 73492286610, 73415984025,
  73339084977, 73261589229, 73183496528, 73104806608, 73025519186, 72945633964, 72865150627, 72784068843, 72702388263, 72620108519,
  72537229224, 72453749972, 72369670337, 72284989873, 72199708111, 72113824561, 72027338709, 71940250016, 71852557917, 71764261823,
  71675361115, 71585855147, 71495743241, 71405024689, 71313698749, 71221764644, 71129221561, 71036068648, 70942305011, 70847929713,
  70752941770, 70657340148, 70561123760, 70464291461, 70366842044, 70268774234, 70170086679, 70070777946, 69970846506, 69870290724,
  69769108833, 69667302237, 69564872322, 69461820455, 69358148344, 69253857848, 69148950263, 69043426866, 68937288891, 68830537579,
  68723174153, 68615199818, 68506615760, 68397423123, 68287623057, 68177216694, 68066205149, 67954589517, 67842370849, 67729550152,
  67616128468, 67502106873, 67387486318, 67272267708, 67156452039, 67040040261, 66923033333, 66805432336, 66687238134, 66568451546,
  66449073400, 66329104563, 66208545824, 66087397955, 65965661708, 65843337817, 65720426996, 65596929970, 65472847445, 65348180078,
  65222928506, 65097093378, 64970675323, 64843675012, 64716093036, 64587929869, 64459186030, 64329862017, 64199958857, 64069476551,
  63938415569, 63806776362, 63674559358, 63541764967, 63408393577, 63274445555, 63139921248, 63004820946, 62869144953, 62732893551,
  62596067001, 62458665542, 62320689391, 62182138707, 62043013662, 61903314407, 61763041068, 61622193751, 61480772498, 61338777368,
  61196208395, 61053065590, 60909348940, 60765058406, 60620193926, 60474755413, 60328742713, 60182155689, 60034994178, 59887257989,
  59738946907, 59590060689, 59440599578, 59290564217, 59139954183, 58988769112, 58837008524, 58684671909, 58531758819, 58378268682,
  58224200899, 58069555393, 57914331497, 57758528511, 57602145702, 57445182305, 57287637520, 57129510513, 56970800515, 56811506620,
  56651627885, 56491163331, 56330112046, 56168472973, 56006245015, 55843427144, 55680018182, 55516017243, 55351423174, 55186234663,
  55020450353, 54854068840, 54687088673, 54519508475, 54351326695, 54182541732, 54013151932, 53843155587, 53672551065, 53501336545,
  53329510147, 53157069930, 52984014092, 52810340671, 52636047334, 52461131998, 52285592438, 52109426225, 51932631095, 51755204445,
  51577143894, 51398446641, 51219110024, 51039131228, 50858507333, 50677235343, 50495312137, 50312734463, 50129498978, 49945602219,
  49761040600, 49575810418, 49389907801, 49203328877, 49016069471, 48828125248, 48639491701, 48450164139, 48260137675, 48069407219,
  47877967453, 47685812826, 47492937529, 47299335545, 47105000470, 46909925575, 46714103778, 46517527608, 46320189162, 46122080067,
  45923191420, 45723513750, 45523036872, 45321749833, 45119640791, 44916696860, 44712903918, 44508246325, 44302706572, 44096264751,
  43888896908, 43681142996, 43473001283, 43264470029, 43055609073, 42846445661, 42636885371, 42426926401, 42216562662, 42005796580,
  41794626295, 41583049926, 41371065574, 41158666930, 40945856446, 40732632162, 40518992095, 40304934244, 40090452064, 39875538924,
  39660201868, 39444448022, 39228256774, 39011621266, 38794558046, 38577060221, 38359130331, 38140790066, 37922003650, 37702763939,
  37483073425, 37262939535, 37042350064, 36821302582, 36599794621, 36377823703, 36155387308, 35932487990, 35709123201, 35485285187,
  35260971292, 35036184104, 34810920934, 34585189703, 34358977028, 34132263923, 33905058326, 33677357354, 33449251699, 33220567058,
  32991383715, 32761698654, 32531508819, 32300811113, 32069602394, 31837879477, 31605639133, 31372872183, 31139581211, 30905762846,
  30671413668, 30436530205, 30201108934, 29965140090, 29728626241, 29491563702, 29253948744, 29015777555, 28777039808, 28537738059,
  28297868340, 28057426590, 27816408697, 27574810481, 27332627695, 27089856018, 26846484130, 26602514500, 26357942585, 26112763762,
  25866973325, 25620566487, 25373626149, 25126220684, 24878168747, 24629479946, 24380133995, 24130125388, 23879463906, 23628128455,
  23376113235, 23123507356, 22870209619, 22616213836, 22361513724, 22106102838, 21849974615, 21593122369, 21335556391, 21077252509,
  20818203594, 20558402321, 20297859236, 20036548650, 19774462763, 19511612273, 19247970233, 18983585826, 18718412181, 18452421033,
  18185603364, 17917949885, 17649451088, 17380118070, 17109919906, 16838846302, 16566886704, 16294030216, 16020288135, 15745626431,
  15470033232, 15193496333, 14916037458, 14637627438, 14358200872, 14077798288, 13796393193, 13513948450, 13230489896, 12945957346,
  12660386200, 12373702036, 12085926028, 11797029356, 11506991165, 11215795514, 10923418095, 10629833395, 10335022478, 10038961669,
  9741626425, 9442992976, 9143028961, 8841730291, 8539041578, 8234930932, 7929364729, 7622307163, 7313719962, 7003563261,
  6691793412, 6378364887, 6063228234, 5746341881, 5427633825, 5107042108, 4784499524, 4459932345, 4133259647, 3804392728,
  3473232701, 3139673615, 2803583899, 2464821990, 2123225018, 1778602375, 1430730107, 1079334406, 724079911, 364538994,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 1020 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 890 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 119066355 119989350 1000000 tailC_130_1024 890 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 846161959192 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    846161959192 * 922995 ^ 300 ≤ 31 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 31 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 1020, (runPrimalTours 1020 130 1024 300 (gsInitList180 1020)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 1020) (b := 130) (epsP := 1024) (s_sub_b := 890) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 119066355) (bp := 119989350) (p := 922995) (q := 1000000)
    (D := 1000000000) (A := 846161959192) (B := 31) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 1020 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 851) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 1020 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 850) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 1020 170 44000 7 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 850) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 1020 170 44000 21 c169_out = c170_out := by
  have ha0 : runPrimalTours 1020 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 1020 170 44000 21 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 1020 170 44000 t c169_out) (show (21 : Nat) = 14 + 7 from rfl)).trans
      ((runPrimalTours_add 1020 170 44000 14 7 c169_out).trans
        ((congrArg (runPrimalTours 1020 170 44000 7) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 1020 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 849) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 1020 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 1020 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 304223093 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 1020 W14_D_FIN W14_EPS_172 (runCone 1020 w14OuterCone c171_out) = 304223093 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 304223093 D24 (86607335 * 86607335) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 1020 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 1020 1020 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 1020 1020 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 1020, (gsSchedUQ24_180 1020 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 1020 w14OuterStages = (runPrimalTours 1020 171 W14_EPS_172 3 (runPrimalTours 1020 170 W14_EPS_172 21 (runPrimalTours 1020 169 W14_EPS_172 3 (runPrimalTours 1020 130 W14_EPS_PRE 300 (gsInitList180 1020))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 1020 w14OuterStages = (runPrimalTours 1020 171 44000 3 (runPrimalTours 1020 170 44000 21 (runPrimalTours 1020 169 44000 3 (runPrimalTours 1020 130 1024 300 (gsInitList180 1020))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 1020, (runPrimalTours 1020 169 44000 3 (runPrimalTours 1020 130 1024 300 (gsInitList180 1020))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 1020, (runPrimalTours 1020 170 44000 21 (runPrimalTours 1020 169 44000 3 (runPrimalTours 1020 130 1024 300 (gsInitList180 1020)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 21 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 1020 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 1020) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 1020) (le_refl 1020)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 1020) (le_refl 1020)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 304223093 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 1020 W14_D_FIN W14_EPS_172
            (runCone 1020 w14OuterCone (gsSchedUQ24_180 1020 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 1020 W14_D_FIN W14_EPS_172 (runCone 1020 w14OuterCone c171_out) := hmono_n
      _ = 304223093 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((304223093 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((86607335 * 86607335 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
