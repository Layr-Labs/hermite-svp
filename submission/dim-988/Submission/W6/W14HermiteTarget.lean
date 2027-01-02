import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 988` Hermite Multiplier (`gamma = 64571051 / 10000 = 6457.105100`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 170x22 -> 171x5` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `294370871` (`gamma_exact = 6457.100126 <= 6457.105100`).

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
def W14_GAMMA_NUM : Nat := 64571051
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 170 22 W14_EPS_172
  , .primal 171 5 W14_EPS_172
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
[0, 2493051456, 4981051136, 7463999040, 9941895168, 12414739520, 14882532096, 17345272896, 19802961920, 22255599168,
  24703184640, 27145718336, 29583200256, 32015630400, 34443008768, 36865335360, 39282610176, 41694833216, 44102004480, 46504123968,
  48901191680, 51293207616, 53680171776, 56062084160, 58438944768, 60810753600, 63177510656, 65539215936, 67895869440, 70247471168,
  72594021120, 74935519296, 77271965696, 79603360320, 81929703168, 84250994240, 86567233536, 88878421056, 91184556800, 93485640768,
  95781672960, 98072653376, 100358582016, 102639458880, 104915283968, 107186057280, 109451778816, 111712448576, 113968066560, 116218632768,
  118464147200, 120704609856, 122940020736, 125170379840, 127395687168, 129615942720, 131831146496, 134041298496, 136246398720, 138446447168,
  140641443840, 142831388736, 145016281856, 147196123200, 149370912768, 151540650560, 153705336576, 155864970816, 158019553280, 160169083968,
  162313562880, 164452990016, 166587365376, 168716688960, 170840960768, 172960180800, 175074349056, 177183465536, 179287530240, 181386543168,
  183480504320, 185569413696, 187653271296, 189732077120, 191805831168, 193874533440, 195938183936, 197996782656, 200050329600, 202098824768,
  204142268160, 206180659776, 208213999616, 210242287680, 212265523968, 214283708480, 216296841216, 218304922176, 220307951360, 222305928768,
  224298854400, 226286728256, 228269550336, 230247320640, 232220039168, 234187705920, 236150320896, 238107884096, 240060395520, 242007855168,
  243950263040, 245887619136, 247819923456, 249747176000, 251669376768, 253586525760, 255498622976, 257405668416, 259307662080, 261204603968,
  263096494080, 264983332416, 266865118976, 268741853760, 270613536768, 272480168000, 274341747456, 276198275136, 278049751040, 279896175168,
  281737547520, 283573868096, 285405136896, 287231353920, 289052519168, 290868632640, 292679694336, 294485704256, 296286662400, 298082568768,
  299873423360, 301659226176, 303439977216, 305215676480, 306986323968, 308751919680, 310512463616, 312267955776, 314018396160, 315763784768,
  317504121600, 319239406656, 320969639936, 322694821440, 324414951168, 326130029120, 327840055296, 329545029696, 331244952320, 332939823168,
  334629642240, 336314409536, 337994125056, 339668788800, 341338400768, 343002960960, 344662469376, 346316926016, 347966330880, 349610683968,
  351249985280, 352884234816, 354513432576, 356137578560, 357756672768, 359370715200, 360979705856, 362583644736, 364182531840, 365776367168,
  367365150720, 368948882496, 370527562496, 372101190720, 373669767168, 375233291840, 376791764736, 378345185856, 379893555200, 381436872768,
  382975138560, 384508352576, 386036514816, 387559625280, 389077683968, 390590690880, 392098646016, 393601549376, 395099400960, 396592200768,
  398079948800, 399562645056, 401040289536, 402512882240, 403980423168, 405442912320, 406900349696, 408352735296, 409800069120, 411242351168,
  412679581440, 414111759936, 415538886656, 416960961600, 418377984768, 419789956160, 421196875776, 422598743616, 423995559680, 425387323968,
  426774036480, 428155697216, 429532306176, 430903863360, 432270368768, 433631822400, 434988224256, 436339574336, 437685872640, 439027119168,
  440363313920, 441694456896, 443020548096, 444341587520, 445657575168, 446968511040, 448274395136, 449575227456, 450871008000, 452161736768,
  453447413760, 454728038976, 456003612416, 457274134080, 458539603968, 459800022080, 461055388416, 462305702976, 463550965760, 464791176768,
  466026336000, 467256443456, 468481499136, 469701503040, 470916455168, 472126355520, 473331204096, 474531000896, 475725745920, 476915439168,
  478100080640, 479279670336, 480454208256, 481623694400, 482788128768, 483947511360, 485101842176, 486251121216, 487395348480, 488534523968,
  489668647680, 490797719616, 491921739776, 493040708160, 494154624768, 495263489600, 496367302656, 497466063936, 498559773440, 499648431168,
  500732037120, 501810591296, 502884093696, 503952544320, 505015943168, 506074290240, 507127585536, 508175829056, 509219020800, 510257160768,
  511290248960, 512318285376, 513341270016, 514359202880, 515372083968, 516379913280, 517382690816, 518380416576, 519373090560, 520360712768,
  521343283200, 522320801856, 523293268736, 524260683840, 525223047168, 526180358720, 527132618496, 528079826496, 529021982720, 529959087168,
  530891139840, 531818140736, 532740089856, 533656987200, 534568832768, 535475626560, 536377368576, 537274058816, 538165697280, 539052283968,
  539933818880, 540810302016, 541681733376, 542548112960, 543409440768, 544265716800, 545116941056, 545963113536, 546804234240, 547640303168,
  548471320320, 549297285696, 550118199296, 550934061120, 551744871168, 552550629440, 553351335936, 554146990656, 554937593600, 555723144768,
  556503644160, 557279091776, 558049487616, 558814831680, 559575123968, 560330364480, 561080553216, 561825690176, 562565775360, 563300808768,
  564030790400, 564755720256, 565475598336, 566190424640, 566900199168, 567604921920, 568304592896, 568999212096, 569688779520, 570373295168,
  571052759040, 571727171136, 572396531456, 573060840000, 573720096768, 574374301760, 575023454976, 575667556416, 576306606080, 576940603968,
  577569550080, 578193444416, 578812286976, 579426077760, 580034816768, 580638504000, 581237139456, 581830723136, 582419255040, 583002735168,
  583581163520, 584154540096, 584722864896, 585286137920, 585844359168, 586397528640, 586945646336, 587488712256, 588026726400, 588559688768,
  589087599360, 589610458176, 590128265216, 590641020480, 591148723968, 591651375680, 592148975616, 592641523776, 593129020160, 593611464768,
  594088857600, 594561198656, 595028487936, 595490725440, 595947911168, 596400045120, 596847127296, 597289157696, 597726136320, 598158063168,
  598584938240, 599006761536, 599423533056, 599835252800, 600241920768, 600643536960, 601040101376, 601431614016, 601818074880, 602199483968,
  602575841280, 602947146816, 603313400576, 603674602560, 604030752768, 604381851200, 604727897856, 605068892736, 605404835840, 605735727168,
  606061566720, 606382354496, 606698090496, 607008774720, 607314407168, 607614987840, 607910516736, 608200993856, 608486419200, 608766792768,
  609042114560, 609312384576, 609577602816, 609837769280, 610092883968, 610342946880, 610587958016, 610827917376, 611062824960, 611292680768,
  611517484800, 611737237056, 611951937536, 612161586240, 612366183168, 612565728320, 612760221696, 612949663296, 613134053120, 613313391168,
  613487677440, 613656911936, 613821094656, 613980225600, 614134304768, 614283332160, 614427307776, 614566231616, 614700103680, 614828923968,
  614952692480, 615071409216, 615185074176, 615293687360, 615397248768, 615495758400, 615589216256, 615677622336, 615760976640, 615839279168,
  615912529920, 615980728896, 616043876096, 616101971520, 616155015168, 616203007040, 616245947136, 616283835456, 616316672000, 616344456768,
  616367189760, 616384870976, 616397500416, 616405078080, 616407603968, 616405078080, 616397500416, 616384870976, 616367189760, 616344456768,
  616316672000, 616283835456, 616245947136, 616203007040, 616155015168, 616101971520, 616043876096, 615980728896, 615912529920, 615839279168,
  615760976640, 615677622336, 615589216256, 615495758400, 615397248768, 615293687360, 615185074176, 615071409216, 614952692480, 614828923968,
  614700103680, 614566231616, 614427307776, 614283332160, 614134304768, 613980225600, 613821094656, 613656911936, 613487677440, 613313391168,
  613134053120, 612949663296, 612760221696, 612565728320, 612366183168, 612161586240, 611951937536, 611737237056, 611517484800, 611292680768,
  611062824960, 610827917376, 610587958016, 610342946880, 610092883968, 609837769280, 609577602816, 609312384576, 609042114560, 608766792768,
  608486419200, 608200993856, 607910516736, 607614987840, 607314407168, 607008774720, 606698090496, 606382354496, 606061566720, 605735727168,
  605404835840, 605068892736, 604727897856, 604381851200, 604030752768, 603674602560, 603313400576, 602947146816, 602575841280, 602199483968,
  601818074880, 601431614016, 601040101376, 600643536960, 600241920768, 599835252800, 599423533056, 599006761536, 598584938240, 598158063168,
  597726136320, 597289157696, 596847127296, 596400045120, 595947911168, 595490725440, 595028487936, 594561198656, 594088857600, 593611464768,
  593129020160, 592641523776, 592148975616, 591651375680, 591148723968, 590641020480, 590128265216, 589610458176, 589087599360, 588559688768,
  588026726400, 587488712256, 586945646336, 586397528640, 585844359168, 585286137920, 584722864896, 584154540096, 583581163520, 583002735168,
  582419255040, 581830723136, 581237139456, 580638504000, 580034816768, 579426077760, 578812286976, 578193444416, 577569550080, 576940603968,
  576306606080, 575667556416, 575023454976, 574374301760, 573720096768, 573060840000, 572396531456, 571727171136, 571052759040, 570373295168,
  569688779520, 568999212096, 568304592896, 567604921920, 566900199168, 566190424640, 565475598336, 564755720256, 564030790400, 563300808768,
  562565775360, 561825690176, 561080553216, 560330364480, 559575123968, 558814831680, 558049487616, 557279091776, 556503644160, 555723144768,
  554937593600, 554146990656, 553351335936, 552550629440, 551744871168, 550934061120, 550118199296, 549297285696, 548471320320, 547640303168,
  546804234240, 545963113536, 545116941056, 544265716800, 543409440768, 542548112960, 541681733376, 540810302016, 539933818880, 539052283968,
  538165697280, 537274058816, 536377368576, 535475626560, 534568832768, 533656987200, 532740089856, 531818140736, 530891139840, 529959087168,
  529021982720, 528079826496, 527132618496, 526180358720, 525223047168, 524260683840, 523293268736, 522320801856, 521343283200, 520360712768,
  519373090560, 518380416576, 517382690816, 516379913280, 515372083968, 514359202880, 513341270016, 512318285376, 511290248960, 510257160768,
  509219020800, 508175829056, 507127585536, 506074290240, 505015943168, 503952544320, 502884093696, 501810591296, 500732037120, 499648431168,
  498559773440, 497466063936, 496367302656, 495263489600, 494154624768, 493040708160, 491921739776, 490797719616, 489668647680, 488534523968,
  487395348480, 486251121216, 485101842176, 483947511360, 482788128768, 481623694400, 480454208256, 479279670336, 478100080640, 476915439168,
  475725745920, 474531000896, 473331204096, 472126355520, 470916455168, 469701503040, 468481499136, 467256443456, 466026336000, 464791176768,
  463550965760, 462305702976, 461055388416, 459800022080, 458539603968, 457274134080, 456003612416, 454728038976, 453447413760, 452161736768,
  450871008000, 449575227456, 448274395136, 446968511040, 445657575168, 444341587520, 443020548096, 441694456896, 440363313920, 439027119168,
  437685872640, 436339574336, 434988224256, 433631822400, 432270368768, 430903863360, 429532306176, 428155697216, 426774036480, 425387323968,
  423995559680, 422598743616, 421196875776, 419789956160, 418377984768, 416960961600, 415538886656, 414111759936, 412679581440, 411242351168,
  409800069120, 408352735296, 406900349696, 405442912320, 403980423168, 402512882240, 401040289536, 399562645056, 398079948800, 396592200768,
  395099400960, 393601549376, 392098646016, 390590690880, 389077683968, 387559625280, 386036514816, 384508352576, 382975138560, 381436872768,
  379893555200, 378345185856, 376791764736, 375233291840, 373669767168, 372101190720, 370527562496, 368948882496, 367365150720, 365776367168,
  364182531840, 362583644736, 360979705856, 359370715200, 357756672768, 356137578560, 354513432576, 352884234816, 351249985280, 349610683968,
  347966330880, 346316926016, 344662469376, 343002960960, 341338400768, 339668788800, 337994125056, 336314409536, 334629642240, 332939823168,
  331244952320, 329545029696, 327840055296, 326130029120, 324414951168, 322694821440, 320969639936, 319239406656, 317504121600, 315763784768,
  314018396160, 312267955776, 310512463616, 308751919680, 306986323968, 305215676480, 303439977216, 301659226176, 299873423360, 298082568768,
  296286662400, 294485704256, 292679694336, 290868632640, 289052519168, 287231353920, 285405136896, 283573868096, 281737547520, 279896175168,
  278049751040, 276198275136, 274341747456, 272480168000, 270613536768, 268741853760, 266865118976, 264983332416, 263096494080, 261204603968,
  259307662080, 257405668416, 255498622976, 253586525760, 251669376768, 249747176000, 247819923456, 245887619136, 243950263040, 242007855168,
  240060395520, 238107884096, 236150320896, 234187705920, 232220039168, 230247320640, 228269550336, 226286728256, 224298854400, 222305928768,
  220307951360, 218304922176, 216296841216, 214283708480, 212265523968, 210242287680, 208213999616, 206180659776, 204142268160, 202098824768,
  200050329600, 197996782656, 195938183936, 193874533440, 191805831168, 189732077120, 187653271296, 185569413696, 183480504320, 181386543168,
  179287530240, 177183465536, 175074349056, 172960180800, 170840960768, 168716688960, 166587365376, 164452990016, 162313562880, 160169083968,
  158019553280, 155864970816, 153705336576, 151540650560, 149370912768, 147196123200, 145016281856, 142831388736, 140641443840, 138446447168,
  136246398720, 134041298496, 131831146496, 129615942720, 127395687168, 125170379840, 122940020736, 120704609856, 118464147200, 116218632768,
  113968066560, 111712448576, 109451778816, 107186057280, 104915283968, 102639458880, 100358582016, 98072653376, 95781672960, 93485640768,
  91184556800, 88878421056, 86567233536, 84250994240, 81929703168, 79603360320, 77271965696, 74935519296, 72594021120, 70247471168,
  67895869440, 65539215936, 63177510656, 60810753600, 58438944768, 56062084160, 53680171776, 51293207616, 48901191680, 46504123968,
  44102004480, 41694833216, 39282610176, 36865335360, 34443008768, 32015630400, 29583200256, 27145718336, 24703184640, 22255599168,
  19802961920, 17345272896, 14882532096, 12414739520, 9941895168, 7463999040, 4981051136, 2493051456, 0]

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
[0, 355653245, 710586985, 1064801220, 1418295950, 1771071175, 2123126895, 2474463110, 2825079820, 3174977025,
  3524154725, 3872612920, 4220351610, 4567370795, 4913670475, 5259250650, 5604111320, 5948252485, 6291674145, 6634376301,
  6976358952, 7317622098, 7658165739, 7997989875, 8337094506, 8675479632, 9013145253, 9350091369, 9686317980, 10021825086,
  10356612688, 10690680785, 11024029377, 11356658464, 11688568046, 12019758123, 12350228695, 12679979762, 13009011324, 13337323381,
  13664915933, 13991788980, 14317942522, 14643376559, 14968091091, 15292086118, 15615361640, 15937917657, 16259754168, 16580871174,
  16901268675, 17220946671, 17539905162, 17858144148, 18175663628, 18492463603, 18808544073, 19123905038, 19438546497, 19752468451,
  20065670900, 20378153844, 20689917282, 21000961215, 21311285642, 21620890564, 21929775981, 22237941892, 22545388298, 22852115198,
  23158122593, 23463410482, 23767978866, 24071827744, 24374957117, 24677366984, 24979057346, 25280028202, 25580279553, 25879811398,
  26178623738, 26476716572, 26774089901, 27070743724, 27366678042, 27661892854, 27956388161, 28250163963, 28543220259, 28835557050,
  29127174335, 29418072115, 29708250390, 29997709159, 30286448423, 30574468182, 30861768436, 31148349184, 31434210427, 31719352165,
  32003774398, 32287477126, 32570460349, 32852724067, 33134268280, 33415092988, 33695198191, 33974583890, 34253250084, 34531196773,
  34808423958, 35084931638, 35360719813, 35635788484, 35910137650, 36183767312, 36456677469, 36728868122, 37000339271, 37271090915,
  37541123055, 37810435691, 38079028823, 38346902451, 38614056574, 38880491193, 39146206308, 39411201919, 39675478026, 39939034629,
  40201871728, 40463989323, 40725387414, 40986066001, 41246025084, 41505264662, 41763784736, 42021585306, 42278666372, 42535027934,
  42790669992, 43045592545, 43299795594, 43553279139, 43806043179, 44058087715, 44309412747, 44560018274, 44809904296, 45059070814,
  45307517827, 45555245335, 45802253338, 46048541836, 46294110829, 46538960317, 46783090300, 47026500778, 47269191750, 47511163217,
  47752415178, 47992947634, 48232760584, 48471854028, 48710227966, 48947882398, 49184817324, 49421032744, 49656528657, 49891305064,
  50125361964, 50358699358, 50591317245, 50823215625, 51054394498, 51284853864, 51514593723, 51743614075, 51971914920, 52199496258,
  52426358088, 52652500411, 52877923227, 53102626535, 53326610336, 53549874629, 53772419415, 53994244693, 54215350464, 54435736727,
  54655403483, 54874350731, 55092578472, 55310086705, 55526875431, 55742944650, 55958294361, 56172924565, 56386835262, 56600026452,
  56812498136, 57024250313, 57235282984, 57445596148, 57655189806, 57864063958, 58072218604, 58279653745, 58486369380, 58692365510,
  58897642135, 59102199255, 59306036871, 59509154982, 59711553589, 59913232693, 60114192293, 60314432390, 60513952984, 60712754075,
  60910835664, 61108197751, 61304840336, 61500763419, 61695967001, 61890451081, 62084215660, 62277260739, 62469586317, 62661192395,
  62852078973, 63042246051, 63231693629, 63420421708, 63608430287, 63795719367, 63982288948, 64168139029, 64353269611, 64537680694,
  64721372278, 64904344363, 65086596949, 65268130036, 65448943624, 65629037712, 65808412301, 65987067390, 66165002979, 66342219068,
  66518715657, 66694492746, 66869550334, 67043888421, 67217507007, 67390406091, 67562585673, 67734045753, 67904786330, 68074807404,
  68244108974, 68412691040, 68580553601, 68747696657, 68914120208, 69079824253, 69244808791, 69409073822, 69572619345, 69735445360,
  69897551867, 70058938864, 70219606351, 70379554328, 70538782794, 70697291749, 70855081192, 71012151122, 71168501539, 71324132442,
  71479043831, 71633235706, 71786708065, 71939460909, 72091494237, 72242808049, 72393402344, 72543277122, 72692432382, 72840868124,
  72988584348, 73135581054, 73281858242, 73427415911, 73572254061, 73716372693, 73859771806, 74002451400, 74144411475, 74285652032,
  74426173070, 74565974590, 74705056592, 74843419076, 74981062043, 75117985493, 75254189426, 75389673843, 75524438745, 75658484132,
  75791810005, 75924416365, 76056303213, 76187470549, 76317918374, 76447646690, 76576655497, 76704944797, 76832514590, 76959364878,
  77085495662, 77210906943, 77335598723, 77459571003, 77582823784, 77705357068, 77827170856, 77948265150, 78068639951, 78188295261,
  78307231081, 78425447413, 78542944259, 78659721620, 78775779497, 78891117892, 79005736807, 79119636243, 79232816201, 79345276683,
  79457017690, 79568039223, 79678341283, 79787923872, 79896786990, 80004930638, 80112354817, 80219059527, 80325044768, 80430310541,
  80534856846, 80638683683, 80741791051, 80844178950, 80945847379, 81046796338, 81147025826, 81246535841, 81345326382, 81443397448,
  81540749038, 81637381149, 81733293780, 81828486928, 81922960592, 82016714769, 82109749456, 82202064652, 82293660353, 82384536557,
  82474693261, 82564130462, 82652848156, 82740846341, 82828125014, 82914684171, 83000523810, 83085643927, 83170044518, 83253725581,
  83336687112, 83418929108, 83500451565, 83581254480, 83661337851, 83740701674, 83819345946, 83897270664, 83974475825, 84050961426,
  84126727465, 84201773939, 84276100846, 84349708183, 84422595948, 84494764140, 84566212756, 84636941795, 84706951256, 84776241137,
  84844811437, 84912662156, 84979793293, 85046204847, 85111896819, 85176869209, 85241122017, 85304655243, 85367468889, 85429562956,
  85490937445, 85551592358, 85611527697, 85670743464, 85729239662, 85787016294, 85844073362, 85900410870, 85956028822, 86010927222,
  86065106074, 86118565382, 86171305151, 86223325387, 86274626094, 86325207278, 86375068945, 86424211101, 86472633752, 86520336905,
  86567320566, 86613584743, 86659129442, 86703954671, 86748060437, 86791446748, 86834113611, 86876061034, 86917289025, 86957797593,
  86997586745, 87036656489, 87075006834, 87112637787, 87149549356, 87185741550, 87221214376, 87255967842, 87290001956, 87323316725,
  87355912156, 87387788256, 87418945032, 87449382490, 87479100635, 87508099473, 87536379009, 87563939248, 87590780193, 87616901847,
  87642304213, 87666987292, 87690951085, 87714195592, 87736720812, 87758526744, 87779613383, 87799980726, 87819628766, 87838557497,
  87856766910, 87874256994, 87891027738, 87907079128, 87922411148, 87937023783, 87950917015, 87964090825, 87976545194, 87988280101,
  87999295526, 88009591447, 88019167842, 88028024689, 88036161966, 88043579650, 88050277719, 88056256150, 88061514922, 88066054012,
  88069873399, 88072973061, 88075352978, 88077013130, 88077953498, 88078174063, 88077674808, 88076455715, 88074516768, 88071857953,
  88068479255, 88064380661, 88059562160, 88054023741, 88047765394, 88040787111, 88033088885, 88024670710, 88015532582, 88005674498,
  87995096456, 87983798455, 87971780497, 87959042585, 87945584722, 87931406914, 87916509168, 87900891493, 87884553899, 87867496398,
  87849719003, 87831221728, 87812004590, 87792067606, 87771410796, 87750034180, 87727937780, 87705121619, 87681585721, 87657330113,
  87632354821, 87606659874, 87580245301, 87553111133, 87525257401, 87496684138, 87467391378, 87437379155, 87406647504, 87375196462,
  87343026065, 87310136351, 87276527358, 87242199124, 87207151688, 87171385090, 87134899370, 87097694567, 87059770721, 87021127872,
  86981766060, 86941685325, 86900885706, 86859367242, 86817129971, 86774173931, 86730499159, 86686105691, 86640993563, 86595162809,
  86548613461, 86501345551, 86453359110, 86404654165, 86355230743, 86305088868, 86254228563, 86202649849, 86150352742, 86097337258,
  86043603409, 85989151204, 85933980650, 85878091748, 85821484498, 85764158895, 85706114930, 85647352589, 85587871855, 85527672705,
  85466755112, 85405119042, 85342764456, 85279691310, 85215899553, 85151389126, 85086159965, 85020211998, 84953545145, 84886159318,
  84818054419, 84749230343, 84679686973, 84609424183, 84538441836, 84466739783, 84394317862, 84321175899, 84247313705, 84172731077,
  84097427793, 84021403616, 83944658325, 83867191719, 83789003612, 83710093837, 83630462240, 83550108686, 83469033058, 83387235251,
  83304715174, 83221472751, 83137507919, 83052820631, 82967410851, 82881278557, 82794423738, 82706846397, 82618546548, 82529524215,
  82439779435, 82349312254, 82258122729, 82166210927, 82073576923, 81980220802, 81886142658, 81791342593, 81695820717, 81599577148,
  81502612010, 81404925435, 81306517561, 81207388533, 81107538501, 81006967622, 80905676056, 80803663969, 80700931531, 80597478916,
  80493306303, 80388413872, 80282801814, 80176470330, 80069419624, 79961649901, 79853161366, 79743954225, 79634028684, 79523384949,
  79412023226, 79299943724, 79187146651, 79073632212, 78959400612, 78844452051, 78728786727, 78612404834, 78495306564, 78377492105,
  78258961639, 78139715344, 78019753394, 77899075957, 77777683195, 77655575264, 77532752314, 77409214491, 77284961934, 77159994775,
  77034313135, 76907917129, 76780806860, 76652982423, 76524443904, 76395191377, 76265224905, 76134544539, 76003150319, 75871042273,
  75738220415, 75604684746, 75470435254, 75335471913, 75199794681, 75063403499, 74926298294, 74788478974, 74649945430, 74510697535,
  74370735143, 74230058089, 74088666186, 73946559227, 73803736983, 73660199202, 73515945609, 73370975904, 73225289762, 73078886830,
  72931766728, 72783929049, 72635373354, 72486099175, 72336106013, 72185393333, 72033960566, 71881807106, 71728932308, 71575335488,
  71421015919, 71265972829, 71110205402, 70953712772, 70796494022, 70638548181, 70479874221, 70320471052, 70160337521, 69999472405,
  69837874409, 69675542158, 69512474192, 69348668961, 69184124813, 69018839987, 68852812602, 68686040640, 68518521933, 68350254136,
  68181234694, 68011465731, 67840949414, 67669687791, 67497682748, 67324936218, 67151450098, 66977226966, 66802268040, 66626575147,
  66450150076, 66272994579, 66095110371, 65916499129, 65737162494, 65557102067, 65376319369, 65194815928, 65012593234, 64829652739,
  64645995858, 64461623968, 64276538360, 64090740334, 63904231154, 63717012043, 63529084187, 63340448683, 63151106639, 62961059124,
  62770307168, 62578851762, 62386693855, 62193834359, 62000274144, 61806013986, 61611054675, 61415396960, 61219041548, 61021989105,
  60824240255, 60625796254, 60426658876, 60226828486, 60026305519, 59825090251, 59623182915, 59420583816, 59217293095, 59013310847,
  58808637852, 58603274106, 58397219557, 58190474106, 57983037603, 57774909851, 57566090603, 57356579692, 57146376766, 56935481423,
  56723893206, 56511611743, 56298636469, 56084966761, 55870602084, 55655541701, 55439785258, 55223332043, 55006181133, 54788331543,
  54569782223, 54350532059, 54130580031, 53909924888, 53688565311, 53466499909, 53243727218, 53020245873, 52796054258, 52571150677,
  52345533355, 52119200696, 51892150893, 51664381651, 51435891003, 51206676793, 50976736598, 50746068212, 50514668982, 50282536549,
  50049668000, 49816060607, 49581711441, 49346617437, 49110775429, 48874182091, 48636833924, 48398727313, 48159858488, 47920223519,
  47679818324, 47438638605, 47196680065, 46953938014, 46710407554, 46466083566, 46220960696, 45975033337, 45728295620, 45480741385,
  45232364170, 44983157184, 44733113369, 44482225169, 44230484610, 43977883263, 43724412200, 43470061940, 43214822396, 42958682798,
  42701631649, 42443656531, 42184744038, 41924879619, 41664047377, 41402229826, 41139407525, 40875558630, 40610658230, 40344676629,
  40078219379, 39811294404, 39543888323, 39275982153, 39007583835, 38738690488, 38469392808, 38199516495, 37929141834, 37658265814,
  37386885381, 37114997441, 36842598855, 36569686442, 36296256975, 36022301279, 35747821942, 35472815596, 35197278823, 34921208156,
  34644600076, 34367444820, 34089744961, 33811496818, 33532696665, 33253340694, 32973418583, 32692932891, 32411879654, 32130254816,
  31848054269, 31565273838, 31281909279, 30997956277, 30713403517, 30428253472, 30142501604, 29856143294, 29569173843, 29281588468,
  28993470076, 28704887046, 28415658038, 28125792665, 27835270648, 27544086487, 27252249969, 26959740006, 26666550804, 26372771480,
  26078300842, 25783132709, 25487260805, 25190678693, 24893379817, 24595357499, 24296622037, 23997149269, 23696932073, 23395963132,
  23094253002, 22791776003, 22488524344, 22184508734, 21879702235, 21574154040, 21267817290, 20960663729, 20652684352, 20343869882,
  20034210822, 19723718282, 19412361350, 19100129746, 18787012928, 18473000017, 18158102323, 17842285833, 17525538691, 17207848708,
  16889237626, 16569676294, 16249099330, 15927547283, 15604993679, 15281401404, 14956796317, 14631118258, 14304402652, 13976575102,
  13647656810, 13317618984, 12986440801, 12654106352, 12320591363, 11985870356, 11649924435, 11312729965, 10974262446, 10634498154,
  10293404779, 9950978283, 9607163336, 9261928109, 8915239044, 8567060407, 8217354003, 7866080052, 7513195000, 7158653420,
  6802405975, 6444411217, 6084597284, 5722902376, 5359259465, 4993595030, 4625828381, 4255871092, 3883624602, 3508983351,
  3131816244, 2751982317, 2369319466, 1983638107, 1594715718, 1202280639, 806001091, 405456608, 0]

private def eVec130 : List Nat :=
[0, 3911962, 7820436, 11725385, 15626772, 19524559, 23418710, 27309189, 31195957, 35078979,
  38958217, 42833636, 46705198, 50572868, 54436609, 58296384, 62152158, 66003894, 69851557, 73695109,
  77534516, 81369742, 85200750, 89027505, 92849972, 96668115, 100481898, 104291285, 108096243, 111896735,
  115692727, 119484182, 123271067, 127053346, 130830985, 134603948, 138372201, 142135710, 145894439, 149648355,
  153397422, 157141608, 160880877, 164615195, 168344528, 172068843, 175788105, 179502281, 183211337, 186915239,
  190613954, 194307448, 197995687, 201678640, 205356271, 209028549, 212695440, 216356911, 220012929, 223663461,
  227308475, 230947939, 234581818, 238210082, 241832698, 245449633, 249060855, 252666332, 256266032, 259859923,
  263447974, 267030152, 270606426, 274176764, 277741135, 281299507, 284851849, 288398130, 291938318, 295472384,
  299000294, 302522020, 306037529, 309546792, 313049778, 316546455, 320036795, 323520766, 326998338, 330469481,
  333934165, 337392361, 340844038, 344289166, 347727716, 351159658, 354584963, 358003601, 361415544, 364820761,
  368219225, 371610905, 374995772, 378373799, 381744956, 385109215, 388466547, 391816924, 395160318, 398496699,
  401826040, 405148314, 408463491, 411771545, 415072447, 418366170, 421652686, 424931968, 428203988, 431468719,
  434726135, 437976207, 441218909, 444454215, 447682096, 450902528, 454115482, 457320933, 460518855, 463709220,
  466892004, 470067179, 473234720, 476394601, 479546796, 482691280, 485828026, 488957011, 492078207, 495191591,
  498297136, 501394818, 504484613, 507566494, 510640437, 513706418, 516764412, 519814395, 522856343, 525890230,
  528916034, 531933730, 534943294, 537944702, 540937931, 543922958, 546899758, 549868308, 552828585, 555780566,
  558724228, 561659548, 564586502, 567505069, 570415226, 573316950, 576210218, 579095009, 581971300, 584839069,
  587698294, 590548953, 593391025, 596224487, 599049319, 601865498, 604673004, 607471815, 610261909, 613043267,
  615815867, 618579689, 621334711, 624080912, 626818274, 629546775, 632266394, 634977112, 637678909, 640371765,
  643055660, 645730574, 648396487, 651053381, 653701236, 656340032, 658969750, 661590372, 664201878, 666804249,
  669397468, 671981514, 674556371, 677122018, 679678439, 682225614, 684763527, 687292158, 689811490, 692321505,
  694822187, 697313516, 699795476, 702268050, 704731220, 707184970, 709629282, 712064139, 714489526, 716905424,
  719311819, 721708692, 724096029, 726473813, 728842028, 731200658, 733549687, 735889100, 738218880, 740539013,
  742849483, 745150274, 747441373, 749722763, 751994430, 754256358, 756508534, 758750943, 760983570, 763206400,
  765419421, 767622617, 769815974, 771999479, 774173118, 776336877, 778490742, 780634701, 782768739, 784892845,
  787007003, 789111202, 791205429, 793289671, 795363915, 797428149, 799482361, 801526537, 803560666, 805584736,
  807598735, 809602650, 811596471, 813580186, 815553782, 817517250, 819470577, 821413752, 823346764, 825269603,
  827182257, 829084716, 830976969, 832859006, 834730817, 836592390, 838443717, 840284786, 842115589, 843936115,
  845746355, 847546298, 849335936, 851115260, 852884260, 854642926, 856391251, 858129225, 859856839, 861574085,
  863280954, 864977438, 866663528, 868339217, 870004496, 871659357, 873303793, 874937796, 876561357, 878174470,
  879777128, 881369322, 882951046, 884522293, 886083056, 887633328, 889173102, 890702372, 892221131, 893729373,
  895227092, 896714281, 898190935, 899657047, 901112613, 902557625, 903992079, 905415970, 906829291, 908232038,
  909624205, 911005788, 912376782, 913737181, 915086982, 916426179, 917754769, 919072747, 920380108, 921676849,
  922962966, 924238455, 925503311, 926757533, 928001115, 929234055, 930456348, 931667993, 932868986, 934059324,
  935239004, 936408024, 937566380, 938714071, 939851093, 940977445, 942093125, 943198129, 944292458, 945376107,
  946449076, 947511364, 948562968, 949603887, 950634120, 951653666, 952662523, 953660691, 954648169, 955624956,
  956591052, 957546455, 958491166, 959425184, 960348508, 961261140, 962163079, 963054324, 963934877, 964804738,
  965663907, 966512384, 967350171, 968177267, 968993675, 969799395, 970594428, 971378775, 972152438, 972915418,
  973667717, 974409336, 975140278, 975860543, 976570134, 977269054, 977957304, 978634886, 979301803, 979958058,
  980603654, 981238592, 981862876, 982476509, 983079493, 983671833, 984253531, 984824591, 985385016, 985934810,
  986473976, 987002519, 987520442, 988027749, 988524445, 989010534, 989486020, 989950907, 990405201, 990848905,
  991282025, 991704566, 992116532, 992517929, 992908761, 993289035, 993658755, 994017927, 994366557, 994704650,
  995032213, 995349251, 995655770, 995951776, 996237276, 996512276, 996776782, 997030802, 997274341, 997507407,
  997730006, 997942145, 998143831, 998335072, 998515875, 998686247, 998846195, 998995728, 999134852, 999263576,
  999381908, 999489855, 999587426, 999674628, 999751470, 999817961, 999874108, 999919921, 999955408, 999980577,
  999995438, 1000000000, 999994271, 999978261, 999951979, 999915434, 999868636, 999811594, 999744318, 999666817,
  999579102, 999481182, 999373067, 999254767, 999126293, 998987654, 998838861, 998679925, 998510855, 998331663,
  998142359, 997942955, 997733460, 997513886, 997284244, 997044545, 996794801, 996535022, 996265220, 995985406,
  995695593, 995395791, 995086014, 994766271, 994436577, 994096942, 993747378, 993387899, 993018515, 992639241,
  992250088, 991851069, 991442197, 991023484, 990594944, 990156589, 989708433, 989250488, 988782769, 988305288,
  987818059, 987321096, 986814412, 986298021, 985771938, 985236175, 984690746, 984135668, 983570952, 982996614,
  982412669, 981819130, 981216012, 980603330, 979981099, 979349334, 978708050, 978057261, 977396984, 976727232,
  976048022, 975359369, 974661289, 973953796, 973236908, 972510639, 971775006, 971030023, 970275709, 969512078,
  968739147, 967956932, 967165449, 966364716, 965554747, 964735561, 963907174, 963069603, 962222864, 961366974,
  960501950, 959627811, 958744572, 957852250, 956950865, 956040431, 955120969, 954192493, 953255023, 952308576,
  951353170, 950388823, 949415552, 948433376, 947442312, 946442379, 945433594, 944415977, 943389545, 942354318,
  941310312, 940257547, 939196041, 938125814, 937046883, 935959267, 934862986, 933758058, 932644502, 931522337,
  930391582, 929252256, 928104378, 926947968, 925783045, 924609628, 923427737, 922237390, 921038608, 919831410,
  918615815, 917391843, 916159514, 914918848, 913669864, 912412582, 911147022, 909873204, 908591147, 907300873,
  906002400, 904695749, 903380940, 902057993, 900726928, 899387766, 898040527, 896685231, 895321898, 893950549,
  892571204, 891183884, 889788608, 888385399, 886974277, 885555262, 884128377, 882693642, 881251079, 879800709,
  878342555, 876876638, 875402980, 873921602, 872432529, 870935781, 869431381, 867919352, 866399717, 864872497,
  863337717, 861795399, 860245566, 858688241, 857123447, 855551209, 853971548, 852384490, 850790056, 849188272,
  847579160, 845962744, 844339049, 842708098, 841069915, 839424525, 837771950, 836112216, 834445347, 832771367,
  831090300, 829402170, 827707003, 826004822, 824295652, 822579517, 820856442, 819126452, 817389571, 815645824,
  813895236, 812137831, 810373634, 808602669, 806824962, 805040537, 803249420, 801451634, 799647206, 797836159,
  796018518, 794194309, 792363556, 790526285, 788682519, 786832285, 784975606, 783112508, 781243016, 779367154,
  777484948, 775596422, 773701601, 771800511, 769893175, 767979619, 766059868, 764133946, 762201879, 760263690,
  758319405, 756369049, 754412646, 752450221, 750481798, 748507403, 746527060, 744540793, 742548628, 740550588,
  738546699, 736536984, 734521469, 732500177, 730473133, 728440362, 726401887, 724357733, 722307925, 720252486,
  718191441, 716124814, 714052629, 711974910, 709891681, 707802967, 705708790, 703609175, 701504146, 699393726,
  697277940, 695156811, 693030363, 690898619, 688761603, 686619338, 684471848, 682319157, 680161287, 677998263,
  675830107, 673656842, 671478492, 669295080, 667106628, 664913161, 662714700, 660511269, 658302890, 656089587,
  653871381, 651648312, 649420415, 647187729, 644950290, 642708134, 640461299, 638209819, 635953731, 633693070,
  631427871, 629158170, 626884000, 624605397, 622322393, 620035024, 617743323, 615447323, 613147057, 610842557,
  608533858, 606220990, 603903986, 601582877, 599257696, 596928474, 594595241, 592258028, 589916867, 587571787,
  585222819, 582869993, 580513338, 578152883, 575788658, 573420693, 571049015, 568673653, 566294636, 563911991,
  561525747, 559135932, 556742572, 554345695, 551945329, 549541499, 547134233, 544723557, 542309497, 539892079,
  537471330, 535047274, 532619937, 530189345, 527755522, 525318494, 522878284, 520434918, 517988419, 515538813,
  513086122, 510630370, 508171582, 505709780, 503244987, 500777227, 498306522, 495832895, 493356369, 490876965,
  488394706, 485909615, 483421711, 480931019, 478437558, 475941350, 473442416, 470940777, 468436454, 465929468,
  463419839, 460907587, 458392733, 455875297, 453355298, 450832756, 448307691, 445780122, 443250068, 440717549,
  438182584, 435645191, 433105389, 430563196, 428018631, 425471713, 422922458, 420370886, 417817014, 415260860,
  412702441, 410141774, 407578878, 405013769, 402446464, 399876980, 397305334, 394731543, 392155622, 389577589,
  386997459, 384415249, 381830975, 379244652, 376656297, 374065925, 371473551, 368879192, 366282861, 363684575,
  361084348, 358482195, 355878132, 353272173, 350664331, 348054623, 345443062, 342829663, 340214439, 337597405,
  334980371, 332363337, 329746303, 327129269, 324512235, 321895201, 319278167, 316661133, 314044099, 311427065,
  308810031, 306192997, 303575963, 300958929, 298341895, 295724861, 293107827, 290490793, 287873759, 285256725,
  282639691, 280022657, 277405623, 274788589, 272171555, 269554521, 266937487, 264320453, 261703419, 259086385,
  256469351, 253852317, 251235283, 248618249, 246001215, 243384181, 240767147, 238150113, 235533079, 232916045,
  230299011, 227681977, 225064943, 222447909, 219830875, 217213841, 214596807, 211979773, 209362739, 206745705,
  204128671, 201511637, 198894603, 196277569, 193660535, 191043501, 188426467, 185809433, 183192399, 180575365,
  177958331, 175341297, 172724263, 170107229, 167490195, 164873161, 162256127, 159639093, 157022059, 154405025,
  151787991, 149170957, 146553923, 143936889, 141319855, 138702821, 136085787, 133468753, 130851719, 128234685,
  125617651, 123000617, 120383583, 117766549, 115149515, 112532481, 109915447, 107298413, 104681379, 102064345,
  99447311, 96830277, 94213243, 91596209, 88979175, 86362141, 83745107, 81128073, 78511039, 75894005,
  73276971, 70659937, 68042903, 65425869, 62808835, 60191801, 57574767, 54957733, 52340699, 49723665,
  47106630, 44489595, 41872560, 39255525, 36638490, 34021455, 31404420, 28787385, 26170350, 23553315,
  20936280, 18319245, 15702210, 13085175, 10468140, 7851105, 5234070, 2617035, 0]

private def u130 : List Nat :=
[0, 355653246, 710586986, 1064801221, 1418295951, 1771071176, 2123126896, 2474463111, 2825079821, 3174977026,
  3524154726, 3872612921, 4220351611, 4567370796, 4913670476, 5259250651, 5604111321, 5948252486, 6291674146, 6634376302,
  6976358953, 7317622099, 7658165740, 7997989876, 8337094507, 8675479633, 9013145254, 9350091370, 9686317981, 10021825087,
  10356612689, 10690680786, 11024029378, 11356658465, 11688568047, 12019758124, 12350228696, 12679979763, 13009011325, 13337323382,
  13664915934, 13991788981, 14317942523, 14643376560, 14968091093, 15292086120, 15615361642, 15937917659, 16259754170, 16580871176,
  16901268677, 17220946673, 17539905164, 17858144150, 18175663630, 18492463605, 18808544075, 19123905040, 19438546499, 19752468453,
  20065670902, 20378153846, 20689917284, 21000961217, 21311285644, 21620890566, 21929775983, 22237941894, 22545388300, 22852115200,
  23158122595, 23463410484, 23767978868, 24071827746, 24374957119, 24677366986, 24979057348, 25280028204, 25580279555, 25879811400,
  26178623740, 26476716574, 26774089903, 27070743726, 27366678044, 27661892856, 27956388163, 28250163965, 28543220261, 28835557052,
  29127174338, 29418072118, 29708250393, 29997709162, 30286448426, 30574468185, 30861768439, 31148349187, 31434210430, 31719352168,
  32003774401, 32287477129, 32570460352, 32852724070, 33134268283, 33415092991, 33695198194, 33974583893, 34253250087, 34531196776,
  34808423961, 35084931641, 35360719816, 35635788487, 35910137653, 36183767315, 36456677472, 36728868125, 37000339274, 37271090918,
  37541123058, 37810435694, 38079028826, 38346902454, 38614056577, 38880491196, 39146206311, 39411201922, 39675478029, 39939034632,
  40201871731, 40463989326, 40725387417, 40986066004, 41246025087, 41505264665, 41763784739, 42021585309, 42278666375, 42535027937,
  42790669995, 43045592549, 43299795598, 43553279143, 43806043183, 44058087719, 44309412751, 44560018278, 44809904300, 45059070818,
  45307517831, 45555245339, 45802253342, 46048541840, 46294110833, 46538960321, 46783090304, 47026500782, 47269191754, 47511163221,
  47752415182, 47992947638, 48232760588, 48471854032, 48710227970, 48947882402, 49184817328, 49421032748, 49656528661, 49891305068,
  50125361968, 50358699362, 50591317249, 50823215629, 51054394502, 51284853868, 51514593727, 51743614079, 51971914924, 52199496262,
  52426358092, 52652500415, 52877923231, 53102626539, 53326610340, 53549874633, 53772419419, 53994244697, 54215350468, 54435736731,
  54655403487, 54874350735, 55092578476, 55310086709, 55526875435, 55742944654, 55958294365, 56172924569, 56386835266, 56600026457,
  56812498141, 57024250318, 57235282989, 57445596153, 57655189811, 57864063963, 58072218609, 58279653750, 58486369385, 58692365515,
  58897642140, 59102199260, 59306036876, 59509154987, 59711553594, 59913232698, 60114192298, 60314432395, 60513952989, 60712754080,
  60910835669, 61108197756, 61304840341, 61500763424, 61695967006, 61890451086, 62084215665, 62277260744, 62469586322, 62661192400,
  62852078978, 63042246056, 63231693634, 63420421713, 63608430292, 63795719372, 63982288953, 64168139034, 64353269616, 64537680699,
  64721372283, 64904344368, 65086596954, 65268130041, 65448943629, 65629037717, 65808412306, 65987067395, 66165002984, 66342219073,
  66518715662, 66694492751, 66869550339, 67043888426, 67217507012, 67390406096, 67562585678, 67734045758, 67904786335, 68074807409,
  68244108979, 68412691045, 68580553606, 68747696662, 68914120213, 69079824258, 69244808796, 69409073827, 69572619350, 69735445365,
  69897551872, 70058938869, 70219606356, 70379554333, 70538782800, 70697291755, 70855081198, 71012151128, 71168501545, 71324132448,
  71479043837, 71633235712, 71786708071, 71939460915, 72091494243, 72242808055, 72393402350, 72543277128, 72692432388, 72840868130,
  72988584354, 73135581060, 73281858248, 73427415917, 73572254067, 73716372699, 73859771812, 74002451406, 74144411481, 74285652038,
  74426173076, 74565974596, 74705056598, 74843419082, 74981062049, 75117985499, 75254189432, 75389673849, 75524438751, 75658484138,
  75791810011, 75924416371, 76056303219, 76187470555, 76317918380, 76447646696, 76576655503, 76704944803, 76832514596, 76959364884,
  77085495668, 77210906949, 77335598729, 77459571009, 77582823790, 77705357074, 77827170862, 77948265156, 78068639957, 78188295267,
  78307231087, 78425447419, 78542944265, 78659721626, 78775779503, 78891117898, 79005736813, 79119636249, 79232816207, 79345276689,
  79457017696, 79568039229, 79678341289, 79787923878, 79896786996, 80004930644, 80112354823, 80219059533, 80325044774, 80430310547,
  80534856852, 80638683689, 80741791057, 80844178956, 80945847385, 81046796344, 81147025832, 81246535847, 81345326388, 81443397454,
  81540749044, 81637381155, 81733293786, 81828486934, 81922960598, 82016714775, 82109749462, 82202064658, 82293660359, 82384536563,
  82474693267, 82564130468, 82652848162, 82740846347, 82828125020, 82914684177, 83000523816, 83085643933, 83170044524, 83253725587,
  83336687118, 83418929114, 83500451571, 83581254486, 83661337857, 83740701680, 83819345952, 83897270670, 83974475831, 84050961432,
  84126727471, 84201773945, 84276100852, 84349708189, 84422595954, 84494764146, 84566212762, 84636941801, 84706951262, 84776241143,
  84844811443, 84912662162, 84979793299, 85046204853, 85111896825, 85176869215, 85241122023, 85304655249, 85367468895, 85429562962,
  85490937451, 85551592364, 85611527703, 85670743470, 85729239668, 85787016300, 85844073368, 85900410876, 85956028828, 86010927228,
  86065106080, 86118565388, 86171305157, 86223325393, 86274626100, 86325207284, 86375068951, 86424211107, 86472633758, 86520336911,
  86567320572, 86613584749, 86659129448, 86703954677, 86748060443, 86791446754, 86834113617, 86876061040, 86917289031, 86957797599,
  86997586751, 87036656495, 87075006840, 87112637793, 87149549362, 87185741556, 87221214382, 87255967848, 87290001962, 87323316731,
  87355912162, 87387788262, 87418945038, 87449382496, 87479100641, 87508099479, 87536379015, 87563939254, 87590780199, 87616901853,
  87642304219, 87666987298, 87690951091, 87714195598, 87736720818, 87758526750, 87779613389, 87799980732, 87819628772, 87838557503,
  87856766916, 87874257000, 87891027744, 87907079134, 87922411154, 87937023789, 87950917021, 87964090831, 87976545200, 87988280107,
  87999295532, 88009591453, 88019167848, 88028024695, 88036161972, 88043579656, 88050277725, 88056256156, 88061514928, 88066054018,
  88069873405, 88072973067, 88075352984, 88077013136, 88077953504, 88078174069, 88077674814, 88076455721, 88074516774, 88071857959,
  88068479261, 88064380667, 88059562166, 88054023747, 88047765400, 88040787117, 88033088891, 88024670716, 88015532588, 88005674504,
  87995096462, 87983798461, 87971780503, 87959042591, 87945584728, 87931406920, 87916509174, 87900891499, 87884553905, 87867496404,
  87849719009, 87831221734, 87812004596, 87792067612, 87771410802, 87750034186, 87727937786, 87705121625, 87681585727, 87657330119,
  87632354827, 87606659880, 87580245307, 87553111139, 87525257407, 87496684144, 87467391384, 87437379161, 87406647510, 87375196468,
  87343026071, 87310136357, 87276527364, 87242199130, 87207151694, 87171385096, 87134899376, 87097694573, 87059770727, 87021127878,
  86981766066, 86941685331, 86900885712, 86859367248, 86817129977, 86774173937, 86730499165, 86686105697, 86640993569, 86595162815,
  86548613467, 86501345557, 86453359116, 86404654171, 86355230749, 86305088874, 86254228569, 86202649855, 86150352748, 86097337264,
  86043603415, 85989151210, 85933980656, 85878091754, 85821484504, 85764158901, 85706114936, 85647352595, 85587871861, 85527672711,
  85466755118, 85405119048, 85342764462, 85279691316, 85215899559, 85151389132, 85086159971, 85020212004, 84953545151, 84886159324,
  84818054425, 84749230349, 84679686979, 84609424189, 84538441842, 84466739789, 84394317868, 84321175905, 84247313711, 84172731083,
  84097427799, 84021403622, 83944658331, 83867191725, 83789003618, 83710093843, 83630462246, 83550108692, 83469033064, 83387235257,
  83304715180, 83221472757, 83137507925, 83052820637, 82967410857, 82881278563, 82794423744, 82706846403, 82618546554, 82529524221,
  82439779441, 82349312260, 82258122735, 82166210933, 82073576929, 81980220808, 81886142664, 81791342599, 81695820723, 81599577154,
  81502612016, 81404925441, 81306517567, 81207388539, 81107538507, 81006967628, 80905676062, 80803663975, 80700931537, 80597478921,
  80493306308, 80388413877, 80282801819, 80176470335, 80069419629, 79961649906, 79853161371, 79743954230, 79634028689, 79523384954,
  79412023231, 79299943729, 79187146656, 79073632217, 78959400617, 78844452056, 78728786732, 78612404839, 78495306569, 78377492110,
  78258961644, 78139715349, 78019753399, 77899075962, 77777683200, 77655575269, 77532752319, 77409214496, 77284961939, 77159994780,
  77034313140, 76907917134, 76780806865, 76652982428, 76524443909, 76395191382, 76265224910, 76134544544, 76003150324, 75871042278,
  75738220420, 75604684751, 75470435259, 75335471918, 75199794686, 75063403504, 74926298299, 74788478979, 74649945435, 74510697540,
  74370735148, 74230058094, 74088666191, 73946559232, 73803736988, 73660199207, 73515945614, 73370975909, 73225289767, 73078886835,
  72931766733, 72783929054, 72635373359, 72486099180, 72336106018, 72185393338, 72033960571, 71881807111, 71728932313, 71575335493,
  71421015924, 71265972834, 71110205407, 70953712777, 70796494027, 70638548186, 70479874226, 70320471057, 70160337526, 69999472410,
  69837874414, 69675542163, 69512474197, 69348668966, 69184124818, 69018839991, 68852812606, 68686040644, 68518521937, 68350254140,
  68181234698, 68011465735, 67840949418, 67669687795, 67497682752, 67324936222, 67151450102, 66977226970, 66802268044, 66626575151,
  66450150080, 66272994583, 66095110375, 65916499133, 65737162498, 65557102071, 65376319373, 65194815932, 65012593238, 64829652743,
  64645995862, 64461623972, 64276538364, 64090740338, 63904231158, 63717012047, 63529084191, 63340448687, 63151106643, 62961059128,
  62770307172, 62578851766, 62386693859, 62193834363, 62000274148, 61806013990, 61611054679, 61415396964, 61219041552, 61021989109,
  60824240259, 60625796258, 60426658880, 60226828490, 60026305523, 59825090255, 59623182919, 59420583820, 59217293099, 59013310851,
  58808637856, 58603274110, 58397219561, 58190474110, 57983037607, 57774909855, 57566090607, 57356579696, 57146376770, 56935481427,
  56723893210, 56511611747, 56298636473, 56084966765, 55870602088, 55655541705, 55439785261, 55223332046, 55006181136, 54788331546,
  54569782226, 54350532062, 54130580034, 53909924891, 53688565314, 53466499912, 53243727221, 53020245876, 52796054261, 52571150680,
  52345533358, 52119200699, 51892150896, 51664381654, 51435891006, 51206676796, 50976736601, 50746068215, 50514668985, 50282536552,
  50049668003, 49816060610, 49581711444, 49346617440, 49110775432, 48874182094, 48636833927, 48398727316, 48159858491, 47920223522,
  47679818327, 47438638608, 47196680068, 46953938017, 46710407557, 46466083569, 46220960699, 45975033340, 45728295623, 45480741388,
  45232364173, 44983157187, 44733113372, 44482225172, 44230484613, 43977883266, 43724412203, 43470061943, 43214822399, 42958682801,
  42701631652, 42443656534, 42184744041, 41924879622, 41664047380, 41402229829, 41139407528, 40875558633, 40610658233, 40344676632,
  40078219382, 39811294406, 39543888325, 39275982155, 39007583837, 38738690490, 38469392810, 38199516497, 37929141836, 37658265816,
  37386885383, 37114997443, 36842598857, 36569686444, 36296256977, 36022301281, 35747821944, 35472815598, 35197278825, 34921208158,
  34644600078, 34367444822, 34089744963, 33811496820, 33532696667, 33253340696, 32973418585, 32692932893, 32411879656, 32130254818,
  31848054271, 31565273840, 31281909281, 30997956279, 30713403519, 30428253474, 30142501606, 29856143296, 29569173845, 29281588470,
  28993470078, 28704887048, 28415658040, 28125792667, 27835270650, 27544086489, 27252249971, 26959740008, 26666550806, 26372771482,
  26078300844, 25783132711, 25487260807, 25190678695, 24893379819, 24595357501, 24296622039, 23997149271, 23696932075, 23395963134,
  23094253004, 22791776005, 22488524346, 22184508736, 21879702237, 21574154041, 21267817291, 20960663730, 20652684353, 20343869883,
  20034210823, 19723718283, 19412361351, 19100129747, 18787012929, 18473000018, 18158102324, 17842285834, 17525538692, 17207848709,
  16889237627, 16569676295, 16249099331, 15927547284, 15604993680, 15281401405, 14956796318, 14631118259, 14304402653, 13976575103,
  13647656811, 13317618985, 12986440802, 12654106353, 12320591364, 11985870357, 11649924436, 11312729966, 10974262447, 10634498155,
  10293404780, 9950978284, 9607163337, 9261928110, 8915239045, 8567060408, 8217354004, 7866080053, 7513195001, 7158653421,
  6802405976, 6444411218, 6084597285, 5722902377, 5359259466, 4993595031, 4625828382, 4255871093, 3883624603, 3508983352,
  3131816245, 2751982318, 2369319467, 1983638108, 1594715719, 1202280640, 806001092, 405456609, 0]

private def c170_m0 : List Nat :=
[0, 303827575, 607048566, 909662896, 1211670488, 1513071266, 1813865154, 2114052075, 2413631953, 2712604713,
  3010970279, 3308728575, 3605879527, 3902423059, 4198359096, 4493687564, 4788408388, 5082521494, 5376026808, 5668924256,
  5961213764, 6252895259, 6543968667, 6834433915, 7124290930, 7413539639, 7702179970, 7990211850, 8277635207, 8564449969,
  8850656064, 9136253421, 9421241968, 9705621634, 9989392348, 10272554039, 10555106637, 10837050071, 11118384270, 11399109165,
  11679224686, 11958730763, 12237627327, 12515914309, 12793591640, 13070659250, 13347117072, 13622965037, 13898203076, 14172831122,
  14446849107, 14720256964, 14993054625, 15265242023, 15536819092, 15807785764, 16078141974, 16347887655, 16617022741, 16885547166,
  17153460865, 17420763772, 17687455823, 17953536952, 18219007095, 18483866188, 18748114166, 19011750966, 19274776523, 19537190775,
  19798993658, 20060185109, 20320765066, 20580733466, 20840090246, 21098835345, 21356968701, 21614490252, 21871399938, 22127697697,
  22383383468, 22638457191, 22892918806, 23146768252, 23400005470, 23652630400, 23904642983, 24156043160, 24406830872, 24657006061,
  24906568669, 25155518637, 25403855908, 25651580424, 25898692129, 26145190965, 26391076875, 26636349803, 26881009693, 27125056489,
  27368490136, 27611310578, 27853517760, 28095111627, 28336092125, 28576459199, 28816212795, 29055352860, 29293879340, 29531792182,
  29769091332, 30005776738, 30241848348, 30477306109, 30712149970, 30946379878, 31179995783, 31412997633, 31645385377, 31877158965,
  32108318347, 32338863472, 32568794290, 32798110752, 33026812808, 33254900410, 33482373508, 33709232054, 33935476000, 34161105297,
  34386119897, 34610519753, 34834304818, 35057475044, 35280030385, 35501970793, 35723296222, 35944006626, 36164101959, 36383582175,
  36602447229, 36820697075, 37038331667, 37255350961, 37471754912, 37687543475, 37902716606, 38117274261, 38331216395, 38544542965,
  38757253926, 38969349235, 39180828849, 39391692725, 39601940819, 39811573088, 40020589490, 40228989982, 40436774522, 40643943067,
  40850495575, 41056432005, 41261752314, 41466456461, 41670544405, 41874016104, 42076871517, 42279110604, 42480733323, 42681739634,
  42882129497, 43081902871, 43281059717, 43479599994, 43677523663, 43874830684, 44071521019, 44267594628, 44463051472, 44657891513,
  44852114712, 45045721031, 45238710432, 45431082878, 45622838330, 45813976752, 46004498106, 46194402356, 46383689465, 46572359396,
  46760412114, 46947847582, 47134665765, 47320866628, 47506450135, 47691416252, 47875764944, 48059496177, 48242609917, 48425106131,
  48606984784, 48788245844, 48968889278, 49148915054, 49328323139, 49507113501, 49685286109, 49862840932, 50039777938, 50216097097,
  50391798379, 50566881754, 50741347192, 50915194664, 51088424141, 51261035594, 51433028996, 51604404318, 51775161533, 51945300613,
  52114821532, 52283724263, 52452008781, 52619675059, 52786723072, 52953152796, 53118964205, 53284157276, 53448731984, 53612688307,
  53776026221, 53938745703, 54100846732, 54262329285, 54423193341, 54583438879, 54743065878, 54902074317, 55060464177, 55218235438,
  55375388081, 55531922088, 55687837440, 55843134119, 55997812107, 56151871388, 56305311944, 56458133759, 56610336818, 56761921104,
  56912886602, 57063233298, 57212961177, 57362070225, 57510560428, 57658431772, 57805684245, 57952317834, 58098332527, 58243728312,
  58388505177, 58532663111, 58676202103, 58819122143, 58961423220, 59103105325, 59244168448, 59384612579, 59524437709, 59663643830,
  59802230933, 59940199011, 60077548055, 60214278057, 60350389010, 60485880907, 60620753741, 60755007506, 60888642194, 61021657800,
  61154054317, 61285831739, 61416990060, 61547529275, 61677449378, 61806750364, 61935432227, 62063494962, 62190938563, 62317763025,
  62443968344, 62569554514, 62694521529, 62818869385, 62942598076, 63065707597, 63188197942, 63310069106, 63431321082, 63551953865,
  63671967449, 63791361828, 63910136994, 64028292941, 64145829662, 64262747148, 64379045392, 64494724386, 64609784120, 64724224585,
  64838045771, 64951247667, 65063830262, 65175793545, 65287137502, 65397862121, 65507967389, 65617453291, 65726319814, 65834566944,
  65942194666, 66049202966, 66155591829, 66261361240, 66366511184, 66471041647, 66574952615, 66678244072, 66780916005, 66882968399,
  66984401241, 67085214517, 67185408213, 67284982317, 67383936816, 67482271698, 67579986951, 67677082564, 67773558526, 67869414827,
  67964651457, 68059268408, 68153265670, 68246643236, 68339401099, 68431539252, 68523057690, 68613956407, 68704235399, 68793894663,
  68882934195, 68971353994, 69059154058, 69146334388, 69232894983, 69318835845, 69404156976, 69488858379, 69572940058, 69656402018,
  69739244265, 69821466805, 69903069646, 69984052797, 70064416267, 70144160066, 70223284205, 70301788697, 70379673555, 70456938793,
  70533584426, 70609610471, 70685016944, 70759803863, 70833971247, 70907519116, 70980447490, 71052756391, 71124445842, 71195515866,
  71265966487, 71335797731, 71405009624, 71473602193, 71541575466, 71608929472, 71675664240, 71741779801, 71807276186, 71872153427,
  71936411557, 72000050610, 72063070620, 72125471623, 72187253654, 72248416750, 72308960948, 72368886286, 72428192804, 72486880540,
  72544949535, 72602399830, 72659231466, 72715444484, 72771038927, 72826014838, 72880372260, 72934111237, 72987231814, 73039734035,
  73091617944, 73142883587, 73193531010, 73243560258, 73292971377, 73341764413, 73389939412, 73437496420, 73484435484, 73530756650,
  73576459964, 73621545472, 73666013221, 73709863256, 73753095622, 73795710365, 73837707530, 73879087161, 73919849303, 73959993999,
  73999521292, 74038431225, 74076723839, 74114399175, 74151457274, 74187898175, 74223721916, 74258928535, 74293518068, 74327490551,
  74360846018, 74393584501, 74425706032, 74457210641, 74488098357, 74518369206, 74548023214, 74577060404, 74605480798, 74633284416,
  74660471275, 74687041391, 74712994777, 74738331444, 74763051400, 74787154651, 74810641200, 74833511048, 74855764192, 74877400626,
  74898420341, 74918823325, 74938609563, 74957779034, 74976331716, 74994267581, 75011586597, 75028288729, 75044373936, 75059842172,
  75074693387, 75088927526, 75102544527, 75115544323, 75127926840, 75139691999, 75150839713, 75161369889, 75171282424, 75180577209,
  75189254125, 75197313044, 75204753847, 75211576424, 75217780677, 75223366520, 75228333876, 75232682675, 75236412857, 75239524370,
  75242017168, 75243891216, 75245146484, 75245782951, 75245800602, 75245199431, 75243979438, 75242140631, 75239683023, 75236606634,
  75232911491, 75228597628, 75223665084, 75218113904, 75211944138, 75205155843, 75197749082, 75189723924, 75181080443, 75171818718,
  75161938832, 75151440875, 75140324940, 75128591125, 75116239532, 75103270267, 75089683441, 75075479168, 75060657567, 75045218759,
  75029162870, 75012490029, 74995200368, 74977294023, 74958771133, 74939631839, 74919876286, 74899504619, 74878516991, 74856913554,
  74834694461, 74811859868, 74788409933, 74764344816, 74739664678, 74714369683, 74688459995, 74661935781, 74634797207, 74607044440,
  74578677650, 74549697007, 74520102681, 74489894842, 74459073662, 74427639311, 74395591961, 74362931783, 74329658948, 74295773627,
  74261275989, 74226166204, 74190444441, 74154110868, 74117165651, 74079608956, 74041440947, 74002661787, 73963271637, 73923270656,
  73882659001, 73841436828, 73799604293, 73757161555, 73714108771, 73670446094, 73626173674, 73581291658, 73535800189, 73489699406,
  73442989445, 73395670439, 73347742519, 73299205810, 73250060433, 73200306503, 73149944130, 73098973420, 73047394472, 72995207382,
  72942412238, 72889009123, 72834998114, 72780379282, 72725152690, 72669318397, 72612876453, 72555826905, 72498169790, 72439905140,
  72381032978, 72321553319, 72261466169, 72200771527, 72139469383, 72077559717, 72015042501, 71951917696, 71888185254, 71823845117,
  71758897217, 71693341475, 71627177801, 71560406095, 71493026245, 71425038126, 71356441601, 71287236520, 71217422722, 71147000029,
  71075968253, 71004327189, 70932076619, 70859216309, 70785746009, 70711665454, 70636974361, 70561672432, 70485759349, 70409234776,
  70332098358, 70254349722, 70175988473, 70097014195, 70017426452, 69937224783, 69856408705, 69774977710, 69692931264, 69610268805,
  69526989746, 69443093468, 69358579323, 69273446631, 69187694679, 69101322717, 69014329960, 68926715581, 68838478714, 68749618447,
  68660133822, 68570023830, 68479287408, 68387923436, 68295930728, 68203308032, 68110054018, 68016167272, 67921646286, 67826489442,
  67730694991, 67634264402, 67537199125, 67439500955, 67341171835, 67242213142, 67142626235, 67042412427, 66941573040, 66840109376,
  66738022719, 66635314333, 66531985438, 66428037262, 66323471014, 66218287883, 66112489041, 66006075613, 65899048680, 65791409357,
  65683158794, 65574298014, 65464827994, 65354749801, 65244064456, 65132772989, 65020876551, 64908376077, 64795272453, 64681566576,
  64567259380, 64452351722, 64336844440, 64220738353, 64104034260, 63986732941, 63868835185, 63750341763, 63631253395, 63511570782,
  63391294635, 63270425645, 63148964547, 63026911991, 62904268513, 62781034692, 62657211087, 62532798786, 62407797847, 62282208798,
  62156032148, 62029268384, 61901917972, 61773981357, 61645458963, 61516351191, 61386658388, 61256380912, 61125519100, 60994073267,
  60862043706, 60729430687, 60596234420, 60462455131, 60328093022, 60193148271, 60057621034, 59921511405, 59784819492, 59647545379,
  59509689125, 59371250766, 59232230313, 59092627751, 58952443040, 58811676074, 58670326762, 58528394986, 58385880603, 58242783442,
  58099103305, 57954840483, 57809995668, 57664568481, 57518558601, 57371965590, 57224788980, 57077028363, 56928683211, 56779752963,
  56630237587, 56480136455, 56329448906, 56178174246, 56026311749, 55873860652, 55720820159, 55567189538, 55412967920, 55258154400,
  55102748033, 54946747943, 54790153107, 54632962464, 54475175021, 54316789632, 54157805448, 53998221348, 53838036052, 53677248235,
  53515856525, 53353859501, 53191255818, 53028043954, 52864222337, 52699789343, 52534743292, 52369082581, 52202805416, 52035909943,
  51868394249, 51700256559, 51531494936, 51362107071, 51192090907, 51021444242, 50850164669, 50678249948, 50505697498, 50332504960,
  50158669552, 49984188634, 49809059410, 49633278979, 49456844363, 49279752459, 49102000032, 48923583754, 48744500177, 48564745730,
  48384316723, 48203209298, 48021419593, 47838943446, 47655776530, 47471914347, 47287352213, 47102085248, 46916108366, 46729416253,
  46542003360, 46353863879, 46164991792, 45975380692, 45785023846, 45593914165, 45402044169, 45209405944, 45015991102, 44821790722,
  44626795313, 44430994666, 44234377799, 44036932836, 43838646850, 43639505673, 43439493609, 43238593083, 43036784106, 42834042622,
  42630913337, 42427394511, 42223545983, 42019394999, 41814847138, 41609900596, 41404549286, 41198795632, 40992637775, 40786073834,
  40579101910, 40371715695, 40163917640, 39955705784, 39747078146, 39538032723, 39328562971, 39118662260, 38908337632, 38697596214,
  38486417395, 38274794316, 38062743524, 37850258128, 37637340667, 37424012830, 37210238842, 36996011559, 36781333473, 36566212011,
  36350634968, 36134599914, 35918104381, 35701145891, 35483721924, 35265835035, 35047482674, 34828657088, 34609355621, 34389580861,
  34169330119, 33948611316, 33727411069, 33505710392, 33283517223, 33060828679, 32837735452, 32614063239, 32389892324, 32165219691,
  31940042285, 31714357007, 31488160716, 31261450227, 31034222311, 30806467789, 30578189246, 30349383310, 30120046560, 29890175525,
  29659766683, 29428810267, 29197308847, 28965258737, 28732656207, 28499497446, 28265772128, 28031482807, 27796625516, 27561196194,
  27325190729, 27088604942, 26851434584, 26613675335, 26375315876, 26136358675, 25896799189, 25656632794, 25415854785, 25174460375,
  24932532465, 24690139428, 24447099919, 24203423546, 23959090023, 23714093844, 23468444790, 23222121767, 22975118975, 22727525524,
  22479240215, 22230256860, 21980569176, 21730170718, 21479054923, 21227215106, 20974661556, 20721370103, 20467333616, 20212544771,
  19957014114, 19700715956, 19443642497, 19185804436, 18927174824, 18667802845, 18407641629, 18146662909, 17884857668, 17622216617,
  17358730248, 17094409658, 16829223923, 16563162748, 16296215578, 16028371519, 15759641866, 15489992591, 15219411821, 14947887350,
  14675440903, 14402043311, 14127629173, 13852239017, 13575846350, 13298414035, 13019967909, 12740447788, 12459889071, 12178217336,
  11895453757, 11611569513, 11326543750, 11040360527, 10752995536, 10464423264, 10174624775, 9883576394, 9591253579, 9297632558,
  9002680971, 8706394729, 8408718444, 8109620227, 7809066452, 7507021315, 7203446542, 6898302269, 6591544848, 6283128751,
  5973004527, 5661130603, 5347434975, 5031855687, 4714325531, 4394770781, 4073110511, 3749256020, 3423108421, 3094561763,
  2763484475, 2429734994, 2093150450, 1753540235, 1410680395, 1064297122, 714055055, 359526566, 0]

private def c170_out : List Nat :=
[0, 297931269, 595262823, 891994639, 1188126694, 1483658963, 1778591423, 2072924051, 2366656823, 2659789716,
  2952322706, 3244255770, 3535588885, 3826322027, 4116455174, 4405988302, 4694921389, 4983254411, 5270987345, 5558120169,
  5844652859, 6130585393, 6415917748, 6700649902, 6984781831, 7268313514, 7551244927, 7833576048, 8115306855, 8396437325,
  8676967436, 8956897166, 9236226493, 9514955394, 9793083847, 10070611831, 10347539323, 10623866301, 10899592744, 11174718629,
  11449243935, 11723168640, 11996492723, 12269216162, 12541338935, 12812861021, 13083782399, 13354103047, 13623822944, 13892942069,
  14161460401, 14429377918, 14696694600, 14963410426, 15229525375, 15495039426, 15759952558, 16024264751, 16287975984, 16551086236,
  16813595488, 17075503718, 17336810907, 17597517034, 17857622080, 18117126024, 18376028846, 18634330526, 18892031045, 19149130383,
  19405628520, 19661525437, 19916821114, 20171515532, 20425608671, 20679100513, 20931991038, 21184280227, 21435968061, 21687054522,
  21937539590, 22187423247, 22436705474, 22685386253, 22933465566, 23180943394, 23427819719, 23674094523, 23919767788, 24164839496,
  24409309629, 24653178169, 24896445099, 25139110402, 25381174060, 25622636055, 25863496371, 26103754990, 26343411895, 26582467069,
  26820920496, 27058772159, 27296022041, 27532670126, 27768716397, 28004160838, 28239003433, 28473244166, 28706883020, 28939919980,
  29172355030, 29404188155, 29635419338, 29866048564, 30096075818, 30325501085, 30554324349, 30782545595, 31010164808, 31237181974,
  31463597077, 31689410103, 31914621037, 32139229864, 32363236570, 32586641141, 32809443562, 33031643819, 33253241898, 33474237784,
  33694631464, 33914422924, 34133612150, 34352199128, 34570183844, 34787566285, 35004346437, 35220524286, 35436099819, 35651073023,
  35865443884, 36079212388, 36292378523, 36504942274, 36716903629, 36928262574, 37139019096, 37349173182, 37558724818, 37767673991,
  37976020688, 38183764896, 38390906601, 38597445790, 38803382450, 39008716567, 39213448128, 39417577120, 39621103530, 39824027344,
  40026348549, 40228067132, 40429183079, 40629696377, 40829607012, 41028914972, 41227620243, 41425722811, 41623222664, 41820119788,
  42016414169, 42212105795, 42407194652, 42601680726, 42795564005, 42988844475, 43181522123, 43373596936, 43565068901, 43755938005,
  43946204234, 44135867576, 44324928017, 44513385544, 44701240145, 44888491807, 45075140517, 45261186262, 45446629030, 45631468808,
  45815705583, 45999339343, 46182370076, 46364797769, 46546622410, 46727843987, 46908462488, 47088477902, 47267890216, 47446699419,
  47624905499, 47802508444, 47979508244, 48155904887, 48331698362, 48506888658, 48681475765, 48855459671, 49028840367, 49201617842,
  49373792085, 49545363087, 49716330838, 49886695327, 50056456546, 50225614485, 50394169135, 50562120486, 50729468530, 50896213258,
  51062354662, 51227892734, 51392827465, 51557158847, 51720886873, 51884011535, 52046532825, 52208450737, 52369765264, 52530476398,
  52690584134, 52850088465, 53008989385, 53167286888, 53324980968, 53482071620, 53638558839, 53794442620, 53949722958, 54104399848,
  54258473286, 54411943268, 54564809790, 54717072848, 54868732438, 55019788558, 55170241204, 55320090374, 55469336064, 55617978273,
  55766016998, 55913452237, 56060283988, 56206512250, 56352137021, 56497158300, 56641576086, 56785390378, 56928601176, 57071208479,
  57213212286, 57354612598, 57495409414, 57635602735, 57775192561, 57914178893, 58052561731, 58190341076, 58327516928, 58464089289,
  58600058160, 58735423542, 58870185436, 59004343844, 59137898767, 59270850206, 59403198164, 59534942641, 59666083640, 59796621162,
  59926555208, 60055885781, 60184612882, 60312736512, 60440256674, 60567173368, 60693486596, 60819196360, 60944302660, 61068805498,
  61192704875, 61316000791, 61438693247, 61560782244, 61682267782, 61803149860, 61923428478, 62043103636, 62162175333, 62280643567,
  62398508337, 62515769641, 62632427476, 62748481839, 62863932727, 62978780136, 63093024061, 63206664497, 63319701439, 63432134880,
  63543964813, 63655191230, 63765814123, 63875833481, 63985249295, 64094061554, 64202270246, 64309875360, 64416876883, 64523274802,
  64629069104, 64734259776, 64838846804, 64942830174, 65046209872, 65148985884, 65251158195, 65352726791, 65453691658, 65554052781,
  65653810146, 65752963739, 65851513545, 65949459551, 66046801744, 66143540109, 66239674634, 66335205306, 66430132112, 66524455040,
  66618174079, 66711289217, 66803800443, 66895707747, 66987011119, 67077710549, 67167806029, 67257297550, 67346185104, 67434468685,
  67522148285, 67609223899, 67695695522, 67781563148, 67866826774, 67951486397, 68035542013, 68118993621, 68201841220, 68284084809,
  68365724389, 68446759961, 68527191526, 68607019087, 68686242648, 68764862212, 68842877784, 68920289370, 68997096976, 69073300610,
  69148900279, 69223895993, 69298287761, 69372075593, 69445259500, 69517839494, 69589815588, 69661187795, 69731956129, 69802120605,
  69871681239, 69940638048, 70008991048, 70076740257, 70143885694, 70210427379, 70276365331, 70341699571, 70406430120, 70470557000,
  70534080234, 70596999845, 70659315857, 70721028294, 70782137181, 70842642544, 70902544410, 70961842805, 71020537756, 71078629291,
  71136117439, 71193002229, 71249283689, 71304961849, 71360036740, 71414508391, 71468376834, 71521642099, 71574304218, 71626363222,
  71677819144, 71728672014, 71778921865, 71828568729, 71877612638, 71926053625, 71973891721, 72021126959, 72067759370, 72113788987,
  72159215841, 72204039963, 72248261385, 72291880137, 72334896250, 72377309754, 72419120679, 72460329053, 72500934906, 72540938265,
  72580339157, 72619137609, 72657333647, 72694927295, 72731918577, 72768307517, 72804094136, 72839278455, 72873860493, 72907840269,
  72941217800, 72973993102, 73006166189, 73037737073, 73068705766, 73099072277, 73128836613, 73157998780, 73186558782, 73214516621,
  73241872296, 73268625804, 73294777140, 73320326296, 73345273263, 73369618027, 73393360573, 73416500882, 73439038933, 73460974701,
  73482308157, 73503039271, 73523168006, 73542694324, 73561618182, 73579939533, 73597658326, 73614774504, 73631288008, 73647198771,
  73662506724, 73677211790, 73691313887, 73704812928, 73717708819, 73730001460, 73741690743, 73752776554, 73763258770, 73773137260,
  73782411885, 73791082495, 73799148950, 73806611119, 73813468882, 73819722130, 73825370764, 73830414693, 73834853833, 73838688108,
  73841917451, 73844541802, 73846561109, 73847975326, 73848784415, 73848988345, 73848587093, 73847580641, 73845968978, 73843752100,
  73840930008, 73837502710, 73833470221, 73828832559, 73823589750, 73817741825, 73811288820, 73804230778, 73796567746, 73788299777,
  73779426928, 73769949262, 73759866844, 73749179746, 73737888043, 73725991813, 73713491140, 73700386110, 73686676814, 73672363345,
  73657445802, 73641924285, 73625798898, 73609069748, 73591736946, 73573800605, 73555260840, 73536117769, 73516371515, 73496022200,
  73475069949, 73453514889, 73431357149, 73408596859, 73385234151, 73361269158, 73336702016, 73311532860, 73285761828, 73259389058,
  73232414688, 73204838858, 73176661708, 73147883379, 73118504011, 73088523745, 73057942722, 73026761083, 72994978968, 72962596517,
  72929613869, 72896031163, 72861848536, 72827066126, 72791684069, 72755702499, 72719121549, 72681941351, 72644162035, 72605783729,
  72566806559, 72527230649, 72487056124, 72446283112, 72404911738, 72362942124, 72320374389, 72277208647, 72233445010, 72189083587,
  72144124480, 72098567793, 72052413624, 72005662066, 71958313208, 71910367134, 71861823923, 71812683648, 71762946378, 71712612176,
  71661681098, 71610153195, 71558028513, 71505307091, 71451988960, 71398074147, 71343562671, 71288454545, 71232749777, 71176448365,
  71119550301, 71062055568, 71003964141, 70945275986, 70885991061, 70826109315, 70765630687, 70704555107, 70642882495, 70580612761,
  70517745805, 70454281516, 70390219773, 70325560444, 70260303385, 70194448439, 70127995437, 70060944198, 69993294528, 69925046220,
  69856199052, 69786752788, 69716707177, 69646061955, 69574816840, 69502971535, 69430525726, 69357479082, 69283831255, 69209581877,
  69134730562, 69059276905, 68983220479, 68906560838, 68829297513, 68751430013, 68672957823, 68593880404, 68514197190, 68433907589,
  68353010982, 68271506719, 68189394121, 68106672477, 68023341042, 67939399037, 67854845644, 67769680007, 67683901227, 67597508363,
  67510500425, 67422876373, 67334635114, 67245775497, 67156296306, 67066196257, 66975473991, 66884128063, 66792156933, 66699558954,
  66606332346, 66512478526, 66417998891, 66322895184, 66227169296, 66130822553, 66033856261, 65936271684, 65838070092, 65739252737,
  65639820853, 65539775654, 65439118311, 65337850003, 65235971889, 65133485111, 65030390791, 64926690007, 64822383791, 64717473212,
  64611959372, 64505843247, 64399125767, 64291807953, 64183890780, 64075375232, 63966262415, 63856553218, 63746248483, 63635349061,
  63523855842, 63411769639, 63299091246, 63185821438, 63071960970, 62957510579, 62842471012, 62726842997, 62610627211, 62493824313,
  62376434972, 62258459838, 62139899603, 62020754877, 61901026155, 61780713974, 61659818853, 61538341841, 61416282955, 61293642684,
  61170421496, 61046619839, 60922238141, 60797276807, 60671736223, 60545616752, 60418918702, 60291642393, 60163788125, 60035356175,
  59906346799, 59776760229, 59646596640, 59515856220, 59384539134, 59252645525, 59120175513, 58987129155, 58853506524, 58719307669,
  58584532615, 58449181362, 58313253885, 58176750136, 58039670040, 57902013457, 57763780262, 57624970304, 57485583405, 57345619362,
  57205077944, 57063959408, 56922264414, 56779992550, 56637143462, 56493716681, 56349711707, 56205128100, 56059965300, 55914222715,
  55767900281, 55620997340, 55473513200, 55325447136, 55176798391, 55027566172, 54877749653, 54727348073, 54576360532, 54424786094,
  54272623787, 54119872705, 53966531796, 53812599969, 53658076203, 53502959324, 53347248453, 53190942442, 53034039983, 52876539723,
  52718440262, 52559740152, 52400438019, 52240532315, 52080021441, 51918903745, 51757177521, 51594841139, 51431892778, 51268330559,
  51104152542, 50939356926, 50773941749, 50607904675, 50441243621, 50273956361, 50106040463, 49937493661, 49768313349, 49598497144,
  49428042239, 49256945968, 49085205513, 48912817947, 48739780269, 48566089351, 48391741935, 48216734669, 48041064082, 47864726579,
  47687718447, 47510035804, 47331674766, 47152631148, 46972900600, 46792478601, 46611360446, 46429541232, 46247015850, 46063778965,
  45879825006, 45695148143, 45509742336, 45323601156, 45136717850, 44949085307, 44760696025, 44571542070, 44381615032, 44190905971,
  43999405374, 43807103012, 43613987882, 43420048088, 43225270683, 43029641479, 42833144760, 42635762931, 42437475983, 42238259841,
  42038655898, 41838662414, 41638339228, 41437713586, 41236691066, 41035269866, 40833443898, 40631215586, 40428583071, 40225544472,
  40022097890, 39818237016, 39613964302, 39409277788, 39204175491, 38998655410, 38792711000, 38586335631, 38379536345, 38172320269,
  37964666792, 37756569055, 37548043605, 37339083551, 37129691431, 36919888936, 36709640290, 36498938349, 36287785605, 36076189485,
  35864137784, 35651628072, 35438657881, 35225224733, 35011326108, 34796964560, 34582137541, 34366837297, 34151061172, 33934811754,
  33718086354, 33500892893, 33283217988, 33065042653, 32846374826, 32627211624, 32407643739, 32187496868, 31966851295, 31745704004,
  31524051940, 31301892004, 31079221055, 30856035908, 30632333334, 30408104154, 30183350953, 29958070359, 29732258951, 29505913258,
  29279029758, 29051598684, 28823622605, 28595097837, 28366020649, 28136387230, 27906187253, 27675423274, 27444091325, 27212187345,
  26979707222, 26746646777, 26513001761, 26278767854, 26043933737, 25808501878, 25572467734, 25335826681, 25098574014, 24860704946,
  24622302378, 24383434683, 24143920516, 23903769485, 23662961304, 23421490467, 23179366755, 22936569074, 22693091624, 22449023515,
  22204263548, 21958805535, 21712643193, 21465770077, 21218179624, 20969865148, 20720836940, 20471070829, 20220559684, 19969296181,
  19717290866, 19464518050, 19210969933, 18956657213, 18701552943, 18445706306, 18189070432, 17931617054, 17673337155, 17414221446,
  17154260419, 16893465171, 16631804778, 16369268945, 16105847117, 15841528399, 15576324088, 15310200154, 15043144725, 14775145596,
  14506224491, 14236352241, 13965463445, 13693598631, 13420731306, 13146824333, 12871903549, 12595908769, 12318875393, 12040729000,
  11761490762, 11481131860, 11199631439, 10916973558, 10633133909, 10348086979, 10061813832, 9774290793, 9485493319, 9195397640,
  8903971395, 8611210495, 8317059552, 8021486677, 7724458244, 7425938449, 7125889018, 6824270087, 6521038008, 6216147253,
  5909548371, 5601199789, 5291029503, 4978975557, 4664970743, 4348941335, 4030806407, 3710477258, 3387855001, 3062833685,
  2735281739, 2405057600, 2071998398, 1735913525, 1396579027, 1053721096, 707004371, 356001224, 0]

private def c171_out : List Nat :=
[0, 295939611, 591282991, 886030123, 1180180992, 1473735582, 1766693876, 2059055859, 2350821515, 2641990828,
  2932563783, 3222540363, 3511920553, 3800704337, 4088891700, 4376482625, 4663477098, 4949875102, 5235676622, 5520881642,
  5805490147, 6089502121, 6372917549, 6655736415, 6937958704, 7219584401, 7500613490, 7781045956, 8060881783, 8340120956,
  8618763460, 8896809279, 9174258399, 9451110804, 9727366479, 10003025409, 10278087579, 10552552974, 10826421578, 11099693377,
  11372368356, 11644446500, 11915927794, 12186812223, 12457099773, 12726790429, 12995884176, 13264380999, 13532280884, 13799583816,
  14066289780, 14332398762, 14597910747, 14862825722, 15127143671, 15390864581, 15653988437, 15916515224, 16178444929, 16439777537,
  16700513035, 16960651408, 17220192642, 17479136723, 17737483638, 17995233372, 18252385912, 18508941244, 18764899354, 19020260229,
  19275023855, 19529190219, 19782759307, 20035731106, 20288105602, 20539882782, 20791062633, 21041645142, 21291630296, 21541018082,
  21789808486, 22038001496, 22285597099, 22532595283, 22778996034, 23024799340, 23270005188, 23514613566, 23758624462, 24002037863,
  24244853757, 24487072131, 24728692973, 24969716272, 25210142015, 25449970190, 25689200786, 25927833791, 26165869193, 26403306980,
  26640147141, 26876389664, 27112034537, 27347081750, 27581531291, 27815383148, 28048637311, 28281293768, 28513352509, 28744813522,
  28975676797, 29205942322, 29435610087, 29664680081, 29893152294, 30121026715, 30348303333, 30574982138, 30801063119, 31026546266,
  31251431569, 31475719017, 31699408600, 31922500308, 32144994131, 32366890058, 32588188080, 32808888187, 33028990368, 33248494614,
  33467400914, 33685709259, 33903419639, 34120532044, 34337046464, 34552962890, 34768281311, 34983001718, 35197124100, 35410648448,
  35623574752, 35835903003, 36047633190, 36258765303, 36469299332, 36679235268, 36888573100, 37097312818, 37305454413, 37512997874,
  37719943191, 37926290354, 38132039352, 38337190175, 38541742813, 38745697256, 38949053493, 39151811514, 39353971309, 39555532867,
  39756496177, 39956861229, 40156628013, 40355796518, 40554366733, 40752338647, 40949712250, 41146487532, 41342664481, 41538243087,
  41733223339, 41927605227, 42121388740, 42314573867, 42507160597, 42699148920, 42890538825, 43081330301, 43271523338, 43461117925,
  43650114051, 43838511706, 44026310879, 44213511560, 44400113738, 44586117402, 44771522543, 44956329150, 45140537212, 45324146720,
  45507157663, 45689570031, 45871383814, 46052599002, 46233215586, 46413233555, 46592652900, 46771473611, 46949695678, 47127319093,
  47304343845, 47480769926, 47656597327, 47831826038, 48006456051, 48180487356, 48353919946, 48526753811, 48698988944, 48870625336,
  49041662979, 49212101865, 49381941986, 49551183335, 49719825904, 49887869685, 50055314672, 50222160857, 50388408234, 50554056796,
  50719106536, 50883557448, 51047409525, 51210662762, 51373317153, 51535372692, 51696829373, 51857687192, 52017946143, 52177606221,
  52336667421, 52495129739, 52652993171, 52810257712, 52966923358, 53122990105, 53278457950, 53433326890, 53587596921, 53741268039,
  53894340243, 54046813529, 54198687895, 54349963338, 54500639857, 54650717449, 54800196113, 54949075847, 55097356649, 55245038519,
  55392121455, 55538605456, 55684490522, 55829776652, 55974463845, 56118552102, 56262041422, 56404931805, 56547223251, 56688915760,
  56830009333, 56970503971, 57110399674, 57249696442, 57388394277, 57526493179, 57663993150, 57800894190, 57937196301, 58072899483,
  58208003738, 58342509068, 58476415473, 58609722955, 58742431516, 58874541156, 59006051877, 59136963680, 59267276567, 59396990538,
  59526105595, 59654621739, 59782538971, 59909857291, 60036576700, 60162697199, 60288218788, 60413141467, 60537465237, 60661190097,
  60784316046, 60906843084, 61028771210, 61150100422, 61270830719, 61390962099, 61510494559, 61629428097, 61747762709, 61865498392,
  61982635141, 62099172952, 62215111819, 62330451736, 62445192697, 62559334694, 62672877719, 62785821764, 62898166819, 63009912873,
  63121059915, 63231607934, 63341556917, 63450906851, 63559657723, 63667809519, 63775362225, 63882315827, 63988670310, 64094425658,
  64199581857, 64304138891, 64408096745, 64511455403, 64614214850, 64716375070, 64817936048, 64918897768, 65019260215, 65119023373,
  65218187228, 65316751765, 65414716970, 65512082828, 65608849326, 65705016450, 65800584186, 65895552522, 65989921446, 66083690945,
  66176861008, 66269431624, 66361402782, 66452774472, 66543546685, 66633719412, 66723292645, 66812266376, 66900640598, 66988415304,
  67075590489, 67162166147, 67248142274, 67333518866, 67418295919, 67502473431, 67586051401, 67669029827, 67751408710, 67833188049,
  67914367846, 67994948102, 68074928821, 68154310005, 68233091659, 68311273787, 68388856396, 68465839491, 68542223080, 68618007171,
  68693191772, 68767776893, 68841762544, 68915148736, 68987935480, 69060122789, 69131710676, 69202699155, 69273088240, 69342877947,
  69412068291, 69480659289, 69548650959, 69616043318, 69682836385, 69749030179, 69814624719, 69879620027, 69944016123, 70007813029,
  70071010767, 70133609360, 70195608831, 70257009204, 70317810504, 70378012755, 70437615983, 70496620213, 70555025472, 70612831787,
  70670039185, 70726647693, 70782657339, 70838068151, 70892880157, 70947093386, 71000707866, 71053723627, 71106140697, 71157959106,
  71209178883, 71259800057, 71309822658, 71359246715, 71408072257, 71456299312, 71503927910, 71550958079, 71597389848, 71643223245,
  71688458297, 71733095032, 71777133477, 71820573659, 71863415603, 71905659335, 71947304879, 71988352259, 72028801499, 72068652621,
  72107905646, 72146560595, 72184617488, 72222076344, 72258937180, 72295200012, 72330864855, 72365931724, 72400400630, 72434271584,
  72467544596, 72500219673, 72532296822, 72563776046, 72594657348, 72624940729, 72654626186, 72683713716, 72712203313, 72740094968,
  72767388671, 72794084408, 72820182163, 72845681917, 72870583648, 72894887332, 72918592940, 72941700441, 72964209801, 72986120981,
  73007433939, 73028148630, 73048265003, 73067783004, 73086702574, 73105023650, 73122746163, 73139870040, 73156395203, 73172321567,
  73187649042, 73202377532, 73216506934, 73230037139, 73242968029, 73255299480, 73267031358, 73278163523, 73288695823, 73298628115,
  73307960267, 73316692154, 73324823663, 73332354691, 73339285144, 73345614936, 73351343989, 73356472232, 73360999602, 73364926043,
  73368251507, 73370975952, 73373099344, 73374621655, 73375542864, 73375862956, 73375581923, 73374699762, 73373216477, 73371132078,
  73368446581, 73365160006, 73361272379, 73356783732, 73351694102, 73346003532, 73339712069, 73332819767, 73325326682, 73317232876,
  73308538415, 73299243369, 73289347811, 73278851820, 73267755477, 73256058868, 73243762081, 73230865209, 73217368347, 73203271593,
  73188575049, 73173278821, 73157383016, 73140887744, 73123793117, 73106099250, 73087806263, 73068914275, 73049423407, 73029333782,
  73008645525, 72987358763, 72965473624, 72942990237, 72919908733, 72896229244, 72871951902, 72847076841, 72821604195, 72795534099,
  72768866688, 72741602098, 72713740464, 72685281922, 72656226607, 72626574655, 72596326201, 72565481380, 72534040325, 72502003169,
  72469370044, 72436141082, 72402316413, 72367896165, 72332880466, 72297269441, 72261063214, 72224261907, 72186865640, 72148874531,
  72110288699, 72071108265, 72031333348, 71990964063, 71950000523, 71908442836, 71866291107, 71823545438, 71780205925, 71736272665,
  71691745750, 71646625266, 71600911296, 71554603917, 71507703201, 71460209215, 71412122021, 71363441675, 71314168227, 71264301722,
  71213842198, 71162789688, 71111144218, 71058905807, 71006074467, 70952650206, 70898633024, 70844022914, 70788819861, 70733023842,
  70676634825, 70619652770, 70562077629, 70503909345, 70445147851, 70385793071, 70325844919, 70265303299, 70204168106, 70142439222,
  70080116521, 70017199865, 69953689104, 69889584077, 69824884610, 69759590515, 69693701594, 69627217634, 69560138409, 69492463678,
  69424193186, 69355326664, 69285863825, 69215804369, 69145147977, 69073894314, 69002043028, 68929593748, 68856546084, 68782899628,
  68708653950, 68633808600, 68558363108, 68482316979, 68405669696, 68328420718, 68250569477, 68172115380, 68093057806, 68013396104,
  67933129595, 67852257566, 67770779274, 67688693938, 67606000742, 67522698830, 67438787305, 67354265227, 67269131609, 67183385414,
  67097025552, 67010050876, 66922460174, 66834252168, 66745425505, 66655978746, 66565910361, 66475218711, 66383902026, 66291961704,
  66199399124, 66106215647, 66012412975, 65917992961, 65822956895, 65727306047, 65631041646, 65534164926, 65436677105, 65338579382,
  65239872938, 65140558909, 65040638441, 64940112659, 64838982673, 64737249572, 64634914402, 64531978163, 64428441892, 64324306660,
  64219573412, 64114243047, 64008316556, 63901794883, 63794678982, 63686969929, 63578668583, 63469775757, 63360292273, 63250218993,
  63139556702, 63028306166, 62916468131, 62804043327, 62691032462, 62577436257, 62463255413, 62348490581, 62233142394, 62117211495,
  62000698508, 61883604100, 61765928856, 61647673246, 61528837783, 61409422962, 61289429805, 61168858307, 61047708934, 60925982132,
  60803678326, 60680797919, 60557341296, 60433308819, 60308700829, 60183517613, 60057759470, 59931426678, 59804519494, 59677038152,
  59548982864, 59420353785, 59291151083, 59161374904, 59031025372, 58900102586, 58768606585, 58636537423, 58503895131, 58370679715,
  58236891158, 58102529417, 57967594426, 57832086093, 57696004261, 57559348789, 57422119509, 57284316227, 57145938724, 57006986752,
  56867460552, 56727360761, 56586686953, 56445438761, 56303615700, 56161217258, 56018242981, 55874692295, 55730564596, 55585859804,
  55440577247, 55294716223, 55148275995, 55001255794, 54853654817, 54705472226, 54556707248, 54407358974, 54257426458, 54106908717,
  53955804835, 53804113751, 53651834366, 53498965649, 53345506417, 53191455782, 53036812587, 52881575516, 52725743210, 52569314261,
  52412287215, 52254660691, 52096433136, 51937602944, 51778168459, 51618127970, 51457479842, 51296222250, 51134353311, 50971871081,
  50808773755, 50645059368, 50480725584, 50315770317, 50150191340, 49983986219, 49817152688, 49649688141, 49481590194, 49312856043,
  49143483023, 48973468316, 48802809000, 48631502075, 48459544418, 48286932774, 48113663797, 47939734021, 47765139858, 47589877601,
  47413943376, 47237333308, 47060043220, 46882068774, 46703405460, 46524048584, 46343993258, 46163234387, 45981766652, 45799584499,
  45616682117, 45433053485, 45248692197, 45063591522, 44877744375, 44691143282, 44503780339, 44315647170, 44126734869, 43937033963,
  43746534264, 43555224817, 43363093778, 43170128257, 42976314131, 42781635757, 42586075624, 42389613821, 42192226393, 41994452895,
  41796291597, 41597740758, 41398860216, 41199677218, 41000097343, 40800118788, 40599735464, 40398949796, 40197759925, 39996163971,
  39794160033, 39591741804, 39388911735, 39185667866, 38982008214, 38777930778, 38573429013, 38368496288, 38163139647, 37957366216,
  37751155383, 37544500290, 37337417485, 37129900075, 36921950600, 36713590750, 36504784749, 36295525453, 36085815353, 35875661878,
  35665052822, 35453985755, 35242458208, 35030467704, 34818011724, 34605092821, 34391708447, 34177850848, 33963517368, 33748710595,
  33533427840, 33317677023, 33101444763, 32884712072, 32667486890, 32449766333, 32231641093, 32012936867, 31793733938, 31574029292,
  31353819872, 31133102581, 30911874277, 30690131775, 30467871845, 30245085310, 30021774753, 29797936803, 29573568039, 29348664991,
  29123224135, 28897235706, 28670702272, 28443620148, 28215985605, 27987794831, 27759037499, 27529716165, 27299826860, 27069365525,
  26838328047, 26606710246, 26374507875, 26141716612, 25908325139, 25674335924, 25439744424, 25204546015, 24968735992, 24732309569,
  24495349646, 24257924596, 24019853074, 23781144687, 23541779151, 23301750959, 23061069892, 22819714856, 22577680051, 22335054587,
  22091737265, 21847721897, 21603002199, 21357571728, 21111423919, 20864552088, 20616966524, 20368643057, 20119574557, 19869753699,
  19619191029, 19367860857, 19115755384, 18862885309, 18609223684, 18354819691, 18099626461, 17843615727, 17586778473, 17329105409,
  17070587026, 16811234423, 16551016674, 16289923485, 16027944301, 15765068228, 15501306562, 15236625273, 14971012489, 14704456005,
  14436977545, 14168547940, 13899101789, 13628679620, 13357254939, 13084790611, 12811312471, 12536760336, 12261169605, 11984465856,
  11706670263, 11427754005, 11147696229, 10866480993, 10584083989, 10300479704, 10015649202, 9729568808, 9442213979, 9153560945,
  8863577345, 8572259090, 8279550792, 7985420561, 7689834773, 7392757622, 7094150836, 6793974550, 6492185116, 6188737006,
  5883580768, 5576674830, 5267947189, 4957335887, 4644773717, 4330186953, 4013494669, 3694608164, 3373428552, 3049849881,
  2723740579, 2394959085, 2063342528, 1728700300, 1390808447, 1049393161, 704119081, 354558579, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 988 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 858 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118435029 119353130 1000000 tailC_130_1024 858 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 797694661325 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    797694661325 * 918101 ^ 300 ≤ 6 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 6 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 988, (runPrimalTours 988 130 1024 300 (gsInitList180 988)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 988) (b := 130) (epsP := 1024) (s_sub_b := 858) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118435029) (bp := 119353130) (p := 918101) (q := 1000000)
    (D := 1000000000) (A := 797694661325) (B := 6) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 988 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 818) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 988 170 44000 8 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 818) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 988 170 44000 22 u130 = c170_out := by
  have ha0 : runPrimalTours 988 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 988 170 44000 22 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 988 170 44000 t u130) (show (22 : Nat) = 14 + 8 from rfl)).trans
      ((runPrimalTours_add 988 170 44000 14 8 u130).trans
        ((congrArg (runPrimalTours 988 170 44000 8) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 988 171 44000 5 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 817) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 988 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 988 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 294370871 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 988 W14_D_FIN W14_EPS_172 (runCone 988 w14OuterCone c171_out) = 294370871 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 294370871 D24 (64571051 * 64571051) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 988 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 988 988 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 988 988 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 988, (gsSchedUQ24_180 988 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 988 w14OuterStages = (runPrimalTours 988 171 W14_EPS_172 5 (runPrimalTours 988 170 W14_EPS_172 22 (runPrimalTours 988 130 W14_EPS_PRE 300 (gsInitList180 988)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 988 w14OuterStages = (runPrimalTours 988 171 44000 5 (runPrimalTours 988 170 44000 22 (runPrimalTours 988 130 1024 300 (gsInitList180 988)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 988, (runPrimalTours 988 170 44000 22 (runPrimalTours 988 130 1024 300 (gsInitList180 988))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 22 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 988 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 988) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 988) (le_refl 988)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 988) (le_refl 988)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 294370871 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 988 W14_D_FIN W14_EPS_172
            (runCone 988 w14OuterCone (gsSchedUQ24_180 988 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 988 W14_D_FIN W14_EPS_172 (runCone 988 w14OuterCone c171_out) := hmono_n
      _ = 294370871 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((294370871 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((64571051 * 64571051 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
