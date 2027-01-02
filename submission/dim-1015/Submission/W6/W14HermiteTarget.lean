import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 1015` Hermite Multiplier (`gamma = 82728774 / 10000 = 8272.877400`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 170x24 -> 171x3` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `302685728` (`gamma_exact = 8272.877303 <= 8272.877400`).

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
def W14_GAMMA_NUM : Nat := 82728774
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 170 24 W14_EPS_172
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
[0, 2561250432, 5117449088, 7668595968, 10214691072, 12755734400, 15291725952, 17822665728, 20348553728, 22869389952,
  25385174400, 27895907072, 30401587968, 32902217088, 35397794432, 37888320000, 40373793792, 42854215808, 45329586048, 47799904512,
  50265171200, 52725386112, 55180549248, 57630660608, 60075720192, 62515728000, 64950684032, 67380588288, 69805440768, 72225241472,
  74639990400, 77049687552, 79454332928, 81853926528, 84248468352, 86637958400, 89022396672, 91401783168, 93776117888, 96145400832,
  98509632000, 100868811392, 103222939008, 105572014848, 107916038912, 110255011200, 112588931712, 114917800448, 117241617408, 119560382592,
  121874096000, 124182757632, 126486367488, 128784925568, 131078431872, 133366886400, 135650289152, 137928640128, 140201939328, 142470186752,
  144733382400, 146991526272, 149244618368, 151492658688, 153735647232, 155973584000, 158206468992, 160434302208, 162657083648, 164874813312,
  167087491200, 169295117312, 171497691648, 173695214208, 175887684992, 178075104000, 180257471232, 182434786688, 184607050368, 186774262272,
  188936422400, 191093530752, 193245587328, 195392592128, 197534545152, 199671446400, 201803295872, 203930093568, 206051839488, 208168533632,
  210280176000, 212386766592, 214488305408, 216584792448, 218676227712, 220762611200, 222843942912, 224920222848, 226991451008, 229057627392,
  231118752000, 233174824832, 235225845888, 237271815168, 239312732672, 241348598400, 243379412352, 245405174528, 247425884928, 249441543552,
  251452150400, 253457705472, 255458208768, 257453660288, 259444060032, 261429408000, 263409704192, 265384948608, 267355141248, 269320282112,
  271280371200, 273235408512, 275185394048, 277130327808, 279070209792, 281005040000, 282934818432, 284859545088, 286779219968, 288693843072,
  290603414400, 292507933952, 294407401728, 296301817728, 298191181952, 300075494400, 301954755072, 303828963968, 305698121088, 307562226432,
  309421280000, 311275281792, 313124231808, 314968130048, 316806976512, 318640771200, 320469514112, 322293205248, 324111844608, 325925432192,
  327733968000, 329537452032, 331335884288, 333129264768, 334917593472, 336700870400, 338479095552, 340252268928, 342020390528, 343783460352,
  345541478400, 347294444672, 349042359168, 350785221888, 352523032832, 354255792000, 355983499392, 357706155008, 359423758848, 361136310912,
  362843811200, 364546259712, 366243656448, 367936001408, 369623294592, 371305536000, 372982725632, 374654863488, 376321949568, 377983983872,
  379640966400, 381292897152, 382939776128, 384581603328, 386218378752, 387850102400, 389476774272, 391098394368, 392714962688, 394326479232,
  395932944000, 397534356992, 399130718208, 400722027648, 402308285312, 403889491200, 405465645312, 407036747648, 408602798208, 410163796992,
  411719744000, 413270639232, 414816482688, 416357274368, 417893014272, 419423702400, 420949338752, 422469923328, 423985456128, 425495937152,
  427001366400, 428501743872, 429997069568, 431487343488, 432972565632, 434452736000, 435927854592, 437397921408, 438862936448, 440322899712,
  441777811200, 443227670912, 444672478848, 446112235008, 447546939392, 448976592000, 450401192832, 451820741888, 453235239168, 454644684672,
  456049078400, 457448420352, 458842710528, 460231948928, 461616135552, 462995270400, 464369353472, 465738384768, 467102364288, 468461292032,
  469815168000, 471163992192, 472507764608, 473846485248, 475180154112, 476508771200, 477832336512, 479150850048, 480464311808, 481772721792,
  483076080000, 484374386432, 485667641088, 486955843968, 488238995072, 489517094400, 490790141952, 492058137728, 493321081728, 494578973952,
  495831814400, 497079603072, 498322339968, 499560025088, 500792658432, 502020240000, 503242769792, 504460247808, 505672674048, 506880048512,
  508082371200, 509279642112, 510471861248, 511659028608, 512841144192, 514018208000, 515190220032, 516357180288, 517519088768, 518675945472,
  519827750400, 520974503552, 522116204928, 523252854528, 524384452352, 525510998400, 526632492672, 527748935168, 528860325888, 529966664832,
  531067952000, 532164187392, 533255371008, 534341502848, 535422582912, 536498611200, 537569587712, 538635512448, 539696385408, 540752206592,
  541802976000, 542848693632, 543889359488, 544924973568, 545955535872, 546981046400, 548001505152, 549016912128, 550027267328, 551032570752,
  552032822400, 553028022272, 554018170368, 555003266688, 555983311232, 556958304000, 557928244992, 558893134208, 559852971648, 560807757312,
  561757491200, 562702173312, 563641803648, 564576382208, 565505908992, 566430384000, 567349807232, 568264178688, 569173498368, 570077766272,
  570976982400, 571871146752, 572760259328, 573644320128, 574523329152, 575397286400, 576266191872, 577130045568, 577988847488, 578842597632,
  579691296000, 580534942592, 581373537408, 582207080448, 583035571712, 583859011200, 584677398912, 585490734848, 586299019008, 587102251392,
  587900432000, 588693560832, 589481637888, 590264663168, 591042636672, 591815558400, 592583428352, 593346246528, 594104012928, 594856727552,
  595604390400, 596347001472, 597084560768, 597817068288, 598544524032, 599266928000, 599984280192, 600696580608, 601403829248, 602106026112,
  602803171200, 603495264512, 604182306048, 604864295808, 605541233792, 606213120000, 606879954432, 607541737088, 608198467968, 608850147072,
  609496774400, 610138349952, 610774873728, 611406345728, 612032765952, 612654134400, 613270451072, 613881715968, 614487929088, 615089090432,
  615685200000, 616276257792, 616862263808, 617443218048, 618019120512, 618589971200, 619155770112, 619716517248, 620272212608, 620822856192,
  621368448000, 621908988032, 622444476288, 622974912768, 623500297472, 624020630400, 624535911552, 625046140928, 625551318528, 626051444352,
  626546518400, 627036540672, 627521511168, 628001429888, 628476296832, 628946112000, 629410875392, 629870587008, 630325246848, 630774854912,
  631219411200, 631658915712, 632093368448, 632522769408, 632947118592, 633366416000, 633780661632, 634189855488, 634593997568, 634993087872,
  635387126400, 635776113152, 636160048128, 636538931328, 636912762752, 637281542400, 637645270272, 638003946368, 638357570688, 638706143232,
  639049664000, 639388132992, 639721550208, 640049915648, 640373229312, 640691491200, 641004701312, 641312859648, 641615966208, 641914020992,
  642207024000, 642494975232, 642777874688, 643055722368, 643328518272, 643596262400, 643858954752, 644116595328, 644369184128, 644616721152,
  644859206400, 645096639872, 645329021568, 645556351488, 645778629632, 645995856000, 646208030592, 646415153408, 646617224448, 646814243712,
  647006211200, 647193126912, 647374990848, 647551803008, 647723563392, 647890272000, 648051928832, 648208533888, 648360087168, 648506588672,
  648648038400, 648784436352, 648915782528, 649042076928, 649163319552, 649279510400, 649390649472, 649496736768, 649597772288, 649693756032,
  649784688000, 649870568192, 649951396608, 650027173248, 650097898112, 650163571200, 650224192512, 650279762048, 650330279808, 650375745792,
  650416160000, 650451522432, 650481833088, 650507091968, 650527299072, 650542454400, 650552557952, 650557609728, 650557609728, 650552557952,
  650542454400, 650527299072, 650507091968, 650481833088, 650451522432, 650416160000, 650375745792, 650330279808, 650279762048, 650224192512,
  650163571200, 650097898112, 650027173248, 649951396608, 649870568192, 649784688000, 649693756032, 649597772288, 649496736768, 649390649472,
  649279510400, 649163319552, 649042076928, 648915782528, 648784436352, 648648038400, 648506588672, 648360087168, 648208533888, 648051928832,
  647890272000, 647723563392, 647551803008, 647374990848, 647193126912, 647006211200, 646814243712, 646617224448, 646415153408, 646208030592,
  645995856000, 645778629632, 645556351488, 645329021568, 645096639872, 644859206400, 644616721152, 644369184128, 644116595328, 643858954752,
  643596262400, 643328518272, 643055722368, 642777874688, 642494975232, 642207024000, 641914020992, 641615966208, 641312859648, 641004701312,
  640691491200, 640373229312, 640049915648, 639721550208, 639388132992, 639049664000, 638706143232, 638357570688, 638003946368, 637645270272,
  637281542400, 636912762752, 636538931328, 636160048128, 635776113152, 635387126400, 634993087872, 634593997568, 634189855488, 633780661632,
  633366416000, 632947118592, 632522769408, 632093368448, 631658915712, 631219411200, 630774854912, 630325246848, 629870587008, 629410875392,
  628946112000, 628476296832, 628001429888, 627521511168, 627036540672, 626546518400, 626051444352, 625551318528, 625046140928, 624535911552,
  624020630400, 623500297472, 622974912768, 622444476288, 621908988032, 621368448000, 620822856192, 620272212608, 619716517248, 619155770112,
  618589971200, 618019120512, 617443218048, 616862263808, 616276257792, 615685200000, 615089090432, 614487929088, 613881715968, 613270451072,
  612654134400, 612032765952, 611406345728, 610774873728, 610138349952, 609496774400, 608850147072, 608198467968, 607541737088, 606879954432,
  606213120000, 605541233792, 604864295808, 604182306048, 603495264512, 602803171200, 602106026112, 601403829248, 600696580608, 599984280192,
  599266928000, 598544524032, 597817068288, 597084560768, 596347001472, 595604390400, 594856727552, 594104012928, 593346246528, 592583428352,
  591815558400, 591042636672, 590264663168, 589481637888, 588693560832, 587900432000, 587102251392, 586299019008, 585490734848, 584677398912,
  583859011200, 583035571712, 582207080448, 581373537408, 580534942592, 579691296000, 578842597632, 577988847488, 577130045568, 576266191872,
  575397286400, 574523329152, 573644320128, 572760259328, 571871146752, 570976982400, 570077766272, 569173498368, 568264178688, 567349807232,
  566430384000, 565505908992, 564576382208, 563641803648, 562702173312, 561757491200, 560807757312, 559852971648, 558893134208, 557928244992,
  556958304000, 555983311232, 555003266688, 554018170368, 553028022272, 552032822400, 551032570752, 550027267328, 549016912128, 548001505152,
  546981046400, 545955535872, 544924973568, 543889359488, 542848693632, 541802976000, 540752206592, 539696385408, 538635512448, 537569587712,
  536498611200, 535422582912, 534341502848, 533255371008, 532164187392, 531067952000, 529966664832, 528860325888, 527748935168, 526632492672,
  525510998400, 524384452352, 523252854528, 522116204928, 520974503552, 519827750400, 518675945472, 517519088768, 516357180288, 515190220032,
  514018208000, 512841144192, 511659028608, 510471861248, 509279642112, 508082371200, 506880048512, 505672674048, 504460247808, 503242769792,
  502020240000, 500792658432, 499560025088, 498322339968, 497079603072, 495831814400, 494578973952, 493321081728, 492058137728, 490790141952,
  489517094400, 488238995072, 486955843968, 485667641088, 484374386432, 483076080000, 481772721792, 480464311808, 479150850048, 477832336512,
  476508771200, 475180154112, 473846485248, 472507764608, 471163992192, 469815168000, 468461292032, 467102364288, 465738384768, 464369353472,
  462995270400, 461616135552, 460231948928, 458842710528, 457448420352, 456049078400, 454644684672, 453235239168, 451820741888, 450401192832,
  448976592000, 447546939392, 446112235008, 444672478848, 443227670912, 441777811200, 440322899712, 438862936448, 437397921408, 435927854592,
  434452736000, 432972565632, 431487343488, 429997069568, 428501743872, 427001366400, 425495937152, 423985456128, 422469923328, 420949338752,
  419423702400, 417893014272, 416357274368, 414816482688, 413270639232, 411719744000, 410163796992, 408602798208, 407036747648, 405465645312,
  403889491200, 402308285312, 400722027648, 399130718208, 397534356992, 395932944000, 394326479232, 392714962688, 391098394368, 389476774272,
  387850102400, 386218378752, 384581603328, 382939776128, 381292897152, 379640966400, 377983983872, 376321949568, 374654863488, 372982725632,
  371305536000, 369623294592, 367936001408, 366243656448, 364546259712, 362843811200, 361136310912, 359423758848, 357706155008, 355983499392,
  354255792000, 352523032832, 350785221888, 349042359168, 347294444672, 345541478400, 343783460352, 342020390528, 340252268928, 338479095552,
  336700870400, 334917593472, 333129264768, 331335884288, 329537452032, 327733968000, 325925432192, 324111844608, 322293205248, 320469514112,
  318640771200, 316806976512, 314968130048, 313124231808, 311275281792, 309421280000, 307562226432, 305698121088, 303828963968, 301954755072,
  300075494400, 298191181952, 296301817728, 294407401728, 292507933952, 290603414400, 288693843072, 286779219968, 284859545088, 282934818432,
  281005040000, 279070209792, 277130327808, 275185394048, 273235408512, 271280371200, 269320282112, 267355141248, 265384948608, 263409704192,
  261429408000, 259444060032, 257453660288, 255458208768, 253457705472, 251452150400, 249441543552, 247425884928, 245405174528, 243379412352,
  241348598400, 239312732672, 237271815168, 235225845888, 233174824832, 231118752000, 229057627392, 226991451008, 224920222848, 222843942912,
  220762611200, 218676227712, 216584792448, 214488305408, 212386766592, 210280176000, 208168533632, 206051839488, 203930093568, 201803295872,
  199671446400, 197534545152, 195392592128, 193245587328, 191093530752, 188936422400, 186774262272, 184607050368, 182434786688, 180257471232,
  178075104000, 175887684992, 173695214208, 171497691648, 169295117312, 167087491200, 164874813312, 162657083648, 160434302208, 158206468992,
  155973584000, 153735647232, 151492658688, 149244618368, 146991526272, 144733382400, 142470186752, 140201939328, 137928640128, 135650289152,
  133366886400, 131078431872, 128784925568, 126486367488, 124182757632, 121874096000, 119560382592, 117241617408, 114917800448, 112588931712,
  110255011200, 107916038912, 105572014848, 103222939008, 100868811392, 98509632000, 96145400832, 93776117888, 91401783168, 89022396672,
  86637958400, 84248468352, 81853926528, 79454332928, 77049687552, 74639990400, 72225241472, 69805440768, 67380588288, 64950684032,
  62515728000, 60075720192, 57630660608, 55180549248, 52725386112, 50265171200, 47799904512, 45329586048, 42854215808, 40373793792,
  37888320000, 35397794432, 32902217088, 30401587968, 27895907072, 25385174400, 22869389952, 20348553728, 17822665728, 15291725952,
  12755734400, 10214691072, 7668595968, 5117449088, 2561250432, 0]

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
[0, 365351202, 729982899, 1093895091, 1457087777, 1819560958, 2181314634, 2542348805, 2902663471, 3262258632,
  3621134288, 3979290439, 4336727084, 4693444224, 5049441859, 5404719989, 5759278614, 6113117734, 6466237349, 6818637459,
  7170318064, 7521279164, 7871520759, 8221042849, 8569845434, 8917928514, 9265292089, 9611936159, 9957860724, 10303065783,
  10647551338, 10991317388, 11334363933, 11676690973, 12018298508, 12359186538, 12699355063, 13038804083, 13377533598, 13715543608,
  14052834113, 14389405113, 14725256608, 15060388598, 15394801083, 15728494063, 16061467538, 16393721509, 16725255975, 17056070936,
  17386166392, 17715542343, 18044198789, 18372135730, 18699353166, 19025851097, 19351629523, 19676688444, 20001027860, 20324647772,
  20647548179, 20969729081, 21291190478, 21611932370, 21931954757, 22251257639, 22569841016, 22887704888, 23204849255, 23521274117,
  23836979474, 24151965326, 24466231673, 24779778515, 25092605851, 25404713682, 25716102008, 26026770829, 26336720145, 26645949956,
  26954460261, 27262251061, 27569322356, 27875674146, 28181306431, 28486219210, 28790412484, 29093886253, 29396640516, 29698675274,
  29999990527, 30300586274, 30600462516, 30899619252, 31198056483, 31495774209, 31792772429, 32089051144, 32384610353, 32679450057,
  32973570255, 33266970948, 33559652135, 33851613817, 34142855993, 34433378664, 34723181829, 35012265489, 35300629643, 35588274292,
  35875199435, 36161405073, 36446891205, 36731657832, 37015704953, 37299032569, 37581640680, 37863529285, 38144698385, 38425147979,
  38704878068, 38983888652, 39262179731, 39539751304, 39816603372, 40092735935, 40368148993, 40642842546, 40916816594, 41190071137,
  41462606175, 41734421708, 42005517736, 42275894259, 42545551277, 42814488791, 43082706800, 43350205304, 43616984304, 43883043799,
  44148383790, 44413004276, 44676905258, 44940086735, 45202548708, 45464291176, 45725314140, 45985617600, 46245201556, 46504066007,
  46762210954, 47019636397, 47276342336, 47532328771, 47787595702, 48042143129, 48295971052, 48549079471, 48801468385, 49053137795,
  49304087701, 49554318103, 49803829001, 50052620395, 50300692285, 50548044671, 50794677553, 51040590930, 51285784803, 51530259172,
  51774014037, 52017049397, 52259365253, 52500961604, 52741838451, 52981995793, 53221433631, 53460151964, 53698150792, 53935430115,
  54171989933, 54407830246, 54642951054, 54877352357, 55111034154, 55343996446, 55576239233, 55807762514, 56038566289, 56268650559,
  56498015323, 56726660581, 56954586333, 57181792579, 57408279318, 57634046551, 57859094277, 58083422497, 58307031210, 58529920417,
  58752090117, 58973540310, 59194270996, 59414282175, 59633573847, 59852146012, 60069998669, 60287131819, 60503545462, 60719239597,
  60934214225, 61148469345, 61362004958, 61574821063, 61786917661, 61998294751, 62208952334, 62418890409, 62628108977, 62836608037,
  63044387590, 63251447636, 63457788174, 63663409205, 63868310729, 64072492746, 64275955256, 64478698259, 64680721756, 64882025746,
  65082610230, 65282475208, 65481620680, 65680046646, 65877753106, 66074740061, 66271007511, 66466555456, 66661383896, 66855492831,
  67048882262, 67241552189, 67433502612, 67624733532, 67815244949, 68005036863, 68194109274, 68382462182, 68570095588, 68757009492,
  68943203895, 69128678796, 69313434196, 69497470095, 69680786493, 69863383391, 70045260789, 70226418687, 70406857085, 70586575983,
  70765575381, 70943855280, 71121415679, 71298256579, 71474377980, 71649779882, 71824462285, 71998425189, 72171668594, 72344192500,
  72515996906, 72687081813, 72857447221, 73027093129, 73196019538, 73364226447, 73531713856, 73698481765, 73864530173, 74029859081,
  74194468488, 74358358393, 74521528797, 74683979699, 74845711098, 75006722994, 75167015387, 75326588277, 75485441662, 75643575543,
  75800989919, 75957684789, 76113660153, 76268916011, 76423452362, 76577269205, 76730366540, 76882744366, 77034402683, 77185341490,
  77335560787, 77485060573, 77633840847, 77781901609, 77929242859, 78075864595, 78221766818, 78366949527, 78511412721, 78655156400,
  78798180563, 78940485210, 79082070341, 79222935955, 79363082052, 79502508632, 79641215694, 79779203238, 79916471264, 80053019771,
  80188848760, 80323958230, 80458348181, 80592018613, 80724969527, 80857200922, 80988712798, 81119505156, 81249577995, 81378931316,
  81507565120, 81635479406, 81762674175, 81889149428, 82014905165, 82139941387, 82264258094, 82387855287, 82510732967, 82632891134,
  82754329790, 82875048935, 82995048570, 83114328697, 83232889316, 83350730429, 83467852037, 83584254141, 83699936742, 83814899842,
  83929143441, 84042667542, 84155472146, 84267557254, 84378922868, 84489568989, 84599495619, 84708702759, 84817190411, 84924958576,
  85032007256, 85138336453, 85243946168, 85348836402, 85453007157, 85556458435, 85659190236, 85761202562, 85862495415, 85963068795,
  86062922703, 86162057141, 86260472109, 86358167607, 86455143636, 86551400197, 86646937290, 86741754914, 86835853070, 86929231758,
  87021890977, 87113830726, 87205051005, 87295551812, 87385333147, 87474395008, 87562737394, 87650360303, 87737263734, 87823447684,
  87908912152, 87993657135, 88077682631, 88160988638, 88243575153, 88325442174, 88406589697, 88487017720, 88566726240, 88645715254,
  88723984759, 88801534752, 88878365229, 88954476187, 89029867623, 89104539534, 89178491916, 89251724766, 89324238081, 89396031858,
  89467106093, 89537460783, 89607095925, 89676011516, 89744207553, 89811684033, 89878440954, 89944478312, 90009796106, 90074394332,
  90138272989, 90201432074, 90263871585, 90325591521, 90386591880, 90446872660, 90506433861, 90565275481, 90623397520, 90680799976,
  90737482850, 90793446142, 90848689851, 90903213978, 90957018524, 91010103490, 91062468876, 91114114685, 91165040918, 91215247577,
  91264734664, 91313502182, 91361550133, 91408878521, 91455487349, 91501376621, 91546546340, 91590996511, 91634727139, 91677738228,
  91720029783, 91761601810, 91802454314, 91842587301, 91882000777, 91920694748, 91958669221, 91995924202, 92032459698, 92068275717,
  92103372265, 92137749351, 92171406981, 92204345164, 92236563907, 92268063218, 92298843105, 92328903576, 92358244640, 92386866304,
  92414768577, 92441951466, 92468414980, 92494159126, 92519183912, 92543489346, 92567075435, 92589942186, 92612089606, 92633517701,
  92654226478, 92674215943, 92693486101, 92712036957, 92729868515, 92746980779, 92763373753, 92779047438, 92794001837, 92808236950,
  92821752777, 92834549317, 92846626568, 92857984527, 92868623189, 92878542549, 92887742599, 92896223331, 92903984735, 92911026798,
  92917349507, 92922952847, 92927836802, 92932001353, 92935446483, 92938172171, 92940178398, 92941465142, 92942032383, 92941880098,
  92941008265, 92939416862, 92937105866, 92934075255, 92930325006, 92925855097, 92920665507, 92914756213, 92908127195, 92900778432,
  92892709904, 92883921592, 92874413477, 92864185541, 92853237768, 92841570141, 92829182645, 92816075267, 92802247993, 92787700811,
  92772433711, 92756446683, 92739739719, 92722312812, 92704165957, 92685299148, 92665712383, 92645405660, 92624378979, 92602632341,
  92580165748, 92556979205, 92533072717, 92508446291, 92483099936, 92457033662, 92430247481, 92402741405, 92374515450, 92345569632,
  92315903968, 92285518477, 92254413180, 92222588099, 92190043257, 92156778679, 92122794390, 92088090418, 92052666791, 92016523538,
  91979660690, 91942078278, 91903776335, 91864754895, 91825013992, 91784553661, 91743373938, 91701474861, 91658856466, 91615518792,
  91571461878, 91526685762, 91481190484, 91434976083, 91388042600, 91340390074, 91292018545, 91242928053, 91193118637, 91142590337,
  91091343192, 91039377240, 90986692519, 90933289067, 90879166919, 90824326111, 90768766676, 90712488648, 90655492058, 90597776936,
  90539343311, 90480191209, 90420320654, 90359731669, 90298424274, 90236398487, 90173654323, 90110191794, 90046010909, 89981111674,
  89915494092, 89849158162, 89782103878, 89714331232, 89645840211, 89576630797, 89506702967, 89436056693, 89364691942, 89292608676,
  89219806850, 89146286412, 89072047305, 88997089464, 88921412817, 88845017284, 88767902776, 88690069197, 88611516440, 88532244390,
  88452252920, 88371541892, 88290111158, 88207960557, 88125089914, 88041499040, 87957187731, 87872155767, 87786402909, 87699928938,
  87612733651, 87524816864, 87436178408, 87346818131, 87256735896, 87165931588, 87074405100, 86982156342, 86889185238, 86795491726,
  86701075757, 86605937296, 86510076321, 86413492822, 86316186801, 86218158271, 86119407258, 86019933798, 85919737937, 85818819732,
  85717179249, 85614816565, 85511731764, 85407924940, 85303396195, 85198145639, 85092173389, 84985479571, 84878064315, 84769927761,
  84661070053, 84551491341, 84441191781, 84330171535, 84218430768, 84105969650, 83992788355, 83878887061, 83764265950, 83648925212,
  83532865048, 83416085662, 83298587258, 83180370042, 83061434220, 82941779999, 82821407584, 82700317180, 82578508997, 82455983243,
  82332740124, 82208779843, 82084102602, 81958708598, 81832598025, 81705771075, 81578227935, 81449968788, 81320993813, 81191303182,
  81060897064, 80929775621, 80797939010, 80665387380, 80532120877, 80398139640, 80263443800, 80128033480, 79991908793, 79855069843,
  79717516726, 79579249527, 79440268320, 79300573167, 79160164120, 79019041220, 78877204494, 78734653956, 78591389607, 78447411435,
  78302719414, 78157313501, 78011193639, 77864359754, 77716811753, 77568549529, 77419572953, 77269881881, 77119476146, 76968355563,
  76816519924, 76663969000, 76510702539, 76356720266, 76202021881, 76046607058, 75890475445, 75733626663, 75576060303, 75417775927,
  75258773068, 75099051225, 74938609865, 74777448418, 74615566278, 74452962800, 74289637300, 74125589050, 73960817280, 73795321172,
  73629099861, 73462152430, 73294477909, 73126075268, 72956943419, 72787081208, 72616487412, 72445160735, 72273099803, 72100303157,
  71926769245, 71752496416, 71577482910, 71401726844, 71225226202, 71047978814, 70869982337, 70691234215, 70511736571, 70331491573,
  70150501269, 69968767546, 69786292336, 69603077535, 69419125722, 69234438116, 69049016542, 68862862790, 68675978613, 68488365725,
  68300025803, 68110960487, 67921171380, 67730660002, 67539427881, 67347476506, 67154807331, 66961421770, 66767321200, 66572506911,
  66376980205, 66180742344, 65983794553, 65786138017, 65587773833, 65388703109, 65188926914, 64988446278, 64787262191, 64585375604,
  64382787428, 64179498532, 63975509694, 63770821703, 63565435307, 63359351214, 63152570090, 62945092559, 62736919878, 62528053820,
  62318494749, 62108243101, 61897299153, 61685663137, 61473335358, 61260315957, 61046605029, 60832203354, 60617110928, 60401327699,
  60184853567, 59967688384, 59749831952, 59531284023, 59312044431, 59092112825, 58871488802, 58650171905, 58428161762, 58205457807,
  57982059419, 57757966062, 57533176999, 57307691876, 57081509981, 56854630391, 56627052121, 56398774121, 56169795277, 55940114568,
  55709730745, 55478642487, 55246848404, 55014347033, 54781137008, 54547216713, 54312584452, 54077238449, 53841177110, 53604398627,
  53366900704, 53128681375, 52889738485, 52650069610, 52409672543, 52168544633, 51926683520, 51684086291, 51440750218, 51196672372,
  50951849687, 50706278999, 50459956980, 50212880133, 49965044842, 49716447337, 49467083688, 49216949813, 48966041414, 48714354193,
  48461883462, 48208624321, 47954571653, 47699720103, 47444064064, 47187597667, 46930314752, 46672208857, 46413273191, 46153500696,
  45892883816, 45631414576, 45369084549, 45105884806, 44841805866, 44576837641, 44310969363, 44044189534, 43776485736, 43507844562,
  43238251462, 42967690540, 42696144309, 42423593328, 42150015753, 41875386673, 41599676391, 41323490461, 41046836805, 40769702044,
  40492067194, 40213940196, 39935318169, 39656291809, 39376686815, 39096583474, 38815978773, 38534869660, 38253253039, 37971125773,
  37688484679, 37405326532, 37121642156, 36837434139, 36552699113, 36267433660, 35981634313, 35695297553, 35408413617, 35120985078,
  34833008255, 34544479422, 34255394771, 33965743979, 33675529606, 33384747688, 33093394170, 32801464943, 32508955832, 32215862593,
  31922180910, 31627899470, 31333020745, 31037540197, 30741453207, 30444755075, 30147441020, 29849593948, 29551282237, 29252324549,
  28952730496, 28652479799, 28351566957, 28050001758, 27747763114, 27444845232, 27141337228, 26837137910, 26532241097, 26226640513,
  25920329720, 25613302163, 25305551165, 24997087023, 24687885574, 24377939697, 24067242076, 23755803266, 23443597586, 23130617247,
  22816872957, 22502337778, 22187060903, 21870995473, 21554113232, 21236405175, 20917862024, 20598474283, 20278253062, 19957167450,
  19635207165, 19312361667, 18988620075, 18663993701, 18338448531, 18011972708, 17684554044, 17356214281, 17026924269, 16696618625,
  16365337897, 16033055613, 15699734658, 15365400891, 15029994152, 14693549865, 14355993635, 14017346663, 13677580157, 13336673294,
  12994610164, 12651366494, 12306916807, 11961242206, 11614319056, 11266122857, 10916629885, 10565807829, 10213652653, 9860109026,
  9505145119, 9148727374, 8790820057, 8431384973, 8070382342, 7707768609, 7343498349, 6977522223, 6609798785, 6240256171,
  5868832583, 5495460992, 5120067876, 4742572546, 4362886577, 3980911407, 3596541476, 3209645689, 2820083081, 2427691550,
  2032281510, 1633630440, 1231466680, 825458452, 415185289, 0]

private def eVec130 : List Nat :=
[0, 3787672, 7572146, 11353387, 15131362, 18906035, 22677374, 26445344, 30209912, 33971043,
  37728704, 41482860, 45233480, 48980528, 52723971, 56463777, 60199911, 63932340, 67661031, 71385951,
  75107067, 78824345, 82537752, 86247257, 89952825, 93654424, 97352021, 101045584, 104735080, 108420476,
  112101741, 115778840, 119451744, 123120418, 126784830, 130444950, 134100744, 137752180, 141399227, 145041854,
  148680027, 152313715, 155942887, 159567511, 163187556, 166802990, 170413781, 174019899, 177621313, 181217990,
  184809901, 188397014, 191979298, 195556722, 199129256, 202696868, 206259529, 209817207, 213369872, 216917494,
  220460042, 223997487, 227529797, 231056943, 234578895, 238095623, 241607096, 245113286, 248614162, 252109695,
  255599854, 259084612, 262563937, 266037802, 269506176, 272969030, 276426336, 279878063, 283324184, 286764670,
  290199491, 293628618, 297052024, 300469680, 303881557, 307287626, 310687860, 314082230, 317470708, 320853266,
  324229876, 327600510, 330965140, 334323739, 337676278, 341022731, 344363069, 347697266, 351025293, 354347124,
  357662731, 360972088, 364275167, 367571942, 370862385, 374146470, 377424170, 380695458, 383960309, 387218695,
  390470590, 393715969, 396954804, 400187070, 403412741, 406631791, 409844194, 413049924, 416248956, 419441264,
  422626823, 425805606, 428977590, 432142749, 435301057, 438452489, 441597022, 444734629, 447865286, 450988968,
  454105651, 457215310, 460317921, 463413459, 466501901, 469583222, 472657397, 475724404, 478784217, 481836814,
  484882171, 487920263, 490951068, 493974562, 496990722, 499999524, 503000945, 505994963, 508981554, 511960695,
  514932364, 517896538, 520853194, 523802309, 526743862, 529677830, 532604191, 535522922, 538434002, 541337408,
  544233119, 547121113, 550001368, 552873863, 555738575, 558595485, 561444570, 564285809, 567119182, 569944666,
  572762241, 575571887, 578373583, 581167307, 583953039, 586730760, 589500448, 592262083, 595015645, 597761115,
  600498471, 603227694, 605948765, 608661664, 611366370, 614062865, 616751129, 619431143, 622102888, 624766344,
  627421493, 630068315, 632706792, 635336905, 637958635, 640571964, 643176873, 645773345, 648361360, 650940901,
  653511950, 656074488, 658628498, 661173962, 663710863, 666239182, 668758903, 671270008, 673772479, 676266300,
  678751454, 681227923, 683695691, 686154741, 688605056, 691046620, 693479416, 695903428, 698318639, 700725034,
  703122596, 705511309, 707891158, 710262127, 712624199, 714977360, 717321594, 719656886, 721983220, 724300581,
  726608954, 728908324, 731198676, 733479996, 735752268, 738015479, 740269613, 742514657, 744750595, 746977415,
  749195101, 751403640, 753603018, 755793221, 757974236, 760146048, 762308646, 764462014, 766606140, 768741010,
  770866613, 772982934, 775089960, 777187680, 779276080, 781355148, 783424871, 785485237, 787536234, 789577850,
  791610072, 793632888, 795646288, 797650258, 799644788, 801629865, 803605479, 805571618, 807528270, 809475425,
  811413072, 813341199, 815259797, 817168853, 819068358, 820958300, 822838671, 824709458, 826570652, 828422244,
  830264222, 832096577, 833919299, 835732378, 837535805, 839329571, 841113665, 842888079, 844652803, 846407829,
  848153146, 849888747, 851614623, 853330764, 855037163, 856733811, 858420699, 860097819, 861765163, 863422723,
  865070490, 866708458, 868336618, 869954963, 871563484, 873162175, 874751029, 876330037, 877899192, 879458489,
  881007919, 882547476, 884077154, 885596944, 887106842, 888606840, 890096932, 891577112, 893047374, 894507711,
  895958119, 897398590, 898829119, 900249701, 901660330, 903061001, 904451708, 905832446, 907203209, 908563994,
  909914795, 911255607, 912586425, 913907245, 915218063, 916518873, 917809672, 919090456, 920361220, 921621960,
  922872672, 924113353, 925343999, 926564606, 927775171, 928975690, 930166160, 931346578, 932516941, 933677246,
  934827489, 935967669, 937097782, 938217825, 939327797, 940427695, 941517516, 942597259, 943666921, 944726501,
  945775995, 946815404, 947844724, 948863954, 949873094, 950872140, 951861093, 952839951, 953808712, 954767376,
  955715942, 956654409, 957582777, 958501044, 959409210, 960307276, 961195239, 962073101, 962940861, 963798520,
  964646076, 965483531, 966310884, 967128136, 967935288, 968732340, 969519293, 970296147, 971062903, 971819562,
  972566126, 973302595, 974028971, 974745255, 975451448, 976147552, 976833569, 977509501, 978175348, 978831113,
  979476799, 980112406, 980737938, 981353397, 981958785, 982554105, 983139358, 983714549, 984279679, 984834752,
  985379770, 985914737, 986439656, 986954530, 987459362, 987954156, 988438915, 988913644, 989378345, 989833023,
  990277682, 990712325, 991136957, 991551582, 991956205, 992350829, 992735459, 993110100, 993474756, 993829433,
  994174135, 994508867, 994833634, 995148442, 995453295, 995748200, 996033160, 996308183, 996573274, 996828437,
  997073680, 997309008, 997534427, 997749943, 997955563, 998151292, 998337137, 998513105, 998679202, 998835434,
  998981809, 999118333, 999245014, 999361857, 999468871, 999566062, 999653438, 999731006, 999798774, 999856748,
  999904938, 999943350, 999971993, 999990873, 1000000000, 999999381, 999989025, 999968939, 999939132, 999899613,
  999850390, 999791471, 999722866, 999644583, 999556631, 999459018, 999351755, 999234849, 999108311, 998972149,
  998826373, 998670992, 998506016, 998331454, 998147317, 997953613, 997750354, 997537548, 997315205, 997083337,
  996841952, 996591062, 996330677, 996060806, 995781461, 995492652, 995194390, 994886685, 994569549, 994242992,
  993907025, 993561659, 993206906, 992842776, 992469281, 992086432, 991694241, 991292719, 990881877, 990461729,
  990032284, 989593556, 989145555, 988688295, 988221787, 987746043, 987261076, 986766898, 986263521, 985750958,
  985229221, 984698324, 984158279, 983609099, 983050796, 982483384, 981906876, 981321285, 980726625, 980122908,
  979510149, 978888360, 978257555, 977617748, 976968953, 976311184, 975644454, 974968778, 974284169, 973590643,
  972888212, 972176891, 971456696, 970727640, 969989737, 969243004, 968487453, 967723101, 966949962, 966168050,
  965377382, 964577972, 963769835, 962952987, 962127443, 961293218, 960450328, 959598789, 958738615, 957869824,
  956992430, 956106450, 955211899, 954308793, 953397149, 952476983, 951548311, 950611148, 949665513, 948711420,
  947748886, 946777929, 945798564, 944810808, 943814678, 942810191, 941797364, 940776213, 939746756, 938709010,
  937662991, 936608718, 935546206, 934475474, 933396539, 932309418, 931214129, 930110689, 928999116, 927879427,
  926751640, 925615774, 924471845, 923319871, 922159871, 920991862, 919815863, 918631891, 917439964, 916240101,
  915032320, 913816639, 912593076, 911361650, 910122379, 908875281, 907620375, 906357680, 905087213, 903808994,
  902523041, 901229373, 899928008, 898618966, 897302264, 895977923, 894645960, 893306394, 891959245, 890604532,
  889242272, 887872487, 886495193, 885110412, 883718160, 882318459, 880911327, 879496782, 878074846, 876645536,
  875208872, 873764874, 872313562, 870854955, 869389074, 867915939, 866435570, 864947988, 863453212, 861951264,
  860442164, 858925934, 857402594, 855872164, 854334668, 852790124, 851238556, 849679983, 848114429, 846541913,
  844962459, 843376088, 841782821, 840182680, 838575688, 836961866, 835341237, 833713822, 832079644, 830438726,
  828791089, 827136756, 825475749, 823808091, 822133804, 820452912, 818765436, 817071399, 815370825, 813663735,
  811950153, 810230101, 808503603, 806770680, 805031357, 803285656, 801533600, 799775212, 798010515, 796239532,
  794462286, 792678801, 790889099, 789093203, 787291137, 785482924, 783668586, 781848148, 780021632, 778189061,
  776350458, 774505847, 772655251, 770798693, 768936196, 767067784, 765193478, 763313304, 761427283, 759535439,
  757637795, 755734374, 753825200, 751910294, 749989682, 748063384, 746131425, 744193827, 742250614, 740301809,
  738347434, 736387512, 734422066, 732451120, 730474696, 728492816, 726505504, 724512783, 722514675, 720511202,
  718502389, 716488257, 714468828, 712444126, 710414173, 708378992, 706338605, 704293035, 702242303, 700186433,
  698125446, 696059365, 693988213, 691912011, 689830782, 687744547, 685653329, 683557150, 681456032, 679349997,
  677239067, 675123263, 673002608, 670877123, 668746830, 666611750, 664471906, 662327319, 660178010, 658024001,
  655865313, 653701967, 651533986, 649361390, 647184200, 645002438, 642816125, 640625281, 638429942, 636230142,
  634025916, 631817297, 629604320, 627387017, 625165423, 622939569, 620709490, 618475217, 616236783, 613994219,
  611747558, 609496831, 607242070, 604983304, 602720566, 600453885, 598183292, 595908817, 593630490, 591348341,
  589062399, 586772693, 584479252, 582182104, 579881280, 577576805, 575268710, 572957021, 570641766, 568322973,
  566000668, 563674880, 561345634, 559012957, 556676876, 554337417, 551994606, 549648468, 547299030, 544946316,
  542590351, 540231162, 537868772, 535503207, 533134489, 530762645, 528387698, 526009672, 523628590, 521244476,
  518857353, 516467245, 514074174, 511678163, 509279236, 506877413, 504472718, 502065173, 499654799, 497241619,
  494825653, 492406924, 489985452, 487561259, 485134366, 482704793, 480272561, 477837690, 475400201, 472960114,
  470517449, 468072226, 465624464, 463174183, 460721402, 458266141, 455808418, 453348253, 450885664, 448420670,
  445953290, 443483541, 441011442, 438537012, 436060268, 433581227, 431099908, 428616328, 426130504, 423642455,
  421152196, 418659744, 416165118, 413668333, 411169405, 408668353, 406165191, 403659936, 401152605, 398643212,
  396131775, 393618308, 391102827, 388585349, 386065887, 383544458, 381021077, 378495758, 375968517, 373439368,
  370908326, 368375405, 365840621, 363303986, 360765517, 358225226, 355683127, 353139236, 350593564, 348046127,
  345496937, 342946008, 340393354, 337838988, 335282923, 332725172, 330165748, 327606324, 325046900, 322487476,
  319928052, 317368628, 314809204, 312249780, 309690356, 307130932, 304571508, 302012084, 299452660, 296893236,
  294333812, 291774388, 289214964, 286655540, 284096116, 281536692, 278977268, 276417844, 273858420, 271298996,
  268739572, 266180148, 263620724, 261061300, 258501876, 255942452, 253383028, 250823604, 248264180, 245704756,
  243145332, 240585908, 238026484, 235467060, 232907636, 230348212, 227788788, 225229364, 222669940, 220110516,
  217551092, 214991668, 212432244, 209872820, 207313396, 204753972, 202194548, 199635124, 197075700, 194516276,
  191956852, 189397428, 186838004, 184278580, 181719156, 179159732, 176600308, 174040884, 171481460, 168922036,
  166362612, 163803188, 161243764, 158684340, 156124916, 153565492, 151006068, 148446644, 145887220, 143327796,
  140768372, 138208948, 135649524, 133090100, 130530675, 127971250, 125411825, 122852400, 120292975, 117733550,
  115174125, 112614700, 110055275, 107495850, 104936425, 102377000, 99817575, 97258150, 94698725, 92139300,
  89579875, 87020450, 84461025, 81901600, 79342175, 76782750, 74223325, 71663900, 69104475, 66545050,
  63985625, 61426200, 58866775, 56307350, 53747925, 51188500, 48629075, 46069650, 43510225, 40950800,
  38391375, 35831950, 33272525, 30713100, 28153675, 25594250, 23034825, 20475400, 17915975, 15356550,
  12797125, 10237700, 7678275, 5118850, 2559425, 0]

private def u130 : List Nat :=
[0, 365351203, 729982900, 1093895092, 1457087778, 1819560959, 2181314635, 2542348806, 2902663472, 3262258633,
  3621134289, 3979290440, 4336727086, 4693444226, 5049441861, 5404719991, 5759278616, 6113117736, 6466237351, 6818637461,
  7170318066, 7521279166, 7871520761, 8221042852, 8569845437, 8917928517, 9265292092, 9611936162, 9957860727, 10303065786,
  10647551341, 10991317391, 11334363936, 11676690976, 12018298512, 12359186542, 12699355067, 13038804087, 13377533602, 13715543612,
  14052834117, 14389405117, 14725256612, 15060388602, 15394801087, 15728494068, 16061467543, 16393721514, 16725255980, 17056070941,
  17386166397, 17715542348, 18044198794, 18372135735, 18699353171, 19025851102, 19351629528, 19676688450, 20001027866, 20324647778,
  20647548185, 20969729087, 21291190484, 21611932376, 21931954763, 22251257645, 22569841022, 22887704894, 23204849261, 23521274124,
  23836979481, 24151965333, 24466231680, 24779778522, 25092605858, 25404713689, 25716102015, 26026770836, 26336720152, 26645949963,
  26954460268, 27262251069, 27569322364, 27875674154, 28181306439, 28486219218, 28790412492, 29093886261, 29396640524, 29698675282,
  29999990535, 30300586282, 30600462524, 30899619261, 31198056492, 31495774218, 31792772438, 32089051153, 32384610362, 32679450066,
  32973570264, 33266970957, 33559652144, 33851613826, 34142856002, 34433378673, 34723181839, 35012265499, 35300629653, 35588274302,
  35875199445, 36161405083, 36446891215, 36731657842, 37015704963, 37299032579, 37581640690, 37863529295, 38144698395, 38425147990,
  38704878079, 38983888663, 39262179742, 39539751315, 39816603383, 40092735946, 40368149004, 40642842557, 40916816605, 41190071148,
  41462606186, 41734421719, 42005517748, 42275894271, 42545551289, 42814488803, 43082706812, 43350205316, 43616984316, 43883043811,
  44148383802, 44413004288, 44676905270, 44940086747, 45202548720, 45464291188, 45725314153, 45985617613, 46245201569, 46504066020,
  46762210967, 47019636410, 47276342349, 47532328784, 47787595715, 48042143142, 48295971065, 48549079484, 48801468398, 49053137808,
  49304087715, 49554318117, 49803829015, 50052620409, 50300692299, 50548044685, 50794677567, 51040590944, 51285784817, 51530259186,
  51774014051, 52017049411, 52259365267, 52500961618, 52741838466, 52981995808, 53221433646, 53460151979, 53698150807, 53935430130,
  54171989948, 54407830261, 54642951069, 54877352372, 55111034169, 55343996461, 55576239248, 55807762529, 56038566304, 56268650574,
  56498015339, 56726660597, 56954586349, 57181792595, 57408279334, 57634046567, 57859094293, 58083422513, 58307031226, 58529920433,
  58752090133, 58973540326, 59194271012, 59414282191, 59633573863, 59852146028, 60069998686, 60287131836, 60503545479, 60719239614,
  60934214242, 61148469362, 61362004975, 61574821080, 61786917678, 61998294768, 62208952351, 62418890426, 62628108994, 62836608054,
  63044387607, 63251447653, 63457788191, 63663409223, 63868310747, 64072492764, 64275955274, 64478698277, 64680721774, 64882025764,
  65082610248, 65282475226, 65481620698, 65680046664, 65877753124, 66074740079, 66271007529, 66466555474, 66661383914, 66855492849,
  67048882280, 67241552208, 67433502631, 67624733551, 67815244968, 68005036882, 68194109293, 68382462201, 68570095607, 68757009511,
  68943203914, 69128678815, 69313434215, 69497470114, 69680786512, 69863383410, 70045260808, 70226418706, 70406857104, 70586576002,
  70765575400, 70943855300, 71121415699, 71298256599, 71474378000, 71649779902, 71824462305, 71998425209, 72171668614, 72344192520,
  72515996926, 72687081833, 72857447241, 73027093149, 73196019558, 73364226467, 73531713876, 73698481785, 73864530193, 74029859101,
  74194468508, 74358358413, 74521528818, 74683979720, 74845711119, 75006723015, 75167015408, 75326588298, 75485441683, 75643575564,
  75800989940, 75957684810, 76113660174, 76268916032, 76423452383, 76577269226, 76730366561, 76882744387, 77034402704, 77185341511,
  77335560808, 77485060594, 77633840868, 77781901630, 77929242880, 78075864616, 78221766839, 78366949549, 78511412743, 78655156422,
  78798180585, 78940485232, 79082070363, 79222935977, 79363082074, 79502508654, 79641215716, 79779203260, 79916471286, 80053019793,
  80188848782, 80323958252, 80458348203, 80592018635, 80724969549, 80857200944, 80988712820, 81119505178, 81249578017, 81378931338,
  81507565142, 81635479428, 81762674197, 81889149450, 82014905187, 82139941409, 82264258117, 82387855310, 82510732990, 82632891157,
  82754329813, 82875048958, 82995048593, 83114328720, 83232889339, 83350730452, 83467852060, 83584254164, 83699936765, 83814899865,
  83929143464, 84042667565, 84155472169, 84267557277, 84378922891, 84489569012, 84599495642, 84708702782, 84817190434, 84924958599,
  85032007279, 85138336476, 85243946191, 85348836425, 85453007180, 85556458458, 85659190259, 85761202585, 85862495438, 85963068818,
  86062922726, 86162057164, 86260472132, 86358167631, 86455143660, 86551400221, 86646937314, 86741754938, 86835853094, 86929231782,
  87021891001, 87113830750, 87205051029, 87295551836, 87385333171, 87474395032, 87562737418, 87650360327, 87737263758, 87823447708,
  87908912176, 87993657159, 88077682655, 88160988662, 88243575177, 88325442198, 88406589721, 88487017744, 88566726264, 88645715278,
  88723984783, 88801534776, 88878365253, 88954476211, 89029867647, 89104539558, 89178491940, 89251724790, 89324238105, 89396031882,
  89467106117, 89537460807, 89607095949, 89676011540, 89744207577, 89811684057, 89878440978, 89944478336, 90009796130, 90074394356,
  90138273013, 90201432098, 90263871609, 90325591545, 90386591904, 90446872684, 90506433885, 90565275505, 90623397544, 90680800000,
  90737482874, 90793446166, 90848689875, 90903214002, 90957018548, 91010103514, 91062468900, 91114114709, 91165040942, 91215247601,
  91264734688, 91313502206, 91361550157, 91408878545, 91455487373, 91501376645, 91546546364, 91590996535, 91634727163, 91677738252,
  91720029807, 91761601834, 91802454338, 91842587325, 91882000801, 91920694772, 91958669245, 91995924226, 92032459722, 92068275741,
  92103372289, 92137749375, 92171407005, 92204345188, 92236563931, 92268063242, 92298843129, 92328903600, 92358244664, 92386866328,
  92414768601, 92441951490, 92468415004, 92494159150, 92519183936, 92543489370, 92567075459, 92589942210, 92612089630, 92633517725,
  92654226502, 92674215967, 92693486125, 92712036981, 92729868539, 92746980803, 92763373777, 92779047462, 92794001861, 92808236974,
  92821752801, 92834549341, 92846626592, 92857984551, 92868623213, 92878542573, 92887742623, 92896223355, 92903984759, 92911026822,
  92917349531, 92922952871, 92927836826, 92932001377, 92935446507, 92938172195, 92940178422, 92941465166, 92942032407, 92941880122,
  92941008289, 92939416886, 92937105890, 92934075279, 92930325030, 92925855121, 92920665531, 92914756237, 92908127219, 92900778456,
  92892709928, 92883921616, 92874413501, 92864185565, 92853237792, 92841570165, 92829182669, 92816075291, 92802248017, 92787700835,
  92772433735, 92756446707, 92739739743, 92722312836, 92704165981, 92685299172, 92665712407, 92645405684, 92624379003, 92602632365,
  92580165772, 92556979229, 92533072741, 92508446315, 92483099960, 92457033686, 92430247505, 92402741429, 92374515474, 92345569656,
  92315903992, 92285518501, 92254413204, 92222588123, 92190043281, 92156778703, 92122794414, 92088090442, 92052666815, 92016523561,
  91979660713, 91942078301, 91903776358, 91864754918, 91825014015, 91784553684, 91743373961, 91701474884, 91658856489, 91615518815,
  91571461901, 91526685785, 91481190507, 91434976106, 91388042623, 91340390097, 91292018568, 91242928076, 91193118660, 91142590360,
  91091343215, 91039377263, 90986692542, 90933289090, 90879166942, 90824326134, 90768766699, 90712488671, 90655492081, 90597776959,
  90539343334, 90480191232, 90420320677, 90359731692, 90298424297, 90236398510, 90173654346, 90110191817, 90046010932, 89981111696,
  89915494114, 89849158184, 89782103900, 89714331254, 89645840233, 89576630819, 89506702989, 89436056715, 89364691964, 89292608698,
  89219806872, 89146286434, 89072047327, 88997089486, 88921412839, 88845017306, 88767902798, 88690069219, 88611516462, 88532244412,
  88452252942, 88371541914, 88290111180, 88207960579, 88125089936, 88041499062, 87957187753, 87872155789, 87786402931, 87699928960,
  87612733673, 87524816885, 87436178429, 87346818152, 87256735917, 87165931609, 87074405121, 86982156363, 86889185259, 86795491747,
  86701075778, 86605937317, 86510076342, 86413492843, 86316186822, 86218158292, 86119407279, 86019933819, 85919737958, 85818819753,
  85717179270, 85614816586, 85511731785, 85407924961, 85303396216, 85198145660, 85092173410, 84985479592, 84878064335, 84769927781,
  84661070073, 84551491361, 84441191801, 84330171555, 84218430788, 84105969670, 83992788375, 83878887081, 83764265970, 83648925232,
  83532865068, 83416085682, 83298587278, 83180370062, 83061434240, 82941780019, 82821407604, 82700317200, 82578509017, 82455983263,
  82332740144, 82208779863, 82084102621, 81958708617, 81832598044, 81705771094, 81578227954, 81449968807, 81320993832, 81191303201,
  81060897083, 80929775640, 80797939029, 80665387399, 80532120896, 80398139659, 80263443819, 80128033499, 79991908812, 79855069862,
  79717516745, 79579249546, 79440268339, 79300573186, 79160164138, 79019041238, 78877204512, 78734653974, 78591389625, 78447411453,
  78302719432, 78157313519, 78011193657, 77864359772, 77716811771, 77568549547, 77419572971, 77269881899, 77119476164, 76968355581,
  76816519942, 76663969018, 76510702557, 76356720284, 76202021899, 76046607076, 75890475462, 75733626680, 75576060320, 75417775944,
  75258773085, 75099051242, 74938609882, 74777448435, 74615566295, 74452962817, 74289637317, 74125589067, 73960817297, 73795321189,
  73629099878, 73462152447, 73294477926, 73126075285, 72956943436, 72787081224, 72616487428, 72445160751, 72273099819, 72100303173,
  71926769261, 71752496432, 71577482926, 71401726860, 71225226218, 71047978830, 70869982353, 70691234231, 70511736587, 70331491589,
  70150501285, 69968767562, 69786292352, 69603077551, 69419125738, 69234438131, 69049016557, 68862862805, 68675978628, 68488365740,
  68300025818, 68110960502, 67921171395, 67730660017, 67539427896, 67347476521, 67154807346, 66961421785, 66767321215, 66572506926,
  66376980220, 66180742359, 65983794568, 65786138031, 65587773847, 65388703123, 65188926928, 64988446292, 64787262205, 64585375618,
  64382787442, 64179498546, 63975509708, 63770821717, 63565435321, 63359351228, 63152570104, 62945092573, 62736919892, 62528053834,
  62318494763, 62108243114, 61897299166, 61685663150, 61473335371, 61260315970, 61046605042, 60832203367, 60617110941, 60401327712,
  60184853580, 59967688397, 59749831965, 59531284036, 59312044444, 59092112838, 58871488815, 58650171918, 58428161774, 58205457819,
  57982059431, 57757966074, 57533177011, 57307691888, 57081509993, 56854630403, 56627052133, 56398774133, 56169795289, 55940114580,
  55709730757, 55478642499, 55246848416, 55014347045, 54781137020, 54547216724, 54312584463, 54077238460, 53841177121, 53604398638,
  53366900715, 53128681386, 52889738496, 52650069621, 52409672554, 52168544644, 51926683531, 51684086302, 51440750229, 51196672383,
  50951849698, 50706279010, 50459956990, 50212880143, 49965044852, 49716447347, 49467083698, 49216949823, 48966041424, 48714354203,
  48461883472, 48208624331, 47954571663, 47699720113, 47444064074, 47187597677, 46930314762, 46672208867, 46413273201, 46153500705,
  45892883825, 45631414585, 45369084558, 45105884815, 44841805875, 44576837650, 44310969372, 44044189543, 43776485745, 43507844571,
  43238251471, 42967690549, 42696144318, 42423593337, 42150015762, 41875386681, 41599676399, 41323490469, 41046836813, 40769702052,
  40492067202, 40213940204, 39935318177, 39656291817, 39376686823, 39096583482, 38815978781, 38534869668, 38253253047, 37971125781,
  37688484687, 37405326540, 37121642163, 36837434146, 36552699120, 36267433667, 35981634320, 35695297560, 35408413624, 35120985085,
  34833008262, 34544479429, 34255394778, 33965743986, 33675529613, 33384747695, 33093394177, 32801464950, 32508955838, 32215862599,
  31922180916, 31627899476, 31333020751, 31037540203, 30741453213, 30444755081, 30147441026, 29849593954, 29551282243, 29252324555,
  28952730502, 28652479805, 28351566963, 28050001764, 27747763119, 27444845237, 27141337233, 26837137915, 26532241102, 26226640518,
  25920329725, 25613302168, 25305551170, 24997087028, 24687885579, 24377939702, 24067242081, 23755803271, 23443597591, 23130617252,
  22816872961, 22502337782, 22187060907, 21870995477, 21554113236, 21236405179, 20917862028, 20598474287, 20278253066, 19957167454,
  19635207169, 19312361671, 18988620079, 18663993705, 18338448535, 18011972712, 17684554048, 17356214284, 17026924272, 16696618628,
  16365337900, 16033055616, 15699734661, 15365400894, 15029994155, 14693549868, 14355993638, 14017346666, 13677580160, 13336673297,
  12994610167, 12651366497, 12306916810, 11961242208, 11614319058, 11266122859, 10916629887, 10565807831, 10213652655, 9860109028,
  9505145121, 9148727376, 8790820059, 8431384975, 8070382344, 7707768611, 7343498351, 6977522225, 6609798787, 6240256172,
  5868832584, 5495460993, 5120067877, 4742572547, 4362886578, 3980911408, 3596541477, 3209645690, 2820083082, 2427691551,
  2032281511, 1633630441, 1231466681, 825458453, 415185290, 0]

private def c170_m0 : List Nat :=
[0, 313014754, 625422187, 937222216, 1248414758, 1558999730, 1868977050, 2178346636, 2487108405, 2795262276,
  3102808167, 3409745996, 3716075682, 4021797144, 4326910301, 4631415072, 4935311377, 5238599136, 5541278268, 5843348693,
  6144810332, 6445663105, 6745906933, 7045541736, 7344567436, 7642983954, 7940791211, 8237989129, 8534577630, 8830556636,
  9125926069, 9420685852, 9714835907, 10008376158, 10301306527, 10593626937, 10885337312, 11176437576, 11466927652, 11756807465,
  12046076939, 12334735998, 12622784567, 12910222570, 13197049933, 13483266581, 13768872440, 14053867435, 14338251493, 14622024539,
  14905186500, 15187737302, 15469676872, 15751005137, 16031722024, 16311827460, 16591321373, 16870203691, 17148474342, 17426133254,
  17703180355, 17979615574, 18255438840, 18530650082, 18805249230, 19079236212, 19352610959, 19625373401, 19897523467, 20169061088,
  20439986195, 20710298719, 20979998590, 21249085740, 21517560101, 21785421604, 22052670181, 22319305765, 22585328288, 22850737682,
  23115533881, 23379716818, 23643286426, 23906242639, 24168585390, 24430314614, 24691430245, 24951932217, 25211820466, 25471094926,
  25729755533, 25987802223, 26245234931, 26502053593, 26758258146, 27013848526, 27268824670, 27523186515, 27776933999, 28030067059,
  28282585632, 28534489657, 28785779073, 29036453817, 29286513829, 29535959048, 29784789413, 30033004864, 30280605341, 30527590784,
  30773961134, 31019716331, 31264856316, 31509381031, 31753290417, 31996584416, 32239262970, 32481326021, 32722773512, 32963605386,
  33203821585, 33443422054, 33682406736, 33920775575, 34158528516, 34395665503, 34632186481, 34868091395, 35103380190, 35338052812,
  35572109207, 35805549321, 36038373101, 36270580493, 36502171445, 36733145904, 36963503817, 37193245133, 37422369799, 37650877764,
  37878768977, 38106043387, 38332700943, 38558741595, 38784165292, 39008971985, 39233161624, 39456734160, 39679689543, 39902027725,
  40123748657, 40344852291, 40565338579, 40785207474, 41004458927, 41223092892, 41441109322, 41658508169, 41875289388, 42091452932,
  42306998755, 42521926812, 42736237057, 42949929445, 43163003931, 43375460470, 43587299017, 43798519529, 44009121961, 44219106269,
  44428472409, 44637220338, 44845350013, 45052861391, 45259754429, 45466029084, 45671685313, 45876723074, 46081142325, 46284943025,
  46488125131, 46690688602, 46892633396, 47093959472, 47294666789, 47494755306, 47694224982, 47893075777, 48091307651, 48288920563,
  48485914473, 48682289342, 48878045129, 49073181796, 49267699303, 49461597611, 49654876681, 49847536474, 50039576952, 50230998077,
  50421799810, 50611982114, 50801544951, 50990488283, 51178812073, 51366516284, 51553600880, 51740065823, 51925911077, 52111136607,
  52295742376, 52479728348, 52663094488, 52845840761, 53027967132, 53209473566, 53390360028, 53570626485, 53750272903, 53929299247,
  54107705485, 54285491583, 54462657509, 54639203230, 54815128714, 54990433929, 55165118843, 55339183425, 55512627643, 55685451467,
  55857654867, 56029237812, 56200200273, 56370542220, 56540263624, 56709364457, 56877844690, 57045704294, 57212943242, 57379561507,
  57545559061, 57710935878, 57875691931, 58039827194, 58203341642, 58366235249, 58528507991, 58690159842, 58851190779, 59011600778,
  59171389816, 59330557869, 59489104915, 59647030932, 59804335897, 59961019790, 60117082589, 60272524273, 60427344823, 60581544218,
  60735122439, 60888079467, 61040415283, 61192129868, 61343223205, 61493695277, 61643546066, 61792775556, 61941383730, 62089370573,
  62236736069, 62383480203, 62529602961, 62675104328, 62819984291, 62964242836, 63107879949, 63250895619, 63393289833, 63535062579,
  63676213845, 63816743621, 63956651895, 64095938658, 64234603899, 64372647609, 64510069778, 64646870398, 64783049460, 64918606956,
  65053542877, 65187857217, 65321549968, 65454621123, 65587070676, 65718898620, 65850104950, 65980689660, 66110652744, 66239994197,
  66368714015, 66496812193, 66624288726, 66751143610, 66877376842, 67002988417, 67127978333, 67252346586, 67376093172, 67499218089,
  67621721334, 67743602904, 67864862797, 67985501010, 68105517541, 68224912387, 68343685547, 68461837017, 68579366796, 68696274881,
  68812561271, 68928225962, 69043268953, 69157690241, 69271489823, 69384667696, 69497223858, 69609158305, 69720471035, 69831162043,
  69941231326, 70050678879, 70159504698, 70267708778, 70375291113, 70482251698, 70588590526, 70694307590, 70799402883, 70903876397,
  71007728123, 71110958051, 71213566172, 71315552476, 71416916952, 71517659589, 71617780377, 71717279304, 71816156358, 71914411529,
  72012044804, 72109056173, 72205445623, 72301213144, 72396358724, 72490882352, 72584784017, 72678063709, 72770721417, 72862757132,
  72954170843, 73044962542, 73135132219, 73224679866, 73313605475, 73401909039, 73489590551, 73576650004, 73663087393, 73748902713,
  73834095959, 73918667127, 74002616214, 74085943218, 74168648138, 74250730972, 74332191720, 74413030383, 74493246962, 74572841459,
  74651813878, 74730164222, 74807892497, 74884998708, 74961482861, 75037344964, 75112585025, 75187203054, 75261199060, 75334573055,
  75407325051, 75479455061, 75550963098, 75621849178, 75692113316, 75761755529, 75830775835, 75899174252, 75966950801, 76034105501,
  76100638374, 76166549443, 76231838731, 76296506262, 76360552062, 76423976157, 76486778574, 76548959341, 76610518487, 76671456042,
  76731772036, 76791466501, 76850539470, 76908990976, 76966821053, 77024029736, 77080617061, 77136583064, 77191927783, 77246651256,
  77300753522, 77354234621, 77407094593, 77459333479, 77510951321, 77561948162, 77612324045, 77662079014, 77711213113, 77759726387,
  77807618882, 77854890645, 77901541722, 77947572160, 77992982006, 78037771309, 78081940117, 78125488479, 78168416444, 78210724062,
  78252411382, 78293478453, 78333925326, 78373752050, 78412958676, 78451545254, 78489511834, 78526858466, 78563585200, 78599692086,
  78635179174, 78670046513, 78704294152, 78737922140, 78770930526, 78803319358, 78835088683, 78866238548, 78896769000, 78926680084,
  78955971846, 78984644329, 79012697577, 79040131633, 79066946537, 79093142330, 79118719052, 79143676740, 79168015432, 79191735163,
  79214835966, 79237317875, 79259180920, 79280425131, 79301050535, 79321057157, 79340445022, 79359214151, 79377364563, 79394896276,
  79411809305, 79428103662, 79443779357, 79458836397, 79473274787, 79487094528, 79500295618, 79512878053, 79524841824, 79536186919,
  79546913323, 79557021017, 79566509977, 79575380176, 79583631582, 79591264158, 79598277863, 79604672651, 79610448470, 79615605263,
  79620142967, 79624061512, 79627360823, 79630040817, 79632101405, 79633542488, 79634363961, 79634565709, 79634147609, 79633109545,
  79631451412, 79629173116, 79626274575, 79622755715, 79618616472, 79613856789, 79608476618, 79602475919, 79595854659, 79588612813,
  79580750364, 79572267303, 79563163627, 79553439340, 79543094454, 79532128987, 79520542964, 79508336415, 79495509379, 79482061899,
  79467994024, 79453305810, 79437997317, 79422068613, 79405519771, 79388350869, 79370561991, 79352153225, 79333124664, 79313476406,
  79293208554, 79272321214, 79250814497, 79228688518, 79205943395, 79182579252, 79158596215, 79133994414, 79108773982, 79082935056,
  79056477777, 79029402288, 79001708735, 78973397266, 78944468032, 78914921190, 78884756896, 78853975308, 78822576587, 78790560895,
  78757928397, 78724679259, 78690813649, 78656331735, 78621233689, 78585519681, 78549189884, 78512244472, 78474683619, 78436507499,
  78397716288, 78358310161, 78318289294, 78277653863, 78236404044, 78194540013, 78152061944, 78108970012, 78065264391, 78020945254,
  77976012774, 77930467122, 77884308468, 77837536981, 77790152828, 77742156175, 77693547185, 77644326021, 77594492842, 77544047810,
  77492991088, 77441322837, 77389043215, 77336152376, 77282650472, 77228537650, 77173814054, 77118479824, 77062535099, 77005980014,
  76948814698, 76891039276, 76832653868, 76773658590, 76714053550, 76653838854, 76593014601, 76531580884, 76469537790, 76406885401,
  76343623792, 76279753031, 76215273181, 76150184298, 76084486431, 76018179623, 75951263910, 75883739320, 75815605872, 75746863577,
  75677512438, 75607552449, 75536983595, 75465805852, 75394019186, 75321623553, 75248618900, 75175005163, 75100782267, 75025950127,
  74950508647, 74874457719, 74797797223, 74720527026, 74642646983, 74564156937, 74485056715, 74405346132, 74325024988, 74244093069,
  74162550146, 74080395973, 73997630289, 73914252817, 73830263261, 73745661308, 73660446626, 73574618866, 73488177657, 73401122609,
  73313453311, 73225169331, 73136270212, 73046755475, 72956624616, 72865877106, 72774512387, 72682529876, 72589928958, 72496708990,
  72402869295, 72308409165, 72213327854, 72117624581, 72021298524, 71924348820, 71826774561, 71728574794, 71629748513, 71530294660,
  71430212118, 71329499707, 71228156178, 71126180205, 71023570378, 70920325193, 70816443036, 70711922162, 70606764047, 70500970147,
  70394542264, 70287482347, 70179791780, 70071471927, 69962524109, 69852949653, 69742749868, 69631926043, 69520479449, 69408411313,
  69295722868, 69182415329, 69068489891, 68953947732, 68838789984, 68723017732, 68606632098, 68489634238, 68372025181, 68253805908,
  68134977494, 68015540964, 67895497355, 67774847823, 67653593309, 67531734704, 67409272910, 67286208868, 67162543440, 67038277469,
  66913411780, 66787947176, 66661884443, 66535224376, 66407967751, 66280115293, 66151667708, 66022625713, 65892990004, 65762761320,
  65631940318, 65500527538, 65368523564, 65235928959, 65102744817, 64968971201, 64834608644, 64699657660, 64564118740, 64427992356,
  64291278957, 64153978972, 64016092807, 63877620813, 63738563353, 63598920769, 63458693381, 63317881485, 63176485357, 63034505212,
  62891941279, 62748793765, 62605062853, 62460748703, 62315851414, 62170371097, 62024307842, 61877661712, 61730432747, 61582620962,
  61434226347, 61285248865, 61135688415, 60985544910, 60834818237, 60683508256, 60531614801, 60379137678, 60226077182, 60072434009,
  59918207783, 59763398188, 59608004790, 59452027125, 59295464790, 59138317259, 58980583976, 58822264912, 58663359443, 58503866912,
  58343786629, 58183117871, 58021859880, 57860011863, 57697573092, 57534542702, 57370919790, 57206703416, 57041892707, 56876486645,
  56710484171, 56543884296, 56376685878, 56208888071, 56040489758, 55871489663, 55701886463, 55531678790, 55360865227, 55189444431,
  55017414885, 54844775020, 54671523214, 54497657791, 54323177151, 54148079504, 53972363000, 53796025728, 53619065916, 53441481631,
  53263270567, 53084430669, 52904959740, 52724855376, 52544115339, 52362737051, 52180718157, 51998055878, 51814747576, 51630790459,
  51446181629, 51260918110, 51074996803, 50888414475, 50701167801, 50513253337, 50324667514, 50135406646, 49945466876, 49754844346,
  49563534897, 49371534204, 49178837772, 48985440920, 48791338771, 48596526242, 48400998021, 48204748562, 48007772060, 47810062499,
  47611613475, 47412418258, 47212469761, 47011760506, 46810282583, 46608027606, 46404986657, 46201150247, 45996508170, 45791049446,
  45584762202, 45377633513, 45169649214, 44960793611, 44751049131, 44540395789, 44328809530, 44116835470, 43904471869, 43691778566,
  43478782807, 43265390171, 43051598855, 42837402770, 42622804341, 42407801709, 42192392994, 41976576295, 41760345305, 41543702475,
  41326645844, 41109173431, 40891283234, 40672968707, 40454223221, 40235053818, 40015467625, 39795444031, 39574976177, 39354080610,
  39132750439, 38910988203, 38688815592, 38466196830, 38243124772, 38019601911, 37795635674, 37571213856, 37346334028, 37120993720,
  36895190455, 36668921713, 36442190049, 36214992914, 35987322554, 35759176313, 35530556778, 35301461262, 35071897684, 34841852663,
  34611307211, 34380269268, 34148735949, 33916797948, 33684280961, 33451265271, 33217747864, 32983725683, 32749195630, 32514154565,
  32278599302, 32042526611, 31805927315, 31568803997, 31331153286, 31092971761, 30854255952, 30615002335, 30375201145, 30134854950,
  29893960065, 29652512761, 29410509225, 29167939132, 28924805037, 28681102971, 28436828875, 28191978636, 27946548074, 27700532941,
  27453928917, 27206724683, 26958922707, 26710518446, 26461507276, 26211884492, 25961645307, 25710872623, 25459634811, 25207750528,
  24955229380, 24702051083, 24448210130, 24193716302, 23938548505, 23682700939, 23426262714, 23169132630, 22911304501, 22652772042,
  22393528809, 22133568239, 21872883647, 21611485322, 21349349094, 21086467833, 20822834214, 20558458782, 20293315849, 20027397615,
  19760714779, 19493240393, 19225023639, 18956017648, 18686194153, 18415544138, 18144058313, 17871727169, 17598561804, 17324531294,
  17049625344, 16773833399, 16497144565, 16219570138, 15941076088, 15661650543, 15381281298, 15099990077, 14817747711, 14534488799,
  14250253869, 13965016427, 13678739338, 13391448437, 13103083541, 12813680049, 12523163539, 12231555185, 11938826166, 11644955629,
  11349927632, 11053717867, 10756300820, 10457657557, 10157764402, 9856596812, 9554131016, 9250334655, 8945203639, 8638682580,
  8330739588, 8021341039, 7710451127, 7398031580, 7084042533, 6768440338, 6451179467, 6132210468, 5811491769, 5488951366,
  5164527303, 4838152372, 4509752847, 4179247802, 3846548536, 3511556163, 3174164731, 2834242668, 2491648413, 2146219095,
  1797764106, 1446059492, 1090831444, 731744603, 368371340, 0]

private def c170_out : List Nat :=
[0, 305739777, 610880247, 915421390, 1219363185, 1522705611, 1825448648, 2127592276, 2429136474, 2730081222,
  3030426500, 3330172288, 3629318565, 3927865312, 4225812508, 4523160134, 4819908169, 5116056594, 5411605389, 5706554534,
  6000904009, 6294653794, 6587803870, 6880354218, 7172304818, 7463655650, 7754406695, 8044557933, 8334109345, 8623060912,
  8911412614, 9199164432, 9486316347, 9772868340, 10058820392, 10344172483, 10628924595, 10913076708, 11196628804, 11479580864,
  11761932868, 12043684798, 12324836636, 12605388362, 12885339958, 13164691405, 13443442685, 13721593779, 13999144668, 14276095334,
  14552445759, 14828195924, 15103345811, 15377895401, 15651844677, 15925193620, 16197942212, 16470090435, 16741638270, 17012585700,
  17282932707, 17552679273, 17821825380, 18090371010, 18358316145, 18625660768, 18892404861, 19158548406, 19424091386, 19689033783,
  19953375579, 20217116758, 20480257302, 20742797193, 21004736415, 21266074950, 21526812781, 21786949891, 22046486262, 22305421878,
  22563756722, 22821490777, 23078624027, 23335156454, 23591088042, 23846418775, 24101148636, 24355277608, 24608805675, 24861732820,
  25114059028, 25365784282, 25616908566, 25867431864, 26117354160, 26366675437, 26615395681, 26863514875, 27111033004, 27357950052,
  27604266003, 27849980842, 28095094554, 28339607123, 28583518534, 28826828772, 29069537822, 29311645668, 29553152296, 29794057691,
  30034361839, 30274064724, 30513166332, 30751666649, 30989565660, 31226863351, 31463559707, 31699654715, 31935148360, 32170040629,
  32404331507, 32638020981, 32871109037, 33103595661, 33335480840, 33566764560, 33797446809, 34027527572, 34257006837, 34485884591,
  34714160820, 34941835512, 35168908654, 35395380233, 35621250237, 35846518653, 36071185469, 36295250672, 36518714250, 36741576191,
  36963836483, 37185495114, 37406552072, 37627007345, 37846860921, 38066112789, 38284762937, 38502811354, 38720258028, 38937102948,
  39153346103, 39368987481, 39584027071, 39798464863, 40012300845, 40225535006, 40438167336, 40650197824, 40861626459, 41072453230,
  41282678127, 41492301140, 41701322257, 41909741469, 42117558765, 42324774134, 42531387566, 42737399051, 42942808579, 43147616139,
  43351821721, 43555425315, 43758426910, 43960826496, 44162624063, 44363819601, 44564413100, 44764404549, 44963793938, 45162581257,
  45360766495, 45558349642, 45755330688, 45951709622, 46147486434, 46342661114, 46537233651, 46731204035, 46924572255, 47117338301,
  47309502162, 47501063828, 47692023289, 47882380534, 48072135552, 48261288333, 48449838866, 48637787141, 48825133147, 49011876874,
  49198018311, 49383557448, 49568494274, 49752828778, 49936560951, 50119690781, 50302218258, 50484143372, 50665466112, 50846186468,
  51026304430, 51205819987, 51384733129, 51563043846, 51740752127, 51917857963, 52094361343, 52270262258, 52445560698, 52620256652,
  52794350111, 52967841065, 53140729505, 53313015421, 53484698804, 53655779644, 53826257932, 53996133659, 54165406815, 54334077392,
  54502145381, 54669610773, 54836473560, 55002733733, 55168391284, 55333446205, 55497898487, 55661748123, 55824995105, 55987639425,
  56149681076, 56311120051, 56471956342, 56632189942, 56791820844, 56950849042, 57109274529, 57267097299, 57424317346, 57580934663,
  57736949245, 57892361087, 58047170182, 58201376526, 58354980113, 58507980939, 58660378999, 58812174288, 58963366802, 59113956537,
  59263943489, 59413327655, 59562109031, 59710287613, 59857863399, 60004836385, 60151206570, 60296973950, 60442138523, 60586700288,
  60730659242, 60874015384, 61016768712, 61158919225, 61300466922, 61441411802, 61581753864, 61721493108, 61860629534, 61999163142,
  62137093932, 62274421904, 62411147058, 62547269396, 62682788918, 62817705625, 62952019518, 63085730599, 63218838869, 63351344329,
  63483246982, 63614546829, 63745243873, 63875338115, 64004829558, 64133718205, 64262004057, 64389687118, 64516767390, 64643244876,
  64769119579, 64894391502, 65019060647, 65143127018, 65266590618, 65389451449, 65511709515, 65633364819, 65754417364, 65874867153,
  65994714189, 66113958475, 66232600013, 66350638807, 66468074859, 66584908171, 66701138746, 66816766586, 66931791693, 67046214069,
  67160033716, 67273250635, 67385864827, 67497876293, 67609285034, 67720091050, 67830294340, 67939894905, 68048892743, 68157287853,
  68265080233, 68372269881, 68478856794, 68584840968, 68690222399, 68795001083, 68899177014, 69002750187, 69105720594, 69208088228,
  69309853080, 69411015140, 69511574399, 69611530847, 69710884472, 69809635264, 69907783210, 70005328298, 70102270515, 70198609849,
  70294346286, 70389479813, 70484010417, 70577938085, 70671262802, 70763984556, 70856103332, 70947619117, 71038531898, 71128841662,
  71218548395, 71307652084, 71396152717, 71484050281, 71571344764, 71658036155, 71744124441, 71829609612, 71914491657, 71998770566,
  72082446329, 72165518936, 72247988379, 72329854650, 72411117740, 72491777643, 72571834351, 72651287859, 72730138162, 72808385254,
  72886029131, 72963069790, 73039507228, 73115341443, 73190572433, 73265200198, 73339224738, 73412646053, 73485464145, 73557679015,
  73629290667, 73700299105, 73770704333, 73840506356, 73909705180, 73978300811, 74046293258, 74113682528, 74180468631, 74246651576,
  74312231374, 74377208036, 74441581574, 74505352001, 74568519331, 74631083578, 74693044757, 74754402884, 74815157976, 74875310049,
  74934859122, 74993805214, 75052148344, 75109888532, 75167025798, 75223560164, 75279491653, 75334820286, 75389546087, 75443669080,
  75497189289, 75550106740, 75602421458, 75654133469, 75705242800, 75755749478, 75805653531, 75854954988, 75903653877, 75951750227,
  75999244068, 76046135429, 76092424341, 76138110835, 76183194941, 76227676690, 76271556114, 76314833245, 76357508114, 76399580752,
  76441051192, 76481919466, 76522185605, 76561849642, 76600911608, 76639371535, 76677229455, 76714485398, 76751139396, 76787191480,
  76822641681, 76857490028, 76891736552, 76925381281, 76958424245, 76990865471, 77022704987, 77053942820, 77084578996, 77114613540,
  77144046476, 77172877828, 77201107619, 77228735870, 77255762601, 77282187832, 77308011580, 77333233862, 77357854694, 77381874088,
  77405292058, 77428108613, 77450323762, 77471937513, 77492949870, 77513360837, 77533170415, 77552378602, 77570985395, 77588990789,
  77606394775, 77623197343, 77639398479, 77654998167, 77669996387, 77684393118, 77698188334, 77711382006, 77723974102, 77735964586,
  77747353418, 77758140554, 77768325947, 77777909545, 77786891292, 77795271126, 77803048980, 77810224784, 77816798461, 77822769928,
  77828139097, 77832905874, 77837070157, 77840631838, 77843590802, 77845946925, 77847700076, 77848850114, 77849396889, 77849340260,
  77848680095, 77847416273, 77845548685, 77843077230, 77840001816, 77836322359, 77832038782, 77827151017, 77821659002, 77815562685,
  77808862019, 77801556965, 77793647491, 77785133572, 77776015189, 77766292331, 77755964992, 77745033173, 77733496881, 77721356128,
  77708610933, 77695261319, 77681307317, 77666748961, 77651586294, 77635819361, 77619448215, 77602472911, 77584893509, 77566710075,
  77547922679, 77528531395, 77508536300, 77487937475, 77466735007, 77444928984, 77422519499, 77399506649, 77375890533, 77351671253,
  77326848916, 77301423631, 77275395509, 77248764664, 77221531212, 77193695275, 77165256975, 77136216434, 77106573778, 77076329135,
  77045482633, 77014034403, 76981984577, 76949333288, 76916080671, 76882226862, 76847771997, 76812716214, 76777059651, 76740802446,
  76703944739, 76666486668, 76628428373, 76589769993, 76550511667, 76510653535, 76470195734, 76429138402, 76387481677, 76345225695,
  76302370591, 76258916500, 76214863554, 76170211885, 76124961624, 76079112898, 76032665834, 75985620557, 75937977189, 75889735854,
  75840896678, 75791459784, 75741425293, 75690793321, 75639563982, 75587737387, 75535313641, 75482292847, 75428675105, 75374460513,
  75319649162, 75264241139, 75208236527, 75151635403, 75094437838, 75036643900, 74978253649, 74919267141, 74859684426, 74799505547,
  74738730541, 74677359438, 74615392263, 74552829034, 74489669762, 74425914453, 74361563104, 74296615705, 74231072237, 74164932674,
  74098196980, 74030865112, 73962937016, 73894412630, 73825291882, 73755574691, 73685260966, 73614350604, 73542843493, 73470739510,
  73398038521, 73324740381, 73250844931, 73176352001, 73101261408, 73025572956, 72949286435, 72872401623, 72794918282, 72716836160,
  72638154990, 72558874490, 72478994360, 72398514285, 72317433932, 72235752951, 72153470973, 72070587610, 71987102455, 71903015080,
  71818325037, 71733031856, 71647135044, 71560634084, 71473528435, 71385817530, 71297500775, 71208577549, 71119047201, 71028909050,
  70938162384, 70846806456, 70754840484, 70662263650, 70569075096, 70475273921, 70380859182, 70285829888, 70190184998, 70093923417,
  69997043991, 69899545503, 69801426668, 69702686125, 69603322427, 69503334033, 69402719294, 69301476429, 69199606851, 69097111955,
  68993993480, 68890253315, 68785892783, 68680913187, 68575315788, 68469101854, 68362272633, 68254829356, 68146773236, 68038105440,
  67928827144, 67818939505, 67708443661, 67597340733, 67485631795, 67373317877, 67260400045, 67146879399, 67032756912, 66918033511,
  66802710215, 66686787996, 66570267836, 66453150838, 66335437888, 66217129826, 66098227500, 65978731798, 65858643531, 65737963490,
  65616692447, 65494831156, 65372380350, 65249340775, 65125713155, 65001498166, 64876696464, 64751308716, 64625335569, 64498777714,
  64371635758, 64243910193, 64115601555, 63986710360, 63857237654, 63727183452, 63596548242, 63465332489, 63333536640, 63201161119,
  63068206330, 62934672656, 62800560458, 62665870042, 62530601726, 62394755808, 62258332563, 62121332244, 61983755082, 61845601249,
  61706870932, 61567564294, 61427681475, 61287222593, 61146187704, 61004576878, 60862390163, 60719627581, 60576289130, 60432374784,
  60287884493, 60142818180, 59997175702, 59850956933, 59704161720, 59556789884, 59408841219, 59260315492, 59111212959, 58961534277,
  58811279033, 58660446872, 58509037322, 58357049881, 58204484108, 58051339441, 57897615286, 57743311578, 57588427656, 57432962827,
  57276916365, 57120287510, 56963075468, 56805279411, 56646898576, 56487932062, 56328378932, 56168238211, 56007508992, 55846190221,
  55684280807, 55521779725, 55358685800, 55194998153, 55030715633, 54865836931, 54700360692, 54534285514, 54367609948, 54200332618,
  54032451976, 53863966420, 53694874297, 53525173899, 53354863595, 53183941563, 53012405922, 52840254730, 52667486185, 52494098324,
  52320088809, 52145455557, 51970196339, 51794308722, 51617790438, 51440638880, 51262851663, 51084425980, 50905359164, 50725648393,
  50545290741, 50364283205, 50182622656, 50000305833, 49817329384, 49633689837, 49449383595, 49264406944, 49078756001, 48892426881,
  48705415397, 48517717198, 48329327761, 48140242380, 47950456151, 47759963965, 47568760484, 47376840136, 47184197090, 46990825305,
  46796718352, 46601869475, 46406271562, 46209917110, 46012798184, 45814906374, 45616232737, 45416767760, 45216501212, 45015422089,
  44813518494, 44610777479, 44407184855, 44202724905, 43997380032, 43791130227, 43583951413, 43376384798, 43168428642, 42960142784,
  42751554470, 42542569278, 42333185406, 42123396766, 41913205782, 41702610595, 41491609324, 41280200070, 41068376524, 40856141138,
  40643491952, 40430426983, 40216944230, 40003037148, 39788699107, 39573937149, 39358758401, 39143142252, 38927081843, 38710593721,
  38493670995, 38276316203, 38058551036, 37840339718, 37621675105, 37402559689, 37183000897, 36962986524, 36742514140, 36521581277,
  36300185457, 36078324160, 35855999940, 35633210249, 35409947333, 35186208536, 34961996446, 34737308374, 34512152241, 34286514664,
  34060376657, 33833746158, 33606620284, 33379089727, 33150980184, 32922371939, 32693261976, 32463647240, 32233524632, 32002891011,
  31771743192, 31540077946, 31307886094, 31075170221, 30841926955, 30608152875, 30373844510, 30138998338, 29903604592, 29667665841,
  29431178400, 29194138540, 28956542449, 28718379800, 28479653149, 28240358528, 28000491876, 27760049081, 27519025964, 27277418276,
  27035221697, 26792424907, 26549030376, 26305033560, 26060429835, 25815214496, 25569382756, 25323017516, 25076187149, 24828710310,
  24580596607, 24331825754, 24082392245, 23832305861, 23581545508, 23330105386, 23078074605, 22825351966, 22571931281, 22317806267,
  22062970479, 21807417354, 21551140206, 21294149326, 21036420543, 20777946726, 20518720551, 20258752564, 19998017076, 19736506287,
  19474230895, 19211163953, 18947354644, 18682756097, 18417340047, 18151097476, 17884019095, 17616095396, 17347337476, 17077714411,
  16807215906, 16535831406, 16263550016, 15990383033, 15716296427, 15441278326, 15165316525, 14888432748, 14610597826, 14331746358,
  14051918872, 13771088875, 13489219230, 13206335774, 12922378322, 12637382274, 12351273209, 12064072299, 11775750725, 11486287632,
  11195667079, 10903864758, 10610855156, 10316619337, 10021133626, 9724373480, 9426315129, 9126926212, 8826202640, 8524089025,
  8220553478, 7915562373, 7609079906, 7301067803, 6991486200, 6680291449, 6367438022, 6052876468, 5736565214, 5418432256,
  5098415637, 4776448151, 4452456071, 4126358471, 3798066650, 3467481721, 3134497733, 2798983115, 2460796304, 2119774430,
  1775726885, 1428429715, 1077609112, 722929715, 363963896, 0]

private def c171_out : List Nat :=
[0, 304465468, 608334250, 911606327, 1214281680, 1516360289, 1817842136, 2118727202, 2419015468, 2718706915,
  3017801524, 3316299277, 3614200155, 3911504139, 4208211211, 4504321352, 4799834544, 5094750768, 5389070005, 5682792238,
  5975917448, 6268445616, 6560376725, 6851710756, 7142447691, 7432587511, 7722130199, 8011075737, 8299424106, 8587175289,
  8874329267, 9160886023, 9446845539, 9732207797, 10016972779, 10301140467, 10584710844, 10867683892, 11150059593, 11431837930,
  11713018885, 11993602441, 12273588580, 12552977284, 12831768536, 13109962319, 13387558616, 13664557409, 13940958681, 14216762414,
  14491968592, 14766577197, 15040588212, 15314001620, 15586817404, 15859035547, 16130656033, 16401678844, 16672103963, 16941931374,
  17211161059, 17479793002, 17747827186, 18015263595, 18282102212, 18548343020, 18813986003, 19079031145, 19343478429, 19607327838,
  19870579357, 20133232969, 20395288657, 20656746406, 20917606199, 21177868020, 21437531854, 21696597684, 21955065494, 22212935269,
  22470206992, 22726880648, 22982956222, 23238433697, 23493313058, 23747594289, 24001277375, 24254362301, 24506849051, 24758737610,
  25010027962, 25260720092, 25510813986, 25760309628, 26009207003, 26257506097, 26505206894, 26752309380, 26998813540, 27244719359,
  27490026823, 27734735917, 27978846627, 28222358938, 28465272836, 28707588307, 28949305337, 29190423912, 29430944018, 29670865640,
  29910188765, 30148913380, 30387039470, 30624567022, 30861496022, 31097826457, 31333558314, 31568691579, 31803226239, 32037162281,
  32270499692, 32503238459, 32735378569, 32966920009, 33197862767, 33428206829, 33657952184, 33887098818, 34115646720, 34343595877,
  34570946276, 34797697906, 35023850755, 35249404810, 35474360060, 35698716493, 35922474097, 36145632860, 36368192771, 36590153818,
  36811515989, 37032279274, 37252443661, 37472009138, 37690975695, 37909343320, 38127112003, 38344281732, 38560852497, 38776824287,
  38992197090, 39206970897, 39421145696, 39634721477, 39847698229, 40060075942, 40271854606, 40483034210, 40693614743, 40903596195,
  41112978556, 41321761816, 41529945964, 41737530990, 41944516884, 42150903636, 42356691236, 42561879673, 42766468937, 42970459018,
  43173849906, 43376641591, 43578834062, 43780427309, 43981421322, 44181816091, 44381611605, 44580807854, 44779404828, 44977402516,
  45174800908, 45371599994, 45567799763, 45763400204, 45958401307, 46152803062, 46346605458, 46539808484, 46732412130, 46924416385,
  47115821238, 47306626679, 47496832697, 47686439282, 47875446422, 48063854107, 48251662326, 48438871068, 48625480323, 48811490080,
  48996900328, 49181711056, 49365922254, 49549533910, 49732546014, 49914958556, 50096771524, 50277984908, 50458598697, 50638612881,
  50818027449, 50996842390, 51175057694, 51352673351, 51529689350, 51706105681, 51881922333, 52057139296, 52231756560, 52405774115,
  52579191951, 52752010058, 52924228426, 53095847045, 53266865906, 53437284998, 53607104313, 53776323841, 53944943572, 54112963497,
  54280383608, 54447203895, 54613424349, 54779044962, 54944065725, 55108486629, 55272307667, 55435528829, 55598150108, 55760171496,
  55921592985, 56082414568, 56242636237, 56402257984, 56561279802, 56719701685, 56877523625, 57034745616, 57191367651, 57347389724,
  57502811829, 57657633959, 57811856109, 57965478273, 58118500446, 58270922622, 58422744796, 58573966963, 58724589119, 58874611259,
  59024033378, 59172855472, 59321077538, 59468699571, 59615721568, 59762143526, 59907965441, 60053187310, 60197809130, 60341830899,
  60485252614, 60628074272, 60770295872, 60911917412, 61052938890, 61193360304, 61333181653, 61472402935, 61611024150, 61749045297,
  61886466375, 62023287383, 62159508321, 62295129188, 62430149985, 62564570711, 62698391367, 62831611953, 62964232469, 63096252916,
  63227673294, 63358493604, 63488713847, 63618334024, 63747354136, 63875774184, 64003594169, 64130814092, 64257433955, 64383453758,
  64508873503, 64633693192, 64757912826, 64881532406, 65004551933, 65126971409, 65248790835, 65370010212, 65490629541, 65610648824,
  65730068061, 65848887253, 65967106401, 66084725505, 66201744566, 66318163584, 66433982558, 66549201489, 66663820376, 66777839219,
  66891258016, 67004076766, 67116295467, 67227914118, 67338932715, 67449351256, 67559169738, 67668388157, 67777006509, 67885024789,
  67992442991, 68099261110, 68205479139, 68311097070, 68416114896, 68520532608, 68624350196, 68727567649, 68830184957, 68932202107,
  69033619087, 69134435885, 69234652487, 69334268879, 69433285046, 69531700975, 69629516650, 69726732057, 69823347180, 69919362003,
  70014776512, 70109590690, 70203804522, 70297417993, 70390431086, 70482843786, 70574656078, 70665867947, 70756479377, 70846490354,
  70935900863, 71024710889, 71112920419, 71200529439, 71287537935, 71373945895, 71459753305, 71544960154, 71629566430, 71713572122,
  71796977219, 71879781711, 71961985588, 72043588841, 72124591461, 72204993441, 72284794773, 72363995450, 72442595466, 72520594816,
  72597993495, 72674791499, 72750988824, 72826585468, 72901581428, 72975976703, 73049771293, 73122965197, 73195558416, 73267550952,
  73338942807, 73409733984, 73479924487, 73549514320, 73618503489, 73686891999, 73754679858, 73821867072, 73888453650, 73954439601,
  74019824934, 74084609660, 74148793790, 74212377336, 74275360310, 74337742725, 74399524596, 74460705937, 74521286763, 74581267091,
  74640646937, 74699426318, 74757605252, 74815183758, 74872161855, 74928539563, 74984316902, 75039493892, 75094070556, 75148046915,
  75201422992, 75254198810, 75306374392, 75357949763, 75408924947, 75459299969, 75509074855, 75558249630, 75606824321, 75654798953,
  75702173554, 75748948151, 75795122771, 75840697442, 75885672191, 75930047046, 75973822035, 76016997186, 76059572527, 76101548085,
  76142923889, 76183699967, 76223876347, 76263453056, 76302430122, 76340807571, 76378585431, 76415763729, 76452342490, 76488321740,
  76523701505, 76558481809, 76592662677, 76626244132, 76659226197, 76691608894, 76723392245, 76754576270, 76785160988, 76815146418,
  76844532578, 76873319484, 76901507152, 76929095595, 76956084827, 76982474858, 77008265699, 77033457357, 77058049840, 77082043153,
  77105437298, 77128232278, 77150428092, 77172024737, 77193022208, 77213420499, 77233219600, 77252419500, 77271020184, 77289021635,
  77306423834, 77323226758, 77339430381, 77355034675, 77370039608, 77384445144, 77398251244, 77411457866, 77424064963, 77436072484,
  77447480374, 77458288574, 77468497019, 77478105641, 77487114366, 77495523115, 77503331803, 77510540339, 77517148626, 77523156561,
  77528564033, 77533370926, 77537577114, 77541182463, 77544186832, 77546590069, 77548392031, 77549592585, 77550191606, 77550188980,
  77549584605, 77548378386, 77546570237, 77544160080, 77541147844, 77537533466, 77533316890, 77528498068, 77523076959, 77517053528,
  77510427747, 77503199596, 77495369061, 77486936133, 77477900810, 77468263097, 77458023004, 77447180546, 77435735745, 77423688628,
  77411039227, 77397787579, 77383933729, 77369477725, 77354419620, 77338759472, 77322497343, 77305633300, 77288167414, 77270099760,
  77251430417, 77232159467, 77212286997, 77191813096, 77170737858, 77149061379, 77126783759, 77103905101, 77080425511, 77056345098,
  77031663973, 77006382250, 76980500045, 76954017479, 76926934672, 76899251747, 76870968829, 76842086044, 76812603520, 76782521387,
  76751839775, 76720558817, 76688678646, 76656199396, 76623121203, 76589444202, 76555168530, 76520294323, 76484821719, 76448750855,
  76412081869, 76374814898, 76336950079, 76298487549, 76259427444, 76219769900, 76179515051, 76138663032, 76097213976, 76055168015,
  76012525280, 75969285900, 75925450002, 75881017712, 75835989155, 75790364452, 75744143723, 75697327089, 75649914674, 75601906598,
  75553302979, 75504103932, 75454309567, 75403919991, 75352935308, 75301355617, 75249181016, 75196411600, 75143047457, 75089088672,
  75034535325, 74979387490, 74923645236, 74867308627, 74810377722, 74752852573, 74694733227, 74636019725, 74576712102, 74516810386,
  74456314599, 74395224756, 74333540866, 74271262932, 74208390950, 74144924907, 74080864782, 74016210545, 73950962160, 73885119581,
  73818682753, 73751651611, 73684026082, 73615806083, 73546991521, 73477582292, 73407578281, 73336979365, 73265785409, 73193996264,
  73121611772, 73048631762, 72975056050, 72900884439, 72826116718, 72750752664, 72674792039, 72598234591, 72521080052, 72443328140,
  72364978555, 72286030983, 72206485091, 72126340529, 72045596929, 71964253904, 71882311047, 71799767932, 71716624112, 71632879119,
  71548532461, 71463583624, 71378032069, 71291877231, 71205118519, 71117755315, 71029786972, 70941212812, 70852032126, 70762244172,
  70671848173, 70580843315, 70489228746, 70397003571, 70304166853, 70210717607, 70116654799, 70021977342, 69926684091, 69830773838,
  69734245307, 69637097147, 69539327923, 69440936107, 69341920062, 69242278022, 69142011390, 69041121551, 68939609871, 68837478059,
  68734727972, 68631360905, 68527378135, 68422780895, 68317570426, 68211747950, 68105314671, 67998271776, 67890620407, 67782361713,
  67673496827, 67564026861, 67453952911, 67343276028, 67231997218, 67120117521, 67007638014, 66894559647, 66780883324, 66666610040,
  66551740745, 66436276398, 66320218078, 66203566651, 66086322933, 65968487752, 65850061974, 65731046389, 65611441768, 65491248862,
  65370468404, 65249101108, 65127147699, 65004608882, 64881485313, 64757777629, 64633486478, 64508612488, 64383156331, 64257118596,
  64130499757, 64003300333, 63875520822, 63747162249, 63618224615, 63488708390, 63358614024, 63227941945, 63096692562, 62964866263,
  62832463414, 62699484362, 62565929396, 62431798820, 62297092915, 62161811942, 62025956140, 61889525725, 61752520855, 61614941702,
  61476788416, 61338061124, 61198759930, 61058884877, 60918436022, 60777413400, 60635817021, 60493646871, 60350902911, 60207585079,
  60063693287, 59919227381, 59774187223, 59628572649, 59482383469, 59335619467, 59188280399, 59040366509, 58891878438, 58742815763,
  58593178121, 58442965030, 58292175981, 58140810524, 57988868088, 57836348072, 57683250400, 57529574404, 57375319384, 57220484607,
  57065069307, 56909072683, 56752493902, 56595332193, 56437586651, 56279256333, 56120340258, 55960837515, 55800747045, 55640067752,
  55478798608, 55316938433, 55154486342, 54991441182, 54827801640, 54663566358, 54498733932, 54333302912, 54167271919, 54000639402,
  53833403760, 53665563338, 53497116428, 53328061398, 53158396427, 52988119633, 52817229076, 52645722954, 52473599304, 52300855793,
  52127490338, 51953500713, 51778884489, 51603639401, 51427762847, 51251252445, 51074105393, 50896319029, 50717890539, 50538817002,
  50359095421, 50178722675, 49997695512, 49816010588, 49633664441, 49450653484, 49266974013, 49082622157, 48897594042, 48711885495,
  48525492179, 48338409587, 48150633028, 47962157615, 47772978257, 47583089637, 47392486202, 47201162144, 47009111445, 46816327701,
  46622804183, 46428533809, 46233509106, 46037722173, 45841164636, 45643827591, 45445701567, 45246776379, 45047041073, 44846483808,
  44645091697, 44442850618, 44239744931, 44035757126, 43830867295, 43625051484, 43418849604, 43212259923, 43005280701, 42797971777,
  42590360396, 42382352138, 42173945200, 41965133493, 41755919443, 41546301190, 41336276853, 41125844533, 40914997921, 40703739469,
  40492067217, 40279979182, 40067473363, 39854543215, 39641182107, 39427397083, 39213195269, 38998556053, 38783472577, 38567961389,
  38352015596, 38135637738, 37918849505, 37701615121, 37483927442, 37265788959, 37047207101, 36828169662, 36608674212, 36388718282,
  36168299395, 35947415032, 35726067746, 35504254989, 35281969007, 35059207144, 34835971988, 34612260850, 34388081651, 34163421008,
  33938259935, 33712606370, 33486457430, 33259903807, 33032771198, 32805139886, 32577006857, 32348369054, 32119223380, 31889566693,
  31659395808, 31428707496, 31197492578, 30965753638, 30733487305, 30500690158, 30267358727, 30033489488, 29799072676, 29564110859,
  29328600352, 29092537426, 28855918269, 28618732554, 28380982837, 28142665149, 27903775431, 27664309570, 27424263386, 27183632632,
  26942412987, 26700593131, 26458175533, 26215155650, 25971528858, 25727290452, 25482435646, 25237047340, 24991193907, 24744694002,
  24497557232, 24249763313, 24001306738, 23752197288, 23502413869, 23251950681, 23000896834, 22749151129, 22496707378, 22243559298,
  21989700444, 21735124253, 21479824039, 21223810093, 20967058243, 20709561360, 20451312119, 20192321066, 19932562511, 19672028655,
  19410730197, 19148640189, 18885807814, 18622186201, 18357747085, 18092481448, 17826380001, 17559433236, 17291652250, 17023006118,
  16753484546, 16483076980, 16211772524, 15939582475, 15666472803, 15392431636, 15117446769, 14841539926, 14564681938, 14286807404,
  14007956852, 13728103788, 13447211077, 13165304554, 12882324036, 12598304922, 12313172790, 12026948814, 11739604173, 11451118014,
  11161474395, 10870649008, 10578616340, 10285357455, 9990848678, 9695065466, 9397984049, 9099572066, 8799825428, 8498688747,
  8196130133, 7892115962, 7586610428, 7279575259, 6970970590, 6660752773, 6348876280, 6035291659, 5719957338, 5402801314,
  5083761629, 4762771077, 4439755930, 4114635264, 3787320376, 3457712381, 3125705327, 2791167643, 2453957766, 2113912826,
  1770842215, 1424521979, 1074678310, 720975847, 362986962, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 1015 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 885 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118971540 119893800 1000000 tailC_130_1024 885 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 838495030330 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    838495030330 * 922260 ^ 300 ≤ 24 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 24 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 1015, (runPrimalTours 1015 130 1024 300 (gsInitList180 1015)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 1015) (b := 130) (epsP := 1024) (s_sub_b := 885) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118971540) (bp := 119893800) (p := 922260) (q := 1000000)
    (D := 1000000000) (A := 838495030330) (B := 24) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 1015 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 845) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 1015 170 44000 10 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 845) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 1015 170 44000 24 u130 = c170_out := by
  have ha0 : runPrimalTours 1015 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 1015 170 44000 24 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 1015 170 44000 t u130) (show (24 : Nat) = 14 + 10 from rfl)).trans
      ((runPrimalTours_add 1015 170 44000 14 10 u130).trans
        ((congrArg (runPrimalTours 1015 170 44000 10) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 1015 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 844) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 1015 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 1015 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 302685728 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 1015 W14_D_FIN W14_EPS_172 (runCone 1015 w14OuterCone c171_out) = 302685728 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 302685728 D24 (82728774 * 82728774) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 1015 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 1015 1015 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 1015 1015 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 1015, (gsSchedUQ24_180 1015 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 1015 w14OuterStages = (runPrimalTours 1015 171 W14_EPS_172 3 (runPrimalTours 1015 170 W14_EPS_172 24 (runPrimalTours 1015 130 W14_EPS_PRE 300 (gsInitList180 1015)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 1015 w14OuterStages = (runPrimalTours 1015 171 44000 3 (runPrimalTours 1015 170 44000 24 (runPrimalTours 1015 130 1024 300 (gsInitList180 1015)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 1015, (runPrimalTours 1015 170 44000 24 (runPrimalTours 1015 130 1024 300 (gsInitList180 1015))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 24 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 1015 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 1015) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 1015) (le_refl 1015)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 1015) (le_refl 1015)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 302685728 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 1015 W14_D_FIN W14_EPS_172
            (runCone 1015 w14OuterCone (gsSchedUQ24_180 1015 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 1015 W14_D_FIN W14_EPS_172 (runCone 1015 w14OuterCone c171_out) := hmono_n
      _ = 302685728 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((302685728 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((82728774 * 82728774 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
