import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 945` Hermite Multiplier (`gamma = 43673173 / 10000 = 4367.317300`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x3 -> 170x15 -> 171x9` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `281249824` (`gamma_exact = 4367.289860 <= 4367.317300`).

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
def W14_GAMMA_NUM : Nat := 43673173
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 15 W14_EPS_172
  , .primal 171 9 W14_EPS_172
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
[0, 2384438272, 4763824768, 7138159488, 9507442432, 11871673600, 14230852992, 16584980608, 18934056448, 21278080512,
  23617052800, 25950973312, 28279842048, 30603659008, 32922424192, 35236137600, 37544799232, 39848409088, 42146967168, 44440473472,
  46728928000, 49012330752, 51290681728, 53563980928, 55832228352, 58095424000, 60353567872, 62606659968, 64854700288, 67097688832,
  69335625600, 71568510592, 73796343808, 76019125248, 78236854912, 80449532800, 82657158912, 84859733248, 87057255808, 89249726592,
  91437145600, 93619512832, 95796828288, 97969091968, 100136303872, 102298464000, 104455572352, 106607628928, 108754633728, 110896586752,
  113033488000, 115165337472, 117292135168, 119413881088, 121530575232, 123642217600, 125748808192, 127850347008, 129946834048, 132038269312,
  134124652800, 136205984512, 138282264448, 140353492608, 142419668992, 144480793600, 146536866432, 148587887488, 150633856768, 152674774272,
  154710640000, 156741453952, 158767216128, 160787926528, 162803585152, 164814192000, 166819747072, 168820250368, 170815701888, 172806101632,
  174791449600, 176771745792, 178746990208, 180717182848, 182682323712, 184642412800, 186597450112, 188547435648, 190492369408, 192432251392,
  194367081600, 196296860032, 198221586688, 200141261568, 202055884672, 203965456000, 205869975552, 207769443328, 209663859328, 211553223552,
  213437536000, 215316796672, 217191005568, 219060162688, 220924268032, 222783321600, 224637323392, 226486273408, 228330171648, 230169018112,
  232002812800, 233831555712, 235655246848, 237473886208, 239287473792, 241096009600, 242899493632, 244697925888, 246491306368, 248279635072,
  250062912000, 251841137152, 253614310528, 255382432128, 257145501952, 258903520000, 260656486272, 262404400768, 264147263488, 265885074432,
  267617833600, 269345540992, 271068196608, 272785800448, 274498352512, 276205852800, 277908301312, 279605698048, 281298043008, 282985336192,
  284667577600, 286344767232, 288016905088, 289683991168, 291346025472, 293003008000, 294654938752, 296301817728, 297943644928, 299580420352,
  301212144000, 302838815872, 304460435968, 306077004288, 307688520832, 309294985600, 310896398592, 312492759808, 314084069248, 315670326912,
  317251532800, 318827686912, 320398789248, 321964839808, 323525838592, 325081785600, 326632680832, 328178524288, 329719315968, 331255055872,
  332785744000, 334311380352, 335831964928, 337347497728, 338857978752, 340363408000, 341863785472, 343359111168, 344849385088, 346334607232,
  347814777600, 349289896192, 350759963008, 352224978048, 353684941312, 355139852800, 356589712512, 358034520448, 359474276608, 360908980992,
  362338633600, 363763234432, 365182783488, 366597280768, 368006726272, 369411120000, 370810461952, 372204752128, 373593990528, 374978177152,
  376357312000, 377731395072, 379100426368, 380464405888, 381823333632, 383177209600, 384526033792, 385869806208, 387208526848, 388542195712,
  389870812800, 391194378112, 392512891648, 393826353408, 395134763392, 396438121600, 397736428032, 399029682688, 400317885568, 401601036672,
  402879136000, 404152183552, 405420179328, 406683123328, 407941015552, 409193856000, 410441644672, 411684381568, 412922066688, 414154700032,
  415382281600, 416604811392, 417822289408, 419034715648, 420242090112, 421444412800, 422641683712, 423833902848, 425021070208, 426203185792,
  427380249600, 428552261632, 429719221888, 430881130368, 432037987072, 433189792000, 434336545152, 435478246528, 436614896128, 437746493952,
  438873040000, 439994534272, 441110976768, 442222367488, 443328706432, 444429993600, 445526228992, 446617412608, 447703544448, 448784624512,
  449860652800, 450931629312, 451997554048, 453058427008, 454114248192, 455165017600, 456210735232, 457251401088, 458287015168, 459317577472,
  460343088000, 461363546752, 462378953728, 463389308928, 464394612352, 465394864000, 466390063872, 467380211968, 468365308288, 469345352832,
  470320345600, 471290286592, 472255175808, 473215013248, 474169798912, 475119532800, 476064214912, 477003845248, 477938423808, 478867950592,
  479792425600, 480711848832, 481626220288, 482535539968, 483439807872, 484339024000, 485233188352, 486122300928, 487006361728, 487885370752,
  488759328000, 489628233472, 490492087168, 491350889088, 492204639232, 493053337600, 493896984192, 494735579008, 495569122048, 496397613312,
  497221052800, 498039440512, 498852776448, 499661060608, 500464292992, 501262473600, 502055602432, 502843679488, 503626704768, 504404678272,
  505177600000, 505945469952, 506708288128, 507466054528, 508218769152, 508966432000, 509709043072, 510446602368, 511179109888, 511906565632,
  512628969600, 513346321792, 514058622208, 514765870848, 515468067712, 516165212800, 516857306112, 517544347648, 518226337408, 518903275392,
  519575161600, 520241996032, 520903778688, 521560509568, 522212188672, 522858816000, 523500391552, 524136915328, 524768387328, 525394807552,
  526016176000, 526632492672, 527243757568, 527849970688, 528451132032, 529047241600, 529638299392, 530224305408, 530805259648, 531381162112,
  531952012800, 532517811712, 533078558848, 533634254208, 534184897792, 534730489600, 535271029632, 535806517888, 536336954368, 536862339072,
  537382672000, 537897953152, 538408182528, 538913360128, 539413485952, 539908560000, 540398582272, 540883552768, 541363471488, 541838338432,
  542308153600, 542772916992, 543232628608, 543687288448, 544136896512, 544581452800, 545020957312, 545455410048, 545884811008, 546309160192,
  546728457600, 547142703232, 547551897088, 547956039168, 548355129472, 548749168000, 549138154752, 549522089728, 549900972928, 550274804352,
  550643584000, 551007311872, 551365987968, 551719612288, 552068184832, 552411705600, 552750174592, 553083591808, 553411957248, 553735270912,
  554053532800, 554366742912, 554674901248, 554978007808, 555276062592, 555569065600, 555857016832, 556139916288, 556417763968, 556690559872,
  556958304000, 557220996352, 557478636928, 557731225728, 557978762752, 558221248000, 558458681472, 558691063168, 558918393088, 559140671232,
  559357897600, 559570072192, 559777195008, 559979266048, 560176285312, 560368252800, 560555168512, 560737032448, 560913844608, 561085604992,
  561252313600, 561413970432, 561570575488, 561722128768, 561868630272, 562010080000, 562146477952, 562277824128, 562404118528, 562525361152,
  562641552000, 562752691072, 562858778368, 562959813888, 563055797632, 563146729600, 563232609792, 563313438208, 563389214848, 563459939712,
  563525612800, 563586234112, 563641803648, 563692321408, 563737787392, 563778201600, 563813564032, 563843874688, 563869133568, 563889340672,
  563904496000, 563914599552, 563919651328, 563919651328, 563914599552, 563904496000, 563889340672, 563869133568, 563843874688, 563813564032,
  563778201600, 563737787392, 563692321408, 563641803648, 563586234112, 563525612800, 563459939712, 563389214848, 563313438208, 563232609792,
  563146729600, 563055797632, 562959813888, 562858778368, 562752691072, 562641552000, 562525361152, 562404118528, 562277824128, 562146477952,
  562010080000, 561868630272, 561722128768, 561570575488, 561413970432, 561252313600, 561085604992, 560913844608, 560737032448, 560555168512,
  560368252800, 560176285312, 559979266048, 559777195008, 559570072192, 559357897600, 559140671232, 558918393088, 558691063168, 558458681472,
  558221248000, 557978762752, 557731225728, 557478636928, 557220996352, 556958304000, 556690559872, 556417763968, 556139916288, 555857016832,
  555569065600, 555276062592, 554978007808, 554674901248, 554366742912, 554053532800, 553735270912, 553411957248, 553083591808, 552750174592,
  552411705600, 552068184832, 551719612288, 551365987968, 551007311872, 550643584000, 550274804352, 549900972928, 549522089728, 549138154752,
  548749168000, 548355129472, 547956039168, 547551897088, 547142703232, 546728457600, 546309160192, 545884811008, 545455410048, 545020957312,
  544581452800, 544136896512, 543687288448, 543232628608, 542772916992, 542308153600, 541838338432, 541363471488, 540883552768, 540398582272,
  539908560000, 539413485952, 538913360128, 538408182528, 537897953152, 537382672000, 536862339072, 536336954368, 535806517888, 535271029632,
  534730489600, 534184897792, 533634254208, 533078558848, 532517811712, 531952012800, 531381162112, 530805259648, 530224305408, 529638299392,
  529047241600, 528451132032, 527849970688, 527243757568, 526632492672, 526016176000, 525394807552, 524768387328, 524136915328, 523500391552,
  522858816000, 522212188672, 521560509568, 520903778688, 520241996032, 519575161600, 518903275392, 518226337408, 517544347648, 516857306112,
  516165212800, 515468067712, 514765870848, 514058622208, 513346321792, 512628969600, 511906565632, 511179109888, 510446602368, 509709043072,
  508966432000, 508218769152, 507466054528, 506708288128, 505945469952, 505177600000, 504404678272, 503626704768, 502843679488, 502055602432,
  501262473600, 500464292992, 499661060608, 498852776448, 498039440512, 497221052800, 496397613312, 495569122048, 494735579008, 493896984192,
  493053337600, 492204639232, 491350889088, 490492087168, 489628233472, 488759328000, 487885370752, 487006361728, 486122300928, 485233188352,
  484339024000, 483439807872, 482535539968, 481626220288, 480711848832, 479792425600, 478867950592, 477938423808, 477003845248, 476064214912,
  475119532800, 474169798912, 473215013248, 472255175808, 471290286592, 470320345600, 469345352832, 468365308288, 467380211968, 466390063872,
  465394864000, 464394612352, 463389308928, 462378953728, 461363546752, 460343088000, 459317577472, 458287015168, 457251401088, 456210735232,
  455165017600, 454114248192, 453058427008, 451997554048, 450931629312, 449860652800, 448784624512, 447703544448, 446617412608, 445526228992,
  444429993600, 443328706432, 442222367488, 441110976768, 439994534272, 438873040000, 437746493952, 436614896128, 435478246528, 434336545152,
  433189792000, 432037987072, 430881130368, 429719221888, 428552261632, 427380249600, 426203185792, 425021070208, 423833902848, 422641683712,
  421444412800, 420242090112, 419034715648, 417822289408, 416604811392, 415382281600, 414154700032, 412922066688, 411684381568, 410441644672,
  409193856000, 407941015552, 406683123328, 405420179328, 404152183552, 402879136000, 401601036672, 400317885568, 399029682688, 397736428032,
  396438121600, 395134763392, 393826353408, 392512891648, 391194378112, 389870812800, 388542195712, 387208526848, 385869806208, 384526033792,
  383177209600, 381823333632, 380464405888, 379100426368, 377731395072, 376357312000, 374978177152, 373593990528, 372204752128, 370810461952,
  369411120000, 368006726272, 366597280768, 365182783488, 363763234432, 362338633600, 360908980992, 359474276608, 358034520448, 356589712512,
  355139852800, 353684941312, 352224978048, 350759963008, 349289896192, 347814777600, 346334607232, 344849385088, 343359111168, 341863785472,
  340363408000, 338857978752, 337347497728, 335831964928, 334311380352, 332785744000, 331255055872, 329719315968, 328178524288, 326632680832,
  325081785600, 323525838592, 321964839808, 320398789248, 318827686912, 317251532800, 315670326912, 314084069248, 312492759808, 310896398592,
  309294985600, 307688520832, 306077004288, 304460435968, 302838815872, 301212144000, 299580420352, 297943644928, 296301817728, 294654938752,
  293003008000, 291346025472, 289683991168, 288016905088, 286344767232, 284667577600, 282985336192, 281298043008, 279605698048, 277908301312,
  276205852800, 274498352512, 272785800448, 271068196608, 269345540992, 267617833600, 265885074432, 264147263488, 262404400768, 260656486272,
  258903520000, 257145501952, 255382432128, 253614310528, 251841137152, 250062912000, 248279635072, 246491306368, 244697925888, 242899493632,
  241096009600, 239287473792, 237473886208, 235655246848, 233831555712, 232002812800, 230169018112, 228330171648, 226486273408, 224637323392,
  222783321600, 220924268032, 219060162688, 217191005568, 215316796672, 213437536000, 211553223552, 209663859328, 207769443328, 205869975552,
  203965456000, 202055884672, 200141261568, 198221586688, 196296860032, 194367081600, 192432251392, 190492369408, 188547435648, 186597450112,
  184642412800, 182682323712, 180717182848, 178746990208, 176771745792, 174791449600, 172806101632, 170815701888, 168820250368, 166819747072,
  164814192000, 162803585152, 160787926528, 158767216128, 156741453952, 154710640000, 152674774272, 150633856768, 148587887488, 146536866432,
  144480793600, 142419668992, 140353492608, 138282264448, 136205984512, 134124652800, 132038269312, 129946834048, 127850347008, 125748808192,
  123642217600, 121530575232, 119413881088, 117292135168, 115165337472, 113033488000, 110896586752, 108754633728, 106607628928, 104455572352,
  102298464000, 100136303872, 97969091968, 95796828288, 93619512832, 91437145600, 89249726592, 87057255808, 84859733248, 82657158912,
  80449532800, 78236854912, 76019125248, 73796343808, 71568510592, 69335625600, 67097688832, 64854700288, 62606659968, 60353567872,
  58095424000, 55832228352, 53563980928, 51290681728, 49012330752, 46728928000, 44440473472, 42146967168, 39848409088, 37544799232,
  35236137600, 32922424192, 30603659008, 28279842048, 25950973312, 23617052800, 21278080512, 18934056448, 16584980608, 14230852992,
  11871673600, 9507442432, 7138159488, 4763824768, 2384438272, 0]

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
[0, 340210169, 679700832, 1018471990, 1356523643, 1693855791, 2030468434, 2366361572, 2701535205, 3035989333,
  3369723955, 3702739072, 4035034684, 4366610791, 4697467392, 5027604488, 5357022079, 5685720165, 6013698745, 6340957820,
  6667497389, 6993317453, 7318418012, 7642799065, 7966460613, 8289402655, 8611625192, 8933128223, 9253911749, 9573975770,
  9893320285, 10211945295, 10529850799, 10847036798, 11163503291, 11479250279, 11794277761, 12108585738, 12422174209, 12735043175,
  13047192635, 13358622590, 13669333039, 13979323983, 14288595421, 14597147354, 14904979781, 15212092703, 15518486120, 15824160031,
  16129114437, 16433349338, 16736864733, 17039660623, 17341737008, 17643093888, 17943731263, 18243649133, 18542847498, 18841326358,
  19139085713, 19436125563, 19732445908, 20028046748, 20322928083, 20617089914, 20910532240, 21203255061, 21495258378, 21786542190,
  22077106497, 22366951300, 22656076598, 22944482392, 23232168682, 23519135467, 23805382748, 24090910525, 24375718798, 24659807566,
  24943176830, 25225826590, 25507756846, 25788967598, 26069458846, 26349230590, 26628282829, 26906615564, 27184228795, 27461122522,
  27737296745, 28012751464, 28287486679, 28561502390, 28834798597, 29107375300, 29379232498, 29650370192, 29920788382, 30190487068,
  30459466249, 30727725926, 30995266099, 31262086767, 31528187931, 31793569590, 32058231744, 32322174394, 32585397539, 32847901179,
  33109685314, 33370749944, 33631095069, 33890720689, 34149626803, 34407813412, 34665280515, 34922028113, 35178056205, 35433364791,
  35687953872, 35941823447, 36194973516, 36447404078, 36699115134, 36950106684, 37200378727, 37449931264, 37698764294, 37946877817,
  38194271834, 38440946344, 38686901347, 38932136843, 39176652832, 39420449313, 39663526287, 39905883754, 40147521714, 40388440166,
  40628639111, 40868118548, 41106878478, 41344918900, 41582239815, 41818841222, 42054723122, 42289885514, 42524328399, 42758051776,
  42991055646, 43223340008, 43454904863, 43685750211, 43915876052, 44145282386, 44373969213, 44601936533, 44829184347, 45055712654,
  45281521455, 45506610750, 45730980539, 45954630822, 46177561599, 46399772871, 46621264637, 46842036898, 47062089655, 47281422907,
  47500036655, 47717930899, 47935105639, 48151560876, 48367296609, 48582312839, 48796609567, 49010186792, 49223044515, 49435182736,
  49646601455, 49857300673, 50067280390, 50276540606, 50485081321, 50692902536, 50900004250, 51106386464, 51312049179, 51516992394,
  51721216109, 51924720325, 52127505041, 52329570258, 52530915976, 52731542195, 52931448915, 53130636136, 53329103858, 53526852080,
  53723880803, 53920190027, 54115779752, 54310649977, 54504800703, 54698231929, 54890943655, 55082935881, 55274208606, 55464761830,
  55654595553, 55843709775, 56032104495, 56219779713, 56406735429, 56592971642, 56778488352, 56963285558, 57147363260, 57330721458,
  57513360151, 57695279338, 57876479019, 58056959194, 58236719862, 58415761022, 58594082674, 58771684817, 58948567451, 59124730575,
  59300174189, 59474898292, 59648902883, 59822187962, 59994753528, 60166599581, 60337726121, 60508133147, 60677820658, 60846788654,
  61015037134, 61182566098, 61349375546, 61515465477, 61680835891, 61845486788, 62009418167, 62172630028, 62335122371, 62496895195,
  62657948501, 62818282288, 62977896556, 63136791305, 63294966535, 63452422247, 63609158440, 63765175115, 63920472271, 64075049909,
  64228908030, 64382046633, 64534465719, 64686165289, 64837145343, 64987405882, 65136946906, 65285768416, 65433870413, 65581252897,
  65727915870, 65873859332, 66019083284, 66163587728, 66307372664, 66450438094, 66592784019, 66734410440, 66875317358, 67015504774,
  67154972690, 67293721108, 67431750029, 67569059454, 67705649385, 67841519823, 67976670770, 68111102227, 68244814196, 68377806678,
  68510079675, 68641633189, 68772467221, 68902581772, 69031976844, 69160652439, 69288608557, 69415845200, 69542362370, 69668160067,
  69793238292, 69917597046, 70041236330, 70164156145, 70286356491, 70407837369, 70528598779, 70648640720, 70767963193, 70886566197,
  71004449732, 71121613798, 71238058393, 71353783517, 71468789169, 71583075347, 71696642050, 71809489276, 71921617024, 72033025291,
  72143714076, 72253683376, 72362933189, 72471463513, 72579274345, 72686365683, 72792737523, 72898389863, 73003322700, 73107536031,
  73211029853, 73313804162, 73415858956, 73517194231, 73617809984, 73717706212, 73816882911, 73915340078, 74013077710, 74110095804,
  74206394356, 74301973363, 74396832822, 74490972730, 74584393084, 74677093881, 74769075119, 74860336794, 74950878905, 75040701448,
  75129804422, 75218187824, 75305851652, 75392795905, 75479020581, 75564525678, 75649311196, 75733377133, 75816723488, 75899350261,
  75981257452, 76062445061, 76142913087, 76222661531, 76301690394, 76379999677, 76457589380, 76534459506, 76610610056, 76686041032,
  76760752436, 76834744270, 76908016538, 76980569243, 77052402388, 77123515977, 77193910013, 77263584501, 77332539446, 77400774852,
  77468290724, 77535087068, 77601163889, 77666521193, 77731158986, 77795077274, 77858276063, 77920755361, 77982515174, 78043555510,
  78103876375, 78163477777, 78222359724, 78280522224, 78337965284, 78394688912, 78450693116, 78505977904, 78560543285, 78614389266,
  78667515856, 78719923062, 78771610892, 78822579355, 78872828458, 78922358209, 78971168615, 79019259683, 79066631420, 79113283832,
  79159216926, 79204430708, 79248925183, 79292700356, 79335756231, 79378092812, 79419710103, 79460608105, 79500786821, 79540246251,
  79578986395, 79617007252, 79654308820, 79690891096, 79726754075, 79761897752, 79796322119, 79830027168, 79863012889, 79895279269,
  79926826295, 79957653952, 79987762223, 80017151091, 80045820537, 80073770542, 80101001086, 80127512147, 80153303704, 80178375736,
  80202728220, 80226361134, 80249274455, 80271468161, 80292942229, 80313696637, 80333731363, 80353046386, 80371641685, 80389517239,
  80406673028, 80423109033, 80438825235, 80453821616, 80468098160, 80481654850, 80494491671, 80506608610, 80518005653, 80528682788,
  80538640005, 80547877294, 80556394647, 80564192057, 80571269518, 80577627026, 80583264578, 80588182172, 80592379808, 80595857487,
  80598615211, 80600652985, 80601970814, 80602568705, 80602446667, 80601604710, 80600042845, 80597761086, 80594759448, 80591037947,
  80586596600, 80581435426, 80575554446, 80568953682, 80561633157, 80553592896, 80544832924, 80535353269, 80525153958, 80514235022,
  80502596491, 80490238396, 80477160770, 80463363646, 80448847059, 80433611045, 80417655639, 80400980878, 80383586800, 80365473443,
  80346640845, 80327089046, 80306818085, 80285828001, 80264118834, 80241690625, 80218543413, 80194677238, 80170092139, 80144788156,
  80118765328, 80092023693, 80064563289, 80036384154, 80007486323, 79977869831, 79947534713, 79916481002, 79884708729, 79852217924,
  79819008615, 79785080829, 79750434591, 79715069923, 79678986845, 79642185375, 79604665528, 79566427316, 79527470748, 79487795830,
  79447402565, 79406290952, 79364460985, 79321912656, 79278645952, 79234660855, 79189957342, 79144535385, 79098394951, 79051536002,
  79003958492, 78955662371, 78906647581, 78856914057, 78806461727, 78755290511, 78703400320, 78650791058, 78597462618, 78543414884,
  78488647730, 78433161019, 78376954602, 78320028318, 78262381992, 78204015435, 78144928443, 78085120796, 78024592255, 77963342601,
  77901371631, 77838679161, 77775265022, 77711129062, 77646271144, 77580691152, 77514388981, 77447364540, 77379617753, 77311148558,
  77241956906, 77172042762, 77101406104, 77030046922, 76957965218, 76885161005, 76811634309, 76737385165, 76662413621, 76586719733,
  76510303567, 76433165200, 76355304716, 76276722209, 76197417781, 76117391542, 76036643609, 75955174107, 75872983168, 75790070931,
  75706437540, 75622083145, 75537007902, 75451211973, 75364695523, 75277458722, 75189501744, 75100824767, 75011427973, 74921311551,
  74830475704, 74738920635, 74646646548, 74553653649, 74459942144, 74365512239, 74270364141, 74174498054, 74077914188, 73980612751,
  73882593949, 73783857985, 73684405060, 73584235372, 73483349116, 73381746483, 73279427660, 73176392830, 73072642171, 72968175857,
  72862994056, 72757096930, 72650484636, 72543157323, 72435115137, 72326358217, 72216886694, 72106700691, 71995800321, 71884185688,
  71771856888, 71658814006, 71545057116, 71430586280, 71315401550, 71199502967, 71082890558, 70965564337, 70847524304, 70728770448,
  70609302744, 70489121148, 70368225603, 70246616035, 70124292351, 70001254444, 69877502185, 69753035430, 69627854012, 69501957745,
  69375346423, 69248019816, 69119977672, 68991219716, 68861745648, 68731555142, 68600647846, 68469023381, 68336681338, 68203621279,
  68069842737, 67935345211, 67800128168, 67664191038, 67527533215, 67390154054, 67252052870, 67113228937, 66973681484, 66833409693,
  66692412699, 66550689585, 66408239381, 66265061057, 66121153525, 65976515631, 65831146152, 65685043792, 65538207177, 65390634848,
  65242325253, 65093276741, 64943487552, 64792955803, 64641679478, 64489656407, 64336884247, 64183360442, 64029087115, 63874066434,
  63718300447, 63561791041, 63404540148, 63246549664, 63087822168, 62928358879, 62768161622, 62607232187, 62445572327, 62283183755,
  62120068150, 61956227151, 61791662361, 61626375300, 61460367495, 61293640437, 61126195579, 60958034335, 60789158082, 60619568110,
  60449265721, 60278252177, 60106528703, 59934096484, 59760956617, 59587110210, 59412558332, 59237302013, 59061342243, 58884679973,
  58707316113, 58529251534, 58350487013, 58171023339, 57990861260, 57810001484, 57628444677, 57446191463, 57263243099, 57079601358,
  56895266604, 56710239273, 56524519642, 56338107943, 56151004481, 55963209397, 55774722786, 55585545428, 55395677319, 55205118407,
  55013868592, 54821927726, 54629295611, 54435971999, 54241956724, 54047249435, 53851849728, 53655757148, 53458971322, 53261491684,
  53063317613, 52864448573, 52664883827, 52464623021, 52263665443, 52062010170, 51859656217, 51656602534, 51452848007, 51248391615,
  51043232109, 50837368168, 50630798402, 50423521348, 50215535640, 50006839662, 49797431718, 49587310032, 49376473010, 49164918844,
  48952645238, 48739650226, 48525931653, 48311487095, 48096314345, 47880410752, 47663773956, 47446401044, 47228289287, 47009435758,
  46789837390, 46569491019, 46348393317, 46126540787, 45903929813, 45680556624, 45456417292, 45231507734, 45005823652, 44779360748,
  44552114333, 44324079509, 44095251158, 43865623925, 43635192203, 43403950123, 43171891525, 42939009947, 42705298598, 42470750420,
  42235357857, 41999112934, 41762007224, 41524031798, 41285177175, 41045433267, 40804789306, 40563233794, 40320754313, 40077337456,
  39832968673, 39587632068, 39341310154, 39093983490, 38845630232, 38596225469, 38345739504, 38094777891, 37843348552, 37591438108,
  37339027575, 37086124894, 36832727184, 36578925141, 36324544464, 36069665440, 35814285056, 35558400260, 35302007956, 35045105007,
  34787688230, 34529754400, 34271294341, 34012310641, 33752799931, 33492758795, 33232183765, 32971071322, 32709411703, 32447207481,
  32184454975, 31921150459, 31657290124, 31392863649, 31127873593, 30862315992, 30596186791, 30329481881, 30062197086, 29794328164,
  29525870798, 29256813675, 28987159267, 28716903036, 28446040363, 28174566548, 27902476810, 27629854055, 27356766661, 27083033290,
  26808663554, 26533637174, 26257948649, 25981607767, 25704593440, 25426899875, 25148616188, 24869641187, 24589968691, 24309592424,
  24028505948, 23746702708, 23464176027, 23180936202, 22896959070, 22612237510, 22326764206, 22040549713, 21753568350, 21465812328,
  21177292355, 20887981493, 20597928935, 20307087822, 20015429898, 19722946158, 19429627324, 19135463900, 18840466996, 18544605701,
  18247869733, 17950248552, 17651731277, 17352329220, 17052008367, 16750756861, 16448562514, 16145447068, 15841381373, 15536300046,
  15230243635, 14923185668, 14615089030, 14305979580, 13995797158, 13684577188, 13372245275, 13058822619, 12744280430, 12428597884,
  12111759071, 11793739718, 11474514348, 11154064063, 10832365229, 10509393347, 10185124692, 9859526953, 9532596094, 9204276784,
  8874537194, 8543343766, 8210660766, 7876449999, 7540671685, 7203282269, 6864236326, 6523484517, 6180985396, 5836667099,
  5490467828, 5142320554, 4792151755, 4439880742, 4085419090, 3728668237, 3369522623, 3007851153, 2643512862, 2276345648,
  1906159925, 1532733172, 1155793729, 775009818, 389960972, 0]

private def eVec130 : List Nat :=
[0, 4127327, 8250628, 12369861, 16484983, 20595951, 24702723, 28805257, 32903512, 36997444,
  41087012, 45172174, 49252888, 53329114, 57400808, 61467930, 65530438, 69588291, 73641447, 77689867,
  81733507, 85772329, 89806290, 93835350, 97859469, 101878605, 105892719, 109901769, 113905717, 117904521,
  121898141, 125886538, 129869671, 133847502, 137819989, 141787094, 145748777, 149704999, 153655720, 157600901,
  161540504, 165474488, 169402816, 173325448, 177242346, 181153471, 185058784, 188958248, 192851824, 196739474,
  200621160, 204496843, 208366487, 212230052, 216087502, 219938800, 223783906, 227622785, 231455399, 235281711,
  239101683, 242915280, 246722463, 250523198, 254317445, 258105171, 261886337, 265660908, 269428848, 273190120,
  276944689, 280692519, 284433573, 288167818, 291895216, 295615733, 299329333, 303035981, 306735643, 310428283,
  314113866, 317792358, 321463724, 325127929, 328784940, 332434722, 336077241, 339712463, 343340353, 346960879,
  350574007, 354179702, 357777932, 361368663, 364951861, 368527495, 372095531, 375655936, 379208677, 382753721,
  386291037, 389820592, 393342353, 396856288, 400362366, 403860554, 407350821, 410833135, 414307464, 417773777,
  421232043, 424682230, 428124308, 431558245, 434984011, 438401575, 441810906, 445211974, 448604748, 451989199,
  455365296, 458733009, 462092309, 465443166, 468785549, 472119431, 475444780, 478761569, 482069767, 485369347,
  488660278, 491942533, 495216083, 498480900, 501736954, 504984218, 508222663, 511452263, 514672988, 517884811,
  521087705, 524281642, 527466594, 530642536, 533809438, 536967275, 540116020, 543255646, 546386126, 549507435,
  552619545, 555722430, 558816065, 561900424, 564975480, 568041208, 571097583, 574144579, 577182170, 580210333,
  583229041, 586238270, 589237995, 592228192, 595208836, 598179902, 601141367, 604093205, 607035395, 609967910,
  612890729, 615803827, 618707181, 621600767, 624484562, 627358544, 630222689, 633076975, 635921379, 638755878,
  641580451, 644395074, 647199726, 649994385, 652779029, 655553636, 658318184, 661072653, 663817021, 666551267,
  669275369, 671989308, 674693061, 677386609, 680069931, 682743006, 685405815, 688058337, 690700552, 693332441,
  695953984, 698565161, 701165952, 703756340, 706336303, 708905824, 711464884, 714013464, 716551544, 719079108,
  721596136, 724102610, 726598512, 729083824, 731558529, 734022609, 736476046, 738918823, 741350923, 743772328,
  746183022, 748582988, 750972208, 753350668, 755718350, 758075237, 760421314, 762756565, 765080974, 767394525,
  769697202, 771988991, 774269876, 776539841, 778798871, 781046952, 783284070, 785510208, 787725353, 789929491,
  792122607, 794304687, 796475718, 798635685, 800784574, 802922373, 805049068, 807164645, 809269092, 811362395,
  813444542, 815515520, 817575317, 819623920, 821661316, 823687494, 825702442, 827706148, 829698599, 831679785,
  833649694, 835608315, 837555636, 839491647, 841416337, 843329694, 845231709, 847122370, 849001668, 850869592,
  852726132, 854571279, 856405022, 858227352, 860038259, 861837734, 863625767, 865402350, 867167474, 868921130,
  870663309, 872394002, 874113202, 875820899, 877517086, 879201755, 880874898, 882536507, 884186574, 885825093,
  887452056, 889067455, 890671284, 892263535, 893844202, 895413279, 896970759, 898516635, 900050901, 901573552,
  903084580, 904583982, 906071749, 907547878, 909012363, 910465199, 911906379, 913335900, 914753757, 916159944,
  917554458, 918937293, 920308446, 921667912, 923015687, 924351768, 925676150, 926988829, 928289803, 929579068,
  930856621, 932122458, 933376577, 934618974, 935849648, 937068595, 938275813, 939471299, 940655053, 941827070,
  942987351, 944135892, 945272693, 946397751, 947511065, 948612635, 949702459, 950780535, 951846864, 952901445,
  953944276, 954975358, 955994690, 957002272, 957998105, 958982187, 959954520, 960915103, 961863938, 962801025,
  963726364, 964639957, 965541805, 966431908, 967310269, 968176888, 969031767, 969874907, 970706312, 971525982,
  972333919, 973130127, 973914606, 974687361, 975448393, 976197704, 976935299, 977661180, 978375350, 979077812,
  979768570, 980447627, 981114988, 981770655, 982414633, 983046925, 983667536, 984276471, 984873733, 985459328,
  986033259, 986595532, 987146152, 987685123, 988212451, 988728142, 989232200, 989724632, 990205442, 990674637,
  991132223, 991578206, 992012592, 992435387, 992846598, 993246232, 993634294, 994010792, 994375734, 994729125,
  995070973, 995401285, 995720070, 996027334, 996323084, 996607330, 996880078, 997141338, 997391116, 997629421,
  997856262, 998071647, 998275584, 998468083, 998649153, 998818801, 998977038, 999123873, 999259314, 999383372,
  999496055, 999597374, 999687338, 999765958, 999833242, 999889202, 999933847, 999967189, 999989236, 1000000000,
  999999492, 999987721, 999964700, 999930439, 999884950, 999828242, 999760329, 999681221, 999590929, 999489466,
  999376843, 999253073, 999118167, 998972137, 998814996, 998646756, 998467429, 998277029, 998075567, 997863057,
  997639512, 997404945, 997159369, 996902797, 996635243, 996356721, 996067243, 995766825, 995455479, 995133220,
  994800062, 994456019, 994101106, 993735336, 993358726, 992971289, 992573041, 992163995, 991744168, 991313575,
  990872230, 990420150, 989957349, 989483844, 988999651, 988504784, 987999260, 987483096, 986956307, 986418909,
  985870920, 985312355, 984743232, 984163566, 983573376, 982972677, 982361487, 981739823, 981107702, 980465143,
  979812161, 979148775, 978475002, 977790861, 977096369, 976391544, 975676404, 974950967, 974215252, 973469277,
  972713060, 971946620, 971169976, 970383147, 969586150, 968779006, 967961733, 967134350, 966296877, 965449332,
  964591736, 963724107, 962846465, 961958831, 961061222, 960153660, 959236164, 958308755, 957371451, 956424274,
  955467243, 954500379, 953523702, 952537233, 951540992, 950534999, 949519276, 948493843, 947458720, 946413930,
  945359492, 944295427, 943221757, 942138503, 941045686, 939943328, 938831449, 937710071, 936579216, 935438904,
  934289159, 933130000, 931961451, 930783532, 929596266, 928399674, 927193778, 925978601, 924754164, 923520490,
  922277600, 921025517, 919764263, 918493861, 917214331, 915925698, 914627984, 913321210, 912005400, 910680576,
  909346761, 908003979, 906652251, 905291603, 903922056, 902543636, 901156366, 899760271, 898355373, 896941699,
  895519272, 894088116, 892648258, 891199721, 889742531, 888276713, 886802293, 885319295, 883827745, 882327670,
  880819094, 879302044, 877776546, 876242626, 874700309, 873149623, 871590594, 870023247, 868447611, 866863710,
  865271573, 863671226, 862062696, 860446009, 858821193, 857188275, 855547282, 853898242, 852241180, 850576126,
  848903106, 847222147, 845533278, 843836525, 842131916, 840419480, 838699243, 836971233, 835235478, 833492006,
  831740844, 829982021, 828215564, 826441501, 824659859, 822870668, 821073955, 819269748, 817458074, 815638962,
  813812440, 811978535, 810137276, 808288692, 806432808, 804569655, 802699260, 800821650, 798936855, 797044901,
  795145818, 793239632, 791326372, 789406066, 787478742, 785544428, 783603152, 781654942, 779699825, 777737830,
  775768984, 773793315, 771810852, 769821621, 767825651, 765822970, 763813605, 761797583, 759774933, 757745682,
  755709858, 753667489, 751618601, 749563222, 747501380, 745433103, 743358417, 741277349, 739189928, 737096181,
  734996134, 732889815, 730777251, 728658469, 726533496, 724402359, 722265085, 720121701, 717972233, 715816709,
  713655155, 711487599, 709314065, 707134582, 704949175, 702757871, 700560696, 698357678, 696148841, 693934213,
  691713819, 689487685, 687255838, 685018304, 682775108, 680526277, 678271835, 676011810, 673746243, 671475178,
  669198657, 666916721, 664629413, 662336773, 660038844, 657735664, 655427276, 653113718, 650795031, 648471254,
  646142426, 643808586, 641469773, 639126025, 636777380, 634423875, 632065548, 629702436, 627334576, 624962004,
  622584757, 620202871, 617816380, 615425322, 613029730, 610629640, 608225086, 605816102, 603402723, 600984983,
  598562915, 596136552, 593705928, 591271074, 588832025, 586388811, 583941465, 581490019, 579034504, 576574952,
  574111394, 571643860, 569172381, 566696987, 564217709, 561734577, 559247619, 556756866, 554262347, 551764090,
  549262125, 546756479, 544247182, 541734261, 539217744, 536697659, 534174034, 531646895, 529116269, 526582184,
  524044666, 521503741, 518959436, 516411777, 513860789, 511306498, 508748929, 506188108, 503624060, 501056809,
  498486380, 495912798, 493336086, 490756270, 488173372, 485587417, 482998427, 480406428, 477811440, 475213488,
  472612594, 470008782, 467402072, 464792488, 462180052, 459564786, 456946711, 454325849, 451702222, 449075850,
  446446756, 443814959, 441180481, 438543342, 435903562, 433261163, 430616164, 427968585, 425318446, 422665767,
  420010567, 417352866, 414692683, 412030036, 409364946, 406697430, 404027508, 401355197, 398680517, 396003485,
  393324120, 390642440, 387958461, 385272203, 382583682, 379892917, 377199923, 374504719, 371807321, 369107747,
  366406012, 363702134, 360996130, 358288014, 355577804, 352865517, 350151167, 347436817, 344722467, 342008117,
  339293767, 336579417, 333865067, 331150717, 328436367, 325722017, 323007667, 320293317, 317578967, 314864617,
  312150267, 309435917, 306721567, 304007217, 301292867, 298578517, 295864167, 293149817, 290435467, 287721117,
  285006767, 282292417, 279578067, 276863717, 274149367, 271435017, 268720667, 266006317, 263291967, 260577617,
  257863267, 255148917, 252434567, 249720217, 247005867, 244291517, 241577167, 238862817, 236148467, 233434117,
  230719767, 228005417, 225291067, 222576717, 219862367, 217148017, 214433667, 211719317, 209004967, 206290617,
  203576267, 200861917, 198147567, 195433217, 192718867, 190004517, 187290167, 184575817, 181861467, 179147117,
  176432767, 173718417, 171004067, 168289717, 165575367, 162861017, 160146667, 157432317, 154717967, 152003617,
  149289267, 146574917, 143860567, 141146217, 138431867, 135717517, 133003167, 130288817, 127574467, 124860117,
  122145767, 119431417, 116717067, 114002717, 111288367, 108574017, 105859667, 103145317, 100430967, 97716617,
  95002267, 92287917, 89573567, 86859217, 84144867, 81430517, 78716167, 76001817, 73287467, 70573117,
  67858767, 65144417, 62430067, 59715717, 57001367, 54287017, 51572667, 48858317, 46143967, 43429616,
  40715265, 38000914, 35286563, 32572212, 29857861, 27143510, 24429159, 21714808, 19000457, 16286106,
  13571755, 10857404, 8143053, 5428702, 2714351, 0]

private def u130 : List Nat :=
[0, 340210170, 679700833, 1018471991, 1356523644, 1693855792, 2030468435, 2366361573, 2701535206, 3035989334,
  3369723956, 3702739073, 4035034685, 4366610792, 4697467393, 5027604489, 5357022080, 5685720166, 6013698746, 6340957821,
  6667497390, 6993317454, 7318418013, 7642799066, 7966460614, 8289402656, 8611625193, 8933128224, 9253911750, 9573975771,
  9893320286, 10211945296, 10529850800, 10847036799, 11163503292, 11479250280, 11794277762, 12108585739, 12422174210, 12735043176,
  13047192636, 13358622591, 13669333040, 13979323984, 14288595422, 14597147355, 14904979782, 15212092704, 15518486121, 15824160032,
  16129114438, 16433349339, 16736864734, 17039660624, 17341737009, 17643093889, 17943731264, 18243649134, 18542847499, 18841326359,
  19139085714, 19436125564, 19732445909, 20028046749, 20322928084, 20617089915, 20910532241, 21203255062, 21495258379, 21786542191,
  22077106498, 22366951301, 22656076599, 22944482393, 23232168683, 23519135468, 23805382749, 24090910526, 24375718799, 24659807567,
  24943176831, 25225826591, 25507756847, 25788967599, 26069458847, 26349230591, 26628282830, 26906615565, 27184228796, 27461122523,
  27737296746, 28012751465, 28287486680, 28561502391, 28834798598, 29107375301, 29379232499, 29650370193, 29920788383, 30190487069,
  30459466250, 30727725927, 30995266100, 31262086768, 31528187932, 31793569591, 32058231745, 32322174395, 32585397540, 32847901180,
  33109685315, 33370749945, 33631095070, 33890720690, 34149626804, 34407813413, 34665280516, 34922028114, 35178056206, 35433364792,
  35687953873, 35941823448, 36194973517, 36447404079, 36699115135, 36950106685, 37200378728, 37449931265, 37698764295, 37946877818,
  38194271835, 38440946345, 38686901348, 38932136844, 39176652833, 39420449314, 39663526288, 39905883755, 40147521715, 40388440167,
  40628639112, 40868118549, 41106878479, 41344918901, 41582239816, 41818841223, 42054723123, 42289885515, 42524328400, 42758051777,
  42991055647, 43223340009, 43454904864, 43685750212, 43915876053, 44145282387, 44373969214, 44601936534, 44829184348, 45055712655,
  45281521456, 45506610751, 45730980540, 45954630823, 46177561600, 46399772872, 46621264638, 46842036899, 47062089656, 47281422908,
  47500036656, 47717930900, 47935105640, 48151560877, 48367296610, 48582312840, 48796609568, 49010186793, 49223044516, 49435182737,
  49646601456, 49857300674, 50067280391, 50276540607, 50485081322, 50692902537, 50900004251, 51106386465, 51312049180, 51516992395,
  51721216110, 51924720326, 52127505042, 52329570259, 52530915977, 52731542196, 52931448916, 53130636137, 53329103859, 53526852081,
  53723880804, 53920190028, 54115779753, 54310649978, 54504800704, 54698231930, 54890943656, 55082935882, 55274208607, 55464761831,
  55654595554, 55843709776, 56032104496, 56219779714, 56406735430, 56592971643, 56778488353, 56963285559, 57147363261, 57330721459,
  57513360152, 57695279339, 57876479020, 58056959195, 58236719863, 58415761023, 58594082675, 58771684818, 58948567452, 59124730576,
  59300174190, 59474898293, 59648902884, 59822187963, 59994753529, 60166599582, 60337726122, 60508133148, 60677820659, 60846788655,
  61015037135, 61182566099, 61349375547, 61515465478, 61680835892, 61845486789, 62009418168, 62172630029, 62335122372, 62496895196,
  62657948502, 62818282289, 62977896557, 63136791306, 63294966536, 63452422248, 63609158441, 63765175116, 63920472272, 64075049910,
  64228908031, 64382046634, 64534465720, 64686165290, 64837145344, 64987405883, 65136946907, 65285768417, 65433870414, 65581252898,
  65727915871, 65873859333, 66019083285, 66163587729, 66307372665, 66450438095, 66592784020, 66734410441, 66875317359, 67015504775,
  67154972691, 67293721109, 67431750030, 67569059455, 67705649386, 67841519824, 67976670771, 68111102228, 68244814197, 68377806679,
  68510079676, 68641633190, 68772467222, 68902581773, 69031976845, 69160652440, 69288608558, 69415845201, 69542362371, 69668160068,
  69793238293, 69917597047, 70041236331, 70164156146, 70286356492, 70407837370, 70528598780, 70648640721, 70767963194, 70886566198,
  71004449733, 71121613799, 71238058394, 71353783518, 71468789170, 71583075348, 71696642051, 71809489277, 71921617025, 72033025292,
  72143714077, 72253683377, 72362933190, 72471463514, 72579274346, 72686365684, 72792737524, 72898389864, 73003322701, 73107536032,
  73211029854, 73313804163, 73415858957, 73517194232, 73617809985, 73717706213, 73816882912, 73915340079, 74013077711, 74110095805,
  74206394357, 74301973364, 74396832823, 74490972731, 74584393085, 74677093882, 74769075120, 74860336795, 74950878906, 75040701449,
  75129804423, 75218187825, 75305851653, 75392795906, 75479020582, 75564525679, 75649311197, 75733377134, 75816723489, 75899350262,
  75981257453, 76062445062, 76142913088, 76222661532, 76301690395, 76379999678, 76457589381, 76534459507, 76610610057, 76686041033,
  76760752437, 76834744271, 76908016539, 76980569244, 77052402389, 77123515978, 77193910014, 77263584502, 77332539447, 77400774853,
  77468290725, 77535087069, 77601163890, 77666521194, 77731158987, 77795077275, 77858276064, 77920755362, 77982515175, 78043555511,
  78103876376, 78163477778, 78222359725, 78280522225, 78337965285, 78394688913, 78450693117, 78505977905, 78560543286, 78614389267,
  78667515857, 78719923063, 78771610893, 78822579356, 78872828459, 78922358210, 78971168616, 79019259684, 79066631421, 79113283833,
  79159216927, 79204430709, 79248925184, 79292700357, 79335756232, 79378092813, 79419710104, 79460608106, 79500786822, 79540246252,
  79578986396, 79617007253, 79654308821, 79690891097, 79726754076, 79761897753, 79796322120, 79830027169, 79863012890, 79895279270,
  79926826296, 79957653953, 79987762224, 80017151092, 80045820538, 80073770543, 80101001087, 80127512148, 80153303705, 80178375737,
  80202728221, 80226361135, 80249274456, 80271468162, 80292942230, 80313696638, 80333731364, 80353046387, 80371641686, 80389517240,
  80406673029, 80423109034, 80438825236, 80453821617, 80468098161, 80481654851, 80494491672, 80506608611, 80518005654, 80528682789,
  80538640006, 80547877295, 80556394648, 80564192058, 80571269519, 80577627027, 80583264579, 80588182173, 80592379809, 80595857488,
  80598615212, 80600652986, 80601970815, 80602568706, 80602446668, 80601604711, 80600042846, 80597761087, 80594759449, 80591037948,
  80586596601, 80581435427, 80575554447, 80568953683, 80561633158, 80553592897, 80544832925, 80535353270, 80525153959, 80514235023,
  80502596492, 80490238397, 80477160771, 80463363647, 80448847060, 80433611046, 80417655640, 80400980879, 80383586801, 80365473444,
  80346640846, 80327089047, 80306818086, 80285828002, 80264118835, 80241690626, 80218543414, 80194677239, 80170092140, 80144788157,
  80118765329, 80092023694, 80064563290, 80036384155, 80007486324, 79977869832, 79947534714, 79916481003, 79884708730, 79852217925,
  79819008616, 79785080830, 79750434592, 79715069924, 79678986846, 79642185376, 79604665529, 79566427317, 79527470749, 79487795831,
  79447402566, 79406290953, 79364460986, 79321912657, 79278645953, 79234660856, 79189957343, 79144535386, 79098394952, 79051536003,
  79003958493, 78955662372, 78906647582, 78856914058, 78806461728, 78755290512, 78703400321, 78650791059, 78597462619, 78543414885,
  78488647731, 78433161020, 78376954603, 78320028319, 78262381993, 78204015436, 78144928444, 78085120797, 78024592256, 77963342602,
  77901371632, 77838679162, 77775265023, 77711129063, 77646271145, 77580691153, 77514388982, 77447364541, 77379617754, 77311148559,
  77241956907, 77172042763, 77101406105, 77030046923, 76957965219, 76885161006, 76811634310, 76737385166, 76662413622, 76586719734,
  76510303568, 76433165201, 76355304717, 76276722210, 76197417782, 76117391543, 76036643610, 75955174108, 75872983169, 75790070932,
  75706437541, 75622083146, 75537007903, 75451211974, 75364695524, 75277458723, 75189501745, 75100824768, 75011427974, 74921311552,
  74830475705, 74738920636, 74646646549, 74553653650, 74459942145, 74365512240, 74270364142, 74174498055, 74077914189, 73980612752,
  73882593950, 73783857986, 73684405061, 73584235373, 73483349117, 73381746484, 73279427661, 73176392831, 73072642172, 72968175858,
  72862994057, 72757096931, 72650484637, 72543157324, 72435115138, 72326358218, 72216886695, 72106700692, 71995800322, 71884185689,
  71771856889, 71658814007, 71545057117, 71430586281, 71315401551, 71199502968, 71082890559, 70965564338, 70847524305, 70728770449,
  70609302745, 70489121149, 70368225604, 70246616036, 70124292352, 70001254445, 69877502186, 69753035431, 69627854013, 69501957746,
  69375346424, 69248019817, 69119977673, 68991219717, 68861745649, 68731555143, 68600647847, 68469023382, 68336681339, 68203621280,
  68069842738, 67935345212, 67800128169, 67664191039, 67527533216, 67390154055, 67252052871, 67113228938, 66973681485, 66833409694,
  66692412700, 66550689586, 66408239382, 66265061058, 66121153526, 65976515632, 65831146153, 65685043793, 65538207178, 65390634849,
  65242325254, 65093276742, 64943487553, 64792955804, 64641679479, 64489656408, 64336884248, 64183360443, 64029087116, 63874066435,
  63718300448, 63561791042, 63404540149, 63246549665, 63087822169, 62928358880, 62768161623, 62607232188, 62445572328, 62283183756,
  62120068151, 61956227152, 61791662362, 61626375301, 61460367496, 61293640438, 61126195580, 60958034336, 60789158083, 60619568111,
  60449265722, 60278252178, 60106528704, 59934096485, 59760956618, 59587110211, 59412558333, 59237302014, 59061342244, 58884679974,
  58707316114, 58529251535, 58350487014, 58171023340, 57990861261, 57810001485, 57628444678, 57446191464, 57263243100, 57079601359,
  56895266605, 56710239274, 56524519643, 56338107944, 56151004482, 55963209398, 55774722787, 55585545429, 55395677320, 55205118408,
  55013868593, 54821927727, 54629295612, 54435972000, 54241956725, 54047249436, 53851849729, 53655757149, 53458971323, 53261491685,
  53063317614, 52864448574, 52664883828, 52464623022, 52263665444, 52062010171, 51859656218, 51656602535, 51452848008, 51248391616,
  51043232110, 50837368169, 50630798403, 50423521349, 50215535641, 50006839663, 49797431719, 49587310033, 49376473011, 49164918845,
  48952645239, 48739650227, 48525931654, 48311487096, 48096314346, 47880410753, 47663773957, 47446401045, 47228289288, 47009435759,
  46789837391, 46569491020, 46348393318, 46126540788, 45903929814, 45680556625, 45456417293, 45231507735, 45005823653, 44779360749,
  44552114334, 44324079510, 44095251159, 43865623926, 43635192204, 43403950124, 43171891526, 42939009948, 42705298599, 42470750421,
  42235357858, 41999112935, 41762007225, 41524031799, 41285177176, 41045433268, 40804789307, 40563233795, 40320754314, 40077337457,
  39832968674, 39587632069, 39341310155, 39093983491, 38845630233, 38596225470, 38345739505, 38094777892, 37843348553, 37591438109,
  37339027576, 37086124895, 36832727185, 36578925142, 36324544465, 36069665441, 35814285057, 35558400261, 35302007957, 35045105008,
  34787688231, 34529754401, 34271294342, 34012310642, 33752799932, 33492758796, 33232183766, 32971071323, 32709411704, 32447207482,
  32184454976, 31921150460, 31657290125, 31392863650, 31127873594, 30862315993, 30596186792, 30329481882, 30062197087, 29794328165,
  29525870799, 29256813676, 28987159268, 28716903037, 28446040364, 28174566549, 27902476811, 27629854056, 27356766662, 27083033291,
  26808663555, 26533637175, 26257948650, 25981607768, 25704593441, 25426899876, 25148616189, 24869641188, 24589968692, 24309592425,
  24028505949, 23746702709, 23464176028, 23180936203, 22896959071, 22612237511, 22326764207, 22040549714, 21753568351, 21465812329,
  21177292356, 20887981494, 20597928936, 20307087823, 20015429899, 19722946159, 19429627325, 19135463901, 18840466997, 18544605702,
  18247869734, 17950248553, 17651731278, 17352329221, 17052008368, 16750756862, 16448562515, 16145447069, 15841381374, 15536300047,
  15230243636, 14923185669, 14615089031, 14305979581, 13995797159, 13684577189, 13372245276, 13058822620, 12744280431, 12428597885,
  12111759072, 11793739719, 11474514349, 11154064064, 10832365230, 10509393348, 10185124693, 9859526954, 9532596095, 9204276785,
  8874537195, 8543343767, 8210660767, 7876450000, 7540671686, 7203282270, 6864236327, 6523484518, 6180985397, 5836667100,
  5490467829, 5142320555, 4792151756, 4439880743, 4085419091, 3728668238, 3369522624, 3007851154, 2643512863, 2276345649,
  1906159926, 1532733173, 1155793730, 775009819, 389960973, 0]

private def c169_out : List Nat :=
[0, 318660952, 636685968, 954074767, 1270827066, 1586942586, 1902421046, 2217262166, 2531465668, 2845031274,
  3157958707, 3470247690, 3781897947, 4092909203, 4403281183, 4713013614, 5022106222, 5330558735, 5638370881, 5945542389,
  6252072989, 6557962411, 6863210386, 7167816646, 7471780924, 7775102952, 8077782464, 8379819195, 8681212880, 8981963255,
  9282070056, 9581533021, 9880351887, 10178526394, 10476056280, 10772941286, 11069181153, 11364775621, 11659724434, 11954027333,
  12247684063, 12540694367, 12833057991, 13124774680, 13415844180, 13706266239, 13996040604, 14285167023, 14573645245, 14861475020,
  15148656099, 15435188232, 15721071171, 16006304669, 16290888479, 16574822355, 16858106051, 17140739322, 17422721924, 17704053614,
  17984734149, 18264763287, 18544140786, 18822866406, 19100939906, 19378361047, 19655129590, 19931245298, 20206707932, 20481517256,
  20755673034, 21029175030, 21302023010, 21574216739, 21845755984, 22116640512, 22386870091, 22656444490, 22925363477, 23193626822,
  23461234296, 23728185670, 23994480716, 24260119206, 24525100913, 24789425611, 25053093074, 25316103077, 25578455395, 25840149805,
  26101186084, 26361564009, 26621283359, 26880343912, 27138745448, 27396487746, 27653570588, 27909993755, 28165757029, 28420860192,
  28675303028, 28929085320, 29182206853, 29434667413, 29686466785, 29937604755, 30188081111, 30437895640, 30687048130, 30935538371,
  31183366152, 31430531263, 31677033495, 31922872639, 32168048488, 32412560834, 32656409471, 32899594192, 33142114792, 33383971066,
  33625162811, 33865689822, 34105551897, 34344748833, 34583280429, 34821146484, 35058346797, 35294881169, 35530749400, 35765951292,
  36000486647, 36234355268, 36467556958, 36700091522, 36931958763, 37163158487, 37393690500, 37623554609, 37852750620, 38081278341,
  38309137581, 38536328149, 38762849854, 38988702506, 39213885917, 39438399897, 39662244259, 39885418816, 40107923381, 40329757767,
  40550921790, 40771415265, 40991238007, 41210389833, 41428870560, 41646680005, 41863817987, 42080284325, 42296078838, 42511201346,
  42725651670, 42939429631, 43152535051, 43364967752, 43576727557, 43787814291, 43998227777, 44207967840, 44417034306, 44625427000,
  44833145749, 45040190381, 45246560723, 45452256603, 45657277850, 45861624293, 46065295762, 46268292088, 46470613102, 46672258635,
  46873228520, 47073522589, 47273140675, 47472082612, 47670348233, 47867937374, 48064849869, 48261085554, 48456644266, 48651525840,
  48845730114, 49039256925, 49232106111, 49424277510, 49615770962, 49806586305, 49996723380, 50186182026, 50374962084, 50563063396,
  50750485803, 50937229147, 51123293270, 51308678015, 51493383226, 51677408747, 51860754422, 52043420096, 52225405614, 52406710821,
  52587335564, 52767279690, 52946543045, 53125125477, 53303026835, 53480246966, 53656785720, 53832642946, 54007818495, 54182312217,
  54356123962, 54529253583, 54701700931, 54873465859, 55044548220, 55214947867, 55384664655, 55553698438, 55722049071, 55889716410,
  56056700311, 56223000630, 56388617225, 56553549954, 56717798675, 56881363247, 57044243530, 57206439383, 57367950668, 57528777245,
  57688918976, 57848375724, 58007147351, 58165233721, 58322634698, 58479350146, 58635379931, 58790723919, 58945381975, 59099353967,
  59252639763, 59405239231, 59557152239, 59708378657, 59858918355, 60008771204, 60157937074, 60306415838, 60454207368, 60601311536,
  60747728217, 60893457284, 61038498612, 61182852076, 61326517553, 61469494918, 61611784049, 61753384823, 61894297119, 62034520815,
  62174055790, 62312901925, 62451059099, 62588527194, 62725306091, 62861395672, 62996795819, 63131506415, 63265527344, 63398858490,
  63531499737, 63663450970, 63794712074, 63925282936, 64055163441, 64184353476, 64312852928, 64440661684, 64567779632, 64694206660,
  64819942657, 64944987511, 65069341111, 65193003347, 65315974108, 65438253284, 65559840764, 65680736439, 65800940199, 65920451935,
  66039271537, 66157398896, 66274833902, 66391576446, 66507626418, 66622983709, 66737648209, 66851619809, 66964898398, 67077483866,
  67189376102, 67300574995, 67411080434, 67520892307, 67630010502, 67738434907, 67846165409, 67953201896, 68059544254, 68165192371,
  68270146135, 68374405432, 68477970150, 68580840177, 68683015401, 68784495710, 68885280993, 68985371138, 69084766035, 69183465573,
  69281469643, 69378778136, 69475390943, 69571307955, 69666529066, 69761054168, 69854883155, 69948015922, 70040452365, 70132192379,
  70223235861, 70313582709, 70403232821, 70492186097, 70580442437, 70668001743, 70754863916, 70841028859, 70926496476, 71011266673,
  71095339355, 71178714429, 71261391802, 71343371384, 71424653084, 71505236814, 71585122485, 71664310010, 71742799304, 71820590282,
  71897682860, 71974076955, 72049772485, 72124769370, 72199067531, 72272666888, 72345567365, 72417768884, 72489271370, 72560074749,
  72630178947, 72699583891, 72768289510, 72836295732, 72903602488, 72970209708, 73036117325, 73101325270, 73165833477, 73229641880,
  73292750414, 73355159015, 73416867618, 73477876161, 73538184580, 73597792814, 73656700802, 73714908482, 73772415794, 73829222677,
  73885329072, 73940734919, 73995440159, 74049444733, 74102748582, 74155351647, 74207253870, 74258455192, 74308955554, 74358754897,
  74407853162, 74456250290, 74503946221, 74550940894, 74597234250, 74642826227, 74687716763, 74731905796, 74775393263, 74818179099,
  74860263239, 74901645618, 74942326167, 74982304819, 75021581503, 75060156148, 75098028680, 75135199025, 75171667107, 75207432846,
  75242496163, 75276856974, 75310515193, 75343470733, 75375723504, 75407273411, 75438120359, 75468264247, 75497704972, 75526442427,
  75554476501, 75581807079, 75608434042, 75634357265, 75659576619, 75684091969, 75707903175, 75731010090, 75753412562, 75775110429,
  75796103524, 75816391671, 75835974706, 75854852481, 75873024863, 75890491733, 75907252982, 75923308515, 75938658247, 75953302105,
  75967240029, 75980471967, 75992997881, 76004817741, 76015931530, 76026339240, 76036040873, 76045036442, 76053325968, 76060909483,
  76067787028, 76073958653, 76079424417, 76084184387, 76088238640, 76091587261, 76094230344, 76096167992, 76097400314, 76097927429,
  76097749461, 76096866543, 76095278815, 76092986424, 76089989523, 76086288272, 76081882837, 76076773392, 76070960115, 76064443191,
  76057222811, 76049299171, 76040672473, 76031342925, 76021310740, 76010576134, 75999139330, 75987000557, 75974160046, 75960618033,
  75946374758, 75931430464, 75915785400, 75899439817, 75882393970, 75864648118, 75846202522, 75827057446, 75807213158, 75786669928,
  75765428029, 75743487736, 75720849326, 75697513079, 75673479276, 75648748200, 75623320135, 75597195367, 75570374184, 75542856873,
  75514643724, 75485735026, 75456131070, 75425832147, 75394838548, 75363150565, 75330768488, 75297692608, 75263923216, 75229460602,
  75194305054, 75158456865, 75121916330, 75084683743, 75046759396, 75008143580, 74968836582, 74928838688, 74888150181, 74846771341,
  74804702449, 74761943781, 74718495610, 74674358206, 74629531834, 74584016756, 74537813229, 74490921506, 74443341836, 74395074462,
  74346119623, 74296477553, 74246148479, 74195132624, 74143430205, 74091041433, 74037966514, 73984205648, 73929759028, 73874626841,
  73818809265, 73762306472, 73705118624, 73647245878, 73588688380, 73529446269, 73469519673, 73408908713, 73347613500, 73285634135,
  73222970709, 73159623303, 73095591988, 73030876822, 72965477853, 72899395116, 72832628635, 72765178420, 72697044469, 72628226767,
  72558725284, 72488539976, 72417670784, 72346117635, 72273880438, 72200959088, 72127353462, 72053063418, 71978088799, 71902429426,
  71826085103, 71749055612, 71671340716, 71592940156, 71513853649, 71434080890, 71353621549, 71272475270, 71190641671, 71108120341,
  71024910840, 70941012699, 70856425416, 70771148455, 70685181245, 70598523178, 70511173606, 70423131840, 70334397145, 70244968740,
  70154845793, 70064027417, 69972512667, 69880300534, 69787389940, 69693779729, 69599468661, 69504455400, 69408738499, 69312316379,
  69215190908, 69117364297, 69018838905, 68919616519, 68819698903, 68719087777, 68617784863, 68515791863, 68413110457, 68309742305,
  68205689019, 68100952216, 67995533492, 67889434422, 67782656559, 67675201409, 67567070430, 67458265112, 67348786979, 67238637424,
  67127817792, 67016329516, 66904173981, 66791352579, 66677866822, 66563718001, 66448907357, 66333436139, 66217305632, 66100517041,
  65983071550, 65864970322, 65746214497, 65626805194, 65506743541, 65386030643, 65264667554, 65142655306, 65019994939, 64896687471,
  64772733962, 64648135386, 64522892599, 64397006498, 64270477959, 64143308389, 64015498155, 63887048096, 63757959030, 63628231752,
  63497867032, 63366865619, 63235228237, 63102955588, 62970048315, 62836507073, 62702332492, 62567525178, 62432085714, 62296014659,
  62159312509, 62021979774, 61884016939, 61745424463, 61606202780, 61466352262, 61325873292, 61184766227, 61043031400, 60900669116,
  60757679654, 60614063266, 60469820177, 60324950543, 60179454536, 60033332297, 59886583941, 59739209554, 59591209193, 59442583405,
  59293333139, 59143458264, 58992958708, 58841834279, 58690084753, 58537709966, 58384709630, 58231083424, 58076831556, 57921953634,
  57766449233, 57610317892, 57453559114, 57296172368, 57138157086, 56979512763, 56820238755, 56660334380, 56499798916, 56338631707,
  56176831951, 56014398802, 55851331485, 55687629068, 55523290916, 55358316121, 55192703613, 55026452274, 54859560939, 54692028393,
  54523853494, 54355034924, 54185571312, 54015461231, 53844703200, 53673295813, 53501237470, 53328526511, 53155161214, 52981139996,
  52806461109, 52631122430, 52455122088, 52278458066, 52101128139, 51923130249, 51744461993, 51565121192, 51385105240, 51204411671,
  51023037864, 50840981089, 50658238539, 50474807279, 50290684240, 50105866260, 49920350055, 49734132215, 49547209211, 49359577342,
  49171232905, 48982171891, 48792390127, 48601883265, 48410646770, 48218675909, 48025965740, 47832511093, 47638306558, 47443346465,
  47247624932, 47051135684, 46853872119, 46655827275, 46456993795, 46257363886, 46056929278, 45855681163, 45653610160, 45450706164,
  45246958291, 45042354760, 44836882730, 44630528112, 44423275279, 44215106714, 44006002471, 43795938512, 43585485012, 43374701810,
  43163616152, 42952133617, 42740252402, 42527966418, 42315278090, 42102185559, 41888686945, 41674780347, 41460459458, 41245726729,
  41030580199, 40815017887, 40599037791, 40382633365, 40165797980, 39948538678, 39730862586, 39512749093, 39294191340, 39075205874,
  38855785804, 38635933669, 38415671159, 38194962497, 37973800540, 37752187780, 37530131644, 37307619927, 37084650200, 36861219993,
  36637326829, 36412968188, 36188146625, 35962859590, 35737099331, 35510863191, 35284153757, 35056968342, 34829314865, 34601179945,
  34372544594, 34143416752, 33913793534, 33683765634, 33453158748, 33222053159, 32990445853, 32758333773, 32525713821, 32292582856,
  32058937694, 31824775104, 31590085909, 31354872692, 31119132082, 30882860658, 30646054950, 30408711434, 30170820345, 29932384251,
  29693399467, 29453862264, 29213768829, 28973108837, 28731884843, 28490092878, 28247728883, 28004788745, 27761268284, 27517163252,
  27272469329, 27027175196, 26781283321, 26534789161, 26287688092, 26039975409, 25791646325, 25542783742, 25293456031, 25043481849,
  24792870802, 24541602606, 24289671754, 24037088027, 23783830331, 23529892866, 23275364742, 23020144759, 22764226730, 22507604372,
  22250271240, 21992220771, 21733446280, 21473958056, 21213731929, 20952760769, 20691037251, 20428571920, 20165339088, 19901330955,
  19636558220, 19370993935, 19104687282, 18837591392, 18569677998, 18300938084, 18031362360, 17760941317, 17489686053, 17217565644,
  16944569795, 16670687951, 16395909218, 16120244892, 15843660943, 15566145499, 15287686355, 15008305234, 14727972969, 14446624157,
  14164299328, 13880971987, 13596604998, 13311224198, 13024769403, 12737276012, 12448669603, 12158971350, 11868152432, 11576191996,
  11283074100, 10988774436, 10693267490, 10396534328, 10098551274, 9799293785, 9498738090, 9196851830, 8893630915, 8589019957,
  8282987066, 7975498618, 7666518807, 7356009361, 7043930415, 6730238321, 6414887550, 6097828652, 5779020054, 5458389752,
  5135875790, 4811410960, 4484921536, 4156326592, 3825537427, 3492455155, 3156973824, 2818961862, 2478277708, 2134758491,
  1788213603, 1438419090, 1085101143, 727924402, 366461239, 0]

private def c170_m0 : List Nat :=
[0, 286798461, 572994789, 858588942, 1143580878, 1427970554, 1711757929, 1994942962, 2277525610, 2559505832,
  2840883587, 3121658833, 3401831530, 3681401636, 3960369110, 4238733912, 4516496001, 4793655336, 5070211877, 5346165584,
  5621516417, 5896264335, 6170409299, 6443951269, 6716890206, 6989226070, 7260958821, 7532088421, 7802614830, 8072538009,
  8341857920, 8610574524, 8878687783, 9146197658, 9413104111, 9679407103, 9945106597, 10210202556, 10474694941, 10738583715,
  11001868841, 11264550281, 11526627999, 11788101957, 12048972119, 12309238448, 12568900908, 12827959463, 13086414076, 13344264712,
  13601511334, 13858153907, 14114192396, 14369626765, 14624456979, 14878683003, 15132304802, 15385322342, 15637735588, 15889544505,
  16140749060, 16391349218, 16641344945, 16890736208, 17139522973, 17387705207, 17635282876, 17882255947, 18128624388, 18374388165,
  18619547246, 18864101599, 19108051191, 19351395990, 19594135964, 19836271082, 20077801311, 20318726620, 20559046978, 20798762353,
  21037872715, 21276378032, 21514278274, 21751573410, 21988263409, 22224348241, 22459827876, 22694702284, 22928971435, 23162635299,
  23395693846, 23628147047, 23859994872, 24091237292, 24321874278, 24551905801, 24781331831, 25010152340, 25238367299, 25465976679,
  25692980451, 25919378588, 26145171060, 26370357839, 26594938897, 26818914206, 27042283737, 27265047463, 27487205355, 27708757386,
  27929703527, 28150043751, 28369778030, 28588906336, 28807428641, 29025344918, 29242655139, 29459359277, 29675457304, 29890949193,
  30105834917, 30320114448, 30533787759, 30746854823, 30959315613, 31171170102, 31382418263, 31593060070, 31803095495, 32012524512,
  32221347094, 32429563214, 32637172846, 32844175964, 33050572542, 33256362553, 33461545971, 33666122771, 33870092926, 34073456411,
  34276213200, 34478363268, 34679906589, 34880843138, 35081172889, 35280895818, 35480011900, 35678521110, 35876423424, 36073718817,
  36270407265, 36466488743, 36661963228, 36856830696, 37051091123, 37244744486, 37437790762, 37630229927, 37822061959, 38013286835,
  38203904532, 38393915028, 38583318301, 38772114329, 38960303090, 39147884563, 39334858727, 39521225560, 39706985041, 39892137150,
  40076681867, 40260619172, 40443949044, 40626671464, 40808786412, 40990293870, 41171193818, 41351486238, 41531171111, 41710248419,
  41888718145, 42066580270, 42243834778, 42420481651, 42596520872, 42771952425, 42946776294, 43120992462, 43294600914, 43467601634,
  43639994608, 43811779820, 43982957256, 44153526902, 44323488743, 44492842766, 44661588957, 44829727304, 44997257793, 45164180412,
  45330495148, 45496201990, 45661300926, 45825791944, 45989675033, 46152950183, 46315617382, 46477676621, 46639127889, 46799971177,
  46960206475, 47119833774, 47278853065, 47437264339, 47595067588, 47752262803, 47908849977, 48064829102, 48220200170, 48374963174,
  48529118107, 48682664963, 48835603734, 48987934415, 49139656999, 49290771480, 49441277853, 49591176111, 49740466250, 49889148264,
  50037222148, 50184687897, 50331545506, 50477794970, 50623436285, 50768469446, 50912894449, 51056711289, 51199919962, 51342520464,
  51484512790, 51625896936, 51766672899, 51906840674, 52046400256, 52185351642, 52323694827, 52461429806, 52598556576, 52735075131,
  52870985467, 53006287579, 53140981461, 53275067109, 53408544517, 53541413679, 53673674589, 53805327241, 53936371628, 54066807743,
  54196635579, 54325855127, 54454466380, 54582469328, 54709863963, 54836650274, 54962828251, 55088397882, 55213359156, 55337712060,
  55461456581, 55584592705, 55707120417, 55829039702, 55950350544, 56071052928, 56191146838, 56310632257, 56429509168, 56547777554,
  56665437398, 56782488683, 56898931391, 57014765505, 57129991008, 57244607883, 57358616112, 57472015679, 57584806566, 57696988757,
  57808562236, 57919526986, 58029882992, 58139630238, 58248768710, 58357298392, 58465219270, 58572531331, 58679234561, 58785328947,
  58890814477, 58995691140, 59099958924, 59203617819, 59306667814, 59409108901, 59510941071, 59612164316, 59712778629, 59812784003,
  59912180432, 60010967912, 60109146438, 60206716006, 60303676614, 60400028259, 60495770941, 60590904659, 60685429414, 60779345206,
  60872652038, 60965349913, 61057438834, 61148918806, 61239789835, 61330051927, 61419705088, 61508749327, 61597184653, 61685011075,
  61772228604, 61858837251, 61944837028, 62030227949, 62115010027, 62199183277, 62282747714, 62365703355, 62448050216, 62529788316,
  62610917674, 62691438308, 62771350240, 62850653490, 62929348080, 63007434032, 63084911369, 63161780116, 63238040297, 63313691937,
  63388735062, 63463169699, 63536995875, 63610213617, 63682822955, 63754823917, 63826216533, 63897000834, 63967176850, 64036744612,
  64105704152, 64174055502, 64241798695, 64308933764, 64375460742, 64441379662, 64506690559, 64571393467, 64635488420, 64698975453,
  64761854600, 64824125896, 64885789377, 64946845077, 65007293031, 65067133274, 65126365841, 65184990767, 65243008086, 65300417832,
  65357220040, 65413414743, 65469001974, 65523981767, 65578354154, 65632119167, 65685276837, 65737827196, 65789770273, 65841106098,
  65891834699, 65941956104, 65991470339, 66040377431, 66088677404, 66136370281, 66183456086, 66229934839, 66275806560, 66321071267,
  66365728977, 66409779706, 66453223467, 66496060272, 66538290132, 66579913054, 66620929044, 66661338107, 66701140244, 66740335455,
  66778923737, 66816905084, 66854279488, 66891046939, 66927207423, 66962760923, 66997707419, 67032046888, 67065779303, 67098904635,
  67131422849, 67163333908, 67194637770, 67225334388, 67255423712, 67284905687, 67313780253, 67342047345, 67369706892, 67396758818,
  67423203040, 67449039471, 67474268015, 67498888571, 67522901030, 67546305275, 67569101181, 67591288614, 67612867431, 67633837497,
  67654198687, 67673950887, 67693093995, 67711627918, 67729552570, 67746867875, 67763573763, 67779670174, 67795157054, 67810034357,
  67824302045, 67837960087, 67851008459, 67863447144, 67875276132, 67886495419, 67897105008, 67907104908, 67916495134, 67925275708,
  67933446656, 67941008012, 67947959814, 67954302106, 67960034939, 67965158368, 67969672453, 67973577260, 67976872859, 67979559324,
  67981636735, 67983105174, 67983964729, 67984215491, 67983857555, 67982891021, 67981315990, 67979132569, 67976340867, 67972940996,
  67968933073, 67964317217, 67959093550, 67953262195, 67946823279, 67939776934, 67932123292, 67923862486, 67914994652, 67905519928,
  67895438453, 67884750368, 67873455817, 67861554943, 67849047892, 67835934810, 67822215844, 67807891142, 67792960854, 67777425129,
  67761284117, 67744537968, 67727186832, 67709230860, 67690670202, 67671505008, 67651735427, 67631361608, 67610383700, 67588801851,
  67566616207, 67543826913, 67520434115, 67496437955, 67471838574, 67446636112, 67420830707, 67394422495, 67367411610, 67339798187,
  67311582364, 67282764276, 67253344055, 67223321830, 67192697725, 67161471862, 67129644359, 67097215330, 67064184888, 67030553141,
  66996320193, 66961486142, 66926051083, 66890015105, 66853378291, 66816140720, 66778302464, 66739863591, 66700824163, 66661184234,
  66620943854, 66580103065, 66538661903, 66496620398, 66453978574, 66410736447, 66366894028, 66322451317, 66277408308, 66231764986,
  66185521328, 66138677303, 66091232869, 66043187975, 65994542562, 65945296561, 65895449891, 65845002463, 65793954177, 65742304921,
  65690054574, 65637203001, 65583750057, 65529695583, 65475039408, 65419781349, 65363921208, 65307458774, 65250393821, 65192726109,
  65134455383, 65075581373, 65016103791, 64956022334, 64895336682, 64834046496, 64772151418, 64709651073, 64646545066, 64582832981,
  64518514381, 64453588809, 64388055783, 64321914798, 64255165325, 64187806810, 64119838670, 64051260296, 63982071048, 63912270258,
  63841857225, 63770831214, 63699191456, 63626937143, 63554067430, 63480581428, 63406478205, 63331756782, 63256416129, 63180455163,
  63103872743, 63026667663, 62948838650, 62870384353, 62791303339, 62711594078, 62631254932, 62550284131, 62468683110, 62386453285,
  62303596414, 62220114408, 62136008609, 62051280341, 61965930885, 61879961528, 61793373539, 61706168168, 61618346647, 61529910163,
  61440859911, 61351197068, 61260922791, 61170038219, 61078544446, 60986442521, 60893733527, 60800418584, 60706498683, 60611974769,
  60516847880, 60421119006, 60324789146, 60227859422, 60130330738, 60032203950, 59933479926, 59834159570, 59734243710, 59633733155,
  59532628694, 59430931098, 59328641118, 59225759515, 59122287031, 59018224359, 58913572171, 58808331150, 58702501960, 58596085308,
  58489081818, 58381491997, 58273316398, 58164555553, 58055210523, 57945281339, 57834768504, 57723672500, 57611993788, 57499732808,
  57386889980, 57273465701, 57159460348, 57044874241, 56929707714, 56813961079, 56697634626, 56580728623, 56463243315, 56345178889,
  56226535546, 56107313463, 55987512795, 55867133674, 55746176170, 55624640367, 55502526326, 55379834084, 55256563652, 55132715019,
  55008288146, 54883282971, 54757699365, 54631537215, 54504796381, 54377476697, 54249577970, 54121099980, 53992042997, 53862407690,
  53732193659, 53601400561, 53470027937, 53338075299, 53205542217, 53072428142, 52938732492, 52804455214, 52669595660, 52534153148,
  52398126965, 52261516363, 52124320560, 51986538739, 51848170150, 51709213903, 51569669072, 51429534694, 51288809874, 51147493570,
  51005584700, 50863082253, 50719985064, 50576292265, 50432002716, 50287115120, 50141628132, 49995540361, 49848850369, 49701556792,
  49553658091, 49405152675, 49256038902, 49106315075, 48955979572, 48805030583, 48653466236, 48501284601, 48348483885, 48195062134,
  48041017023, 47886346476, 47731048276, 47575119999, 47418559388, 47261363845, 47103530995, 46945058040, 46785942323, 46626181032,
  46465771250, 46304709984, 46142994114, 45980620389, 45817585465, 45653885880, 45489518047, 45324478260, 45158762645, 44992367326,
  44825288125, 44657520701, 44489060540, 44319902944, 44150043018, 43979475661, 43808195545, 43636197105, 43463474520, 43290021757,
  43115832395, 42940899686, 42765216528, 42588775425, 42411568451, 42233587204, 42054822749, 41875265581, 41694905477, 41513731442,
  41331731587, 41148892971, 40965201413, 40780641204, 40595194755, 40408842064, 40221559063, 40033888261, 39845827918, 39657437873,
  39468745371, 39279655992, 39090167933, 38900275105, 38709979934, 38519280560, 38328175102, 38136661660, 37944733927, 37752394354,
  37559640981, 37366471825, 37172884885, 36978873616, 36784431387, 36589565242, 36394282307, 36198561970, 36002397373, 35805805064,
  35608778150, 35411319171, 35213449817, 35015134312, 34816365512, 34617145908, 34417482929, 34217364369, 34016787798, 33815750747,
  33614250739, 33412285255, 33209856848, 33006962970, 32803595867, 32599752883, 32395436606, 32190644347, 31985384027, 31779642263,
  31573400068, 31366665382, 31159435321, 30951800577, 30743586847, 30534874414, 30325660264, 30115941340, 29905714545, 29694976737,
  29483724731, 29271955297, 29059659258, 28846839197, 28633491743, 28419613475, 28205200923, 27990250563, 27774752630, 27558709692,
  27342118064, 27124974017, 26907273739, 26689006903, 26470176065, 26250777256, 26030806417, 25810259435, 25589132130, 25367420255,
  25145119489, 24922218512, 24698719793, 24474618789, 24249910876, 24024591349, 23798655422, 23572185995, 23345251441, 23117670415,
  22889452524, 22660577484, 22431039788, 22200849217, 21969984677, 21738440368, 21506305400, 21273478574, 21039953702, 20805724501,
  20570784526, 20335127213, 20098745878, 19861650810, 19623817839, 19385239835, 19145909473, 18905837299, 18664997623, 18423382646,
  18181003067, 17937831938, 17693918441, 17449215707, 17203695469, 16957348711, 16710166143, 16462138257, 16213276150, 15963548897,
  15712946204, 15461457517, 15209071940, 14955800770, 14701609977, 14446487689, 14190421701, 13933433737, 13675494628, 13416538973,
  13156607300, 12895673115, 12633699283, 12370711639, 12106650000, 11841549765, 11575336512, 11308031415, 11039605653, 10770038373,
  10499313633, 10227407125, 9954293336, 9679953330, 9404363432, 9127499099, 8849336561, 8569843457, 8289015698, 8006797896,
  7723158161, 7438062869, 7151476214, 6863359924, 6573674134, 6282375196, 5989417582, 5694751840, 5398336398, 5100099253,
  4799978447, 4497906773, 4193810505, 3887608717, 3579212708, 3268523592, 2955435417, 2639816611, 2321525613, 2000399552,
  1676247820, 1348846463, 1017921673, 683138089, 344068083, 0]

private def c170_out : List Nat :=
[0, 286161257, 571721197, 856679783, 1141036980, 1424792752, 1707947063, 1990499878, 2272451161, 2553800877,
  2834548991, 3114695467, 3394240271, 3673183367, 3951524721, 4229264297, 4506402061, 4782937979, 5058872016, 5334204138,
  5608934310, 5883062499, 6156588670, 6429512790, 6701834825, 6973554741, 7244672505, 7515188083, 7785101442, 8054412549,
  8323121371, 8591227874, 8858732027, 9125633796, 9391933149, 9657630053, 9922724476, 10187216386, 10451105751, 10714392539,
  10977076718, 11239158257, 11500637124, 11761513287, 12021786716, 12281457379, 12540525245, 12798990284, 13056852464, 13314111755,
  13570768127, 13826821549, 14082271992, 14337119425, 14591363818, 14845005142, 15098043366, 15350478462, 15602310400, 15853539151,
  16104164686, 16354186976, 16603605992, 16852421706, 17100634089, 17348243113, 17595248749, 17841650970, 18087449747, 18332645053,
  18577236860, 18821225141, 19064609868, 19307391014, 19549568552, 19791142455, 20032112696, 20272479249, 20512242086, 20751401182,
  20989956510, 21227908044, 21465255758, 21701999626, 21938139622, 22173675720, 22408607895, 22642936122, 22876660375, 23109780628,
  23342296857, 23574209037, 23805517142, 24036221148, 24266321030, 24495816764, 24724708325, 24952995688, 25180678829, 25407757724,
  25634232348, 25860102678, 26085368689, 26310030357, 26534087658, 26757540568, 26980389063, 27202633119, 27424272713, 27645307820,
  27865738417, 28085564481, 28304785987, 28523402912, 28741415232, 28958822924, 29175625964, 29391824328, 29607417994, 29822406937,
  30036791135, 30250570564, 30463745201, 30676315022, 30888280005, 31099640126, 31310395362, 31520545690, 31730091087, 31939031530,
  32147366996, 32355097462, 32562222906, 32768743305, 32974658636, 33179968877, 33384674005, 33588773998, 33792268834, 33995158491,
  34197442946, 34399122177, 34600196163, 34800664881, 35000528310, 35199786428, 35398439214, 35596486647, 35793928705, 35990765367,
  36186996612, 36382622419, 36577642768, 36772057638, 36965867008, 37159070859, 37351669170, 37543661921, 37735049093, 37925830666,
  38116006620, 38305576936, 38494541596, 38682900580, 38870653869, 39057801445, 39244343290, 39430279386, 39615609714, 39800334257,
  39984452997, 40167965918, 40350873002, 40533174232, 40714869591, 40895959063, 41076442632, 41256320282, 41435591998, 41614257763,
  41792317563, 41969771382, 42146619206, 42322861021, 42498496812, 42673526565, 42847950266, 43021767902, 43194979459, 43367584925,
  43539584287, 43710977532, 43881764648, 44051945624, 44221520447, 44390489106, 44558851591, 44726607890, 44893757992, 45060301888,
  45226239567, 45391571019, 45556296235, 45720415205, 45883927921, 46046834373, 46209134554, 46370828455, 46531916068, 46692397385,
  46852272398, 47011541101, 47170203486, 47328259547, 47485709277, 47642552669, 47798789718, 47954420418, 48109444763, 48263862747,
  48417674366, 48570879614, 48723478486, 48875470978, 49026857085, 49177636803, 49327810128, 49477377056, 49626337583, 49774691705,
  49922439419, 50069580721, 50216115608, 50362044077, 50507366124, 50652081746, 50796190941, 50939693705, 51082590036, 51224879930,
  51366563385, 51507640398, 51648110966, 51787975086, 51927232755, 52065883970, 52203928727, 52341367024, 52478198857, 52614424223,
  52750043118, 52885055539, 53019461481, 53153260940, 53286453912, 53419040392, 53551020375, 53682393856, 53813160828, 53943321286,
  54072875223, 54201822633, 54330163507, 54457897838, 54585025618, 54711546837, 54837461486, 54962769554, 55087471030, 55211565902,
  55335054157, 55457935783, 55580210765, 55701879089, 55822940740, 55943395703, 56063243962, 56182485501, 56301120304, 56419148354,
  56536569635, 56653384130, 56769591823, 56885192696, 57000186733, 57114573917, 57228354231, 57341527658, 57454094182, 57566053787,
  57677406456, 57788152174, 57898290925, 58007822694, 58116747466, 58225065227, 58332775962, 58439879658, 58546376302, 58652265881,
  58757548383, 58862223796, 58966292109, 59069753312, 59172607394, 59274854347, 59376494162, 59477526830, 59577952345, 59677770700,
  59776981889, 59875585907, 59973582749, 60070972411, 60167754891, 60263930186, 60359498295, 60454459217, 60548812953, 60642559503,
  60735698869, 60828231054, 60920156061, 61011473894, 61102184558, 61192288059, 61281784404, 61370673600, 61458955655, 61546630579,
  61633698381, 61720159072, 61806012664, 61891259170, 61975898602, 62059930975, 62143356304, 62226174604, 62308385891, 62389990183,
  62470987498, 62551377854, 62631161271, 62710337769, 62788907369, 62866870093, 62944225963, 63020975002, 63097117233, 63172652681,
  63247581371, 63321903329, 63395618581, 63468727153, 63541229074, 63613124371, 63684413073, 63755095209, 63825170809, 63894639902,
  63963502520, 64031758693, 64099408453, 64166451832, 64232888862, 64298719575, 64363944004, 64428562182, 64492574142, 64555979918,
  64618779542, 64680973049, 64742560472, 64803541844, 64863917199, 64923686571, 64982849993, 65041407498, 65099359119, 65156704890,
  65213444842, 65269579008, 65325107420, 65380030110, 65434347108, 65488058445, 65541164150, 65593664253, 65645558783, 65696847767,
  65747531232, 65797609204, 65847081708, 65895948768, 65944210407, 65991866647, 66038917509, 66085363012, 66131203174, 66176438012,
  66221067541, 66265091774, 66308510723, 66351324399, 66393532809, 66435135960, 66476133856, 66516526499, 66556313890, 66595496025,
  66634072900, 66672044508, 66709410838, 66746171878, 66782327612, 66817878021, 66852823083, 66887162774, 66920897064, 66954025922,
  66986549311, 67018467192, 67049779520, 67080486248, 67110587323, 67140082687, 67168972279, 67197256030, 67224933869, 67252005716,
  67278471488, 67304331094, 67329584437, 67354231414, 67378271913, 67401705814, 67424532991, 67446753307, 67468366617, 67489372784,
  67509771680, 67529563189, 67548747207, 67567323638, 67585292394, 67602653396, 67619406572, 67635551859, 67651089201, 67666018550,
  67680339864, 67694053110, 67707158262, 67719655299, 67731544209, 67742824986, 67753497629, 67763562145, 67773018546, 67781866852,
  67790107086, 67797739278, 67804763464, 67811179685, 67816987988, 67822188427, 67826781058, 67830765944, 67834143152, 67836912754,
  67839074826, 67840629448, 67841576704, 67841916682, 67841649474, 67840775176, 67839293888, 67837205712, 67834510755, 67831209126,
  67827300938, 67822786307, 67817665351, 67811938191, 67805604951, 67798665759, 67791120744, 67782970036, 67774213767, 67764852072,
  67754885087, 67744312950, 67733135800, 67721353779, 67708967028, 67695975690, 67682379909, 67668179830, 67653375598, 67637967360,
  67621955262, 67605339451, 67588120074, 67570297277, 67551871208, 67532842013, 67513209838, 67492974828, 67472137128, 67450696883,
  67428654236, 67406009328, 67382762301, 67358913294, 67334462445, 67309409891, 67283755765, 67257500200, 67230643327, 67203185277,
  67175126184, 67146466180, 67117205393, 67087343948, 67056881967, 67025819567, 66994156863, 66961893966, 66929030984, 66895568022,
  66861505180, 66826842554, 66791580234, 66755718305, 66719256848, 66682195937, 66644535642, 66606276026, 66567417146, 66527959055,
  66487901798, 66447245414, 66405989935, 66364135388, 66321681792, 66278629161, 66234977501, 66190726810, 66145877077, 66100428284,
  66054380404, 66007733401, 65960487231, 65912641840, 65864197164, 65815153130, 65765509655, 65715266646, 65664423998, 65612981596,
  65560939316, 65508297019, 65455054556, 65401211765, 65346768471, 65291724487, 65236079612, 65179833631, 65122986315, 65065537420,
  65007486687, 64948833842, 64889578595, 64829720638, 64769259647, 64708195280, 64646527177, 64584254957, 64521378222, 64457896553,
  64393809509, 64329116629, 64263817428, 64197911398, 64131398006, 64064276693, 63996546874, 63928207936, 63859259236, 63789700101,
  63719529827, 63648747676, 63577352875, 63505344613, 63432722040, 63359484265, 63285630352, 63211159318, 63136070130, 63060361702,
  62984032888, 62907082479, 62829509198, 62751311692, 62672488523, 62593038159, 62512958957, 62432249145, 62350910150, 62268943383,
  62186350597, 62103133695, 62019294013, 61934832870, 61849751541, 61764051307, 61677733431, 61590799157, 61503249712, 61415086277,
  61326310041, 61236922175, 61146923831, 61056316142, 60965100197, 60873277038, 60780847744, 60687813429, 60594175078, 60499933632,
  60405090122, 60309645533, 60213600859, 60116957216, 60019715504, 59921876574, 59823441287, 59724410543, 59624785164, 59524565955,
  59423753700, 59322349164, 59220353093, 59117766243, 59014589352, 58910823107, 58806468175, 58701525235, 58595994946, 58489878010,
  58383175046, 58275886557, 58168013090, 58059555173, 57950513863, 57840889185, 57730681638, 57619891699, 57508519825, 57396566452,
  57284031994, 57170916844, 57057221375, 56942945903, 56828090757, 56712656244, 56596642650, 56480050239, 56362879252, 56245129871,
  56126802292, 56007896690, 55888413214, 55768351992, 55647713090, 55526496589, 55404702545, 55282330990, 55159381933, 55035855357,
  54911751220, 54787069456, 54661809932, 54535972530, 54409557107, 54282563493, 54154991491, 54026840878, 53898111919, 53768805280,
  53638920556, 53508457402, 53377415354, 53245793920, 53113592668, 52980811043, 52847448461, 52713504865, 52578979603, 52443871991,
  52308181311, 52171906811, 52035047706, 51897603177, 51759572468, 51620954687, 51481748904, 51341954153, 51201569535, 51060594005,
  50919026478, 50776865939, 50634111220, 50490761450, 50346815486, 50202272026, 50057129723, 49911387183, 49765042965, 49618095700,
  49470543847, 49322385813, 49173619951, 49024244562, 48874258021, 48723658514, 48572444167, 48420613046, 48268163355, 48115093138,
  47961400065, 47807082059, 47652136899, 47496562159, 47340355578, 47183514556, 47026036715, 46867919254, 46709159513, 46549754677,
  46389701827, 46228997966, 46067639972, 45905624591, 45742948477, 45579608164, 45415600063, 45250920465, 45085565493, 44919531270,
  44752813614, 44585408181, 44417310455, 44248515735, 44079019123, 43908815516, 43737899584, 43566265759, 43393908217, 43220820923,
  43046997453, 42872431058, 42697114632, 42521040677, 42344201264, 42166587989, 41988191915, 41809003535, 41629012623, 41448208181,
  41266578317, 41084110089, 40900789314, 40716600280, 40531525395, 40345544657, 40158633993, 39971335528, 39783647522, 39595629814,
  39407309650, 39218592609, 39029476888, 38839956398, 38650033564, 38459706527, 38268973407, 38077832303, 37886276908, 37694309673,
  37501928637, 37309131819, 37115917217, 36922278285, 36728208394, 36533714586, 36338803988, 36143455989, 35947663730, 35751443758,
  35554789182, 35357702541, 35160205525, 34962262357, 34763865894, 34565018628, 34365727986, 34165981763, 33965777530, 33765112817,
  33563985147, 33362392000, 33160335931, 32957814390, 32754819624, 32551348977, 32347405037, 32142985116, 31938097133, 31732727707,
  31526857850, 31320495502, 31113637778, 30906375372, 30698533980, 30490193885, 30281352072, 30072005486, 29862151028, 29651785557,
  29440905888, 29229508792, 29017585091, 28805137368, 28592162252, 28378656322, 28164616108, 27950038086, 27734912491, 27519241891,
  27303022601, 27086250892, 26868922951, 26651028453, 26432569953, 26213543482, 25993944981, 25773770337, 25553015370, 25331675832,
  25109747403, 24887218764, 24664092383, 24440363717, 24216028142, 23991080953, 23765517363, 23539420274, 23312858057, 23085649369,
  22857803816, 22629301113, 22400135755, 22170317522, 21939825320, 21708653349, 21476890719, 21244436230, 21011283695, 20777426831,
  20542859193, 20307574218, 20071565221, 19834842491, 19597381858, 19359176192, 19120218168, 18880518331, 18640050993, 18398808354,
  18156801113, 17914002322, 17670461163, 17426130767, 17180982867, 16935008447, 16688198217, 16440542668, 16192052898, 15942697983,
  15692467628, 15441351278, 15189338039, 14936439207, 14682620752, 14427870802, 14172177151, 13915561524, 13657994753, 13399411435,
  13139852100, 12879290253, 12617688758, 12355073452, 12091384151, 11826656254, 11560815339, 11293882580, 11025829156, 10756634214,
  10486281812, 10214747642, 9942006190, 9668038522, 9392820962, 9116328967, 8838538766, 8559418000, 8278962578, 7997117114,
  7713849717, 7429126763, 7142912446, 6855168494, 6565855042, 6274928442, 5982343165, 5688049761, 5392006657, 5094141849,
  4794393381, 4492694045, 4188970115, 3883140665, 3575116994, 3264800216, 2952084379, 2636837911, 2318919251, 1998165528,
  1674386133, 1347357114, 1016804661, 682393414, 343695745, 0]

private def c171_out : List Nat :=
[0, 282499366, 564403090, 845711161, 1126423567, 1406540297, 1686061340, 1964986684, 2243316318, 2521050231,
  2798188411, 3074730848, 3350677530, 3626028446, 3900783585, 4174942936, 4448506488, 4721474230, 4993846151, 5265622240,
  5536802487, 5807386880, 6077375409, 6346768064, 6615564833, 6883765706, 7151370673, 7418379723, 7684792845, 7950610029,
  8215831265, 8480456543, 8744485852, 9007919182, 9270756523, 9532997865, 9794643198, 10055692512, 10316145797, 10576003043,
  10835264240, 11093929379, 11351998450, 11609471443, 11866348349, 12122629158, 12378313861, 12633402448, 12887894910, 13141791238,
  13395091423, 13647795456, 13899903327, 14151415028, 14402330549, 14652649882, 14902373018, 15151499948, 15400030663, 15647965155,
  15895303415, 16142045435, 16388191206, 16633740719, 16878693967, 17123050941, 17366811633, 17609976035, 17852544139, 18094515936,
  18335891419, 18576670580, 18816853410, 19056439902, 19295430049, 19533823842, 19771621274, 20008822337, 20245427023, 20481435325,
  20716847236, 20951662748, 21185881853, 21419504544, 21652530814, 21884960655, 22116794060, 22348031021, 22578671531, 22808715583,
  23038163170, 23267014284, 23495268918, 23722927065, 23949988717, 24176453868, 24402322509, 24627594634, 24852270235, 25076349305,
  25299831836, 25522717821, 25745007252, 25966700122, 26187796423, 26408296147, 26628199287, 26847505835, 27066215784, 27284329125,
  27501845851, 27718765954, 27935089426, 28150816259, 28365946445, 28580479976, 28794416843, 29007757039, 29220500555, 29432647384,
  29644197517, 29855150945, 30065507661, 30275267656, 30484430921, 30692997449, 30900967230, 31108340257, 31315116521, 31521296013,
  31726878725, 31931864649, 32136253776, 32340046097, 32543241604, 32745840289, 32947842143, 33149247158, 33350055325, 33550266636,
  33749881082, 33948898655, 34147319347, 34345143149, 34542370053, 34739000051, 34935033135, 35130469297, 35325308528, 35519550821,
  35713196168, 35906244561, 36098695992, 36290550453, 36481807937, 36672468436, 36862531943, 37051998450, 37240867950, 37429140436,
  37616815901, 37803894338, 37990375740, 38176260101, 38361547413, 38546237670, 38730330866, 38913826995, 39096726050, 39279028026,
  39460732917, 39641840716, 39822351419, 40002265020, 40181581513, 40360300894, 40538423158, 40715948299, 40892876313, 41069207196,
  41244940943, 41420077550, 41594617013, 41768559328, 41941904492, 42114652501, 42286803352, 42458357041, 42629313566, 42799672924,
  42969435112, 43138600127, 43307167968, 43475138632, 43642512117, 43809288422, 43975467545, 44141049485, 44306034240, 44470421809,
  44634212192, 44797405387, 44960001395, 45122000214, 45283401845, 45444206287, 45604413541, 45764023607, 45923036485, 46081452176,
  46239270681, 46396492000, 46553116135, 46709143086, 46864572855, 47019405443, 47173640852, 47327279083, 47480320138, 47632764019,
  47784610727, 47935860265, 48086512634, 48236567837, 48386025876, 48534886753, 48683150471, 48830817032, 48977886438, 49124358691,
  49270233794, 49415511749, 49560192559, 49704276225, 49847762750, 49990652137, 50132944387, 50274639502, 50415737485, 50556238337,
  50696142060, 50835448655, 50974158124, 51112270468, 51249785688, 51386703785, 51523024760, 51658748613, 51793875343, 51928404951,
  52062337436, 52195672797, 52328411032, 52460552140, 52592096119, 52723042966, 52853392679, 52983145253, 53112300684, 53240858968,
  53368820099, 53496184072, 53622950879, 53749120513, 53874692966, 53999668229, 54124046291, 54247827142, 54371010771, 54493597166,
  54615586315, 54736978204, 54857772820, 54977970150, 55097570179, 55216572893, 55334978277, 55452786317, 55569996997, 55686610302,
  55802626217, 55918044727, 56032865816, 56147089469, 56260715671, 56373744407, 56486175662, 56598009421, 56709245669, 56819884392,
  56929925576, 57039369207, 57148215272, 57256463757, 57364114650, 57471167938, 57577623610, 57683481654, 57788742058, 57893404812,
  57997469906, 58100937331, 58203807078, 58306079138, 58407753503, 58508830166, 58609309120, 58709190359, 58808473878, 58907159672,
  59005247737, 59102738069, 59199630666, 59295925526, 59391622647, 59486722029, 59581223671, 59675127575, 59768433742, 59861142174,
  59953252874, 60044765846, 60135681094, 60225998623, 60315718440, 60404840551, 60493364963, 60581291684, 60668620723, 60755352090,
  60841485795, 60927021849, 61011960264, 61096301052, 61180044226, 61263189800, 61345737789, 61427688207, 61509041071, 61589796397,
  61669954202, 61749514504, 61828477321, 61906842673, 61984610579, 62061781059, 62138354133, 62214329823, 62289708151, 62364489139,
  62438672810, 62512259188, 62585248296, 62657640159, 62729434801, 62800632248, 62871232525, 62941235659, 63010641675, 63079450601,
  63147662463, 63215277288, 63282295104, 63348715938, 63414539818, 63479766772, 63544396828, 63608430013, 63671866356, 63734705885,
  63796948627, 63858594611, 63919643864, 63980096413, 64039952286, 64099211509, 64157874110, 64215940115, 64273409549, 64330282438,
  64386558807, 64442238681, 64497322083, 64551809037, 64605699565, 64658993688, 64711691428, 64763792805, 64815297837, 64866206543,
  64916518939, 64966235042, 65015354866, 65063878425, 65111805730, 65159136793, 65205871622, 65252010225, 65297552608, 65342498775,
  65386848729, 65430602470, 65473759997, 65516321306, 65558286392, 65599655246, 65640427859, 65680604218, 65720184307, 65759168108,
  65797555601, 65835346762, 65872541564, 65909139978, 65945141970, 65980547503, 66015356537, 66049569028, 66083184928, 66116204185,
  66148626743, 66180452541, 66211681513, 66242313589, 66272348694, 66301786747, 66330627661, 66358871345, 66386517700, 66413566621,
  66440017996, 66465871706, 66491127624, 66515785615, 66539845535, 66563307231, 66586170558, 66608435381, 66630101573, 66651169018,
  66671637612, 66691507258, 66710777868, 66729449360, 66747521662, 66764994708, 66781868440, 66798142807, 66813817764, 66828893275,
  66843369309, 66857245843, 66870522859, 66883200346, 66895278299, 66906756719, 66917635613, 66927914993, 66937594877, 66946675289,
  66955156258, 66963037817, 66970320007, 66977002873, 66983086465, 66988570836, 66993456046, 66997742157, 67001429236, 67004517354,
  67007006585, 67008897009, 67010188707, 67010881766, 67010976274, 67010472324, 67009370011, 67007669433, 67005370693, 67002473895,
  66998979146, 66994886555, 66990196233, 66984908297, 66979022863, 66972540049, 66965459974, 66957782761, 66949508532, 66940637412,
  66931169528, 66921105007, 66910443977, 66899186567, 66887332907, 66874883129, 66861837363, 66848195742, 66833958398, 66819125462,
  66803697067, 66787673346, 66771054430, 66753840450, 66736031538, 66717627824, 66698629437, 66679036506, 66658849159, 66638067523,
  66616691722, 66594721881, 66572158121, 66549000563, 66525249325, 66500904523, 66475966272, 66450434687, 66424309886, 66397591984,
  66370281093, 66342377322, 66313880775, 66284791555, 66255109758, 66224835479, 66193968809, 66162509837, 66130458647, 66097815316,
  66064579919, 66030752524, 65996333194, 65961321987, 65925718956, 65889524148, 65852737603, 65815359356, 65777389436, 65738827865,
  65699674659, 65659929827, 65619593372, 65578665292, 65537145575, 65495034202, 65452331147, 65409036374, 65365149840, 65320671493,
  65275601272, 65229939107, 65183684917, 65136838614, 65089400098, 65041369259, 64992745976, 64943530120, 64893721549, 64843320109,
  64792325635, 64740737950, 64688556863, 64635782171, 64582413658, 64528451094, 64473894234, 64418742820, 64362996578, 64306655219,
  64249718438, 64192185914, 64134057308, 64075332263, 64016010405, 63956091341, 63895574658, 63834459924, 63772746685, 63710434466,
  63647522770, 63584011076, 63519898838, 63455185486, 63389870422, 63323953022, 63257432632, 63190308568, 63122580115, 63054246525,
  62985307015, 62915760764, 62845606913, 62774844561, 62703472765, 62631490534, 62558896828, 62485690553, 62411870557, 62337435626,
  62262384479, 62186715757, 62110428020, 62033519733, 61955989254, 61877834810, 61799057792, 61719659573, 61639641507, 61559005291,
  61477752772, 61395885233, 61313403939, 61230310112, 61146604981, 61062289757, 60977365633, 60891833785, 60805695343, 60718951446,
  60631603216, 60543651754, 60455098146, 60365943431, 60276188604, 60185834696, 60094882772, 60003333772, 59911188590, 59818448210,
  59725113572, 59631185624, 59536665437, 59441553864, 59345851713, 59249559801, 59152678985, 59055210044, 58957153739, 58858510812,
  58759281986, 58659467966, 58559069466, 58458087183, 58356521763, 58254373833, 58151644032, 58048332979, 57944441336, 57839969683,
  57734918485, 57629288252, 57523079472, 57416293162, 57308929314, 57200988389, 57092470828, 56983377050, 56873707456, 56763462424,
  56652642313, 56541247460, 56429278146, 56316734666, 56203617294, 56089926281, 55975661858, 55860824233, 55745413556, 55629429991,
  55512873679, 55395744739, 55278043268, 55159769300, 55040922884, 54921504047, 54801512792, 54680949096, 54559812913, 54438104173,
  54315822780, 54192968573, 54069541406, 53945541108, 53820967481, 53695820302, 53570099319, 53443804769, 53316937285, 53189496438,
  53061481856, 52932893052, 52803729508, 52673990767, 52543676252, 52412785354, 52281317990, 52149273486, 52016651134, 51883450194,
  51749669894, 51615309426, 51480367950, 51344844689, 51208738730, 51072049124, 50934774884, 50796915091, 50658468682, 50519434552,
  50379811667, 50239598842, 50098795185, 49957399535, 49815410574, 49672826938, 49529647217, 49385869954, 49241493764, 49096517091,
  48950938326, 48804755810, 48657967828, 48510572742, 48362568724, 48213953888, 48064726287, 47914884113, 47764425398, 47613347803,
  47461649239, 47309327475, 47156380075, 47002804770, 46848598950, 46693760230, 46538285801, 46382172996, 46225418995, 46068020872,
  45909975625, 45751280127, 45591931121, 45431925257, 45271259068, 45109928962, 44947931230, 44785261996, 44621917381, 44457893206,
  44293185129, 44127788638, 43961699037, 43794911434, 43627420733, 43459221612, 43290308514, 43120675625, 42950316922, 42779225996,
  42607396114, 42434820189, 42261490744, 42087399872, 41912539195, 41736899804, 41560472223, 41383246263, 41205210966, 41026354486,
  40846663931, 40666125174, 40484722571, 40302438608, 40119253372, 39935142906, 39750646370, 39565762033, 39380488155, 39194884575,
  39008978539, 38822675626, 38635974033, 38448867671, 38261358965, 38073446056, 37885127064, 37696400088, 37507258821, 37317705714,
  37127738806, 36937356116, 36746555642, 36555330838, 36363675075, 36171595395, 35979098925, 35786165054, 35592786923, 35398981079,
  35204740631, 35010068118, 34814985229, 34619456189, 34423473854, 34227040716, 34030164202, 33832832107, 33635042001, 33436791416,
  33238077874, 33038898855, 32839256914, 32639149501, 32438568863, 32237512344, 32035982532, 31833976739, 31631502884, 31428547586,
  31225091857, 31021143637, 30816700041, 30611851763, 30406424499, 30200498532, 29994070847, 29787138389, 29579698059, 29371746716,
  29163281175, 28954298207, 28744788634, 28534755039, 28324194051, 28113102249, 27901476163, 27689312269, 27476600801, 27263344329,
  27049539167, 26835181586, 26620267773, 26404787403, 26188743031, 25972130688, 25754946315, 25537185799, 25318844960, 25099919550,
  24880405249, 24660290738, 24439578485, 24218263947, 23996342500, 23773809439, 23550659977, 23326977015, 23102828926, 22878034366,
  22652602941, 22426514366, 22199763136, 21972359031, 21744280957, 21515523113, 21286174611, 21056134250, 20825395843, 20593953107,
  20361799597, 20128928750, 19895333881, 19661025279, 19425978774, 19190187236, 18953643340, 18716357631, 18478304421, 18239475910,
  17999882797, 17759498134, 17518371103, 17276454835, 17033721063, 16790160771, 16545764669, 16300523248, 16054447606, 15807506819,
  15559690592, 15310988370, 15061389259, 14810904555, 14559500228, 14307164406, 14053884883, 13799683384, 13544530741, 13288361551,
  13031216343, 12773068624, 12513881257, 12253680079, 11992404906, 11730091137, 11466664350, 11202145719, 10936506423, 10669725609,
  10401787335, 10132667293, 9862339969, 9590786429, 9317982997, 9043905130, 8768529057, 8491822419, 8213781125, 7934349789,
  7653496520, 7371187694, 7087387505, 6802057681, 6515158356, 6226645883, 5936474734, 5644595458, 5350966482, 5055515802,
  4758181462, 4458896254, 4157586452, 3854171130, 3548561587, 3240658937, 2930357228, 2617524888, 2302020355, 1983680760,
  1662315493, 1337700602, 1009562277, 677565158, 341281617, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 945 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 815 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117488814 118399580 1000000 tailC_130_1024 815 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 734789752689 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    734789752689 * 910766 ^ 300 ≤ 1 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 945, (runPrimalTours 945 130 1024 300 (gsInitList180 945)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 945) (b := 130) (epsP := 1024) (s_sub_b := 815) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117488814) (bp := 118399580) (p := 910766) (q := 1000000)
    (D := 1000000000) (A := 734789752689) (B := 1) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 945 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 776) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 945 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 775) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 945 170 44000 1 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 775) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 945 170 44000 15 c169_out = c170_out := by
  have ha0 : runPrimalTours 945 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 945 170 44000 15 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 945 170 44000 t c169_out) (show (15 : Nat) = 14 + 1 from rfl)).trans
      ((runPrimalTours_add 945 170 44000 14 1 c169_out).trans
        ((congrArg (runPrimalTours 945 170 44000 1) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 945 171 44000 9 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 774) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 945 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 945 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 281249824 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 945 W14_D_FIN W14_EPS_172 (runCone 945 w14OuterCone c171_out) = 281249824 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 281249824 D24 (43673173 * 43673173) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 945 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 945 945 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 945 945 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 945, (gsSchedUQ24_180 945 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 945 w14OuterStages = (runPrimalTours 945 171 W14_EPS_172 9 (runPrimalTours 945 170 W14_EPS_172 15 (runPrimalTours 945 169 W14_EPS_172 3 (runPrimalTours 945 130 W14_EPS_PRE 300 (gsInitList180 945))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 945 w14OuterStages = (runPrimalTours 945 171 44000 9 (runPrimalTours 945 170 44000 15 (runPrimalTours 945 169 44000 3 (runPrimalTours 945 130 1024 300 (gsInitList180 945))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 945, (runPrimalTours 945 169 44000 3 (runPrimalTours 945 130 1024 300 (gsInitList180 945))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 945, (runPrimalTours 945 170 44000 15 (runPrimalTours 945 169 44000 3 (runPrimalTours 945 130 1024 300 (gsInitList180 945)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 15 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 9 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 945 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 945) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 945) (le_refl 945)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 945) (le_refl 945)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 281249824 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 945 W14_D_FIN W14_EPS_172
            (runCone 945 w14OuterCone (gsSchedUQ24_180 945 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 945 W14_D_FIN W14_EPS_172 (runCone 945 w14OuterCone c171_out) := hmono_n
      _ = 281249824 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((281249824 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((43673173 * 43673173 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
