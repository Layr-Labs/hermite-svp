import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 929` Hermite Multiplier (`gamma = 37792057 / 10000 = 3779.205700`)

Certifies the complete Wave-16 outer schedule (`130x250 -> 170x19 -> 171x5 -> 172x2` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `276396876` (`gamma_exact = 3779.204458 <= 3779.205700`).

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
def W14_GAMMA_NUM : Nat := 37792057
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 250 W14_EPS_PRE
  , .primal 170 19 W14_EPS_172
  , .primal 171 5 W14_EPS_172
  , .primal 172 2 W14_EPS_172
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
[0, 2344024064, 4682996352, 7016916864, 9345785600, 11669602560, 13988367744, 16302081152, 18610742784, 20914352640,
  23212910720, 25506417024, 27794871552, 30078274304, 32356625280, 34629924480, 36898171904, 39161367552, 41419511424, 43672603520,
  45920643840, 48163632384, 50401569152, 52634454144, 54862287360, 57085068800, 59302798464, 61515476352, 63723102464, 65925676800,
  68123199360, 70315670144, 72503089152, 74685456384, 76862771840, 79035035520, 81202247424, 83364407552, 85521515904, 87673572480,
  89820577280, 91962530304, 94099431552, 96231281024, 98358078720, 100479824640, 102596518784, 104708161152, 106814751744, 108916290560,
  111012777600, 113104212864, 115190596352, 117271928064, 119348208000, 121419436160, 123485612544, 125546737152, 127602809984, 129653831040,
  131699800320, 133740717824, 135776583552, 137807397504, 139833159680, 141853870080, 143869528704, 145880135552, 147885690624, 149886193920,
  151881645440, 153872045184, 155857393152, 157837689344, 159812933760, 161783126400, 163748267264, 165708356352, 167663393664, 169613379200,
  171558312960, 173498194944, 175433025152, 177362803584, 179287530240, 181207205120, 183121828224, 185031399552, 186935919104, 188835386880,
  190729802880, 192619167104, 194503479552, 196382740224, 198256949120, 200126106240, 201990211584, 203849265152, 205703266944, 207552216960,
  209396115200, 211234961664, 213068756352, 214897499264, 216721190400, 218539829760, 220353417344, 222161953152, 223965437184, 225763869440,
  227557249920, 229345578624, 231128855552, 232907080704, 234680254080, 236448375680, 238211445504, 239969463552, 241722429824, 243470344320,
  245213207040, 246951017984, 248683777152, 250411484544, 252134140160, 253851744000, 255564296064, 257271796352, 258974244864, 260671641600,
  262363986560, 264051279744, 265733521152, 267410710784, 269082848640, 270749934720, 272411969024, 274068951552, 275720882304, 277367761280,
  279009588480, 280646363904, 282278087552, 283904759424, 285526379520, 287142947840, 288754464384, 290360929152, 291962342144, 293558703360,
  295150012800, 296736270464, 298317476352, 299893630464, 301464732800, 303030783360, 304591782144, 306147729152, 307698624384, 309244467840,
  310785259520, 312320999424, 313851687552, 315377323904, 316897908480, 318413441280, 319923922304, 321429351552, 322929729024, 324425054720,
  325915328640, 327400550784, 328880721152, 330355839744, 331825906560, 333290921600, 334750884864, 336205796352, 337655656064, 339100464000,
  340540220160, 341974924544, 343404577152, 344829177984, 346248727040, 347663224320, 349072669824, 350477063552, 351876405504, 353270695680,
  354659934080, 356044120704, 357423255552, 358797338624, 360166369920, 361530349440, 362889277184, 364243153152, 365591977344, 366935749760,
  368274470400, 369608139264, 370936756352, 372260321664, 373578835200, 374892296960, 376200706944, 377504065152, 378802371584, 380095626240,
  381383829120, 382666980224, 383945079552, 385218127104, 386486122880, 387749066880, 389006959104, 390259799552, 391507588224, 392750325120,
  393988010240, 395220643584, 396448225152, 397670754944, 398888232960, 400100659200, 401308033664, 402510356352, 403707627264, 404899846400,
  406087013760, 407269129344, 408446193152, 409618205184, 410785165440, 411947073920, 413103930624, 414255735552, 415402488704, 416544190080,
  417680839680, 418812437504, 419938983552, 421060477824, 422176920320, 423288311040, 424394649984, 425495937152, 426592172544, 427683356160,
  428769488000, 429850568064, 430926596352, 431997572864, 433063497600, 434124370560, 435180191744, 436230961152, 437276678784, 438317344640,
  439352958720, 440383521024, 441409031552, 442429490304, 443444897280, 444455252480, 445460555904, 446460807552, 447456007424, 448446155520,
  449431251840, 450411296384, 451386289152, 452356230144, 453321119360, 454280956800, 455235742464, 456185476352, 457130158464, 458069788800,
  459004367360, 459933894144, 460858369152, 461777792384, 462692163840, 463601483520, 464505751424, 465404967552, 466299131904, 467188244480,
  468072305280, 468951314304, 469825271552, 470694177024, 471558030720, 472416832640, 473270582784, 474119281152, 474962927744, 475801522560,
  476635065600, 477463556864, 478286996352, 479105384064, 479918720000, 480727004160, 481530236544, 482328417152, 483121545984, 483909623040,
  484692648320, 485470621824, 486243543552, 487011413504, 487774231680, 488531998080, 489284712704, 490032375552, 490774986624, 491512545920,
  492245053440, 492972509184, 493694913152, 494412265344, 495124565760, 495831814400, 496534011264, 497231156352, 497923249664, 498610291200,
  499292280960, 499969218944, 500641105152, 501307939584, 501969722240, 502626453120, 503278132224, 503924759552, 504566335104, 505202858880,
  505834330880, 506460751104, 507082119552, 507698436224, 508309701120, 508915914240, 509517075584, 510113185152, 510704242944, 511290248960,
  511871203200, 512447105664, 513017956352, 513583755264, 514144502400, 514700197760, 515250841344, 515796433152, 516336973184, 516872461440,
  517402897920, 517928282624, 518448615552, 518963896704, 519474126080, 519979303680, 520479429504, 520974503552, 521464525824, 521949496320,
  522429415040, 522904281984, 523374097152, 523838860544, 524298572160, 524753232000, 525202840064, 525647396352, 526086900864, 526521353600,
  526950754560, 527375103744, 527794401152, 528208646784, 528617840640, 529021982720, 529421073024, 529815111552, 530204098304, 530588033280,
  530966916480, 531340747904, 531709527552, 532073255424, 532431931520, 532785555840, 533134128384, 533477649152, 533816118144, 534149535360,
  534477900800, 534801214464, 535119476352, 535432686464, 535740844800, 536043951360, 536342006144, 536635009152, 536922960384, 537205859840,
  537483707520, 537756503424, 538024247552, 538286939904, 538544580480, 538797169280, 539044706304, 539287191552, 539524625024, 539757006720,
  539984336640, 540206614784, 540423841152, 540636015744, 540843138560, 541045209600, 541242228864, 541434196352, 541621112064, 541802976000,
  541979788160, 542151548544, 542318257152, 542479913984, 542636519040, 542788072320, 542934573824, 543076023552, 543212421504, 543343767680,
  543470062080, 543591304704, 543707495552, 543818634624, 543924721920, 544025757440, 544121741184, 544212673152, 544298553344, 544379381760,
  544455158400, 544525883264, 544591556352, 544652177664, 544707747200, 544758264960, 544803730944, 544844145152, 544879507584, 544909818240,
  544935077120, 544955284224, 544970439552, 544980543104, 544985594880, 544985594880, 544980543104, 544970439552, 544955284224, 544935077120,
  544909818240, 544879507584, 544844145152, 544803730944, 544758264960, 544707747200, 544652177664, 544591556352, 544525883264, 544455158400,
  544379381760, 544298553344, 544212673152, 544121741184, 544025757440, 543924721920, 543818634624, 543707495552, 543591304704, 543470062080,
  543343767680, 543212421504, 543076023552, 542934573824, 542788072320, 542636519040, 542479913984, 542318257152, 542151548544, 541979788160,
  541802976000, 541621112064, 541434196352, 541242228864, 541045209600, 540843138560, 540636015744, 540423841152, 540206614784, 539984336640,
  539757006720, 539524625024, 539287191552, 539044706304, 538797169280, 538544580480, 538286939904, 538024247552, 537756503424, 537483707520,
  537205859840, 536922960384, 536635009152, 536342006144, 536043951360, 535740844800, 535432686464, 535119476352, 534801214464, 534477900800,
  534149535360, 533816118144, 533477649152, 533134128384, 532785555840, 532431931520, 532073255424, 531709527552, 531340747904, 530966916480,
  530588033280, 530204098304, 529815111552, 529421073024, 529021982720, 528617840640, 528208646784, 527794401152, 527375103744, 526950754560,
  526521353600, 526086900864, 525647396352, 525202840064, 524753232000, 524298572160, 523838860544, 523374097152, 522904281984, 522429415040,
  521949496320, 521464525824, 520974503552, 520479429504, 519979303680, 519474126080, 518963896704, 518448615552, 517928282624, 517402897920,
  516872461440, 516336973184, 515796433152, 515250841344, 514700197760, 514144502400, 513583755264, 513017956352, 512447105664, 511871203200,
  511290248960, 510704242944, 510113185152, 509517075584, 508915914240, 508309701120, 507698436224, 507082119552, 506460751104, 505834330880,
  505202858880, 504566335104, 503924759552, 503278132224, 502626453120, 501969722240, 501307939584, 500641105152, 499969218944, 499292280960,
  498610291200, 497923249664, 497231156352, 496534011264, 495831814400, 495124565760, 494412265344, 493694913152, 492972509184, 492245053440,
  491512545920, 490774986624, 490032375552, 489284712704, 488531998080, 487774231680, 487011413504, 486243543552, 485470621824, 484692648320,
  483909623040, 483121545984, 482328417152, 481530236544, 480727004160, 479918720000, 479105384064, 478286996352, 477463556864, 476635065600,
  475801522560, 474962927744, 474119281152, 473270582784, 472416832640, 471558030720, 470694177024, 469825271552, 468951314304, 468072305280,
  467188244480, 466299131904, 465404967552, 464505751424, 463601483520, 462692163840, 461777792384, 460858369152, 459933894144, 459004367360,
  458069788800, 457130158464, 456185476352, 455235742464, 454280956800, 453321119360, 452356230144, 451386289152, 450411296384, 449431251840,
  448446155520, 447456007424, 446460807552, 445460555904, 444455252480, 443444897280, 442429490304, 441409031552, 440383521024, 439352958720,
  438317344640, 437276678784, 436230961152, 435180191744, 434124370560, 433063497600, 431997572864, 430926596352, 429850568064, 428769488000,
  427683356160, 426592172544, 425495937152, 424394649984, 423288311040, 422176920320, 421060477824, 419938983552, 418812437504, 417680839680,
  416544190080, 415402488704, 414255735552, 413103930624, 411947073920, 410785165440, 409618205184, 408446193152, 407269129344, 406087013760,
  404899846400, 403707627264, 402510356352, 401308033664, 400100659200, 398888232960, 397670754944, 396448225152, 395220643584, 393988010240,
  392750325120, 391507588224, 390259799552, 389006959104, 387749066880, 386486122880, 385218127104, 383945079552, 382666980224, 381383829120,
  380095626240, 378802371584, 377504065152, 376200706944, 374892296960, 373578835200, 372260321664, 370936756352, 369608139264, 368274470400,
  366935749760, 365591977344, 364243153152, 362889277184, 361530349440, 360166369920, 358797338624, 357423255552, 356044120704, 354659934080,
  353270695680, 351876405504, 350477063552, 349072669824, 347663224320, 346248727040, 344829177984, 343404577152, 341974924544, 340540220160,
  339100464000, 337655656064, 336205796352, 334750884864, 333290921600, 331825906560, 330355839744, 328880721152, 327400550784, 325915328640,
  324425054720, 322929729024, 321429351552, 319923922304, 318413441280, 316897908480, 315377323904, 313851687552, 312320999424, 310785259520,
  309244467840, 307698624384, 306147729152, 304591782144, 303030783360, 301464732800, 299893630464, 298317476352, 296736270464, 295150012800,
  293558703360, 291962342144, 290360929152, 288754464384, 287142947840, 285526379520, 283904759424, 282278087552, 280646363904, 279009588480,
  277367761280, 275720882304, 274068951552, 272411969024, 270749934720, 269082848640, 267410710784, 265733521152, 264051279744, 262363986560,
  260671641600, 258974244864, 257271796352, 255564296064, 253851744000, 252134140160, 250411484544, 248683777152, 246951017984, 245213207040,
  243470344320, 241722429824, 239969463552, 238211445504, 236448375680, 234680254080, 232907080704, 231128855552, 229345578624, 227557249920,
  225763869440, 223965437184, 222161953152, 220353417344, 218539829760, 216721190400, 214897499264, 213068756352, 211234961664, 209396115200,
  207552216960, 205703266944, 203849265152, 201990211584, 200126106240, 198256949120, 196382740224, 194503479552, 192619167104, 190729802880,
  188835386880, 186935919104, 185031399552, 183121828224, 181207205120, 179287530240, 177362803584, 175433025152, 173498194944, 171558312960,
  169613379200, 167663393664, 165708356352, 163748267264, 161783126400, 159812933760, 157837689344, 155857393152, 153872045184, 151881645440,
  149886193920, 147885690624, 145880135552, 143869528704, 141853870080, 139833159680, 137807397504, 135776583552, 133740717824, 131699800320,
  129653831040, 127602809984, 125546737152, 123485612544, 121419436160, 119348208000, 117271928064, 115190596352, 113104212864, 111012777600,
  108916290560, 106814751744, 104708161152, 102596518784, 100479824640, 98358078720, 96231281024, 94099431552, 91962530304, 89820577280,
  87673572480, 85521515904, 83364407552, 81202247424, 79035035520, 76862771840, 74685456384, 72503089152, 70315670144, 68123199360,
  65925676800, 63723102464, 61515476352, 59302798464, 57085068800, 54862287360, 52634454144, 50401569152, 48163632384, 45920643840,
  43672603520, 41419511424, 39161367552, 36898171904, 34629924480, 32356625280, 30078274304, 27794871552, 25506417024, 23212910720,
  20914352640, 18610742784, 16302081152, 13988367744, 11669602560, 9345785600, 7016916864, 4682996352, 2344024064, 0]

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
[0, 334464525, 668209544, 1001235058, 1333541067, 1665127570, 1995994568, 2326142060, 2655570047, 2984278529,
  3312267505, 3639536976, 3966086941, 4291917401, 4617028355, 4941419804, 5265091747, 5588044185, 5910277117, 6231790544,
  6552584465, 6872658881, 7192013791, 7510649196, 7828565095, 8145761489, 8462238377, 8777995760, 9093033637, 9407352009,
  9720950876, 10033830237, 10345990093, 10657430444, 10968151289, 11278152629, 11587434464, 11895996793, 12203839617, 12510962936,
  12817366750, 13123051059, 13428015863, 13732261162, 14035786956, 14338593245, 14640680029, 14942047308, 15242695083, 15542623353,
  15841832118, 16140321378, 16438091134, 16735141385, 17031472132, 17327083374, 17621975112, 17916147345, 18209600074, 18502333299,
  18794347019, 19085641235, 19376215947, 19666071155, 19955206858, 20243623057, 20531319752, 20818296943, 21104554630, 21390092813,
  21674911492, 21959010667, 22242390338, 22525050505, 22806991167, 23088212325, 23368713979, 23648496129, 23927558775, 24205901917,
  24483525555, 24760429689, 25036614318, 25312079443, 25586825064, 25860851180, 26134157792, 26406744899, 26678612502, 26949760600,
  27220189194, 27489898283, 27758887867, 28027157946, 28294708520, 28561539589, 28827651153, 29093043212, 29357715766, 29621668814,
  29884902357, 30147416394, 30409210926, 30670285952, 30930641472, 31190277486, 31449193994, 31707390996, 31964868491, 32221626480,
  32477664963, 32732983939, 32987583408, 33241463371, 33494623827, 33747064776, 33998786218, 34249788153, 34500070581, 34749633502,
  34998476915, 35246600821, 35494005220, 35740690111, 35986655495, 36231901371, 36476427740, 36720234601, 36963321955, 37205689801,
  37447338140, 37688266971, 37928476295, 38167966111, 38406736420, 38644787222, 38882118517, 39118730304, 39354622584, 39589795357,
  39824248623, 40057982383, 40290996636, 40523291382, 40754866622, 40985722356, 41215858584, 41445275306, 41673972522, 41901950233,
  42129208439, 42355747140, 42581566336, 42806666028, 43031046215, 43254706898, 43477648077, 43699869753, 43921371926, 44142154596,
  44362217763, 44581561428, 44800185590, 45018090251, 45235275410, 45451741067, 45667487223, 45882513878, 46096821033, 46310408687,
  46523276841, 46735425495, 46946854649, 47157564303, 47367554457, 47576825112, 47785376268, 47993207924, 48200320081, 48406712739,
  48612385898, 48817339558, 49021573719, 49225088381, 49427883544, 49629959207, 49831315371, 50031952036, 50231869201, 50431066866,
  50629545031, 50827303696, 51024342860, 51220662524, 51416262687, 51611143348, 51805304508, 51998746166, 52191468321, 52383470974,
  52574754123, 52765317769, 52955161911, 53144286548, 53332691680, 53520377307, 53707343428, 53893590042, 54079117149, 54263924748,
  54448012839, 54631381421, 54814030494, 54995960057, 55177170110, 55357660652, 55537431682, 55716483200, 55894815206, 56072427699,
  56249320678, 56425494143, 56600948093, 56775682528, 56949697448, 57122992852, 57295568739, 57467425110, 57638561963, 57808979299,
  57978677117, 58147655417, 58315914199, 58483453463, 58650273208, 58816373434, 58981754141, 59146415330, 59310357000, 59473579151,
  59636081783, 59797864897, 59958928493, 60119272571, 60278897131, 60437802174, 60595987700, 60753453709, 60910200202, 61066227180,
  61221534643, 61376122592, 61529991028, 61683139952, 61835569364, 61987279265, 62138269657, 62288540540, 62438091915, 62586923784,
  62735036148, 62882429008, 63029102365, 63175056221, 63320290577, 63464805434, 63608600794, 63751676658, 63894033028, 64035669905,
  64176587291, 64316785187, 64456263595, 64595022517, 64733061954, 64870381907, 65006982378, 65142863369, 65278024881, 65412466915,
  65546189473, 65679192556, 65811476165, 65943040301, 66073884965, 66204010159, 66333415883, 66462102137, 66590068923, 66717316240,
  66843844089, 66969652470, 67094741382, 67219110826, 67342760801, 67465691306, 67587902341, 67709393904, 67830165995, 67950218612,
  68069551754, 68188165419, 68306059606, 68423234312, 68539689536, 68655425275, 68770441528, 68884738291, 68998315562, 69111173339,
  69223311619, 69334730398, 69445429674, 69555409444, 69664669705, 69773210454, 69881031687, 69988133401, 70094515593, 70200178260,
  70305121398, 70409345005, 70512849076, 70615633609, 70717698600, 70819044046, 70919669945, 71019576293, 71118763087, 71217230324,
  71314978001, 71412006116, 71508314666, 71603903649, 71698773062, 71792922903, 71886353171, 71979063863, 72071054978, 72162326515,
  72252878472, 72342710848, 72431823643, 72520216856, 72607890486, 72694844534, 72781079000, 72866593884, 72951389186, 73035464908,
  73118821051, 73201457616, 73283374605, 73364572020, 73445049863, 73524808137, 73603846844, 73682165988, 73759765572, 73836645600,
  73912806076, 73988247004, 74062968388, 74136970233, 74210252544, 74282815327, 74354658587, 74425782330, 74496186562, 74565871289,
  74634836518, 74703082255, 74770608507, 74837415282, 74903502587, 74968870429, 75033518815, 75097447754, 75160657253, 75223147320,
  75284917963, 75345969191, 75406301011, 75465913431, 75524806460, 75582980105, 75640434375, 75697169277, 75753184819, 75808481009,
  75863057854, 75916915361, 75970053537, 76022472389, 76074171922, 76125152143, 76175413057, 76224954669, 76273776983, 76321880004,
  76369263734, 76415928176, 76461873331, 76507099200, 76551605783, 76595393079, 76638461086, 76680809801, 76722439220, 76763349336,
  76803540143, 76843011632, 76881763792, 76919796612, 76957110077, 76993704173, 77029578884, 77064734192, 77099170078, 77132886522,
  77165883505, 77198161006, 77229719003, 77260557474, 77290676397, 77320075750, 77348755510, 77376715655, 77403956162, 77430477009,
  77456278175, 77481359638, 77505721376, 77529363369, 77552285597, 77574488041, 77595970682, 77616733502, 77636776485, 77656099614,
  77674702875, 77692586253, 77709749735, 77726193310, 77741916966, 77756920695, 77771204488, 77784768338, 77797612239, 77809736187,
  77821140178, 77831824211, 77841788286, 77851032404, 77859556567, 77867360780, 77874445048, 77880809378, 77886453779, 77891378261,
  77895582836, 77899067517, 77901832318, 77903877256, 77905202348, 77905807614, 77905693074, 77904858749, 77903304663, 77901030841,
  77898037308, 77894324092, 77889891221, 77884738724, 77878866632, 77872274976, 77864963789, 77856933105, 77848182958, 77838713383,
  77828524416, 77817616095, 77805988456, 77793641538, 77780575380, 77766790020, 77752285498, 77737061853, 77721119126, 77704457356,
  77687076583, 77668976847, 77650158188, 77630620645, 77610364256, 77589389061, 77567695097, 77545282401, 77522151009, 77498300957,
  77473732278, 77448445006, 77422439172, 77395714806, 77368271937, 77340110591, 77311230792, 77281632563, 77251315924, 77220280893,
  77188527485, 77156055712, 77122865583, 77088957104, 77054330278, 77018985104, 76982921577, 76946139687, 76908639422, 76870420764,
  76831483690, 76791828172, 76751454178, 76710361668, 76668550598, 76626020916, 76582772565, 76538805480, 76494119589, 76448714812,
  76402591060, 76355748237, 76308186236, 76259904942, 76210904228, 76161183956, 76110743978, 76059584133, 76007704246, 75955104128,
  75901783575, 75847742367, 75792980266, 75737497051, 75681292520, 75624366489, 75566718789, 75508349268, 75449257789, 75389444237,
  75328908506, 75267650505, 75205670158, 75142967402, 75079542190, 75015394486, 74950524267, 74884931524, 74818616259, 74751578486,
  74683818229, 74615335525, 74546130420, 74476202971, 74405553245, 74334181317, 74262087272, 74189271204, 74115733215, 74041473415,
  73966491922, 73890788860, 73814364361, 73737218563, 73659351611, 73580763655, 73501454852, 73421425362, 73340675351, 73259204989,
  73177014450, 73094103912, 73010473557, 72926123575, 72841054167, 72755265537, 72668757889, 72581531430, 72493586364, 72404922899,
  72315541240, 72225441592, 72134624165, 72043089167, 71950836804, 71857867280, 71764180795, 71669777547, 71574657730, 71478821536,
  71382269152, 71285000762, 71187016543, 71088316669, 70988901307, 70888770620, 70787924765, 70686363891, 70584088144, 70481097663,
  70377392579, 70272973015, 70167839084, 70061990891, 69955428530, 69848152087, 69740161636, 69631457240, 69522038950, 69411906806,
  69301060836, 69189501054, 69077227461, 68964240045, 68850538780, 68736123624, 68620994518, 68505151389, 68388594145, 68271322677,
  68153336858, 68034636542, 67915221563, 67795091736, 67674246853, 67552686685, 67430410980, 67307419463, 67183711834, 67059287767,
  66934146910, 66808288884, 66681713280, 66554419661, 66426407558, 66297676472, 66168225868, 66038055177, 65907163793, 65775551071,
  65643216327, 65510158833, 65376377819, 65241872467, 65106641912, 64970685238, 64834001473, 64696589588, 64558448495, 64419577040,
  64279974000, 64139638079, 63998567903, 63856762013, 63714218857, 63570936785, 63426914035, 63282148726, 63136638840, 62990382209,
  62843376488, 62695619122, 62547112234, 62397857993, 62247858446, 62097115479, 61945631025, 61793406980, 61640445923, 61486749073,
  61332318256, 61177155261, 61021261840, 60864639708, 60707290542, 60549215982, 60390417631, 60230897009, 60070655644, 59909695026,
  59748016607, 59585621802, 59422511988, 59258688456, 59094152506, 58928905402, 58762948367, 58596282587, 58428909159, 58260829191,
  58092043752, 57922553872, 57752360541, 57581464710, 57409867290, 57237569150, 57064571068, 56890873833, 56716478193, 56541384857,
  56365594490, 56189107715, 56011925790, 55834050488, 55655482173, 55476221282, 55296268090, 55115622830, 54934285807, 54752257162,
  54569536990, 54386126071, 54202024401, 54017231928, 53831748553, 53645574126, 53458708450, 53271151278, 53082902442, 52893961592,
  52704328325, 52514002184, 52322982797, 52131269599, 51938861967, 51745759366, 51551961059, 51357466692, 51162275553, 50966386719,
  50769799205, 50572511961, 50374523873, 50175833920, 49976440853, 49776343351, 49575540024, 49374029409, 49171810140, 48968880601,
  48765239096, 48560883850, 48355813267, 48150025540, 47943518374, 47736289801, 47528337667, 47319659548, 47110253238, 46900116084,
  46689245727, 46477639254, 46265293937, 46052206847, 45838374918, 45623794986, 45408463723, 45192377632, 44975533097, 44757926348,
  44539553455, 44320410336, 44100492693, 43879796228, 43658316253, 43436047869, 43212985957, 42989125163, 42764459880, 42538984239,
  42312692080, 42085576941, 41857632031, 41628850292, 41399224168, 41168745684, 40937406413, 40705197426, 40472109242, 40238131773,
  40003254251, 39767465178, 39530752136, 39293101718, 39054499375, 38814929209, 38574373734, 38332813509, 38090226690, 37846588366,
  37601868841, 37356673667, 37111010767, 36864866762, 36618222668, 36371086426, 36123455155, 35875419551, 35626805313, 35377692728,
  35128078783, 34877960426, 34627334562, 34376198052, 34124547715, 33872380324, 33619686704, 33366469443, 33112725173, 32858450476,
  32603641885, 32348295881, 32092402701, 31835964918, 31578978851, 31321440774, 31063346879, 30804686843, 30545463227, 30285672066,
  30025309304, 29764370833, 29502852478, 29240749995, 28978059069, 28714768385, 28450880416, 28186390624, 27921294390, 27655587015,
  27389263716, 27122407400, 26855086445, 26587119513, 26318516216, 26049256275, 25779334190, 25508759748, 25237511861, 24965584735,
  24693067487, 24419858925, 24145952868, 23871343040, 23596023004, 23319986203, 23043225961, 22765752575, 22487541882, 22208586761,
  21928879896, 21648431842, 21367216919, 21085227336, 20802473802, 20518929379, 20234643260, 19949568586, 19663677101, 19376959800,
  19089407405, 18801010420, 18511779955, 18221685099, 17930715571, 17638860829, 17346109994, 17052474376, 16757919962, 16462434896,
  16166006989, 15868657982, 15570358726, 15271043838, 14970753867, 14669462339, 14367132140, 14063789129, 13759373146, 13453919615,
  13147354141, 12839697925, 12530922175, 12221006068, 11909933695, 11597680782, 11284221851, 10969538006, 10653605612, 10336400169,
  10017897953, 9698066653, 9376902233, 9054349362, 8730376211, 8404949222, 8078032661, 7749588333, 7419576458, 7087953482,
  6754673978, 6419688609, 6082955927, 5744404070, 5403971238, 5061590403, 4717188044, 4370683471, 4021988258, 3671003844,
  3317624669, 2961719638, 2603147787, 2241747012, 1877327728, 1509667415, 1138494411, 763476939, 384194532, 0]

private def eVec130 : List Nat :=
[0, 4213515, 8422776, 12627737, 16828355, 21024584, 25216379, 29403697, 33586494, 37764723,
  41938343, 46107308, 50271574, 54431098, 58585836, 62735745, 66880780, 71020898, 75156056, 79286210,
  83411318, 87531336, 91646222, 95755932, 99860424, 103959655, 108053582, 112142163, 116225357, 120303119,
  124375409, 128442185, 132503404, 136559024, 140609004, 144653303, 148691878, 152724689, 156751694, 160772853,
  164788123, 168797464, 172800835, 176798195, 180789505, 184774723, 188753808, 192726722, 196693423, 200653871,
  204608027, 208555850, 212497302, 216432341, 220360930, 224283028, 228198596, 232107595, 236009987, 239905731,
  243794790, 247677125, 251552697, 255421467, 259283397, 263138450, 266986587, 270827770, 274661961, 278489123,
  282309217, 286122207, 289928055, 293726724, 297518176, 301302375, 305079283, 308848865, 312611083, 316365900,
  320113281, 323853189, 327585588, 331310443, 335027716, 338737372, 342439376, 346133692, 349820284, 353499118,
  357170158, 360833370, 364488717, 368136166, 371775682, 375407230, 379030777, 382646286, 386253726, 389853061,
  393444257, 397027281, 400602100, 404168679, 407726986, 411276987, 414818648, 418351938, 421876823, 425393271,
  428901248, 432400723, 435891663, 439374036, 442847810, 446312953, 449769433, 453217218, 456656278, 460086580,
  463508093, 466920787, 470324629, 473719590, 477105639, 480482745, 483850877, 487210005, 490560100, 493901130,
  497233067, 500555880, 503869540, 507174016, 510469281, 513755304, 517032057, 520299510, 523557635, 526806403,
  530045786, 533275754, 536496280, 539707336, 542908894, 546100926, 549283403, 552456299, 555619587, 558773238,
  561917226, 565051523, 568176103, 571290939, 574396005, 577491274, 580576719, 583652315, 586718035, 589773854,
  592819745, 595855684, 598881645, 601897602, 604903530, 607899404, 610885200, 613860892, 616826456, 619781868,
  622727102, 625662136, 628586944, 631501504, 634405790, 637299780, 640183451, 643056778, 645919739, 648772310,
  651614469, 654446193, 657267460, 660078246, 662878530, 665668289, 668447501, 671216145, 673974199, 676721641,
  679458449, 682184603, 684900081, 687604863, 690298926, 692982251, 695654818, 698316604, 700967592, 703607759,
  706237087, 708855554, 711463143, 714059833, 716645604, 719220438, 721784315, 724337216, 726879123, 729410017,
  731929879, 734438691, 736936435, 739423093, 741898646, 744363077, 746816369, 749258503, 751689462, 754109230,
  756517789, 758915123, 761301214, 763676046, 766039602, 768391867, 770732823, 773062456, 775380748, 777687686,
  779983252, 782267431, 784540208, 786801569, 789051498, 791289980, 793517000, 795732544, 797936599, 800129148,
  802310179, 804479677, 806637629, 808784021, 810918839, 813042071, 815153703, 817253721, 819342113, 821418867,
  823483970, 825537408, 827579171, 829609245, 831627620, 833634282, 835629220, 837612423, 839583880, 841543578,
  843491508, 845427657, 847352015, 849264572, 851165317, 853054240, 854931329, 856796577, 858649971, 860491503,
  862321163, 864138942, 865944830, 867738818, 869520896, 871291057, 873049291, 874795590, 876529945, 878252348,
  879962791, 881661266, 883347765, 885022280, 886684803, 888335328, 889973847, 891600353, 893214839, 894817297,
  896407722, 897986107, 899552445, 901106731, 902648958, 904179119, 905697210, 907203225, 908697158, 910179003,
  911648756, 913106411, 914551964, 915985410, 917406743, 918815961, 920213057, 921598028, 922970870, 924331580,
  925680152, 927016584, 928340872, 929653013, 930953003, 932240840, 933516520, 934780041, 936031401, 937270596,
  938497624, 939712484, 940915173, 942105689, 943284031, 944450197, 945604185, 946745995, 947875624, 948993073,
  950098339, 951191423, 952272323, 953341040, 954397573, 955441922, 956474086, 957494067, 958501864, 959497477,
  960480908, 961452156, 962411223, 963358110, 964292817, 965215347, 966125700, 967023878, 967909883, 968783717,
  969645381, 970494878, 971332209, 972157378, 972970387, 973771238, 974559935, 975336480, 976100877, 976853128,
  977593237, 978321208, 979037044, 979740749, 980432327, 981111782, 981779119, 982434341, 983077453, 983708460,
  984327366, 984934177, 985528897, 986111532, 986682087, 987240567, 987786977, 988321325, 988843615, 989353854,
  989852047, 990338201, 990812322, 991274417, 991724492, 992162554, 992588611, 993002668, 993404734, 993794815,
  994172920, 994539054, 994893228, 995235447, 995565720, 995884055, 996190461, 996484945, 996767517, 997038184,
  997296955, 997543840, 997778846, 998001984, 998213263, 998412691, 998600279, 998776035, 998939970, 999092093,
  999232414, 999360944, 999477692, 999582669, 999675886, 999757352, 999827079, 999885076, 999931356, 999965929,
  999988807, 1000000000, 999999520, 999987379, 999963588, 999928159, 999881103, 999822434, 999752163, 999670302,
  999576864, 999471862, 999355307, 999227214, 999087594, 998936461, 998773828, 998599709, 998414116, 998217064,
  998008566, 997788636, 997557287, 997314535, 997060393, 996794875, 996517996, 996229771, 995930214, 995619340,
  995297165, 994963702, 994618968, 994262978, 993895747, 993517291, 993127625, 992726766, 992314729, 991891530,
  991457186, 991011713, 990555127, 990087445, 989608684, 989118860, 988617990, 988106092, 987583182, 987049278,
  986504397, 985948556, 985381774, 984804068, 984215455, 983615954, 983005583, 982384359, 981752302, 981109429,
  980455759, 979791311, 979116103, 978430154, 977733483, 977026109, 976308051, 975579328, 974839960, 974089965,
  973329365, 972558177, 971776422, 970984120, 970181290, 969367952, 968544128, 967709835, 966865096, 966009930,
  965144358, 964268400, 963382078, 962485410, 961578420, 960661126, 959733551, 958795715, 957847639, 956889345,
  955920854, 954942188, 953953367, 952954413, 951945349, 950926194, 949896972, 948857705, 947808413, 946749119,
  945679845, 944600614, 943511446, 942412365, 941303393, 940184553, 939055866, 937917355, 936769043, 935610952,
  934443106, 933265526, 932078236, 930881259, 929674616, 928458333, 927232431, 925996933, 924751863, 923497244,
  922233099, 920959452, 919676325, 918383743, 917081729, 915770306, 914449500, 913119335, 911779835, 910431024,
  909072928, 907705571, 906328979, 904943177, 903548191, 902144046, 900730768, 899308383, 897876917, 896436396,
  894986847, 893528297, 892060771, 890584296, 889098900, 887604609, 886101451, 884589452, 883068640, 881539043,
  880000687, 878453601, 876897812, 875333348, 873760237, 872178506, 870588185, 868989300, 867381880, 865765954,
  864141550, 862508695, 860867420, 859217751, 857559718, 855893350, 854218675, 852535721, 850844519, 849145095,
  847437481, 845721703, 843997792, 842265776, 840525685, 838777547, 837021391, 835257248, 833485145, 831705112,
  829917179, 828121374, 826317726, 824506266, 822687022, 820860024, 819025301, 817182881, 815332796, 813475073,
  811609742, 809736833, 807856375, 805968397, 804072928, 802169998, 800259636, 798341871, 796416733, 794484251,
  792544454, 790597372, 788643033, 786681467, 784712702, 782736769, 780753697, 778763513, 776766249, 774761932,
  772750591, 770732256, 768706956, 766674719, 764635574, 762589551, 760536678, 758476984, 756410498, 754337248,
  752257263, 750170572, 748077204, 745977186, 743870548, 741757318, 739637524, 737511195, 735378359, 733239044,
  731093279, 728941091, 726782510, 724617562, 722446277, 720268681, 718084803, 715894671, 713698312, 711495755,
  709287027, 707072155, 704851167, 702624091, 700390954, 698151783, 695906606, 693655450, 691398342, 689135310,
  686866380, 684591579, 682310953, 680024547, 677732404, 675434569, 673131085, 670821997, 668507347, 666187179,
  663861534, 661530454, 659193982, 656852159, 654505026, 652152623, 649794993, 647432174, 645064206, 642691130,
  640312985, 637929808, 635541640, 633148519, 630750482, 628347568, 625939814, 623527257, 621109934, 618687883,
  616261138, 613829737, 611393715, 608953107, 606507950, 604058277, 601604124, 599145526, 596682516, 594215128,
  591743396, 589267353, 586787033, 584302469, 581813692, 579320736, 576823633, 574322414, 571817112, 569307757,
  566794381, 564277015, 561755689, 559230434, 556701280, 554168257, 551631395, 549090723, 546546271, 543998068,
  541446143, 538890524, 536331239, 533768318, 531201787, 528631675, 526058009, 523480816, 520900124, 518315960,
  515728350, 513137321, 510542898, 507945109, 505343979, 502739534, 500131799, 497520800, 494906561, 492289108,
  489668465, 487044657, 484417708, 481787643, 479154485, 476518258, 473878986, 471236692, 468591399, 465943131,
  463291910, 460637760, 457980702, 455320758, 452657953, 449992306, 447323840, 444652577, 441978539, 439301745,
  436622219, 433939981, 431255051, 428567450, 425877200, 423184320, 420488830, 417790751, 415090102, 412386904,
  409681176, 406972937, 404262206, 401549004, 398833348, 396115258, 393394753, 390671850, 387946570, 385218928,
  382488945, 379756638, 377022024, 374285123, 371545950, 368804524, 366060861, 363314980, 360566898, 357816630,
  355064195, 352311760, 349559325, 346806890, 344054455, 341302020, 338549585, 335797150, 333044715, 330292280,
  327539845, 324787410, 322034975, 319282540, 316530105, 313777670, 311025235, 308272800, 305520365, 302767930,
  300015495, 297263060, 294510625, 291758190, 289005755, 286253320, 283500885, 280748450, 277996015, 275243580,
  272491145, 269738710, 266986275, 264233840, 261481405, 258728970, 255976535, 253224100, 250471665, 247719230,
  244966795, 242214360, 239461925, 236709490, 233957055, 231204620, 228452185, 225699750, 222947315, 220194880,
  217442444, 214690008, 211937572, 209185136, 206432700, 203680264, 200927828, 198175392, 195422956, 192670520,
  189918084, 187165648, 184413212, 181660776, 178908340, 176155904, 173403468, 170651032, 167898596, 165146160,
  162393724, 159641288, 156888852, 154136416, 151383980, 148631544, 145879108, 143126672, 140374236, 137621800,
  134869364, 132116928, 129364492, 126612056, 123859620, 121107184, 118354748, 115602312, 112849876, 110097440,
  107345004, 104592568, 101840132, 99087696, 96335260, 93582824, 90830388, 88077952, 85325516, 82573080,
  79820644, 77068208, 74315772, 71563336, 68810900, 66058464, 63306028, 60553592, 57801156, 55048720,
  52296284, 49543848, 46791412, 44038976, 41286540, 38534104, 35781668, 33029232, 30276796, 27524360,
  24771924, 22019488, 19267052, 16514616, 13762180, 11009744, 8257308, 5504872, 2752436, 0]

private def u130 : List Nat :=
[0, 334464526, 668209545, 1001235059, 1333541068, 1665127571, 1995994569, 2326142061, 2655570048, 2984278530,
  3312267506, 3639536978, 3966086943, 4291917403, 4617028357, 4941419806, 5265091749, 5588044187, 5910277119, 6231790546,
  6552584467, 6872658884, 7192013794, 7510649199, 7828565098, 8145761492, 8462238380, 8777995763, 9093033640, 9407352012,
  9720950879, 10033830240, 10345990097, 10657430448, 10968151293, 11278152633, 11587434468, 11895996797, 12203839621, 12510962940,
  12817366754, 13123051063, 13428015867, 13732261167, 14035786961, 14338593250, 14640680034, 14942047313, 15242695088, 15542623358,
  15841832123, 16140321383, 16438091139, 16735141390, 17031472138, 17327083380, 17621975118, 17916147351, 18209600080, 18502333305,
  18794347025, 19085641241, 19376215953, 19666071161, 19955206864, 20243623064, 20531319759, 20818296950, 21104554637, 21390092820,
  21674911499, 21959010674, 22242390345, 22525050512, 22806991174, 23088212332, 23368713987, 23648496137, 23927558783, 24205901925,
  24483525563, 24760429697, 25036614326, 25312079451, 25586825072, 25860851188, 26134157800, 26406744907, 26678612511, 26949760609,
  27220189203, 27489898292, 27758887876, 28027157955, 28294708529, 28561539598, 28827651162, 29093043221, 29357715775, 29621668823,
  29884902367, 30147416404, 30409210936, 30670285962, 30930641482, 31190277496, 31449194004, 31707391006, 31964868501, 32221626490,
  32477664973, 32732983949, 32987583419, 33241463382, 33494623838, 33747064787, 33998786229, 34249788164, 34500070592, 34749633513,
  34998476926, 35246600832, 35494005231, 35740690122, 35986655506, 36231901383, 36476427752, 36720234613, 36963321967, 37205689813,
  37447338152, 37688266983, 37928476307, 38167966123, 38406736432, 38644787234, 38882118529, 39118730316, 39354622597, 39589795370,
  39824248636, 40057982396, 40290996649, 40523291395, 40754866635, 40985722369, 41215858597, 41445275319, 41673972535, 41901950246,
  42129208452, 42355747153, 42581566350, 42806666042, 43031046229, 43254706912, 43477648091, 43699869767, 43921371940, 44142154610,
  44362217777, 44581561442, 44800185604, 45018090265, 45235275424, 45451741081, 45667487238, 45882513893, 46096821048, 46310408702,
  46523276856, 46735425510, 46946854664, 47157564318, 47367554472, 47576825127, 47785376283, 47993207939, 48200320096, 48406712754,
  48612385913, 48817339574, 49021573735, 49225088397, 49427883560, 49629959223, 49831315387, 50031952052, 50231869217, 50431066882,
  50629545047, 50827303712, 51024342876, 51220662540, 51416262703, 51611143364, 51805304525, 51998746183, 52191468338, 52383470991,
  52574754140, 52765317786, 52955161928, 53144286565, 53332691697, 53520377324, 53707343445, 53893590059, 54079117166, 54263924765,
  54448012856, 54631381438, 54814030511, 54995960075, 55177170128, 55357660670, 55537431700, 55716483218, 55894815224, 56072427717,
  56249320696, 56425494161, 56600948111, 56775682546, 56949697466, 57122992870, 57295568757, 57467425128, 57638561981, 57808979317,
  57978677135, 58147655435, 58315914218, 58483453482, 58650273227, 58816373453, 58981754160, 59146415349, 59310357019, 59473579170,
  59636081802, 59797864916, 59958928512, 60119272590, 60278897150, 60437802193, 60595987719, 60753453728, 60910200221, 61066227199,
  61221534662, 61376122611, 61529991048, 61683139972, 61835569384, 61987279285, 62138269677, 62288540560, 62438091935, 62586923804,
  62735036168, 62882429028, 63029102385, 63175056241, 63320290597, 63464805454, 63608600814, 63751676678, 63894033048, 64035669925,
  64176587311, 64316785207, 64456263615, 64595022537, 64733061974, 64870381928, 65006982399, 65142863390, 65278024902, 65412466936,
  65546189494, 65679192577, 65811476186, 65943040322, 66073884986, 66204010180, 66333415904, 66462102158, 66590068944, 66717316261,
  66843844110, 66969652491, 67094741403, 67219110847, 67342760822, 67465691327, 67587902362, 67709393925, 67830166016, 67950218633,
  68069551775, 68188165441, 68306059628, 68423234334, 68539689558, 68655425297, 68770441550, 68884738313, 68998315584, 69111173361,
  69223311641, 69334730420, 69445429696, 69555409466, 69664669727, 69773210476, 69881031709, 69988133423, 70094515615, 70200178282,
  70305121420, 70409345027, 70512849098, 70615633631, 70717698622, 70819044068, 70919669967, 71019576315, 71118763109, 71217230346,
  71314978023, 71412006138, 71508314688, 71603903671, 71698773084, 71792922925, 71886353193, 71979063886, 72071055001, 72162326538,
  72252878495, 72342710871, 72431823666, 72520216879, 72607890509, 72694844557, 72781079023, 72866593907, 72951389209, 73035464931,
  73118821074, 73201457639, 73283374628, 73364572043, 73445049886, 73524808160, 73603846867, 73682166011, 73759765595, 73836645623,
  73912806099, 73988247027, 74062968411, 74136970256, 74210252567, 74282815350, 74354658610, 74425782353, 74496186585, 74565871312,
  74634836541, 74703082278, 74770608530, 74837415305, 74903502610, 74968870452, 75033518838, 75097447777, 75160657276, 75223147343,
  75284917986, 75345969214, 75406301034, 75465913454, 75524806483, 75582980128, 75640434398, 75697169300, 75753184842, 75808481032,
  75863057877, 75916915384, 75970053560, 76022472412, 76074171945, 76125152166, 76175413080, 76224954692, 76273777006, 76321880027,
  76369263757, 76415928199, 76461873354, 76507099223, 76551605806, 76595393102, 76638461109, 76680809824, 76722439243, 76763349359,
  76803540166, 76843011655, 76881763815, 76919796635, 76957110100, 76993704196, 77029578907, 77064734215, 77099170101, 77132886545,
  77165883528, 77198161029, 77229719026, 77260557497, 77290676420, 77320075773, 77348755533, 77376715678, 77403956185, 77430477032,
  77456278198, 77481359661, 77505721399, 77529363392, 77552285620, 77574488064, 77595970705, 77616733525, 77636776508, 77656099637,
  77674702898, 77692586276, 77709749758, 77726193333, 77741916989, 77756920718, 77771204511, 77784768361, 77797612262, 77809736210,
  77821140201, 77831824234, 77841788309, 77851032427, 77859556590, 77867360803, 77874445071, 77880809401, 77886453802, 77891378284,
  77895582859, 77899067540, 77901832341, 77903877279, 77905202371, 77905807637, 77905693097, 77904858772, 77903304686, 77901030864,
  77898037331, 77894324115, 77889891244, 77884738747, 77878866655, 77872274999, 77864963812, 77856933128, 77848182981, 77838713406,
  77828524439, 77817616118, 77805988479, 77793641561, 77780575403, 77766790043, 77752285521, 77737061876, 77721119149, 77704457379,
  77687076606, 77668976870, 77650158211, 77630620668, 77610364279, 77589389084, 77567695120, 77545282424, 77522151032, 77498300980,
  77473732301, 77448445029, 77422439195, 77395714829, 77368271960, 77340110614, 77311230815, 77281632586, 77251315947, 77220280916,
  77188527507, 77156055734, 77122865605, 77088957126, 77054330300, 77018985126, 76982921599, 76946139709, 76908639444, 76870420786,
  76831483712, 76791828194, 76751454200, 76710361690, 76668550620, 76626020938, 76582772587, 76538805502, 76494119611, 76448714834,
  76402591082, 76355748259, 76308186258, 76259904964, 76210904250, 76161183978, 76110744000, 76059584155, 76007704268, 75955104150,
  75901783597, 75847742389, 75792980288, 75737497073, 75681292542, 75624366511, 75566718811, 75508349290, 75449257810, 75389444258,
  75328908527, 75267650526, 75205670179, 75142967423, 75079542211, 75015394507, 74950524288, 74884931545, 74818616280, 74751578507,
  74683818250, 74615335546, 74546130441, 74476202992, 74405553266, 74334181338, 74262087293, 74189271225, 74115733236, 74041473436,
  73966491943, 73890788881, 73814364382, 73737218584, 73659351632, 73580763676, 73501454873, 73421425382, 73340675371, 73259205009,
  73177014470, 73094103932, 73010473577, 72926123595, 72841054187, 72755265557, 72668757909, 72581531450, 72493586384, 72404922919,
  72315541260, 72225441612, 72134624185, 72043089187, 71950836824, 71857867300, 71764180815, 71669777567, 71574657750, 71478821556,
  71382269172, 71285000782, 71187016563, 71088316688, 70988901326, 70888770639, 70787924784, 70686363910, 70584088163, 70481097682,
  70377392598, 70272973034, 70167839103, 70061990910, 69955428549, 69848152106, 69740161655, 69631457259, 69522038969, 69411906825,
  69301060855, 69189501073, 69077227480, 68964240064, 68850538799, 68736123643, 68620994536, 68505151407, 68388594163, 68271322695,
  68153336876, 68034636560, 67915221581, 67795091754, 67674246871, 67552686703, 67430410998, 67307419481, 67183711852, 67059287785,
  66934146928, 66808288902, 66681713298, 66554419679, 66426407576, 66297676490, 66168225886, 66038055194, 65907163810, 65775551088,
  65643216344, 65510158850, 65376377836, 65241872484, 65106641929, 64970685255, 64834001490, 64696589605, 64558448512, 64419577057,
  64279974017, 64139638096, 63998567920, 63856762030, 63714218874, 63570936802, 63426914052, 63282148742, 63136638856, 62990382225,
  62843376504, 62695619138, 62547112250, 62397858009, 62247858462, 62097115495, 61945631041, 61793406996, 61640445939, 61486749089,
  61332318272, 61177155277, 61021261856, 60864639724, 60707290558, 60549215997, 60390417646, 60230897024, 60070655659, 59909695041,
  59748016622, 59585621817, 59422512003, 59258688471, 59094152521, 58928905417, 58762948382, 58596282602, 58428909174, 58260829206,
  58092043767, 57922553887, 57752360556, 57581464725, 57409867304, 57237569164, 57064571082, 56890873847, 56716478207, 56541384871,
  56365594504, 56189107729, 56011925804, 55834050502, 55655482187, 55476221296, 55296268104, 55115622844, 54934285821, 54752257176,
  54569537004, 54386126084, 54202024414, 54017231941, 53831748566, 53645574139, 53458708463, 53271151291, 53082902455, 52893961605,
  52704328338, 52514002197, 52322982810, 52131269612, 51938861980, 51745759379, 51551961072, 51357466705, 51162275565, 50966386731,
  50769799217, 50572511973, 50374523885, 50175833932, 49976440865, 49776343363, 49575540036, 49374029421, 49171810152, 48968880613,
  48765239108, 48560883862, 48355813279, 48150025552, 47943518386, 47736289812, 47528337678, 47319659559, 47110253249, 46900116095,
  46689245738, 46477639265, 46265293948, 46052206858, 45838374929, 45623794997, 45408463734, 45192377643, 44975533108, 44757926359,
  44539553466, 44320410346, 44100492703, 43879796238, 43658316263, 43436047879, 43212985967, 42989125173, 42764459890, 42538984249,
  42312692090, 42085576951, 41857632041, 41628850302, 41399224178, 41168745694, 40937406423, 40705197435, 40472109251, 40238131782,
  40003254260, 39767465187, 39530752145, 39293101727, 39054499384, 38814929218, 38574373743, 38332813518, 38090226699, 37846588375,
  37601868850, 37356673676, 37111010776, 36864866770, 36618222676, 36371086434, 36123455163, 35875419559, 35626805321, 35377692736,
  35128078791, 34877960434, 34627334570, 34376198060, 34124547723, 33872380332, 33619686712, 33366469451, 33112725181, 32858450483,
  32603641892, 32348295888, 32092402708, 31835964925, 31578978858, 31321440781, 31063346886, 30804686850, 30545463234, 30285672073,
  30025309311, 29764370840, 29502852485, 29240750002, 28978059076, 28714768391, 28450880422, 28186390630, 27921294396, 27655587021,
  27389263722, 27122407406, 26855086451, 26587119519, 26318516222, 26049256281, 25779334196, 25508759754, 25237511867, 24965584741,
  24693067493, 24419858930, 24145952873, 23871343045, 23596023009, 23319986208, 23043225966, 22765752580, 22487541887, 22208586766,
  21928879901, 21648431847, 21367216924, 21085227341, 20802473807, 20518929384, 20234643264, 19949568590, 19663677105, 19376959804,
  19089407409, 18801010424, 18511779959, 18221685103, 17930715575, 17638860833, 17346109998, 17052474380, 16757919966, 16462434900,
  16166006993, 15868657986, 15570358729, 15271043841, 14970753870, 14669462342, 14367132143, 14063789132, 13759373149, 13453919618,
  13147354144, 12839697928, 12530922178, 12221006071, 11909933698, 11597680785, 11284221854, 10969538009, 10653605614, 10336400171,
  10017897955, 9698066655, 9376902235, 9054349364, 8730376213, 8404949224, 8078032663, 7749588335, 7419576460, 7087953484,
  6754673980, 6419688611, 6082955929, 5744404072, 5403971239, 5061590404, 4717188045, 4370683472, 4021988259, 3671003845,
  3317624670, 2961719639, 2603147788, 2241747013, 1877327729, 1509667416, 1138494412, 763476940, 384194533, 0]

private def c170_m0 : List Nat :=
[0, 283987759, 567370612, 850148496, 1132321349, 1413889108, 1694851710, 1975209093, 2254961195, 2534107955,
  2812649310, 3090585200, 3367915563, 3644640338, 3920759464, 4196272881, 4471180528, 4745482345, 5019178272, 5292268249,
  5564752216, 5836630115, 6107901885, 6378567468, 6648626806, 6918079839, 7186926510, 7455166760, 7722800531, 7989827766,
  8256248407, 8522062397, 8787269679, 9051870196, 9315863891, 9579250708, 9842030591, 10104203484, 10365769332, 10626728078,
  10887079668, 11146824047, 11405961159, 11664490950, 11922413366, 12179728353, 12436435857, 12692535824, 12948028201, 13202912934,
  13457189971, 13710859258, 13963920744, 14216374375, 14468220100, 14719457867, 14970087624, 15220109320, 15469522904, 15718328325,
  15966525532, 16214114474, 16461095101, 16707467363, 16953231211, 17198386594, 17442933463, 17686871769, 17930201463, 18172922496,
  18415034820, 18656538386, 18897433146, 19137719052, 19377396056, 19616464111, 19854923169, 20092773183, 20330014106, 20566645891,
  20802668491, 21038081860, 21272885952, 21507080720, 21740666118, 21973642101, 22206008623, 22437765638, 22668913101, 22899450967,
  23129379190, 23358697726, 23587406530, 23815505557, 24042994762, 24269874101, 24496143530, 24721803005, 24946852481, 25171291915,
  25395121263, 25618340481, 25840949525, 26062948353, 26284336921, 26505115185, 26725283103, 26944840632, 27163787730, 27382124353,
  27599850460, 27816966008, 28033470955, 28249365259, 28464648878, 28679321771, 28893383896, 29106835211, 29319675676, 29531905250,
  29743523892, 29954531561, 30164928216, 30374713818, 30583888326, 30792451701, 31000403903, 31207744892, 31414474629, 31620593075,
  31826100191, 32030995939, 32235280280, 32438953176, 32642014588, 32844464480, 33046302813, 33247529551, 33448144656, 33648148092,
  33847539822, 34046319810, 34244488020, 34442044417, 34638988964, 34835321627, 35031042371, 35226151161, 35420647963, 35614532743,
  35807805467, 36000466102, 36192514615, 36383950972, 36574775142, 36764987092, 36954586790, 37143574205, 37331949305, 37519712060,
  37706862439, 37893400412, 38079325949, 38264639020, 38449339596, 38633427648, 38816903148, 38999766067, 39182016378, 39363654053,
  39544679065, 39725091387, 39904890992, 40084077855, 40262651950, 40440613252, 40617961735, 40794697375, 40970820148, 41146330030,
  41321226997, 41495511027, 41669182096, 41842240182, 42014685263, 42186517317, 42357736323, 42528342260, 42698335108, 42867714846,
  43036481454, 43204634913, 43372175203, 43539102306, 43705416203, 43871116876, 44036204308, 44200678481, 44364539377, 44527786980,
  44690421274, 44852442242, 45013849869, 45174644139, 45334825037, 45494392548, 45653346657, 45811687350, 45969414613, 46126528432,
  46283028793, 46438915684, 46594189091, 46748849002, 46902895404, 47056328284, 47209147631, 47361353432, 47512945676, 47663924352,
  47814289448, 47964040952, 48113178854, 48261703143, 48409613808, 48556910838, 48703594222, 48849663950, 48995120011, 49139962395,
  49284191091, 49427806088, 49570807377, 49713194946, 49854968785, 49996128883, 50136675230, 50276607814, 50415926625, 50554631651,
  50692722880, 50830200301, 50967063902, 51103313671, 51238949596, 51373971663, 51508379859, 51642174170, 51775354583, 51907921082,
  52039873652, 52171212278, 52301936943, 52432047630, 52561544322, 52690427000, 52818695645, 52946350238, 53073390760, 53199817190,
  53325629509, 53450827696, 53575411730, 53699381591, 53822737258, 53945478710, 54067605927, 54189118888, 54310017572, 54430301959,
  54549972028, 54669027760, 54787469134, 54905296131, 55022508732, 55139106918, 55255090671, 55370459972, 55485214804, 55599355150,
  55712880993, 55825792316, 55938089105, 56049771344, 56160839020, 56271292118, 56381130625, 56490354530, 56598963820, 56706958485,
  56814338514, 56921103898, 57027254628, 57132790696, 57237712095, 57342018819, 57445710863, 57548788222, 57651250892, 57753098870,
  57854332155, 57954950745, 58054954640, 58154343840, 58253118347, 58351278164, 58448823294, 58545753741, 58642069511, 58737770610,
  58832857045, 58927328823, 59021185954, 59114428448, 59207056315, 59299069567, 59390468216, 59481252277, 59571421763, 59660976690,
  59749917074, 59838242932, 59925954282, 60013051143, 60099533535, 60185401478, 60270654994, 60355294105, 60439318833, 60522729203,
  60605525239, 60687706967, 60769274413, 60850227604, 60930566567, 61010291331, 61089401925, 61167898379, 61245780723, 61323048988,
  61399703207, 61475743411, 61551169634, 61625981909, 61700180271, 61773764754, 61846735393, 61919092224, 61990835282, 62061964605,
  62132480229, 62202382191, 62271670528, 62340345278, 62408406479, 62475854169, 62542688386, 62608909168, 62674516553, 62739510580,
  62803891287, 62867658712, 62930812894, 62993353870, 63055281678, 63116596356, 63177297941, 63237386470, 63296861979, 63355724504,
  63413974081, 63471610745, 63528634530, 63585045469, 63640843596, 63696028942, 63750601539, 63804561417, 63857908605, 63910643132,
  63962765024, 64014274308, 64065171008, 64115455147, 64165126747, 64214185828, 64262632409, 64310466507, 64357688137, 64404297312,
  64450294043, 64495678340, 64540450210, 64584609658, 64628156687, 64671091296, 64713413483, 64755123243, 64796220568, 64836705446,
  64876577863, 64915837802, 64954485243, 64992520161, 65029942528, 65066752312, 65102949477, 65138533984, 65173505788, 65207864840,
  65241611085, 65274744465, 65307264916, 65339172368, 65370466745, 65401147966, 65431215942, 65460670578, 65489511771, 65517739411,
  65545353380, 65572353550, 65598739785, 65624511957, 65649669948, 65674213651, 65698142971, 65721457822, 65744158126, 65766243814,
  65787714824, 65808571103, 65828812605, 65848439292, 65867451134, 65885848107, 65903630196, 65920797392, 65937349693, 65953287104,
  65968609636, 65983317306, 65997410138, 66010888163, 66023751416, 66035999938, 66047633777, 66058652986, 66069057625, 66078847758,
  66088023455, 66096584790, 66104531843, 66111864698, 66118583443, 66124688170, 66130178977, 66135055964, 66139319236, 66142968902,
  66146005074, 66148427868, 66150237404, 66151433803, 66152017192, 66151987701, 66151345461, 66150090606, 66148223273, 66145743604,
  66142651741, 66138947828, 66134632012, 66129704440, 66124165263, 66118014632, 66111252701, 66103879625, 66095895559, 66087300660,
  66078095087, 66068278999, 66057852555, 66046815916, 66035169243, 66022912697, 66010046439, 65996570631, 65982485434, 65967791009,
  65952487516, 65936575116, 65920053968, 65902924232, 65885186065, 65866839624, 65847885064, 65828322540, 65808152205, 65787374210,
  65765988704, 65743995835, 65721395748, 65698188590, 65674374510, 65649953654, 65624926166, 65599292186, 65573051851, 65546205294,
  65518752645, 65490694029, 65462029570, 65432759389, 65402883600, 65372402315, 65341315639, 65309623673, 65277326512, 65244424247,
  65210916963, 65176804738, 65142087645, 65106765752, 65070839119, 65034307801, 64997171846, 64959431295, 64921086184, 64882136542,
  64842582390, 64802423742, 64761660602, 64720292968, 64678320829, 64635744164, 64592562945, 64548777133, 64504386679, 64459391527,
  64413791609, 64367586847, 64320777151, 64273362424, 64225342555, 64176717422, 64127486891, 64077650816, 64027209037, 63976161383,
  63924507668, 63872247693, 63819381245, 63765908095, 63711828000, 63657140701, 63601845923, 63545943375, 63489432747, 63432313713,
  63374585928, 63316249029, 63257302631, 63197746331, 63137579704, 63076802303, 63015413660, 62953413282, 62890800651, 62827575224,
  62763736431, 62699283674, 62634216326, 62568533729, 62502235195, 62435320001, 62367787388, 62299636562, 62230866688, 62161476890,
  62091466247, 62020833791, 61949578505, 61877699318, 61805195099, 61732064655, 61658306723, 61583919966, 61508902960, 61433254188,
  61356972024, 61280054709, 61202503699, 61124320429, 61045506679, 60966064379, 60885994892, 60805299562, 60723979689, 60642036580,
  60559471524, 60476285790, 60392480630, 60308057250, 60223016864, 60137360668, 60051089838, 59964205532, 59876708863, 59788600898,
  59699882739, 59610555524, 59520620263, 59430077919, 59338929547, 59247176155, 59154818761, 59061858504, 58968296305, 58874133039,
  58779369590, 58684006881, 58588045756, 58491487042, 58394331545, 58296580052, 58198233331, 58099292160, 57999757298, 57899629454,
  57798909316, 57697597584, 57595694939, 57493202103, 57390119716, 57286448302, 57182188428, 57077340643, 56971906024, 56865884618,
  56759276942, 56652083494, 56544304750, 56435941166, 56326993176, 56217461193, 56107345609, 55996646759, 55885364991, 55773500632,
  55661053987, 55548025338, 55434414945, 55320223009, 55205449745, 55090095345, 54974159977, 54857643788, 54740546861, 54622869295,
  54504611164, 54385772518, 54266353383, 54146353760, 54025773625, 53904612929, 53782871556, 53660549406, 53537646352, 53414162242,
  53290096895, 53165450105, 53040222154, 52914413724, 52788024427, 52661053934, 52533501798, 52405367542, 52276650750, 52147350884,
  52017467376, 51887000184, 51755948672, 51624312171, 51492089979, 51359281360, 51225885544, 51091901726, 50957329167, 50822166989,
  50686414278, 50550070082, 50413133517, 50275603553, 50137479120, 49998759216, 49859442689, 49719528681, 49579016064, 49437903551,
  49296189808, 49153873456, 49010953067, 48867427286, 48723294586, 48578553388, 48433202059, 48287238912, 48140662337, 47993470532,
  47845661637, 47697233731, 47548185032, 47398513597, 47248217109, 47097293503, 46945740572, 46793555902, 46640737245, 46487282013,
  46333187841, 46178451940, 46023071663, 45867044208, 45710366667, 45553036056, 45395049264, 45236403050, 45077094080, 44917118900,
  44756473932, 44595155479, 44433159677, 44270482659, 44107120255, 43943068133, 43778321787, 43612876529, 43446727472, 43279869524,
  43112297366, 42944005441, 42774987937, 42605238828, 42434751703, 42263519822, 42091536091, 41918793023, 41745282699, 41570996725,
  41395926175, 41220061552, 41043392641, 40865908454, 40687597110, 40508445677, 40328439981, 40147564321, 39965801116, 39783130372,
  39599528028, 39415537883, 39231158197, 39046448809, 38861436964, 38676028242, 38490220840, 38304008669, 38117394155, 37930375438,
  37742950637, 37555117852, 37366870776, 37178211860, 36989139144, 36799650645, 36609744362, 36419413750, 36228652178, 36037466690,
  35845864412, 35653824732, 35461340792, 35268429140, 35075082883, 34881304561, 34687115864, 34492481016, 34297392873, 34101853926,
  33905871604, 33709433701, 33512537787, 33315181393, 33117362042, 32919077215, 32720329465, 32521116244, 32321429798, 32121267471,
  31920631851, 31719520249, 31517940586, 31315879479, 31113317941, 30910263912, 30706714508, 30502760421, 30298227348, 30093195572,
  29887662079, 29681623812, 29475077674, 29268020523, 29060449174, 28852360397, 28643745015, 28434605611, 28224938814, 28014741203,
  27804009308, 27592739605, 27380922329, 27168560048, 26955649077, 26742185687, 26528166066, 26313579887, 26098429706, 25882711554,
  25666421372, 25449555047, 25232108399, 25014077181, 24795457072, 24576236752, 24356418690, 24135998343, 23914971087, 23693332217,
  23471076947, 23248288177, 23025034280, 22801133911, 22576596677, 22351402294, 22125545255, 21899035341, 21671851458, 21443987806,
  21215533495, 20986387326, 20756543111, 20525994567, 20294735249, 20062758594, 19830057916, 19596643506, 19362491192, 19127593845,
  18891944140, 18655552623, 18418393604, 18180459284, 17941760362, 17702269890, 17462037050, 17221014973, 16979175392, 16736509291,
  16493007380, 16248660151, 16003478701, 15757432105, 15510510069, 15262702039, 15013997119, 14764406606, 14513896470, 14262454839,
  14010069508, 13756762201, 13502503749, 13247228751, 12990977735, 12733724207, 12475431032, 12216124045, 11955743063, 11694323485,
  11431790889, 11168166449, 10903421344, 10637534721, 10370490638, 10102264787, 9832831655, 9562172306, 9290263065, 9017079389,
  8742597508, 8466785061, 8189637959, 7911100814, 7631141736, 7349727101, 7066821103, 6782385470, 6496380337, 6208762056,
  5919485099, 5628500014, 5335765229, 5041208741, 4744768592, 4446377575, 4145961964, 3843440833, 3538725481, 3231717022,
  2922309504, 2610371355, 2295761014, 1978315610, 1657844535, 1334123835, 1006879702, 675776775, 340387426, 0]

private def c170_out : List Nat :=
[0, 280464614, 560328985, 839593086, 1118256889, 1396320367, 1673783492, 1950646238, 2226908577, 2502570482,
  2777631926, 3052092883, 3325953326, 3599213228, 3871872562, 4143931302, 4415389422, 4686246895, 4956503695, 5226159797,
  5495215174, 5763669800, 6031523650, 6298776698, 6565428918, 6831480285, 7096930774, 7361780359, 7626029015, 7889676718,
  8152723442, 8415169163, 8677013856, 8938257496, 9198900059, 9458941520, 9718381856, 9977221042, 10235459054, 10493095868,
  10750131461, 11006565809, 11262398888, 11517630675, 11772261147, 12026290280, 12279718051, 12532544438, 12784769417, 13036392966,
  13287415062, 13537835682, 13787654804, 14036872406, 14285488466, 14533502961, 14780915870, 15027727171, 15273936842, 15519544861,
  15764551207, 16008955858, 16252758794, 16495959992, 16738559432, 16980557093, 17221952954, 17462746994, 17702939192, 17942529528,
  18181517981, 18419904531, 18657689157, 18894871840, 19131452559, 19367431293, 19602808023, 19837582729, 20071755391, 20305325989,
  20538294503, 20770660914, 21002425202, 21233587347, 21464147329, 21694105130, 21923460729, 22152214107, 22380365245, 22607914123,
  22834860722, 23061205022, 23286947004, 23512086649, 23736623937, 23960558849, 24183891366, 24406621468, 24628749136, 24850274351,
  25071197094, 25291517345, 25511235085, 25730350294, 25948862954, 26166773045, 26384080548, 26600785444, 26816887713, 27032387337,
  27247284296, 27461578571, 27675270144, 27888358995, 28100845105, 28312728455, 28524009026, 28734686800, 28944761757, 29154233879,
  29363103147, 29571369542, 29779033045, 29986093638, 30192551303, 30398406021, 30603657773, 30808306542, 31012352309, 31215795056,
  31418634765, 31620871418, 31822504997, 32023535484, 32223962862, 32423787113, 32623008220, 32821626165, 33019640931, 33217052501,
  33413860859, 33610065987, 33805667869, 34000666488, 34195061828, 34388853872, 34582042605, 34774628010, 34966610072, 35157988775,
  35348764104, 35538936043, 35728504578, 35917469693, 36105831374, 36293589606, 36480744375, 36667295667, 36853243467, 37038587762,
  37223328539, 37407465784, 37590999484, 37773929625, 37956256196, 38137979183, 38319098575, 38499614359, 38679526523, 38858835056,
  39037539946, 39215641182, 39393138754, 39570032650, 39746322860, 39922009374, 40097092181, 40271571272, 40445446638, 40618718269,
  40791386156, 40963450290, 41134910663, 41305767266, 41476020091, 41645669130, 41814714376, 41983155821, 42150993458, 42318227280,
  42484857280, 42650883452, 42816305789, 42981124286, 43145338937, 43308949736, 43471956677, 43634359756, 43796158967, 43957354306,
  44117945768, 44277933349, 44437317045, 44596096851, 44754272764, 44911844780, 45068812896, 45225177108, 45380937413, 45536093808,
  45690646291, 45844594858, 45997939507, 46150680235, 46302817040, 46454349920, 46605278872, 46755603894, 46905324984, 47054442140,
  47202955360, 47350864642, 47498169984, 47644871384, 47790968840, 47936462350, 48081351912, 48225637523, 48369319182, 48512396886,
  48654870633, 48796740421, 48938006247, 49078668108, 49218726001, 49358179923, 49497029870, 49635275839, 49772917826, 49909955826,
  50046389836, 50182219850, 50317445863, 50452067869, 50586085862, 50719499835, 50852309782, 50984515694, 51116117564, 51247115383,
  51377509141, 51507298828, 51636484433, 51765065945, 51893043350, 52020416636, 52147185789, 52273350795, 52398911638, 52523868304,
  52648220777, 52771969041, 52895113079, 53017652875, 53139588413, 53260919675, 53381646645, 53501769305, 53621287638, 53740201628,
  53858511257, 53976216508, 54093317365, 54209813811, 54325705829, 54440993404, 54555676519, 54669755159, 54783229308, 54896098951,
  55008364074, 55120024663, 55231080704, 55341532183, 55451379088, 55560621407, 55669259127, 55777292238, 55884720729, 55991544590,
  56097763812, 56203378385, 56308388302, 56412793555, 56516594137, 56619790043, 56722381266, 56824367803, 56925749649, 57026526801,
  57126699256, 57226267013, 57325230071, 57423588429, 57521342088, 57618491050, 57715035317, 57810974892, 57906309778, 58001039980,
  58095165504, 58188686356, 58281602542, 58373914071, 58465620951, 58556723191, 58647220802, 58737113795, 58826402181, 58915085973,
  59003165184, 59090639828, 59177509921, 59263775477, 59349436514, 59434493048, 59518945097, 59602792679, 59686035814, 59768674522,
  59850708823, 59932138738, 60012964289, 60093185499, 60172802391, 60251814989, 60330223317, 60408027400, 60485227263, 60561822933,
  60637814436, 60713201800, 60787985052, 60862164220, 60935739333, 61008710419, 61081077508, 61152840630, 61223999814, 61294555091,
  61364506491, 61433854045, 61502597784, 61570737739, 61638273941, 61705206421, 61771535211, 61837260342, 61902381845, 61966899751,
  62030814091, 62094124896, 62156832196, 62218936022, 62280436404, 62341333372, 62401626955, 62461317182, 62520404082, 62578887682,
  62636768010, 62694045092, 62750718954, 62806789621, 62862257117, 62917121466, 62971382690, 63025040810, 63078095846, 63130547818,
  63182396744, 63233642640, 63284285521, 63334325402, 63383762294, 63432596208, 63480827153, 63528455136, 63575480163, 63621902236,
  63667721358, 63712937527, 63757550740, 63801560992, 63844968275, 63887772578, 63929973889, 63971572191, 64012567466, 64052959692,
  64092748844, 64131934894, 64170517810, 64208497556, 64245874094, 64282647380, 64318817367, 64354384004, 64389347235, 64423706999,
  64457463231, 64490615861, 64523164812, 64555110002, 64586451345, 64617188746, 64647322105, 64676851314, 64705776259, 64734096818,
  64761812860, 64788924245, 64815430824, 64841332457, 64866629013, 64891320372, 64915406426, 64938887076, 64961762230, 64984031806,
  65005695728, 65026753929, 65047206349, 65067052936, 65086293646, 65104928441, 65122957290, 65140380170, 65157197064, 65173407962,
  65189012860, 65204011760, 65218404671, 65232191607, 65245372588, 65257947640, 65269916795, 65281280089, 65292037567, 65302189276,
  65311735270, 65320675607, 65329010349, 65336739564, 65343863324, 65350381704, 65356294784, 65361602648, 65366305383, 65370403082,
  65373895839, 65376783752, 65379066923, 65380745457, 65381819463, 65382289051, 65382154336, 65381415434, 65380072464, 65378125550,
  65375574816, 65372420387, 65368662391, 65364300958, 65359336219, 65353768308, 65347597360, 65340823510, 65333446896, 65325467656,
  65316885929, 65307701855, 65297915575, 65287527230, 65276536962, 65264944913, 65252751225, 65239956040, 65226559501, 65212561748,
  65197962923, 65182763167, 65166962619, 65150561419, 65133559705, 65115957615, 65097755284, 65078952847, 65059550436, 65039548183,
  65018946218, 64997744668, 64975943659, 64953543317, 64930543771, 64906945148, 64882747571, 64857951160, 64832556032, 64806562300,
  64779970073, 64752779456, 64724990554, 64696603466, 64667618288, 64638035110, 64607854017, 64577075089, 64545698402, 64513724025,
  64481152023, 64447982454, 64414215371, 64379850820, 64344888842, 64309329471, 64273172735, 64236418654, 64199067243, 64161118511,
  64122572458, 64083429078, 64043688355, 64003350265, 63962414777, 63920881850, 63878751434, 63836023471, 63792697891, 63748774617,
  63704253561, 63659134624, 63613417696, 63567102658, 63520189380, 63472677719, 63424567520, 63375858616, 63326550828, 63276643963,
  63226137815, 63175032164, 63123326777, 63071021404, 63018115782, 62964609631, 62910502656, 62855794545, 62800484968, 62744573579,
  62688060012, 62630943882, 62573224786, 62514902299, 62455975976, 62396445350, 62336309932, 62275569209, 62214222643, 62152269670,
  62089709700, 62026542114, 61962766266, 61898381478, 61833387040, 61767782210, 61701566209, 61634738222, 61567297394, 61499242829,
  61430573586, 61361288677, 61291387065, 61220867658, 61149729306, 61077970796, 61005590845, 60932588095, 60858961104, 60784708334,
  60709828138, 60634318739, 60558181557, 60481417993, 60404029792, 60326018849, 60247386493, 60168134035, 60088262740, 60007773883,
  59926668718, 59844948482, 59762614393, 59679667626, 59596109361, 59511940761, 59427162971, 59341777117, 59255784280, 59169185495,
  59081981832, 58994174398, 58905764172, 58816752087, 58727139166, 58636926388, 58546114739, 58454705329, 58362699049, 58270096744,
  58176899268, 58083107514, 57988722297, 57893744415, 57798174645, 57702013746, 57605262456, 57507921526, 57409991686, 57311473616,
  57212367977, 57112675442, 57012396663, 56911532335, 56810083070, 56708049366, 56605431763, 56502230782, 56398447475, 56294081861,
  56189134432, 56083605658, 55977495991, 55870805860, 55763535673, 55655685818, 55547256661, 55438248512, 55328661694, 55218496509,
  55107753237, 54996432135, 54884533439, 54772057325, 54659003984, 54545373584, 54431166269, 54316382162, 54201021322, 54085083825,
  53968569722, 53851479039, 53733811779, 53615567920, 53496747416, 53377350194, 53257376116, 53136825059, 53015696874, 52893991386,
  52771708393, 52648847667, 52525409467, 52401394455, 52276802221, 52151632413, 52025884564, 51899558176, 51772652812, 51645167913,
  51517102890, 51388457680, 51259231627, 51129424041, 50999034199, 50868061346, 50736504692, 50604363412, 50471636746, 50338323797,
  50204423632, 50069935279, 49934857834, 49799190248, 49662931431, 49526080364, 49388635875, 49250597087, 49111962853, 48972731868,
  48832902780, 48692474190, 48551444653, 48409812796, 48267577073, 48124735887, 47981287588, 47837230471, 47692562908, 47547283080,
  47401389110, 47254879058, 47107751126, 46960003353, 46811633406, 46662639203, 46513018519, 46362768924, 46211888153, 46060373602,
  45908222889, 45755433210, 45602001900, 45447926142, 45293203012, 45137829509, 44981802507, 44825118749, 44667774885, 44509767446,
  44351092838, 44191747349, 44031727099, 43871028206, 43709646486, 43547577591, 43384817001, 43221360011, 43057201721, 42892337024,
  42726760585, 42560466835, 42393449945, 42225703877, 42057222204, 41887998172, 41718024673, 41547294206, 41375798839, 41203530164,
  41030479240, 40856636557, 40681991887, 40506534228, 40330251685, 40153131313, 39975158925, 39796318807, 39616593364, 39435962589,
  39254402408, 39072454426, 38890116903, 38707449678, 38524479997, 38341113439, 38157348200, 37973178193, 37788605842, 37603629288,
  37418246650, 37232456029, 37046251117, 36859634365, 36672603812, 36485157477, 36297293358, 36109004909, 35920285501, 35731142176,
  35541582061, 35351584545, 35161142769, 34970273280, 34778969187, 34587233029, 34395086495, 34202493810, 34009447830, 33815951047,
  33622010888, 33427615148, 33232761397, 33037447167, 32841669980, 32645427316, 32448721730, 32251550672, 32053906389, 31855786225,
  31657192768, 31458123329, 31258585829, 31058566885, 30858047511, 30657035645, 30455528404, 30253616481, 30051125572, 29848135960,
  29644644630, 29440648527, 29236144552, 29031129564, 28825600378, 28619553765, 28412980546, 28205883306, 27998258673, 27790103226,
  27581413494, 27372185955, 27162410842, 26952090725, 26741221918, 26529800692, 26317823234, 26105279219, 25892171202, 25678495214,
  25464247195, 25249423033, 25034018549, 24818029494, 24601451548, 24384273392, 24166497494, 23948119311, 23729134219, 23509537513,
  23289324406, 23068577799, 22847366065, 22625507859, 22403012789, 22179860569, 21956045693, 21731577942, 21506436222, 21280614733,
  21054202585, 20827098579, 20599296527, 20370790146, 20141572991, 19911638499, 19680979985, 19449607738, 19217497588, 18984642404,
  18751034862, 18516685508, 18281568653, 18045676497, 17809019739, 17571571430, 17333380754, 17094400841, 16854603424, 16613979486,
  16372519738, 16130214672, 15887075385, 15643070953, 15398191081, 15152425214, 14905762458, 14658214108, 14409746136, 14160346669,
  13910003501, 13658738357, 13406522068, 13153289233, 12899080380, 12643869016, 12387618004, 12130353181, 11872014363, 11612636949,
  11352146517, 11090564241, 10827861300, 10564016840, 10299014920, 10032831232, 9765440263, 9496823077, 9226955999, 8955814487,
  8683374769, 8409604485, 8134499546, 7858004565, 7580087651, 7300715179, 7019851345, 6737457875, 6453494905, 6167918787,
  5880683993, 5591741072, 5301048451, 5008534126, 4714136141, 4417787288, 4119413841, 3818934874, 3516261686, 3211295390,
  2903930035, 2594034050, 2281465872, 1966062631, 1647633719, 1325955183, 1000753213, 671692449, 338345263, 0]

private def c171_out : List Nat :=
[0, 278310075, 556023820, 833141217, 1109662251, 1385586904, 1660915160, 1935647003, 2209782416, 2483321383,
  2756263888, 3028609914, 3300359445, 3571512465, 3842068958, 4112028908, 4381392299, 4650159115, 4918329340, 5185902958,
  5452879954, 5719260312, 5985044017, 6250231053, 6514821405, 6778815057, 7042211994, 7305012201, 7567215663, 7828822364,
  8089832290, 8350245426, 8610061756, 8869281266, 9127903942, 9385929768, 9643358730, 9900190814, 10156426005, 10412064288,
  10667105650, 10921550076, 11175397552, 11428648064, 11681301598, 11933358140, 12184817676, 12435680192, 12685945675, 12935614111,
  13184685486, 13433159787, 13681037000, 13928317112, 14175000109, 14421085979, 14666574708, 14911466283, 15155760691, 15399457919,
  15642557953, 15885060781, 16126966390, 16368274768, 16608985901, 16849099777, 17088616383, 17327535707, 17565857736, 17803582457,
  18040709858, 18277239926, 18513172649, 18748508015, 18983246011, 19217386624, 19450929843, 19683875655, 19916224047, 20147975007,
  20379128523, 20609684583, 20839643174, 21069004283, 21297767898, 21525934007, 21753502597, 21980473656, 22206847171, 22432623129,
  22657801518, 22882382326, 23106365539, 23329751145, 23552539131, 23774729485, 23996322193, 24217317243, 24437714622, 24657514317,
  24876716316, 25095320605, 25313327171, 25530736001, 25747547082, 25963760402, 26179375947, 26394393704, 26608813660, 26822635802,
  27035860117, 27248486591, 27460515212, 27671945966, 27882778841, 28093013823, 28302650899, 28511690056, 28720131281, 28927974561,
  29135219883, 29341867234, 29547916601, 29753367971, 29958221331, 30162476669, 30366133971, 30569193225, 30771654418, 30973517538,
  31174782572, 31375449507, 31575518331, 31774989032, 31973861597, 32172136015, 32369812273, 32566890359, 32763370261, 32959251968,
  33154535467, 33349220748, 33543307798, 33736796606, 33929687162, 34121979453, 34313673469, 34504769199, 34695266633, 34885165759,
  35074466568, 35263169048, 35451273190, 35638778984, 35825686420, 36011995488, 36197706178, 36382818482, 36567332389, 36751247891,
  36934564979, 37117283645, 37299403879, 37480925674, 37661849021, 37842173912, 38021900339, 38201028295, 38379557772, 38557488763,
  38734821261, 38911555259, 39087690750, 39263227728, 39438166187, 39612506120, 39786247521, 39959390385, 40131934706, 40303880479,
  40475227699, 40645976361, 40816126460, 40985677992, 41154630952, 41322985336, 41490741140, 41657898360, 41824456992, 41990417033,
  42155778480, 42320541330, 42484705580, 42648271227, 42811238268, 42973606701, 43135376524, 43296547735, 43457120331, 43617094311,
  43776469673, 43935246416, 44093424538, 44251004038, 44407984915, 44564367167, 44720150794, 44875335794, 45029922167, 45183909912,
  45337299028, 45490089515, 45642281372, 45793874598, 45944869193, 46095265156, 46245062487, 46394261186, 46542861251, 46690862682,
  46838265479, 46985069641, 47131275167, 47276882056, 47421890307, 47566299919, 47710110891, 47853323221, 47995936908, 48137951949,
  48279368343, 48420186088, 48560405181, 48700025619, 48839047400, 48977470520, 49115294975, 49252520761, 49389147873, 49525176306,
  49660606055, 49795437114, 49929669477, 50063303136, 50196338084, 50328774313, 50460611813, 50591850575, 50722490588, 50852531841,
  50981974322, 51110818019, 51239062918, 51366709004, 51493756264, 51620204682, 51746054243, 51871304931, 51995956730, 52120009624,
  52243463596, 52366318629, 52488574706, 52610231811, 52731289926, 52851749034, 52971609118, 53090870161, 53209532146, 53327595056,
  53445058874, 53561923584, 53678189170, 53793855616, 53908922906, 54023391024, 54137259956, 54250529687, 54363200202, 54475271488,
  54586743531, 54697616318, 54807889837, 54917564075, 55026639022, 55135114666, 55242990997, 55350268005, 55456945681, 55563024017,
  55668503005, 55773382637, 55877662907, 55981343809, 56084425337, 56186907487, 56288790256, 56390073640, 56490757637, 56590842245,
  56690327463, 56789213291, 56887499729, 56985186779, 57082274443, 57178762724, 57274651625, 57369941151, 57464631306, 57558722097,
  57652213530, 57745105613, 57837398354, 57929091761, 58020185845, 58110680615, 58200576083, 58289872261, 58378569161, 58466666797,
  58554165182, 58641064332, 58727364261, 58813064986, 58898166523, 58982668890, 59066572105, 59149876187, 59232581154, 59314687027,
  59396193826, 59477101572, 59557410287, 59637119993, 59716230713, 59794742470, 59872655287, 59949969189, 60026684201, 60102800348,
  60178317656, 60253236150, 60327555857, 60401276804, 60474399017, 60546922524, 60618847352, 60690173529, 60760901083, 60831030042,
  60900560434, 60969492288, 61037825631, 61105560492, 61172696899, 61239234880, 61305174463, 61370515676, 61435258546, 61499403101,
  61562949368, 61625897374, 61688247145, 61749998708, 61811152087, 61871707308, 61931664395, 61991023372, 62049784262, 62107947087,
  62165511869, 62222478628, 62278847384, 62334618156, 62389790962, 62444365818, 62498342739, 62551721740, 62604502834, 62656686032,
  62708271344, 62759258779, 62809648343, 62859440042, 62908633879, 62957229855, 63005227970, 63052628222, 63099430606, 63145635115,
  63191241739, 63236250467, 63280661285, 63324474176, 63367689120, 63410306095, 63452325075, 63493746031, 63534568931, 63574793740,
  63614420419, 63653448925, 63691879211, 63729711226, 63766944916, 63803580221, 63839617076, 63875055413, 63909895158, 63944136231,
  63977778548, 64010822017, 64043266542, 64075112019, 64106358337, 64137005379, 64167053020, 64196501126, 64225349554, 64253598153,
  64281246780, 64308295301, 64334743591, 64360591536, 64385839033, 64410485987, 64434532311, 64457977927, 64480822763, 64503066755,
  64524709847, 64545751990, 64566193142, 64586033268, 64605272339, 64623910334, 64641947238, 64659383041, 64676217741, 64692451340,
  64708083848, 64723115280, 64737545656, 64751375002, 64764603349, 64777230733, 64789257197, 64800682788, 64811507558, 64821731564,
  64831354867, 64840377532, 64848799629, 64856621231, 64863842416, 64870463265, 64876483862, 64881904296, 64886724659, 64890945045,
  64894565553, 64897586284, 64900007343, 64901828837, 64903050875, 64903673570, 64903697035, 64903121390, 64901946754, 64900173248,
  64897800994, 64894830117, 64891260743, 64887093000, 64882327017, 64876962924, 64871000853, 64864440935, 64857283304, 64849528094,
  64841175439, 64832225474, 64822678334, 64812534155, 64801793072, 64790455220, 64778520734, 64765989749, 64752862399, 64739138817,
  64724819136, 64709903488, 64694392004, 64678284814, 64661582046, 64644283827, 64626390283, 64607901537, 64588817710, 64569138923,
  64548865292, 64527996937, 64506533979, 64484476535, 64461824722, 64438578651, 64414738430, 64390304165, 64365275956, 64339653900,
  64313438094, 64286628628, 64259225590, 64231229061, 64202639118, 64173455833, 64143679273, 64113309500, 64082346569, 64050790531,
  64018641429, 63985899303, 63952564184, 63918636098, 63884115064, 63849001094, 63813294196, 63776994369, 63740101607, 63702615894,
  63664537206, 63625865512, 63586600772, 63546742938, 63506291952, 63465247746, 63423610245, 63381379363, 63338555003, 63295137060,
  63251125417, 63206519946, 63161320510, 63115526959, 63069139131, 63022156852, 62974579935, 62926408181, 62877641377, 62828279296,
  62778321698, 62727768327, 62676618914, 62624873173, 62572530802, 62519591483, 62466054881, 62411920643, 62357188399, 62301857758,
  62245928312, 62189399631, 62132271265, 62074542743, 62016213572, 61957283233, 61897751185, 61837616861, 61776879667, 61715538982,
  61653594155, 61591044506, 61527889324, 61464127864, 61399759346, 61334782953, 61269197829, 61203003078, 61136197759, 61068780885,
  61000751419, 60932108271, 60862850293, 60792976275, 60722484937, 60651374926, 60579644804, 60507293040, 60434317995, 60360717900,
  60286494152, 60211648130, 60136181196, 60060095052, 59983391551, 59906071982, 59828137616, 59749589681, 59670429413, 59590658029,
  59510276728, 59429286691, 59347689055, 59265484965, 59182675547, 59099261910, 59015245144, 58930626295, 58845406363, 58759586385,
  58673167432, 58586150449, 58498536335, 58410326081, 58321520632, 58232120941, 58142128084, 58051542921, 57960366264, 57868598937,
  57776241800, 57683295639, 57589761220, 57495639290, 57400930577, 57305635791, 57209755652, 57113290861, 57016242070, 56918609911,
  56820395028, 56721598045, 56622219628, 56522260363, 56421720720, 56320601212, 56218902334, 56116625108, 56013769529, 55910336064,
  55806325158, 55701737236, 55596572702, 55490831940, 55384515312, 55277623161, 55170155772, 55062113445, 54953496458, 54844305067,
  54734539507, 54624199991, 54513286673, 54401799721, 54289739281, 54177105477, 54063898408, 53950118114, 53835764649, 53720838043,
  53605338303, 53489265411, 53372619325, 53255399978, 53137607279, 53019241072, 52900301214, 52780787538, 52660699850, 52540037931,
  52418801534, 52296990898, 52174606662, 52051648400, 51928115744, 51804008210, 51679325284, 51554066514, 51428231326, 51301819115,
  51174829802, 51047262716, 50919117153, 50790392377, 50661087619, 50531202076, 50400734910, 50269685348, 50138052481, 50005835363,
  49873033011, 49739644510, 49605668799, 49471104778, 49335951416, 49200207531, 49063872234, 48926944369, 48789422620, 48651305627,
  48512591983, 48373280234, 48233368999, 48092856724, 47951741805, 47810022585, 47667697353, 47524764473, 47381222122, 47237068416,
  47092301412, 46946919304, 46800920127, 46654301546, 46507061474, 46359197684, 46210707743, 46061589384, 45911840002, 45761457213,
  45610438212, 45458780335, 45306480764, 45153536576, 44999944773, 44845702230, 44690805693, 44535251816, 44379037133, 44222158056,
  44064610878, 43906391726, 43747496724, 43587921695, 43427662301, 43266714032, 43105072195, 42942731901, 42779688056, 42615935340,
  42451468199, 42286280822, 42120367189, 41953720894, 41786335206, 41618203040, 41449316921, 41279668946, 41109250739, 40938053393,
  40766067436, 40593282680, 40419688170, 40245272062, 40070021466, 39893922259, 39716958799, 39539113573, 39360366672, 39180694140,
  39000635538, 38820189135, 38639353191, 38458187545, 38276719443, 38094854464, 37912590805, 37729922377, 37546851605, 37363376630,
  37179495572, 36995206530, 36810503197, 36625388024, 36439859050, 36253914294, 36067551754, 35880764884, 35693547055, 35505905309,
  35317846773, 35129350836, 34940410639, 34751042729, 34561240215, 34371005636, 34180360681, 33989269575, 33797725174, 33605729970,
  33413291390, 33220397229, 33027045057, 32833232406, 32638956798, 32444215713, 32249011706, 32053342227, 31857199523, 31660580938,
  31463489060, 31265921201, 31067885280, 30869367916, 30670350121, 30470839835, 30270834173, 30070423829, 29869434499, 29667946466,
  29465956715, 29263462191, 29060459795, 28856946386, 28652918779, 28448373745, 28243302105, 28037706444, 27831583390, 27624929522,
  27417741370, 27210015410, 27001741876, 26792923338, 26583556110, 26373636463, 26163160584, 25952118148, 25740511710, 25528337301,
  25315590861, 25102268278, 24888365373, 24673877897, 24458801530, 24243124953, 24026850634, 23809974030, 23592490517, 23374395390,
  23155683862, 22936438834, 22716728679, 22496372053, 22275378562, 22053727921, 21831414624, 21608448453, 21384808312, 21160488402,
  20935577833, 20709975406, 20483674933, 20256670131, 20028954555, 19800521642, 19571364707, 19341494039, 19110885468, 18879531864,
  18647425901, 18414578126, 18180962850, 17946572273, 17711417094, 17475470365, 17238781268, 17001302934, 16763007096, 16523884737,
  16283926569, 16043123082, 15801485374, 15558982521, 15315604228, 15071339940, 14826178763, 14580131993, 14333165600, 14085267712,
  13836426123, 13586662558, 13335947849, 13084216593, 12831509319, 12577799534, 12323050101, 12067286857, 11810449618, 11552573783,
  11293584930, 11033504233, 10772302871, 10509959991, 10246459650, 9981777541, 9715888151, 9448772544, 9180407045, 8910767112,
  8639828973, 8367560268, 8093956908, 7818963506, 7542548171, 7264677279, 6985315024, 6704423134, 6421961743, 6137887204,
  5852153989, 5564712647, 5275521605, 4984508859, 4691612453, 4396765179, 4099893311, 3800915923, 3499744314, 3196279597,
  2890415822, 2582021416, 2270954817, 1957053156, 1640125823, 1319948866, 996248475, 668689290, 336843683, 0]

private def c172_out : List Nat :=
[0, 277496392, 554398538, 830706419, 1106420016, 1381539311, 1656064286, 1929994922, 2203331201, 2476073104,
  2748220614, 3019773712, 3290732380, 3561096601, 3830866356, 4100041628, 4368622398, 4636608650, 4904000365, 5170797526,
  5437000116, 5702608118, 5967621514, 6232040287, 6495864419, 6759093894, 7021728695, 7283768805, 7545214207, 7806064885,
  8066320822, 8325982001, 8585048406, 8843520021, 9101396829, 9358678814, 9615365960, 9871458251, 10126955671, 10381858204,
  10636165835, 10889878547, 11142996326, 11395519155, 11647447019, 11898779903, 12149517791, 12399660669, 12649208521, 12898161332,
  13146519087, 13394281771, 13641449369, 13888021867, 14133999250, 14379381503, 14624168612, 14868360563, 15111957340, 15354958930,
  15597365318, 15839176491, 16080392434, 16321013133, 16561038573, 16800468741, 17039303623, 17277543206, 17515187475, 17752236416,
  17988690016, 18224548261, 18459811137, 18694478631, 18928550729, 19162027417, 19394908682, 19627194510, 19858884888, 20089979801,
  20320479237, 20550383182, 20779691622, 21008404543, 21236521932, 21464043775, 21690970059, 21917300769, 22143035892, 22368175415,
  22592719323, 22816667603, 23040020241, 23262777223, 23484938535, 23706504163, 23927474094, 24147848313, 24367626807, 24586809562,
  24805396563, 25023387797, 25240783249, 25457582906, 25673786753, 25889394777, 26104406963, 26318823298, 26532643767, 26745868356,
  26958497051, 27170529838, 27381966703, 27592807633, 27803052613, 28012701629, 28221754667, 28430211713, 28638072753, 28845337774,
  29052006761, 29258079701, 29463556580, 29668437385, 29872722101, 30076410715, 30279503214, 30481999584, 30683899812, 30885203884,
  31085911787, 31286023508, 31485539034, 31684458352, 31882781449, 32080508312, 32277638928, 32474173285, 32670111370, 32865453171,
  33060198676, 33254347872, 33447900748, 33640857291, 33833217490, 34024981333, 34216148808, 34406719904, 34596694610, 34786072915,
  34974854808, 35163040278, 35350629314, 35537621906, 35724018043, 35909817716, 36095020914, 36279627627, 36463637846, 36647051561,
  36829868763, 37012089443, 37193713592, 37374741201, 37555172262, 37735006766, 37914244704, 38092886069, 38270930853, 38448379048,
  38625230647, 38801485642, 38977144027, 39152205794, 39326670937, 39500539449, 39673811324, 39846486556, 40018565138, 40190047065,
  40360932332, 40531220933, 40700912863, 40870008117, 41038506690, 41206408578, 41373713776, 41540422280, 41706534085, 41872049188,
  42036967585, 42201289273, 42365014248, 42528142506, 42690674045, 42852608862, 43013946954, 43174688318, 43334832952, 43494380853,
  43653332019, 43811686447, 43969444136, 44126605084, 44283169289, 44439136749, 44594507462, 44749281427, 44903458642, 45057039105,
  45210022815, 45362409771, 45514199971, 45665393414, 45815990098, 45965990022, 46115393184, 46264199583, 46412409218, 46560022086,
  46707038186, 46853457516, 46999280075, 47144505860, 47289134869, 47433167100, 47576602550, 47719441217, 47861683097, 48003328188,
  48144376485, 48284827986, 48424682686, 48563940581, 48702601666, 48840665936, 48978133386, 49115004010, 49251277801, 49386954753,
  49522034858, 49656518108, 49790404494, 49923694008, 50056386639, 50188482377, 50319981211, 50450883128, 50581188115, 50710896159,
  50840007245, 50968521359, 51096438485, 51223758607, 51350481709, 51476607774, 51602136785, 51727068725, 51851403577, 51975141323,
  52098281944, 52220825423, 52342771742, 52464120883, 52584872828, 52705027559, 52824585058, 52943545307, 53061908288, 53179673984,
  53296842378, 53413413453, 53529387192, 53644763578, 53759542595, 53873724228, 53987308461, 54100295279, 54212684668, 54324476613,
  54435671101, 54546268119, 54656267654, 54765669694, 54874474227, 54982681243, 55090290731, 55197302681, 55303717084, 55409533932,
  55514753217, 55619374931, 55723399068, 55826825622, 55929654588, 56031885961, 56133519737, 56234555913, 56334994487, 56434835458,
  56534078824, 56632724585, 56730772742, 56828223296, 56925076249, 57021331604, 57116989364, 57212049534, 57306512118, 57400377122,
  57493644553, 57586314418, 57678386725, 57769861483, 57860738700, 57951018388, 58040700556, 58129785217, 58218272382, 58306162065,
  58393454279, 58480149038, 58566246357, 58651746251, 58736648737, 58820953831, 58904661551, 58987771915, 59070284941, 59152200648,
  59233519056, 59314240185, 59394364055, 59473890688, 59552820106, 59631152330, 59708887384, 59786025290, 59862566072, 59938509754,
  60013856360, 60088605915, 60162758443, 60236313970, 60309272520, 60381634120, 60453398795, 60524566570, 60595137472, 60665111527,
  60734488760, 60803269198, 60871452866, 60939039791, 61006029998, 61072423513, 61138220361, 61203420567, 61268024156, 61332031152,
  61395441580, 61458255463, 61520472824, 61582093686, 61643118071, 61703546001, 61763377496, 61822612576, 61881251261, 61939293569,
  61996739517, 62053589122, 62109842399, 62165499363, 62220560026, 62275024401, 62328892498, 62382164326, 62434839893, 62486919206,
  62538402268, 62589289083, 62639579652, 62689273975, 62738372048, 62786873867, 62834779425, 62882088714, 62928801721, 62974918433,
  63020438834, 63065362905, 63109690624, 63153421966, 63196556904, 63239095407, 63281037441, 63322382969, 63363131950, 63403284339,
  63442840088, 63481799144, 63520161450, 63557926946, 63595095565, 63631667237, 63667641886, 63703019432, 63737799788, 63771982861,
  63805568554, 63838556761, 63870947371, 63902740266, 63933935318, 63964532394, 63994531349, 64023932032, 64052734298, 64080938013,
  64108543050, 64135549294, 64161956640, 64187764992, 64212974262, 64237584368, 64261595237, 64285006804, 64307819010, 64330031803,
  64351645139, 64372658981, 64393073297, 64412888063, 64432103261, 64450718879, 64468734911, 64486151357, 64502968223, 64519185521,
  64534803268, 64549821486, 64564240202, 64578059450, 64591279269, 64603899702, 64615920797, 64627342607, 64638165190, 64648388606,
  64658012922, 64667038206, 64675464532, 64683291977, 64690520622, 64697150550, 64703181850, 64708614611, 64713448928, 64717684897,
  64721322618, 64724362195, 64726803732, 64728647337, 64729893119, 64730541193, 64730591673, 64730044675, 64728900318, 64727158721,
  64724820006, 64721884295, 64718351713, 64714222385, 64709496438, 64704173999, 64698255197, 64691740161, 64684629020, 64676921904,
  64668618944, 64659720270, 64650226013, 64640136303, 64629451270, 64618171044, 64606295755, 64593825531, 64580760500, 64567100789,
  64552846524, 64537997831, 64522554833, 64506517652, 64489886409, 64472661223, 64454842211, 64436429488, 64417423167, 64397823362,
  64377630189, 64356843762, 64335464193, 64313491588, 64290926051, 64267767683, 64244016580, 64219672835, 64194736540, 64169207782,
  64143086643, 64116373201, 64089067530, 64061169697, 64032679764, 64003597790, 63973923826, 63943657919, 63912800110, 63881350433,
  63849308917, 63816675584, 63783450450, 63749633523, 63715224808, 63680224302, 63644631994, 63608447866, 63571671891, 63534304035,
  63496344256, 63457792502, 63418648714, 63378912821, 63338584745, 63297664398, 63256151683, 63214046490, 63171348701, 63128058188,
  63084174811, 63039698418, 62994628846, 62948965920, 62902709452, 62855859242, 62808415075, 62760376725, 62711743951, 62662516496,
  62612694091, 62562276450, 62511263271, 62459654237, 62407449012, 62354647245, 62301248566, 62247252586, 62192658897, 62137467071,
  62081676660, 62025287195, 61968298184, 61910709112, 61852519439, 61793728601, 61734336008, 61674341042, 61613743056, 61552541374,
  61490735289, 61428324061, 61365306915, 61301683039, 61237451584, 61172611660, 61107162332, 61041102621, 60974431497, 60907147879,
  60839250627, 60770738541, 60701610352, 60631864717, 60561500211, 60490515316, 60418908406, 60346677728, 60273824674, 60200350617,
  60126256914, 60051544902, 59976216259, 59900272812, 59823715828, 59746546556, 59668766202, 59590375980, 59511377086, 59431770697,
  59351557974, 59270740033, 59189317998, 59107292976, 59024666055, 58941438306, 58857610755, 58773184383, 58688160207, 58602539280,
  58516322528, 58429510832, 58342105165, 58254106453, 58165515632, 58076333759, 57986561676, 57896200179, 57805250074, 57713712205,
  57621587341, 57528876232, 57435579609, 57341698184, 57247232651, 57152183715, 57056552062, 56960338328, 56863543130, 56766167098,
  56668210841, 56569675011, 56470560178, 56370866800, 56270595377, 56169746389, 56068320842, 55966318721, 55863740479, 55760586549,
  55656857343, 55552553253, 55447674650, 55342221885, 55236195288, 55129595133, 55022421709, 54914675282, 54806356097, 54697464378,
  54588000327, 54477964088, 54367355819, 54256175655, 54144423710, 54032100075, 53919204779, 53805737866, 53691699358, 53577089252,
  53461907522, 53346154118, 53229828964, 53112931961, 52995462943, 52877421762, 52758808242, 52639622182, 52519863355, 52399531507,
  52278626868, 52157150064, 52035100663, 51912478291, 51789282459, 51665512648, 51541168400, 51416249136, 51290754247, 51164683645,
  51038036655, 50910812570, 50783010651, 50654630124, 50525670182, 50396129985, 50266008757, 50135305586, 50004019524, 49872149585,
  49739694852, 49606654261, 49473026712, 49338811172, 49204006457, 49068611677, 48932625673, 48796047130, 48658874688, 48521106940,
  48382742433, 48243779786, 48104217446, 47964053811, 47823287225, 47681915979, 47539938440, 47397352787, 47254157139, 47110349556,
  46965928235, 46820891215, 46675236166, 46528961006, 46382063511, 46234541256, 46086391978, 45937613079, 45788202181, 45638156488,
  45487473342, 45336149934, 45184183349, 45031570598, 44878308567, 44724394011, 44569823595, 44414593865, 44258701245, 44102142042,
  43944912395, 43787008442, 43628426022, 43469160812, 43309208320, 43148563871, 42987222595, 42825179417, 42662429040, 42498965933,
  42334784307, 42169878168, 42004241137, 41837866511, 41670747237, 41502875873, 41334244550, 41164844930, 40994668147, 40823704772,
  40651944665, 40479376922, 40305989756, 40131770340, 39956704619, 39780777029, 39603970145, 39426264159, 39247635239, 39068621955,
  38889222601, 38709435446, 38529258750, 38348752352, 38167943498, 37986737767, 37805133356, 37623124176, 37440712652, 37257896925,
  37074675115, 36891045321, 36707001236, 36522545311, 36337675585, 36152390077, 35966686785, 35780559163, 35594000582, 35407018084,
  35219618796, 35031782107, 34843501158, 34654792496, 34465649230, 34276073899, 34086088193, 33895656335, 33704771182, 33513435226,
  33321655894, 33129420981, 32936728058, 32743574655, 32549958295, 32355876458, 32161331699, 31966321468, 31770838012, 31574878675,
  31378446045, 31181537434, 30984160761, 30786302645, 30587944098, 30389093060, 30189746646, 29989995550, 29789665468, 29588836683,
  29387506180, 29185670904, 28983327756, 28780473595, 28577105237, 28373219451, 28168807060, 27963870647, 27758406841, 27552412221,
  27345883317, 27138816605, 26931202320, 26723043030, 26514335050, 26305074651, 26095258020, 25884874832, 25673927642, 25462412481,
  25250325290, 25037661956, 24824418299, 24610590071, 24396172952, 24181155623, 23965540552, 23749323196, 23532498931, 23315063052,
  23097010772, 22878424993, 22659374086, 22439676708, 22219342465, 21998351072, 21776697024, 21554390101, 21331409209, 21107748548,
  20883497228, 20658554049, 20432912824, 20206567270, 19979510942, 19751737277, 19523239590, 19294028170, 19064078847, 18833384491,
  18601937777, 18369749250, 18136793222, 17903061893, 17668565962, 17433278481, 17197248632, 16960429546, 16722792956, 16484329846,
  16245030926, 16004886687, 15763908227, 15522064622, 15279345577, 15035740537, 14791238608, 14545851086, 14299543941, 14052305301,
  13804122960, 13555018643, 13304963182, 13053891174, 12801843149, 12548792612, 12294702427, 12039598431, 11783420440, 11526203853,
  11267874248, 11008452799, 10747910685, 10486227053, 10223385961, 9959363101, 9694132959, 9427676601, 9159970351, 8890989666,
  8620710775, 8349101319, 8076157208, 7801823054, 7526066967, 7248855323, 6970152316, 6689919674, 6408117532, 6124702242,
  5839628275, 5552846181, 5264314387, 4973960889, 4681723731, 4387535705, 4091323085, 3793004945, 3492492584, 3189687116,
  2884482589, 2576747431, 2266340081, 1953097668, 1636829583, 1317311874, 994270731, 667370794, 336184435, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 929 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 799 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117104652 118012440 1000000 tailC_130_1024 799 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 712034551213 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    712034551213 * 907788 ^ 250 ≤ 23 * 1000000 ^ 250 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 23 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 929, (runPrimalTours 929 130 1024 250 (gsInitList180 929)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 929) (b := 130) (epsP := 1024) (s_sub_b := 799) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117104652) (bp := 118012440) (p := 907788) (q := 1000000)
    (D := 1000000000) (A := 712034551213) (B := 23) (t := 250)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 929 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 759) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 929 170 44000 5 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 759) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 929 170 44000 19 u130 = c170_out := by
  have ha0 : runPrimalTours 929 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 929 170 44000 19 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 929 170 44000 t u130) (show (19 : Nat) = 14 + 5 from rfl)).trans
      ((runPrimalTours_add 929 170 44000 14 5 u130).trans
        ((congrArg (runPrimalTours 929 170 44000 5) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 929 171 44000 5 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 758) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_all : runPrimalTours 929 172 44000 2 c171_out = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 757) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 929 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 929 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) = 276396876 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 929 W14_D_FIN W14_EPS_172 (runCone 929 w14OuterCone c172_out) = 276396876 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 276396876 D24 (37792057 * 37792057) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 929 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 929 929 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 929 929 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 929, (gsSchedUQ24_180 929 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 929 w14OuterStages = (runPrimalTours 929 172 W14_EPS_172 2 (runPrimalTours 929 171 W14_EPS_172 5 (runPrimalTours 929 170 W14_EPS_172 19 (runPrimalTours 929 130 W14_EPS_PRE 250 (gsInitList180 929))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 929 w14OuterStages = (runPrimalTours 929 172 44000 2 (runPrimalTours 929 171 44000 5 (runPrimalTours 929 170 44000 19 (runPrimalTours 929 130 1024 250 (gsInitList180 929))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 929, (runPrimalTours 929 170 44000 19 (runPrimalTours 929 130 1024 250 (gsInitList180 929))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 19 h_stage0_le r hr
  have h2 : ∀ r ≤ 929, (runPrimalTours 929 171 44000 5 (runPrimalTours 929 170 44000 19 (runPrimalTours 929 130 1024 250 (gsInitList180 929)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 929 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 929) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 929) (le_refl 929)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 929) (le_refl 929)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 276396876 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 929 W14_D_FIN W14_EPS_172
            (runCone 929 w14OuterCone (gsSchedUQ24_180 929 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 929 W14_D_FIN W14_EPS_172 (runCone 929 w14OuterCone c172_out) := hmono_n
      _ = 276396876 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((276396876 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((37792057 * 37792057 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
