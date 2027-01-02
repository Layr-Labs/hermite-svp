import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 923` Hermite Multiplier (`gamma = 35797959 / 10000 = 3579.795900`)

Certifies the complete Wave-16 outer schedule (`130x250 -> 170x19 -> 171x7 -> 172x1` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `274577964` (`gamma_exact = 3579.795675 <= 3579.795900`).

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
def W14_GAMMA_NUM : Nat := 35797959
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 250 W14_EPS_PRE
  , .primal 170 19 W14_EPS_172
  , .primal 171 7 W14_EPS_172
  , .primal 172 1 W14_EPS_172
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
[0, 2328868736, 4652685696, 6971450880, 9285164288, 11593825920, 13897435776, 16195993856, 18489500160, 20777954688,
  23061357440, 25339708416, 27613007616, 29881255040, 32144450688, 34402594560, 36655686656, 38903726976, 41146715520, 43384652288,
  45617537280, 47845370496, 50068151936, 52285881600, 54498559488, 56706185600, 58908759936, 61106282496, 63298753280, 65486172288,
  67668539520, 69845854976, 72018118656, 74185330560, 76347490688, 78504599040, 80656655616, 82803660416, 84945613440, 87082514688,
  89214364160, 91341161856, 93462907776, 95579601920, 97691244288, 99797834880, 101899373696, 103995860736, 106087296000, 108173679488,
  110255011200, 112331291136, 114402519296, 116468695680, 118529820288, 120585893120, 122636914176, 124682883456, 126723800960, 128759666688,
  130790480640, 132816242816, 134836953216, 136852611840, 138863218688, 140868773760, 142869277056, 144864728576, 146855128320, 148840476288,
  150820772480, 152796016896, 154766209536, 156731350400, 158691439488, 160646476800, 162596462336, 164541396096, 166481278080, 168416108288,
  170345886720, 172270613376, 174190288256, 176104911360, 178014482688, 179919002240, 181818470016, 183712886016, 185602250240, 187486562688,
  189365823360, 191240032256, 193109189376, 194973294720, 196832348288, 198686350080, 200535300096, 202379198336, 204218044800, 206051839488,
  207880582400, 209704273536, 211522912896, 213336500480, 215145036288, 216948520320, 218746952576, 220540333056, 222328661760, 224111938688,
  225890163840, 227663337216, 229431458816, 231194528640, 232952546688, 234705512960, 236453427456, 238196290176, 239934101120, 241666860288,
  243394567680, 245117223296, 246834827136, 248547379200, 250254879488, 251957328000, 253654724736, 255347069696, 257034362880, 258716604288,
  260393793920, 262065931776, 263733017856, 265395052160, 267052034688, 268703965440, 270350844416, 271992671616, 273629447040, 275261170688,
  276887842560, 278509462656, 280126030976, 281737547520, 283344012288, 284945425280, 286541786496, 288133095936, 289719353600, 291300559488,
  292876713600, 294447815936, 296013866496, 297574865280, 299130812288, 300681707520, 302227550976, 303768342656, 305304082560, 306834770688,
  308360407040, 309880991616, 311396524416, 312907005440, 314412434688, 315912812160, 317408137856, 318898411776, 320383633920, 321863804288,
  323338922880, 324808989696, 326274004736, 327733968000, 329188879488, 330638739200, 332083547136, 333523303296, 334958007680, 336387660288,
  337812261120, 339231810176, 340646307456, 342055752960, 343460146688, 344859488640, 346253778816, 347643017216, 349027203840, 350406338688,
  351780421760, 353149453056, 354513432576, 355872360320, 357226236288, 358575060480, 359918832896, 361257553536, 362591222400, 363919839488,
  365243404800, 366561918336, 367875380096, 369183790080, 370487148288, 371785454720, 373078709376, 374366912256, 375650063360, 376928162688,
  378201210240, 379469206016, 380732150016, 381990042240, 383242882688, 384490671360, 385733408256, 386971093376, 388203726720, 389431308288,
  390653838080, 391871316096, 393083742336, 394291116800, 395493439488, 396690710400, 397882929536, 399070096896, 400252212480, 401429276288,
  402601288320, 403768248576, 404930157056, 406087013760, 407238818688, 408385571840, 409527273216, 410663922816, 411795520640, 412922066688,
  414043560960, 415160003456, 416271394176, 417377733120, 418479020288, 419575255680, 420666439296, 421752571136, 422833651200, 423909679488,
  424980656000, 426046580736, 427107453696, 428163274880, 429214044288, 430259761920, 431300427776, 432336041856, 433366604160, 434392114688,
  435412573440, 436427980416, 437438335616, 438443639040, 439443890688, 440439090560, 441429238656, 442414334976, 443394379520, 444369372288,
  445339313280, 446304202496, 447264039936, 448218825600, 449168559488, 450113241600, 451052871936, 451987450496, 452916977280, 453841452288,
  454760875520, 455675246976, 456584566656, 457488834560, 458388050688, 459282215040, 460171327616, 461055388416, 461934397440, 462808354688,
  463677260160, 464541113856, 465399915776, 466253665920, 467102364288, 467946010880, 468784605696, 469618148736, 470446640000, 471270079488,
  472088467200, 472901803136, 473710087296, 474513319680, 475311500288, 476104629120, 476892706176, 477675731456, 478453704960, 479226626688,
  479994496640, 480757314816, 481515081216, 482267795840, 483015458688, 483758069760, 484495629056, 485228136576, 485955592320, 486677996288,
  487395348480, 488107648896, 488814897536, 489517094400, 490214239488, 490906332800, 491593374336, 492275364096, 492952302080, 493624188288,
  494291022720, 494952805376, 495609536256, 496261215360, 496907842688, 497549418240, 498185942016, 498817414016, 499443834240, 500065202688,
  500681519360, 501292784256, 501898997376, 502500158720, 503096268288, 503687326080, 504273332096, 504854286336, 505430188800, 506001039488,
  506566838400, 507127585536, 507683280896, 508233924480, 508779516288, 509320056320, 509855544576, 510385981056, 510911365760, 511431698688,
  511946979840, 512457209216, 512962386816, 513462512640, 513957586688, 514447608960, 514932579456, 515412498176, 515887365120, 516357180288,
  516821943680, 517281655296, 517736315136, 518185923200, 518630479488, 519069984000, 519504436736, 519933837696, 520358186880, 520777484288,
  521191729920, 521600923776, 522005065856, 522404156160, 522798194688, 523187181440, 523571116416, 523949999616, 524323831040, 524692610688,
  525056338560, 525415014656, 525768638976, 526117211520, 526460732288, 526799201280, 527132618496, 527460983936, 527784297600, 528102559488,
  528415769600, 528723927936, 529027034496, 529325089280, 529618092288, 529906043520, 530188942976, 530466790656, 530739586560, 531007330688,
  531270023040, 531527663616, 531780252416, 532027789440, 532270274688, 532507708160, 532740089856, 532967419776, 533189697920, 533406924288,
  533619098880, 533826221696, 534028292736, 534225312000, 534417279488, 534604195200, 534786059136, 534962871296, 535134631680, 535301340288,
  535462997120, 535619602176, 535771155456, 535917656960, 536059106688, 536195504640, 536326850816, 536453145216, 536574387840, 536690578688,
  536801717760, 536907805056, 537008840576, 537104824320, 537195756288, 537281636480, 537362464896, 537438241536, 537508966400, 537574639488,
  537635260800, 537690830336, 537741348096, 537786814080, 537827228288, 537862590720, 537892901376, 537918160256, 537938367360, 537953522688,
  537963626240, 537968678016, 537968678016, 537963626240, 537953522688, 537938367360, 537918160256, 537892901376, 537862590720, 537827228288,
  537786814080, 537741348096, 537690830336, 537635260800, 537574639488, 537508966400, 537438241536, 537362464896, 537281636480, 537195756288,
  537104824320, 537008840576, 536907805056, 536801717760, 536690578688, 536574387840, 536453145216, 536326850816, 536195504640, 536059106688,
  535917656960, 535771155456, 535619602176, 535462997120, 535301340288, 535134631680, 534962871296, 534786059136, 534604195200, 534417279488,
  534225312000, 534028292736, 533826221696, 533619098880, 533406924288, 533189697920, 532967419776, 532740089856, 532507708160, 532270274688,
  532027789440, 531780252416, 531527663616, 531270023040, 531007330688, 530739586560, 530466790656, 530188942976, 529906043520, 529618092288,
  529325089280, 529027034496, 528723927936, 528415769600, 528102559488, 527784297600, 527460983936, 527132618496, 526799201280, 526460732288,
  526117211520, 525768638976, 525415014656, 525056338560, 524692610688, 524323831040, 523949999616, 523571116416, 523187181440, 522798194688,
  522404156160, 522005065856, 521600923776, 521191729920, 520777484288, 520358186880, 519933837696, 519504436736, 519069984000, 518630479488,
  518185923200, 517736315136, 517281655296, 516821943680, 516357180288, 515887365120, 515412498176, 514932579456, 514447608960, 513957586688,
  513462512640, 512962386816, 512457209216, 511946979840, 511431698688, 510911365760, 510385981056, 509855544576, 509320056320, 508779516288,
  508233924480, 507683280896, 507127585536, 506566838400, 506001039488, 505430188800, 504854286336, 504273332096, 503687326080, 503096268288,
  502500158720, 501898997376, 501292784256, 500681519360, 500065202688, 499443834240, 498817414016, 498185942016, 497549418240, 496907842688,
  496261215360, 495609536256, 494952805376, 494291022720, 493624188288, 492952302080, 492275364096, 491593374336, 490906332800, 490214239488,
  489517094400, 488814897536, 488107648896, 487395348480, 486677996288, 485955592320, 485228136576, 484495629056, 483758069760, 483015458688,
  482267795840, 481515081216, 480757314816, 479994496640, 479226626688, 478453704960, 477675731456, 476892706176, 476104629120, 475311500288,
  474513319680, 473710087296, 472901803136, 472088467200, 471270079488, 470446640000, 469618148736, 468784605696, 467946010880, 467102364288,
  466253665920, 465399915776, 464541113856, 463677260160, 462808354688, 461934397440, 461055388416, 460171327616, 459282215040, 458388050688,
  457488834560, 456584566656, 455675246976, 454760875520, 453841452288, 452916977280, 451987450496, 451052871936, 450113241600, 449168559488,
  448218825600, 447264039936, 446304202496, 445339313280, 444369372288, 443394379520, 442414334976, 441429238656, 440439090560, 439443890688,
  438443639040, 437438335616, 436427980416, 435412573440, 434392114688, 433366604160, 432336041856, 431300427776, 430259761920, 429214044288,
  428163274880, 427107453696, 426046580736, 424980656000, 423909679488, 422833651200, 421752571136, 420666439296, 419575255680, 418479020288,
  417377733120, 416271394176, 415160003456, 414043560960, 412922066688, 411795520640, 410663922816, 409527273216, 408385571840, 407238818688,
  406087013760, 404930157056, 403768248576, 402601288320, 401429276288, 400252212480, 399070096896, 397882929536, 396690710400, 395493439488,
  394291116800, 393083742336, 391871316096, 390653838080, 389431308288, 388203726720, 386971093376, 385733408256, 384490671360, 383242882688,
  381990042240, 380732150016, 379469206016, 378201210240, 376928162688, 375650063360, 374366912256, 373078709376, 371785454720, 370487148288,
  369183790080, 367875380096, 366561918336, 365243404800, 363919839488, 362591222400, 361257553536, 359918832896, 358575060480, 357226236288,
  355872360320, 354513432576, 353149453056, 351780421760, 350406338688, 349027203840, 347643017216, 346253778816, 344859488640, 343460146688,
  342055752960, 340646307456, 339231810176, 337812261120, 336387660288, 334958007680, 333523303296, 332083547136, 330638739200, 329188879488,
  327733968000, 326274004736, 324808989696, 323338922880, 321863804288, 320383633920, 318898411776, 317408137856, 315912812160, 314412434688,
  312907005440, 311396524416, 309880991616, 308360407040, 306834770688, 305304082560, 303768342656, 302227550976, 300681707520, 299130812288,
  297574865280, 296013866496, 294447815936, 292876713600, 291300559488, 289719353600, 288133095936, 286541786496, 284945425280, 283344012288,
  281737547520, 280126030976, 278509462656, 276887842560, 275261170688, 273629447040, 271992671616, 270350844416, 268703965440, 267052034688,
  265395052160, 263733017856, 262065931776, 260393793920, 258716604288, 257034362880, 255347069696, 253654724736, 251957328000, 250254879488,
  248547379200, 246834827136, 245117223296, 243394567680, 241666860288, 239934101120, 238196290176, 236453427456, 234705512960, 232952546688,
  231194528640, 229431458816, 227663337216, 225890163840, 224111938688, 222328661760, 220540333056, 218746952576, 216948520320, 215145036288,
  213336500480, 211522912896, 209704273536, 207880582400, 206051839488, 204218044800, 202379198336, 200535300096, 198686350080, 196832348288,
  194973294720, 193109189376, 191240032256, 189365823360, 187486562688, 185602250240, 183712886016, 181818470016, 179919002240, 178014482688,
  176104911360, 174190288256, 172270613376, 170345886720, 168416108288, 166481278080, 164541396096, 162596462336, 160646476800, 158691439488,
  156731350400, 154766209536, 152796016896, 150820772480, 148840476288, 146855128320, 144864728576, 142869277056, 140868773760, 138863218688,
  136852611840, 134836953216, 132816242816, 130790480640, 128759666688, 126723800960, 124682883456, 122636914176, 120585893120, 118529820288,
  116468695680, 114402519296, 112331291136, 110255011200, 108173679488, 106087296000, 103995860736, 101899373696, 99797834880, 97691244288,
  95579601920, 93462907776, 91341161856, 89214364160, 87082514688, 84945613440, 82803660416, 80656655616, 78504599040, 76347490688,
  74185330560, 72018118656, 69845854976, 67668539520, 65486172288, 63298753280, 61106282496, 58908759936, 56706185600, 54498559488,
  52285881600, 50068151936, 47845370496, 45617537280, 43384652288, 41146715520, 38903726976, 36655686656, 34402594560, 32144450688,
  29881255040, 27613007616, 25339708416, 23061357440, 20777954688, 18489500160, 16195993856, 13897435776, 11593825920, 9285164288,
  6971450880, 4652685696, 2328868736, 0]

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
[0, 332310000, 663900495, 994771484, 1324922968, 1654354946, 1983067419, 2311060386, 2638333848, 2964887804,
  3290722255, 3615837200, 3940232640, 4263908574, 4586865003, 4909101926, 5230619344, 5551417256, 5871495663, 6190854565,
  6509493961, 6827413852, 7144614237, 7461095117, 7776856491, 8091898360, 8406220724, 8719823582, 9032706935, 9344870783,
  9656315125, 9967039962, 10277045294, 10586331121, 10894897443, 11202744260, 11509871572, 11816279379, 12121967681, 12426936478,
  12731185770, 13034715557, 13337525839, 13639616616, 13940987889, 14241639657, 14541571920, 14840784679, 15139277933, 15437051683,
  15734105928, 16030440669, 16326055906, 16620951638, 16915127866, 17208584590, 17501321809, 17793339524, 18084637735, 18375216442,
  18665075645, 18954215344, 19242635539, 19530336229, 19817317415, 20103579097, 20389121275, 20673943949, 20958047119, 21241430785,
  21524094947, 21806039605, 22087264759, 22367770409, 22647556554, 22926623195, 23204970332, 23482597965, 23759506093, 24035694717,
  24311163837, 24585913452, 24859943563, 25133254169, 25405845270, 25677716867, 25948868959, 26219301546, 26489014628, 26758008205,
  27026282277, 27293836844, 27560671905, 27826787461, 28092183511, 28356860056, 28620817095, 28884054628, 29146572656, 29408371178,
  29669450194, 29929809703, 30189449706, 30448370203, 30706571193, 30964052677, 31220814654, 31476857124, 31732180088, 31986783545,
  32240667495, 32493831938, 32746276874, 32998002302, 33249008223, 33499294637, 33748861543, 33997708942, 34245836834, 34493245218,
  34739934095, 34985903464, 35231153326, 35475683680, 35719494527, 35962585866, 36204957698, 36446610022, 36687542839, 36927756148,
  37167249950, 37406024245, 37644079033, 37881414314, 38118030088, 38353926355, 38589103116, 38823560370, 39057298118, 39290316359,
  39522615094, 39754194324, 39985054048, 40215194267, 40444614980, 40673316188, 40901297892, 41128560091, 41355102786, 41580925977,
  41806029664, 42030413848, 42254078528, 42477023705, 42699249380, 42920755552, 43141542222, 43361609390, 43580957056, 43799585221,
  44017493885, 44234683048, 44451152710, 44666902872, 44881933533, 45096244694, 45309836355, 45522708517, 45734861179, 45946294342,
  46157008005, 46367002169, 46576276834, 46784832000, 46992667667, 47199783835, 47406180503, 47611857672, 47816815342, 48021053513,
  48224572185, 48427371357, 48629451030, 48830811203, 49031451876, 49231373049, 49430574721, 49629056892, 49826819562, 50023862731,
  50220186398, 50415790563, 50610675226, 50804840386, 50998286043, 51191012196, 51383018845, 51574305990, 51764873630, 51954721764,
  52143850392, 52332259514, 52519949128, 52706919235, 52893169834, 53078700924, 53263512505, 53447604576, 53630977136, 53813630186,
  53995563724, 54176777750, 54357272263, 54537047263, 54716102750, 54894438723, 55072055181, 55248952124, 55425129551, 55600587462,
  55775325857, 55949344735, 56122644096, 56295223940, 56467084266, 56638225074, 56808646364, 56978348135, 57147330388, 57315593122,
  57483136337, 57649960033, 57816064210, 57981448869, 58146114009, 58310059631, 58473285734, 58635792319, 58797579386, 58958646936,
  59118994969, 59278623486, 59437532487, 59595721972, 59753191943, 59909942400, 60065973344, 60221284775, 60375876695, 60529749104,
  60682902003, 60835335394, 60987049277, 61138043654, 61288318525, 61437873892, 61586709757, 61734826120, 61882222983, 62028900348,
  62174858215, 62320096587, 62464615465, 62608414850, 62751494744, 62893855148, 63035496064, 63176417493, 63316619437, 63456101898,
  63594864877, 63732908375, 63870232394, 64006836936, 64142722001, 64277887591, 64412333707, 64546060351, 64679067523, 64811355224,
  64942923455, 65073772217, 65203901510, 65333311335, 65462001692, 65589972580, 65717224000, 65843755951, 65969568433, 66094661446,
  66219034988, 66342689059, 66465623658, 66587838783, 66709334433, 66830110606, 66950167300, 67069504514, 67188122246, 67306020493,
  67423199253, 67539658524, 67655398303, 67770418588, 67884719375, 67998300662, 68111162446, 68223304724, 68334727493, 68445430749,
  68555414490, 68664678712, 68773223412, 68881048587, 68988154233, 69094540347, 69200206926, 69305153967, 69409381466, 69512889420,
  69615677826, 69717746681, 69819095982, 69919725726, 70019635911, 70118826533, 70217297590, 70315049080, 70412081001, 70508393350,
  70603986125, 70698859325, 70793012948, 70886446992, 70979161457, 71071156341, 71162431643, 71252987363, 71342823501, 71431940056,
  71520337029, 71608014420, 71694972230, 71781210460, 71866729110, 71951528183, 72035607680, 72118967602, 72201607953, 72283528734,
  72364729949, 72445211601, 72524973693, 72604016229, 72682339212, 72759942647, 72836826539, 72912990892, 72988435711, 73063161002,
  73137166770, 73210453021, 73283019761, 73354866996, 73425994732, 73496402977, 73566091737, 73635061020, 73703310832, 73770841181,
  73837652075, 73903743521, 73969115528, 74033768103, 74097701254, 74160914989, 74223409317, 74285184245, 74346239781, 74406575934,
  74466192711, 74525090121, 74583268171, 74640726868, 74697466220, 74753486235, 74808786919, 74863368278, 74917230319, 74970373048,
  75022796470, 75074500590, 75125485412, 75175750940, 75225297178, 75274124127, 75322231790, 75369620167, 75416289258, 75462239062,
  75507469577, 75551980800, 75595772726, 75638845350, 75681198664, 75722832660, 75763747328, 75803942655, 75843418628, 75882175232,
  75920212450, 75957530265, 75994128658, 76030007610, 76065167101, 76099607109, 76133327613, 76166328592, 76198610023, 76230171883,
  76261014151, 76291136804, 76320539819, 76349223174, 76377186847, 76404430817, 76430955063, 76456759564, 76481844300, 76506209252,
  76529854401, 76552779729, 76574985220, 76596470857, 76617236625, 76637282510, 76656608500, 76675214582, 76693100746, 76710266982,
  76726713282, 76742439639, 76757446047, 76771732502, 76785299001, 76798145542, 76810272125, 76821678751, 76832365422, 76842332143,
  76851578919, 76860105757, 76867912666, 76874999656, 76881366738, 76887013926, 76891941235, 76896148681, 76899636281, 76902404054,
  76904452021, 76905780204, 76906388626, 76906277312, 76905446287, 76903895579, 76901625215, 76898635226, 76894925641, 76890496493,
  76885347814, 76879479637, 76872891997, 76865584930, 76857558471, 76848812657, 76839347526, 76829163116, 76818259465, 76806636613,
  76794294599, 76781233462, 76767453242, 76752953980, 76737735715, 76721798487, 76705142335, 76687767299, 76669673418, 76650860730,
  76631329273, 76611079084, 76590110200, 76568422655, 76546016484, 76522891720, 76499048394, 76474486536, 76449206174, 76423207335,
  76396490044, 76369054323, 76340900192, 76312027669, 76282436769, 76252127504, 76221099883, 76189353912, 76156889594, 76123706927,
  76089805907, 76055186525, 76019848768, 75983792618, 75947018052, 75909525042, 75871313555, 75832383553, 75792734990, 75752367816,
  75711281973, 75669477396, 75626954013, 75583711744, 75539750500, 75495070185, 75449670692, 75403551905, 75356713698, 75309155934,
  75260878464, 75211881126, 75162163746, 75111726136, 75060568091, 75008689391, 74956089797, 74902769090, 74848727067, 74793963544,
  74738478352, 74682271339, 74625342368, 74567691323, 74509318099, 74450222605, 74390404765, 74329864517, 74268601812, 74206616615,
  74143908904, 74080478669, 74016325912, 73951450646, 73885852897, 73819532700, 73752490103, 73684725162, 73616237943, 73547028522,
  73477096985, 73406443425, 73335067944, 73262970652, 73190151666, 73116611111, 73042349119, 72967365829, 72891661385, 72815235937,
  72738089641, 72660222659, 72581635155, 72502327300, 72422299269, 72341551239, 72260083392, 72177895917, 72094989017, 72011362895,
  71927017755, 71841953803, 71756171245, 71669670287, 71582451136, 71494513996, 71405859077, 71316486587, 71226396732, 71135589715,
  71044065737, 70951824996, 70858867687, 70765194001, 70670804125, 70575698242, 70479876530, 70383339163, 70286086309, 70188118130,
  70089434782, 69990036416, 69889923177, 69789095204, 69687552628, 69585295572, 69482324149, 69378638463, 69274238610, 69169124675,
  69063296731, 68956754842, 68849499059, 68741529423, 68632845960, 68523448686, 68413337600, 68302512691, 68190973934, 68078721285,
  67965754687, 67852074066, 67737679329, 67622570369, 67506747057, 67390209249, 67272956778, 67154989458, 67036307083, 66916909423,
  66796796226, 66675967217, 66554422096, 66432160537, 66309182188, 66185486670, 66061073574, 65935942462, 65810092867, 65683524288,
  65556236192, 65428228009, 65299499133, 65170048919, 65039876682, 64908981696, 64777363190, 64645020346, 64511952299, 64378158132,
  64243636874, 64108387497, 63972408912, 63835699965, 63698259433, 63560086020, 63421178352, 63281534970, 63141154322, 63000034757,
  62858174515, 62715571713, 62572224335, 62428130211, 62283286997, 62137692139, 61991347759, 61844256025, 61696418985, 61547838526,
  61398516580, 61248455043, 61097656494, 60946122151, 60793853841, 60640853353, 60487122440, 60332662815, 60177476157, 60021564105,
  59864928262, 59707570148, 59549491290, 59390693179, 59231177268, 59070944971, 58909997665, 58748336640, 58585963198, 58422878601,
  58259084074, 58094580802, 57929369882, 57763452422, 57596829491, 57429502119, 57261471296, 57092737973, 56923303060, 56753167428,
  56582331853, 56410797126, 56238563994, 56065633165, 55892005305, 55717681038, 55542661621, 55366948827, 55190543020, 55013444636,
  54835653952, 54657171200, 54477996685, 54298130548, 54117572884, 53936324473, 53754385311, 53571755346, 53388434478, 53204422559,
  53019719391, 52834324726, 52648238398, 52461460056, 52273989296, 52085825663, 51896968784, 51707418093, 51517172968, 51326232875,
  51134597076, 50942265217, 50749236586, 50555510260, 50361085254, 50165960518, 49970134938, 49773607493, 49576376933, 49378441939,
  49179801120, 48980453013, 48780396252, 48579629220, 48378150223, 48175957484, 47973049409, 47769424190, 47565079531, 47360013466,
  47154223840, 46947708229, 46740464426, 46532489780, 46323781931, 46114337966, 45904155156, 45693230574, 45481561153, 45269143729,
  45055974974, 44842051391, 44627369364, 44411925122, 44195714737, 43978734126, 43760978991, 43542445034, 43323127566, 43103021689,
  42882122285, 42660423999, 42437921224, 42214608091, 41990478440, 41765525809, 41539743407, 41313124176, 41085660559, 40857344583,
  40628167820, 40398121341, 40167195665, 39935380704, 39702665690, 39469039124, 39234488590, 38999000680, 38762560844, 38525153186,
  38286760219, 38047362502, 37806938190, 37565462374, 37322905356, 37079872690, 36836372298, 36592390801, 36347909214, 36102935480,
  35857466717, 35611593621, 35365141891, 35118191814, 34870740377, 34622784528, 34374321171, 34125347169, 33875859339, 33625854456,
  33375323344, 33124268591, 32872686828, 32620574639, 32367928556, 32114745059, 31861014387, 31606739112, 31351915552, 31096539983,
  30840608595, 30584111067, 30327049958, 30069421304, 29811221049, 29552445086, 29293089238, 29033149263, 28772620844, 28511492667,
  28249767206, 27987439922, 27724506196, 27460961328, 27196800537, 26932106729, 26666948282, 26401143858, 26134703069, 25867605636,
  25599846058, 25331434123, 25062348743, 24792584125, 24522229385, 24251183331, 23979439782, 23706992462, 23433834933, 23159960640,
  22885362905, 22610052026, 22334003841, 22057211228, 21779666871, 21501381325, 21222328909, 20942501834, 20661910808, 20380528893,
  20098405282, 19815493115, 19531764138, 19247209345, 18961819458, 18675584981, 18388517024, 18100584676, 17811777655, 17522085421,
  17231497093, 16940023983, 16647632076, 16354309517, 16060044117, 15764857618, 15468720870, 15171568490, 14873441026, 14574312006,
  14274144315, 13972963812, 13670710337, 13367419314, 13063016348, 12757522639, 12450909396, 12143155797, 11834245931, 11524155525,
  11212859102, 10900337764, 10586567877, 10271524942, 9955185234, 9637516442, 9318514530, 8998124167, 8676313524, 8353049042,
  8028294988, 7702013168, 7374163801, 7044703332, 6713586336, 6380763474, 6046193300, 5709803950, 5371533626, 5031315299,
  4689075447, 4344733381, 3998200675, 3649378769, 3298162101, 2944419578, 2588010234, 2228771967, 1866515191, 1501017385,
  1132006889, 759151924, 382032025, 0]

private def eVec130 : List Nat :=
[0, 4246752, 8489159, 12727177, 16960758, 21189858, 25414431, 29634433, 33849816, 38060537,
  42266551, 46467812, 50664276, 54855898, 59042633, 63224436, 67401264, 71573072, 75739816, 79901452,
  84057935, 88209222, 92355269, 96496032, 100631468, 104761533, 108886184, 113005378, 117119071, 121227220,
  125329783, 129426716, 133517977, 137603524, 141683314, 145757303, 149825451, 153887715, 157944053, 161994423,
  166038783, 170077092, 174109307, 178135388, 182155293, 186168980, 190176409, 194177539, 198172328, 202160737,
  206142723, 210118247, 214087269, 218049747, 222005642, 225954914, 229897522, 233833427, 237762589, 241684969,
  245600526, 249509222, 253411018, 257305874, 261193750, 265074610, 268948412, 272815120, 276674694, 280527097,
  284372289, 288210232, 292040889, 295864222, 299680193, 303488764, 307289898, 311083557, 314869705, 318648303,
  322419315, 326182705, 329938434, 333686468, 337426768, 341159299, 344884025, 348600909, 352309916, 356011009,
  359704153, 363389312, 367066451, 370735535, 374396527, 378049394, 381694100, 385330610, 388958890, 392578905,
  396190621, 399794004, 403389018, 406975631, 410553808, 414123516, 417684721, 421237390, 424781488, 428316984,
  431843843, 435362034, 438871522, 442372276, 445864263, 449347451, 452821807, 456287299, 459743895, 463191564,
  466630273, 470059991, 473480687, 476892329, 480294887, 483688328, 487072623, 490447741, 493813650, 497170321,
  500517723, 503855825, 507184599, 510504014, 513814040, 517114648, 520405808, 523687491, 526959668, 530222309,
  533475386, 536718869, 539952731, 543176943, 546391477, 549596304, 552791396, 555976725, 559152264, 562317985,
  565473860, 568619863, 571755965, 574882141, 577998362, 581104603, 584200836, 587287035, 590363175, 593429228,
  596485169, 599530971, 602566610, 605592059, 608607293, 611612287, 614607015, 617591453, 620565575, 623529358,
  626482776, 629425805, 632358421, 635280599, 638192316, 641093548, 643984271, 646864461, 649734096, 652593151,
  655441605, 658279433, 661106614, 663923124, 666728942, 669524043, 672308408, 675082013, 677844836, 680596856,
  683338052, 686068401, 688787882, 691496475, 694194159, 696880911, 699556713, 702221542, 704875380, 707518205,
  710149998, 712770738, 715380405, 717978981, 720566446, 723142780, 725707964, 728261979, 730804806, 733336426,
  735856822, 738365973, 740863863, 743350473, 745825785, 748289781, 750742443, 753183755, 755613698, 758032256,
  760439410, 762835146, 765219445, 767592291, 769953667, 772303558, 774641947, 776968818, 779284156, 781587944,
  783880167, 786160810, 788429857, 790687293, 792933104, 795167275, 797389790, 799600637, 801799799, 803987263,
  806163016, 808327043, 810479330, 812619864, 814748631, 816865619, 818970814, 821064203, 823145774, 825215514,
  827273409, 829319449, 831353621, 833375912, 835386311, 837384807, 839371387, 841346040, 843308755, 845259521,
  847198327, 849125162, 851040016, 852942877, 854833736, 856712582, 858579405, 860434196, 862276945, 864107641,
  865926277, 867732841, 869527326, 871309722, 873080021, 874838213, 876584290, 878318244, 880040067, 881749750,
  883447286, 885132667, 886805885, 888466932, 890115802, 891752487, 893376981, 894989275, 896589364, 898177241,
  899752900, 901316334, 902867537, 904406504, 905933227, 907447703, 908949924, 910439887, 911917585, 913383013,
  914836167, 916277042, 917705633, 919121936, 920525946, 921917659, 923297071, 924664179, 926018978, 927361465,
  928691637, 930009490, 931315021, 932608227, 933889105, 935157653, 936413868, 937657748, 938889290, 940108493,
  941315354, 942509871, 943692044, 944861870, 946019348, 947164477, 948297255, 949417683, 950525759, 951621483,
  952704854, 953775871, 954834536, 955880847, 956914805, 957936409, 958945662, 959942562, 960927111, 961899310,
  962859160, 963806661, 964741816, 965664625, 966575090, 967473214, 968358997, 969232442, 970093551, 970942327,
  971778771, 972602887, 973414677, 974214144, 975001291, 975776122, 976538639, 977288846, 978026748, 978752346,
  979465647, 980166653, 980855368, 981531798, 982195946, 982847817, 983487416, 984114747, 984729817, 985332629,
  985923190, 986501504, 987067578, 987621417, 988163027, 988692413, 989209583, 989714542, 990207296, 990687853,
  991156219, 991612401, 992056405, 992488240, 992907911, 993315427, 993710794, 994094021, 994465116, 994824085,
  995170938, 995505682, 995828326, 996138878, 996437346, 996723740, 996998067, 997260338, 997510561, 997748744,
  997974899, 998189033, 998391157, 998581280, 998759412, 998925563, 999079743, 999221962, 999352231, 999470560,
  999576959, 999671439, 999754012, 999824687, 999883476, 999930391, 999965442, 999988641, 1000000000, 999999530,
  999987243, 999963151, 999927267, 999879602, 999820169, 999748980, 999666048, 999571386, 999465007, 999346923,
  999217148, 999075696, 998922579, 998757811, 998581406, 998393378, 998193740, 997982507, 997759693, 997525312,
  997279379, 997021909, 996752915, 996472414, 996180420, 995876947, 995562012, 995235630, 994897817, 994548587,
  994187957, 993815942, 993432559, 993037824, 992631753, 992214362, 991785668, 991345688, 990894438, 990431936,
  989958197, 989473240, 988977082, 988469740, 987951231, 987421573, 986880784, 986328881, 985765883, 985191808,
  984606673, 984010498, 983403300, 982785098, 982155911, 981515757, 980864656, 980202625, 979529685, 978845854,
  978151152, 977445597, 976729211, 976002011, 975264018, 974515252, 973755732, 972985479, 972204512, 971412852,
  970610519, 969797533, 968973915, 968139686, 967294865, 966439475, 965573534, 964697066, 963810090, 962912628,
  962004700, 961086329, 960157535, 959218340, 958268766, 957308833, 956338565, 955357982, 954367106, 953365960,
  952354565, 951332943, 950301118, 949259109, 948206941, 947144636, 946072215, 944989702, 943897119, 942794489,
  941681834, 940559178, 939426542, 938283951, 937131426, 935968992, 934796670, 933614485, 932422460, 931220617,
  930008981, 928787574, 927556420, 926315543, 925064965, 923804712, 922534806, 921255271, 919966131, 918667411,
  917359136, 916041328, 914714015, 913377220, 912030969, 910675287, 909310201, 907935734, 906551914, 905158766,
  903756317, 902344593, 900923620, 899493426, 898054036, 896605477, 895147778, 893680964, 892205064, 890720104,
  889226112, 887723116, 886211143, 884690221, 883160379, 881621644, 880074044, 878517608, 876952363, 875378339,
  873795564, 872204066, 870603875, 868995018, 867377524, 865751423, 864116744, 862473514, 860821765, 859161523,
  857492820, 855815683, 854130143, 852436228, 850733969, 849023393, 847304532, 845577414, 843842068, 842098525,
  840346815, 838586965, 836819008, 835042971, 833258885, 831466779, 829666684, 827858628, 826042643, 824218756,
  822387000, 820547402, 818699993, 816844803, 814981862, 813111199, 811232845, 809346828, 807453180, 805551929,
  803643106, 801726740, 799802862, 797871500, 795932685, 793986446, 792032814, 790071818, 788103487, 786127851,
  784144940, 782154784, 780157412, 778152854, 776141139, 774122297, 772096357, 770063349, 768023302, 765976246,
  763922209, 761861222, 759793313, 757718512, 755636848, 753548351, 751453048, 749350969, 747242144, 745126601,
  743004370, 740875478, 738739956, 736597831, 734449133, 732293890, 730132130, 727963884, 725789178, 723608041,
  721420502, 719226589, 717026331, 714819756, 712606891, 710387766, 708162407, 705930844, 703693103, 701449214,
  699199203, 696943099, 694680929, 692412720, 690138501, 687858299, 685572160, 683280129, 680982252, 678678573,
  676369139, 674053991, 671733176, 669406736, 667074714, 664737154, 662394098, 660045588, 657691666, 655332375,
  652967754, 650597846, 648222691, 645842329, 643456800, 641066144, 638670401, 636269610, 633863808, 631453036,
  629037331, 626616732, 624191275, 621760998, 619325938, 616886133, 614441618, 611992430, 609538605, 607080178,
  604617185, 602149660, 599677640, 597201158, 594720248, 592234946, 589745284, 587251296, 584753015, 582250475,
  579743708, 577232746, 574717622, 572198369, 569675017, 567147598, 564616144, 562080685, 559541253, 556997877,
  554450589, 551899418, 549344395, 546785548, 544222908, 541656502, 539086362, 536512514, 533934989, 531353813,
  528769015, 526180623, 523588664, 520993167, 518394158, 515791663, 513185711, 510576328, 507963539, 505347372,
  502727852, 500105005, 497478857, 494849432, 492216757, 489580855, 486941753, 484299475, 481654044, 479005486,
  476353824, 473699082, 471041284, 468380454, 465716614, 463049789, 460380000, 457707271, 455031624, 452353082,
  449671666, 446987400, 444300305, 441610403, 438917715, 436222263, 433524068, 430823151, 428119534, 425413236,
  422704279, 419992682, 417278467, 414561653, 411842261, 409120310, 406395820, 403668810, 400939300, 398207309,
  395472857, 392735961, 389996641, 387254916, 384510804, 381764323, 379015492, 376264328, 373510850, 370755076,
  367997022, 365236707, 362474149, 359709363, 356942368, 354175373, 351408378, 348641383, 345874388, 343107393,
  340340398, 337573403, 334806408, 332039413, 329272418, 326505423, 323738428, 320971433, 318204438, 315437443,
  312670448, 309903453, 307136458, 304369463, 301602468, 298835473, 296068478, 293301483, 290534488, 287767493,
  285000498, 282233503, 279466508, 276699513, 273932518, 271165523, 268398528, 265631533, 262864538, 260097543,
  257330548, 254563553, 251796558, 249029563, 246262568, 243495573, 240728578, 237961583, 235194588, 232427593,
  229660598, 226893603, 224126608, 221359613, 218592618, 215825623, 213058628, 210291633, 207524638, 204757643,
  201990648, 199223653, 196456658, 193689663, 190922668, 188155673, 185388678, 182621683, 179854688, 177087693,
  174320698, 171553703, 168786708, 166019713, 163252718, 160485723, 157718728, 154951733, 152184738, 149417743,
  146650748, 143883753, 141116758, 138349763, 135582768, 132815773, 130048778, 127281783, 124514788, 121747793,
  118980798, 116213803, 113446808, 110679813, 107912818, 105145823, 102378828, 99611833, 96844838, 94077843,
  91310848, 88543853, 85776858, 83009863, 80242868, 77475873, 74708878, 71941883, 69174888, 66407893,
  63640898, 60873903, 58106908, 55339913, 52572918, 49805923, 47038928, 44271933, 41504938, 38737943,
  35970948, 33203952, 30436956, 27669960, 24902964, 22135968, 19368972, 16601976, 13834980, 11067984,
  8300988, 5533992, 2766996, 0]

private def u130 : List Nat :=
[0, 332310001, 663900496, 994771485, 1324922969, 1654354947, 1983067420, 2311060387, 2638333849, 2964887805,
  3290722256, 3615837201, 3940232641, 4263908575, 4586865005, 4909101928, 5230619346, 5551417258, 5871495665, 6190854567,
  6509493963, 6827413854, 7144614239, 7461095119, 7776856493, 8091898362, 8406220726, 8719823584, 9032706937, 9344870786,
  9656315128, 9967039965, 10277045297, 10586331124, 10894897446, 11202744263, 11509871575, 11816279382, 12121967684, 12426936481,
  12731185773, 13034715560, 13337525842, 13639616620, 13940987893, 14241639661, 14541571924, 14840784683, 15139277937, 15437051687,
  15734105932, 16030440673, 16326055910, 16620951642, 16915127870, 17208584594, 17501321813, 17793339528, 18084637740, 18375216447,
  18665075650, 18954215349, 19242635544, 19530336234, 19817317420, 20103579102, 20389121280, 20673943954, 20958047124, 21241430790,
  21524094952, 21806039610, 22087264764, 22367770415, 22647556560, 22926623201, 23204970338, 23482597971, 23759506099, 24035694723,
  24311163843, 24585913458, 24859943569, 25133254175, 25405845276, 25677716873, 25948868965, 26219301552, 26489014634, 26758008212,
  27026282284, 27293836851, 27560671912, 27826787468, 28092183518, 28356860063, 28620817102, 28884054635, 29146572663, 29408371185,
  29669450201, 29929809710, 30189449713, 30448370210, 30706571200, 30964052685, 31220814662, 31476857132, 31732180096, 31986783553,
  32240667503, 32493831946, 32746276882, 32998002310, 33249008231, 33499294645, 33748861551, 33997708950, 34245836842, 34493245226,
  34739934103, 34985903472, 35231153335, 35475683689, 35719494536, 35962585875, 36204957707, 36446610031, 36687542848, 36927756157,
  37167249959, 37406024254, 37644079042, 37881414323, 38118030097, 38353926364, 38589103125, 38823560379, 39057298127, 39290316369,
  39522615104, 39754194334, 39985054058, 40215194277, 40444614990, 40673316198, 40901297902, 41128560101, 41355102796, 41580925987,
  41806029674, 42030413858, 42254078538, 42477023715, 42699249390, 42920755562, 43141542232, 43361609400, 43580957067, 43799585232,
  44017493896, 44234683059, 44451152721, 44666902883, 44881933544, 45096244705, 45309836366, 45522708528, 45734861190, 45946294353,
  46157008016, 46367002180, 46576276845, 46784832011, 46992667678, 47199783846, 47406180514, 47611857683, 47816815354, 48021053525,
  48224572197, 48427371369, 48629451042, 48830811215, 49031451888, 49231373061, 49430574733, 49629056904, 49826819574, 50023862743,
  50220186410, 50415790575, 50610675238, 50804840398, 50998286055, 51191012208, 51383018857, 51574306002, 51764873642, 51954721777,
  52143850405, 52332259527, 52519949141, 52706919248, 52893169847, 53078700937, 53263512518, 53447604589, 53630977149, 53813630199,
  53995563737, 54176777763, 54357272276, 54537047276, 54716102763, 54894438736, 55072055194, 55248952137, 55425129564, 55600587475,
  55775325870, 55949344748, 56122644110, 56295223954, 56467084280, 56638225088, 56808646378, 56978348149, 57147330402, 57315593136,
  57483136351, 57649960047, 57816064224, 57981448883, 58146114023, 58310059645, 58473285748, 58635792333, 58797579400, 58958646950,
  59118994983, 59278623500, 59437532501, 59595721986, 59753191957, 59909942414, 60065973358, 60221284789, 60375876709, 60529749119,
  60682902018, 60835335409, 60987049292, 61138043669, 61288318540, 61437873907, 61586709772, 61734826135, 61882222998, 62028900363,
  62174858230, 62320096602, 62464615480, 62608414865, 62751494759, 62893855163, 63035496079, 63176417508, 63316619452, 63456101913,
  63594864892, 63732908390, 63870232409, 64006836951, 64142722016, 64277887606, 64412333722, 64546060366, 64679067538, 64811355239,
  64942923471, 65073772233, 65203901526, 65333311351, 65462001708, 65589972596, 65717224016, 65843755967, 65969568449, 66094661462,
  66219035004, 66342689075, 66465623674, 66587838799, 66709334449, 66830110622, 66950167316, 67069504530, 67188122262, 67306020509,
  67423199269, 67539658540, 67655398319, 67770418604, 67884719391, 67998300678, 68111162462, 68223304740, 68334727509, 68445430765,
  68555414506, 68664678728, 68773223428, 68881048603, 68988154249, 69094540363, 69200206942, 69305153983, 69409381482, 69512889436,
  69615677843, 69717746698, 69819095999, 69919725743, 70019635928, 70118826550, 70217297607, 70315049097, 70412081018, 70508393367,
  70603986142, 70698859342, 70793012965, 70886447009, 70979161474, 71071156358, 71162431660, 71252987380, 71342823518, 71431940073,
  71520337046, 71608014437, 71694972247, 71781210477, 71866729127, 71951528200, 72035607697, 72118967619, 72201607970, 72283528751,
  72364729966, 72445211618, 72524973710, 72604016246, 72682339229, 72759942664, 72836826556, 72912990909, 72988435728, 73063161019,
  73137166787, 73210453038, 73283019778, 73354867013, 73425994749, 73496402994, 73566091754, 73635061037, 73703310849, 73770841198,
  73837652092, 73903743538, 73969115545, 74033768120, 74097701271, 74160915006, 74223409334, 74285184262, 74346239798, 74406575951,
  74466192728, 74525090138, 74583268188, 74640726885, 74697466237, 74753486252, 74808786936, 74863368295, 74917230336, 74970373065,
  75022796487, 75074500607, 75125485429, 75175750957, 75225297195, 75274124144, 75322231807, 75369620184, 75416289275, 75462239079,
  75507469594, 75551980817, 75595772743, 75638845367, 75681198681, 75722832677, 75763747345, 75803942672, 75843418645, 75882175249,
  75920212467, 75957530282, 75994128675, 76030007627, 76065167118, 76099607126, 76133327630, 76166328609, 76198610040, 76230171900,
  76261014168, 76291136821, 76320539836, 76349223191, 76377186864, 76404430834, 76430955080, 76456759581, 76481844317, 76506209269,
  76529854418, 76552779746, 76574985237, 76596470874, 76617236642, 76637282527, 76656608517, 76675214599, 76693100763, 76710266999,
  76726713299, 76742439656, 76757446064, 76771732519, 76785299018, 76798145559, 76810272142, 76821678768, 76832365439, 76842332160,
  76851578936, 76860105774, 76867912683, 76874999673, 76881366755, 76887013943, 76891941252, 76896148698, 76899636298, 76902404071,
  76904452038, 76905780221, 76906388643, 76906277329, 76905446304, 76903895596, 76901625232, 76898635243, 76894925658, 76890496510,
  76885347831, 76879479654, 76872892014, 76865584947, 76857558488, 76848812674, 76839347543, 76829163133, 76818259482, 76806636630,
  76794294616, 76781233479, 76767453259, 76752953997, 76737735732, 76721798504, 76705142352, 76687767316, 76669673435, 76650860747,
  76631329290, 76611079101, 76590110217, 76568422672, 76546016501, 76522891737, 76499048411, 76474486553, 76449206191, 76423207352,
  76396490061, 76369054340, 76340900209, 76312027686, 76282436786, 76252127521, 76221099900, 76189353929, 76156889611, 76123706944,
  76089805924, 76055186542, 76019848785, 75983792635, 75947018069, 75909525059, 75871313572, 75832383570, 75792735007, 75752367833,
  75711281990, 75669477412, 75626954029, 75583711760, 75539750516, 75495070201, 75449670708, 75403551921, 75356713714, 75309155950,
  75260878480, 75211881142, 75162163762, 75111726152, 75060568107, 75008689407, 74956089813, 74902769106, 74848727083, 74793963560,
  74738478368, 74682271355, 74625342384, 74567691339, 74509318115, 74450222621, 74390404781, 74329864533, 74268601828, 74206616631,
  74143908920, 74080478685, 74016325928, 73951450662, 73885852913, 73819532716, 73752490119, 73684725178, 73616237959, 73547028538,
  73477097001, 73406443441, 73335067960, 73262970668, 73190151682, 73116611126, 73042349134, 72967365844, 72891661400, 72815235952,
  72738089656, 72660222674, 72581635170, 72502327315, 72422299284, 72341551254, 72260083407, 72177895932, 72094989032, 72011362910,
  71927017770, 71841953818, 71756171260, 71669670302, 71582451151, 71494514011, 71405859092, 71316486602, 71226396747, 71135589730,
  71044065752, 70951825011, 70858867702, 70765194016, 70670804140, 70575698257, 70479876545, 70383339178, 70286086324, 70188118145,
  70089434796, 69990036430, 69889923191, 69789095218, 69687552642, 69585295586, 69482324163, 69378638477, 69274238624, 69169124689,
  69063296745, 68956754856, 68849499073, 68741529437, 68632845974, 68523448700, 68413337614, 68302512705, 68190973948, 68078721299,
  67965754701, 67852074080, 67737679343, 67622570383, 67506747071, 67390209263, 67272956792, 67154989472, 67036307097, 66916909437,
  66796796239, 66675967230, 66554422109, 66432160550, 66309182201, 66185486683, 66061073587, 65935942475, 65810092880, 65683524301,
  65556236205, 65428228022, 65299499146, 65170048932, 65039876695, 64908981709, 64777363203, 64645020359, 64511952312, 64378158145,
  64243636887, 64108387510, 63972408925, 63835699978, 63698259446, 63560086033, 63421178365, 63281534983, 63141154334, 63000034769,
  62858174527, 62715571725, 62572224347, 62428130223, 62283287009, 62137692151, 61991347771, 61844256037, 61696418997, 61547838538,
  61398516592, 61248455055, 61097656506, 60946122163, 60793853853, 60640853365, 60487122452, 60332662827, 60177476169, 60021564117,
  59864928274, 59707570160, 59549491302, 59390693190, 59231177279, 59070944982, 58909997676, 58748336651, 58585963209, 58422878612,
  58259084085, 58094580813, 57929369893, 57763452433, 57596829502, 57429502130, 57261471307, 57092737984, 56923303071, 56753167439,
  56582331864, 56410797137, 56238564005, 56065633176, 55892005316, 55717681049, 55542661632, 55366948837, 55190543030, 55013444646,
  54835653962, 54657171210, 54477996695, 54298130558, 54117572894, 53936324483, 53754385321, 53571755356, 53388434488, 53204422569,
  53019719401, 52834324736, 52648238408, 52461460066, 52273989306, 52085825673, 51896968794, 51707418103, 51517172978, 51326232885,
  51134597085, 50942265226, 50749236595, 50555510269, 50361085263, 50165960527, 49970134947, 49773607502, 49576376942, 49378441948,
  49179801129, 48980453022, 48780396261, 48579629229, 48378150232, 48175957493, 47973049418, 47769424199, 47565079540, 47360013475,
  47154223849, 46947708238, 46740464435, 46532489788, 46323781939, 46114337974, 45904155164, 45693230582, 45481561161, 45269143737,
  45055974982, 44842051399, 44627369372, 44411925130, 44195714745, 43978734134, 43760978999, 43542445042, 43323127574, 43103021697,
  42882122293, 42660424007, 42437921232, 42214608099, 41990478448, 41765525816, 41539743414, 41313124183, 41085660566, 40857344590,
  40628167827, 40398121348, 40167195672, 39935380711, 39702665697, 39469039131, 39234488597, 38999000687, 38762560851, 38525153193,
  38286760226, 38047362509, 37806938197, 37565462381, 37322905363, 37079872697, 36836372304, 36592390807, 36347909220, 36102935486,
  35857466723, 35611593627, 35365141897, 35118191820, 34870740383, 34622784534, 34374321177, 34125347175, 33875859345, 33625854462,
  33375323350, 33124268597, 32872686834, 32620574645, 32367928562, 32114745065, 31861014393, 31606739117, 31351915557, 31096539988,
  30840608600, 30584111072, 30327049963, 30069421309, 29811221054, 29552445091, 29293089243, 29033149268, 28772620849, 28511492672,
  28249767211, 27987439927, 27724506201, 27460961333, 27196800542, 26932106734, 26666948287, 26401143863, 26134703073, 25867605640,
  25599846062, 25331434127, 25062348747, 24792584129, 24522229389, 24251183335, 23979439786, 23706992466, 23433834937, 23159960644,
  22885362909, 22610052030, 22334003845, 22057211232, 21779666875, 21501381329, 21222328913, 20942501838, 20661910812, 20380528897,
  20098405285, 19815493118, 19531764141, 19247209348, 18961819461, 18675584984, 18388517027, 18100584679, 17811777658, 17522085424,
  17231497096, 16940023986, 16647632079, 16354309520, 16060044120, 15764857621, 15468720873, 15171568493, 14873441029, 14574312009,
  14274144318, 13972963814, 13670710339, 13367419316, 13063016350, 12757522641, 12450909398, 12143155799, 11834245933, 11524155527,
  11212859104, 10900337766, 10586567879, 10271524944, 9955185236, 9637516444, 9318514532, 8998124169, 8676313526, 8353049044,
  8028294990, 7702013170, 7374163802, 7044703333, 6713586337, 6380763475, 6046193301, 5709803951, 5371533627, 5031315300,
  4689075448, 4344733382, 3998200676, 3649378770, 3298162102, 2944419579, 2588010235, 2228771968, 1866515192, 1501017386,
  1132006890, 759151925, 382032026, 0]

private def c170_m0 : List Nat :=
[0, 281989574, 563374418, 844154469, 1124329667, 1403899950, 1682865258, 1961225530, 2238980705, 2516130723,
  2792675525, 3068615050, 3343949239, 3618678032, 3892801370, 4166319193, 4439231443, 4711538062, 4983238990, 5254334170,
  5524823544, 5794707054, 6063984642, 6332656251, 6600721823, 6868181302, 7135034631, 7401281753, 7666922612, 7931957152,
  8196385317, 8460207052, 8723422301, 8986031009, 9248033120, 9509428580, 9770217335, 10030399330, 10289974511, 10548942824,
  10807304215, 11065058631, 11322206019, 11578746326, 11834679499, 12090005485, 12344724232, 12598835688, 12852339801, 13105236520,
  13357525793, 13609207568, 13860281795, 14110748423, 14360607401, 14609858679, 14858502207, 15106537935, 15353965813, 15600785791,
  15846997821, 16092601853, 16337597838, 16581985728, 16825765474, 17068937028, 17311500342, 17553455368, 17794802059, 18035540367,
  18275670244, 18515191643, 18754104518, 18992408822, 19230104508, 19467191530, 19703669841, 19939539395, 20174800147, 20409452051,
  20643495061, 20876929131, 21109754216, 21341970272, 21573577252, 21804575112, 22034963808, 22264743294, 22493913526, 22722474460,
  22950426051, 23177768255, 23404501028, 23630624326, 23856138106, 24081042324, 24305336936, 24529021899, 24752097169, 24974562703,
  25196418459, 25417664393, 25638300463, 25858326627, 26077742841, 26296549064, 26514745253, 26732331366, 26949307362, 27165673199,
  27381428835, 27596574229, 27811109339, 28025034125, 28238348546, 28451052561, 28663146129, 28874629210, 29085501764, 29295763751,
  29505415131, 29714455865, 29922885913, 30130705236, 30337913796, 30544511553, 30750498469, 30955874505, 31160639624, 31364793787,
  31568336957, 31771269097, 31973590169, 32175300137, 32376398964, 32576886613, 32776763049, 32976028235, 33174682136, 33372724717,
  33570155942, 33766975777, 33963184188, 34158781140, 34353766599, 34548140532, 34741902905, 34935053686, 35127592841, 35319520338,
  35510836146, 35701540232, 35891632565, 36081113114, 36269981848, 36458238737, 36645883750, 36832916858, 37019338031, 37205147240,
  37390344457, 37574929653, 37758902799, 37942263868, 38125012833, 38307149667, 38488674343, 38669586835, 38849887116, 39029575161,
  39208650945, 39387114443, 39564965631, 39742204484, 39918830978, 40094845090, 40270246797, 40445036077, 40619212907, 40792777265,
  40965729129, 41138068478, 41309795291, 41480909548, 41651411228, 41821300312, 41990576780, 42159240612, 42327291791, 42494730297,
  42661556113, 42827769220, 42993369602, 43158357241, 43322732120, 43486494223, 43649643534, 43812180036, 43974103715, 44135414555,
  44296112540, 44456197657, 44615669891, 44774529227, 44932775652, 45090409152, 45247429714, 45403837325, 45559631971, 45714813640,
  45869382320, 46023337998, 46176680662, 46329410300, 46481526900, 46633030451, 46783920941, 46934198359, 47083862693, 47232913932,
  47381352065, 47529177082, 47676388971, 47822987721, 47968973321, 48114345760, 48259105028, 48403251113, 48546784004, 48689703690,
  48832010160, 48973703403, 49114783407, 49255250160, 49395103650, 49534343865, 49672970793, 49810984421, 49948384736, 50085171724,
  50221345372, 50356905666, 50491852591, 50626186132, 50759906273, 50893012998, 51025506290, 51157386131, 51288652503, 51419305388,
  51549344766, 51678770617, 51807582922, 51935781660, 52063366810, 52190338351, 52316696262, 52442440523, 52567571111, 52692088006,
  52815991186, 52939280630, 53061956317, 53184018226, 53305466336, 53426300626, 53546521076, 53666127666, 53785120376, 53903499187,
  54021264080, 54138415036, 54254952037, 54370875065, 54486184103, 54600879134, 54714960142, 54828427112, 54941280029, 55053518879,
  55165143648, 55276154323, 55386550891, 55496333342, 55605501664, 55714055848, 55821995884, 55929321763, 56036033478, 56142131022,
  56247614390, 56352483575, 56456738574, 56560379383, 56663405999, 56765818421, 56867616648, 56968800679, 57069370516, 57169326161,
  57268667616, 57367394885, 57465507973, 57563006885, 57659891627, 57756162207, 57851818633, 57946860914, 58041289061, 58135103084,
  58228302996, 58320888809, 58412860537, 58504218194, 58594961797, 58685091361, 58774606904, 58863508444, 58951796000, 59039469592,
  59126529241, 59212974968, 59298806796, 59384024747, 59468628846, 59552619117, 59635995586, 59718758279, 59800907223, 59882442446,
  59963363976, 60043671842, 60123366074, 60202446702, 60280913758, 60358767273, 60436007279, 60512633810, 60588646898, 60664046578,
  60738832884, 60813005851, 60886565514, 60959511909, 61031845072, 61103565040, 61174671848, 61245165534, 61315046135, 61384313688,
  61452968231, 61521009801, 61588438435, 61655254171, 61721457047, 61787047100, 61852024367, 61916388886, 61980140694, 62043279827,
  62105806322, 62167720215, 62229021541, 62289710336, 62349786635, 62409250472, 62468101880, 62526340892, 62583967540, 62640981856,
  62697383870, 62753173611, 62808351108, 62862916388, 62916869478, 62970210403, 63022939186, 63075055850, 63126560416, 63177452903,
  63227733329, 63277401711, 63326458062, 63374902395, 63422734721, 63469955048, 63516563383, 63562559730, 63607944090, 63652716463,
  63696876845, 63740425230, 63783361609, 63825685970, 63867398299, 63908498577, 63948986783, 63988862891, 64028126873, 64066778696,
  64104818324, 64142245716, 64179060826, 64215263604, 64250853996, 64285831942, 64320197377, 64353950230, 64387090425, 64419617879,
  64451532503, 64482834201, 64513522870, 64543598398, 64573060666, 64601909546, 64630144901, 64657766602, 64684774530, 64711168578,
  64736948649, 64762114657, 64786666523, 64810604176, 64833927554, 64856636603, 64878731277, 64900211536, 64921077350, 64941328694,
  64960965551, 64979987912, 64998395774, 65016189141, 65033368023, 65049932436, 65065882404, 65081217956, 65095939127, 65110045957,
  65123538492, 65136416785, 65148680895, 65160330885, 65171366824, 65181788785, 65191596847, 65200791093, 65209371610, 65217338490,
  65224691829, 65231431727, 65237558287, 65243071618, 65247971831, 65252259040, 65255933364, 65258994925, 65261443847, 65263280259,
  65264504292, 65265116079, 65265115756, 65264503464, 65263279344, 65261443540, 65258996196, 65255937460, 65252267480, 65247986408,
  65243094396, 65237591597, 65231478167, 65224754262, 65217420039, 65209475656, 65200921272, 65191757046, 65181983138, 65171599708,
  65160606917, 65149004925, 65136793892, 65123973978, 65110545343, 65096508147, 65081862547, 65066608702, 65050746768, 65034276902,
  65017199258, 64999513990, 64981221249, 64962321185, 64942813947, 64922699681, 64901978532, 64880650645, 64858716169, 64836175249,
  64813028027, 64789274643, 64764915233, 64739949928, 64714378858, 64688202146, 64661419917, 64634032289, 64606039377, 64577441290,
  64548238133, 64518430006, 64488017003, 64456999213, 64425376720, 64393149603, 64360317933, 64326881776, 64292841193, 64258196237,
  64222946954, 64187093385, 64150635565, 64113573522, 64075907276, 64037636840, 63998762218, 63959283406, 63919200391, 63878513153,
  63837221662, 63795325878, 63752825752, 63709721226, 63666012231, 63621698688, 63576780508, 63531257590, 63485129824, 63438397087,
  63391059243, 63343116146, 63294567635, 63245413537, 63195653666, 63145287822, 63094315790, 63042737341, 62990552231, 62937760200,
  62884360972, 62830354255, 62775739739, 62720517096, 62664685980, 62608246027, 62551196852, 62493538050, 62435269195, 62376389841,
  62316899517, 62256797729, 62196083959, 62134757663, 62072818270, 62010265181, 61947097768, 61883315373, 61818917305, 61753902841,
  61688271223, 61622021654, 61555153298, 61487665278, 61419556673, 61350826515, 61281473785, 61211497410, 61140896259, 61069669139,
  60997814785, 60925331859, 60852218937, 60778474501, 60704096923, 60629084445, 60553438519, 60477160581, 60400252408, 60322715929,
  60244552505, 60165763479, 60086350150, 60006313824, 59925655787, 59844377308, 59762479637, 59679963979, 59596831547, 59513083535,
  59428721117, 59343745451, 59258157648, 59171958773, 59085149928, 58997732249, 58909706744, 58821074375, 58731836196, 58641993215,
  58551546447, 58460497030, 58368845885, 58276593885, 58183741912, 58090290888, 57996241657, 57901595043, 57806351852, 57710512869,
  57614078861, 57517050606, 57419428860, 57321214332, 57222407708, 57123009688, 57023020951, 56922442218, 56821274127, 56719517202,
  56617172010, 56514239096, 56410719538, 56306613381, 56201921141, 56096643315, 55990780379, 55884332786, 55777300970, 55669685343,
  55561486295, 55452704161, 55343339288, 55233392001, 55122862604, 55011751378, 54900058583, 54787784418, 54674929097, 54561492811,
  54447475728, 54332877993, 54217699688, 54101940911, 53985601736, 53868682211, 53751182362, 53633102188, 53514441665, 53395200742,
  53275379302, 53154977245, 53033994443, 52912430742, 52790285961, 52667559893, 52544252818, 52420365419, 52295897306, 52170848149,
  52045217500, 51919004882, 51792209877, 51664831947, 51536870523, 51408325562, 51279196427, 51149482448, 51019182922, 50888297113,
  50756824249, 50624763526, 50492114202, 50358875400, 50225046204, 50090625661, 49955612887, 49820006851, 49683806481, 49547010776,
  49409618582, 49271629041, 49133041024, 48993853243, 48854064364, 48713673006, 48572677740, 48431077212, 48288869893, 48146054203,
  48002628509, 47858591123, 47713940434, 47568674640, 47422791880, 47276290232, 47129167914, 46981422981, 46833053116, 46684056254,
  46534430186, 46384172497, 46233280939, 46081752924, 45929586086, 45776777635, 45623324923, 45469225148, 45314475401, 45159072697,
  45003013925, 44846295843, 44688915116, 44530868289, 44372151784, 44212761904, 44052694784, 43891946556, 43730513049, 43568389931,
  43405572696, 43242056654, 43077836918, 42912908395, 42747265766, 42580903474, 42413815704, 42245996432, 42077439245, 41908137403,
  41738083810, 41567270980, 41395690993, 41223335454, 41050195437, 40876261445, 40701523261, 40525969898, 40349589473, 40172369054,
  39994294466, 39815350008, 39635518098, 39454778742, 39273107878, 39091049213, 38908601007, 38725823099, 38542742735, 38359265493,
  38175389571, 37991108881, 37806425847, 37621338610, 37435845289, 37249943985, 37063628389, 36876900953, 36689759717, 36502202698,
  36314227895, 36125828763, 35936998671, 35747744663, 35558073865, 35367965665, 35177413206, 34986433034, 34795018258, 34603171416,
  34410914199, 34218210831, 34025054168, 33831446702, 33637395860, 33442889437, 33247925003, 33052500090, 32856612220, 32660258873,
  32463442603, 32266160862, 32068405896, 31870175049, 31671470909, 31472290787, 31272642604, 31072512977, 30871882920, 30670760371,
  30469142447, 30267119840, 30064518247, 29861417952, 29657815939, 29453709152, 29249094494, 29043968823, 28838328954, 28632171658,
  28425487756, 28218279833, 28010544516, 27802278386, 27593477971, 27384139748, 27174253952, 26963823151, 26752843660, 26541311750,
  26329223609, 26116568910, 25903350209, 25689563538, 25475204836, 25260269991, 25044754823, 24828655085, 24611966456, 24394677616,
  24176791035, 23958302168, 23739206393, 23519499004, 23299175214, 23078317924, 22856995507, 22635026618, 22412420865, 22189157962,
  21965232403, 21740653969, 21515401566, 21289469394, 21062946563, 20835731874, 20607819139, 20379202075, 20149874237, 19919829062,
  19689059864, 19457576934, 19225356100, 18992390233, 18758672008, 18524211971, 18288984433, 18052981594, 17816214152, 17578655160,
  17340353801, 17101263204, 16861355104, 16620620483, 16379050052, 16136634303, 15893384333, 15649269217, 15404278661, 15158402111,
  14911628671, 14663969638, 14415390982, 14165880831, 13915426980, 13664051153, 13411724181, 13158380663, 12904061127, 12648739080,
  12392377385, 12135001879, 11876552377, 11617064279, 11356463164, 11094770204, 10831956580, 10568001437, 10302888834, 10036594463,
  9769092811, 9500364942, 9230387181, 8959134985, 8686584584, 8412703617, 8137487995, 7860882330, 7582854732, 7303371577,
  7022397059, 6739892906, 6455819253, 6170132452, 5882786975, 5593733370, 5302930065, 5010305057, 4715796388, 4419336852,
  4120852721, 3820263071, 3517479200, 3212402221, 2904926183, 2594919515, 2282240654, 1966726730, 1648187135, 1326397915,
  1001085262, 671913815, 338455946, 0]

private def c170_out : List Nat :=
[0, 278558733, 556517338, 833875788, 1110634057, 1386792118, 1662349945, 1937307512, 2211664792, 2485421760,
  2758578390, 3031134655, 3303090531, 3574445991, 3845201010, 4115355563, 4384909624, 4653863168, 4922216170, 5189968605,
  5457120448, 5723671674, 5989622258, 6254972176, 6519721403, 6783869915, 7047417688, 7310364697, 7572710918, 7834456328,
  8095600902, 8356144617, 8616087449, 8875429375, 9134170371, 9392310414, 9649849481, 9906787549, 10163124595, 10418860595,
  10673995528, 10928529370, 11182462099, 11435793693, 11688524129, 11940653385, 12192181439, 12443108270, 12693433855, 12943158172,
  13192281200, 13440802918, 13688723304, 13936042336, 14182759994, 14428876256, 14674391101, 14919304509, 15163616458, 15407326928,
  15650435899, 15892943349, 16134849259, 16376153608, 16616856376, 16856957542, 17096457087, 17335354990, 17573651232, 17811345793,
  18048438653, 18284929792, 18520819191, 18756106830, 18990792689, 19224876749, 19458358991, 19691239395, 19923517942, 20155194613,
  20386269388, 20616742249, 20846613175, 21075882148, 21304549149, 21532614158, 21760077156, 21986938124, 22213197043, 22438853894,
  22663908658, 22888361316, 23112211848, 23335460236, 23558106460, 23780150501, 24001592341, 24222431960, 24442669339, 24662304459,
  24881337301, 25099767846, 25317596075, 25534821969, 25751445510, 25967466678, 26182885454, 26397701820, 26611915756, 26825527244,
  27038536265, 27250942800, 27462746831, 27673948339, 27884547305, 28094543711, 28303937538, 28512728768, 28720917383, 28928503364,
  29135486693, 29341867352, 29547645322, 29752820586, 29957393126, 30161362924, 30364729962, 30567494222, 30769655687, 30971214340,
  31172170163, 31372523139, 31572273251, 31771420482, 31969964815, 32167906234, 32365244722, 32561980262, 32758112838, 32953642434,
  33148569034, 33342892622, 33536613183, 33729730700, 33922245159, 34114156544, 34305464841, 34496170034, 34686272109, 34875771051,
  35064666846, 35252959480, 35440648939, 35627735209, 35814218277, 36000098129, 36185374753, 36370048135, 36554118263, 36737585124,
  36920448706, 37102708997, 37284365985, 37465419658, 37645870005, 37825717015, 38004960677, 38183600980, 38361637914, 38539071468,
  38715901633, 38892128399, 39067751756, 39242771695, 39417188206, 39591001281, 39764210912, 39936817090, 40108819806, 40280219053,
  40451014824, 40621207111, 40790795906, 40959781203, 41128162995, 41295941275, 41463116037, 41629687275, 41795654983, 41961019156,
  42125779788, 42289936874, 42453490408, 42616440386, 42778786804, 42940529657, 43101668940, 43262204650, 43422136783, 43581465335,
  43740190302, 43898311681, 44055829469, 44212743663, 44369054260, 44524761257, 44679864651, 44834364439, 44988260619, 45141553189,
  45294242146, 45446327488, 45597809213, 45748687319, 45898961803, 46048632664, 46197699899, 46346163506, 46494023484, 46641279830,
  46787932542, 46933981617, 47079427054, 47224268850, 47368507002, 47512141508, 47655172365, 47797599570, 47939423121, 48080643013,
  48221259243, 48361271808, 48500680703, 48639485924, 48777687466, 48915285324, 49052279493, 49188669967, 49324456740, 49459639805,
  49594219154, 49728194780, 49861566675, 49994334829, 50126499233, 50258059876, 50389016748, 50519369836, 50649119128, 50778264611,
  50906806270, 51034744091, 51162078059, 51288808159, 51414934374, 51540456689, 51665375087, 51789689551, 51913400064, 52036506610,
  52159009171, 52280907730, 52402202269, 52522892772, 52642979221, 52762461599, 52881339889, 52999614074, 53117284138, 53234350064,
  53350811836, 53466669438, 53581922854, 53696572069, 53810617069, 53924057839, 54036894365, 54149126633, 54260754631, 54371778346,
  54482197766, 54592012879, 54701223675, 54809830143, 54917832274, 55025230059, 55132023489, 55238212557, 55343797255, 55448777577,
  55553153518, 55656925072, 55760092235, 55862655004, 55964613376, 56065967349, 56166716922, 56266862094, 56366402866, 56465339239,
  56563671214, 56661398795, 56758521985, 56855040788, 56950955209, 57046265254, 57140970930, 57235072244, 57328569205, 57421461821,
  57513750103, 57605434061, 57696513707, 57786989053, 57876860112, 57966126897, 58054789423, 58142847706, 58230301761, 58317151606,
  58403397257, 58489038733, 58574076053, 58658509236, 58742338303, 58825563274, 58908184171, 58990201016, 59071613832, 59152422643,
  59232627472, 59312228344, 59391225284, 59469618318, 59547407472, 59624592773, 59701174248, 59777151925, 59852525833, 59927295999,
  60001462453, 60075025224, 60147984341, 60220339835, 60292091735, 60363240072, 60433784877, 60503726180, 60573064011, 60641798402,
  60709929384, 60777456987, 60844381242, 60910702180, 60976419832, 61041534228, 61106045398, 61169953372, 61233258180, 61295959852,
  61358058416, 61419553900, 61480446333, 61540735742, 61600422154, 61659505596, 61717986092, 61775863667, 61833138346, 61889810151,
  61945879104, 62001345226, 62056208536, 62110469054, 62164126797, 62217181781, 62269634021, 62321483530, 62372730320, 62423374402,
  62473415784, 62522854472, 62571690472, 62619923786, 62667554415, 62714582358, 62761007612, 62806830170, 62852050024, 62896667164,
  62940681576, 62984093243, 63026902147, 63069108265, 63110711572, 63151712039, 63192109633, 63231904319, 63271096058, 63309684806,
  63347670515, 63385053133, 63421832605, 63458008869, 63493581859, 63528551504, 63562917727, 63596680447, 63629839575, 63662395018,
  63694346674, 63725694436, 63756438188, 63786577808, 63816113164, 63845044117, 63873370516, 63901092222, 63928209102, 63954721037,
  63980627918, 64005929645, 64030626126, 64054717278, 64078203025, 64101083300, 64123358042, 64145027199, 64166090725, 64186548582,
  64206400740, 64225647174, 64244287867, 64262322808, 64279751993, 64296575423, 64312793107, 64328405058, 64343411296, 64357811846,
  64371606740, 64384796014, 64397379710, 64409357877, 64420730567, 64431497838, 64441659752, 64451216376, 64460167781, 64468514042,
  64476255239, 64483391454, 64489922775, 64495849293, 64501171102, 64505888300, 64510000988, 64513509270, 64516413255, 64518713053,
  64520408777, 64521500543, 64521988470, 64521872681, 64521153299, 64519830449, 64517904258, 64515374856, 64512242374, 64508506944,
  64504168700, 64499227778, 64493684315, 64487538448, 64480790316, 64473440058, 64465487815, 64456933727, 64447777936, 64438020582,
  64427661808, 64416701754, 64405140562, 64392978374, 64380215329, 64366851568, 64352887230, 64338322454, 64323157378, 64307392138,
  64291026870, 64274061707, 64256496782, 64238332226, 64219568167, 64200204733, 64180242048, 64159680238, 64138519432, 64116759756,
  64094401332, 64071444281, 64047888717, 64023734754, 63998982500, 63973632060, 63947683538, 63921137032, 63893992637, 63866250443,
  63837910535, 63808972992, 63779437889, 63749305295, 63718575274, 63687247883, 63655323175, 63622801196, 63589681986, 63555965577,
  63521651997, 63486741266, 63451233399, 63415128404, 63378426280, 63341127020, 63303230608, 63264737020, 63225646224, 63185958178,
  63145672832, 63104790126, 63063309991, 63021232349, 62978557111, 62935284177, 62891413438, 62846944773, 62801878052, 62756213131,
  62709949855, 62663088057, 62615627556, 62567568159, 62518909659, 62469651837, 62419794457, 62369337270, 62318280012, 62266622403,
  62214364147, 62161504931, 62108044425, 62053982282, 61999318135, 61944051599, 61888182270, 61831709723, 61774633513, 61716953172,
  61658668210, 61599778113, 61540282343, 61480180336, 61419471501, 61358155219, 61296230842, 61233697692, 61170555059, 61106802199,
  61042438334, 60977462648, 60911874285, 60845672349, 60778855898, 60711423944, 60643375449, 60574709321, 60505424409, 60435519499,
  60364993308, 60293844478, 60222071565, 60149673031, 60076647230, 60002992383, 59928709908, 59853801207, 59778268023, 59702112251,
  59625335219, 59547938236, 59469922567, 59391289485, 59312040245, 59232176082, 59151698214, 59070607813, 58988906060, 58906594117,
  58823673128, 58740144218, 58656008466, 58571266907, 58485920612, 58399970686, 58313418106, 58226263804, 58138508804, 58050154083,
  57961200628, 57871649546, 57781501728, 57690758018, 57599419269, 57507486374, 57414960147, 57321841385, 57228130865, 57133829344,
  57038937560, 56943456263, 56847386182, 56750727997, 56653482368, 56555649967, 56457231445, 56358227497, 56258638734, 56158465653,
  56057708794, 55956368677, 55854446352, 55751941838, 55648855627, 55545188189, 55440939973, 55336111409, 55230702904, 55124714845,
  55018147598, 54911001472, 54803276789, 54694973851, 54586092936, 54476634302, 54366598183, 54255984756, 54144794210, 54033026712,
  53920682407, 53807761416, 53694263799, 53580189629, 53465538958, 53350311811, 53234508191, 53118128074, 53001171414, 52883638138,
  52765528106, 52646841196, 52527577258, 52407736116, 52287317568, 52166321384, 52044747825, 51922597550, 51799870149, 51676565271,
  51552682446, 51428221177, 51303181026, 51177561434, 51051361810, 50924582092, 50797221622, 50669279711, 50540755635, 50411648638,
  50281957929, 50151682683, 50020822140, 49889375403, 49757341537, 49624719570, 49491508598, 49357707571, 49223315399, 49088331062,
  48952753387, 48816581497, 48679814245, 48542450325, 48404488384, 48265927024, 48126764798, 47987000333, 47846632083, 47705658450,
  47564077784, 47421888379, 47279088607, 47135676649, 46991650626, 46847008599, 46701748769, 46555869174, 46409367481, 46262241608,
  46114489329, 45966108213, 45817095996, 45667450073, 45517168062, 45366247157, 45214684694, 45062477855, 44909623715, 44756119274,
  44601961405, 44447146850, 44291672259, 44135534162, 43978728966, 43821252958, 43663102258, 43504272983, 43344760948, 43184561805,
  43023671033, 42862083929, 42699795590, 42536800909, 42373094552, 42208670949, 42043524271, 41877648478, 41711037144, 41543683515,
  41375580482, 41206720544, 41037095767, 40866697744, 40695517534, 40523545626, 40350771791, 40177185028, 40002773442, 39827524086,
  39651422773, 39474453789, 39296599539, 39117840016, 38938151144, 38758074471, 38577608257, 38396812341, 38215713969, 38034218720,
  37852324791, 37670026093, 37487325051, 37304219806, 37120708478, 36936789166, 36752455563, 36567710120, 36382550876, 36196975850,
  36010983040, 35824565900, 35637717801, 35450445785, 35262756979, 35074630772, 34886060305, 34697062125, 34507629341, 34317764492,
  34127489268, 33936767892, 33745593221, 33553967747, 33361898897, 33169374466, 32976392025, 32782949104, 32589043226, 32394671871,
  32199837594, 32004537845, 31808764871, 31612516016, 31415793868, 31218595739, 31020929548, 30822781914, 30624133849, 30424993293,
  30225357361, 30025316747, 29824697147, 29623578844, 29421958823, 29219834029, 29017201363, 28814057684, 28610399807, 28406224503,
  28201522594, 27996296663, 27790543339, 27584259201, 27377440779, 27170084549, 26962180746, 26753731938, 26544734440, 26335184523,
  26125078374, 25914405668, 25703168960, 25491364281, 25278987572, 25066034720, 24852501545, 24638383799, 24423677162, 24208370315,
  23992465726, 23775958852, 23558845069, 23341119672, 23122777874, 22903902577, 22684562152, 22464575256, 22243951495, 22022670584,
  21800727018, 21578130577, 21354860167, 21130909988, 20906369150, 20681136453, 20455205710, 20228570638, 20001224792, 19773161609,
  19544374404, 19314873466, 19084634625, 18853650751, 18621914519, 18389436474, 18156190928, 17922170081, 17687384632, 17451807633,
  17215488266, 16978379662, 16740453554, 16501700926, 16262112488, 16021678731, 15780410753, 15538277630, 15295269067, 15051374509,
  14806583062, 14560906022, 14314309359, 14066781201, 13818309342, 13568915507, 13318570528, 13067209002, 12814871459, 12561531404,
  12307151701, 12051758187, 11795290678, 11537784573, 11279165450, 11019454483, 10758622851, 10496649701, 10233519091, 9969206713,
  9703687053, 9436941177, 9168945409, 8899675206, 8629106797, 8357207823, 8083974194, 7809350522, 7533304917, 7255803755,
  6976811230, 6696289070, 6414197410, 6130492602, 5845129117, 5558057505, 5269236193, 4978593177, 4686066501, 4391588957,
  4095086819, 3796479161, 3495677282, 3192582296, 2887088251, 2579063575, 2268366707, 1954834776, 1638277173, 1318469946,
  995139285, 667949830, 336473953, 0]

private def c171_out : List Nat :=
[0, 276006887, 551418047, 826233469, 1100453140, 1374077049, 1647105184, 1919537533, 2191374085, 2462614828,
  2733259750, 3003308840, 3272762087, 3541619479, 3809881005, 4077546653, 4344616413, 4611090273, 4876968222, 5142250249,
  5406936343, 5671026493, 5934520688, 6197418918, 6459721171, 6721427437, 6982537706, 7243051967, 7502970209, 7762292422,
  8021018596, 8279148720, 8536682784, 8793620778, 9049962691, 9305708514, 9560858236, 9815411848, 10069369340, 10322730702,
  10575495924, 10827664997, 11079237910, 11330214655, 11580595222, 11830379601, 12079567783, 12328159758, 12576155518, 12823555053,
  13070358354, 13316565411, 13562176216, 13807190759, 14051609032, 14295431026, 14538656732, 14781286140, 15023319243, 15264756031,
  15505596495, 15745840627, 15985488418, 16224539860, 16462994944, 16700853661, 16938116003, 17174781961, 17410851526, 17646324690,
  17881201444, 18115481780, 18349165689, 18582253163, 18814744193, 19046638771, 19277936887, 19508638533, 19738743701, 19968252382,
  20197164566, 20425480246, 20653199412, 20880322055, 21106848167, 21332777738, 21558110760, 21782847223, 22006987119, 22230530438,
  22453477171, 22675827309, 22897580842, 23118737762, 23339298058, 23559261722, 23778628744, 23997399115, 24215572825, 24433149865,
  24650130225, 24866513895, 25082300866, 25297491129, 25512084673, 25726081489, 25939481568, 26152284899, 26364491473, 26576101281,
  26787114312, 26997530557, 27207350006, 27416572650, 27625198479, 27833227483, 28040659653, 28247494978, 28453733450, 28659375059,
  28864419795, 29068867649, 29272718611, 29475972672, 29678629823, 29880690055, 30082153358, 30283019723, 30483289141, 30682961603,
  30882037100, 31080515623, 31278397163, 31475681712, 31672369261, 31868459802, 32063953326, 32258849825, 32453149290, 32646851714,
  32839957088, 33032465405, 33224376657, 33415690836, 33606407935, 33796527946, 33986050863, 34174976678, 34363305384, 34551036974,
  34738171442, 34924708781, 35110648985, 35295992047, 35480737962, 35664886723, 35848438325, 36031392763, 36213750030, 36395510122,
  36576673033, 36757238759, 36937207295, 37116578636, 37295352778, 37473529717, 37651109448, 37828091968, 38004477273, 38180265360,
  38355456225, 38530049865, 38704046277, 38877445459, 39050247408, 39222452121, 39394059596, 39565069831, 39735482824, 39905298574,
  40074517079, 40243138337, 40411162347, 40578589109, 40745418621, 40911650883, 41077285894, 41242323653, 41406764161, 41570607417,
  41733853421, 41896502174, 42058553676, 42220007927, 42380864927, 42541124678, 42700787180, 42859852434, 43018320440, 43176191200,
  43333464715, 43490140987, 43646220016, 43801701804, 43956586352, 44110873662, 44264563735, 44417656572, 44570152175, 44722050545,
  44873351684, 45024055593, 45174162274, 45323671728, 45472583956, 45620898959, 45768616738, 45915737295, 46062260630, 46208186744,
  46353515637, 46498247310, 46642381763, 46785918996, 46928859009, 47071201801, 47212947371, 47354095718, 47494646841, 47634600738,
  47773957407, 47912716846, 48050879051, 48188444019, 48325411746, 48461782228, 48597555460, 48732731436, 48867310150, 49001291596,
  49134675766, 49267462651, 49399652243, 49531244531, 49662239505, 49792637154, 49922437466, 50051640428, 50180246027, 50308254249,
  50435665080, 50562478505, 50688694510, 50814313079, 50939334197, 51063757849, 51187584019, 51310812691, 51433443849, 51555477477,
  51676913559, 51797752079, 51917993022, 52037636371, 52156682111, 52275130227, 52392980703, 52510233524, 52626888675, 52742946142,
  52858405911, 52973267968, 53087532299, 53201198892, 53314267734, 53426738813, 53538612117, 53649887635, 53760565356, 53870645270,
  53980127367, 54089011639, 54197298077, 54304986673, 54412077420, 54518570311, 54624465340, 54729762502, 54834461792, 54938563207,
  55042066743, 55144972397, 55247280168, 55348990054, 55450102055, 55550616171, 55650532403, 55749850752, 55848571221, 55946693814,
  56044218534, 56141145386, 56237474375, 56333205508, 56428338791, 56522874232, 56616811839, 56710151621, 56802893589, 56895037752,
  56986584122, 57077532711, 57167883532, 57257636598, 57346791923, 57435349522, 57523309410, 57610671603, 57697436118, 57783602973,
  57869172185, 57954143773, 58038517756, 58122294154, 58205472987, 58288054276, 58370038042, 58451424307, 58532213094, 58612404426,
  58691998327, 58770994820, 58849393930, 58927195682, 59004400101, 59081007213, 59157017044, 59232429620, 59307244968, 59381463114,
  59455084086, 59528107910, 59600534615, 59672364227, 59743596775, 59814232286, 59884270787, 59953712307, 60022556873, 60090804512,
  60158455252, 60225509120, 60291966143, 60357826348, 60423089761, 60487756409, 60551826316, 60615299509, 60678176012, 60740455849,
  60802139044, 60863225619, 60923715597, 60983609000, 61042905848, 61101606161, 61159709957, 61217217255, 61274128071, 61330442421,
  61386160320, 61441281780, 61495806814, 61549735432, 61603067643, 61655803455, 61707942873, 61759485901, 61810432542, 61860782796,
  61910536661, 61959694134, 62008255209, 62056219878, 62103588131, 62150359954, 62196535333, 62242114249, 62287096681, 62331482605,
  62375271995, 62418464820, 62461061048, 62503060641, 62544463559, 62585269758, 62625479190, 62665091802, 62704107539, 62742526339,
  62780348137, 62817572863, 62854200441, 62890230790, 62925663824, 62960499450, 62994737570, 63028378079, 63061420865, 63093865809,
  63125712784, 63156961655, 63187612278, 63217664499, 63247118174, 63275973168, 63304229354, 63331886616, 63358944849, 63385403957,
  63411263851, 63436524451, 63461185683, 63485247482, 63508709790, 63531572555, 63553835734, 63575499289, 63596563190, 63617027414,
  63636891943, 63656156767, 63674821880, 63692887283, 63710352983, 63727218994, 63743485333, 63759152023, 63774219093, 63788686578,
  63802554518, 63815822958, 63828491948, 63840561542, 63852031799, 63862902782, 63873174558, 63882847198, 63891920777, 63900395373,
  63908271069, 63915547951, 63922226109, 63928305634, 63933786623, 63938669174, 63942953389, 63946639373, 63949727232, 63952217076,
  63954109017, 63955403172, 63956099656, 63956198588, 63955700088, 63954604278, 63952911281, 63950621222, 63947734227, 63944250424,
  63940169942, 63935492910, 63930219459, 63924349719, 63917883822, 63910821901, 63903164087, 63894910513, 63886061312, 63876616616,
  63866576557, 63855941267, 63844710877, 63832885517, 63820465318, 63807450409, 63793840917, 63779636969, 63764838691, 63749446207,
  63733459639, 63716879108, 63699704733, 63681936630, 63663574914, 63644619700, 63625071107, 63604929249, 63584194240, 63562866188,
  63540945198, 63518431372, 63495324808, 63471625600, 63447333841, 63422449619, 63396973018, 63370904117, 63344242990, 63316989705,
  63289144326, 63260706912, 63231677516, 63202056184, 63171842958, 63141037873, 63109640958, 63077652235, 63045071721, 63011899424,
  62978135349, 62943779493, 62908831845, 62873292387, 62837161092, 62800437926, 62763122845, 62725215798, 62686716724, 62647625553,
  62607942205, 62567666592, 62526798614, 62485338162, 62443285116, 62400639346, 62357400711, 62313569058, 62269144222, 62224126025,
  62178514278, 62132308778, 62085509308, 62038115640, 61990127530, 61941544719, 61892366934, 61842593886, 61792225270, 61741260765,
  61689700033, 61637542718, 61584788446, 61531436824, 61477487440, 61422939861, 61367793634, 61312048285, 61255703317, 61198758210,
  61141212418, 61083065371, 61024316472, 60964965097, 60905010592, 60844452274, 60783289428, 60721521306, 60659147126, 60596166067,
  60532577271, 60468379837, 60403572822, 60338155236, 60272126039, 60205484137, 60138228380, 60070357553, 60001870375, 59932765489,
  59863041454, 59792696736, 59721729693, 59650138552, 59577924706, 59505089528, 59431634373, 59357560939, 59282871073, 59207566059,
  59131647163, 59055115607, 58977972622, 58900219419, 58821857192, 58742887117, 58663310326, 58583127959, 58502341136, 58420950962,
  58338958521, 58256364854, 58173170957, 58089377861, 58004986632, 57919998211, 57834413491, 57748233459, 57661459055, 57574091227,
  57486131046, 57397579367, 57308436999, 57218704759, 57128383504, 57037474014, 56945977051, 56853893358, 56761223658, 56667968657,
  56574129069, 56479705592, 56384698873, 56289109539, 56192938230, 56096185565, 55998852208, 55900938738, 55802445622, 55703373369,
  55603722469, 55503493939, 55402687772, 55301304429, 55199344351, 55096807960, 54993695655, 54890007816, 54785744802, 54680906950,
  54575494542, 54469507874, 54362947220, 54255812833, 54148104943, 54039823759, 53930969431, 53821542124, 53711541980, 53600969118,
  53489823635, 53378105566, 53265814962, 53152951849, 53039516230, 52925508083, 52810927363, 52695774000, 52580047899, 52463748899,
  52346876855, 52229431596, 52111412925, 51992820619, 51873654427, 51753914586, 51633601730, 51512715429, 51391255313, 51269220895,
  51146611657, 51023427144, 50899666778, 50775329951, 50650416581, 50524925993, 50398857480, 50272210303, 50144983690, 50017176834,
  49888788894, 49759819095, 49630266524, 49500130232, 49369409234, 49238102610, 49106209297, 48973728191, 48840658259, 48706998315,
  48572747468, 48437904559, 48302468269, 48166437235, 48029810046, 47892585246, 47754761451, 47616337105, 47477310600, 47337680277,
  47197444421, 47056601395, 46915149371, 46773086463, 46630410726, 46487120351, 46343213370, 46198687445, 46053540487, 45907770266,
  45761374347, 45614350460, 45466695996, 45318408570, 45169485374, 45019923741, 44869720851, 44718873778, 44567379521, 44415234954,
  44262436819, 44108981768, 43954866333, 43800086923, 43644639829, 43488521175, 43331727083, 43174253374, 43016095706, 42857249568,
  42697710264, 42537472903, 42376532389, 42214883399, 42052520378, 41889437511, 41725628777, 41561087766, 41395807746, 41229781630,
  41063001941, 40895460773, 40727149747, 40558059956, 40388181924, 40217505461, 40046019610, 39873712525, 39700571315, 39526581853,
  39351728496, 39175993729, 38999357640, 38821796272, 38643848834, 38465513595, 38286788815, 38107734333, 37928377395, 37748623580,
  37568471084, 37387913820, 37206954212, 37025590401, 36843820506, 36661642628, 36479050459, 36296046450, 36112628640, 35928795048,
  35744543672, 35559867966, 35374761301, 35189230719, 35003283347, 34816898574, 34630069541, 34442812795, 34255121445, 34066998030,
  33878464239, 33689484297, 33500051060, 33310167020, 33119839604, 32929056607, 32737815599, 32546114112, 32353949668, 32161319747,
  31968226904, 31774668589, 31580637049, 31386129628, 31191148914, 30995692218, 30799767461, 30603361260, 30406454629, 30209055506,
  30011161008, 29812861828, 29613983662, 29414606793, 29214728206, 29014344846, 28813453614, 28612051369, 28410134926, 28207701056,
  28004740580, 27801256083, 27597244193, 27392701489, 27187624501, 26982009705, 26775847335, 26569139961, 26361883897, 26154075414,
  25945710699, 25736779427, 25527284153, 25317220908, 25106585632, 24895374213, 24683582472, 24471206160, 24258240957, 24044675544,
  23830512389, 23615746949, 23400374600, 23184390637, 22967790273, 22750656409, 22533057418, 22314811956, 22095929629, 21876390152,
  21656188019, 21435333012, 21213804035, 20991595289, 20768795884, 20545304621, 20321115312, 20096221674, 19870617262, 19644295513,
  19417249742, 19189490238, 18960992831, 18731750390, 18501755591, 18271018980, 18039514868, 17807235455, 17574191440, 17340355874,
  17105777941, 16870410771, 16634226097, 16397214902, 16159367897, 15920675574, 15681149030, 15440757341, 15199490212, 14957337088,
  14714287075, 14470351468, 14225496239, 13979709515, 13732979090, 13485326689, 13236723143, 12987103051, 12736506941, 12484908320,
  12232270051, 11978617971, 11723891896, 11468127225, 11211249536, 10953280003, 10694189805, 10433958089, 10172568912, 9909997967,
  9646219741, 9381215298, 9114960963, 8847432194, 8578605219, 8308447678, 8036955482, 7764073244, 7489769073, 7214009345,
  6936758254, 6657977528, 6377627301, 6095663926, 5812041875, 5526711697, 5239631819, 4950730237, 4659944995, 4367208885,
  4072448181, 3775581957, 3476521512, 3175167959, 2871415348, 2565132106, 2256176671, 1944386173, 1629570004, 1311504211,
  989914984, 664466963, 334732520, 0]

private def c172_out : List Nat :=
[0, 275617071, 550639852, 825068326, 1098902476, 1372142285, 1644787736, 1916838812, 2188295497, 2459157774,
  2729425626, 2999099037, 3268177991, 3536662471, 3804552462, 4071847947, 4338548910, 4604655336, 4870167209, 5135084513,
  5399407232, 5663135351, 5926268854, 6188807727, 6450751953, 6712101518, 6972856407, 7233016605, 7492582097, 7751552868,
  8009928904, 8267710190, 8524896711, 8781488453, 9037485402, 9292887543, 9547694863, 9801907347, 10055524982, 10308547754,
  10560975648, 10812808652, 11064046751, 11314689932, 11564738182, 11814191488, 12063049836, 12311313213, 12558981606, 12806055002,
  13052533387, 13298416750, 13543705077, 13788398356, 14032496574, 14275999718, 14518907776, 14761220736, 15002938585, 15244061311,
  15484588901, 15724521344, 15963858627, 16202600738, 16440747665, 16678299396, 16915255919, 17151617223, 17387383295, 17622554123,
  17857129696, 18091110001, 18324495027, 18557284762, 18789479194, 19021078312, 19252082103, 19482490556, 19712303659, 19941521400,
  20170143767, 20398170748, 20625602331, 20852438505, 21078679257, 21304324575, 21529374448, 21753828863, 21977687808, 22200951272,
  22423619242, 22645691706, 22867168652, 23088050067, 23308335940, 23528026258, 23747121010, 23965620182, 24183523763, 24400831741,
  24617544103, 24833660837, 25049181930, 25264107371, 25478437147, 25692171246, 25905309655, 26117852363, 26329799357, 26541150624,
  26751906153, 26962065932, 27171629948, 27380598189, 27588970643, 27796747298, 28003928142, 28210513163, 28416502349, 28621895688,
  28826693169, 29030894779, 29234500507, 29437510342, 29639924271, 29841742283, 30042964367, 30243590511, 30443620705, 30643054937,
  30841893195, 31040135469, 31237781748, 31434832021, 31631286278, 31827144508, 32022406701, 32217072846, 32411142933, 32604616952,
  32797494892, 32989776745, 33181462500, 33372552148, 33563045679, 33752943084, 33942244354, 34130949481, 34319058455, 34506571267,
  34693487909, 34879808373, 35065532651, 35250660734, 35435192615, 35619128286, 35802467740, 35985210969, 36167357966, 36348908724,
  36529863236, 36710221496, 36889983497, 37069149233, 37247718698, 37425691886, 37603068791, 37779849408, 37956033732, 38131621757,
  38306613479, 38481008893, 38654807994, 38828010778, 39000617240, 39172627377, 39344041185, 39514858660, 39685079799, 39854704598,
  40023733055, 40192165166, 40360000929, 40527240341, 40693883400, 40859930103, 41025380448, 41190234434, 41354492058, 41518153320,
  41681218217, 41843686748, 42005558912, 42166834708, 42327514135, 42487597192, 42647083878, 42805974193, 42964268136, 43121965707,
  43279066905, 43435571730, 43591480182, 43746792260, 43901507965, 44055627296, 44209150253, 44362076836, 44514407045, 44666140880,
  44817278341, 44967819427, 45117764139, 45267112476, 45415864438, 45564020025, 45711579236, 45858542070, 46004908527, 46150678605,
  46295852304, 46440429622, 46584410558, 46727795110, 46870583277, 47012775056, 47154370444, 47295369439, 47435772037, 47575578235,
  47714788029, 47853401415, 47991418388, 48128838943, 48265663074, 48401890775, 48537522038, 48672556857, 48806995223, 48940837127,
  49074082560, 49206731512, 49338783971, 49470239926, 49601099363, 49731362270, 49861028632, 49990098436, 50118571666, 50246448307,
  50373728343, 50500411758, 50626498535, 50751988659, 50876882112, 51001178877, 51124878938, 51247982277, 51370488877, 51492398720,
  51613711790, 51734428070, 51854547542, 51974070190, 52092995997, 52211324947, 52329057023, 52446192209, 52562730490, 52678671851,
  52794016276, 52908763751, 53022914261, 53136467793, 53249424334, 53361783870, 53473546389, 53584711880, 53695280331, 53805251731,
  53914626069, 54023403337, 54131583525, 54239166624, 54346152627, 54452541527, 54558333317, 54663527991, 54768125544, 54872125971,
  54975529269, 55078335434, 55180544464, 55282156357, 55383171112, 55483588729, 55583409209, 55682632552, 55781258761, 55879287838,
  55976719786, 56073554610, 56169792314, 56265432904, 56360476387, 56454922769, 56548772058, 56642024263, 56734679393, 56826737458,
  56918198469, 57009062436, 57099329373, 57188999291, 57278072204, 57366548127, 57454427074, 57541709060, 57628394102, 57714482216,
  57799973419, 57884867729, 57969165164, 58052865744, 58135969488, 58218476416, 58300386549, 58381699908, 58462416514, 58542536390,
  58622059558, 58700986042, 58779315865, 58857049051, 58934185624, 59010725609, 59086669031, 59162015914, 59236766285, 59310920169,
  59384477592, 59457438580, 59529803159, 59601571355, 59672743195, 59743318705, 59813297912, 59882680841, 59951467519, 60019657971,
  60087252224, 60154250303, 60220652234, 60286458041, 60351667750, 60416281384, 60480298968, 60543720525, 60606546077, 60668775647,
  60730409257, 60791446928, 60851888679, 60911734530, 60970984500, 61029638606, 61087696864, 61145159290, 61202025899, 61258296704,
  61313971716, 61369050946, 61423534404, 61477422097, 61530714031, 61583410211, 61635510639, 61687015317, 61737924244, 61788237417,
  61837954832, 61887076481, 61935602355, 61983532443, 62030866730, 62077605200, 62123747834, 62169294610, 62214245503, 62258600485,
  62302359525, 62345522589, 62388089638, 62430060632, 62471435525, 62512214269, 62552396810, 62591983091, 62630973050, 62669366621,
  62707163733, 62744364309, 62780968268, 62816975522, 62852385979, 62887199539, 62921416097, 62955035540, 62988057749, 63020482596,
  63052309946, 63083539654, 63114171566, 63144205538, 63173641433, 63202479124, 63230718495, 63258359440, 63285401862, 63311845672,
  63337690788, 63362937136, 63387584649, 63411633268, 63435082942, 63457933624, 63480185277, 63501837869, 63522891375, 63543345777,
  63563201062, 63582457224, 63601114263, 63619172184, 63636630998, 63653490722, 63669751377, 63685412991, 63700475597, 63714939233,
  63728803943, 63742069775, 63754736781, 63766805018, 63778274547, 63789145434, 63799417747, 63809091560, 63818166950, 63826643997,
  63834522785, 63841803402, 63848485938, 63854570486, 63860057143, 63864946010, 63869237189, 63872930785, 63876026905, 63878525658,
  63880427160, 63881731524, 63882438866, 63882549305, 63882062960, 63880979952, 63879300405, 63877024442, 63874152189, 63870683772,
  63866619319, 63861958958, 63856702818, 63850851028, 63844403718, 63837361019, 63829723060, 63821489972, 63812661886, 63803238931,
  63793221237, 63782608933, 63771402148, 63759601009, 63747205643, 63734216176, 63720632733, 63706455437, 63691684411, 63676319774,
  63660361645, 63643810141, 63626665376, 63608927463, 63590596516, 63571672651, 63552155981, 63532046617, 63511344665, 63490050229,
  63468163409, 63445684301, 63422612997, 63398949588, 63374694160, 63349846796, 63324407572, 63298376561, 63271753830, 63244539441,
  63216733451, 63188335911, 63159346866, 63129766356, 63099594416, 63068831072, 63037476346, 63005530252, 62972992799, 62939863989,
  62906143818, 62871832274, 62836929338, 62801434982, 62765349170, 62728671858, 62691402993, 62653542514, 62615090350, 62576046420,
  62536410635, 62496182895, 62455363090, 62413951099, 62371946792, 62329350028, 62286160653, 62242378501, 62198003395, 62153035145,
  62107473548, 62061318388, 62014569436, 61967226447, 61919289164, 61870757313, 61821630606, 61771908739, 61721591391, 61670678225,
  61619168885, 61567062998, 61514360172, 61461059996, 61407162038, 61352665846, 61297570948, 61241876848, 61185583027, 61128688941,
  61071194022, 61013097675, 60954399278, 60895098180, 60835193699, 60774685124, 60713571709, 60651852674, 60589527203, 60526594440,
  60463053488, 60398903408, 60334143213, 60268771868, 60202788284, 60136191315, 60068979752, 60001152319, 59932707665, 59863644356,
  59793960864, 59723655555, 59652726664, 59581175572, 59509003642, 59436212219, 59362802987, 59288777780, 59214137872, 59138884519,
  59063018934, 58986542337, 58909455930, 58831760898, 58753458408, 58674549583, 58595035553, 58514917431, 58434196312, 58352873273,
  58270949347, 58188425521, 58105302819, 58021582299, 57937264894, 57852351491, 57766843068, 57680740559, 57594044905, 57506757169,
  57418878199, 57330408797, 57241349775, 57151701983, 57061466196, 56970643169, 56879233640, 56787238326, 56694657927, 56601493154,
  56507744697, 56413413199, 56318499283, 56223003583, 56126926715, 56030269336, 55933032022, 55835215235, 55736819481, 55637845246,
  55538293540, 55438164355, 55337458148, 55236175358, 55134316402, 55031881676, 54928871558, 54825286403, 54721126546, 54616392267,
  54511083859, 54405201593, 54298745720, 54191716469, 54084114046, 53975938600, 53867190294, 53757869268, 53647975641, 53537509508,
  53426470903, 53314859875, 53202676451, 53089920632, 52976592397, 52862691700, 52748218470, 52633172612, 52517553966, 52401362387,
  52284597704, 52167259721, 52049348215, 51930862936, 51811804119, 51692172394, 51571967333, 51451188567, 51329835611, 51207907951,
  51085405132, 50962326579, 50838671688, 50714440375, 50589631969, 50464245767, 50338281034, 50211737000, 50084612863, 49956907787,
  49828620999, 49699751591, 49570298619, 49440261101, 49309638124, 49178428628, 49046631517, 48914245761, 48781270180, 48647703888,
  48513545730, 48378794395, 48243448526, 48107506720, 47970967527, 47833829571, 47696091302, 47557751121, 47418807377, 47279258364,
  47139102452, 46998337823, 46856962600, 46714974847, 46572372765, 46429154395, 46285317410, 46140859733, 45995779143, 45850073218,
  45703739699, 45556775991, 45409179719, 45260948090, 45112078450, 44962567993, 44812413807, 44661612906, 44510162180, 44358058387,
  44205298195, 44051878153, 43897794688, 43743044110, 43587622561, 43431526183, 43274750817, 43117292144, 42959145674, 42800306735,
  42640770461, 42480531780, 42319585397, 42157925783, 41995547155, 41832443519, 41668608500, 41504035398, 41338717162, 41172646354,
  41005815107, 40838215086, 40669837428, 40500672707, 40330710785, 40159940761, 39988350851, 39815928230, 39642658846, 39468527137,
  39293515682, 39117604675, 38940770287, 38763551535, 38585946713, 38407954090, 38229571926, 38050860060, 37871845738, 37692434539,
  37512624660, 37332410012, 37151793020, 36970771825, 36789344547, 36607509285, 36425259732, 36242598339, 36059523145, 35876032169,
  35692123409, 35507790319, 35323026270, 35137838304, 34952233548, 34766191391, 34579704974, 34392790844, 34205442110, 34017661311,
  33829470136, 33640832810, 33451742189, 33262200765, 33072215965, 32881775584, 32690877192, 32499518321, 32307696493, 32115409188,
  31922658961, 31729443262, 31535754338, 31341589533, 31146951435, 30951837356, 30756255215, 30560191631, 30363627616, 30166571110,
  29969019228, 29771062664, 29572527114, 29373492861, 29173956890, 28973916146, 28773367530, 28572307901, 28370734074, 28168642820,
  27966024960, 27762883079, 27559213805, 27355013717, 27150279345, 26945007165, 26739187411, 26532822653, 26325909205, 26118443338,
  25910421239, 25701832583, 25492679925, 25282959296, 25072666637, 24861797835, 24650348710, 24438315014, 24225692427, 24012469630,
  23798649091, 23584226267, 23369196534, 23153555187, 22937297439, 22720506191, 22503249816, 22285346970, 22066807259, 21847610398,
  21627750882, 21407238491, 21186052130, 20964186000, 20741729211, 20518580564, 20294733871, 20070182849, 19844921053, 19618941920,
  19392238765, 19164821877, 18936667086, 18707767262, 18478115079, 18247721084, 18016559588, 17784622791, 17551921392, 17318428443,
  17084193126, 16849168572, 16613326514, 16376657936, 16139153548, 15900803841, 15661619913, 15421570840, 15180646327, 14938835819,
  14696128422, 14452535432, 14208022819, 13962578711, 13716190902, 13468881117, 13220620188, 12971342712, 12721089218, 12469833213,
  12217537560, 11964228096, 11709844637, 11454422582, 11197887509, 10940260592, 10681513010, 10421623910, 10160577349, 9898349021,
  9634913411, 9370251584, 9104339865, 8837153712, 8568669353, 8298854428, 8027704848, 7755165226, 7481203671, 7205786559,
  6928878084, 6650439974, 6370432363, 6088811604, 5805532169, 5520544607, 5233807345, 4945248379, 4654805753, 4362412259,
  4067994171, 3771470563, 3472752734, 3171741797, 2868331802, 2562391176, 2253778357, 1942330476, 1627856923, 1310133746,
  988887135, 663781730, 334389903, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 923 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 793 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 116955657 117862290 1000000 tailC_130_1024 793 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 703592166740 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    703592166740 * 906633 ^ 250 ≤ 17 * 1000000 ^ 250 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 17 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 923, (runPrimalTours 923 130 1024 250 (gsInitList180 923)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 923) (b := 130) (epsP := 1024) (s_sub_b := 793) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 116955657) (bp := 117862290) (p := 906633) (q := 1000000)
    (D := 1000000000) (A := 703592166740) (B := 17) (t := 250)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 923 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 753) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 923 170 44000 5 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 753) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 923 170 44000 19 u130 = c170_out := by
  have ha0 : runPrimalTours 923 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 923 170 44000 19 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 923 170 44000 t u130) (show (19 : Nat) = 14 + 5 from rfl)).trans
      ((runPrimalTours_add 923 170 44000 14 5 u130).trans
        ((congrArg (runPrimalTours 923 170 44000 5) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 923 171 44000 7 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 752) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_all : runPrimalTours 923 172 44000 1 c171_out = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 751) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 923 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 923 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) = 274577964 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 923 W14_D_FIN W14_EPS_172 (runCone 923 w14OuterCone c172_out) = 274577964 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 274577964 D24 (35797959 * 35797959) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 923 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 923 923 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 923 923 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 923, (gsSchedUQ24_180 923 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 923 w14OuterStages = (runPrimalTours 923 172 W14_EPS_172 1 (runPrimalTours 923 171 W14_EPS_172 7 (runPrimalTours 923 170 W14_EPS_172 19 (runPrimalTours 923 130 W14_EPS_PRE 250 (gsInitList180 923))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 923 w14OuterStages = (runPrimalTours 923 172 44000 1 (runPrimalTours 923 171 44000 7 (runPrimalTours 923 170 44000 19 (runPrimalTours 923 130 1024 250 (gsInitList180 923))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 923, (runPrimalTours 923 170 44000 19 (runPrimalTours 923 130 1024 250 (gsInitList180 923))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 19 h_stage0_le r hr
  have h2 : ∀ r ≤ 923, (runPrimalTours 923 171 44000 7 (runPrimalTours 923 170 44000 19 (runPrimalTours 923 130 1024 250 (gsInitList180 923)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 923 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 923) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 923) (le_refl 923)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 923) (le_refl 923)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 274577964 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 923 W14_D_FIN W14_EPS_172
            (runCone 923 w14OuterCone (gsSchedUQ24_180 923 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 923 W14_D_FIN W14_EPS_172 (runCone 923 w14OuterCone c172_out) := hmono_n
      _ = 274577964 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((274577964 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((35797959 * 35797959 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
