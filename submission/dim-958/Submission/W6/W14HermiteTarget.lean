import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 958` Hermite Multiplier (`gamma = 49122439 / 10000 = 4912.243900`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x3 -> 170x16 -> 171x8` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `285194383` (`gamma_exact = 4912.090752 <= 4912.243900`).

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
def W14_GAMMA_NUM : Nat := 49122439
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 16 W14_EPS_172
  , .primal 171 8 W14_EPS_172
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
[0, 2417274816, 4829497856, 7236669120, 9638788608, 12035856320, 14427872256, 16814836416, 19196748800, 21573609408,
  23945418240, 26312175296, 28673880576, 31030534080, 33382135808, 35728685760, 38070183936, 40406630336, 42738024960, 45064367808,
  47385658880, 49701898176, 52013085696, 54319221440, 56620305408, 58916337600, 61207318016, 63493246656, 65774123520, 68049948608,
  70320721920, 72586443456, 74847113216, 77102731200, 79353297408, 81598811840, 83839274496, 86074685376, 88305044480, 90530351808,
  92750607360, 94965811136, 97175963136, 99381063360, 101581111808, 103776108480, 105966053376, 108150946496, 110330787840, 112505577408,
  114675315200, 116840001216, 118999635456, 121154217920, 123303748608, 125448227520, 127587654656, 129722030016, 131851353600, 133975625408,
  136094845440, 138209013696, 140318130176, 142422194880, 144521207808, 146615168960, 148704078336, 150787935936, 152866741760, 154940495808,
  157009198080, 159072848576, 161131447296, 163184994240, 165233489408, 167276932800, 169315324416, 171348664256, 173376952320, 175400188608,
  177418373120, 179431505856, 181439586816, 183442616000, 185440593408, 187433519040, 189421392896, 191404214976, 193381985280, 195354703808,
  197322370560, 199284985536, 201242548736, 203195060160, 205142519808, 207084927680, 209022283776, 210954588096, 212881840640, 214804041408,
  216721190400, 218633287616, 220540333056, 222442326720, 224339268608, 226231158720, 228117997056, 229999783616, 231876518400, 233748201408,
  235614832640, 237476412096, 239332939776, 241184415680, 243030839808, 244872212160, 246708532736, 248539801536, 250366018560, 252187183808,
  254003297280, 255814358976, 257620368896, 259421327040, 261217233408, 263008088000, 264793890816, 266574641856, 268350341120, 270120988608,
  271886584320, 273647128256, 275402620416, 277153060800, 278898449408, 280638786240, 282374071296, 284104304576, 285829486080, 287549615808,
  289264693760, 290974719936, 292679694336, 294379616960, 296074487808, 297764306880, 299449074176, 301128789696, 302803453440, 304473065408,
  306137625600, 307797134016, 309451590656, 311100995520, 312745348608, 314384649920, 316018899456, 317648097216, 319272243200, 320891337408,
  322505379840, 324114370496, 325718309376, 327317196480, 328911031808, 330499815360, 332083547136, 333662227136, 335235855360, 336804431808,
  338367956480, 339926429376, 341479850496, 343028219840, 344571537408, 346109803200, 347643017216, 349171179456, 350694289920, 352212348608,
  353725355520, 355233310656, 356736214016, 358234065600, 359726865408, 361214613440, 362697309696, 364174954176, 365647546880, 367115087808,
  368577576960, 370035014336, 371487399936, 372934733760, 374377015808, 375814246080, 377246424576, 378673551296, 380095626240, 381512649408,
  382924620800, 384331540416, 385733408256, 387130224320, 388521988608, 389908701120, 391290361856, 392666970816, 394038528000, 395405033408,
  396766487040, 398122888896, 399474238976, 400820537280, 402161783808, 403497978560, 404829121536, 406155212736, 407476252160, 408792239808,
  410103175680, 411409059776, 412709892096, 414005672640, 415296401408, 416582078400, 417862703616, 419138277056, 420408798720, 421674268608,
  422934686720, 424190053056, 425440367616, 426685630400, 427925841408, 429161000640, 430391108096, 431616163776, 432836167680, 434051119808,
  435261020160, 436465868736, 437665665536, 438860410560, 440050103808, 441234745280, 442414334976, 443588872896, 444758359040, 445922793408,
  447082176000, 448236506816, 449385785856, 450530013120, 451669188608, 452803312320, 453932384256, 455056404416, 456175372800, 457289289408,
  458398154240, 459501967296, 460600728576, 461694438080, 462783095808, 463866701760, 464945255936, 466018758336, 467087208960, 468150607808,
  469208954880, 470262250176, 471310493696, 472353685440, 473391825408, 474424913600, 475452950016, 476475934656, 477493867520, 478506748608,
  479514577920, 480517355456, 481515081216, 482507755200, 483495377408, 484477947840, 485455466496, 486427933376, 487395348480, 488357711808,
  489315023360, 490267283136, 491214491136, 492156647360, 493093751808, 494025804480, 494952805376, 495874754496, 496791651840, 497703497408,
  498610291200, 499512033216, 500408723456, 501300361920, 502186948608, 503068483520, 503944966656, 504816398016, 505682777600, 506544105408,
  507400381440, 508251605696, 509097778176, 509938898880, 510774967808, 511605984960, 512431950336, 513252863936, 514068725760, 514879535808,
  515685294080, 516486000576, 517281655296, 518072258240, 518857809408, 519638308800, 520413756416, 521184152256, 521949496320, 522709788608,
  523465029120, 524215217856, 524960354816, 525700440000, 526435473408, 527165455040, 527890384896, 528610262976, 529325089280, 530034863808,
  530739586560, 531439257536, 532133876736, 532823444160, 533507959808, 534187423680, 534861835776, 535531196096, 536195504640, 536854761408,
  537508966400, 538158119616, 538802221056, 539441270720, 540075268608, 540704214720, 541328109056, 541946951616, 542560742400, 543169481408,
  543773168640, 544371804096, 544965387776, 545553919680, 546137399808, 546715828160, 547289204736, 547857529536, 548420802560, 548979023808,
  549532193280, 550080310976, 550623376896, 551161391040, 551694353408, 552222264000, 552745122816, 553262929856, 553775685120, 554283388608,
  554786040320, 555283640256, 555776188416, 556263684800, 556746129408, 557223522240, 557695863296, 558163152576, 558625390080, 559082575808,
  559534709760, 559981791936, 560423822336, 560860800960, 561292727808, 561719602880, 562141426176, 562558197696, 562969917440, 563376585408,
  563778201600, 564174766016, 564566278656, 564952739520, 565334148608, 565710505920, 566081811456, 566448065216, 566809267200, 567165417408,
  567516515840, 567862562496, 568203557376, 568539500480, 568870391808, 569196231360, 569517019136, 569832755136, 570143439360, 570449071808,
  570749652480, 571045181376, 571335658496, 571621083840, 571901457408, 572176779200, 572447049216, 572712267456, 572972433920, 573227548608,
  573477611520, 573722622656, 573962582016, 574197489600, 574427345408, 574652149440, 574871901696, 575086602176, 575296250880, 575500847808,
  575700392960, 575894886336, 576084327936, 576268717760, 576448055808, 576622342080, 576791576576, 576955759296, 577114890240, 577268969408,
  577417996800, 577561972416, 577700896256, 577834768320, 577963588608, 578087357120, 578206073856, 578319738816, 578428352000, 578531913408,
  578630423040, 578723880896, 578812286976, 578895641280, 578973943808, 579047194560, 579115393536, 579178540736, 579236636160, 579289679808,
  579337671680, 579380611776, 579418500096, 579451336640, 579479121408, 579501854400, 579519535616, 579532165056, 579539742720, 579542268608,
  579539742720, 579532165056, 579519535616, 579501854400, 579479121408, 579451336640, 579418500096, 579380611776, 579337671680, 579289679808,
  579236636160, 579178540736, 579115393536, 579047194560, 578973943808, 578895641280, 578812286976, 578723880896, 578630423040, 578531913408,
  578428352000, 578319738816, 578206073856, 578087357120, 577963588608, 577834768320, 577700896256, 577561972416, 577417996800, 577268969408,
  577114890240, 576955759296, 576791576576, 576622342080, 576448055808, 576268717760, 576084327936, 575894886336, 575700392960, 575500847808,
  575296250880, 575086602176, 574871901696, 574652149440, 574427345408, 574197489600, 573962582016, 573722622656, 573477611520, 573227548608,
  572972433920, 572712267456, 572447049216, 572176779200, 571901457408, 571621083840, 571335658496, 571045181376, 570749652480, 570449071808,
  570143439360, 569832755136, 569517019136, 569196231360, 568870391808, 568539500480, 568203557376, 567862562496, 567516515840, 567165417408,
  566809267200, 566448065216, 566081811456, 565710505920, 565334148608, 564952739520, 564566278656, 564174766016, 563778201600, 563376585408,
  562969917440, 562558197696, 562141426176, 561719602880, 561292727808, 560860800960, 560423822336, 559981791936, 559534709760, 559082575808,
  558625390080, 558163152576, 557695863296, 557223522240, 556746129408, 556263684800, 555776188416, 555283640256, 554786040320, 554283388608,
  553775685120, 553262929856, 552745122816, 552222264000, 551694353408, 551161391040, 550623376896, 550080310976, 549532193280, 548979023808,
  548420802560, 547857529536, 547289204736, 546715828160, 546137399808, 545553919680, 544965387776, 544371804096, 543773168640, 543169481408,
  542560742400, 541946951616, 541328109056, 540704214720, 540075268608, 539441270720, 538802221056, 538158119616, 537508966400, 536854761408,
  536195504640, 535531196096, 534861835776, 534187423680, 533507959808, 532823444160, 532133876736, 531439257536, 530739586560, 530034863808,
  529325089280, 528610262976, 527890384896, 527165455040, 526435473408, 525700440000, 524960354816, 524215217856, 523465029120, 522709788608,
  521949496320, 521184152256, 520413756416, 519638308800, 518857809408, 518072258240, 517281655296, 516486000576, 515685294080, 514879535808,
  514068725760, 513252863936, 512431950336, 511605984960, 510774967808, 509938898880, 509097778176, 508251605696, 507400381440, 506544105408,
  505682777600, 504816398016, 503944966656, 503068483520, 502186948608, 501300361920, 500408723456, 499512033216, 498610291200, 497703497408,
  496791651840, 495874754496, 494952805376, 494025804480, 493093751808, 492156647360, 491214491136, 490267283136, 489315023360, 488357711808,
  487395348480, 486427933376, 485455466496, 484477947840, 483495377408, 482507755200, 481515081216, 480517355456, 479514577920, 478506748608,
  477493867520, 476475934656, 475452950016, 474424913600, 473391825408, 472353685440, 471310493696, 470262250176, 469208954880, 468150607808,
  467087208960, 466018758336, 464945255936, 463866701760, 462783095808, 461694438080, 460600728576, 459501967296, 458398154240, 457289289408,
  456175372800, 455056404416, 453932384256, 452803312320, 451669188608, 450530013120, 449385785856, 448236506816, 447082176000, 445922793408,
  444758359040, 443588872896, 442414334976, 441234745280, 440050103808, 438860410560, 437665665536, 436465868736, 435261020160, 434051119808,
  432836167680, 431616163776, 430391108096, 429161000640, 427925841408, 426685630400, 425440367616, 424190053056, 422934686720, 421674268608,
  420408798720, 419138277056, 417862703616, 416582078400, 415296401408, 414005672640, 412709892096, 411409059776, 410103175680, 408792239808,
  407476252160, 406155212736, 404829121536, 403497978560, 402161783808, 400820537280, 399474238976, 398122888896, 396766487040, 395405033408,
  394038528000, 392666970816, 391290361856, 389908701120, 388521988608, 387130224320, 385733408256, 384331540416, 382924620800, 381512649408,
  380095626240, 378673551296, 377246424576, 375814246080, 374377015808, 372934733760, 371487399936, 370035014336, 368577576960, 367115087808,
  365647546880, 364174954176, 362697309696, 361214613440, 359726865408, 358234065600, 356736214016, 355233310656, 353725355520, 352212348608,
  350694289920, 349171179456, 347643017216, 346109803200, 344571537408, 343028219840, 341479850496, 339926429376, 338367956480, 336804431808,
  335235855360, 333662227136, 332083547136, 330499815360, 328911031808, 327317196480, 325718309376, 324114370496, 322505379840, 320891337408,
  319272243200, 317648097216, 316018899456, 314384649920, 312745348608, 311100995520, 309451590656, 307797134016, 306137625600, 304473065408,
  302803453440, 301128789696, 299449074176, 297764306880, 296074487808, 294379616960, 292679694336, 290974719936, 289264693760, 287549615808,
  285829486080, 284104304576, 282374071296, 280638786240, 278898449408, 277153060800, 275402620416, 273647128256, 271886584320, 270120988608,
  268350341120, 266574641856, 264793890816, 263008088000, 261217233408, 259421327040, 257620368896, 255814358976, 254003297280, 252187183808,
  250366018560, 248539801536, 246708532736, 244872212160, 243030839808, 241184415680, 239332939776, 237476412096, 235614832640, 233748201408,
  231876518400, 229999783616, 228117997056, 226231158720, 224339268608, 222442326720, 220540333056, 218633287616, 216721190400, 214804041408,
  212881840640, 210954588096, 209022283776, 207084927680, 205142519808, 203195060160, 201242548736, 199284985536, 197322370560, 195354703808,
  193381985280, 191404214976, 189421392896, 187433519040, 185440593408, 183442616000, 181439586816, 179431505856, 177418373120, 175400188608,
  173376952320, 171348664256, 169315324416, 167276932800, 165233489408, 163184994240, 161131447296, 159072848576, 157009198080, 154940495808,
  152866741760, 150787935936, 148704078336, 146615168960, 144521207808, 142422194880, 140318130176, 138209013696, 136094845440, 133975625408,
  131851353600, 129722030016, 127587654656, 125448227520, 123303748608, 121154217920, 118999635456, 116840001216, 114675315200, 112505577408,
  110330787840, 108150946496, 105966053376, 103776108480, 101581111808, 99381063360, 97175963136, 94965811136, 92750607360, 90530351808,
  88305044480, 86074685376, 83839274496, 81598811840, 79353297408, 77102731200, 74847113216, 72586443456, 70320721920, 68049948608,
  65774123520, 63493246656, 61207318016, 58916337600, 56620305408, 54319221440, 52013085696, 49701898176, 47385658880, 45064367808,
  42738024960, 40406630336, 38070183936, 35728685760, 33382135808, 31030534080, 28673880576, 26312175296, 23945418240, 21573609408,
  19196748800, 16814836416, 14427872256, 12035856320, 9638788608, 7236669120, 4829497856, 2417274816, 0]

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
[0, 344878757, 689038009, 1032477756, 1375197998, 1717198735, 2058479967, 2399041694, 2738883916, 3078006633,
  3416409845, 3754093552, 4091057754, 4427302451, 4762827643, 5097633330, 5431719512, 5765086189, 6097733361, 6429661028,
  6760869190, 7091357847, 7421126998, 7750176644, 8078506785, 8406117421, 8733008551, 9059180176, 9384632296, 9709364911,
  10033378020, 10356671624, 10679245723, 11001100316, 11322235404, 11642650986, 11962347063, 12281323635, 12599580701, 12917118262,
  13233936317, 13550034867, 13865413911, 14180073450, 14494013483, 14807234011, 15119735033, 15431516550, 15742578561, 16052921067,
  16362544067, 16671447562, 16979631551, 17287096035, 17593841013, 17899866486, 18205172453, 18509758915, 18813625872, 19116773323,
  19419201269, 19720909709, 20021898644, 20322168074, 20621717999, 20920548418, 21218659332, 21516050741, 21812722645, 22108675044,
  22403907938, 22698421326, 22992215209, 23285289588, 23577644462, 23869279831, 24160195695, 24450392054, 24739868908, 25028626258,
  25316664103, 25603982443, 25890581279, 26176460610, 26461620437, 26746060759, 27029781577, 27312782891, 27595064700, 27876627005,
  28157469806, 28437593102, 28716996894, 28995681182, 29273645966, 29550891246, 29827417022, 30103223293, 30378310060, 30652677323,
  30926325082, 31199253337, 31471462088, 31742951335, 32013721078, 32283771317, 32553102052, 32821713283, 33089605009, 33356777231,
  33623229949, 33888963163, 34153976873, 34418271078, 34681845779, 34944700975, 35206836667, 35468252854, 35728949537, 35988926715,
  36248184388, 36506722557, 36764541221, 37021640380, 37278020034, 37533680183, 37788620826, 38042841964, 38296343597, 38549125724,
  38801188346, 39052531462, 39303155072, 39553059176, 39802243774, 40050708866, 40298454452, 40545480532, 40791787106, 41037374173,
  41282241734, 41526389788, 41769818335, 42012527376, 42254516910, 42495786937, 42736337457, 42976168469, 43215279974, 43453671972,
  43691344463, 43928297446, 44164530922, 44400044891, 44634839352, 44868914306, 45102269752, 45334905690, 45566822121, 45798019044,
  46028496460, 46258254368, 46487292769, 46715611663, 46943211049, 47170090928, 47396251300, 47621692165, 47846413523, 48070415374,
  48293697718, 48516260555, 48738103886, 48959227711, 49179632029, 49399316841, 49618282148, 49836527949, 50054054245, 50270861035,
  50486948320, 50702316101, 50916964377, 51130893149, 51344102417, 51556592181, 51768362442, 51979413199, 52189744453, 52399356205,
  52608248454, 52816421201, 53023874446, 53230608189, 53436622431, 53641917172, 53846492412, 54050348151, 54253484390, 54455901128,
  54657598366, 54858576104, 55058834343, 55258373082, 55457192322, 55655292062, 55852672303, 56049333045, 56245274288, 56440496032,
  56634998276, 56828781021, 57021844267, 57214188014, 57405812262, 57596717011, 57786902260, 57976368009, 58165114259, 58353141009,
  58540448258, 58727036007, 58912904255, 59098053002, 59282482248, 59466191992, 59649182234, 59831452974, 60013004211, 60193835945,
  60373948175, 60553340901, 60732014123, 60909967840, 61087202051, 61263716756, 61439511955, 61614587646, 61788943830, 61962580506,
  62135497673, 62307695331, 62479173479, 62649932116, 62819971242, 62989290857, 63157890960, 63325771550, 63492932627, 63659374191,
  63825096241, 63990098776, 64154381796, 64317945300, 64480789288, 64642913760, 64804318715, 64965004153, 65124970074, 65284216477,
  65442743362, 65600550729, 65757638577, 65914006906, 66069655717, 66224585009, 66378794782, 66532285036, 66685055772, 66837106989,
  66988438687, 67139050867, 67288943529, 67438116673, 67586570300, 67734304410, 67881319004, 68027614082, 68173189644, 68318045692,
  68462182226, 68605599247, 68748296755, 68890274752, 69031533238, 69172072214, 69311891682, 69450991642, 69589372096, 69727033044,
  69863974488, 70000196430, 70135698870, 70270481810, 70404545252, 70537889196, 70670513645, 70802418599, 70933604061, 71064070032,
  71193816513, 71322843506, 71451151012, 71578739033, 71705607571, 71831756627, 71957186202, 72081896298, 72205886917, 72329158059,
  72451709726, 72573541919, 72694654640, 72815047889, 72934721667, 73053675975, 73171910814, 73289426184, 73406222086, 73522298519,
  73637655484, 73752292981, 73866211009, 73979409568, 74091888658, 74203648277, 74314688425, 74425009101, 74534610303, 74643492030,
  74751654280, 74859097051, 74965820342, 75071824151, 75177108475, 75281673312, 75385518660, 75488644516, 75591050877, 75692737741,
  75793705105, 75893952966, 75993481321, 76092290167, 76190379500, 76287749318, 76384399617, 76480330394, 76575541646, 76670033369,
  76763805560, 76856858216, 76949191334, 77040804910, 77131698941, 77221873424, 77311328356, 77400063734, 77488079555, 77575375817,
  77661952516, 77747809650, 77832947217, 77917365215, 78001063641, 78084042493, 78166301770, 78247841470, 78328661591, 78408762133,
  78488143094, 78566804473, 78644746270, 78721968485, 78798471117, 78874254167, 78949317635, 79023661522, 79097285828, 79170190555,
  79242375705, 79313841278, 79384587277, 79454613705, 79523920563, 79592507855, 79660375584, 79727523753, 79793952366, 79859661426,
  79924650938, 79988920907, 80052471337, 80115302233, 80177413601, 80238805446, 80299477774, 80359430590, 80418663902, 80477177715,
  80534972037, 80592046874, 80648402234, 80704038123, 80758954549, 80813151520, 80866629043, 80919387127, 80971425779, 81022745007,
  81073344819, 81123225224, 81172386229, 81220827842, 81268550072, 81315552926, 81361836413, 81407400540, 81452245314, 81496370743,
  81539776835, 81582463596, 81624431032, 81665679150, 81706207956, 81746017455, 81785107652, 81823478551, 81861130156, 81898062470,
  81934275496, 81969769236, 82004543690, 82038598858, 82071934739, 82104551331, 82136448631, 82167626634, 82198085335, 82227824726,
  82256844799, 82285145544, 82312726948, 82339588998, 82365731679, 82391154974, 82415858866, 82439843336, 82463108365, 82485653933,
  82507480018, 82528586599, 82548973655, 82568641163, 82587589100, 82605817445, 82623326174, 82640115266, 82656184698, 82671534448,
  82686164495, 82700074818, 82713265396, 82725736209, 82737487238, 82748518464, 82758829869, 82768421436, 82777293150, 82785444995,
  82792876957, 82799589024, 82805581183, 82810853424, 82815405737, 82819238114, 82822350548, 82824743033, 82826415565, 82827368141,
  82827600759, 82827113419, 82825906122, 82823978870, 82821331667, 82817964520, 82813877435, 82809070421, 82803543488, 82797296647,
  82790329912, 82782643298, 82774236820, 82765110497, 82755264347, 82744698391, 82733412651, 82721407150, 82708681913, 82695236965,
  82681072334, 82666188047, 82650584135, 82634260627, 82617217556, 82599454954, 82580972854, 82561771291, 82541850301, 82521209919,
  82499850182, 82477771128, 82454972795, 82431455221, 82407218446, 82382262509, 82356587449, 82330193306, 82303080121, 82275247933,
  82246696782, 82217426707, 82187437748, 82156729944, 82125303333, 82093157953, 82060293841, 82026711034, 81992409566, 81957389472,
  81921650785, 81885193536, 81848017755, 81810123470, 81771510708, 81732179494, 81692129850, 81651361796, 81609875350, 81567670526,
  81524747338, 81481105794, 81436745900, 81391667659, 81345871069, 81299356126, 81252122821, 81204171141, 81155501067, 81106112578,
  81056005645, 81005180235, 80953636310, 80901373824, 80848392727, 80794692961, 80740274461, 80685137155, 80629280963, 80572705796,
  80515411558, 80457398142, 80398665432, 80339213302, 80279041615, 80218150222, 80156538961, 80094207658, 80031156125, 79967384157,
  79902891534, 79837678017, 79771743387, 79705087441, 79637709995, 79569610880, 79500789944, 79431247050, 79360982082, 79289994935,
  79218285518, 79145853755, 79072699584, 78998822956, 78924223836, 78848902202, 78772858044, 78696091364, 78618602175, 78540390503,
  78461456383, 78381799863, 78301420999, 78220319857, 78138496513, 78055951053, 77972683570, 77888694166, 77803982951, 77718550042,
  77632395564, 77545519649, 77457922436, 77369604068, 77280564697, 77190804478, 77100323573, 77009122146, 76917200368, 76824558414,
  76731196461, 76637114691, 76542313293, 76446792470, 76350552424, 76253593361, 76155915486, 76057519005, 75958404124, 75858571050,
  75758019987, 75656751145, 75554764732, 75452060954, 75348640014, 75244502113, 75139647449, 75034076217, 74927788608, 74820784809,
  74713065003, 74604629368, 74495478078, 74385611301, 74275029199, 74163731928, 74051719639, 73938992476, 73825550580, 73711394081,
  73596523102, 73480937756, 73364638147, 73247624371, 73129896513, 73011454646, 72892298834, 72772429128, 72651845569, 72530548183,
  72408536986, 72285811977, 72162373145, 72038220465, 71913353893, 71787773372, 71661478828, 71534470168, 71406747285, 71278310050,
  71149158319, 71019291925, 70888710682, 70757414383, 70625402799, 70492675679, 70359232747, 70225073703, 70090198221, 69954605949,
  69818296508, 69681269489, 69543524454, 69405060936, 69265878434, 69125976415, 68985354309, 68844011509, 68701947372, 68559161212,
  68415652303, 68271419874, 68126463107, 67980781137, 67834373047, 67687237866, 67539374566, 67390782058, 67241459187, 67091404732,
  66940617396, 66789095805, 66636838500, 66483843929, 66330110441, 66175636276, 66020419551, 65864458250, 65707750203, 65550293066,
  65392084285, 65233125982, 65073420325, 64912969362, 64751774980, 64589839111, 64427163651, 64263751179, 64099602913, 63934720680,
  63769106269, 63602761432, 63435687884, 63267887303, 63099361328, 62930111562, 62760139525, 62589446744, 62418034710, 62245904876,
  62073058656, 61899497427, 61725222479, 61550235114, 61374536594, 61198128144, 61021010949, 60843186105, 60664654722, 60485417868,
  60305476573, 60124831827, 59943484581, 59761435745, 59578686190, 59395236692, 59211088041, 59026240986, 58840696234, 58654454451,
  58467516261, 58279882921, 58091556204, 57902536474, 57712824167, 57522419560, 57331322884, 57139534446, 56947054386, 56753882799,
  56560020465, 56365467380, 56170223492, 55974288701, 55777662859, 55580345768, 55382337180, 55183636929, 54984244664, 54784159981,
  54583382424, 54381911622, 54179747008, 53976887960, 53773333944, 53569084222, 53364138440, 53158495886, 52952155637, 52745116707,
  52537378048, 52328938544, 52119797176, 51909952693, 51699403776, 51488149034, 51276187004, 51063516320, 50850135365, 50636042445,
  50421235783, 50205713785, 49989474643, 49772516061, 49554836073, 49336432524, 49117302990, 48897445264, 48676856695, 48455534923,
  48233477035, 48010680302, 47787141797, 47562858453, 47337827106, 47112044428, 46885506922, 46658210972, 46430152807, 46201328499,
  45971733965, 45741364907, 45510217027, 45278285636, 45045565836, 44812052509, 44577740300, 44342623602, 44106696546, 43869952972,
  43632386418, 43393990093, 43154756939, 42914679399, 42673749500, 42431958814, 42189298412, 41945758813, 41701329929, 41456000992,
  41209760503, 40962596046, 40714494213, 40465440454, 40215418873, 39964411983, 39712400343, 39459362108, 39205272369, 38950101428,
  38694454839, 38438340524, 38181745104, 37924649594, 37667061937, 37408979251, 37150492232, 36891426579, 36631862579, 36371797219,
  36111227447, 35850150167, 35588562242, 35326460489, 35063841683, 34800696648, 34537027972, 34272832286, 34008106174, 33742846168,
  33477048748, 33210704153, 32943814955, 32676377472, 32408387980, 32139842669, 31870731218, 31601056186, 31330813609, 31059999431,
  30788609544, 30516639773, 30244085875, 29970943533, 29697201433, 29422862049, 29147920842, 28872373193, 28596214402, 28319439688,
  28042131957, 27764359587, 27485941240, 27206886528, 26927175172, 26646801671, 26365775813, 26084076510, 25801697969, 25518729306,
  25235069329, 24950711857, 24665650614, 24379879162, 24093390946, 23806179288, 23518254486, 23229592378, 22940185842, 22650027562,
  22359128092, 22067461753, 21775020755, 21481815806, 21187819968, 20893082433, 20597556343, 20301213443, 20004044727, 19706040917,
  19407192517, 19107510637, 18806964366, 18505543422, 18203237265, 17900035014, 17595947981, 17290942151, 16985005669, 16678126346,
  16370325924, 16061575253, 15751808950, 15441067563, 15129324620, 14816543006, 14502748580, 14187881182, 13871976236, 13554959347,
  13236851715, 12917624549, 12597257027, 12275733238, 11953028909, 11629118563, 11303983302, 10977599492, 10649942634, 10320989003,
  9990706288, 9659090453, 9326086167, 8991661601, 8655783196, 8318415219, 7979519476, 7639056186, 7296981794, 6953250875,
  6607814090, 6260629993, 5911626720, 5560742472, 5207910222, 4853056447, 4496100458, 4136953829, 3775518000, 3411687409,
  3045330963, 2676307696, 2304455505, 1929584806, 1551473077, 1169848658, 784379770, 394645948, 0]

private def eVec130 : List Nat :=
[0, 4059801, 8115750, 12167805, 16215926, 20260073, 24300205, 28336281, 32368261, 36396104,
  40419771, 44439221, 48454415, 52465311, 56471871, 60474054, 64471821, 68465132, 72453947, 76438228,
  80417934, 84393027, 88363466, 92329214, 96290231, 100246477, 104197915, 108144505, 112086209, 116022988,
  119954804, 123881617, 127803391, 131720086, 135631665, 139538090, 143439321, 147335323, 151226056, 155111484,
  158991568, 162866271, 166735557, 170599386, 174457723, 178310530, 182157770, 185999406, 189835402, 193665720,
  197490324, 201309178, 205122245, 208929488, 212730872, 216526361, 220315917, 224099506, 227877092, 231648638,
  235414110, 239173471, 242926686, 246673719, 250414537, 254149103, 257877382, 261599339, 265314940, 269024150,
  272726934, 276423258, 280113087, 283796387, 287473123, 291143262, 294806770, 298463612, 302113756, 305757166,
  309393810, 313023654, 316646665, 320262809, 323872053, 327474365, 331069711, 334658058, 338239374, 341813626,
  345380781, 348940807, 352493673, 356039344, 359577791, 363108980, 366632879, 370149457, 373658683, 377160524,
  380654949, 384141928, 387621428, 391093419, 394557869, 398014748, 401464025, 404905670, 408339651, 411765939,
  415184502, 418595312, 421998337, 425393548, 428780915, 432160409, 435531999, 438895655, 442251350, 445599053,
  448938735, 452270367, 455593921, 458909366, 462216676, 465515820, 468806771, 472089501, 475363980, 478630181,
  481888076, 485137637, 488378836, 491611645, 494836038, 498051986, 501259462, 504458439, 507648890, 510830788,
  514004107, 517168819, 520324897, 523472316, 526611050, 529741071, 532862353, 535974872, 539078600, 542173513,
  545259584, 548336788, 551405099, 554464493, 557514944, 560556427, 563588917, 566612390, 569626820, 572632184,
  575628456, 578615614, 581593631, 584562485, 587522151, 590472606, 593413826, 596345787, 599268466, 602181840,
  605085885, 607980579, 610865898, 613741820, 616608322, 619465381, 622312975, 625151082, 627979679, 630798745,
  633608257, 636408194, 639198534, 641979255, 644750337, 647511756, 650263494, 653005528, 655737837, 658460401,
  661173200, 663876211, 666569416, 669252793, 671926323, 674589986, 677243761, 679887629, 682521570, 685145565,
  687759594, 690363637, 692957677, 695541693, 698115667, 700679580, 703233414, 705777149, 708310768, 710834252,
  713347584, 715850744, 718343716, 720826481, 723299021, 725761320, 728213361, 730655124, 733086595, 735507755,
  737918588, 740319077, 742709205, 745088957, 747458315, 749817264, 752165787, 754503868, 756831492, 759148643,
  761455306, 763751464, 766037103, 768312208, 770576763, 772830753, 775074164, 777306982, 779529190, 781740776,
  783941725, 786132023, 788311655, 790480609, 792638869, 794786423, 796923257, 799049358, 801164712, 803269307,
  805363129, 807446166, 809518404, 811579832, 813630437, 815670206, 817699128, 819717190, 821724381, 823720688,
  825706100, 827680606, 829644193, 831596852, 833538570, 835469337, 837389141, 839297973, 841195821, 843082674,
  844958524, 846823359, 848677169, 850519944, 852351675, 854172352, 855981965, 857780504, 859567961, 861344327,
  863109591, 864863746, 866606783, 868338692, 870059466, 871769095, 873467572, 875154889, 876831038, 878496010,
  880149798, 881792394, 883423791, 885043981, 886652958, 888250714, 889837242, 891412535, 892976587, 894529391,
  896070941, 897601230, 899120251, 900628000, 902124470, 903609655, 905083550, 906546149, 907997446, 909437437,
  910866116, 912283478, 913689518, 915084231, 916467614, 917839660, 919200367, 920549729, 921887742, 923214403,
  924529707, 925833652, 927126232, 928407445, 929677287, 930935755, 932182846, 933418557, 934642885, 935855827,
  937057381, 938247544, 939426313, 940593688, 941749664, 942894241, 944027417, 945149189, 946259557, 947358518,
  948446072, 949522217, 950586952, 951640276, 952682189, 953712688, 954731775, 955739448, 956735708, 957720553,
  958693984, 959656000, 960606603, 961545792, 962473567, 963389930, 964294880, 965188419, 966070548, 966941267,
  967800578, 968648482, 969484980, 970310074, 971123766, 971926057, 972716949, 973496445, 974264546, 975021255,
  975766574, 976500505, 977223052, 977934217, 978634003, 979322413, 979999451, 980665118, 981319419, 981962358,
  982593938, 983214162, 983823035, 984420560, 985006742, 985581585, 986145094, 986697272, 987238124, 987767656,
  988285872, 988792776, 989288375, 989772673, 990245675, 990707387, 991157815, 991596965, 992024841, 992441450,
  992846798, 993240892, 993623737, 993995340, 994355707, 994704845, 995042761, 995369462, 995684954, 995989244,
  996282341, 996564251, 996834981, 997094540, 997342934, 997580172, 997806261, 998021210, 998225027, 998417719,
  998599296, 998769765, 998929135, 999077416, 999214615, 999340741, 999455804, 999559812, 999652776, 999734704,
  999805605, 999865489, 999914366, 999952246, 999979138, 999995053, 1000000000, 999993990, 999977032, 999949138,
  999910318, 999860582, 999799942, 999728407, 999645989, 999552699, 999448547, 999333546, 999207707, 999071040,
  998923558, 998765272, 998596193, 998416335, 998225708, 998024325, 997812198, 997589339, 997355761, 997111476,
  996856497, 996590836, 996314507, 996027523, 995729895, 995421639, 995102767, 994773292, 994433227, 994082588,
  993721386, 993349637, 992967354, 992574551, 992171242, 991757442, 991333165, 990898425, 990453237, 989997617,
  989531578, 989055135, 988568304, 988071100, 987563538, 987045634, 986517402, 985978859, 985430020, 984870900,
  984301517, 983721885, 983132021, 982531941, 981921662, 981301199, 980670570, 980029790, 979378877, 978717847,
  978046717, 977365505, 976674227, 975972900, 975261542, 974540170, 973808802, 973067455, 972316147, 971554895,
  970783717, 970002632, 969211657, 968410810, 967600110, 966779575, 965949223, 965109073, 964259143, 963399452,
  962530018, 961650861, 960761999, 959863451, 958955236, 958037374, 957109883, 956172783, 955226093, 954269832,
  953304020, 952328677, 951343823, 950349476, 949345657, 948332385, 947309681, 946277565, 945236056, 944185175,
  943124942, 942055377, 940976501, 939888334, 938790896, 937684209, 936568292, 935443166, 934308852, 933165371,
  932012743, 930850990, 929680132, 928500191, 927311187, 926113141, 924906076, 923690011, 922464969, 921230970,
  919988036, 918736189, 917475449, 916205839, 914927380, 913640093, 912344000, 911039123, 909725484, 908403105,
  907072006, 905732211, 904383740, 903026618, 901660865, 900286504, 898903558, 897512050, 896112004, 894703441,
  893286386, 891860862, 890426892, 888984501, 887533713, 886074550, 884607038, 883131201, 881647063, 880154649,
  878653983, 877145090, 875627995, 874102723, 872569298, 871027747, 869478094, 867920365, 866354585, 864780780,
  863198974, 861609195, 860011468, 858405817, 856792271, 855170853, 853541592, 851904511, 850259639, 848607000,
  846946622, 845278530, 843602751, 841919312, 840228239, 838529558, 836823296, 835109481, 833388137, 831659293,
  829922974, 828179208, 826428021, 824669441, 822903494, 821130206, 819349606, 817561719, 815766574, 813964195,
  812154612, 810337850, 808513937, 806682899, 804844765, 802999559, 801147311, 799288046, 797421793, 795548577,
  793668425, 791781366, 789887426, 787986631, 786079009, 784164588, 782243393, 780315452, 778380791, 776439439,
  774491421, 772536764, 770575496, 768607643, 766633233, 764652291, 762664845, 760670922, 758670548, 756663749,
  754650554, 752630988, 750605077, 748572849, 746534331, 744489547, 742438526, 740381293, 738317876, 736248299,
  734172590, 732090775, 730002880, 727908932, 725808956, 723702979, 721591026, 719473124, 717349299, 715219577,
  713083983, 710942543, 708795284, 706642231, 704483409, 702318844, 700148562, 697972588, 695790949, 693603668,
  691410772, 689212286, 687008235, 684798644, 682583538, 680362943, 678136884, 675905385, 673668471, 671426168,
  669178499, 666925507, 664667232, 662403714, 660134995, 657861114, 655582111, 653298025, 651008895, 648714760,
  646415659, 644111630, 641802711, 639488939, 637170352, 634846986, 632518879, 630186067, 627848586, 625506472,
  623159761, 620808488, 618452688, 616092396, 613727647, 611358474, 608984913, 606606996, 604224757, 601838229,
  599447446, 597052440, 594653243, 592249888, 589842407, 587430832, 585015193, 582595523, 580171852, 577744212,
  575312631, 572877142, 570437774, 567994556, 565547519, 563096692, 560642104, 558183784, 555721760, 553256061,
  550786716, 548313752, 545837197, 543357080, 540873426, 538386264, 535895621, 533401522, 530903996, 528403068,
  525898764, 523391110, 520880132, 518365857, 515848308, 513327511, 510803492, 508276274, 505745883, 503212344,
  500675679, 498135914, 495593071, 493047176, 490498250, 487946319, 485391404, 482833528, 480272715, 477708988,
  475142367, 472572876, 470000537, 467425372, 464847402, 462266649, 459683134, 457096879, 454507905, 451916232,
  449321882, 446724875, 444125231, 441522971, 438918115, 436310682, 433700694, 431088168, 428473125, 425855585,
  423235566, 420613087, 417988167, 415360826, 412731082, 410098952, 407464457, 404827613, 402188439, 399546953,
  396903172, 394257115, 391608798, 388958240, 386305456, 383650466, 380993284, 378333929, 375672418, 373008765,
  370342989, 367675105, 365005130, 362333080, 359658970, 356982816, 354304635, 351624442, 348942252, 346258081,
  343573910, 340889739, 338205568, 335521397, 332837226, 330153055, 327468884, 324784713, 322100542, 319416371,
  316732200, 314048029, 311363858, 308679687, 305995516, 303311345, 300627174, 297943003, 295258832, 292574661,
  289890490, 287206319, 284522148, 281837977, 279153806, 276469635, 273785464, 271101293, 268417122, 265732951,
  263048780, 260364609, 257680438, 254996267, 252312096, 249627925, 246943754, 244259583, 241575412, 238891241,
  236207070, 233522899, 230838728, 228154557, 225470386, 222786215, 220102044, 217417873, 214733702, 212049531,
  209365360, 206681189, 203997018, 201312847, 198628676, 195944505, 193260334, 190576163, 187891992, 185207821,
  182523650, 179839479, 177155308, 174471137, 171786966, 169102795, 166418624, 163734453, 161050282, 158366111,
  155681940, 152997769, 150313598, 147629427, 144945256, 142261085, 139576914, 136892743, 134208572, 131524401,
  128840230, 126156059, 123471888, 120787717, 118103546, 115419375, 112735204, 110051033, 107366862, 104682691,
  101998520, 99314349, 96630178, 93946007, 91261836, 88577665, 85893494, 83209323, 80525152, 77840981,
  75156810, 72472639, 69788468, 67104297, 64420126, 61735955, 59051784, 56367612, 53683440, 50999268,
  48315096, 45630924, 42946752, 40262580, 37578408, 34894236, 32210064, 29525892, 26841720, 24157548,
  21473376, 18789204, 16105032, 13420860, 10736688, 8052516, 5368344, 2684172, 0]

private def u130 : List Nat :=
[0, 344878758, 689038010, 1032477757, 1375197999, 1717198736, 2058479968, 2399041695, 2738883917, 3078006634,
  3416409846, 3754093553, 4091057755, 4427302452, 4762827644, 5097633331, 5431719513, 5765086190, 6097733362, 6429661029,
  6760869191, 7091357848, 7421126999, 7750176645, 8078506786, 8406117422, 8733008552, 9059180177, 9384632297, 9709364912,
  10033378021, 10356671625, 10679245724, 11001100317, 11322235405, 11642650987, 11962347064, 12281323636, 12599580702, 12917118263,
  13233936318, 13550034868, 13865413912, 14180073451, 14494013484, 14807234012, 15119735034, 15431516551, 15742578562, 16052921068,
  16362544068, 16671447563, 16979631552, 17287096036, 17593841014, 17899866487, 18205172454, 18509758916, 18813625873, 19116773324,
  19419201270, 19720909710, 20021898645, 20322168075, 20621718000, 20920548419, 21218659333, 21516050742, 21812722646, 22108675045,
  22403907939, 22698421327, 22992215210, 23285289589, 23577644463, 23869279832, 24160195696, 24450392055, 24739868909, 25028626259,
  25316664104, 25603982444, 25890581280, 26176460611, 26461620438, 26746060760, 27029781578, 27312782892, 27595064701, 27876627006,
  28157469807, 28437593103, 28716996895, 28995681183, 29273645967, 29550891247, 29827417023, 30103223294, 30378310061, 30652677324,
  30926325083, 31199253338, 31471462089, 31742951336, 32013721079, 32283771318, 32553102053, 32821713284, 33089605010, 33356777232,
  33623229950, 33888963164, 34153976874, 34418271079, 34681845780, 34944700976, 35206836668, 35468252855, 35728949538, 35988926716,
  36248184389, 36506722558, 36764541222, 37021640381, 37278020035, 37533680184, 37788620827, 38042841965, 38296343598, 38549125725,
  38801188347, 39052531463, 39303155073, 39553059177, 39802243775, 40050708867, 40298454454, 40545480534, 40791787108, 41037374175,
  41282241736, 41526389790, 41769818337, 42012527378, 42254516912, 42495786939, 42736337459, 42976168471, 43215279976, 43453671974,
  43691344465, 43928297448, 44164530924, 44400044893, 44634839354, 44868914308, 45102269754, 45334905692, 45566822123, 45798019046,
  46028496462, 46258254370, 46487292771, 46715611665, 46943211051, 47170090930, 47396251302, 47621692167, 47846413525, 48070415376,
  48293697720, 48516260557, 48738103888, 48959227713, 49179632031, 49399316843, 49618282150, 49836527951, 50054054247, 50270861037,
  50486948322, 50702316103, 50916964379, 51130893151, 51344102419, 51556592183, 51768362444, 51979413201, 52189744455, 52399356207,
  52608248456, 52816421203, 53023874448, 53230608191, 53436622433, 53641917174, 53846492414, 54050348153, 54253484392, 54455901130,
  54657598368, 54858576106, 55058834345, 55258373084, 55457192324, 55655292064, 55852672305, 56049333047, 56245274290, 56440496034,
  56634998278, 56828781023, 57021844269, 57214188016, 57405812264, 57596717013, 57786902262, 57976368011, 58165114261, 58353141011,
  58540448260, 58727036009, 58912904257, 59098053004, 59282482250, 59466191994, 59649182236, 59831452976, 60013004213, 60193835947,
  60373948177, 60553340903, 60732014125, 60909967842, 61087202053, 61263716758, 61439511957, 61614587648, 61788943832, 61962580508,
  62135497675, 62307695333, 62479173481, 62649932118, 62819971244, 62989290859, 63157890962, 63325771552, 63492932629, 63659374193,
  63825096243, 63990098778, 64154381798, 64317945302, 64480789290, 64642913762, 64804318717, 64965004155, 65124970076, 65284216479,
  65442743364, 65600550731, 65757638579, 65914006908, 66069655719, 66224585011, 66378794784, 66532285038, 66685055774, 66837106991,
  66988438689, 67139050869, 67288943531, 67438116675, 67586570302, 67734304412, 67881319006, 68027614084, 68173189646, 68318045694,
  68462182228, 68605599249, 68748296757, 68890274754, 69031533240, 69172072216, 69311891684, 69450991644, 69589372098, 69727033046,
  69863974490, 70000196432, 70135698872, 70270481812, 70404545254, 70537889198, 70670513647, 70802418601, 70933604063, 71064070034,
  71193816515, 71322843508, 71451151014, 71578739035, 71705607573, 71831756629, 71957186204, 72081896300, 72205886919, 72329158061,
  72451709728, 72573541921, 72694654642, 72815047891, 72934721669, 73053675977, 73171910816, 73289426186, 73406222088, 73522298521,
  73637655486, 73752292983, 73866211011, 73979409570, 74091888660, 74203648279, 74314688427, 74425009103, 74534610305, 74643492032,
  74751654282, 74859097053, 74965820344, 75071824153, 75177108477, 75281673314, 75385518662, 75488644518, 75591050879, 75692737743,
  75793705107, 75893952968, 75993481323, 76092290169, 76190379502, 76287749320, 76384399619, 76480330396, 76575541648, 76670033371,
  76763805562, 76856858218, 76949191336, 77040804912, 77131698943, 77221873426, 77311328358, 77400063736, 77488079557, 77575375819,
  77661952518, 77747809652, 77832947219, 77917365217, 78001063643, 78084042495, 78166301772, 78247841472, 78328661593, 78408762135,
  78488143096, 78566804475, 78644746272, 78721968487, 78798471119, 78874254169, 78949317637, 79023661524, 79097285830, 79170190557,
  79242375707, 79313841280, 79384587279, 79454613707, 79523920565, 79592507857, 79660375586, 79727523755, 79793952368, 79859661428,
  79924650940, 79988920909, 80052471339, 80115302235, 80177413603, 80238805448, 80299477776, 80359430592, 80418663904, 80477177717,
  80534972039, 80592046876, 80648402236, 80704038125, 80758954551, 80813151522, 80866629045, 80919387129, 80971425781, 81022745009,
  81073344821, 81123225226, 81172386231, 81220827844, 81268550074, 81315552928, 81361836415, 81407400542, 81452245316, 81496370745,
  81539776837, 81582463598, 81624431034, 81665679152, 81706207958, 81746017457, 81785107654, 81823478553, 81861130158, 81898062472,
  81934275498, 81969769238, 82004543692, 82038598860, 82071934741, 82104551333, 82136448633, 82167626636, 82198085337, 82227824728,
  82256844801, 82285145546, 82312726950, 82339589000, 82365731681, 82391154976, 82415858868, 82439843338, 82463108367, 82485653935,
  82507480020, 82528586601, 82548973657, 82568641165, 82587589102, 82605817447, 82623326176, 82640115268, 82656184700, 82671534450,
  82686164497, 82700074820, 82713265398, 82725736211, 82737487240, 82748518466, 82758829871, 82768421438, 82777293152, 82785444997,
  82792876959, 82799589026, 82805581185, 82810853426, 82815405739, 82819238116, 82822350550, 82824743035, 82826415567, 82827368143,
  82827600761, 82827113421, 82825906124, 82823978872, 82821331669, 82817964522, 82813877437, 82809070423, 82803543490, 82797296649,
  82790329914, 82782643300, 82774236822, 82765110499, 82755264349, 82744698393, 82733412653, 82721407152, 82708681915, 82695236967,
  82681072336, 82666188049, 82650584137, 82634260629, 82617217558, 82599454956, 82580972856, 82561771293, 82541850303, 82521209921,
  82499850184, 82477771130, 82454972797, 82431455223, 82407218448, 82382262511, 82356587451, 82330193308, 82303080123, 82275247935,
  82246696784, 82217426709, 82187437750, 82156729946, 82125303335, 82093157955, 82060293843, 82026711036, 81992409568, 81957389474,
  81921650787, 81885193538, 81848017757, 81810123472, 81771510710, 81732179496, 81692129852, 81651361798, 81609875352, 81567670528,
  81524747340, 81481105796, 81436745902, 81391667661, 81345871071, 81299356128, 81252122823, 81204171143, 81155501069, 81106112580,
  81056005647, 81005180237, 80953636312, 80901373826, 80848392729, 80794692963, 80740274463, 80685137157, 80629280965, 80572705798,
  80515411560, 80457398144, 80398665434, 80339213304, 80279041617, 80218150224, 80156538963, 80094207660, 80031156127, 79967384159,
  79902891536, 79837678019, 79771743389, 79705087443, 79637709997, 79569610882, 79500789946, 79431247052, 79360982084, 79289994937,
  79218285520, 79145853757, 79072699586, 78998822958, 78924223838, 78848902204, 78772858046, 78696091366, 78618602177, 78540390505,
  78461456385, 78381799865, 78301421001, 78220319859, 78138496515, 78055951055, 77972683572, 77888694168, 77803982953, 77718550044,
  77632395566, 77545519651, 77457922438, 77369604070, 77280564699, 77190804480, 77100323575, 77009122148, 76917200370, 76824558416,
  76731196463, 76637114693, 76542313295, 76446792472, 76350552426, 76253593363, 76155915488, 76057519007, 75958404126, 75858571052,
  75758019989, 75656751147, 75554764734, 75452060956, 75348640016, 75244502115, 75139647451, 75034076219, 74927788610, 74820784811,
  74713065005, 74604629370, 74495478080, 74385611303, 74275029201, 74163731930, 74051719641, 73938992478, 73825550582, 73711394083,
  73596523104, 73480937758, 73364638149, 73247624373, 73129896515, 73011454648, 72892298836, 72772429130, 72651845571, 72530548185,
  72408536988, 72285811979, 72162373147, 72038220467, 71913353895, 71787773374, 71661478830, 71534470170, 71406747287, 71278310052,
  71149158321, 71019291927, 70888710684, 70757414385, 70625402801, 70492675681, 70359232749, 70225073705, 70090198223, 69954605951,
  69818296510, 69681269491, 69543524456, 69405060938, 69265878436, 69125976417, 68985354311, 68844011511, 68701947374, 68559161214,
  68415652305, 68271419876, 68126463109, 67980781139, 67834373049, 67687237868, 67539374568, 67390782060, 67241459189, 67091404734,
  66940617398, 66789095807, 66636838502, 66483843931, 66330110443, 66175636278, 66020419553, 65864458252, 65707750205, 65550293068,
  65392084287, 65233125984, 65073420327, 64912969364, 64751774982, 64589839113, 64427163653, 64263751181, 64099602915, 63934720682,
  63769106271, 63602761434, 63435687886, 63267887305, 63099361330, 62930111564, 62760139527, 62589446746, 62418034712, 62245904878,
  62073058658, 61899497429, 61725222481, 61550235116, 61374536596, 61198128146, 61021010951, 60843186107, 60664654724, 60485417870,
  60305476575, 60124831829, 59943484583, 59761435747, 59578686192, 59395236694, 59211088043, 59026240988, 58840696236, 58654454453,
  58467516263, 58279882923, 58091556206, 57902536476, 57712824169, 57522419562, 57331322886, 57139534448, 56947054388, 56753882801,
  56560020467, 56365467382, 56170223494, 55974288703, 55777662861, 55580345770, 55382337182, 55183636931, 54984244666, 54784159983,
  54583382426, 54381911624, 54179747010, 53976887962, 53773333946, 53569084224, 53364138442, 53158495888, 52952155639, 52745116709,
  52537378050, 52328938545, 52119797177, 51909952694, 51699403777, 51488149035, 51276187005, 51063516321, 50850135366, 50636042446,
  50421235784, 50205713786, 49989474644, 49772516062, 49554836074, 49336432525, 49117302991, 48897445265, 48676856696, 48455534924,
  48233477036, 48010680303, 47787141798, 47562858454, 47337827107, 47112044429, 46885506923, 46658210973, 46430152808, 46201328500,
  45971733966, 45741364908, 45510217028, 45278285637, 45045565837, 44812052510, 44577740301, 44342623603, 44106696547, 43869952973,
  43632386419, 43393990094, 43154756940, 42914679400, 42673749501, 42431958815, 42189298413, 41945758814, 41701329930, 41456000993,
  41209760504, 40962596047, 40714494214, 40465440455, 40215418874, 39964411984, 39712400344, 39459362109, 39205272370, 38950101429,
  38694454840, 38438340525, 38181745105, 37924649595, 37667061938, 37408979252, 37150492233, 36891426580, 36631862580, 36371797220,
  36111227448, 35850150168, 35588562243, 35326460490, 35063841684, 34800696649, 34537027973, 34272832287, 34008106175, 33742846169,
  33477048749, 33210704154, 32943814956, 32676377473, 32408387981, 32139842670, 31870731219, 31601056187, 31330813610, 31059999432,
  30788609545, 30516639774, 30244085876, 29970943534, 29697201434, 29422862050, 29147920843, 28872373194, 28596214403, 28319439689,
  28042131958, 27764359588, 27485941241, 27206886529, 26927175173, 26646801672, 26365775814, 26084076511, 25801697970, 25518729307,
  25235069330, 24950711858, 24665650615, 24379879163, 24093390947, 23806179289, 23518254487, 23229592379, 22940185843, 22650027563,
  22359128093, 22067461754, 21775020756, 21481815807, 21187819969, 20893082434, 20597556344, 20301213444, 20004044728, 19706040918,
  19407192518, 19107510638, 18806964367, 18505543423, 18203237266, 17900035015, 17595947982, 17290942152, 16985005670, 16678126347,
  16370325925, 16061575254, 15751808951, 15441067564, 15129324621, 14816543007, 14502748581, 14187881183, 13871976237, 13554959348,
  13236851716, 12917624550, 12597257028, 12275733239, 11953028910, 11629118564, 11303983303, 10977599493, 10649942635, 10320989004,
  9990706289, 9659090454, 9326086168, 8991661602, 8655783197, 8318415220, 7979519477, 7639056187, 7296981795, 6953250876,
  6607814091, 6260629994, 5911626721, 5560742473, 5207910223, 4853056448, 4496100459, 4136953830, 3775518001, 3411687410,
  3045330964, 2676307697, 2304455506, 1929584807, 1551473078, 1169848659, 784379771, 394645949, 0]

private def c169_out : List Nat :=
[0, 323329540, 646023145, 968080533, 1289501423, 1610285533, 1930432584, 2249942296, 2568814391, 2887048590,
  3204644617, 3521602194, 3837921046, 4153600897, 4468641473, 4783042501, 5096803707, 5409924818, 5722405563, 6034245670,
  6345444870, 6656002892, 6965919468, 7275194329, 7583827208, 7891817838, 8199165953, 8505871287, 8811933575, 9117352553,
  9422127958, 9726259526, 10029746996, 10332590107, 10634788597, 10936342207, 11237250678, 11537513750, 11837131166, 12136102669,
  12434428002, 12732106909, 13029139135, 13325524426, 13621262528, 13916353188, 14210796153, 14504591171, 14797737992, 15090236365,
  15382086041, 15673286770, 15963838304, 16253740396, 16542992799, 16831595266, 17119547552, 17406849412, 17693500602, 17979500878,
  18264849998, 18549547719, 18833593800, 19116988000, 19399730078, 19681819796, 19963256915, 20244041196, 20524172402, 20803650296,
  21082474643, 21360645207, 21638161753, 21915024047, 22191231855, 22466784945, 22741683085, 23015926043, 23289513588, 23562445491,
  23834721522, 24106341452, 24377305053, 24647612097, 24917262358, 25186255609, 25454591625, 25722270181, 25989291052, 26255654015,
  26521358847, 26786405326, 27050793230, 27314522338, 27577592430, 27840003285, 28101754685, 28362846411, 28623278246, 28883049972,
  29142161372, 29400612231, 29658402333, 29915531463, 30171999407, 30427805952, 30682950885, 30937433994, 31191255067, 31444413893,
  31696910262, 31948743964, 32199914790, 32450422532, 32700266982, 32949447932, 33197965176, 33445818508, 33693007722, 33939532614,
  34185392979, 34430588614, 34675119317, 34918984884, 35162185114, 35404719806, 35646588760, 35887791776, 36128328654, 36368199196,
  36607403204, 36845940480, 37083810828, 37321014052, 37557549956, 37793418345, 38028619025, 38263151802, 38497016483, 38730212875,
  38962740787, 39194600027, 39425790405, 39656311731, 39886163815, 40115346468, 40343859503, 40571702731, 40798875966, 41025379022,
  41251211712, 41476373852, 41700865257, 41924685743, 42147835126, 42370313224, 42592119855, 42813254837, 43033717990, 43253509133,
  43472628087, 43691074672, 43908848710, 44125950023, 44342378434, 44558133766, 44773215843, 44987624490, 45201359532, 45414420794,
  45626808103, 45838521286, 46049560170, 46259924583, 46469614354, 46678629312, 46886969287, 47094634109, 47301623610, 47507937621,
  47713575974, 47918538501, 48122825036, 48326435413, 48529369466, 48731627030, 48933207940, 49134112033, 49334339145, 49533889113,
  49732761775, 49930956969, 50128474533, 50325314307, 50521476130, 50716959842, 50911765285, 51105892299, 51299340726, 51492110408,
  51684201187, 51875612907, 52066345411, 52256398542, 52445772146, 52634466067, 52822480150, 53009814241, 53196468186, 53382441832,
  53567735026, 53752347615, 53936279448, 54119530372, 54302100237, 54483988891, 54665196184, 54845721967, 55025566090, 55204728404,
  55383208760, 55561007010, 55738123007, 55914556603, 56090307651, 56265376005, 56439761520, 56613464050, 56786483450, 56958819575,
  57130472282, 57301441427, 57471726867, 57641328459, 57810246062, 57978479533, 58146028732, 58312893518, 58479073751, 58644569291,
  58809380000, 58973505738, 59136946368, 59299701752, 59461771753, 59623156235, 59783855061, 59943868097, 60103195207, 60261836257,
  60419791113, 60577059642, 60733641712, 60889537190, 61044745944, 61199267844, 61353102759, 61506250559, 61658711115, 61810484298,
  61961569980, 62111968034, 62261678332, 62410700748, 62559035156, 62706681431, 62853639448, 62999909083, 63145490212, 63290382712,
  63434586461, 63578101337, 63720927219, 63863063987, 64004511520, 64145269698, 64285338403, 64424717516, 64563406920, 64701406497,
  64838716130, 64975335703, 65111265101, 65246504209, 65381052912, 65514911096, 65648078647, 65780555452, 65912341399, 66043436376,
  66173840272, 66303552975, 66432574375, 66560904362, 66688542826, 66815489658, 66941744749, 67067307990, 67192179274, 67316358493,
  67439845540, 67562640308, 67684742690, 67806152580, 67926869872, 68046894461, 68166226240, 68284865105, 68402810951, 68520063673,
  68636623166, 68752489326, 68867662048, 68982141228, 69095926762, 69209018545, 69321416474, 69433120443, 69544130349, 69654446086,
  69764067550, 69872994636, 69981227239, 70088765253, 70195608572, 70301757090, 70407210700, 70511969294, 70616032766, 70719401007,
  70822073910, 70924051367, 71025333270, 71125919512, 71225809984, 71325004579, 71423503190, 71521305709, 71618412029, 71714822044,
  71810535647, 71905552733, 71999873195, 72093496929, 72186423830, 72278653794, 72370186718, 72461022499, 72551161035, 72640602224,
  72729345966, 72817392160, 72904740708, 72991391510, 73077344469, 73162599488, 73247156471, 73331015322, 73414175948, 73496638254,
  73578402149, 73659467541, 73739834339, 73819502453, 73898471795, 73976742277, 74054313812, 74131186314, 74207359699, 74282833883,
  74357608783, 74431684318, 74505060407, 74577736971, 74649713932, 74720991212, 74791568734, 74861446424, 74930624207, 74999102009,
  75066879759, 75133957384, 75200334815, 75266011982, 75330988817, 75395265251, 75458841218, 75521716653, 75583891490, 75645365665,
  75706139114, 75766211775, 75825583586, 75884254486, 75942224415, 75999493312, 76056061118, 76111927775, 76167093225, 76221557410,
  76275320273, 76328381757, 76380741807, 76432400366, 76483357378, 76533612788, 76583166541, 76632018582, 76680168856, 76727617309,
  76774363885, 76820408529, 76865751186, 76910391801, 76954330318, 76997566681, 77040100834, 77081932720, 77123062281, 77163489459,
  77203214196, 77242236432, 77280556106, 77318173157, 77355087523, 77391299140, 77426807942, 77461613864, 77495716837, 77529116792,
  77561813658, 77593807362, 77625097828, 77655684980, 77685568738, 77714749020, 77743225741, 77770998815, 77798068152, 77824433658,
  77850095237, 77875052789, 77899306211, 77922855395, 77945700229, 77967840597, 77989276378, 78010007447, 78030033672, 78049354916,
  78067971035, 78085881880, 78103087294, 78119587112, 78135381161, 78150469281, 78164851327, 78178527169, 78191496691, 78203759789,
  78215316369, 78226166350, 78236309663, 78245746250, 78254476063, 78262499066, 78269815234, 78276424552, 78282327015, 78287522629,
  78292011409, 78295793380, 78298868576, 78301237042, 78302898831, 78303854005, 78304102634, 78303644798, 78302480585, 78300610092,
  78298033425, 78294750696, 78290762027, 78286067546, 78280667388, 78274561696, 78267750620, 78260234315, 78252012945, 78243086679,
  78233455693, 78223120169, 78212080295, 78200336264, 78187888275, 78174736534, 78160881251, 78146322641, 78131060925, 78115096326,
  78098429078, 78081059414, 78062987573, 78044213798, 78024738335, 78004561435, 77983683352, 77962104344, 77939824672, 77916844601,
  77893164397, 77868784331, 77843704676, 77817925707, 77791447702, 77764270941, 77736395706, 77707822281, 77678550951, 77648582004,
  77617915728, 77586552413, 77554492349, 77521735828, 77488283143, 77454134587, 77419290454, 77383751037, 77347516630, 77310587527,
  77272964021, 77234646405, 77195634971, 77155930011, 77115531819, 77074440693, 77032656930, 76990180825, 76947012670, 76903152756,
  76858601371, 76813358800, 76767425326, 76720801231, 76673486795, 76625482293, 76576787997, 76527404175, 76477331091, 76426569004,
  76375118170, 76322978840, 76270151260, 76216635671, 76162432308, 76107541402, 76051963178, 75995697855, 75938745646, 75881106760,
  75822781399, 75763769759, 75704072028, 75643688387, 75582619009, 75520864061, 75458423699, 75395298073, 75331487324, 75266991583,
  75201810972, 75135945605, 75069395585, 75002161004, 74934241946, 74865638484, 74796350679, 74726378580, 74655722225, 74584381640,
  74512356837, 74439647816, 74366254564, 74292177053, 74217415241, 74141969072, 74065838474, 73989023359, 73911523623, 73833339145,
  73754469787, 73674915392, 73594675784, 73513750768, 73432140129, 73349843632, 73266861019, 73183192011, 73098836303, 73013793568,
  72928063451, 72841645573, 72754539524, 72666744867, 72578261134, 72489087825, 72399224406, 72308670309, 72217424927, 72125487614,
  72032857682, 71939534399, 71845516986, 71750804612, 71655396393, 71559291385, 71462488581, 71364986904, 71266785201, 71167882233,
  71068276666, 70967967056, 70866951825, 70765232843, 70662812324, 70559692629, 70455875546, 70351362844, 70246156243, 70140257468,
  70033668224, 69926390193, 69818425037, 69709774370, 69600439812, 69490422960, 69379725392, 69268348663, 69156294282, 69043563708,
  68930158434, 68816079985, 68701329758, 68585909098, 68469819441, 68353062175, 68235638693, 68117550509, 67998798916, 67879385158,
  67759310485, 67638576184, 67517183463, 67395133508, 67272427483, 67149066530, 67025051771, 66900384335, 66775065330, 66649095811,
  66522476811, 66395209373, 66267294517, 66138733305, 66009526712, 65879675597, 65749180858, 65618043373, 65486264551, 65353844761,
  65220784844, 65087085619, 64952747883, 64817772408, 64682159944, 64545911218, 64409026933, 64271507734, 64133354277, 63994567194,
  63855147094, 63715094561, 63574410154, 63433094373, 63291147728, 63148570706, 63005363768, 62861527351, 62717061826, 62571967579,
  62426244969, 62279894329, 62132915967, 61985310163, 61837077171, 61688217217, 61538730459, 61388617070, 61237877193, 61086510945,
  60934518413, 60781899655, 60628655220, 60474786058, 60320292040, 60165173095, 60009429033, 59853059631, 59696064727, 59538444033,
  59380197231, 59221324530, 59061825539, 58901699835, 58740946957, 58579566412, 58417557668, 58254920159, 58091653382, 57927756694,
  57763229414, 57598070821, 57432280261, 57265856933, 57098799993, 56931108666, 56762782022, 56593819428, 56424219977, 56253982599,
  56083106179, 55911589552, 55739431505, 55566630897, 55393186411, 55219096677, 55044360270, 54868975709, 54692941590, 54516256315,
  54338918225, 54160925598, 53982276852, 53802970242, 53623003645, 53442375191, 53261082864, 53079124441, 52896497864, 52713200732,
  52529230867, 52344585664, 52159262658, 51973259229, 51786572648, 51599200109, 51411138678, 51222385288, 51032936778, 50842789864,
  50651941139, 50460387073, 50268123967, 50075148119, 49881455521, 49687042000, 49491903210, 49296034618, 49099431490, 48902088886,
  48704001637, 48505164334, 48305571308, 48105216677, 47904094169, 47702197181, 47499518753, 47296051528, 47091787716, 46886719046,
  46680836712, 46474131333, 46266592805, 46058210246, 45848971875, 45638864852, 45427875089, 45215986961, 45003182950, 44789443112,
  44574743410, 44359654167, 44144235222, 43928513821, 43712395542, 43495878583, 43278956856, 43061632785, 42843904511, 42625770153,
  42407227812, 42188271179, 41968902706, 41749120433, 41528922377, 41308306537, 41087266368, 40865795240, 40643900195, 40421588360,
  40198839124, 39975645628, 39752024419, 39527968606, 39303480727, 39078582473, 38853238068, 38627440368, 38401191865, 38174499986,
  37947352526, 37719747055, 37491681105, 37263152198, 37034157814, 36804700507, 36574777729, 36344381726, 36113509842, 35882164665,
  35650343506, 35418054286, 35185283622, 34952012528, 34718248942, 34483989981, 34249326337, 34014083707, 33778342375, 33542099325,
  33305351502, 33068095807, 32830329099, 32592048193, 32353249860, 32113924921, 31874075961, 31633699608, 31392792441, 31151350989,
  30909371730, 30666844897, 30423773059, 30180152532, 29935979585, 29691250407, 29445954671, 29200094933, 28953667225, 28706667486,
  28459091604, 28210935400, 27962194625, 27712864959, 27462935083, 27212407465, 26961277562, 26709540750, 26457192324, 26204227497,
  25950729170, 25696765716, 25442155790, 25186909000, 24931005060, 24674438464, 24417218993, 24159325553, 23900752344, 23641588476,
  23381732750, 23121178978, 22859920877, 22597952002, 22335265790, 22071855555, 21807731588, 21542869718, 21277262814, 21010903552,
  20743802478, 20475933903, 20207290027, 19937881548, 19667681519, 19396739123, 19125007490, 18852458353, 18579082695, 18304871227,
  18029814441, 17753923434, 17477167282, 17199535690, 16921018103, 16641603626, 16361303556, 16080083863, 15797932675, 15514837787,
  15230820923, 14945852914, 14659868359, 14372907786, 14084944702, 13795941970, 13505925427, 13214834888, 12922705753, 12629463601,
  12335129604, 12039674943, 11743078763, 11445325123, 11146389715, 10846247026, 10544878120, 10242259322, 9938366089, 9633174651,
  9326652647, 9018795988, 8709549286, 8398880652, 8086756460, 7773140906, 7457995716, 7141281026, 6822953188, 6502966674,
  6181272033, 5857827692, 5532561647, 5205411942, 4876311369, 4545186202, 4211955515, 3876530607, 3538812591, 3198695516,
  2856047811, 2510727913, 2162572952, 1811392320, 1456962063, 1099008373, 737195889, 371096983, 0]

private def c170_m0 : List Nat :=
[0, 291035462, 581468484, 871299021, 1160527028, 1449152461, 1737175276, 2024595428, 2311412874, 2597627569,
  2883239469, 3168248531, 3452654711, 3736457966, 4019658252, 4302255526, 4584249744, 4865640864, 5146428842, 5426613636,
  5706195203, 5985173501, 6263548487, 6541320119, 6818488355, 7095053152, 7371014469, 7646372264, 7921126495, 8195277121,
  8468824100, 8741767391, 9014106953, 9285842745, 9556974727, 9827502857, 10097427095, 10366747400, 10635463732, 10903576051,
  11171084317, 11437988491, 11704288532, 11969984401, 12235076058, 12499563465, 12763446582, 13026725370, 13289399790, 13551469804,
  13812935373, 14073796459, 14334053023, 14593705028, 14852752436, 15111195209, 15369033309, 15626266699, 15882895342, 16138919201,
  16394338238, 16649152417, 16903361702, 17156966056, 17409965443, 17662359826, 17914149170, 18165333439, 18415912597, 18665886609,
  18915255440, 19164019054, 19412177417, 19659730494, 19906678250, 20153020651, 20398757662, 20643889250, 20888415380, 21132336019,
  21375651133, 21618360689, 21860464653, 22101962993, 22342855675, 22583142667, 22822823936, 23061899449, 23300369175, 23538233081,
  23775491135, 24012143306, 24248189561, 24483629870, 24718464201, 24952692522, 25186314803, 25419331013, 25651741121, 25883545097,
  26114742910, 26345334529, 26575319925, 26804699068, 27033471927, 27261638473, 27489198676, 27716152507, 27942499936, 28168240934,
  28393375472, 28617903520, 28841825050, 29065140033, 29287848440, 29509950242, 29731445411, 29952333918, 30172615735, 30392290833,
  30611359184, 30829820759, 31047675531, 31264923471, 31481564552, 31697598745, 31913026022, 32127846356, 32342059719, 32555666083,
  32768665420, 32981057703, 33192842904, 33404020996, 33614591952, 33824555744, 34033912345, 34242661727, 34450803864, 34658338729,
  34865266294, 35071586533, 35277299419, 35482404925, 35686903025, 35890793692, 36094076900, 36296752623, 36498820834, 36700281507,
  36901134617, 37101380137, 37301018042, 37500048306, 37698470903, 37896285808, 38093492996, 38290092442, 38486084120, 38681468006,
  38876244075, 39070412303, 39263972665, 39456925137, 39649269695, 39841006315, 40032134974, 40222655648, 40412568313, 40601872946,
  40790569525, 40978658026, 41166138427, 41353010706, 41539274840, 41724930807, 41909978586, 42094418155, 42278249492, 42461472577,
  42644087388, 42826093905, 43007492108, 43188281976, 43368463489, 43548036628, 43727001373, 43905357705, 44083105605, 44260245055,
  44436776036, 44612698529, 44788012517, 44962717982, 45136814907, 45310303275, 45483183069, 45655454272, 45827116868, 45998170842,
  46168616177, 46338452858, 46507680870, 46676300198, 46844310827, 47011712744, 47178505934, 47344690383, 47510266079, 47675233008,
  47839591157, 48003340514, 48166481066, 48329012802, 48490935710, 48652249779, 48812954998, 48973051355, 49132538841, 49291417445,
  49449687157, 49607347968, 49764399868, 49920842849, 50076676901, 50231902016, 50386518186, 50540525402, 50693923657, 50846712944,
  50998893255, 51150464583, 51301426921, 51451780263, 51601524603, 51750659934, 51899186251, 52047103548, 52194411819, 52341111059,
  52487201263, 52632682427, 52777554545, 52921817613, 53065471626, 53208516580, 53350952471, 53492779295, 53633997047, 53774605724,
  53914605322, 54053995838, 54192777267, 54330949606, 54468512852, 54605467001, 54741812049, 54877547993, 55012674829, 55147192553,
  55281101161, 55414400650, 55547091016, 55679172254, 55810644360, 55941507330, 56071761159, 56201405843, 56330441376, 56458867753,
  56586684968, 56713893015, 56840491888, 56966481580, 57091862084, 57216633392, 57340795496, 57464348388, 57587292058, 57709626497,
  57831351694, 57952467638, 58072974317, 58192871718, 58312159828, 58430838634, 58548908121, 58666368274, 58783219078, 58899460518,
  59015092578, 59130115242, 59244528494, 59358332317, 59471526695, 59584111611, 59696087049, 59807452993, 59918209426, 60028356332,
  60137893694, 60246821497, 60355139724, 60462848361, 60569947392, 60676436802, 60782316576, 60887586700, 60992247160, 61096297943,
  61199739037, 61302570428, 61404792105, 61506404056, 61607406271, 61707798739, 61807581451, 61906754398, 62005317571, 62103270963,
  62200614566, 62297348375, 62393472383, 62488986586, 62583890980, 62678185562, 62771870328, 62864945277, 62957410408, 63049265721,
  63140511216, 63231146895, 63321172760, 63410588814, 63499395061, 63587591506, 63675178154, 63762155012, 63848522087, 63934279387,
  64019426921, 64103964699, 64187892731, 64271211030, 64353919607, 64436018476, 64517507651, 64598387147, 64678656979, 64758317164,
  64837367720, 64915808664, 64993640016, 65070861796, 65147474024, 65223476721, 65298869909, 65373653612, 65447827853, 65521392656,
  65594348046, 65666694049, 65738430691, 65809557999, 65880076001, 65949984726, 66019284202, 66087974459, 66156055527, 66223527438,
  66290390222, 66356643911, 66422288538, 66487324136, 66551750738, 66615568378, 66678777090, 66741376908, 66803367867, 66864750003,
  66925523351, 66985687946, 67045243824, 67104191021, 67162529573, 67220259517, 67277380888, 67333893723, 67389798058, 67445093929,
  67499781371, 67553860421, 67607331114, 67660193485, 67712447570, 67764093403, 67815131018, 67865560449, 67915381729, 67964594891,
  68013199967, 68061196988, 68108585985, 68155366988, 68201540025, 68247105125, 68292062315, 68336411621, 68380153067, 68423286678,
  68465812475, 68507730480, 68549040713, 68589743192, 68629837933, 68669324951, 68708204260, 68746475871, 68784139793, 68821196034,
  68857644599, 68893485492, 68928718713, 68963344260, 68997362130, 69030772315, 69063574807, 69095769593, 69127356657, 69158335981,
  69188707543, 69218471318, 69247627277, 69276175388, 69304115614, 69331447915, 69358172246, 69384288557, 69409796795, 69434696901,
  69458988812, 69482672458, 69505747764, 69528214650, 69550073029, 69571322807, 69591963884, 69611996152, 69631419496, 69650233792,
  69668438908, 69686034701, 69703021039, 69719397798, 69735164865, 69750322140, 69764869530, 69778806952, 69792134331, 69804851598,
  69816958695, 69828455569, 69839342176, 69849618480, 69859284450, 69868340064, 69876785307, 69884620170, 69891844651, 69898458754,
  69904462490, 69909855876, 69914638934, 69918811693, 69922374188, 69925326458, 69927668549, 69929400514, 69930522409, 69931034296,
  69930936242, 69930228319, 69928910603, 69926983175, 69924446119, 69921299524, 69917543483, 69913178092, 69908203453, 69902619669,
  69896426848, 69889625101, 69882214542, 69874195289, 69865567462, 69856331185, 69846486584, 69836033787, 69824972927, 69813304137,
  69801027553, 69788143313, 69774651555, 69760552421, 69745846054, 69730532598, 69714612199, 69698085003, 69680951159, 69663210816,
  69644864124, 69625911233, 69606352294, 69586187460, 69565416881, 69544040710, 69522059099, 69499472200, 69476280164, 69452483143,
  69428081287, 69403074747, 69377463671, 69351248208, 69324428506, 69297004710, 69268976965, 69240345414, 69211110199, 69181271459,
  69150829332, 69119783953, 69088135459, 69055883990, 69023029683, 68989572671, 68955513084, 68920851049, 68885586689, 68849720124,
  68813251470, 68776180841, 68738508347, 68700234093, 68661358180, 68621880704, 68581801755, 68541121419, 68499839776, 68457956900,
  68415472861, 68372387721, 68328701537, 68284414360, 68239526235, 68194037199, 68147947283, 68101256513, 68053964908, 68006072478,
  67957579227, 67908485150, 67858790234, 67808494457, 67757597789, 67706100191, 67654001614, 67601301999, 67548001279, 67494099376,
  67439596202, 67384491658, 67328785634, 67272478011, 67215568656, 67158057424, 67099944159, 67041228692, 66981910840, 66921990408,
  66861467186, 66800340951, 66738611463, 66676278470, 66613341702, 66549800874, 66485655684, 66420905813, 66355550924, 66289590662,
  66223024653, 66155852502, 66088073796, 66019688100, 65950694957, 65881093888, 65810884390, 65740065934, 65668637968, 65596599911,
  65523951156, 65450691065, 65376818970, 65302334172, 65227235938, 65151523500, 65075196053, 64998252752, 64920692710, 64842514997,
  64763718635, 64684302597, 64604265800, 64523607105, 64442325308, 64360419137, 64277887243, 64194728194, 64110940461, 64026522409,
  63941472269, 63855791478, 63769481455, 63682543961, 63594980908, 63506793642, 63417983489, 63328551732, 63238499661, 63147828547,
  63056539643, 62964634183, 62872113356, 62778978360, 62685230374, 62590870558, 62495900053, 62400319955, 62304131315, 62207335219,
  62109932789, 62011925019, 61913312855, 61814097338, 61714279460, 61613860222, 61512840748, 61411221945, 61309004671, 61206189796,
  61102778226, 60998770791, 60894168303, 60788971553, 60683181313, 60576798336, 60469823386, 60362257207, 60254100494, 60145353920,
  60036018172, 59926093915, 59815581858, 59704482626, 59592796729, 59480524722, 59367667138, 59254225042, 59140198466, 59025587914,
  58910393870, 58794616798, 58678257139, 58561315315, 58443791725, 58325686748, 58207000706, 58087733934, 57967886747, 57847459436,
  57726452270, 57604865497, 57482699306, 57359953899, 57236629455, 57112726131, 56988244061, 56863183316, 56737543982, 56611326122,
  56484529774, 56357154951, 56229201643, 56100669814, 55971559404, 55841870284, 55711602343, 55580755443, 55449329420, 55317324082,
  55184739211, 55051575078, 54917832355, 54783510642, 54648609598, 54513128766, 54377067659, 54240425849, 54103202788, 53965397896,
  53827011121, 53688041816, 53548489302, 53408352867, 53267631764, 53126325213, 52984432398, 52841952570, 52698884841, 52555228287,
  52410981946, 52266144924, 52120716181, 51974694636, 51828079279, 51680868947, 51533062773, 51384659620, 51235658190, 51086057140,
  50935855081, 50785050576, 50633642262, 50481628601, 50329008005, 50175778832, 50021939386, 49867488048, 49712423007, 49556742394,
  49400444279, 49243526871, 49085988218, 48927825994, 48769038126, 48609622398, 48449576387, 48288897837, 48127584151, 47965632956,
  47803041455, 47639806992, 47475926757, 47311397833, 47146217228, 46980381824, 46813888370, 46646733525, 46478913827, 46310425690,
  46141265409, 45971429112, 45800912924, 45629712668, 45457824003, 45285242417, 45111963213, 44937981497, 44763292169, 44587889902,
  44411769133, 44234924041, 44057348594, 43879036372, 43699980629, 43520174263, 43339609780, 43158279254, 42976174284, 42793285937,
  42609604709, 42425120377, 42239821947, 42053697531, 41866734190, 41678917743, 41490232482, 41300660820, 41110182756, 40918774221,
  40726977885, 40534792008, 40342276429, 40149458394, 39956243482, 39762629890, 39568611529, 39374190824, 39179365916, 38984134925,
  38788495950, 38592442684, 38395977578, 38199098671, 38001803982, 37804091509, 37605954706, 37407386944, 37208395265, 37008986796,
  36809140926, 36608850796, 36408132953, 36206980506, 36005395994, 35803401106, 35600960067, 35398065733, 35194720596, 34990932083,
  34786687989, 34581985884, 34376823300, 34171197759, 33965106741, 33758552801, 33551533389, 33344040752, 33136072234, 32927630423,
  32718712630, 32509326776, 32299459479, 32089091751, 31878231531, 31666875936, 31455115659, 31242776396, 31029938430, 30816598746,
  30602754289, 30388401960, 30173538618, 29958161078, 29742266111, 29525844538, 29308898944, 29091425957, 28873422156, 28654884071,
  28435808178, 28216184711, 27996016240, 27775299079, 27554029499, 27332203687, 27109811318, 26886854947, 26663330605, 26439234232,
  26214561716, 25989308878, 25763471469, 25537045169, 25310018659, 25082394407, 24854167870, 24625334424, 24395889364, 24165827903,
  23935232942, 23704172854, 23472466295, 23240122871, 23007122297, 22773459067, 22539142963, 22304152889, 22068483046, 21832222544,
  21595270184, 21357619778, 21119265043, 20880199534, 20640416688, 20399909820, 20158689219, 19916730715, 19674027177, 19430571281,
  19186373573, 18941408364, 18695667854, 18449162742, 18201866080, 17953827050, 17704998783, 17455353012, 17204880720, 16953572618,
  16701419198, 16448431557, 16194578771, 15939850545, 15684236324, 15427725214, 15170328511, 14912012185, 14652764364, 14392572842,
  14131459344, 13869394701, 13606313512, 13342256305, 13077196587, 12811097221, 12543984044, 12275796872, 12006571104, 11736232318,
  11464801688, 11192250393, 10918557580, 10643707306, 10367675264, 10090435941, 9811970401, 9532254969, 9251265103, 8968977031,
  8685358393, 8400405100, 8114061765, 7826296497, 7537075672, 7246363484, 6954121661, 6660310337, 6364885865, 6067802717,
  5769011442, 5468470467, 5166107788, 4861861449, 4555664242, 4247442441, 3937115120, 3624593578, 3309778928, 2992565220,
  2672820881, 2350404349, 2025152755, 1696875489, 1365348599, 1030298275, 691389157, 348193617, 0]

private def c170_out : List Nat :=
[0, 289783448, 578966014, 867547666, 1155528370, 1442908095, 1729686808, 2015864476, 2301441067, 2586416549,
  2870790890, 3154564057, 3437736019, 3720306744, 4002276199, 4283644353, 4564411175, 4844576633, 5124140695, 5403103330,
  5681464507, 5959224194, 6236382361, 6512938976, 6788894008, 7064247427, 7338999202, 7613149302, 7886697697, 8159644356,
  8431989249, 8703732345, 8974873615, 9245413028, 9515350554, 9784686164, 10053419828, 10321551516, 10589081199, 10856008847,
  11122334431, 11388057922, 11653179290, 11917698507, 12181615544, 12444930372, 12707642963, 12969753288, 13231261318, 13492167026,
  13752470383, 14012171361, 14271269932, 14529766068, 14787659742, 15044950926, 15301639593, 15557725715, 15813209265, 16068090216,
  16322368541, 16576044214, 16829117207, 17081587494, 17333455049, 17584719845, 17835381857, 18085441058, 18334897422, 18583750923,
  18832001536, 19079649235, 19326693995, 19573135790, 19818974596, 20064210387, 20308843139, 20552872826, 20796299425, 21039122910,
  21281343257, 21522960442, 21763974441, 22004385230, 22244192785, 22483397083, 22721998099, 22959995811, 23197390195, 23434181227,
  23670368885, 23905953145, 24140933985, 24375311382, 24609085313, 24842255756, 25074822689, 25306786089, 25538145934, 25768902201,
  25999054869, 26228603916, 26457549320, 26685891060, 26913629114, 27140763460, 27367294077, 27593220943, 27818544038, 28043263340,
  28267378828, 28490890481, 28713798278, 28936102198, 29157802220, 29378898324, 29599390488, 29819278692, 30038562915, 30257243137,
  30475319337, 30692791494, 30909659587, 31125923597, 31341583502, 31556639282, 31771090917, 31984938386, 32198181669, 32410820745,
  32622855594, 32834286196, 33045112530, 33255334577, 33464952315, 33673965725, 33882374786, 34090179479, 34297379783, 34503975678,
  34709967144, 34915354161, 35120136709, 35324314768, 35527888318, 35730857340, 35933221813, 36134981718, 36336137036, 36536687747,
  36736633831, 36935975269, 37134712041, 37332844129, 37530371513, 37727294174, 37923612093, 38119325251, 38314433629, 38508937208,
  38702835970, 38896129897, 39088818970, 39280903170, 39472382480, 39663256882, 39853526357, 40043190888, 40232250458, 40420705049,
  40608554643, 40795799224, 40982438774, 41168473277, 41353902715, 41538727073, 41722946334, 41906560482, 42089569500, 42271973373,
  42453772086, 42634965623, 42815553968, 42995537107, 43174915025, 43353687707, 43531855138, 43709417305, 43886374193, 44062725789,
  44238472079, 44413613050, 44588148688, 44762078981, 44935403916, 45108123480, 45280237661, 45451746447, 45622649827, 45792947789,
  45962640322, 46131727414, 46300209055, 46468085235, 46635355943, 46802021169, 46968080903, 47133535136, 47298383858, 47462627061,
  47626264735, 47789296872, 47951723464, 48113544503, 48274759981, 48435369891, 48595374225, 48754772976, 48913566137, 49071753702,
  49229335665, 49386312019, 49542682759, 49698447879, 49853607374, 50008161239, 50162109468, 50315452057, 50468189002, 50620320298,
  50771845941, 50922765928, 51073080255, 51222788918, 51371891914, 51520389240, 51668280893, 51815566870, 51962247169, 52108321787,
  52253790722, 52398653971, 52542911533, 52686563406, 52829609588, 52972050077, 53113884871, 53255113969, 53395737370, 53535755072,
  53675167073, 53813973372, 53952173968, 54089768860, 54226758046, 54363141525, 54498919295, 54634091355, 54768657703, 54902618337,
  55035973256, 55168722458, 55300865941, 55432403702, 55563335739, 55693662050, 55823382631, 55952497479, 56081006591, 56208909964,
  56336207593, 56462899474, 56588985601, 56714465970, 56839340575, 56963609410, 57087272468, 57210329741, 57332781222, 57454626903,
  57575866774, 57696500825, 57816529045, 57935951423, 58054767946, 58172978602, 58290583378, 58407582259, 58523975232, 58639762282,
  58754943394, 58869518552, 58983487742, 59096850947, 59209608152, 59321759342, 59433304500, 59544243610, 59654576656, 59764303623,
  59873424495, 59981939256, 60089847891, 60197150384, 60303846721, 60409936887, 60515420868, 60620298649, 60724570217, 60828235558,
  60931294660, 61033747510, 61135594096, 61236834407, 61337468432, 61437496161, 61536917583, 61635732690, 61733941473, 61831543924,
  61928540035, 62024929800, 62120713213, 62215890268, 62310460961, 62404425288, 62497783246, 62590534832, 62682680045, 62774218883,
  62865151347, 62955477437, 63045197155, 63134310502, 63222817482, 63310718098, 63398012356, 63484700260, 63570781817, 63656257034,
  63741125918, 63825388479, 63909044725, 63992094667, 64074538317, 64156375686, 64237606787, 64318231633, 64398250239, 64477662619,
  64556468790, 64634668768, 64712262571, 64789250217, 64865631724, 64941407113, 65016576403, 65091139616, 65165096774, 65238447899,
  65311193014, 65383332143, 65454865310, 65525792540, 65596113859, 65665829293, 65734938870, 65803442617, 65871340561, 65938632732,
  66005319159, 66071399871, 66136874898, 66201744271, 66266008021, 66329666179, 66392718777, 66455165847, 66517007421, 66578243532,
  66638874213, 66698899496, 66758319415, 66817134003, 66875343294, 66932947321, 66989946117, 67046339715, 67102128149, 67157311452,
  67211889657, 67265862797, 67319230905, 67371994013, 67424152152, 67475705355, 67526653652, 67576997074, 67626735652, 67675869414,
  67724398390, 67772322608, 67819642095, 67866356877, 67912466980, 67957972429, 68002873248, 68047169459, 68090861084, 68133948143,
  68176430655, 68218308637, 68259582106, 68300251076, 68340315560, 68379775569, 68418631113, 68456882200, 68494528836, 68531571024,
  68568008766, 68603842061, 68639070906, 68673695296, 68707715222, 68741130675, 68773941640, 68806148102, 68837750041, 68868747434,
  68899140256, 68928928478, 68958112066, 68986690985, 69014665193, 69042034646, 69068799295, 69094959087, 69120513963, 69145463861,
  69169808713, 69193548445, 69216682978, 69239212227, 69261136101, 69282454502, 69303167325, 69323274458, 69342775782, 69361671168,
  69379960479, 69397643569, 69414720300, 69431190544, 69447054184, 69462311114, 69476961238, 69491004467, 69504440721, 69517269927,
  69529492021, 69541106946, 69552114653, 69562515100, 69572308252, 69581494081, 69590072567, 69598043695, 69605407459, 69612163857,
  69618312894, 69623854582, 69628788939, 69633115987, 69636835755, 69639948278, 69642453595, 69644351753, 69645642804, 69646326804,
  69646403814, 69645873899, 69644737130, 69642993582, 69640643333, 69637686467, 69634123070, 69629953233, 69625177051, 69619794621,
  69613806046, 69607211430, 69600010881, 69592204510, 69583792433, 69574774766, 69565151629, 69554923143, 69544089436, 69532650635,
  69520606869, 69507958269, 69494704968, 69480847100, 69466384802, 69451318212, 69435647469, 69419372714, 69402494088, 69385011734,
  69366925795, 69348236415, 69328943738, 69309047910, 69288549075, 69267447379, 69245742968, 69223435987, 69200526580, 69177014892,
  69152901067, 69128185249, 69102867580, 69076948201, 69050427253, 69023304875, 68995581205, 68967256380, 68938330534, 68908803799,
  68878676307, 68847948187, 68816619568, 68784690583, 68752161361, 68719032029, 68685302711, 68650973527, 68616044593, 68580516021,
  68544387921, 68507660399, 68470333559, 68432407499, 68393882313, 68354758090, 68315034913, 68274712860, 68233792005, 68192272416,
  68150154154, 68107437275, 68064121829, 68020207860, 67975695405, 67930584495, 67884875154, 67838567401, 67791661248, 67744156698,
  67696053748, 67647352385, 67598052590, 67548154333, 67497657578, 67446562278, 67394868378, 67342575812, 67289684505, 67236194373,
  67182105320, 67127417240, 67072130017, 67016243524, 66959757621, 66902672157, 66844986968, 66786701878, 66727816698, 66668331224,
  66608245241, 66547558517, 66486270807, 66424381851, 66361891372, 66298799078, 66235104661, 66170807794, 66105908133, 66040405317,
  65974298964, 65907588673, 65840274023, 65772354572, 65703829857, 65634699391, 65564962665, 65494619143, 65423668265, 65352109445,
  65279942067, 65207165487, 65133779031, 65059781992, 64985173631, 64909953172, 64834119804, 64757672674, 64680610890, 64602933514,
  64524639561, 64445727997, 64366197733, 64286047623, 64205276456, 64123882953, 64041865759, 63959223434, 63875954444, 63792057146,
  63707529764, 63622373724, 63536590432, 63450181639, 63363149245, 63275494584, 63187218971, 63098323677, 63008809981, 62918679143,
  62827932404, 62736570988, 62644596073, 62552008846, 62458810474, 62365002106, 62270584873, 62175559861, 62079928110, 61983690695,
  61886848727, 61789403189, 61691355019, 61592705245, 61493454850, 61393604825, 61293156284, 61192110122, 61090467189, 60988228344,
  60885394483, 60781966427, 60677944977, 60573330915, 60468125003, 60362327985, 60255940615, 60148963628, 60041397708, 59933243520,
  59824501740, 59715173025, 59605258075, 59494757505, 59383671817, 59272001556, 59159747246, 59046909943, 58933489670, 58819486922,
  58704902175, 58589735883, 58473988480, 58357660377, 58240751966, 58123263617, 58005195644, 57886548373, 57767322110, 57647517138,
  57527133719, 57406172092, 57284632437, 57162514948, 57039819796, 56916547131, 56792697077, 56668269698, 56543265072, 56417683254,
  56291524274, 56164788139, 56037474829, 55909584301, 55781116487, 55652071252, 55522448476, 55392248013, 55261469692, 55130113314,
  54998178654, 54865665974, 54732575940, 54598908144, 54464662239, 54329837760, 54194434212, 54058451161, 53921888051, 53784744296,
  53647019837, 53508714020, 53369826159, 53230355535, 53090301394, 52949662949, 52808439379, 52666629926, 52524233697, 52381249761,
  52237677149, 52093514960, 51948762148, 51803417626, 51657480378, 51510949233, 51363823319, 51216101491, 51067782447, 50918864837,
  50769347265, 50619228289, 50468506539, 50317180471, 50165248491, 50012708951, 49859560149, 49705800460, 49551428068, 49396441097,
  49240837611, 49084615814, 48927773748, 48770309081, 48612219735, 48453503487, 48294157909, 48134180740, 47973569377, 47812321442,
  47650434131, 47487904784, 47324730584, 47160908611, 46996435866, 46831309225, 46665525433, 46499081143, 46331972888, 46164197077,
  45995750000, 45826627779, 45656826534, 45486342083, 45315170081, 45143306010, 44970745168, 44797482656, 44623513369, 44448831975,
  44273432906, 44097310337, 43920458230, 43742870161, 43564539380, 43385458779, 43205620859, 43025017690, 42843640866, 42661481450,
  42478529932, 42294776086, 42110208913, 41924816520, 41738585964, 41551503059, 41363552093, 41174715474, 40984973197, 40794301189,
  40603241380, 40411792030, 40220012978, 40027931470, 39835453084, 39642576018, 39449294184, 39255610006, 39061521625, 38867027160,
  38672124712, 38476807973, 38281079393, 38084937013, 37888378850, 37691402903, 37494002627, 37296171392, 37097916240, 36899244298,
  36700134955, 36500581352, 36300600036, 36100184116, 35899336130, 35698077769, 35496373257, 35294215450, 35091606840, 34888554854,
  34685047287, 34481081709, 34276655652, 34071766638, 33866412147, 33660594733, 33454311848, 33247555738, 33040323747, 32832618463,
  32624437197, 32415787870, 32206657099, 31997025898, 31786902205, 31576283137, 31365259386, 31153656649, 30941555210, 30728952053,
  30515844123, 30302228321, 30088101506, 29873460493, 29658302053, 29442617007, 29226407940, 29009671480, 28792404206, 28574602647,
  28356263281, 28137376341, 27917944396, 27697963762, 27477430708, 27256341423, 27034685580, 26812465735, 26589677920, 26366318074,
  26142382085, 25917865774, 25692764892, 25467075119, 25240785136, 25013897411, 24786407401, 24558310482, 24329601949, 24100277015,
  23870418581, 23640095020, 23409124987, 23177518090, 22945254043, 22712327340, 22478747762, 22244494215, 22009560899, 21774036924,
  21537821091, 21300907212, 21063289004, 20824960022, 20585913703, 20346143361, 20105659287, 19864437310, 19622470299, 19379750930,
  19136289749, 18892061067, 18647057084, 18401288499, 18154728363, 17907425860, 17659334120, 17410424876, 17160689111, 16910117536,
  16658700643, 16406449529, 16153333270, 15899341571, 15644463877, 15388689293, 15132029116, 14874449317, 14615938023, 14356483028,
  14096106057, 13834777941, 13572433279, 13309112599, 13044789408, 12779426569, 12513049919, 12245599274, 11977110032, 11707507773,
  11436813669, 11164998901, 10892042614, 10617928867, 10342633352, 10066130556, 9788401543, 9509422638, 9229169299, 8947617754,
  8664735643, 8380518877, 8094912068, 7807883327, 7519399028, 7229423367, 6937918070, 6644843273, 6350155328, 6053808707,
  5755753959, 5455949511, 5154323359, 4850813547, 4545352867, 4237867593, 3928276799, 3616491784, 3302413661, 2985936479,
  2666928667, 2345248662, 2020733594, 1693192855, 1362402491, 1028088694, 689916103, 347457090, 0]

private def c171_out : List Nat :=
[0, 286531783, 572467752, 857807894, 1142552196, 1426700646, 1710253231, 1993209938, 2275570754, 2557335666,
  2838504662, 3119077730, 3399054857, 3678436030, 3957221236, 4235410464, 4513003700, 4790000933, 5066402149, 5342207337,
  5617416484, 5892029578, 6166046607, 6439467558, 6712292420, 6984521180, 7256153826, 7527190346, 7797630728, 8067474960,
  8336723030, 8605374927, 8873430638, 9140890152, 9407753457, 9674020541, 9939691393, 10204766001, 10469244354, 10733126440,
  10996412247, 11259101765, 11521194982, 11782691886, 12043592467, 12303896713, 12563604613, 12822716157, 13081231333, 13339150130,
  13596472538, 13853198545, 14109328141, 14364861316, 14619798058, 14874138357, 15127882203, 15381029585, 15633580493, 15885534917,
  16136892846, 16387654270, 16637819179, 16887387563, 17136359412, 17384734716, 17632513465, 17879695650, 18126281260, 18372270287,
  18617662720, 18862458550, 19106657768, 19350260364, 19593266329, 19835675653, 20077488328, 20318704344, 20559323692, 20799346363,
  21038772349, 21277601640, 21515834228, 21753470103, 21990509257, 22226951682, 22462797369, 22698046309, 22932698494, 23166753915,
  23400212564, 23633074433, 23865339513, 24097007796, 24328079274, 24558553938, 24788431781, 25017712794, 25246396969, 25474484298,
  25701974773, 25928868386, 26155165129, 26380864995, 26605967975, 26830474061, 27054383245, 27277695519, 27500410875, 27722529305,
  27944050802, 28164975357, 28385302962, 28605033609, 28824167290, 29042703996, 29260643720, 29477986453, 29694732187, 29910880914,
  30126432625, 30341387312, 30555744967, 30769505581, 30982669146, 31195235653, 31407205093, 31618577458, 31829352740, 32039530929,
  32249112017, 32458095995, 32666482854, 32874272586, 33081465181, 33288060631, 33494058927, 33699460059, 33904264019, 34108470798,
  34312080387, 34515092777, 34717507959, 34919325924, 35120546662, 35321170165, 35521196424, 35720625430, 35919457174, 36117691647,
  36315328839, 36512368742, 36708811347, 36904656646, 37099904629, 37294555287, 37488608612, 37682064595, 37874923227, 38067184500,
  38258848405, 38449914934, 38640384078, 38830255828, 39019530177, 39208207116, 39396286637, 39583768732, 39770653393, 39956940612,
  40142630382, 40327722694, 40512217541, 40696114916, 40879414811, 41062117219, 41244222133, 41425729546, 41606639451, 41786951841,
  41966666709, 42145784049, 42324303855, 42502226121, 42679550840, 42856278006, 43032407614, 43207939658, 43382874133, 43557211033,
  43730950353, 43904092088, 44076636233, 44248582784, 44419931736, 44590683085, 44760836826, 44930392956, 45099351471, 45267712367,
  45435475641, 45602641289, 45769209309, 45935179697, 46100552451, 46265327568, 46429505046, 46593084882, 46756067075, 46918451622,
  47080238523, 47241427775, 47402019377, 47562013329, 47721409629, 47880208276, 48038409270, 48196012610, 48353018297, 48509426329,
  48665236708, 48820449433, 48975064504, 49129081923, 49282501689, 49435323804, 49587548268, 49739175083, 49890204250, 50040635770,
  50190469644, 50339705874, 50488344462, 50636385409, 50783828718, 50930674390, 51076922427, 51222572831, 51367625604, 51512080749,
  51655938267, 51799198161, 51941860433, 52083925085, 52225392120, 52366261540, 52506533347, 52646207543, 52785284130, 52923763110,
  53061644485, 53198928257, 53335614428, 53471703000, 53607193974, 53742087351, 53876383132, 54010081319, 54143181912, 54275684912,
  54407590319, 54538898133, 54669608353, 54799720979, 54929236010, 55058153445, 55186473282, 55314195519, 55441320153, 55567847181,
  55693776600, 55819108405, 55943842592, 56067979155, 56191518088, 56314459385, 56436803038, 56558549039, 56679697378, 56800248046,
  56920201033, 57039556327, 57158313916, 57276473788, 57394035930, 57511000328, 57627366969, 57743135839, 57858306923, 57972880207,
  58086855676, 58200233316, 58313013111, 58425195046, 58536779106, 58647765275, 58758153539, 58867943882, 58977136290, 59085730747,
  59193727239, 59301125751, 59407926270, 59514128781, 59619733270, 59724739724, 59829148130, 59932958476, 60036170749, 60138784938,
  60240801031, 60342219017, 60443038886, 60543260628, 60642884233, 60741909693, 60840336999, 60938166144, 61035397121, 61132029923,
  61228064544, 61323500980, 61418339225, 61512579276, 61606221129, 61699264782, 61791710234, 61883557483, 61974806528, 62065457370,
  62155510010, 62244964450, 62333820692, 62422078740, 62509738597, 62596800268, 62683263758, 62769129074, 62854396223, 62939065212,
  63023136049, 63106608744, 63189483307, 63271759748, 63353438078, 63434518310, 63515000456, 63594884530, 63674170546, 63752858518,
  63830948462, 63908440395, 63985334333, 64061630293, 64137328294, 64212428355, 64286930494, 64360834732, 64434141089, 64506849587,
  64578960247, 64650473091, 64721388142, 64791705423, 64861424958, 64930546771, 64999070887, 65066997332, 65134326130, 65201057308,
  65267190893, 65332726911, 65397665389, 65462006354, 65525749834, 65588895857, 65651444451, 65713395644, 65774749464, 65835505939,
  65895665098, 65955226970, 66014191583, 66072558965, 66130329144, 66187502149, 66244078008, 66300056748, 66355438397, 66410222981,
  66464410528, 66518001064, 66570994615, 66623391207, 66675190864, 66726393611, 66776999472, 66827008469, 66876420625, 66925235961,
  66973454497, 67021076254, 67068101249, 67114529500, 67160361024, 67205595836, 67250233950, 67294275378, 67337720131, 67380568220,
  67422819652, 67464474434, 67505532570, 67545994064, 67585858917, 67625127128, 67663798694, 67701873610, 67739351868, 67776233459,
  67812518371, 67848206589, 67883298095, 67917792870, 67951690890, 67984992129, 68017696558, 68049804144, 68081314851, 68112228639,
  68142545465, 68172265282, 68201388038, 68229913677, 68257842139, 68285173360, 68311907270, 68338043793, 68363582850, 68388524355,
  68412868216, 68436614336, 68459762610, 68482312927, 68504265169, 68525619209, 68546374913, 68566532137, 68586090729, 68605050546,
  68623411452, 68641173321, 68658336038, 68674899499, 68690863608, 68706228278, 68720993428, 68735158986, 68748724887, 68761691073,
  68774057494, 68785824107, 68796990876, 68807557770, 68817524767, 68826891850, 68835659009, 68843826239, 68851393542, 68858360926,
  68864728405, 68870495996, 68875663724, 68880231619, 68884199716, 68887568055, 68890336683, 68892505649, 68894075009, 68895044822,
  68895415151, 68895186065, 68894357635, 68892929937, 68890903050, 68888277057, 68885052045, 68881228104, 68876805327, 68871783810,
  68866163653, 68859944958, 68853127830, 68845712378, 68837698711, 68829086941, 68819877186, 68810069563, 68799664190, 68788661189,
  68777060681, 68764862791, 68752067645, 68738675369, 68724686092, 68710099943, 68694917052, 68679137550, 68662761569, 68645789241,
  68628220698, 68610056074, 68591295502, 68571939115, 68551987046, 68531439428, 68510296393, 68488558073, 68466224599, 68443296102,
  68419772712, 68395654557, 68370941764, 68345634460, 68319732769, 68293236814, 68266146716, 68238462595, 68210184568, 68181312751,
  68151847259, 68121788211, 68091135724, 68059889910, 68028050878, 67995618735, 67962593583, 67928975520, 67894764641, 67859961040,
  67824564805, 67788576021, 67751994767, 67714821118, 67677055143, 67638696907, 67599746468, 67560203880, 67520069191, 67479342442,
  67438023669, 67396112902, 67353610164, 67310515472, 67266828835, 67222550258, 67177679738, 67132217266, 67086162824, 67039516386,
  66992277917, 66944447375, 66896024710, 66847009861, 66797402758, 66747203322, 66696411465, 66645027089, 66593050085, 66540480333,
  66487317704, 66433562057, 66379213240, 66324271088, 66268735425, 66212606061, 66155882794, 66098565409, 66040653677, 65982147354,
  65923046183, 65863349891, 65803058189, 65742170774, 65680687325, 65618607504, 65555930955, 65492657306, 65428786164, 65364317117,
  65299249733, 65233583560, 65167318124, 65100452928, 65032987452, 64964921152, 64896253458, 64826983774, 64757111476, 64686635911,
  64615556396, 64543872217, 64471582627, 64398686843, 64325184046, 64251073377, 64176353937, 64101024783, 64025084925, 63948533324,
  63871368887, 63793590463, 63715196839, 63636186734, 63556558791, 63476311571, 63395443539, 63313953054, 63231838343, 63149100800,
  63065741799, 62981762696, 62897165189, 62811951127, 62726121793, 62639678455, 62552622336, 62464954666, 62376676658, 62287789507,
  62198294389, 62108192436, 62017484789, 61926172570, 61834256884, 61741738816, 61648619407, 61554899653, 61460580587, 61365663276,
  61270148660, 61174037634, 61077331185, 60980030253, 60882135789, 60783648863, 60684570331, 60584901001, 60484641693, 60383793264,
  60282356494, 60180332146, 60077720963, 59974523670, 59870740972, 59766373585, 59661422206, 59555887483, 59449770045, 59343070531,
  59235789562, 59127927802, 59019485831, 58910464115, 58800863165, 58690683471, 58579926051, 58468590898, 58356678474, 58244189221,
  58131123560, 58017481892, 57903264597, 57788472034, 57673104542, 57557162403, 57440645913, 57323555347, 57205890958, 57087652977,
  56968841613, 56849457017, 56729499354, 56608968767, 56487865376, 56366189278, 56243940508, 56121119118, 55997725134, 55873758560,
  55749219375, 55624107534, 55498422967, 55372165580, 55245335212, 55117931719, 54989954930, 54861404649, 54732280653, 54602582692,
  54472311002, 54341466219, 54210047914, 54078055716, 53945489139, 53812347666, 53678630841, 53544338087, 53409468798, 53274022890,
  53137999690, 53001398491, 52864218555, 52726459110, 52588119349, 52449198432, 52309695584, 52169609893, 52028940410, 51887686150,
  51745846194, 51603419479, 51460404902, 51316801430, 51172607878, 51027823355, 50882446702, 50736476601, 50589911688, 50442750555,
  50294991744, 50146633873, 49997675385, 49848114673, 49697950078, 49547179886, 49395802460, 49243815973, 49091218539, 48938008213,
  48784183187, 48629741493, 48474680793, 48318998999, 48162693881, 48005763004, 47848204099, 47690014557, 47531191993, 47371733600,
  47211636712, 47050898508, 46889516064, 46727486378, 46564806324, 46401472645, 46237481993, 46072830901, 45907515778, 45741532915,
  45574878436, 45407548464, 45239538820, 45070845163, 44901462982, 44731387581, 44560614069, 44389137351, 44216952105, 44044052774,
  43870433546, 43696088398, 43521010922, 43345194385, 43168631701, 42991315393, 42813237556, 42634389811, 42454763250, 42274348399,
  42093135068, 41911112300, 41728268249, 41544590024, 41360063500, 41174673032, 40988401107, 40801227813, 40613129192, 40424644502,
  40235772011, 40046509979, 39856918245, 39667024054, 39476732986, 39286043238, 39094948721, 38903451861, 38711550798, 38519243651,
  38326528520, 38133399098, 37939857836, 37745902774, 37551531929, 37356743300, 37161530342, 36965886424, 36769818590, 36573333966,
  36376411940, 36179045654, 35981251656, 35783023053, 35584362385, 35385291342, 35185774148, 34985803659, 34785382366, 34584517698,
  34383197449, 34181419189, 33979180449, 33776478752, 33573311579, 33369681483, 33165585916, 32961017124, 32755972451, 32550454485,
  32344460537, 32137998528, 31931055075, 31723611191, 31515674816, 31307243066, 31098406633, 30888991214, 30679077092, 30468661253,
  30257740640, 30046312156, 29834372659, 29621918964, 29408947841, 29195450113, 28981428363, 28766879220, 28551799263, 28336185022,
  28120032973, 27903333351, 27686088724, 27468295407, 27249949671, 27031047704, 26811579179, 26591546652, 26370946154, 26149773626,
  25928024955, 25705695961, 25482782397, 25259279942, 25035177276, 24810476868, 24585174175, 24359264573, 24132743357, 23905605741,
  23677934625, 23449798382, 23221015667, 22991596087, 22761519358, 22530779973, 22299387713, 22067321484, 21834575486, 21601238829,
  21367210314, 21132483753, 20897052863, 20660911199, 20424052198, 20186469174, 19948172418, 19709137758, 19469358065, 19228826014,
  18987552151, 18745510786, 18502694120, 18259112852, 18014740034, 17769624848, 17523720425, 17276998498, 17029450051, 16781065794,
  16531836219, 16281772423, 16030843481, 15779039099, 15526348723, 15272761457, 15018288598, 14762896116, 14506572139, 14249304462,
  13991114809, 13731974011, 13471816667, 13210683305, 12948547431, 12685371910, 12421182577, 12155919249, 11889617325, 11622202383,
  11353695597, 11084068146, 10813299177, 10541372748, 10268264551, 9993949073, 9718407378, 9441615791, 9163549769, 8884185542,
  8603490749, 8321461301, 8038041810, 7753200386, 7466903405, 7179115061, 6889797082, 6598909603, 6306408976, 6012249673,
  5716382242, 5418765111, 5119326277, 4818003782, 4514730419, 4209432462, 3902028985, 3592431287, 3280540482, 2966250618,
  2649430123, 2329937436, 2007609686, 1682256265, 1353653219, 1021526740, 685541467, 345269772, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 958 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 828 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117787707 118700790 1000000 tailC_130_1024 828 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 753539217308 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    753539217308 * 913083 ^ 300 ≤ 2 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 958, (runPrimalTours 958 130 1024 300 (gsInitList180 958)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 958) (b := 130) (epsP := 1024) (s_sub_b := 828) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117787707) (bp := 118700790) (p := 913083) (q := 1000000)
    (D := 1000000000) (A := 753539217308) (B := 2) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 958 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 789) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 958 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 788) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 958 170 44000 2 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 788) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 958 170 44000 16 c169_out = c170_out := by
  have ha0 : runPrimalTours 958 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 958 170 44000 16 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 958 170 44000 t c169_out) (show (16 : Nat) = 14 + 2 from rfl)).trans
      ((runPrimalTours_add 958 170 44000 14 2 c169_out).trans
        ((congrArg (runPrimalTours 958 170 44000 2) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 958 171 44000 8 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 787) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 958 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 958 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 285194383 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 958 W14_D_FIN W14_EPS_172 (runCone 958 w14OuterCone c171_out) = 285194383 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 285194383 D24 (49122439 * 49122439) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 958 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 958 958 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 958 958 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 958, (gsSchedUQ24_180 958 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 958 w14OuterStages = (runPrimalTours 958 171 W14_EPS_172 8 (runPrimalTours 958 170 W14_EPS_172 16 (runPrimalTours 958 169 W14_EPS_172 3 (runPrimalTours 958 130 W14_EPS_PRE 300 (gsInitList180 958))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 958 w14OuterStages = (runPrimalTours 958 171 44000 8 (runPrimalTours 958 170 44000 16 (runPrimalTours 958 169 44000 3 (runPrimalTours 958 130 1024 300 (gsInitList180 958))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 958, (runPrimalTours 958 169 44000 3 (runPrimalTours 958 130 1024 300 (gsInitList180 958))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 958, (runPrimalTours 958 170 44000 16 (runPrimalTours 958 169 44000 3 (runPrimalTours 958 130 1024 300 (gsInitList180 958)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 16 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 8 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 958 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 958) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 958) (le_refl 958)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 958) (le_refl 958)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 285194383 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 958 W14_D_FIN W14_EPS_172
            (runCone 958 w14OuterCone (gsSchedUQ24_180 958 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 958 W14_D_FIN W14_EPS_172 (runCone 958 w14OuterCone c171_out) := hmono_n
      _ = 285194383 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((285194383 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((49122439 * 49122439 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
