import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 933` Hermite Multiplier (`gamma = 39182150 / 10000 = 3918.215000`)

Certifies the complete Wave-16 outer schedule (`130x250 -> 169x3 -> 170x16 -> 171x5 -> 172x2` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `277608925` (`gamma_exact = 3918.211899 <= 3918.215000`).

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
def W14_GAMMA_NUM : Nat := 39182150
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 250 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 16 W14_EPS_172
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
[0, 2354127616, 4703203456, 7047227520, 9386199808, 11720120320, 14048989056, 16372806016, 18691571200, 21005284608,
  23313946240, 25617556096, 27916114176, 30209620480, 32498075008, 34781477760, 37059828736, 39333127936, 41601375360, 43864571008,
  46122714880, 48375806976, 50623847296, 52866835840, 55104772608, 57337657600, 59565490816, 61788272256, 64006001920, 66218679808,
  68426305920, 70628880256, 72826402816, 75018873600, 77206292608, 79388659840, 81565975296, 83738238976, 85905450880, 88067611008,
  90224719360, 92376775936, 94523780736, 96665733760, 98802635008, 100934484480, 103061282176, 105183028096, 107299722240, 109411364608,
  111517955200, 113619494016, 115715981056, 117807416320, 119893799808, 121975131520, 124051411456, 126122639616, 128188816000, 130249940608,
  132306013440, 134357034496, 136403003776, 138443921280, 140479787008, 142510600960, 144536363136, 146557073536, 148572732160, 150583339008,
  152588894080, 154589397376, 156584848896, 158575248640, 160560596608, 162540892800, 164516137216, 166486329856, 168451470720, 170411559808,
  172366597120, 174316582656, 176261516416, 178201398400, 180136228608, 182066007040, 183990733696, 185910408576, 187825031680, 189734603008,
  191639122560, 193538590336, 195433006336, 197322370560, 199206683008, 201085943680, 202960152576, 204829309696, 206693415040, 208552468608,
  210406470400, 212255420416, 214099318656, 215938165120, 217771959808, 219600702720, 221424393856, 223243033216, 225056620800, 226865156608,
  228668640640, 230467072896, 232260453376, 234048782080, 235832059008, 237610284160, 239383457536, 241151579136, 242914648960, 244672667008,
  246425633280, 248173547776, 249916410496, 251654221440, 253386980608, 255114688000, 256837343616, 258554947456, 260267499520, 261974999808,
  263677448320, 265374845056, 267067190016, 268754483200, 270436724608, 272113914240, 273786052096, 275453138176, 277115172480, 278772155008,
  280424085760, 282070964736, 283712791936, 285349567360, 286981291008, 288607962880, 290229582976, 291846151296, 293457667840, 295064132608,
  296665545600, 298261906816, 299853216256, 301439473920, 303020679808, 304596833920, 306167936256, 307733986816, 309294985600, 310850932608,
  312401827840, 313947671296, 315488462976, 317024202880, 318554891008, 320080527360, 321601111936, 323116644736, 324627125760, 326132555008,
  327632932480, 329128258176, 330618532096, 332103754240, 333583924608, 335059043200, 336529110016, 337994125056, 339454088320, 340908999808,
  342358859520, 343803667456, 345243423616, 346678128000, 348107780608, 349532381440, 350951930496, 352366427776, 353775873280, 355180267008,
  356579608960, 357973899136, 359363137536, 360747324160, 362126459008, 363500542080, 364869573376, 366233552896, 367592480640, 368946356608,
  370295180800, 371638953216, 372977673856, 374311342720, 375639959808, 376963525120, 378282038656, 379595500416, 380903910400, 382207268608,
  383505575040, 384798829696, 386087032576, 387370183680, 388648283008, 389921330560, 391189326336, 392452270336, 393710162560, 394963003008,
  396210791680, 397453528576, 398691213696, 399923847040, 401151428608, 402373958400, 403591436416, 404803862656, 406011237120, 407213559808,
  408410830720, 409603049856, 410790217216, 411972332800, 413149396608, 414321408640, 415488368896, 416650277376, 417807134080, 418958939008,
  420105692160, 421247393536, 422384043136, 423515640960, 424642187008, 425763681280, 426880123776, 427991514496, 429097853440, 430199140608,
  431295376000, 432386559616, 433472691456, 434553771520, 435629799808, 436700776320, 437766701056, 438827574016, 439883395200, 440934164608,
  441979882240, 443020548096, 444056162176, 445086724480, 446112235008, 447132693760, 448148100736, 449158455936, 450163759360, 451164011008,
  452159210880, 453149358976, 454134455296, 455114499840, 456089492608, 457059433600, 458024322816, 458984160256, 459938945920, 460888679808,
  461833361920, 462772992256, 463707570816, 464637097600, 465561572608, 466480995840, 467395367296, 468304686976, 469208954880, 470108171008,
  471002335360, 471891447936, 472775508736, 473654517760, 474528475008, 475397380480, 476261234176, 477120036096, 477973786240, 478822484608,
  479666131200, 480504726016, 481338269056, 482166760320, 482990199808, 483808587520, 484621923456, 485430207616, 486233440000, 487031620608,
  487824749440, 488612826496, 489395851776, 490173825280, 490946747008, 491714616960, 492477435136, 493235201536, 493987916160, 494735579008,
  495478190080, 496215749376, 496948256896, 497675712640, 498398116608, 499115468800, 499827769216, 500535017856, 501237214720, 501934359808,
  502626453120, 503313494656, 503995484416, 504672422400, 505344308608, 506011143040, 506672925696, 507329656576, 507981335680, 508627963008,
  509269538560, 509906062336, 510537534336, 511163954560, 511785323008, 512401639680, 513012904576, 513619117696, 514220279040, 514816388608,
  515407446400, 515993452416, 516574406656, 517150309120, 517721159808, 518286958720, 518847705856, 519403401216, 519954044800, 520499636608,
  521040176640, 521575664896, 522106101376, 522631486080, 523151819008, 523667100160, 524177329536, 524682507136, 525182632960, 525677707008,
  526167729280, 526652699776, 527132618496, 527607485440, 528077300608, 528542064000, 529001775616, 529456435456, 529906043520, 530350599808,
  530790104320, 531224557056, 531653958016, 532078307200, 532497604608, 532911850240, 533321044096, 533725186176, 534124276480, 534518315008,
  534907301760, 535291236736, 535670119936, 536043951360, 536412731008, 536776458880, 537135134976, 537488759296, 537837331840, 538180852608,
  538519321600, 538852738816, 539181104256, 539504417920, 539822679808, 540135889920, 540444048256, 540747154816, 541045209600, 541338212608,
  541626163840, 541909063296, 542186910976, 542459706880, 542727451008, 542990143360, 543247783936, 543500372736, 543747909760, 543990395008,
  544227828480, 544460210176, 544687540096, 544909818240, 545127044608, 545339219200, 545546342016, 545748413056, 545945432320, 546137399808,
  546324315520, 546506179456, 546682991616, 546854752000, 547021460608, 547183117440, 547339722496, 547491275776, 547637777280, 547779227008,
  547915624960, 548046971136, 548173265536, 548294508160, 548410699008, 548521838080, 548627925376, 548728960896, 548824944640, 548915876608,
  549001756800, 549082585216, 549158361856, 549229086720, 549294759808, 549355381120, 549410950656, 549461468416, 549506934400, 549547348608,
  549582711040, 549613021696, 549638280576, 549658487680, 549673643008, 549683746560, 549688798336, 549688798336, 549683746560, 549673643008,
  549658487680, 549638280576, 549613021696, 549582711040, 549547348608, 549506934400, 549461468416, 549410950656, 549355381120, 549294759808,
  549229086720, 549158361856, 549082585216, 549001756800, 548915876608, 548824944640, 548728960896, 548627925376, 548521838080, 548410699008,
  548294508160, 548173265536, 548046971136, 547915624960, 547779227008, 547637777280, 547491275776, 547339722496, 547183117440, 547021460608,
  546854752000, 546682991616, 546506179456, 546324315520, 546137399808, 545945432320, 545748413056, 545546342016, 545339219200, 545127044608,
  544909818240, 544687540096, 544460210176, 544227828480, 543990395008, 543747909760, 543500372736, 543247783936, 542990143360, 542727451008,
  542459706880, 542186910976, 541909063296, 541626163840, 541338212608, 541045209600, 540747154816, 540444048256, 540135889920, 539822679808,
  539504417920, 539181104256, 538852738816, 538519321600, 538180852608, 537837331840, 537488759296, 537135134976, 536776458880, 536412731008,
  536043951360, 535670119936, 535291236736, 534907301760, 534518315008, 534124276480, 533725186176, 533321044096, 532911850240, 532497604608,
  532078307200, 531653958016, 531224557056, 530790104320, 530350599808, 529906043520, 529456435456, 529001775616, 528542064000, 528077300608,
  527607485440, 527132618496, 526652699776, 526167729280, 525677707008, 525182632960, 524682507136, 524177329536, 523667100160, 523151819008,
  522631486080, 522106101376, 521575664896, 521040176640, 520499636608, 519954044800, 519403401216, 518847705856, 518286958720, 517721159808,
  517150309120, 516574406656, 515993452416, 515407446400, 514816388608, 514220279040, 513619117696, 513012904576, 512401639680, 511785323008,
  511163954560, 510537534336, 509906062336, 509269538560, 508627963008, 507981335680, 507329656576, 506672925696, 506011143040, 505344308608,
  504672422400, 503995484416, 503313494656, 502626453120, 501934359808, 501237214720, 500535017856, 499827769216, 499115468800, 498398116608,
  497675712640, 496948256896, 496215749376, 495478190080, 494735579008, 493987916160, 493235201536, 492477435136, 491714616960, 490946747008,
  490173825280, 489395851776, 488612826496, 487824749440, 487031620608, 486233440000, 485430207616, 484621923456, 483808587520, 482990199808,
  482166760320, 481338269056, 480504726016, 479666131200, 478822484608, 477973786240, 477120036096, 476261234176, 475397380480, 474528475008,
  473654517760, 472775508736, 471891447936, 471002335360, 470108171008, 469208954880, 468304686976, 467395367296, 466480995840, 465561572608,
  464637097600, 463707570816, 462772992256, 461833361920, 460888679808, 459938945920, 458984160256, 458024322816, 457059433600, 456089492608,
  455114499840, 454134455296, 453149358976, 452159210880, 451164011008, 450163759360, 449158455936, 448148100736, 447132693760, 446112235008,
  445086724480, 444056162176, 443020548096, 441979882240, 440934164608, 439883395200, 438827574016, 437766701056, 436700776320, 435629799808,
  434553771520, 433472691456, 432386559616, 431295376000, 430199140608, 429097853440, 427991514496, 426880123776, 425763681280, 424642187008,
  423515640960, 422384043136, 421247393536, 420105692160, 418958939008, 417807134080, 416650277376, 415488368896, 414321408640, 413149396608,
  411972332800, 410790217216, 409603049856, 408410830720, 407213559808, 406011237120, 404803862656, 403591436416, 402373958400, 401151428608,
  399923847040, 398691213696, 397453528576, 396210791680, 394963003008, 393710162560, 392452270336, 391189326336, 389921330560, 388648283008,
  387370183680, 386087032576, 384798829696, 383505575040, 382207268608, 380903910400, 379595500416, 378282038656, 376963525120, 375639959808,
  374311342720, 372977673856, 371638953216, 370295180800, 368946356608, 367592480640, 366233552896, 364869573376, 363500542080, 362126459008,
  360747324160, 359363137536, 357973899136, 356579608960, 355180267008, 353775873280, 352366427776, 350951930496, 349532381440, 348107780608,
  346678128000, 345243423616, 343803667456, 342358859520, 340908999808, 339454088320, 337994125056, 336529110016, 335059043200, 333583924608,
  332103754240, 330618532096, 329128258176, 327632932480, 326132555008, 324627125760, 323116644736, 321601111936, 320080527360, 318554891008,
  317024202880, 315488462976, 313947671296, 312401827840, 310850932608, 309294985600, 307733986816, 306167936256, 304596833920, 303020679808,
  301439473920, 299853216256, 298261906816, 296665545600, 295064132608, 293457667840, 291846151296, 290229582976, 288607962880, 286981291008,
  285349567360, 283712791936, 282070964736, 280424085760, 278772155008, 277115172480, 275453138176, 273786052096, 272113914240, 270436724608,
  268754483200, 267067190016, 265374845056, 263677448320, 261974999808, 260267499520, 258554947456, 256837343616, 255114688000, 253386980608,
  251654221440, 249916410496, 248173547776, 246425633280, 244672667008, 242914648960, 241151579136, 239383457536, 237610284160, 235832059008,
  234048782080, 232260453376, 230467072896, 228668640640, 226865156608, 225056620800, 223243033216, 221424393856, 219600702720, 217771959808,
  215938165120, 214099318656, 212255420416, 210406470400, 208552468608, 206693415040, 204829309696, 202960152576, 201085943680, 199206683008,
  197322370560, 195433006336, 193538590336, 191639122560, 189734603008, 187825031680, 185910408576, 183990733696, 182066007040, 180136228608,
  178201398400, 176261516416, 174316582656, 172366597120, 170411559808, 168451470720, 166486329856, 164516137216, 162540892800, 160560596608,
  158575248640, 156584848896, 154589397376, 152588894080, 150583339008, 148572732160, 146557073536, 144536363136, 142510600960, 140479787008,
  138443921280, 136403003776, 134357034496, 132306013440, 130249940608, 128188816000, 126122639616, 124051411456, 121975131520, 119893799808,
  117807416320, 115715981056, 113619494016, 111517955200, 109411364608, 107299722240, 105183028096, 103061282176, 100934484480, 98802635008,
  96665733760, 94523780736, 92376775936, 90224719360, 88067611008, 85905450880, 83738238976, 81565975296, 79388659840, 77206292608,
  75018873600, 72826402816, 70628880256, 68426305920, 66218679808, 64006001920, 61788272256, 59565490816, 57337657600, 55104772608,
  52866835840, 50623847296, 48375806976, 46122714880, 43864571008, 41601375360, 39333127936, 37059828736, 34781477760, 32498075008,
  30209620480, 27916114176, 25617556096, 23313946240, 21005284608, 18691571200, 16372806016, 14048989056, 11720120320, 9386199808,
  7047227520, 4703203456, 2354127616, 0]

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
[0, 335900903, 671082300, 1005544192, 1339286579, 1672309461, 2004612837, 2336196708, 2667061073, 2997205933,
  3326631288, 3655337137, 3983323481, 4310590319, 4637137652, 4962965479, 5288073801, 5612462618, 5936131929, 6259081735,
  6581312035, 6902822830, 7223614119, 7543685903, 7863038181, 8181670954, 8499584221, 8816777983, 9133252239, 9449006990,
  9764042235, 10078357975, 10391954209, 10704830938, 11016988161, 11328425879, 11639144092, 11949142799, 12258422001, 12566981698,
  12874821889, 13181942575, 13488343756, 13794025432, 14098987603, 14403230269, 14706753430, 15009557086, 15311641237, 15613005883,
  15913651024, 16213576660, 16512782791, 16811269418, 17109036540, 17406084157, 17702412270, 17998020878, 18292909981, 18587079580,
  18880529674, 19173260264, 19465271350, 19756562931, 20047135008, 20336987581, 20626120650, 20914534214, 21202228274, 21489202830,
  21775457882, 22060993430, 22345809474, 22629906014, 22913283049, 23195940580, 23477878607, 23759097130, 24039596149, 24319375664,
  24598435675, 24876776182, 25154397185, 25431298684, 25707480678, 25982943168, 26257686154, 26531709636, 26805013613, 27077598086,
  27349463055, 27620608519, 27891034479, 28160740934, 28429727884, 28697995330, 28965543271, 29232371707, 29498480638, 29763870064,
  30028539985, 30292490401, 30555721311, 30818232716, 31080024615, 31341097009, 31601449897, 31861083279, 32119997156, 32378191527,
  32635666392, 32892421750, 33148457602, 33403773948, 33658370787, 33912248120, 34165405946, 34417844265, 34669563078, 34920562384,
  35170842183, 35420402475, 35669243260, 35917364537, 36164766307, 36411448570, 36657411326, 36902654574, 37147178315, 37390982548,
  37634067274, 37876432492, 38118078203, 38359004406, 38599211102, 38838698290, 39077465971, 39315514144, 39552842810, 39789451968,
  40025341619, 40260511763, 40494962400, 40728693530, 40961705153, 41193997269, 41425569879, 41656422982, 41886556579, 42115970670,
  42344665255, 42572640334, 42799895907, 43026431975, 43252248537, 43477345595, 43701723148, 43925381196, 44148319740, 44370538780,
  44592038316, 44812818349, 45032878878, 45252219904, 45470841428, 45688743449, 45905925968, 46122388985, 46338132501, 46553156515,
  46767461028, 46981046040, 47193911551, 47406057562, 47617484073, 47828191083, 48038178594, 48247446605, 48455995116, 48663824128,
  48870933640, 49077323653, 49282994167, 49487945182, 49692176698, 49895688715, 50098481233, 50300554251, 50501907770, 50702541790,
  50902456311, 51101651332, 51300126854, 51497882876, 51694919398, 51891236420, 52086833941, 52281711961, 52475870480, 52669309498,
  52862029014, 53054029028, 53245309540, 53435870549, 53625712055, 53814834057, 54003236555, 54190919549, 54377883038, 54564127021,
  54749651498, 54934456469, 55118541933, 55301907889, 55484554337, 55666481276, 55847688706, 56028176626, 56207945036, 56386993935,
  56565323322, 56742933197, 56919823559, 57095994408, 57271445744, 57446177566, 57620189873, 57793482665, 57966055941, 58137909701,
  58309043945, 58479458672, 58649153882, 58818129575, 58986385750, 59153922407, 59320739546, 59486837166, 59652215268, 59816873851,
  59980812915, 60144032460, 60306532486, 60468312994, 60629373983, 60789715454, 60949337406, 61108239840, 61266422757, 61423886156,
  61580630038, 61736654404, 61891959254, 62046544589, 62200410409, 62353556715, 62505983508, 62657690788, 62808678557, 62958946815,
  63108495563, 63257324803, 63405434535, 63552824761, 63699495482, 63845446699, 63990678413, 64135190625, 64278983337, 64422056551,
  64564410268, 64706044489, 64846959216, 64987154450, 65126630193, 65265386446, 65403423211, 65540740489, 65677338282, 65813216592,
  65948375420, 66082814767, 66216534635, 66349535026, 66481815940, 66613377379, 66744219345, 66874341838, 67003744859, 67132428409,
  67260392489, 67387637100, 67514162242, 67639967916, 67765054122, 67889420859, 68013068128, 68135995929, 68258204261, 68379693123,
  68500462514, 68620512434, 68739842882, 68858453856, 68976345355, 69093517377, 69209969921, 69325702984, 69440716565, 69555010661,
  69668585270, 69781440390, 69893576018, 70004992152, 70115688788, 70225665924, 70334923557, 70443461684, 70551280302, 70658379407,
  70764758997, 70870419068, 70975359617, 71079580641, 71183082136, 71285864099, 71387926527, 71489269417, 71589892765, 71689796568,
  71788980823, 71887445527, 71985190677, 72082216270, 72178522304, 72274108775, 72368975682, 72463123021, 72556550791, 72649258989,
  72741247613, 72832516662, 72923066134, 73012896027, 73102006341, 73190397074, 73278068225, 73365019794, 73451251781, 73536764186,
  73621557008, 73705630248, 73788983907, 73871617986, 73953532485, 74034727407, 74115202753, 74194958525, 74273994725, 74352311356,
  74429908420, 74506785921, 74582943862, 74658382247, 74733101079, 74807100363, 74880380104, 74952940306, 75024780974, 75095902114,
  75166303731, 75235985831, 75304948420, 75373191504, 75440715090, 75507519184, 75573603793, 75638968925, 75703614586, 75767540784,
  75830747527, 75893234823, 75955002679, 76016051103, 76076380103, 76135989687, 76194879864, 76253050641, 76310502027, 76367234029,
  76423246656, 76478539915, 76533113814, 76586968361, 76640103563, 76692519427, 76744215960, 76795193168, 76845451058, 76894989636,
  76943808907, 76991908876, 77039289547, 77085950924, 77131893011, 77177115809, 77221619321, 77265403547, 77308468487, 77350814140,
  77392440504, 77433347576, 77473535351, 77513003824, 77551752987, 77589782832, 77627093349, 77663684525, 77699556347, 77734708800,
  77769141867, 77802855531, 77835849774, 77868124575, 77899679915, 77930515772, 77960632125, 77990028953, 78018706233, 78046663943,
  78073902060, 78100420562, 78126219426, 78151298630, 78175658153, 78199297972, 78222218067, 78244418417, 78265899002, 78286659803,
  78306700801, 78326021978, 78344623318, 78362504804, 78379666421, 78396108156, 78411829995, 78426831926, 78441113939, 78454676024,
  78467518173, 78479640379, 78491042636, 78501724940, 78511687288, 78520929678, 78529452110, 78537254585, 78544337105, 78550699675,
  78556342300, 78561264987, 78565467745, 78568950584, 78571713515, 78573756552, 78575079710, 78575683005, 78575566454, 78574730076,
  78573173892, 78570897924, 78567902195, 78564186730, 78559751554, 78554596695, 78548722181, 78542128041, 78534814306, 78526781007,
  78518028177, 78508555849, 78498364059, 78487452841, 78475822231, 78463472266, 78450402984, 78436614423, 78422106621, 78406879618,
  78390933453, 78374268165, 78356883795, 78338780382, 78319957966, 78300416587, 78280156284, 78259177097, 78237479065, 78215062226,
  78191926618, 78168072279, 78143499244, 78118207548, 78092197226, 78065468311, 78038020834, 78009854825, 77980970313, 77951367323,
  77921045881, 77890006009, 77858247727, 77825771053, 77792576002, 77758662586, 77724030814, 77688680692, 77652612223, 77615825406,
  77578320235, 77540096702, 77501154794, 77461494493, 77421115776, 77380018615, 77338202977, 77295668824, 77252416111, 77208444786,
  77163754792, 77118346064, 77072218530, 77025372110, 76977806715, 76929522249, 76880518605, 76830795667, 76780353309, 76729191394,
  76677309773, 76624708285, 76571386755, 76517344994, 76462582798, 76407099947, 76350896202, 76293971344, 76236325170, 76177957496,
  76118868153, 76059056989, 75998523867, 75937268671, 75875291296, 75812591651, 75749169660, 75685025261, 75620158405, 75554569057,
  75488257195, 75421222809, 75353465901, 75284986484, 75215784584, 75145860236, 75075213488, 75003844396, 74931753026, 74858939455,
  74785403767, 74711146056, 74636166424, 74560464981, 74484041844, 74406897138, 74329030995, 74250443554, 74171134959, 74091105360,
  74010354913, 73928883780, 73846692126, 73763780121, 73680147939, 73595795758, 73510723760, 73424932134, 73338421083, 73251190810,
  73163241519, 73074573416, 72985186707, 72895081598, 72804258296, 72712717005, 72620457935, 72527481294, 72433787288, 72339376120,
  72244247992, 72148403100, 72051841640, 71954563803, 71856569776, 71757859742, 71658433879, 71558292361, 71457435356, 71355863026,
  71253575528, 71150573011, 71046855621, 70942423497, 70837276770, 70731415563, 70624839989, 70517550152, 70409546148, 70300828062,
  70191395968, 70081249928, 69970389994, 69858816207, 69746528594, 69633527169, 69519811932, 69405382872, 69290239964, 69174383164,
  69057812415, 68940527643, 68822528755, 68703815644, 68584388181, 68464246222, 68343389600, 68221818129, 68099531603, 67976529792,
  67852812444, 67728379284, 67603230012, 67477364302, 67350781802, 67223482133, 67095464886, 66966729623, 66837275877, 66707103147,
  66576210900, 66444598566, 66312265539, 66179211174, 66045434786, 65910935649, 65775712992, 65639765997, 65503093799, 65365695481,
  65227570073, 65088716545, 64949133809, 64808820711, 64667776028, 64525998464, 64383486645, 64240239112, 64096254313, 63951530597,
  63806066204, 63659859251, 63512907722, 63365209447, 63216762083, 63067563074, 62917614543, 62766918658, 62615477467, 62463292857,
  62310366760, 62156701072, 62002298372, 61847159879, 61691287418, 61534682779, 61377347715, 61219283939, 61060493130, 60900976927,
  60740736933, 60579774668, 60418091659, 60255689397, 60092569335, 59928732887, 59764181430, 59598916254, 59432938661, 59266249913,
  59098851235, 58930743812, 58761928741, 58592407130, 58422180048, 58251248525, 58079613551, 57907276077, 57734237013, 57560497230,
  57386057505, 57210918627, 57035081344, 56858546364, 56681314353, 56503385935, 56324762367, 56145445422, 55965435464, 55784732929,
  55603338094, 55421251191, 55238472525, 55055002237, 54870840422, 54685987860, 54500444547, 54314210431, 54127285412, 53939669342,
  53751362023, 53562363207, 53372672728, 53182290235, 52991215324, 52799447540, 52606986510, 52413831668, 52219982393, 52025438149,
  51830198199, 51634262189, 51437629407, 51240298930, 51042269773, 50843540886, 50644111155, 50443979559, 50243144849, 50041605704,
  49839360734, 49636408476, 49432747564, 49228376382, 49023293234, 48817496344, 48610984118, 48403754748, 48195805938, 47987135722,
  47777741945, 47567622183, 47356774229, 47145195432, 46932883432, 46719835316, 46506048355, 46291519622, 46076246050, 45860224475,
  45643451569, 45425923835, 45207637657, 44988589264, 44768774728, 44548189966, 44326830680, 44104692572, 43881770953, 43658060925,
  43433557370, 43208254933, 42982148007, 42755230723, 42527496921, 42298940139, 42069553586, 41839330204, 41608262437, 41376342310,
  41143561396, 40909910766, 40675380939, 40439961827, 40203642662, 39966411946, 39728257261, 39489165200, 39249121213, 39008109404,
  38766112286, 38523110418, 38279081956, 38034001989, 37787840820, 37541204003, 37294099460, 37046513812, 36798428075, 36549850190,
  36300777276, 36051300029, 35801244148, 35550689920, 35299634332, 35048074332, 34796006824, 34543428671, 34290336690, 34036727656,
  33782592393, 33527933489, 33272747575, 33017031235, 32760781001, 32503993354, 32246658531, 31988779105, 31730351395, 31471371675,
  31211836136, 30951734457, 30691069197, 30429836392, 30168031987, 29905651873, 29642691874, 29379147748, 29115015178, 28850282851,
  28584953239, 28319021804, 28052483927, 27785334908, 27517569966, 27249272007, 26980509409, 26711100834, 26441055894, 26170354310,
  25898990581, 25626974495, 25354284964, 25080916195, 24806957304, 24532307099, 24256959399, 23980907928, 23704146248, 23426667804,
  23148465919, 22869550890, 22589898554, 22309501790, 22028353282, 21746463585, 21463807018, 21180375792, 20896180615, 20611194549,
  20325466787, 20038950470, 19751617342, 19463458398, 19174464360, 18884625732, 18593953624, 18302417125, 18010005953, 17716709568,
  17422517089, 17127439828, 16831443771, 16534517061, 16236647510, 15937856860, 15638115961, 15337359430, 15035627815, 14732894644,
  14429122802, 14124338148, 13818480522, 13511585348, 13203578231, 12894480371, 12584262978, 12272905228, 11960391211, 11646696654,
  11331796080, 11015670591, 10698296553, 10379649467, 10059705608, 9738432665, 9415826602, 9091832088, 8766417294, 8439548662,
  8111190458, 7781304487, 7449850969, 7116786349, 6782065202, 6445638189, 6107463864, 5767470363, 5425595888, 5081773410,
  4735929407, 4387983190, 4037846334, 3685420277, 3330599459, 2973252785, 2613239290, 2250396872, 1884535945, 1515433988,
  1142819341, 766360226, 385636176, 0]

private def eVec130 : List Nat :=
[0, 4191639, 8379082, 12562286, 16741205, 20915796, 25086015, 29251818, 33413161, 37570000,
  41722293, 45869994, 50013062, 54151452, 58285122, 62414028, 66538128, 70657378, 74771735, 78881157,
  82985602, 87085026, 91179388, 95268645, 99352754, 103431674, 107505363, 111573778, 115636879, 119694622,
  123746968, 127793873, 131835297, 135871198, 139901536, 143926269, 147945356, 151958756, 155966429, 159968334,
  163964430, 167954677, 171939034, 175917462, 179889920, 183856368, 187816767, 191771075, 195719255, 199661266,
  203597069, 207526624, 211449892, 215366834, 219277411, 223181585, 227079316, 230970565, 234855294, 238733465,
  242605039, 246469979, 250328245, 254179800, 258024606, 261862626, 265693821, 269518154, 273335588, 277146086,
  280949609, 284746122, 288535587, 292317967, 296093226, 299861327, 303622233, 307375909, 311122318, 314861423,
  318593190, 322317581, 326034562, 329744096, 333446149, 337140684, 340827666, 344507061, 348178833, 351842948,
  355499370, 359148065, 362788998, 366422135, 370047442, 373664885, 377274429, 380876040, 384469686, 388055331,
  391632944, 395202489, 398763935, 402317247, 405862393, 409399339, 412928054, 416448504, 419960658, 423464481,
  426959943, 430447011, 433925653, 437395838, 440857533, 444310707, 447755328, 451191365, 454618787, 458037563,
  461447662, 464849052, 468241704, 471625586, 475000669, 478366921, 481724314, 485072815, 488412397, 491743029,
  495064681, 498377324, 501680928, 504975465, 508260904, 511537218, 514804377, 518062353, 521311117, 524550640,
  527780895, 531001852, 534213485, 537415765, 540608664, 543792155, 546966211, 550130803, 553285905, 556431490,
  559567530, 562693999, 565810871, 568918118, 572015715, 575103634, 578181851, 581250338, 584309071, 587358023,
  590397168, 593426483, 596445940, 599455515, 602455183, 605444920, 608424699, 611394498, 614354291, 617304053,
  620243762, 623173392, 626092921, 629002323, 631901576, 634790656, 637669540, 640538204, 643396626, 646244782,
  649082651, 651910208, 654727432, 657534301, 660330792, 663116883, 665892552, 668657777, 671412537, 674156811,
  676890576, 679613813, 682326499, 685028613, 687720136, 690401046, 693071323, 695730946, 698379896, 701018152,
  703645694, 706262503, 708868559, 711463842, 714048333, 716622014, 719184864, 721736864, 724277997, 726808244,
  729327586, 731836004, 734333481, 736819998, 739295538, 741760083, 744213614, 746656116, 749087570, 751507959,
  753917266, 756315475, 758702568, 761078530, 763443342, 765796990, 768139457, 770470727, 772790784, 775099613,
  777397197, 779683522, 781958572, 784222332, 786474787, 788715922, 790945722, 793164173, 795371261, 797566971,
  799751289, 801924201, 804085694, 806235753, 808374364, 810501516, 812617194, 814721385, 816814077, 818895256,
  820964910, 823023027, 825069593, 827104597, 829128027, 831139871, 833140116, 835128752, 837105767, 839071149,
  841024888, 842966971, 844897389, 846816131, 848723186, 850618543, 852502192, 854374123, 856234326, 858082791,
  859919508, 861744468, 863557662, 865359079, 867148711, 868926548, 870692583, 872446805, 874189208, 875919781,
  877638517, 879345408, 881040445, 882723621, 884394929, 886054360, 887701906, 889337562, 890961319, 892573171,
  894173111, 895761132, 897337228, 898901391, 900453616, 901993897, 903522228, 905038603, 906543015, 908035460,
  909515933, 910984427, 912440938, 913885461, 915317990, 916738522, 918147052, 919543574, 920928086, 922300582,
  923661059, 925009513, 926345940, 927670337, 928982700, 930283026, 931571312, 932847555, 934111751, 935363899,
  936603996, 937832039, 939048025, 940251954, 941443822, 942623629, 943791371, 944947048, 946090659, 947222201,
  948341674, 949449077, 950544408, 951627668, 952698856, 953757970, 954805012, 955839980, 956862874, 957873696,
  958872444, 959859120, 960833724, 961796256, 962746718, 963685110, 964611434, 965525691, 966427882, 967318008,
  968196072, 969062075, 969916018, 970757905, 971587738, 972405518, 973211248, 974004931, 974786570, 975556167,
  976313726, 977059250, 977792741, 978514205, 979223643, 979921060, 980606460, 981279846, 981941223, 982590596,
  983227968, 983853344, 984466728, 985068127, 985657543, 986234984, 986800453, 987353956, 987895499, 988425087,
  988942726, 989448422, 989942181, 990424009, 990893912, 991351897, 991797970, 992232138, 992654408, 993064786,
  993463279, 993849896, 994224643, 994587527, 994938556, 995277739, 995605081, 995920593, 996224281, 996516153,
  996796219, 997064487, 997320964, 997565661, 997798585, 998019746, 998229152, 998426813, 998612738, 998786937,
  998949419, 999100193, 999239270, 999366660, 999482372, 999586416, 999678804, 999759544, 999828648, 999886127,
  999931990, 999966250, 999988916, 1000000000, 999999513, 999987467, 999963873, 999928742, 999882086, 999823917,
  999754248, 999673089, 999580454, 999476354, 999360802, 999233811, 999095393, 998945561, 998784328, 998611708,
  998427712, 998232356, 998025651, 997807612, 997578253, 997337587, 997085628, 996822390, 996547888, 996262135,
  995965147, 995656937, 995337521, 995006914, 994665129, 994312183, 993948090, 993572867, 993186527, 992789087,
  992380563, 991960970, 991530324, 991088642, 990635939, 990172231, 989697535, 989211868, 988715246, 988207686,
  987689205, 987159819, 986619546, 986068403, 985506407, 984933575, 984349926, 983755477, 983150245, 982534249,
  981907505, 981270034, 980621851, 979962977, 979293429, 978613225, 977922385, 977220927, 976508869, 975786232,
  975053032, 974309291, 973555027, 972790258, 972015006, 971229288, 970433125, 969626537, 968809542, 967982162,
  967144415, 966296323, 965437904, 964569180, 963690170, 962800896, 961901376, 960991633, 960071687, 959141557,
  958201266, 957250834, 956290282, 955319632, 954338903, 953348118, 952347297, 951336463, 950315636, 949284839,
  948244091, 947193416, 946132835, 945062370, 943982043, 942891875, 941791888, 940682105, 939562548, 938433239,
  937294200, 936145454, 934987022, 933818928, 932641193, 931453841, 930256894, 929050375, 927834306, 926608711,
  925373611, 924129030, 922874991, 921611517, 920338631, 919056356, 917764714, 916463731, 915153428, 913833830,
  912504961, 911166844, 909819505, 908462967, 907097254, 905722393, 904338408, 902945323, 901543165, 900131958,
  898711728, 897282501, 895844302, 894397158, 892941095, 891476139, 890002316, 888519652, 887028175, 885527911,
  884018887, 882501129, 880974665, 879439522, 877895727, 876343308, 874782291, 873212705, 871634577, 870047934,
  868452804, 866849216, 865237197, 863616774, 861987977, 860350833, 858705370, 857051617, 855389602, 853719352,
  852040898, 850354266, 848659486, 846956586, 845245594, 843526540, 841799451, 840064357, 838321287, 836570268,
  834811331, 833044503, 831269813, 829487291, 827696966, 825898865, 824093019, 822279455, 820458204, 818629293,
  816792753, 814948611, 813096897, 811237641, 809370870, 807496614, 805614901, 803725762, 801829224, 799925318,
  798014071, 796095512, 794169672, 792236578, 790296259, 788348745, 786394065, 784432246, 782463319, 780487311,
  778504252, 776514171, 774517095, 772513055, 770502078, 768484194, 766459430, 764427816, 762389381, 760344151,
  758292157, 756233427, 754167989, 752095871, 750017102, 747931710, 745839724, 743741171, 741636080, 739524478,
  737406395, 735281858, 733150895, 731013534, 728869803, 726719730, 724563342, 722400667, 720231734, 718056569,
  715875200, 713687655, 711493961, 709294146, 707088237, 704876261, 702658245, 700434218, 698204205, 695968233,
  693726331, 691478524, 689224840, 686965306, 684699947, 682428792, 680151884, 677869267, 675580986, 673287084,
  670987605, 668682591, 666372085, 664056129, 661734765, 659408035, 657075979, 654738640, 652396057, 650048270,
  647695321, 645337249, 642974092, 640605891, 638232683, 635854508, 633471403, 631083408, 628690558, 626292892,
  623890446, 621483258, 619071364, 616654799, 614233601, 611807804, 609377444, 606942557, 604503176, 602059336,
  599611073, 597158419, 594701409, 592240076, 589774453, 587304573, 584830470, 582352175, 579869721, 577383140,
  574892463, 572397722, 569898949, 567396174, 564889428, 562378742, 559864145, 557345669, 554823343, 552297196,
  549767258, 547233558, 544696125, 542154988, 539610175, 537061715, 534509635, 531953963, 529394728, 526831956,
  524265674, 521695911, 519122691, 516546043, 513965992, 511382564, 508795786, 506205683, 503612282, 501015606,
  498415682, 495812534, 493206188, 490596667, 487983996, 485368200, 482749303, 480127328, 477502299, 474874239,
  472243172, 469609122, 466972110, 464332160, 461689294, 459043535, 456394905, 453743426, 451089120, 448432008,
  445772113, 443109456, 440444058, 437775940, 435105122, 432431627, 429755474, 427076684, 424395276, 421711272,
  419024691, 416335554, 413643878, 410949685, 408252994, 405553823, 402852193, 400148121, 397441626, 394732728,
  392021444, 389307794, 386591794, 383873464, 381152822, 378429884, 375704669, 372977194, 370247476, 367515534,
  364781383, 362045042, 359306526, 356565853, 353823039, 351080225, 348337411, 345594597, 342851783, 340108969,
  337366155, 334623341, 331880527, 329137713, 326394899, 323652085, 320909271, 318166457, 315423643, 312680829,
  309938015, 307195201, 304452387, 301709573, 298966759, 296223945, 293481131, 290738317, 287995503, 285252689,
  282509875, 279767061, 277024247, 274281433, 271538619, 268795805, 266052991, 263310177, 260567363, 257824549,
  255081735, 252338921, 249596107, 246853293, 244110479, 241367665, 238624851, 235882037, 233139223, 230396409,
  227653595, 224910781, 222167967, 219425153, 216682339, 213939525, 211196711, 208453897, 205711083, 202968269,
  200225455, 197482641, 194739827, 191997013, 189254199, 186511385, 183768571, 181025757, 178282943, 175540129,
  172797315, 170054501, 167311687, 164568873, 161826059, 159083245, 156340431, 153597617, 150854803, 148111989,
  145369175, 142626361, 139883547, 137140733, 134397919, 131655105, 128912291, 126169477, 123426663, 120683849,
  117941035, 115198221, 112455407, 109712593, 106969779, 104226965, 101484151, 98741337, 95998523, 93255709,
  90512895, 87770080, 85027265, 82284450, 79541635, 76798820, 74056005, 71313190, 68570375, 65827560,
  63084745, 60341930, 57599115, 54856300, 52113485, 49370670, 46627855, 43885040, 41142225, 38399410,
  35656595, 32913780, 30170965, 27428150, 24685335, 21942520, 19199705, 16456890, 13714075, 10971260,
  8228445, 5485630, 2742815, 0]

private def u130 : List Nat :=
[0, 335900904, 671082301, 1005544193, 1339286580, 1672309462, 2004612838, 2336196709, 2667061074, 2997205935,
  3326631290, 3655337139, 3983323483, 4310590321, 4637137654, 4962965481, 5288073803, 5612462620, 5936131932, 6259081738,
  6581312038, 6902822833, 7223614122, 7543685906, 7863038184, 8181670957, 8499584225, 8816777987, 9133252243, 9449006994,
  9764042239, 10078357979, 10391954213, 10704830942, 11016988165, 11328425884, 11639144097, 11949142804, 12258422006, 12566981703,
  12874821894, 13181942580, 13488343761, 13794025437, 14098987609, 14403230275, 14706753436, 15009557092, 15311641243, 15613005889,
  15913651030, 16213576666, 16512782797, 16811269425, 17109036547, 17406084164, 17702412277, 17998020885, 18292909988, 18587079587,
  18880529681, 19173260271, 19465271358, 19756562939, 20047135016, 20336987589, 20626120658, 20914534222, 21202228282, 21489202838,
  21775457890, 22060993438, 22345809483, 22629906023, 22913283058, 23195940589, 23477878616, 23759097139, 24039596158, 24319375673,
  24598435684, 24876776192, 25154397195, 25431298694, 25707480688, 25982943178, 26257686164, 26531709646, 26805013623, 27077598096,
  27349463065, 27620608530, 27891034490, 28160740945, 28429727895, 28697995341, 28965543282, 29232371718, 29498480649, 29763870075,
  30028539996, 30292490413, 30555721323, 30818232728, 31080024627, 31341097021, 31601449909, 31861083291, 32119997168, 32378191539,
  32635666404, 32892421763, 33148457615, 33403773961, 33658370800, 33912248133, 34165405959, 34417844278, 34669563091, 34920562397,
  35170842196, 35420402489, 35669243274, 35917364551, 36164766321, 36411448584, 36657411340, 36902654588, 37147178329, 37390982562,
  37634067288, 37876432506, 38118078218, 38359004421, 38599211117, 38838698305, 39077465986, 39315514159, 39552842825, 39789451983,
  40025341634, 40260511778, 40494962415, 40728693546, 40961705169, 41193997285, 41425569895, 41656422998, 41886556595, 42115970686,
  42344665271, 42572640350, 42799895923, 43026431991, 43252248554, 43477345612, 43701723165, 43925381213, 44148319757, 44370538797,
  44592038333, 44812818366, 45032878895, 45252219921, 45470841445, 45688743466, 45905925986, 46122389003, 46338132519, 46553156533,
  46767461046, 46981046058, 47193911569, 47406057580, 47617484091, 47828191101, 48038178612, 48247446623, 48455995135, 48663824147,
  48870933659, 49077323672, 49282994186, 49487945201, 49692176717, 49895688734, 50098481252, 50300554270, 50501907789, 50702541809,
  50902456330, 51101651352, 51300126874, 51497882896, 51694919418, 51891236440, 52086833961, 52281711981, 52475870500, 52669309518,
  52862029034, 53054029048, 53245309560, 53435870569, 53625712075, 53814834078, 54003236576, 54190919570, 54377883059, 54564127042,
  54749651519, 54934456490, 55118541954, 55301907910, 55484554358, 55666481297, 55847688727, 56028176647, 56207945057, 56386993957,
  56565323344, 56742933219, 56919823581, 57095994430, 57271445766, 57446177588, 57620189895, 57793482687, 57966055963, 58137909723,
  58309043967, 58479458694, 58649153904, 58818129597, 58986385773, 59153922430, 59320739569, 59486837189, 59652215291, 59816873874,
  59980812938, 60144032483, 60306532509, 60468313017, 60629374006, 60789715477, 60949337429, 61108239863, 61266422780, 61423886179,
  61580630061, 61736654428, 61891959278, 62046544613, 62200410433, 62353556739, 62505983532, 62657690812, 62808678581, 62958946839,
  63108495587, 63257324827, 63405434559, 63552824785, 63699495506, 63845446723, 63990678437, 64135190649, 64278983361, 64422056576,
  64564410293, 64706044514, 64846959241, 64987154475, 65126630218, 65265386471, 65403423236, 65540740514, 65677338307, 65813216617,
  65948375445, 66082814792, 66216534660, 66349535051, 66481815965, 66613377404, 66744219370, 66874341863, 67003744884, 67132428434,
  67260392515, 67387637126, 67514162268, 67639967942, 67765054148, 67889420885, 68013068154, 68135995955, 68258204287, 68379693149,
  68500462540, 68620512460, 68739842908, 68858453882, 68976345381, 69093517403, 69209969947, 69325703010, 69440716591, 69555010687,
  69668585296, 69781440416, 69893576044, 70004992178, 70115688815, 70225665951, 70334923584, 70443461711, 70551280329, 70658379434,
  70764759024, 70870419095, 70975359644, 71079580668, 71183082163, 71285864126, 71387926554, 71489269444, 71589892792, 71689796595,
  71788980850, 71887445554, 71985190704, 72082216297, 72178522331, 72274108802, 72368975709, 72463123048, 72556550818, 72649259016,
  72741247640, 72832516689, 72923066161, 73012896054, 73102006368, 73190397101, 73278068253, 73365019822, 73451251809, 73536764214,
  73621557036, 73705630276, 73788983935, 73871618014, 73953532513, 74034727435, 74115202781, 74194958553, 74273994753, 74352311384,
  74429908448, 74506785949, 74582943890, 74658382275, 74733101107, 74807100391, 74880380132, 74952940334, 75024781002, 75095902142,
  75166303759, 75235985859, 75304948448, 75373191532, 75440715118, 75507519212, 75573603821, 75638968953, 75703614614, 75767540812,
  75830747555, 75893234851, 75955002707, 76016051131, 76076380131, 76135989715, 76194879892, 76253050669, 76310502055, 76367234057,
  76423246684, 76478539943, 76533113842, 76586968389, 76640103591, 76692519455, 76744215988, 76795193196, 76845451086, 76894989664,
  76943808935, 76991908904, 77039289575, 77085950952, 77131893039, 77177115837, 77221619349, 77265403575, 77308468515, 77350814168,
  77392440532, 77433347604, 77473535379, 77513003852, 77551753015, 77589782860, 77627093377, 77663684553, 77699556375, 77734708828,
  77769141895, 77802855559, 77835849802, 77868124603, 77899679943, 77930515800, 77960632153, 77990028981, 78018706261, 78046663971,
  78073902088, 78100420590, 78126219454, 78151298658, 78175658181, 78199298000, 78222218095, 78244418445, 78265899030, 78286659831,
  78306700829, 78326022006, 78344623346, 78362504832, 78379666449, 78396108184, 78411830023, 78426831954, 78441113967, 78454676052,
  78467518201, 78479640407, 78491042664, 78501724968, 78511687316, 78520929706, 78529452138, 78537254613, 78544337133, 78550699703,
  78556342328, 78561265015, 78565467773, 78568950612, 78571713543, 78573756580, 78575079738, 78575683033, 78575566482, 78574730104,
  78573173920, 78570897952, 78567902223, 78564186758, 78559751582, 78554596723, 78548722209, 78542128069, 78534814334, 78526781035,
  78518028205, 78508555877, 78498364087, 78487452869, 78475822259, 78463472294, 78450403012, 78436614451, 78422106649, 78406879646,
  78390933481, 78374268193, 78356883823, 78338780410, 78319957994, 78300416615, 78280156312, 78259177125, 78237479093, 78215062254,
  78191926646, 78168072307, 78143499272, 78118207576, 78092197253, 78065468338, 78038020861, 78009854852, 77980970340, 77951367350,
  77921045908, 77890006036, 77858247754, 77825771080, 77792576029, 77758662613, 77724030841, 77688680719, 77652612250, 77615825433,
  77578320262, 77540096729, 77501154821, 77461494520, 77421115803, 77380018642, 77338203004, 77295668851, 77252416138, 77208444813,
  77163754819, 77118346091, 77072218557, 77025372137, 76977806742, 76929522276, 76880518632, 76830795694, 76780353335, 76729191420,
  76677309799, 76624708311, 76571386781, 76517345020, 76462582824, 76407099973, 76350896228, 76293971370, 76236325196, 76177957522,
  76118868179, 76059057015, 75998523893, 75937268697, 75875291322, 75812591677, 75749169686, 75685025287, 75620158431, 75554569083,
  75488257221, 75421222835, 75353465927, 75284986510, 75215784610, 75145860261, 75075213513, 75003844421, 74931753051, 74858939480,
  74785403792, 74711146081, 74636166449, 74560465006, 74484041869, 74406897163, 74329031020, 74250443579, 74171134984, 74091105385,
  74010354938, 73928883805, 73846692151, 73763780146, 73680147964, 73595795783, 73510723785, 73424932158, 73338421107, 73251190834,
  73163241543, 73074573440, 72985186731, 72895081622, 72804258320, 72712717029, 72620457959, 72527481318, 72433787312, 72339376144,
  72244248016, 72148403124, 72051841664, 71954563827, 71856569800, 71757859766, 71658433903, 71558292385, 71457435379, 71355863049,
  71253575551, 71150573034, 71046855644, 70942423520, 70837276793, 70731415586, 70624840012, 70517550175, 70409546171, 70300828085,
  70191395991, 70081249951, 69970390017, 69858816230, 69746528617, 69633527192, 69519811955, 69405382894, 69290239986, 69174383186,
  69057812437, 68940527665, 68822528777, 68703815666, 68584388203, 68464246244, 68343389622, 68221818151, 68099531625, 67976529814,
  67852812466, 67728379306, 67603230034, 67477364324, 67350781824, 67223482154, 67095464907, 66966729644, 66837275898, 66707103168,
  66576210921, 66444598587, 66312265560, 66179211195, 66045434807, 65910935670, 65775713013, 65639766018, 65503093820, 65365695502,
  65227570094, 65088716565, 64949133829, 64808820731, 64667776048, 64525998484, 64383486665, 64240239132, 64096254333, 63951530617,
  63806066224, 63659859271, 63512907742, 63365209467, 63216762103, 63067563094, 62917614563, 62766918677, 62615477486, 62463292876,
  62310366779, 62156701091, 62002298391, 61847159898, 61691287437, 61534682798, 61377347734, 61219283958, 61060493149, 60900976946,
  60740736952, 60579774687, 60418091678, 60255689415, 60092569353, 59928732905, 59764181448, 59598916272, 59432938679, 59266249931,
  59098851253, 58930743830, 58761928759, 58592407148, 58422180066, 58251248543, 58079613569, 57907276094, 57734237030, 57560497247,
  57386057522, 57210918644, 57035081361, 56858546381, 56681314370, 56503385952, 56324762384, 56145445439, 55965435481, 55784732946,
  55603338111, 55421251208, 55238472541, 55055002253, 54870840438, 54685987876, 54500444563, 54314210447, 54127285428, 53939669358,
  53751362039, 53562363223, 53372672744, 53182290251, 52991215340, 52799447556, 52606986525, 52413831683, 52219982408, 52025438164,
  51830198214, 51634262204, 51437629422, 51240298945, 51042269788, 50843540901, 50644111170, 50443979574, 50243144864, 50041605719,
  49839360748, 49636408490, 49432747578, 49228376396, 49023293248, 48817496358, 48610984132, 48403754762, 48195805952, 47987135736,
  47777741959, 47567622197, 47356774243, 47145195446, 46932883445, 46719835329, 46506048368, 46291519635, 46076246063, 45860224488,
  45643451582, 45425923848, 45207637670, 44988589277, 44768774741, 44548189979, 44326830693, 44104692584, 43881770965, 43658060937,
  43433557382, 43208254945, 42982148019, 42755230735, 42527496933, 42298940151, 42069553598, 41839330216, 41608262449, 41376342322,
  41143561407, 40909910777, 40675380950, 40439961838, 40203642673, 39966411957, 39728257272, 39489165211, 39249121224, 39008109415,
  38766112297, 38523110429, 38279081967, 38034001999, 37787840830, 37541204013, 37294099470, 37046513822, 36798428085, 36549850200,
  36300777286, 36051300039, 35801244158, 35550689930, 35299634342, 35048074342, 34796006833, 34543428680, 34290336699, 34036727665,
  33782592402, 33527933498, 33272747584, 33017031244, 32760781010, 32503993363, 32246658540, 31988779114, 31730351404, 31471371683,
  31211836144, 30951734465, 30691069205, 30429836400, 30168031995, 29905651881, 29642691882, 29379147756, 29115015186, 28850282859,
  28584953247, 28319021812, 28052483934, 27785334915, 27517569973, 27249272014, 26980509416, 26711100841, 26441055901, 26170354317,
  25898990588, 25626974502, 25354284971, 25080916202, 24806957311, 24532307105, 24256959405, 23980907934, 23704146254, 23426667810,
  23148465925, 22869550896, 22589898560, 22309501796, 22028353288, 21746463591, 21463807024, 21180375798, 20896180620, 20611194554,
  20325466792, 20038950475, 19751617347, 19463458403, 19174464365, 18884625737, 18593953629, 18302417130, 18010005958, 17716709573,
  17422517094, 17127439832, 16831443775, 16534517065, 16236647514, 15937856864, 15638115965, 15337359434, 15035627819, 14732894648,
  14429122806, 14124338152, 13818480526, 13511585352, 13203578234, 12894480374, 12584262981, 12272905231, 11960391214, 11646696657,
  11331796083, 11015670594, 10698296556, 10379649470, 10059705611, 9738432668, 9415826605, 9091832090, 8766417296, 8439548664,
  8111190460, 7781304489, 7449850971, 7116786351, 6782065204, 6445638191, 6107463866, 5767470365, 5425595890, 5081773412,
  4735929408, 4387983191, 4037846335, 3685420278, 3330599460, 2973252786, 2613239291, 2250396873, 1884535946, 1515433989,
  1142819342, 766360227, 385636177, 0]

private def c169_out : List Nat :=
[0, 314351681, 628067426, 941146953, 1253589980, 1565396227, 1876565413, 2187097260, 2496991488, 2806247820,
  3114865978, 3422845685, 3730186666, 4036888646, 4342951350, 4648374504, 4953157835, 5257301071, 5560803939, 5863666169,
  6165887491, 6467467635, 6768406332, 7068703314, 7368358313, 7667371063, 7965741297, 8263468750, 8560553157, 8856994255,
  9152791779, 9447945468, 9742455059, 10036320291, 10329540903, 10622116635, 10914047229, 11205332425, 11495971966, 11785965595,
  12075313055, 12364014091, 12652068448, 12939475871, 13226236107, 13512348902, 13797814004, 14082631162, 14366800125, 14650320642,
  14933192464, 15215415342, 15496989028, 15777913274, 16058187833, 16337812460, 16616786908, 16895110933, 17172784291, 17449806738,
  17726178031, 18001897928, 18276966188, 18551382569, 18825146832, 19098258737, 19370718045, 19642524518, 19913677919, 20184178010,
  20454024556, 20723217320, 20991756068, 21259640566, 21526870580, 21793445877, 22059366225, 22324631392, 22589241148, 22853195261,
  23116493503, 23379135644, 23641121456, 23902450711, 24163123181, 24423138641, 24682496865, 24941197627, 25199240703, 25456625869,
  25713352902, 25969421579, 26224831679, 26479582980, 26733675261, 26987108302, 27239881884, 27491995788, 27743449796, 27994243691,
  28244377256, 28493850275, 28742662532, 28990813812, 29238303901, 29485132585, 29731299652, 29976804889, 30221648084, 30465829026,
  30709347505, 30952203311, 31194396235, 31435926069, 31676792604, 31916995634, 32156534951, 32395410350, 32633621626, 32871168574,
  33108050990, 33344268670, 33579821412, 33814709013, 34048931272, 34282487989, 34515378963, 34747603994, 34979162884, 35210055434,
  35440281447, 35669840726, 35898733074, 36126958296, 36354516196, 36581406580, 36807629254, 37033184025, 37258070700, 37482289088,
  37705838997, 37928720236, 38150932616, 38372475946, 38593350038, 38813554704, 39033089756, 39251955008, 39470150273, 39687675365,
  39904530099, 40120714291, 40336227756, 40551070312, 40765241775, 40978741964, 41191570697, 41403727793, 41615213072, 41826026355,
  42036167462, 42245636214, 42454432433, 42662555943, 42870006566, 43076784126, 43282888447, 43488319354, 43693076672, 43897160227,
  44100569846, 44303305355, 44505366582, 44706753355, 44907465502, 45107502852, 45306865235, 45505552481, 45703564420, 45900900883,
  46097561701, 46293546706, 46488855731, 46683488608, 46877445170, 47070725252, 47263328687, 47455255310, 47646504957, 47837077463,
  48026972664, 48216190396, 48404730497, 48592592804, 48779777155, 48966283389, 49152111344, 49337260860, 49521731776, 49705523934,
  49888637174, 50071071337, 50252826265, 50433901800, 50614297786, 50794014065, 50973050482, 51151406881, 51329083106, 51506079003,
  51682394418, 51858029198, 52032983189, 52207256239, 52380848196, 52553758908, 52725988225, 52897535996, 53068402071, 53238586301,
  53408088537, 53576908632, 53745046437, 53912501806, 54079274592, 54245364650, 54410771834, 54575496000, 54739537003, 54902894700,
  55065568948, 55227559605, 55388866529, 55549489579, 55709428614, 55868683494, 56027254081, 56185140235, 56342341818, 56498858693,
  56654690723, 56809837772, 56964299704, 57118076384, 57271167678, 57423573452, 57575293572, 57726327906, 57876676323, 58026338690,
  58175314877, 58323604754, 58471208191, 58618125059, 58764355229, 58909898574, 59054754966, 59198924279, 59342406387, 59485201164,
  59627308485, 59768728226, 59909460263, 60049504472, 60188860731, 60327528917, 60465508908, 60602800584, 60739403823, 60875318505,
  61010544510, 61145081719, 61278930012, 61412089271, 61544559378, 61676340216, 61807431666, 61937833612, 62067545937, 62196568525,
  62324901260, 62452544026, 62579496707, 62705759188, 62831331354, 62956213090, 63080404282, 63203904815, 63326714575, 63448833447,
  63570261317, 63690998070, 63811043592, 63930397769, 64049060486, 64167031629, 64284311082, 64400898731, 64516794460, 64631998153,
  64746509694, 64860328966, 64973455853, 65085890238, 65197632003, 65308681031, 65419037204, 65528700405, 65637670517, 65745947423,
  65853531005, 65960421146, 66066617730, 66172120640, 66276929761, 66381044976, 66484466171, 66587193230, 66689226040, 66790564486,
  66891208455, 66991157835, 67090412514, 67188972381, 67286837325, 67384007236, 67480482005, 67576261523, 67671345684, 67765734380,
  67859427506, 67952424957, 68044726628, 68136332417, 68227242221, 68317455939, 68406973471, 68495794717, 68583919579, 68671347959,
  68758079761, 68844114890, 68929453251, 69014094751, 69098039298, 69181286801, 69263837170, 69345690316, 69426846151, 69507304588,
  69587065541, 69666128926, 69744494659, 69822162657, 69899132839, 69975405124, 70050979433, 70125855687, 70200033808, 70273513720,
  70346295347, 70418378614, 70489763447, 70560449773, 70630437520, 70699726617, 70768316993, 70836208578, 70903401303, 70969895100,
  71035689901, 71100785639, 71165182247, 71228879660, 71291877813, 71354176640, 71415776078, 71476676062, 71536876529, 71596377416,
  71655178660, 71713280198, 71770681967, 71827383905, 71883385949, 71938688038, 71993290108, 72047192098, 72100393944, 72152895583,
  72204696953, 72255797989, 72306198627, 72355898803, 72404898451, 72453197505, 72500795899, 72547693565, 72593890434, 72639386436,
  72684181501, 72728275557, 72771668530, 72814360345, 72856350926, 72897640195, 72938228071, 72978114473, 73017299316, 73055782514,
  73093563979, 73130643619, 73167021340, 73202697046, 73237670636, 73271942008, 73305511054, 73338377665, 73370541726, 73402003119,
  73432761721, 73462817405, 73492170038, 73520819482, 73548765594, 73576008224, 73602547215, 73628382404, 73653513620, 73677940684,
  73701663429, 73724681703, 73746995371, 73768604310, 73789508409, 73809707568, 73829201701, 73847990731, 73866074594, 73883453237,
  73900126617, 73916094702, 73931357472, 73945914915, 73959767031, 73972913830, 73985355330, 73997091559, 74008122556, 74018448368,
  74028069050, 74036984667, 74045195293, 74052701010, 74059501909, 74065598090, 74070989660, 74075676734, 74079659434, 74082937890,
  74085512238, 74087382623, 74088549195, 74089012111, 74088771535, 74087827637, 74086180593, 74083830585, 74080777801, 74077022434,
  74072564684, 74067404756, 74061542859, 74054979208, 74047714022, 74039747528, 74031079955, 74021711535, 74011642506, 74000873108,
  73989403587, 73977234192, 73964365175, 73950796792, 73936529302, 73921562966, 73905898050, 73889534821, 73872473549, 73854714507,
  73836257969, 73817104212, 73797253515, 73776706158, 73755462423, 73733522593, 73710886953, 73687555789, 73663529387, 73638808035,
  73613392020, 73587281631, 73560477157, 73532978886, 73504787108, 73475902110, 73446324180, 73416053606, 73385090675, 73353435675,
  73321088900, 73288050642, 73254321191, 73219900834, 73184789857, 73148988543, 73112497173, 73075316024, 73037445374, 72998885498,
  72959636667, 72919699147, 72879073202, 72837759092, 72795757071, 72753067390, 72709690295, 72665626027, 72620874823, 72575436914,
  72529312526, 72482501879, 72435005188, 72386822661, 72337954503, 72288400911, 72238162077, 72187238184, 72135629409, 72083335921,
  72030357881, 71976695443, 71922348751, 71867317941, 71811603141, 71755204468, 71698122032, 71640355931, 71581906254, 71522773080,
  71462956478, 71402456504, 71341273204, 71279406611, 71216856746, 71153623619, 71089707224, 71025107545, 70959824549, 70893858191,
  70827208410, 70759875130, 70691858259, 70623157689, 70553773295, 70483704935, 70412952447, 70341515653, 70269394353, 70196588328,
  70123097339, 70048921124, 69974059400, 69898511859, 69822278169, 69745357973, 69667750886, 69589456495, 69510474359, 69430804006,
  69350444933, 69269396602, 69187658441, 69105229839, 69022110147, 68938298673, 68853794681, 68768597388, 68682705960, 68596119509,
  68508837087, 68420857684, 68332180220, 68242803538, 68152726395, 68061947453, 67970465265, 67878278249, 67785388271, 67691797540,
  67597508412, 67502522672, 67406842082, 67310468359, 67213403224, 67115648376, 67017205493, 66918076233, 66818262205, 66717765025,
  66616586286, 66514727561, 66412190401, 66308976310, 66205086743, 66100523189, 65995287170, 65889380076, 65782803250, 65675558124,
  65567646080, 65459068509, 65349826920, 65239922602, 65129356794, 65018130744, 64906245734, 64793702968, 64680503627, 64566648873,
  64452139843, 64336977655, 64221163435, 64104698287, 63987583262, 63869819389, 63751407708, 63632349235, 63512645027, 63392296057,
  63271303179, 63149667289, 63027389260, 62904470498, 62780911368, 62656712708, 62531875333, 62406400036, 62280287587, 62153538732,
  62026154194, 61898134673, 61769480810, 61640193258, 61510272646, 61379719579, 61248534638, 61116718379, 60984271298, 60851193903,
  60717486677, 60583150078, 60448184538, 60312590427, 60176368127, 60039517994, 59902040358, 59763935524, 59625203768, 59485845341,
  59345860467, 59205249301, 59064012012, 58922148741, 58779659601, 58636544676, 58492804022, 58348438184, 58203448109, 58057833666,
  57911594781, 57764731261, 57617242880, 57469129473, 57320390750, 57171026389, 57021036597, 56870420981, 56719179113, 56567310532,
  56414814740, 56261691204, 56107939354, 55953558685, 55798548551, 55642908268, 55486637113, 55329734430, 55172199414, 55014031220,
  54855229069, 54695792029, 54535719464, 54375010465, 54213663960, 54051678831, 53889053911, 53725787984, 53561879906, 53397328358,
  53232131968, 53066289308, 52899798896, 52732659324, 52564868992, 52396426238, 52227329339, 52057576711, 51887166605, 51716096897,
  51544365714, 51371971038, 51198910644, 51025182472, 50850784118, 50675713402, 50499967717, 50323544596, 50146441417, 49968655449,
  49790183883, 49611023783, 49431172080, 49250625611, 49069381090, 48887435107, 48704784132, 48521424462, 48337352394, 48152563917,
  47967054857, 47780820866, 47593857408, 47406159748, 47217722944, 47028541824, 46838610978, 46647924734, 46456477210, 46264262130,
  46071272890, 45877502528, 45682943686, 45487588571, 45291428910, 45094455896, 44896660146, 44698031554, 44498559236, 44298231409,
  44097035232, 43894956615, 43691979930, 43488087658, 43283259854, 43077472479, 42871295563, 42664788945, 42457979871, 42250773919,
  42043169287, 41835159887, 41626748143, 41417932196, 41208710165, 40999080151, 40789035845, 40578579699, 40367709753, 40156424024,
  39944720511, 39732592669, 39520033868, 39307051150, 39093651642, 38879814733, 38665533564, 38450824682, 38235681196, 38020105644,
  37804119717, 37587687639, 37370802266, 37153466090, 36935686538, 36717451405, 36498758261, 36279604638, 36059988058, 35839906001,
  35619361021, 35398350570, 35176866894, 34954907337, 34732474487, 34509565655, 34286188762, 34062330425, 33837971658, 33613120399,
  33387773765, 33162022448, 32935692145, 32708863140, 32481532417, 32253696921, 32025353553, 31796499172, 31567130593, 31337244587,
  31106831975, 30875895342, 30644431316, 30412436476, 30179907351, 29946840419, 29713225913, 29479066402, 29244358201, 29009097581,
  28773280730, 28536897321, 28299949910, 28062434529, 27824347117, 27585683562, 27346439685, 27106611237, 26866193898, 26625176348,
  26383561057, 26141343481, 25898518996, 25655082897, 25411030397, 25166444397, 24921393270, 24675695671, 24429361208, 24182369595,
  23934715326, 23686408182, 23437427069, 23187766187, 22937514646, 22686571247, 22434929802, 22182584028, 21929527480, 21675753595,
  21421255687, 21166044047, 20910094504, 20653399927, 20395952992, 20137764245, 19878807997, 19619076448, 19358580296, 19097292594,
  18835262525, 18572443218, 18308806408, 18044343077, 17779043936, 17512899477, 17245920797, 16978076972, 16709357707, 16439752447,
  16169250297, 15897862554, 15625555188, 15352316327, 15078133766, 14803029229, 14526973547, 14249901319, 13971853073, 13692802316,
  13412711911, 13131607695, 12849429483, 12566212675, 12281882850, 11996461180, 11709918846, 11422234993, 11133393680, 10843370599,
  10552140237, 10259683658, 9965977187, 9670996281, 9374717170, 9077107493, 8778163161, 8477828786, 8176072479, 7872860614,
  7568157387, 7261924524, 6954122161, 6644706650, 6333632463, 6020850148, 5706318134, 5389964416, 5071727037, 4751538791,
  4429325951, 4105007591, 3778495010, 3449689321, 3118484573, 2784749195, 2448341624, 2109098990, 1766830685, 1421312755,
  1072271392, 719371235, 362184656, 0]

private def c170_m0 : List Nat :=
[0, 282902608, 565203364, 846902229, 1127999163, 1408494126, 1688387079, 1967677982, 2246366797, 2524453484,
  2801938004, 3078820318, 3355100388, 3630778174, 3905853639, 4180326744, 4454197451, 4727465721, 5000131517, 5272194801,
  5543655535, 5814513681, 6084769203, 6354422062, 6623472222, 6891919646, 7159764297, 7427006138, 7693645132, 7959681243,
  8225114435, 8489944672, 8754171917, 9017796135, 9280817290, 9543235346, 9805050268, 10066262021, 10326870570, 10586875879,
  10846277914, 11105076640, 11363272023, 11620864028, 11877852621, 12134237768, 12390019435, 12645197588, 12899772194, 13153743219,
  13407110630, 13659874394, 13912034478, 14163590849, 14414543474, 14664892321, 14914637357, 15163778550, 15412315868, 15660249279,
  15907578752, 16154304254, 16400425755, 16645943223, 16890856626, 17135165934, 17378871116, 17621972141, 17864468978, 18106361597,
  18347649968, 18588334060, 18828413844, 19067889289, 19306760366, 19545027045, 19782689296, 20019747091, 20256200399, 20492049192,
  20727293440, 20961933115, 21195968188, 21429398630, 21662224412, 21894445506, 22126061883, 22357073516, 22587480375, 22817282433,
  23046479661, 23275072032, 23503059517, 23730442089, 23957219719, 24183392380, 24408960044, 24633922683, 24858280270, 25082032777,
  25305180177, 25527722442, 25749659545, 25970991458, 26191718155, 26411839607, 26631355788, 26850266670, 27068572227, 27286272431,
  27503367255, 27719856673, 27935740657, 28151019181, 28365692218, 28579759741, 28793221724, 29006078140, 29218328962, 29429974165,
  29641013722, 29851447606, 30061275792, 30270498254, 30479114965, 30687125900, 30894531033, 31101330338, 31307523790, 31513111364,
  31718093034, 31922468775, 32126238561, 32329402368, 32531960171, 32733911946, 32935257667, 33135997311, 33336130853, 33535658269,
  33734579535, 33932894627, 34130603522, 34327706196, 34524202626, 34720092789, 34915376662, 35110054222, 35304125447, 35497590314,
  35690448801, 35882700887, 36074346549, 36265385766, 36455818516, 36645644779, 36834864533, 37023477758, 37211484433, 37398884538,
  37585678053, 37771864958, 37957445234, 38142418862, 38326785822, 38510546096, 38693699665, 38876246511, 39058186615, 39239519960,
  39420246529, 39600366304, 39779879268, 39958785405, 40137084698, 40314777131, 40491862687, 40668341352, 40844213110, 41019477946,
  41194135845, 41368186792, 41541630774, 41714467776, 41886697785, 42058320787, 42229336770, 42399745720, 42569547625, 42738742472,
  42907330250, 43075310947, 43242684551, 43409451052, 43575610438, 43741162699, 43906107824, 44070445803, 44234176627, 44397300286,
  44559816771, 44721726072, 44883028181, 45043723089, 45203810788, 45363291270, 45522164527, 45680430552, 45838089337, 45995140875,
  46151585159, 46307422182, 46462651937, 46617274419, 46771289621, 46924697537, 47077498161, 47229691487, 47381277510, 47532256224,
  47682627625, 47832391707, 47981548464, 48130097892, 48278039986, 48425374741, 48572102153, 48718222216, 48863734926, 49008640279,
  49152938269, 49296628892, 49439712143, 49582188018, 49724056511, 49865317618, 50005971333, 50146017652, 50285456569, 50424288079,
  50562512176, 50700128854, 50837138107, 50973539929, 51109334313, 51244521253, 51379100741, 51513072769, 51646437330, 51779194415,
  51911344015, 52042886121, 52173820722, 52304147809, 52433867370, 52562979393, 52691483866, 52819380776, 52946670108, 53073351848,
  53199425981, 53324892491, 53449751362, 53574002577, 53697646120, 53820681973, 53943110119, 54064930540, 54186143219, 54306748137,
  54426745277, 54546134621, 54664916150, 54783089847, 54900655694, 55017613673, 55133963766, 55249705956, 55364840227, 55479366561,
  55593284942, 55706595353, 55819297779, 55931392204, 56042878614, 56153756993, 56264027328, 56373689605, 56482743812, 56591189935,
  56699027963, 56806257884, 56912879688, 57018893365, 57124298905, 57229096300, 57333285541, 57436866622, 57539839535, 57642204275,
  57743960837, 57845109216, 57945649408, 58045581411, 58144905223, 58243620842, 58341728268, 58439227502, 58536118544, 58632401397,
  58728076064, 58823142548, 58917600854, 59011450987, 59104692953, 59197326760, 59289352415, 59380769927, 59471579306, 59561780562,
  59651373707, 59740358752, 59828735711, 59916504597, 60003665425, 60090218210, 60176162968, 60261499717, 60346228474, 60430349257,
  60513862086, 60596766981, 60679063963, 60760753053, 60841834274, 60922307648, 61002173199, 61081430951, 61160080929, 61238123159,
  61315557667, 61392384480, 61468603625, 61544215130, 61619219025, 61693615338, 61767404099, 61840585338, 61913159086, 61985125374,
  62056484233, 62127235696, 62197379795, 62266916562, 62335846030, 62404168232, 62471883202, 62538990973, 62605491579, 62671385054,
  62736671431, 62801350745, 62865423029, 62928888317, 62991746643, 63053998040, 63115642542, 63176680182, 63237110993, 63296935008,
  63356152259, 63414762777, 63472766595, 63530163742, 63586954250, 63643138148, 63698715465, 63753686229, 63808050467, 63861808206,
  63914959472, 63967504289, 64019442681, 64070774671, 64121500279, 64171619526, 64221132430, 64270039008, 64318339276, 64366033249,
  64413120938, 64459602355, 64505477508, 64550746405, 64595409050, 64639465446, 64682915594, 64725759492, 64767997136, 64809628519,
  64850653632, 64891072463, 64930884997, 64970091216, 65008691100, 65046684623, 65084071758, 65120852474, 65157026735, 65192594503,
  65227555734, 65261910382, 65295658394, 65328799714, 65361334280, 65393262027, 65424582882, 65455296768, 65485403602, 65514903294,
  65543795748, 65572080861, 65599758523, 65626828616, 65653291013, 65679145579, 65704392170, 65729030650, 65753060892, 65776482781,
  65799296214, 65821501097, 65843097342, 65864084872, 65884463616, 65904233512, 65923394505, 65941946549, 65959889603, 65977223635,
  65993948620, 66010064539, 66025571381, 66040469141, 66054757820, 66068437426, 66081507973, 66093969482, 66105821977, 66117065490,
  66127700058, 66137725724, 66147142537, 66155950551, 66164149825, 66171740423, 66178722413, 66185095869, 66190860868, 66196017492,
  66200565827, 66204505963, 66207837993, 66210562015, 66212678129, 66214186441, 66215087058, 66215380091, 66215065656, 66214143869,
  66212614851, 66210478725, 66207735615, 66204385652, 66200428966, 66195865690, 66190695957, 66184919904, 66178537669, 66171549391,
  66163955212, 66155755275, 66146949723, 66137538701, 66127522355, 66116900831, 66105674277, 66093842841, 66081406672, 66068365918,
  66054720728, 66040471250, 66025617634, 66010160028, 65994098580, 65977433437, 65960164746, 65942292654, 65923817305, 65904738844,
  65885057413, 65864773154, 65843886207, 65822396710, 65800304799, 65777610609, 65754314272, 65730415922, 65705915695, 65680813725,
  65655110142, 65628805073, 65601898641, 65574390967, 65546282167, 65517572354, 65488261638, 65458350127, 65427837923, 65396725123,
  65365011819, 65332698099, 65299784045, 65266269734, 65232155238, 65197440622, 65162125946, 65126211264, 65089696623, 65052582065,
  65014867624, 64976553327, 64937639198, 64898125252, 64858011496, 64817297931, 64775984549, 64734071333, 64691558259, 64648445293,
  64604732393, 64560419506, 64515506572, 64469993519, 64423880266, 64377166722, 64329852785, 64281938343, 64233423272, 64184307436,
  64134590689, 64084272870, 64033353807, 63981833314, 63929711193, 63876987231, 63823661201, 63769732861, 63715201955, 63660068211,
  63604331340, 63547991037, 63491046980, 63433498829, 63375346226, 63316588793, 63257226134, 63197257831, 63136683447, 63075502521,
  63013714572, 62951319093, 62888315553, 62824703396, 62760482039, 62695650870, 62630209249, 62564156506, 62497491938, 62430214810,
  62362324350, 62293819750, 62224700162, 62154964696, 62084612419, 62013642351, 61942053460, 61869844662, 61797014814, 61723562709,
  61649487072, 61574786552, 61499459713, 61423505024, 61346920846, 61269705408, 61191860142, 61113386461, 61034286123, 60954561034,
  60874212535, 60793241948, 60711650551, 60629439629, 60546610449, 60463164259, 60379102289, 60294425724, 60209135756, 60123233560,
  60036720291, 59949597086, 59861865037, 59773525191, 59684578629, 59595026468, 59504869698, 59414109262, 59322746194, 59230781484,
  59138216128, 59045051246, 58951287741, 58856926467, 58761968288, 58666414108, 58570264753, 58473521029, 58376183725, 58278253608,
  58179731428, 58080617944, 57980913896, 57880619975, 57779736851, 57678265206, 57576205702, 57473559044, 57370325853, 57266506636,
  57162101943, 57057112305, 56951538781, 56845381401, 56738640665, 56631317053, 56523411025, 56414923020, 56305853455, 56196202726,
  56085971208, 55975159220, 55863767094, 55751795140, 55639243646, 55526112879, 55412403082, 55298114441, 55183247154, 55067801398,
  54951777326, 54835175068, 54717994693, 54600236283, 54481899898, 54362985572, 54243493316, 54123423116, 54002774934, 53881548705,
  53759744298, 53637361599, 53514400466, 53390860732, 53266742202, 53142044656, 53016768361, 52890913986, 52764481128, 52637469444,
  52509878473, 52381707724, 52252956768, 52123625053, 51993711997, 51863217545, 51732141047, 51600481821, 51468239152, 51335412290,
  51202000452, 51068002821, 50933418644, 50798247030, 50662487052, 50526137746, 50389198215, 50251667416, 50113544266, 49974827753,
  49835516710, 49695610268, 49555107286, 49414006465, 49272306460, 49130005878, 48987103280, 48843597300, 48699486399, 48554768985,
  48409443414, 48263507987, 48116961083, 47969800889, 47822025533, 47673633083, 47524621745, 47374989564, 47224734213, 47073853617,
  46922345556, 46770207606, 46617437508, 46464032663, 46309990696, 46155308807, 45999984338, 45844014477, 45687396305, 45530126827,
  45372202923, 45213621341, 45054378736, 44894471644, 44733896478, 44572649531, 44410726928, 44248124792, 44084838944, 43920865041,
  43756198568, 43590834827, 43424768922, 43257995750, 43090509983, 42922306056, 42753378145, 42583720217, 42413325849, 42242188294,
  42070300448, 41897654814, 41724243465, 41550057998, 41375089478, 41199328399, 41022764536, 40845386894, 40667183582, 40488141659,
  40308246943, 40127483724, 39945834412, 39763279006, 39579793434, 39395920061, 39211657147, 39027064531, 38842169459, 38656877510,
  38471186881, 38285091483, 38098593741, 37911691796, 37724383768, 37536667756, 37348537453, 37159995310, 36971039366, 36781667640,
  36591878130, 36401664290, 36211019491, 36019950775, 35828465269, 35636542362, 35444175195, 35251380315, 35058150831, 34864489282,
  34670417358, 34475899282, 34280927911, 34085505737, 33889640187, 33693319056, 33496539915, 33299300294, 33101597716, 32903429661,
  32704798684, 32505702236, 32306132563, 32106087009, 31905568161, 31704573332, 31503110441, 31301166107, 31098721342, 30895784086,
  30692351454, 30488514140, 30284097840, 30079182837, 29873766117, 29667844623, 29461415257, 29254474878, 29047020302, 28839048298,
  28630549689, 28421527058, 28211977034, 28001896196, 27791281074, 27580128144, 27368427641, 27156182133, 26943387935, 26730041318,
  26516138469, 26301669063, 26086635655, 25871034276, 25654860867, 25438111315, 25220781440, 25002866994, 24784363657, 24565260110,
  24345558821, 24125255247, 23904344764, 23682822667, 23460684169, 23238012172, 23014875047, 22791091451, 22566670990, 22341593380,
  22115853114, 21889459973, 21662392863, 21434645984, 21206308446, 20977279049, 20747551607, 20517119835, 20285977289, 20054117406,
  19821533501, 19588235863, 19354200322, 19119419748, 18883886816, 18647612071, 18410569825, 18172752278, 17934170129, 17694796430,
  17454680363, 17213775059, 16972052251, 16729502923, 16486117785, 16241887328, 15996822650, 15750892827, 15504087564, 15256396306,
  15007808159, 14758334419, 14507941056, 14256616198, 14004347640, 13751157105, 13497015426, 13241857201, 12985722958, 12728586203,
  12470409800, 12211219586, 11950955377, 11689652572, 11427236749, 11163729082, 10899100750, 10633330900, 10366403590, 10098294512,
  9828978152, 9558435576, 9286643108, 9013576205, 8739211096, 8463515422, 8186485093, 7908064721, 7628222416, 7346924554,
  7064135329, 6779816469, 6493928109, 6206426601, 5917266416, 5626398104, 5333780092, 5039340376, 4743017000, 4444742756,
  4144443918, 3842039560, 3537440981, 3230549295, 2921258550, 2609437174, 2294943606, 1977614975, 1657260673, 1333656746,
  1006529385, 675543230, 340270653, 0]

private def c170_out : List Nat :=
[0, 281788881, 562977374, 843565451, 1123553083, 1402940242, 1681726899, 1959913026, 2237498594, 2514483575,
  2790867941, 3066651665, 3341834718, 3616417072, 3890398700, 4163779574, 4436559666, 4708738949, 4980317396, 5251294979,
  5521671672, 5791447447, 6060622277, 6329196136, 6597168997, 6864540833, 7131311618, 7397481325, 7663049928, 7928017401,
  8192383717, 8456148851, 8719312777, 8981875469, 9243836902, 9505197050, 9765955888, 10026113390, 10285669531, 10544624286,
  10802977630, 11060729539, 11317879988, 11574428952, 11830376406, 12085722326, 12340466688, 12594609468, 12848150642, 13101090186,
  13353428077, 13605164290, 13856298802, 14106831590, 14356762630, 14606091900, 14854819376, 15102945035, 15350468854, 15597390811,
  15843710883, 16089429048, 16334545283, 16579059566, 16822971875, 17066282188, 17308990483, 17551096738, 17792600931, 18033503041,
  18273803046, 18513500925, 18752596656, 18991090219, 19228981592, 19466270754, 19702957684, 19939042362, 20174524766, 20409404876,
  20643682671, 20877358131, 21110431235, 21342901963, 21574770295, 21806036210, 22036699688, 22266760709, 22496219253, 22725075300,
  22953328829, 23180979821, 23408028256, 23634474114, 23860317374, 24085558017, 24310196023, 24534231372, 24757664045, 24980494021,
  25202721281, 25424345805, 25645367573, 25865786565, 26085602761, 26304816142, 26523426688, 26741434380, 26958839197, 27175641120,
  27391840129, 27607436205, 27822429328, 28036819478, 28250606636, 28463790782, 28676371897, 28888349961, 29099724955, 29310496860,
  29520665656, 29730231323, 29939193843, 30147553196, 30355309363, 30562462325, 30769012063, 30974958558, 31180301791, 31385041744,
  31589178397, 31792711732, 31995641730, 32197968373, 32399691642, 32600811519, 32801327986, 33001241024, 33200550616, 33399256744,
  33597359389, 33794858535, 33991754163, 34188046257, 34383734799, 34578819771, 34773301157, 34967178940, 35160453104, 35353123631,
  35545190506, 35736653712, 35927513233, 36117769053, 36307421156, 36496469527, 36684914151, 36872755012, 37059992095, 37246625385,
  37432654868, 37618080529, 37802902354, 37987120329, 38170734441, 38353744675, 38536151018, 38717953457, 38899151979, 39079746571,
  39259737221, 39439123916, 39617906645, 39796085395, 39973660155, 40150630913, 40326997658, 40502760379, 40677919066, 40852473708,
  41026424295, 41199770816, 41372513262, 41544651624, 41716185892, 41887116057, 42057442111, 42227164045, 42396281850, 42564795519,
  42732705044, 42900010417, 43066711631, 43232808678, 43398301552, 43563190246, 43727474754, 43891155070, 44054231187, 44216703100,
  44378570804, 44539834293, 44700493561, 44860548604, 45019999418, 45178845998, 45337088339, 45494726437, 45651760289, 45808189891,
  45964015239, 46119236329, 46273853159, 46427865725, 46581274024, 46734078054, 46886277811, 47037873293, 47188864498, 47339251423,
  47489034066, 47638212425, 47786786497, 47934756281, 48082121774, 48228882974, 48375039879, 48520592487, 48665540797, 48809884806,
  48953624512, 49096759913, 49239291006, 49381217790, 49522540261, 49663258418, 49803372258, 49942881778, 50081786975, 50220087845,
  50357784386, 50494876593, 50631364463, 50767247992, 50902527175, 51037202007, 51171272482, 51304738596, 51437600342, 51569857713,
  51701510702, 51832559302, 51963003505, 52092843302, 52222078683, 52350709638, 52478736157, 52606158227, 52732975837, 52859188973,
  52984797621, 53109801767, 53234201397, 53357996495, 53481187045, 53603773032, 53725754439, 53847131250, 53967903449, 54088071018,
  54207633941, 54326592201, 54444945781, 54562694664, 54679838832, 54796378270, 54912312960, 55027642886, 55142368031, 55256488380,
  55370003917, 55482914626, 55595220492, 55706921500, 55818017635, 55928508884, 56038395233, 56147676669, 56256353179, 56364424751,
  56471891374, 56578753036, 56685009727, 56790661437, 56895708157, 57000149878, 57103986593, 57207218294, 57309844974, 57411866628,
  57513283250, 57614094836, 57714301382, 57813902884, 57912899341, 58011290751, 58109077114, 58206258429, 58302834698, 58398805921,
  58494172102, 58588933243, 58683089349, 58776640424, 58869586474, 58961927505, 59053663525, 59144794542, 59235320564, 59325241601,
  59414557664, 59503268763, 59591374911, 59678876121, 59765772406, 59852063780, 59937750259, 60022831859, 60107308596, 60191180487,
  60274447551, 60357109806, 60439167272, 60520619969, 60601467918, 60681711140, 60761349658, 60840383494, 60918812672, 60996637216,
  61073857151, 61150472501, 61226483293, 61301889553, 61376691308, 61450888586, 61524481414, 61597469821, 61669853836, 61741633488,
  61812808807, 61883379823, 61953346566, 62022709066, 62091467355, 62159621463, 62227171422, 62294117263, 62360459018, 62426196718,
  62491330395, 62555860080, 62619785805, 62683107602, 62745825502, 62807939536, 62869449735, 62930356130, 62990658751, 63050357629,
  63109452793, 63167944273, 63225832097, 63283116293, 63339796890, 63395873914, 63451347391, 63506217347, 63560483807, 63614146794,
  63667206331, 63719662440, 63771515142, 63822764456, 63873410400, 63923452992, 63972892247, 64021728179, 64069960801, 64117590124,
  64164616157, 64211038908, 64256858383, 64302074585, 64346687517, 64390697177, 64434103564, 64476906672, 64519106494, 64560703020,
  64601696237, 64642086130, 64681872680, 64721055866, 64759635664, 64797612046, 64834984980, 64871754432, 64907920363, 64943482731,
  64978441488, 65012796584, 65046547964, 65079695567, 65112239328, 65144179177, 65175515039, 65206246832, 65236374470, 65265897859,
  65294816899, 65323131483, 65350841498, 65377946821, 65404447322, 65430342862, 65455633292, 65480318473, 65504398274, 65527872576,
  65550741272, 65573004262, 65594661456, 65615712771, 65636158133, 65655997475, 65675230738, 65693857870, 65711878827, 65729293572,
  65746102076, 65762304315, 65777900273, 65792889940, 65807273313, 65821050394, 65834221193, 65846785725, 65858744011, 65870096077,
  65880841955, 65890981683, 65900515304, 65909442868, 65917764429, 65925480045, 65932589780, 65939093701, 65944991881, 65950284397,
  65954971328, 65959052759, 65962528779, 65965399479, 65967664955, 65969325306, 65970380635, 65970831047, 65970676651, 65969917559,
  65968553886, 65966585749, 65964013266, 65960836563, 65957055764, 65952670996, 65947682387, 65942090067, 65935894169, 65929094826,
  65921692174, 65913686350, 65905077491, 65895865737, 65886051227, 65875634102, 65864614504, 65852992574, 65840768455, 65827942289,
  65814514220, 65800484389, 65785852940, 65770620015, 65754785756, 65738350304, 65721313800, 65703676384, 65685438194, 65666599369,
  65647160045, 65627120358, 65606480441, 65585240426, 65563400443, 65540960621, 65517921086, 65494281964, 65470043386, 65445205479,
  65419768367, 65393732171, 65367097008, 65339862992, 65312030233, 65283598837, 65254568909, 65224940549, 65194713853, 65163888912,
  65132465812, 65100444634, 65067825453, 65034608341, 65000793362, 64966380576, 64931370036, 64895761789, 64859555877, 64822752334,
  64785351188, 64747352461, 64708756168, 64669562319, 64629770915, 64589381950, 64548395409, 64506811269, 64464629500, 64421850061,
  64378472903, 64334497968, 64289925188, 64244754486, 64198985774, 64152618954, 64105653918, 64058090547, 64009928711, 63961168268,
  63911809064, 63861850933, 63811293696, 63760137161, 63708381122, 63656025361, 63603069645, 63549513725, 63495357338, 63440600205,
  63385242032, 63329282507, 63272721302, 63215558070, 63157792447, 63099424048, 63040452471, 62980877291, 62920698065, 62859914326,
  62798525586, 62736531332, 62673931027, 62610724108, 62546909985, 62482488041, 62417457629, 62351818072, 62285568662, 62218708656,
  62151237277, 62083153710, 62014457101, 61945146554, 61875221129, 61804679839, 61733521648, 61661745464, 61589350138, 61516334457,
  61442697139, 61368436827, 61293552079, 61218041358, 61141903019, 61065135284, 60987739574, 60909717292, 60831070184, 60751800146,
  60671908509, 60591396583, 60510265636, 60428516943, 60346151760, 60263171324, 60179576855, 60095369528, 60010550525, 59925121010,
  59839082128, 59752435007, 59665180728, 59577320328, 59488854879, 59399785488, 59310113135, 59219838753, 59128963367, 59037487957,
  58945413510, 58852741137, 58759471730, 58665606134, 58571145205, 58476089836, 58380440845, 58284199029, 58187365167, 58089940018,
  57991924322, 57893318830, 57794124273, 57694341332, 57593970669, 57493012958, 57391468852, 57289339046, 57186624154, 57083324675,
  56979441149, 56874974099, 56769924576, 56664292601, 56558078667, 56451283245, 56343906787, 56235949723, 56127412463, 56018295395,
  55908598885, 55798323245, 55687468799, 55576035849, 55464024676, 55351435538, 55238268671, 55124524253, 55010202475, 54895303506,
  54779827491, 54663774553, 54547144753, 54429938167, 54312154847, 54193794820, 54074858089, 53955344633, 53835254406, 53714587337,
  53593343288, 53471522137, 53349123736, 53226147911, 53102594460, 52978463156, 52853754259, 52728468431, 52602605263, 52476164404,
  52349145387, 52221547715, 52093370952, 51964614540, 51835277889, 51705360938, 51574863031, 51443783479, 51312121561, 51179876521,
  51047047570, 50913633883, 50779634702, 50645049130, 50509876234, 50374115044, 50237764656, 50100824021, 49963292051, 49825167726,
  49686449875, 49547137623, 49407229823, 49266725169, 49125622311, 48983919851, 48841616343, 48698710416, 48555200525, 48411085072,
  48266362408, 48121030829, 47975088708, 47828534226, 47681365506, 47533580610, 47385177739, 47236154934, 47086509861, 46936240439,
  46785344444, 46633819447, 46481663183, 46328873048, 46175446662, 46021381220, 45866674059, 45711322361, 45555323203, 45398673585,
  45241370381, 45083410334, 44924790096, 44765506197, 44605555045, 44444932928, 44283635966, 44121660278, 43959001679, 43795655823,
  43631618190, 43466884076, 43301448581, 43135306598, 42968452794, 42800881599, 42632587185, 42463563514, 42293804160, 42123302371,
  41952051037, 41780042659, 41607269304, 41433722565, 41259393502, 41084272605, 40908349646, 40731613624, 40554052645, 40375653764,
  40196402794, 40016284021, 39835279851, 39653370279, 39470531229, 39287304378, 39103687986, 38919741892, 38735493342, 38550847915,
  38365803808, 38180354932, 37994503712, 37808248289, 37621586783, 37434517293, 37247033512, 37059137891, 36870828469, 36682103265,
  36492960277, 36303392959, 36113394682, 35922972488, 35732133504, 35540857119, 35349136474, 35156988116, 34964405154, 34771390127,
  34577964725, 34384093171, 34189768322, 33994992670, 33799773642, 33604099033, 33407966413, 33211373314, 33014317258, 32816795725,
  32618811270, 32420361343, 32221438191, 32022039158, 31822166832, 31621818525, 31421002156, 31219704344, 31017906101, 30815615367,
  30612829257, 30409638465, 30205868687, 30001600206, 29796830007, 29591555035, 29385772191, 29179478334, 28972670279, 28765344797,
  28557492710, 28349116601, 28140213099, 27930778783, 27720810183, 27510303775, 27299249794, 27087650808, 26875503132, 26662803037,
  26449546710, 26235723826, 26021336940, 25806382083, 25590855196, 25374752166, 25158068813, 24940800889, 24722944074, 24504487049,
  24285432282, 24065775230, 23845511269, 23624635694, 23403143718, 23181118243, 22958627640, 22735490566, 22511716627, 22287285538,
  22062191794, 21836445175, 21610024587, 21382924229, 21155233213, 20926850338, 20697769417, 20467984167, 20237488143, 20006274782,
  19774337399, 19541686283, 19308297264, 19074163212, 18839276802, 18603648579, 18367252855, 18130081830, 17892146203, 17653419026,
  17413949481, 17173690699, 16932614413, 16690711607, 16447972991, 16204389056, 15959970900, 15714687599, 15468528858, 15221484122,
  14973542497, 14724715279, 14474968438, 14224290102, 13972668065, 13720124052, 13466628895, 13212117191, 12956629470, 12700139237,
  12442609356, 12184065664, 11924447977, 11663791694, 11402022393, 11139161248, 10875179438, 10610056110, 10343775322, 10076312766,
  9807642928, 9537746874, 9266600928, 8994180547, 8720461960, 8445412808, 8169029000, 7891255150, 7612059367, 7331408027,
  7049265324, 6765592986, 6480351148, 6193496162, 5904982499, 5614760709, 5322789219, 5028996025, 4733319171, 4435691449,
  4136039133, 3834281297, 3530329240, 3224084076, 2915439853, 2604264999, 2290417953, 1973735844, 1654028063, 1331070658,
  1004589819, 674250186, 339624131, 0]

private def c171_out : List Nat :=
[0, 279566570, 558536736, 836910480, 1114687785, 1391868634, 1668453009, 1944440894, 2219832271, 2494627123,
  2768825434, 3042427187, 3315432364, 3587840949, 3859652926, 4130868277, 4401486986, 4671509037, 4940934413, 5209763098,
  5477995075, 5745630328, 6012668841, 6279110598, 6544955582, 6810203778, 7074855170, 7338909742, 7602367478, 7865228362,
  8127492379, 8389159513, 8650229748, 8910703069, 9170579461, 9429858909, 9688541397, 9946626910, 10204115433, 10461006951,
  10717301449, 10972998912, 11228099325, 11482602674, 11736508944, 11989818120, 12242530188, 12494645134, 12746162943, 12997083601,
  13247407093, 13497133406, 13746262525, 13994794437, 14242729128, 14490066583, 14736806789, 14982949732, 15228495399, 15473443776,
  15717794849, 15961548605, 16204705031, 16447264113, 16689225838, 16930590193, 17171357165, 17411526740, 17651098905, 17890073648,
  18128450955, 18366230814, 18603413211, 18839998134, 19075985570, 19311375506, 19546167930, 19780362829, 20013960190, 20246960000,
  20479362247, 20711166918, 20942374000, 21172983481, 21402995348, 21632409588, 21861226189, 22089445138, 22317066422, 22544090029,
  22770515946, 22996344160, 23221574658, 23446207428, 23670242456, 23893679730, 24116519237, 24338760964, 24560404898, 24781451026,
  25001899335, 25221749811, 25441002442, 25659657215, 25877714116, 26095173132, 26312034250, 26528297457, 26743962740, 26959030085,
  27173499479, 27387370909, 27600644361, 27813319822, 28025397279, 28236876719, 28447758128, 28658041493, 28867726800, 29076814036,
  29285303188, 29493194243, 29700487187, 29907182007, 30113278690, 30318777223, 30523677592, 30727979785, 30931683788, 31134789589,
  31337297174, 31539206530, 31740517645, 31941230506, 32141345100, 32340861414, 32539779436, 32738099153, 32935820553, 33132943623,
  33329468352, 33525394727, 33720722736, 33915452367, 34109583608, 34303116447, 34496050873, 34688386874, 34880124439, 35071263556,
  35261804215, 35451746404, 35641090112, 35829835329, 36017982044, 36205530247, 36392479927, 36578831074, 36764583678, 36949737730,
  37134293219, 37318250136, 37501608472, 37684368218, 37866529364, 38048091902, 38229055823, 38409421118, 38589187780, 38768355800,
  38946925170, 39124895882, 39302267929, 39479041304, 39655215999, 39830792007, 40005769322, 40180147937, 40353927845, 40527109040,
  40699691517, 40871675269, 41043060291, 41213846577, 41384034123, 41553622923, 41722612972, 41891004266, 42058796800, 42225990570,
  42392585572, 42558581802, 42723979256, 42888777931, 43052977824, 43216578931, 43379581249, 43541984776, 43703789509, 43864995445,
  44025602582, 44185610918, 44345020451, 44503831179, 44662043100, 44819656213, 44976670516, 45133086008, 45288902687, 45444120553,
  45598739604, 45752759839, 45906181258, 46059003859, 46211227642, 46362852606, 46513878751, 46664306076, 46814134581, 46963364264,
  47111995126, 47260027165, 47407460382, 47554294775, 47700530344, 47846167088, 47991205007, 48135644099, 48279484363, 48422725799,
  48565368405, 48707412179, 48848857121, 48989703228, 49129950498, 49269598929, 49408648518, 49547099263, 49684951161, 49822204208,
  49958858400, 50094913734, 50230370205, 50365227807, 50499486536, 50633146385, 50766207348, 50898669418, 51030532587, 51161796847,
  51292462190, 51422528605, 51551996082, 51680864610, 51809134176, 51936804768, 52063876373, 52190348977, 52316222565, 52441497122,
  52566172633, 52690249082, 52813726453, 52936604729, 53058883895, 53180563933, 53301644827, 53422126559, 53542009113, 53661292471,
  53779976617, 53898061533, 54015547203, 54132433609, 54248720736, 54364408566, 54479497084, 54593986273, 54707876118, 54821166604,
  54933857716, 55045949439, 55157441758, 55268334660, 55378628132, 55488322161, 55597416734, 55705911839, 55813807465, 55921103601,
  56027800237, 56133897364, 56239394972, 56344293053, 56448591599, 56552290603, 56655390058, 56757889959, 56859790300, 56961091077,
  57061792286, 57161893925, 57261395991, 57360298482, 57458601398, 57556304738, 57653408503, 57749912695, 57845817316, 57941122369,
  58035827857, 58129933785, 58223440158, 58316346983, 58408654266, 58500362014, 58591470236, 58681978941, 58771888138, 58861197838,
  58949908053, 59038018794, 59125530074, 59212441907, 59298754306, 59384467287, 59469580865, 59554095056, 59638009877, 59721325346,
  59804041481, 59886158301, 59967675825, 60048594073, 60128913066, 60208632825, 60287753372, 60366274729, 60444196919, 60521519965,
  60598243892, 60674368724, 60749894486, 60824821203, 60899148901, 60972877606, 61046007345, 61118538144, 61190470031, 61261803033,
  61332537178, 61402672494, 61472209008, 61541146749, 61609485746, 61677226026, 61744367619, 61810910552, 61876854854, 61942200554,
  62006947679, 62071096258, 62134646318, 62197597887, 62259950992, 62321705661, 62382861920, 62443419795, 62503379312, 62562740496,
  62621503371, 62679667962, 62737234292, 62794202383, 62850572257, 62906343935, 62961517437, 63016092782, 63070069988, 63123449072,
  63176230049, 63228412934, 63279997740, 63330984478, 63381373159, 63431163791, 63480356382, 63528950937, 63576947459, 63624345951,
  63671146412, 63717348839, 63762953229, 63807959575, 63852367867, 63896178094, 63939390243, 63982004296, 64024020235, 64065438036,
  64106257675, 64146479123, 64186102348, 64225127315, 64263553985, 64301382316, 64338612261, 64375243770, 64411276787, 64446711254,
  64481547107, 64515784277, 64549422690, 64582462267, 64614902923, 64646744568, 64677987105, 64708630431, 64738674436, 64768119002,
  64796964004, 64825209309, 64852854774, 64879900249, 64906345590, 64932190664, 64957435346, 64982079523, 65006123091, 65029565956,
  65052408032, 65074649240, 65096289509, 65117328775, 65137766983, 65157604084, 65176840035, 65195474803, 65213508359, 65230940681,
  65247771755, 65264001572, 65279630129, 65294657430, 65309083485, 65322908308, 65336131920, 65348754347, 65360775621, 65372195778,
  65383014861, 65393232918, 65402850002, 65411866169, 65420281480, 65428096001, 65435309802, 65441922957, 65447935544, 65453347644,
  65458159342, 65462370727, 65465981891, 65468992929, 65471403940, 65473215025, 65474426289, 65475037840, 65475049788, 65474462245,
  65473275326, 65471489150, 65469103837, 65466119508, 65462536285, 65458354294, 65453573661, 65448194514, 65442216983, 65435641198,
  65428467291, 65420695395, 65412325643, 65403358169, 65393793108, 65383630596, 65372870768, 65361513759, 65349559705, 65337008742,
  65323861005, 65310116630, 65295775750, 65280838500, 65265305013, 65249175421, 65232449855, 65215128445, 65197211320, 65178698608,
  65159590434, 65139886922, 65119588194, 65098694370, 65077205568, 65055121907, 65032443509, 65009170492, 64985302972, 64960841061,
  64935784868, 64910134498, 64883890053, 64857051629, 64829619323, 64801593227, 64772973428, 64743760008, 64713953045, 64683552611,
  64652558773, 64620971593, 64588791127, 64556017426, 64522650534, 64488690490, 64454137327, 64418991070, 64383251740, 64346919348,
  64309993903, 64272475405, 64234363846, 64195659212, 64156361480, 64116470619, 64075986589, 64034909342, 63993238820, 63950974957,
  63908117677, 63864666895, 63820622515, 63775984431, 63730752527, 63684926676, 63638506740, 63591492570, 63543884005, 63495680871,
  63446882981, 63397490136, 63347502124, 63296918719, 63245739680, 63193964752, 63141593666, 63088626137, 63035061863, 62980900527,
  62926141794, 62870785311, 62814830708, 62758277596, 62701125565, 62643374187, 62585023012, 62526071570, 62466519367, 62406365886,
  62345610585, 62284252898, 62222292231, 62159727963, 62096559445, 62032785996, 61968406905, 61903421428, 61837828785, 61771628160,
  61704818698, 61637399502, 61569369632, 61500728101, 61431473873, 61361605857, 61291122907, 61220023812, 61148307293, 61075971997,
  61003016487, 60929439232, 60855238593, 60780412801, 60704963255, 60628891334, 60552198400, 60474886156, 60396956455, 60318410587,
  60239249825, 60159475396, 60079088537, 59998090466, 59916482382, 59834265466, 59751440856, 59668009698, 59583973118, 59499332226,
  59414088112, 59328241823, 59241794360, 59154746759, 59067100093, 58978855307, 58890013301, 58800575066, 58710541547, 58619913699,
  58528692597, 58436879102, 58344474027, 58251478196, 58157892470, 58063717635, 57968954457, 57873603685, 57777666047, 57681142253,
  57584033023, 57486339059, 57388061014, 57289199520, 57189755221, 57089728742, 56989120750, 56887931830, 56786162454, 56683813135,
  56580884368, 56477377176, 56373291555, 56268627971, 56163386870, 56057568677, 55951173797, 55844202615, 55736655493, 55628532774,
  55519834744, 55410561703, 55300713929, 55190291680, 55079295190, 54967724673, 54855580283, 54742862189, 54629570537, 54515705451,
  54401267031, 54286255318, 54170670365, 54054512203, 53937780839, 53820476256, 53702598413, 53584147243, 53465122655, 53345524493,
  53225352615, 53104606854, 52983287017, 52861392885, 52738924211, 52615881235, 52492264596, 52368073868, 52243308684, 52117968560,
  51992052984, 51865561502, 51738493541, 51610848497, 51482626291, 51353826252, 51224447677, 51094489830, 50963951942, 50832833211,
  50701132799, 50568849933, 50435983705, 50302533170, 50168497344, 50033875312, 49898666014, 49762868351, 49626481292, 49489503654,
  49351934550, 49213772823, 49075017159, 48935666197, 48795718531, 48655172706, 48514027343, 48372280888, 48229931736, 48086978231,
  47943418662, 47799251395, 47654474605, 47509086410, 47363084866, 47216468169, 47069234353, 46921381083, 46772906273, 46623807696,
  46474082920, 46323729678, 46172745364, 46021127595, 45868873567, 45715980616, 45562445924, 45408266569, 45253439552, 45097961749,
  44941829906, 44785040677, 44627590597, 44469476078, 44310693414, 44151238731, 43991108153, 43830297505, 43668802448, 43506618472,
  43343740885, 43180164798, 43015885117, 42850896523, 42685193462, 42518770123, 42351620487, 42183738147, 42015116372, 41845748078,
  41675625791, 41504741607, 41333087151, 41160653516, 40987431230, 40813410106, 40638579188, 40462926633, 40286439551, 40109103819,
  39930903796, 39751821969, 39571838429, 39390929220, 39209633941, 39027950861, 38845878240, 38663475917, 38480771138, 38297669482,
  38114169146, 37930264041, 37745956592, 37561244940, 37376127205, 37190601486, 37004661476, 36818309626, 36631543975, 36444362542,
  36256763325, 36068739778, 35880285272, 35691406849, 35502111636, 35312379022, 35122202148, 34931597561, 34740558370, 34549087114,
  34357205482, 34164877699, 33972096621, 33778864740, 33585189483, 33391058645, 33196469796, 33001420468, 32805908183, 32609930421,
  32413489737, 32216583581, 32019204200, 31821348938, 31623020383, 31424215847, 31224943249, 31025189208, 30824934736, 30624187773,
  30422945434, 30221298413, 30019072406, 29816347696, 29613121268, 29409390067, 29205150994, 29000400908, 28795136624, 28589354913,
  28383046596, 28176214258, 27968854527, 27760963982, 27552539153, 27343576516, 27134066305, 26924011090, 26713407185, 26502250861,
  26290538305, 26078259192, 25865416077, 25652004991, 25438021875, 25223462616, 25008323034, 24792598881, 24576285837, 24359372583,
  24141861587, 23923748306, 23705028116, 23485696312, 23265748107, 23045266402, 22824319570, 22602726267, 22380496099, 22157608781,
  21934058808, 21709855960, 21484979143, 21259422556, 21033275311, 20806436207, 20578899057, 20350657578, 20121705325, 19892035735,
  19661642123, 19430534778, 19198689530, 18966099249, 18732756610, 18498672158, 18263820205, 18028192951, 17791801095, 17554617689,
  17316691915, 17077976904, 16838444389, 16598085354, 16356890509, 16114850345, 15871975960, 15628236430, 15383621460, 15138120495,
  14891722641, 14644439194, 14396236124, 14147101559, 13897023293, 13646023051, 13394071665, 13141103732, 12887159781, 12632213319,
  12376227209, 12119227288, 11861153372, 11602040860, 11341815330, 11080497956, 10818059917, 10554480360, 10289743342, 10023824557,
  9756698490, 9488346206, 9218744031, 8947867421, 8675692605, 8402187224, 8127347187, 7851117108, 7573465096, 7294357527,
  7013758595, 6731630028, 6447931960, 6162620744, 5875650852, 5586972833, 5296545114, 5004295691, 4710162608, 4414078657,
  4115970112, 3815756047, 3513347761, 3208646367, 2901545915, 2591914832, 2279611556, 1964473218, 1646309208, 1324895574,
  999958506, 671162644, 338080360, 0]

private def c172_out : List Nat :=
[0, 278736049, 556877794, 834425217, 1111378298, 1387737018, 1663501359, 1938671301, 2213246826, 2487227915,
  2760614549, 3033406709, 3305604377, 3577207535, 3848216164, 4118630246, 4388449762, 4657674695, 4926305026, 5194340737,
  5461781810, 5728628228, 5994879972, 6260537025, 6525599369, 6790066987, 7053939861, 7317217974, 7579901308, 7841989847,
  8103483573, 8364382469, 8624686518, 8884395703, 9143510007, 9402029414, 9659953907, 9917283470, 10174018085, 10430157737,
  10685702409, 10940652085, 11195006749, 11448766385, 11701930977, 11954500509, 12206474965, 12457854330, 12708638588, 12958827723,
  13208421720, 13457420563, 13705824237, 13953632727, 14200846018, 14447464095, 14693486942, 14938914545, 15183746889, 15427983959,
  15671625740, 15914672218, 16157123379, 16398979207, 16640239689, 16880904810, 17120974555, 17360448911, 17599327863, 17837611397,
  18075299499, 18312392155, 18548889351, 18784791073, 19020097307, 19254808039, 19488923255, 19722442942, 19955367086, 20187695673,
  20419428689, 20650566120, 20881107953, 21111054174, 21340404769, 21569159725, 21797319027, 22024882662, 22251850617, 22478222877,
  22703999429, 22929180258, 23153765351, 23377754694, 23601148273, 23823946074, 24046148084, 24267754288, 24488764672, 24709179222,
  24928997925, 25148220766, 25366847731, 25584878806, 25802313977, 26019153230, 26235396551, 26451043925, 26666095339, 26880550778,
  27094410228, 27307673675, 27520341104, 27732412502, 27943887854, 28154767147, 28365050366, 28574737497, 28783828526, 28992323439,
  29200222221, 29407524859, 29614231339, 29820341647, 30025855769, 30230773691, 30435095399, 30638820879, 30841950118, 31044483102,
  31246419817, 31447760250, 31648504387, 31848652215, 32048203720, 32247158890, 32445517711, 32643280170, 32840446254, 33037015950,
  33232989245, 33428366127, 33623146583, 33817330601, 34010918168, 34203909272, 34396303901, 34588102043, 34779303686, 34969908819,
  35159917429, 35349329506, 35538145038, 35726364014, 35913986422, 36101012252, 36287441494, 36473274136, 36658510169, 36843149582,
  37027192365, 37210638508, 37393488002, 37575740836, 37757397002, 37938456490, 38118919292, 38298785398, 38478054800, 38656727489,
  38834803458, 39012282698, 39189165201, 39365450959, 39541139965, 39716232212, 39890727692, 40064626399, 40237928326, 40410633466,
  40582741813, 40754253361, 40925168104, 41095486036, 41265207151, 41434331444, 41602858910, 41770789544, 41938123341, 42104860297,
  42271000407, 42436543666, 42601490071, 42765839618, 42929592303, 43092748122, 43255307072, 43417269150, 43578634352, 43739402676,
  43899574118, 44059148676, 44218126348, 44376507131, 44534291023, 44691478022, 44848068125, 45004061331, 45159457637, 45314257042,
  45468459545, 45622065143, 45775073835, 45927485620, 46079300496, 46230518462, 46381139516, 46531163657, 46680590883, 46829421193,
  46977654585, 47125291058, 47272330611, 47418773242, 47564618949, 47709867731, 47854519585, 47998574510, 48142032503, 48284893562,
  48427157685, 48568824869, 48709895111, 48850368408, 48990244757, 49129524153, 49268206593, 49406292073, 49543780588, 49680672133,
  49816966702, 49952664290, 50087764890, 50222268496, 50356175100, 50489484694, 50622197270, 50754312819, 50885831331, 51016752795,
  51147077200, 51276804533, 51405934782, 51534467934, 51662403974, 51789742887, 51916484658, 52042629271, 52168176709, 52293126957,
  52417479997, 52541235812, 52664394385, 52786955698, 52908919733, 53030286472, 53151055898, 53271227992, 53390802737, 53509780114,
  53628160106, 53745942695, 53863127863, 53979715593, 54095705868, 54211098671, 54325893985, 54440091794, 54553692082, 54666694833,
  54779100032, 54890907664, 55002117714, 55112730169, 55222745014, 55332162237, 55440981826, 55549203768, 55656828052, 55763854667,
  55870283603, 55976114850, 56081348399, 56185984241, 56290022369, 56393462776, 56496305455, 56598550400, 56700197607, 56801247071,
  56901698788, 57001552755, 57100808970, 57199467431, 57297528138, 57394991090, 57491856289, 57588123735, 57683793431, 57778865380,
  57873339585, 57967216051, 58060494782, 58153175785, 58245259066, 58336744633, 58427632494, 58517922657, 58607615132, 58696709929,
  58785207060, 58873106535, 58960408368, 59047112571, 59133219158, 59218728143, 59303639541, 59387953368, 59471669640, 59554788374,
  59637309588, 59719233299, 59800559526, 59881288289, 59961419607, 60040953500, 60119889989, 60198229096, 60275970843, 60353115252,
  60429662346, 60505612148, 60580964681, 60655719970, 60729878039, 60803438912, 60876402615, 60948769173, 61020538612, 61091710957,
  61162286234, 61232264468, 61301645686, 61370429915, 61438617180, 61506207507, 61573200923, 61639597453, 61705397124, 61770599961,
  61835205990, 61899215236, 61962627724, 62025443479, 62087662524, 62149284884, 62210310583, 62270739643, 62330572086, 62389807934,
  62448447208, 62506489928, 62563936113, 62620785782, 62677038953, 62732695642, 62787755865, 62842219636, 62896086969, 62949357876,
  63002032367, 63054110452, 63105592139, 63156477435, 63206766344, 63256458869, 63305555012, 63354054772, 63401958147, 63449265132,
  63495975721, 63542089904, 63587607671, 63632529008, 63676853899, 63720582325, 63763714265, 63806249694, 63848188585, 63889530908,
  63930276628, 63970425709, 64009978110, 64048933786, 64087292689, 64125054767, 64162219963, 64198788216, 64234759461, 64270133627,
  64304910639, 64339090417, 64372672874, 64405657918, 64438045451, 64469835368, 64501027558, 64531621902, 64561618274, 64591016540,
  64619816557, 64648018173, 64675621243, 64702625634, 64729031219, 64754837882, 64780045520, 64804654036, 64828663342, 64852073358,
  64874884010, 64897095233, 64918706968, 64939719165, 64960131779, 64979944772, 64999158114, 65017771781, 65035785755, 65053200025,
  65070014584, 65086229433, 65101844579, 65116860033, 65131275812, 65145091939, 65158308442, 65170925354, 65182942714, 65194360566,
  65205178959, 65215397945, 65225017582, 65234037932, 65242459060, 65250281037, 65257503935, 65264127832, 65270152809, 65275578950,
  65280406343, 65284635079, 65288265252, 65291296959, 65293730300, 65295565379, 65296802301, 65297441173, 65297482105, 65296925213,
  65295770611, 65294018415, 65291668743, 65288721716, 65285177455, 65281036084, 65276297727, 65270962510, 65265030560, 65258502004,
  65251376971, 65243655591, 65235337993, 65226424308, 65216914666, 65206809198, 65196108035, 65184811308, 65172919147, 65160431682,
  65147349043, 65133671358, 65119398756, 65104531365, 65089069311, 65073012719, 65056361713, 65039116416, 65021276948, 65002843429,
  64983815976, 64964194705, 64943979729, 64923171162, 64901769121, 64879773720, 64857185070, 64834003279, 64810228451, 64785860687,
  64760900083, 64735346733, 64709200728, 64682462156, 64655131100, 64627207638, 64598691843, 64569583783, 64539883522, 64509591117,
  64478706621, 64447230080, 64415161535, 64382501022, 64349248569, 64315404199, 64280967927, 64245939764, 64210319713, 64174107771,
  64137303929, 64099908168, 64061920463, 64023340779, 63984169073, 63944405295, 63904049386, 63863101276, 63821560886, 63779428129,
  63736702907, 63693385113, 63649474627, 63604971322, 63559875058, 63514185684, 63467903037, 63421026942, 63373557211, 63325493645,
  63276836029, 63227584138, 63177737730, 63127296549, 63076260326, 63024628775, 62972401596, 62919578470, 62866159064, 62812143025,
  62757529984, 62702319552, 62646511321, 62590104864, 62533099734, 62475495461, 62417291553, 62358487496, 62299082751, 62239076754,
  62178468914, 62117258614, 62055445208, 61993028020, 61930006343, 61866379437, 61802146527, 61737306803, 61671859415, 61605803472,
  61539138042, 61471862144, 61403974750, 61335474778, 61266361089, 61196632483, 61126287692, 61055325373, 60983744100, 60911542356,
  60838718516, 60765270827, 60691200681, 60616509452, 60541198497, 60465269153, 60388723100, 60311562164, 60233787613, 60155400696,
  60076402621, 59996794601, 59916577832, 59835753493, 59754322745, 59672286704, 59589646495, 59506403224, 59422557981, 59338111836,
  59253065816, 59167420904, 59081178116, 58994338505, 58906902998, 58818872477, 58730247914, 58641030237, 58551220381, 58460819404,
  58369828148, 58278247410, 58186077996, 58093320751, 57999976444, 57906045825, 57811529626, 57716428560, 57620743321, 57524474613,
  57427623123, 57330189488, 57232174325, 57133578264, 57034401915, 56934645930, 56834310880, 56733397223, 56631905459, 56529836069,
  56427190058, 56323967413, 56220168587, 56115794013, 56010844103, 55905319250, 55799219825, 55692546179, 55585298643, 55477477491,
  55369083012, 55260115473, 55150575119, 55040462175, 54929776842, 54818519265, 54706689603, 54594287991, 54481314543, 54367769350,
  54253652441, 54138963862, 54023703634, 53907871755, 53791468199, 53674492915, 53556945829, 53438826842, 53320135789, 53200872520,
  53081036861, 52960628611, 52839647544, 52718093405, 52595966425, 52473267231, 52349995390, 52226150529, 52101732159, 51976739762,
  51851172879, 51725030932, 51598313312, 51471019932, 51343150117, 51214703160, 51085678321, 50956074828, 50825891875, 50695128621,
  50563784290, 50431857971, 50299348715, 50166255538, 50032577522, 49898313604, 49763462684, 49628023729, 49491995555, 49355377273,
  49218167724, 49080365594, 48941969522, 48802978102, 48663389880, 48523203476, 48382417339, 48241029865, 48099039399, 47956444233,
  47813242733, 47669433078, 47525013388, 47379981723, 47234336281, 47088075100, 46941195850, 46793696450, 46645574677, 46496828105,
  46347454473, 46197451181, 46046815853, 45895545692, 45743638040, 45591090089, 45437898925, 45284061558, 45129574874, 44974435629,
  44818640488, 44662185997, 44505068580, 44347284544, 44188830029, 44029701173, 43869893815, 43709403633, 43548226134, 43386356644,
  43223790292, 43060522005, 42896546486, 42731858202, 42566451367, 42400319986, 42233457679, 42065857745, 41897513130, 41728416393,
  41558559665, 41387934608, 41216532356, 41044343481, 40871357842, 40697564536, 40522951776, 40347506735, 40171215358, 39994062081,
  39816029481, 39637097748, 39457243052, 39277003991, 39096378861, 38915365930, 38733963458, 38552231284, 38370196653, 38187765145,
  38004934957, 37821700000, 37638062700, 37454021197, 37269573610, 37084718039, 36899448177, 36713766475, 36527670973, 36341159688,
  36154230619, 35966877221, 35779092863, 35590884589, 35402259525, 35213197059, 35023690333, 34833755895, 34643386852, 34452585744,
  34261374261, 34069716627, 33877605698, 33685043965, 33492038857, 33298578168, 33104659468, 32910280288, 32715438151, 32520130538,
  32324360002, 32128123995, 31931414763, 31734229650, 31536571244, 31338436856, 31139834407, 30940750514, 30741166190, 30541089375,
  30340517185, 30139540312, 29937984453, 29735929891, 29533373612, 29330312559, 29126743635, 28922663698, 28718069563, 28512958000,
  28307319832, 28101157642, 27894468059, 27687247662, 27479492981, 27271200492, 27062360430, 26852975363, 26643041606, 26432555430,
  26221513023, 26009904058, 25797731091, 25584990153, 25371677185, 25157788074, 24943318640, 24728264636, 24512621741, 24296378635,
  24079537787, 23862094654, 23644044612, 23425382956, 23206104900, 22986293344, 22766016661, 22545093506, 22323533486, 22101316317,
  21878436492, 21654903792, 21430697123, 21205810685, 20980333588, 20754164633, 20527297632, 20299726302, 20071444198, 19842444757,
  19612721293, 19382284097, 19151108997, 18919188864, 18686516373, 18453102070, 18218920265, 17983963159, 17748241451, 17511728193,
  17274472567, 17036427704, 16797565337, 16557876450, 16317351753, 16075981738, 15833777502, 15590708120, 15346763298, 15101932482,
  14856204776, 14609591477, 14362058555, 14113594138, 13864186021, 13613855928, 13362574690, 13110276906, 12857003104, 12602726790,
  12347410829, 12091081056, 11833677288, 11575234924, 11315679542, 11055032316, 10793264425, 10530355016, 10266288147, 10001039510,
  9734583592, 9466901457, 9197969430, 8927762968, 8656258301, 8383423068, 8109253180, 7833693249, 7556711385, 7278273964,
  6998345180, 6716886761, 6433858842, 6149217775, 5862918032, 5574910161, 5285152590, 4993573316, 4700110381, 4404696578,
  4107258181, 3807714264, 3505976126, 3201944881, 2895514577, 2586553643, 2274920516, 1960452326, 1642958465, 1322214979,
  997948060, 669822347, 337410212, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 933 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 803 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117202434 118110980 1000000 tailC_130_1024 803 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 717690197845 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    717690197845 * 908546 ^ 250 ≤ 28 * 1000000 ^ 250 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 28 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 933, (runPrimalTours 933 130 1024 250 (gsInitList180 933)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 933) (b := 130) (epsP := 1024) (s_sub_b := 803) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117202434) (bp := 118110980) (p := 908546) (q := 1000000)
    (D := 1000000000) (A := 717690197845) (B := 28) (t := 250)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 933 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 764) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 933 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 763) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 933 170 44000 2 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 763) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 933 170 44000 16 c169_out = c170_out := by
  have ha0 : runPrimalTours 933 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 933 170 44000 16 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 933 170 44000 t c169_out) (show (16 : Nat) = 14 + 2 from rfl)).trans
      ((runPrimalTours_add 933 170 44000 14 2 c169_out).trans
        ((congrArg (runPrimalTours 933 170 44000 2) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 933 171 44000 5 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 762) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_all : runPrimalTours 933 172 44000 2 c171_out = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 761) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 933 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 933 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) = 277608925 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 933 W14_D_FIN W14_EPS_172 (runCone 933 w14OuterCone c172_out) = 277608925 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 277608925 D24 (39182150 * 39182150) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 933 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 933 933 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 933 933 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 933, (gsSchedUQ24_180 933 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 933 w14OuterStages = (runPrimalTours 933 172 W14_EPS_172 2 (runPrimalTours 933 171 W14_EPS_172 5 (runPrimalTours 933 170 W14_EPS_172 16 (runPrimalTours 933 169 W14_EPS_172 3 (runPrimalTours 933 130 W14_EPS_PRE 250 (gsInitList180 933)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 933 w14OuterStages = (runPrimalTours 933 172 44000 2 (runPrimalTours 933 171 44000 5 (runPrimalTours 933 170 44000 16 (runPrimalTours 933 169 44000 3 (runPrimalTours 933 130 1024 250 (gsInitList180 933)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 933, (runPrimalTours 933 169 44000 3 (runPrimalTours 933 130 1024 250 (gsInitList180 933))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 933, (runPrimalTours 933 170 44000 16 (runPrimalTours 933 169 44000 3 (runPrimalTours 933 130 1024 250 (gsInitList180 933)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 16 h1 r hr
  have h3 : ∀ r ≤ 933, (runPrimalTours 933 171 44000 5 (runPrimalTours 933 170 44000 16 (runPrimalTours 933 169 44000 3 (runPrimalTours 933 130 1024 250 (gsInitList180 933))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 933 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 933) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 933) (le_refl 933)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 933) (le_refl 933)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 277608925 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 933 W14_D_FIN W14_EPS_172
            (runCone 933 w14OuterCone (gsSchedUQ24_180 933 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 933 W14_D_FIN W14_EPS_172 (runCone 933 w14OuterCone c172_out) := hmono_n
      _ = 277608925 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((277608925 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((39182150 * 39182150 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
