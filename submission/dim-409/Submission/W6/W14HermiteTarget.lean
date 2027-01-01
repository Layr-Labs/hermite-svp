import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 409` Hermite Multiplier (`gamma = 389650 / 10000 = 38.965000`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x18` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `122898534` (`gamma_exact = 38.964919 <= 38.965000`).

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
def W14_GAMMA_NUM : Nat := 389650
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 18 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨172, 172, W14_EPS_172⟩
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
[0, 1030562304, 2056072832, 3076531584, 4091938560, 5102293760, 6107597184, 7107848832, 8103048704, 9093196800,
  10078293120, 11058337664, 12033330432, 13003271424, 13968160640, 14927998080, 15882783744, 16832517632, 17777199744, 18716830080,
  19651408640, 20580935424, 21505410432, 22424833664, 23339205120, 24248524800, 25152792704, 26052008832, 26946173184, 27835285760,
  28719346560, 29598355584, 30472312832, 31341218304, 32205072000, 33063873920, 33917624064, 34766322432, 35609969024, 36448563840,
  37282106880, 38110598144, 38934037632, 39752425344, 40565761280, 41374045440, 42177277824, 42975458432, 43768587264, 44556664320,
  45339689600, 46117663104, 46890584832, 47658454784, 48421272960, 49179039360, 49931753984, 50679416832, 51422027904, 52159587200,
  52892094720, 53619550464, 54341954432, 55059306624, 55771607040, 56478855680, 57181052544, 57878197632, 58570290944, 59257332480,
  59939322240, 60616260224, 61288146432, 61954980864, 62616763520, 63273494400, 63925173504, 64571800832, 65213376384, 65849900160,
  66481372160, 67107792384, 67729160832, 68345477504, 68956742400, 69562955520, 70164116864, 70760226432, 71351284224, 71937290240,
  72518244480, 73094146944, 73664997632, 74230796544, 74791543680, 75347239040, 75897882624, 76443474432, 76984014464, 77519502720,
  78049939200, 78575323904, 79095656832, 79610937984, 80121167360, 80626344960, 81126470784, 81621544832, 82111567104, 82596537600,
  83076456320, 83551323264, 84021138432, 84485901824, 84945613440, 85400273280, 85849881344, 86294437632, 86733942144, 87168394880,
  87597795840, 88022145024, 88441442432, 88855688064, 89264881920, 89669024000, 90068114304, 90462152832, 90851139584, 91235074560,
  91613957760, 91987789184, 92356568832, 92720296704, 93078972800, 93432597120, 93781169664, 94124690432, 94463159424, 94796576640,
  95124942080, 95448255744, 95766517632, 96079727744, 96387886080, 96690992640, 96989047424, 97282050432, 97570001664, 97852901120,
  98130748800, 98403544704, 98671288832, 98933981184, 99191621760, 99444210560, 99691747584, 99934232832, 100171666304, 100404048000,
  100631377920, 100853656064, 101070882432, 101283057024, 101490179840, 101692250880, 101889270144, 102081237632, 102268153344, 102450017280,
  102626829440, 102798589824, 102965298432, 103126955264, 103283560320, 103435113600, 103581615104, 103723064832, 103859462784, 103990808960,
  104117103360, 104238345984, 104354536832, 104465675904, 104571763200, 104672798720, 104768782464, 104859714432, 104945594624, 105026423040,
  105102199680, 105172924544, 105238597632, 105299218944, 105354788480, 105405306240, 105450772224, 105491186432, 105526548864, 105556859520,
  105582118400, 105602325504, 105617480832, 105627584384, 105632636160, 105632636160, 105627584384, 105617480832, 105602325504, 105582118400,
  105556859520, 105526548864, 105491186432, 105450772224, 105405306240, 105354788480, 105299218944, 105238597632, 105172924544, 105102199680,
  105026423040, 104945594624, 104859714432, 104768782464, 104672798720, 104571763200, 104465675904, 104354536832, 104238345984, 104117103360,
  103990808960, 103859462784, 103723064832, 103581615104, 103435113600, 103283560320, 103126955264, 102965298432, 102798589824, 102626829440,
  102450017280, 102268153344, 102081237632, 101889270144, 101692250880, 101490179840, 101283057024, 101070882432, 100853656064, 100631377920,
  100404048000, 100171666304, 99934232832, 99691747584, 99444210560, 99191621760, 98933981184, 98671288832, 98403544704, 98130748800,
  97852901120, 97570001664, 97282050432, 96989047424, 96690992640, 96387886080, 96079727744, 95766517632, 95448255744, 95124942080,
  94796576640, 94463159424, 94124690432, 93781169664, 93432597120, 93078972800, 92720296704, 92356568832, 91987789184, 91613957760,
  91235074560, 90851139584, 90462152832, 90068114304, 89669024000, 89264881920, 88855688064, 88441442432, 88022145024, 87597795840,
  87168394880, 86733942144, 86294437632, 85849881344, 85400273280, 84945613440, 84485901824, 84021138432, 83551323264, 83076456320,
  82596537600, 82111567104, 81621544832, 81126470784, 80626344960, 80121167360, 79610937984, 79095656832, 78575323904, 78049939200,
  77519502720, 76984014464, 76443474432, 75897882624, 75347239040, 74791543680, 74230796544, 73664997632, 73094146944, 72518244480,
  71937290240, 71351284224, 70760226432, 70164116864, 69562955520, 68956742400, 68345477504, 67729160832, 67107792384, 66481372160,
  65849900160, 65213376384, 64571800832, 63925173504, 63273494400, 62616763520, 61954980864, 61288146432, 60616260224, 59939322240,
  59257332480, 58570290944, 57878197632, 57181052544, 56478855680, 55771607040, 55059306624, 54341954432, 53619550464, 52892094720,
  52159587200, 51422027904, 50679416832, 49931753984, 49179039360, 48421272960, 47658454784, 46890584832, 46117663104, 45339689600,
  44556664320, 43768587264, 42975458432, 42177277824, 41374045440, 40565761280, 39752425344, 38934037632, 38110598144, 37282106880,
  36448563840, 35609969024, 34766322432, 33917624064, 33063873920, 32205072000, 31341218304, 30472312832, 29598355584, 28719346560,
  27835285760, 26946173184, 26052008832, 25152792704, 24248524800, 23339205120, 22424833664, 21505410432, 20580935424, 19651408640,
  18716830080, 17777199744, 16832517632, 15882783744, 14927998080, 13968160640, 13003271424, 12033330432, 11058337664, 10078293120,
  9093196800, 8103048704, 7107848832, 6107597184, 5102293760, 4091938560, 3076531584, 2056072832, 1030562304, 0]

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
[0, 148196521, 295674565, 442434093, 588475061, 733797418, 878401106, 1022286060, 1165452207, 1307899468,
  1449627755, 1590636970, 1730927008, 1870497752, 2009349076, 2147480843, 2284892904, 2421585097, 2557557248, 2692809168,
  2827340654, 2961151485, 3094241422, 3226610245, 3358257753, 3489183761, 3619388100, 3748870618, 3877631178, 4005669664,
  4132985971, 4259580008, 4385451699, 4510600982, 4635027808, 4758732142, 4881713962, 5003973258, 5125510031, 5246324296,
  5366416078, 5485785412, 5604432345, 5722356934, 5839559246, 5956039356, 6071797349, 6186833319, 6301147369, 6414739607,
  6527610152, 6639759128, 6751186667, 6861892907, 6971877993, 7081142076, 7189685311, 7297507859, 7404609886, 7510991562,
  7616653061, 7721594562, 7825816246, 7929318302, 8032100933, 8134164341, 8235508732, 8336134311, 8436041284, 8535229857,
  8633700236, 8731452627, 8828487239, 8924804280, 9020403956, 9115286470, 9209452023, 9302900813, 9395633034, 9487648878,
  9578948533, 9669532181, 9759400000, 9848552164, 9936988841, 10024710193, 10111716376, 10198007540, 10283583831, 10368445388,
  10452592343, 10536024818, 10618742926, 10700746771, 10782036449, 10862612044, 10942473631, 11021621273, 11100055021, 11177774915,
  11254780983, 11331073239, 11406651684, 11481516306, 11555667080, 11629103962, 11701826895, 11773835804, 11845130598, 11915711168,
  11985577387, 12054729110, 12123166170, 12190888381, 12257895536, 12324187406, 12389763740, 12454624262, 12518768671, 12582196643,
  12644907825, 12706901837, 12768178272, 12828736691, 12888576627, 12947697579, 13006099013, 13063780360, 13120741014, 13176980331,
  13232497625, 13287292170, 13341363194, 13394709881, 13447331365, 13499226729, 13550395002, 13600835156, 13650546101, 13699526684,
  13747775682, 13795291800, 13842073663, 13888119811, 13933428694, 13977998660, 14021827948, 14064914677, 14107256830, 14148852237,
  14189698554, 14229793226, 14269138377, 14307736174, 14345588665, 14382697736, 14419065321, 14454693315, 14489584297, 14523739485,
  14557160706, 14589849749, 14621808366, 14653038272, 14683541144, 14713318623, 14742372311, 14770703727, 14798314400, 14825205820,
  14851379439, 14876836672, 14901578896, 14925607402, 14948923491, 14971528425, 14993423428, 15014609686, 15035088296, 15054860366,
  15073926966, 15092289125, 15109947833, 15126904041, 15143158659, 15158712558, 15173566514, 15187721317, 15201177716, 15213936418,
  15225998089, 15237363353, 15248033466, 15258010202, 15267293926, 15275885073, 15283783920, 15290990698, 15297505713, 15303329106,
  15308460972, 15312902092, 15316652461, 15319712027, 15322080690, 15323758302, 15324744665, 15325039531, 15324642734, 15323553922,
  15321772693, 15319298590, 15316131242, 15312270082, 15307714488, 15302463926, 15296517657, 15289875328, 15282536228, 15274499433,
  15265763957, 15256328751, 15246192701, 15235354787, 15223813758, 15211568295, 15198617007, 15184958430, 15170591199, 15155513698,
  15139724231, 15123221023, 15106002478, 15088066790, 15069411662, 15050035128, 15029935033, 15009108952, 14987554680, 14965269564,
  14942251245, 14918496810, 14894003531, 14868768479, 14842788589, 14816060695, 14788581471, 14760347419, 14731354922, 14701600211,
  14671079356, 14639788276, 14607722671, 14574878245, 14541250308, 14506833962, 14471624088, 14435615332, 14398802088, 14361178485,
  14322738364, 14283475264, 14243382393, 14202452693, 14160678607, 14118052162, 14074564930, 14030207981, 13984971836, 13938846406,
  13891820922, 13843883887, 13795022883, 13745224504, 13694474199, 13642756071, 13590052635, 13536344448, 13481609667, 13425823382,
  13368955895, 13311612759, 13253801898, 13195509932, 13136717876, 13077433672, 13017654440, 12957470875, 12896708676, 12835448129,
  12773686223, 12711419904, 12648646078, 12585361606, 12521563307, 12457247954, 12392406373, 12327041150, 12261148918, 12194726259,
  12127769707, 12060275741, 11992234600, 11923648856, 11854514827, 11784828788, 11714586931, 11643778934, 11572407356, 11500468233,
  11427957509, 11354871076, 11281204759, 11206954314, 11132115426, 11056676780, 10980640849, 10904003096, 10826758901, 10748903564,
  10670432304, 10591428027, 10511959111, 10431844217, 10351092958, 10269685055, 10187615008, 10104892604, 10021496755, 9937421667,
  9852756458, 9767399934, 9681345915, 9594588125, 9507120127, 9418935365, 9330027161, 9240405813, 9150047159, 9058944077,
  8967089251, 8874493235, 8781130350, 8686992805, 8592091309, 8496398924, 8399964843, 8302742207, 8204702761, 8105837499,
  8006137143, 7905592197, 7804213771, 7701970953, 7598853463, 7494850759, 7389951962, 7284168383, 7177466007, 7069832979,
  6961257110, 6851760142, 6741312925, 6629850076, 6517412143, 6403972654, 6289494493, 6174003521, 6057439577, 5939838085,
  5821124649, 5701320471, 5580396759, 5458332690, 5335112355, 5210711480, 5085104587, 4958272780, 4830192424, 4700839020,
  4570188842, 4438209581, 4304897199, 4170196366, 4034075254, 3896500303, 3757435780, 3616843490, 3474683654, 3330912716,
  3185485251, 3038351920, 2889471277, 2738771458, 2586190664, 2431661867, 2275111546, 2116459011, 1955615836, 1792483461,
  1626956324, 1458903331, 1288183518, 1114634781, 938067536, 758259261, 574938296, 387772862, 196342494, 0]

private def eVec130 : List Nat :=
[0, 12416056, 24765129, 37046764, 49260515, 61405940, 73482602, 85490073, 97427928, 109295749,
  121093124, 132819645, 144474912, 156058528, 167570106, 179009260, 190375611, 201668788, 212888422, 224034152,
  235105621, 246102479, 257024379, 267870986, 278641975, 289337027, 299955836, 310498104, 320963541, 331351868,
  341662814, 351896115, 362051518, 372128778, 382127657, 392047928, 401889369, 411651767, 421334919, 430938628,
  440462704, 449906967, 459271241, 468555361, 477759168, 486882509, 495925240, 504887222, 513768324, 522568423,
  531287400, 539925146, 548481554, 556956527, 565349974, 573661809, 581891953, 590040332, 598106878, 606091532,
  613994236, 621814941, 629553602, 637210181, 644784644, 652276964, 659687117, 667015086, 674260859, 681424429,
  688505792, 695504952, 702421916, 709256695, 716009308, 722679775, 729268123, 735774381, 742198584, 748540773,
  754800989, 760979280, 767075699, 773090301, 779023145, 784874296, 790643821, 796331790, 801938280, 807463369,
  812907139, 818269675, 823551068, 828751411, 833870798, 838909330, 843867110, 848744243, 853540839, 858257010,
  862892870, 867448539, 871924136, 876319788, 880635619, 884871760, 889028343, 893105503, 897103378, 901022109,
  904861837, 908622708, 912304870, 915908473, 919433670, 922880614, 926249464, 929540378, 932753518, 935889048,
  938947132, 941927939, 944831638, 947658401, 950408402, 953081815, 955678818, 958199591, 960644314, 963013169,
  965306341, 967524016, 969666382, 971733627, 973725941, 975643519, 977486552, 979255236, 980949768, 982570345,
  984117167, 985590434, 986990348, 988317112, 989570930, 990752008, 991860553, 992896772, 993860874, 994753068,
  995573567, 996322581, 997000661, 997608353, 998146197, 998614731, 999014489, 999345999, 999609786, 999806371,
  999936271, 1000000000, 999998066, 999930974, 999799225, 999603317, 999343744, 999020994, 998635555, 998187908,
  997678531, 997107900, 996476486, 995784757, 995033176, 994222203, 993352296, 992423908, 991437489, 990393485,
  989292339, 988134491, 986920377, 985650429, 984325078, 982944749, 981509865, 980020846, 978478108, 976882065,
  975233127, 973531700, 971778188, 969972993, 968116510, 966209136, 964251261, 962243274, 960185561, 958078503,
  955922481, 953717871, 951465047, 949164379, 946816237, 944420984, 941978984, 939490595, 936956176, 934376079,
  931750657, 929080257, 926365227, 923605908, 920802643, 917955768, 915065620, 912132531, 909156831, 906138849,
  903078910, 899977336, 896834447, 893650562, 890425996, 887161061, 883856069, 880511326, 877127140, 873703814,
  870241648, 866740942, 863201991, 859625091, 856010532, 852358605, 848669598, 844943794, 841181478, 837382930,
  833548429, 829678252, 825772672, 821831963, 817856394, 813846234, 809801749, 805723202, 801610857, 797464972,
  793285805, 789073614, 784828651, 780551169, 776241419, 771899647, 767526101, 763121026, 758684662, 754217252,
  749719034, 745190245, 740631120, 736041893, 731422795, 726774055, 722095903, 717388564, 712652262, 707887221,
  703093661, 698271802, 693421862, 688544056, 683638599, 678705704, 673745581, 668758441, 663744491, 658703936,
  653636983, 648570030, 643503077, 638436124, 633369171, 628302218, 623235265, 618168312, 613101359, 608034406,
  602967453, 597900500, 592833547, 587766594, 582699641, 577632688, 572565735, 567498782, 562431829, 557364876,
  552297923, 547230970, 542164017, 537097064, 532030111, 526963158, 521896205, 516829252, 511762299, 506695346,
  501628393, 496561440, 491494487, 486427534, 481360581, 476293628, 471226675, 466159722, 461092769, 456025816,
  450958863, 445891910, 440824957, 435758004, 430691051, 425624098, 420557145, 415490192, 410423239, 405356286,
  400289333, 395222380, 390155427, 385088474, 380021521, 374954568, 369887615, 364820662, 359753709, 354686756,
  349619803, 344552850, 339485897, 334418944, 329351991, 324285038, 319218085, 314151132, 309084179, 304017226,
  298950273, 293883320, 288816367, 283749414, 278682461, 273615508, 268548555, 263481602, 258414649, 253347696,
  248280743, 243213790, 238146837, 233079884, 228012930, 222945976, 217879022, 212812068, 207745114, 202678160,
  197611206, 192544252, 187477298, 182410344, 177343390, 172276436, 167209482, 162142528, 157075574, 152008620,
  146941666, 141874712, 136807758, 131740804, 126673850, 121606896, 116539942, 111472988, 106406034, 101339080,
  96272126, 91205172, 86138218, 81071264, 76004310, 70937356, 65870402, 60803448, 55736494, 50669540,
  45602586, 40535632, 35468678, 30401724, 25334770, 20267816, 15200862, 10133908, 5066954, 0]

private def u130 : List Nat :=
[0, 148196522, 295674566, 442434094, 588475062, 733797419, 878401107, 1022286061, 1165452208, 1307899469,
  1449627756, 1590636971, 1730927009, 1870497753, 2009349077, 2147480844, 2284892905, 2421585098, 2557557249, 2692809169,
  2827340655, 2961151486, 3094241423, 3226610246, 3358257754, 3489183762, 3619388101, 3748870619, 3877631179, 4005669665,
  4132985972, 4259580009, 4385451700, 4510600983, 4635027809, 4758732143, 4881713963, 5003973259, 5125510032, 5246324297,
  5366416079, 5485785413, 5604432346, 5722356935, 5839559247, 5956039357, 6071797350, 6186833320, 6301147370, 6414739608,
  6527610153, 6639759129, 6751186668, 6861892908, 6971877994, 7081142077, 7189685312, 7297507860, 7404609887, 7510991563,
  7616653062, 7721594563, 7825816247, 7929318303, 8032100934, 8134164342, 8235508733, 8336134312, 8436041285, 8535229858,
  8633700237, 8731452628, 8828487240, 8924804281, 9020403957, 9115286471, 9209452024, 9302900814, 9395633035, 9487648879,
  9578948534, 9669532182, 9759400001, 9848552165, 9936988842, 10024710194, 10111716377, 10198007541, 10283583832, 10368445389,
  10452592344, 10536024819, 10618742927, 10700746772, 10782036450, 10862612045, 10942473632, 11021621274, 11100055022, 11177774916,
  11254780984, 11331073240, 11406651685, 11481516307, 11555667081, 11629103963, 11701826896, 11773835805, 11845130599, 11915711169,
  11985577388, 12054729111, 12123166171, 12190888382, 12257895537, 12324187407, 12389763741, 12454624263, 12518768672, 12582196644,
  12644907826, 12706901838, 12768178273, 12828736692, 12888576628, 12947697580, 13006099014, 13063780361, 13120741015, 13176980332,
  13232497626, 13287292171, 13341363195, 13394709882, 13447331366, 13499226730, 13550395003, 13600835157, 13650546102, 13699526685,
  13747775683, 13795291801, 13842073664, 13888119812, 13933428695, 13977998661, 14021827949, 14064914678, 14107256831, 14148852238,
  14189698555, 14229793227, 14269138378, 14307736175, 14345588666, 14382697737, 14419065322, 14454693316, 14489584298, 14523739486,
  14557160707, 14589849750, 14621808367, 14653038273, 14683541145, 14713318624, 14742372312, 14770703728, 14798314401, 14825205821,
  14851379440, 14876836673, 14901578897, 14925607403, 14948923492, 14971528426, 14993423429, 15014609687, 15035088297, 15054860367,
  15073926967, 15092289126, 15109947834, 15126904042, 15143158660, 15158712559, 15173566515, 15187721318, 15201177717, 15213936419,
  15225998090, 15237363354, 15248033467, 15258010203, 15267293927, 15275885074, 15283783921, 15290990699, 15297505714, 15303329107,
  15308460973, 15312902093, 15316652462, 15319712028, 15322080691, 15323758303, 15324744666, 15325039532, 15324642735, 15323553923,
  15321772694, 15319298591, 15316131243, 15312270083, 15307714489, 15302463927, 15296517658, 15289875329, 15282536229, 15274499434,
  15265763958, 15256328752, 15246192702, 15235354788, 15223813759, 15211568296, 15198617008, 15184958431, 15170591200, 15155513699,
  15139724232, 15123221024, 15106002479, 15088066791, 15069411663, 15050035129, 15029935034, 15009108953, 14987554681, 14965269565,
  14942251246, 14918496811, 14894003532, 14868768480, 14842788590, 14816060696, 14788581472, 14760347420, 14731354923, 14701600212,
  14671079357, 14639788277, 14607722672, 14574878246, 14541250309, 14506833963, 14471624089, 14435615333, 14398802089, 14361178486,
  14322738365, 14283475265, 14243382394, 14202452694, 14160678608, 14118052163, 14074564931, 14030207982, 13984971837, 13938846407,
  13891820923, 13843883888, 13795022884, 13745224505, 13694474200, 13642756072, 13590052636, 13536344449, 13481609668, 13425823383,
  13368955896, 13311612760, 13253801899, 13195509933, 13136717877, 13077433673, 13017654441, 12957470876, 12896708677, 12835448130,
  12773686224, 12711419905, 12648646079, 12585361607, 12521563308, 12457247955, 12392406374, 12327041151, 12261148919, 12194726260,
  12127769708, 12060275742, 11992234601, 11923648857, 11854514828, 11784828789, 11714586932, 11643778935, 11572407357, 11500468234,
  11427957510, 11354871077, 11281204760, 11206954315, 11132115427, 11056676781, 10980640850, 10904003097, 10826758902, 10748903565,
  10670432305, 10591428028, 10511959112, 10431844218, 10351092959, 10269685056, 10187615009, 10104892605, 10021496756, 9937421668,
  9852756459, 9767399935, 9681345916, 9594588126, 9507120128, 9418935366, 9330027162, 9240405814, 9150047160, 9058944078,
  8967089252, 8874493236, 8781130351, 8686992806, 8592091310, 8496398925, 8399964844, 8302742208, 8204702762, 8105837500,
  8006137144, 7905592198, 7804213772, 7701970954, 7598853464, 7494850760, 7389951963, 7284168384, 7177466008, 7069832980,
  6961257111, 6851760143, 6741312926, 6629850077, 6517412144, 6403972655, 6289494494, 6174003522, 6057439578, 5939838086,
  5821124650, 5701320472, 5580396760, 5458332691, 5335112356, 5210711481, 5085104588, 4958272781, 4830192425, 4700839021,
  4570188843, 4438209582, 4304897200, 4170196367, 4034075255, 3896500304, 3757435781, 3616843491, 3474683655, 3330912717,
  3185485252, 3038351921, 2889471278, 2738771459, 2586190665, 2431661868, 2275111547, 2116459012, 1955615837, 1792483462,
  1626956325, 1458903332, 1288183519, 1114634782, 938067537, 758259262, 574938297, 387772863, 196342495, 0]

private def c172_m0 : List Nat :=
[0, 122898655, 245210401, 366935237, 488073159, 608624154, 728588202, 847965276, 966755341, 1084958352,
  1202574257, 1319602996, 1436044499, 1551898687, 1667165472, 1781844756, 1895936431, 2009440380, 2122356473, 2234684572,
  2346424528, 2457576179, 2568139352, 2678113862, 2787499510, 2896296086, 3004503366, 3112121113, 3219149075, 3325586986,
  3431434566, 3536691519, 3641357532, 3745432278, 3848915411, 3951806569, 4054105371, 4155811418, 4256924291, 4357443552,
  4457368742, 4556699381, 4655434966, 4753574971, 4851118847, 4948066018, 5044415883, 5140167814, 5235321153, 5329875212,
  5423829274, 5517182587, 5609934366, 5702083789, 5793629994, 5884572081, 5974909104, 6064640072, 6153763945, 6242279630,
  6330185977, 6417481774, 6504165741, 6590236525, 6675692688, 6760532701, 6844754928, 6928357604, 7011342097, 7093709755,
  7175461911, 7256599878, 7337125310, 7417040010, 7496345221, 7575042169, 7653132037, 7730616015, 7807495276, 7883770975,
  7959444249, 8034516191, 8108987904, 8182860471, 8256134958, 8328812414, 8400893842, 8472380202, 8543272490, 8613571736,
  8683278845, 8752394677, 8820920182, 8888856266, 8956203844, 9022963952, 9089137411, 9154724996, 9219727493, 9284145726,
  9347980442, 9411232372, 9473902227, 9535990699, 9597498462, 9658426200, 9718774580, 9778544219, 9837735715, 9896349678,
  9954386697, 10011847406, 10068732357, 10125041987, 10180776778, 10235937192, 10290524216, 10344537817, 10397978430, 10450846468,
  10503142326, 10554866378, 10606018978, 10656600458, 10706611130, 10756051252, 10804921094, 10853220905, 10900950913, 10948111325,
  10994702326, 11040724042, 11086176615, 11131060164, 11175374785, 11219120552, 11262297478, 11304905592, 11346944898, 11388415378,
  11429316989, 11469649664, 11509413313, 11548607820, 11587233004, 11625288701, 11662774719, 11699690842, 11736036828, 11771812408,
  11807017796, 11841653603, 11875719382, 11909214744, 11942139185, 11974492172, 12006273231, 12037481769, 12068117163, 12098179311,
  12127667523, 12156581078, 12184919221, 12212681166, 12239866092, 12266473145, 12292501534, 12317950334, 12342818583, 12367105282,
  12390809499, 12413930159, 12436466146, 12458416415, 12479779769, 12500555304, 12520741849, 12540338076, 12559342611, 12577754035,
  12595570882, 12612791758, 12629415098, 12645439287, 12660862657, 12675683487, 12689900131, 12703510755, 12716513467, 12728906314,
  12740687482, 12751854997, 12762406517, 12772339949, 12781653058, 12790343406, 12798408719, 12805846387, 12812654021, 12818828812,
  12824368092, 12829269041, 12833528733, 12837144166, 12840112216, 12842429628, 12844093055, 12845099032, 12845443972, 12845124171,
  12844135758, 12842474861, 12840137307, 12837118764, 12833414728, 12829020514, 12823931242, 12818141827, 12811646962, 12804441104,
  12796518456, 12787873013, 12778498386, 12768387862, 12757534378, 12745930483, 12733568298, 12720439474, 12706535137, 12691845847,
  12676361456, 12660071050, 12642962832, 12625023965, 12606240386, 12586596521, 12566074937, 12544655816, 12522315317, 12499590453,
  12476479520, 12452980786, 12429092511, 12404874534, 12380354101, 12355436790, 12330120799, 12304400040, 12278276937, 12251749631,
  12224816241, 12197474868, 12169719203, 12141551698, 12112970393, 12083973305, 12054558433, 12024719232, 11994449072, 11963754995,
  11932644128, 11901095860, 11869103332, 11836683091, 11803828246, 11770541335, 11736844049, 11702700612, 11668103880, 11633056345,
  11597565434, 11561618942, 11525214439, 11488349457, 11451021518, 11413228102, 11374971763, 11336249953, 11297054918, 11257384002,
  11217239793, 11176619602, 11135531350, 11093961654, 11051891528, 11009328910, 10966270917, 10922808241, 10878766579, 10834226215,
  10789184133, 10743637278, 10697582551, 10651016811, 10603936873, 10556339508, 10508215537, 10459567545, 10410392160, 10360685961,
  10310445477, 10259667186, 10208341321, 10156470451, 10104050892, 10051078913, 9997550703, 9943455935, 9888797165, 9833570425,
  9777771654, 9721396740, 9664441504, 9606901697, 9548772999, 9490044091, 9430717441, 9370788506, 9310252662, 9249105204,
  9187341345, 9125043986, 9062281500, 8998872542, 8934826720, 8870123748, 8804758120, 8738739617, 8672047145, 8604674904,
  8536712004, 8468057246, 8398704442, 8328647309, 8257879402, 8186394158, 8114184891, 8041261892, 7967600990, 7893195054,
  7818036760, 7742136654, 7665469047, 7588026139, 7509818628, 7430819567, 7351078139, 7270547474, 7189199305, 7107024615,
  7024014115, 6940158297, 6855468258, 6769913074, 6683482450, 6596165831, 6507952322, 6418853220, 6328834495, 6237884275,
  6145990355, 6053174459, 5959407418, 5864623831, 5768864226, 5672102110, 5574300346, 5475484771, 5375595200, 5274667033,
  5172625849, 5069492820, 4965239127, 4859843915, 4753291243, 4645556803, 4536615082, 4426447144, 4315029314, 4202337049,
  4088346579, 3973025543, 3856369852, 3738324118, 3618856452, 3497933228, 3375518642, 3251574420, 3126060698, 2998933828,
  2870148282, 2739654609, 2607411236, 2473346159, 2337397422, 2199497817, 2059573618, 1917543899, 1773319959, 1626802911,
  1477886804, 1326440067, 1172321137, 1015367144, 855387480, 692158191, 525405469, 354793953, 179896015, 0]

private def c172_out : List Nat :=
[0, 122898537, 245210166, 366934886, 488072692, 608623572, 728587507, 847964469, 966754422, 1084957322,
  1202573117, 1319601747, 1436043142, 1551897223, 1667163901, 1781843079, 1895934649, 2009438494, 2122354484, 2234682481,
  2346422336, 2457573887, 2568136960, 2678111371, 2787496921, 2896293400, 3004500584, 3112118236, 3219146104, 3325583922,
  3431431409, 3536688270, 3641354193, 3745428849, 3848911893, 3951802963, 4054101678, 4155807638, 4256920426, 4357439602,
  4457364708, 4556695264, 4655430767, 4753570692, 4851114488, 4948061580, 5044411367, 5140163220, 5235316482, 5329870466,
  5423824453, 5517177693, 5609929399, 5702078750, 5793624884, 5884566900, 5974903854, 6064634754, 6153758560, 6242274179,
  6330180461, 6417476194, 6504160098, 6590230819, 6675686920, 6760526872, 6844749039, 6928351656, 7011336090, 7093703691,
  7175455790, 7256593701, 7337119078, 7417033724, 7496338882, 7575035778, 7653125594, 7730609522, 7807488733, 7883764383,
  7959437608, 8034509503, 8108981169, 8182853690, 8256128132, 8328805544, 8400886929, 8472373247, 8543265493, 8613564698,
  8683271767, 8752387559, 8820913026, 8888849072, 8956196613, 9022956684, 9089130107, 9154717658, 9219720121, 9284138320,
  9347973004, 9411224902, 9473894726, 9535983167, 9597490900, 9658418610, 9718766962, 9778536574, 9837728043, 9896341980,
  9954378974, 10011839659, 10068724586, 10125034193, 10180768962, 10235929355, 10290516358, 10344529939, 10397970532, 10450838551,
  10503134391, 10554858426, 10606011009, 10656592472, 10706603129, 10756043236, 10804913063, 10853212860, 10900942855, 10948103254,
  10994694243, 11040715948, 11086168510, 11131052048, 11175366659, 11219112417, 11262289335, 11304897441, 11346936740, 11388407213,
  11429308818, 11469641488, 11509405132, 11548599635, 11587224816, 11625280509, 11662766525, 11699682646, 11736028630, 11771804209,
  11807009596, 11841645403, 11875711182, 11909206545, 11942130988, 11974483977, 12006265039, 12037473581, 12068108979, 12098171131,
  12127659348, 12156572908, 12184911057, 12212673008, 12239857941, 12266465001, 12292493398, 12317942206, 12342810464, 12367097172,
  12390801399, 12413922069, 12436458067, 12458408347, 12479771713, 12500547260, 12520733818, 12540330058, 12559334607, 12577746045,
  12595562906, 12612783797, 12629407153, 12645431358, 12660854745, 12675675592, 12689892253, 12703502895, 12716505625, 12728898491,
  12740679678, 12751847213, 12762398753, 12772332206, 12781645336, 12790335705, 12798401040, 12805838730, 12812646386, 12818821200,
  12824360504, 12829261477, 12833521193, 12837136651, 12840104726, 12842422163, 12844085615, 12845091618, 12845436585, 12845116811,
  12844128426, 12842467557, 12840130032, 12837111518, 12833407511, 12829013327, 12823924085, 12818134700, 12811639865, 12804434038,
  12796511421, 12787866009, 12778491413, 12768380922, 12757527471, 12745923609, 12733561457, 12720432667, 12706528364, 12691839109,
  12676354752, 12660064381, 12642956198, 12625017367, 12606233824, 12586589996, 12566068449, 12544649365, 12522308904, 12499584078,
  12476473182, 12452974485, 12429086247, 12404868307, 12380347911, 12355430638, 12330114685, 12304393963, 12278270897, 12251743628,
  12224810276, 12197468940, 12169713313, 12141545846, 12112964578, 12083967528, 12054552694, 12024713530, 11994443407, 11963749367,
  11932638537, 11901090306, 11869097815, 11836677611, 11803822803, 11770535930, 11736838682, 11702695283, 11668098588, 11633051090,
  11597560216, 11561613761, 11525209296, 11488344351, 11451016449, 11413223070, 11374966769, 11336244997, 11297050000, 11257379122,
  11217234950, 11176614797, 11135526582, 11093956924, 11051886835, 11009324255, 10966266299, 10922803661, 10878762037, 10834221710,
  10789179666, 10743632848, 10697578158, 10651012456, 10603932556, 10556335228, 10508211295, 10459563340, 10410387992, 10360681830,
  10310441384, 10259663130, 10208337303, 10156466471, 10104046949, 10051075008, 9997546835, 9943452105, 9888793373, 9833566670,
  9777767937, 9721393061, 9664437862, 9606898092, 9548769431, 9490040560, 9430713947, 9370785049, 9310249242, 9249101821,
  9187337999, 9125040678, 9062278229, 8998869309, 8934823524, 8870120590, 8804755000, 8738736535, 8672044101, 8604671898,
  8536709036, 8468054315, 8398701549, 8328644453, 8257876583, 8186391376, 8114182147, 8041259185, 7967598320, 7893192422,
  7818034166, 7742134098, 7665466528, 7588023657, 7509816184, 7430817161, 7351075770, 7270545142, 7189197010, 7107022358,
  7024011896, 6940156115, 6855466113, 6769910966, 6683480379, 6596163797, 6507950326, 6418851262, 6328832575, 6237882393,
  6145988511, 6053172653, 5959405650, 5864622101, 5768862534, 5672100455, 5574298729, 5475483191, 5375593658, 5274665529,
  5172624382, 5069491391, 4965237735, 4859842561, 4753289927, 4645555525, 4536613841, 4426445941, 4315028149, 4202335922,
  4088345489, 3973024491, 3856368838, 3738323142, 3618855513, 3497932327, 3375517778, 3251573594, 3126059910, 2998933078,
  2870147570, 2739653934, 2607410598, 2473345558, 2337396858, 2199497290, 2059573128, 1917543446, 1773319543, 1626802533,
  1477886464, 1326439764, 1172320872, 1015366917, 855387291, 692158040, 525405355, 354793877, 179895977, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 409 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 279 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 77151804 77749880 1000000 tailC_130_1024 279 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 164639309929 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    164639309929 * 598076 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 409, (runPrimalTours 409 130 1024 60 (gsInitList180 409)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 409) (b := 130) (epsP := 1024) (s_sub_b := 279) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 77151804) (bp := 77749880) (p := 598076) (q := 1000000)
    (D := 1000000000) (A := 164639309929) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 409 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 237) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 409 172 44000 4 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 237) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 409 172 44000 18 u130 = c172_out := by
  have ha0 : runPrimalTours 409 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 409 172 44000 18 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 409 172 44000 t u130) (show (18 : Nat) = 14 + 4 from rfl)).trans
      ((runPrimalTours_add 409 172 44000 14 4 u130).trans
        ((congrArg (runPrimalTours 409 172 44000 4) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 409 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 409 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 122898534 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 409 W14_D_FIN W14_EPS_172 (runCone 409 w14OuterCone c172_out) = 122898534 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 122898534 D24 (389650 * 389650) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 409 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 409 409 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 409 409 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 409, (gsSchedUQ24_180 409 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 409 w14OuterStages = (runPrimalTours 409 172 W14_EPS_172 18 (runPrimalTours 409 130 W14_EPS_PRE 60 (gsInitList180 409))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 409 w14OuterStages = (runPrimalTours 409 172 44000 18 (runPrimalTours 409 130 1024 60 (gsInitList180 409))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 18 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 409 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 409) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 409) (le_refl 409)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 409) (le_refl 409)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 122898534 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 409 W14_D_FIN W14_EPS_172
            (runCone 409 w14OuterCone (gsSchedUQ24_180 409 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 409 W14_D_FIN W14_EPS_172 (runCone 409 w14OuterCone c172_out) := hmono_n
      _ = 122898534 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((122898534 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((389650 * 389650 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
