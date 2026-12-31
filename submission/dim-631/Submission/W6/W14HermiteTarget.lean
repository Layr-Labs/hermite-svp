import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 631` Hermite Multiplier (`gamma = 2692919 / 10000 = 269.291900`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 169x3 -> 170x6 -> 171x3 -> 172x17` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `187763748` (`gamma_exact = 269.291854 <= 269.291900`).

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
def W14_GAMMA_NUM : Nat := 2692919
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 6 W14_EPS_172
  , .primal 171 3 W14_EPS_172
  , .primal 172 17 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨343, 172, W14_EPS_172⟩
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
[0, 1591309440, 3177567104, 4758772992, 6334927104, 7906029440, 9472080000, 11033078784, 12589025792, 14139921024,
  15685764480, 17226556160, 18762296064, 20292984192, 21818620544, 23339205120, 24854737920, 26365218944, 27870648192, 29371025664,
  30866351360, 32356625280, 33841847424, 35322017792, 36797136384, 38267203200, 39732218240, 41192181504, 42647092992, 44096952704,
  45541760640, 46981516800, 48416221184, 49845873792, 51270474624, 52690023680, 54104520960, 55513966464, 56918360192, 58317702144,
  59711992320, 61101230720, 62485417344, 63864552192, 65238635264, 66607666560, 67971646080, 69330573824, 70684449792, 72033273984,
  73377046400, 74715767040, 76049435904, 77378052992, 78701618304, 80020131840, 81333593600, 82642003584, 83945361792, 85243668224,
  86536922880, 87825125760, 89108276864, 90386376192, 91659423744, 92927419520, 94190363520, 95448255744, 96701096192, 97948884864,
  99191621760, 100429306880, 101661940224, 102889521792, 104112051584, 105329529600, 106541955840, 107749330304, 108951652992, 110148923904,
  111341143040, 112528310400, 113710425984, 114887489792, 116059501824, 117226462080, 118388370560, 119545227264, 120697032192, 121843785344,
  122985486720, 124122136320, 125253734144, 126380280192, 127501774464, 128618216960, 129729607680, 130835946624, 131937233792, 133033469184,
  134124652800, 135210784640, 136291864704, 137367892992, 138438869504, 139504794240, 140565667200, 141621488384, 142672257792, 143717975424,
  144758641280, 145794255360, 146824817664, 147850328192, 148870786944, 149886193920, 150896549120, 151901852544, 152902104192, 153897304064,
  154887452160, 155872548480, 156852593024, 157827585792, 158797526784, 159762416000, 160722253440, 161677039104, 162626772992, 163571455104,
  164511085440, 165445664000, 166375190784, 167299665792, 168219089024, 169133460480, 170042780160, 170947048064, 171846264192, 172740428544,
  173629541120, 174513601920, 175392610944, 176266568192, 177135473664, 177999327360, 178858129280, 179711879424, 180560577792, 181404224384,
  182242819200, 183076362240, 183904853504, 184728292992, 185546680704, 186360016640, 187168300800, 187971533184, 188769713792, 189562842624,
  190350919680, 191133944960, 191911918464, 192684840192, 193452710144, 194215528320, 194973294720, 195726009344, 196473672192, 197216283264,
  197953842560, 198686350080, 199413805824, 200136209792, 200853561984, 201565862400, 202273111040, 202975307904, 203672452992, 204364546304,
  205051587840, 205733577600, 206410515584, 207082401792, 207749236224, 208411018880, 209067749760, 209719428864, 210366056192, 211007631744,
  211644155520, 212275627520, 212902047744, 213523416192, 214139732864, 214750997760, 215357210880, 215958372224, 216554481792, 217145539584,
  217731545600, 218312499840, 218888402304, 219459252992, 220025051904, 220585799040, 221141494400, 221692137984, 222237729792, 222778269824,
  223313758080, 223844194560, 224369579264, 224889912192, 225405193344, 225915422720, 226420600320, 226920726144, 227415800192, 227905822464,
  228390792960, 228870711680, 229345578624, 229815393792, 230280157184, 230739868800, 231194528640, 231644136704, 232088692992, 232528197504,
  232962650240, 233392051200, 233816400384, 234235697792, 234649943424, 235059137280, 235463279360, 235862369664, 236256408192, 236645394944,
  237029329920, 237408213120, 237782044544, 238150824192, 238514552064, 238873228160, 239226852480, 239575425024, 239918945792, 240257414784,
  240590832000, 240919197440, 241242511104, 241560772992, 241873983104, 242182141440, 242485248000, 242783302784, 243076305792, 243364257024,
  243647156480, 243925004160, 244197800064, 244465544192, 244728236544, 244985877120, 245238465920, 245486002944, 245728488192, 245965921664,
  246198303360, 246425633280, 246647911424, 246865137792, 247077312384, 247284435200, 247486506240, 247683525504, 247875492992, 248062408704,
  248244272640, 248421084800, 248592845184, 248759553792, 248921210624, 249077815680, 249229368960, 249375870464, 249517320192, 249653718144,
  249785064320, 249911358720, 250032601344, 250148792192, 250259931264, 250366018560, 250467054080, 250563037824, 250653969792, 250739849984,
  250820678400, 250896455040, 250967179904, 251032852992, 251093474304, 251149043840, 251199561600, 251245027584, 251285441792, 251320804224,
  251351114880, 251376373760, 251396580864, 251411736192, 251421839744, 251426891520, 251426891520, 251421839744, 251411736192, 251396580864,
  251376373760, 251351114880, 251320804224, 251285441792, 251245027584, 251199561600, 251149043840, 251093474304, 251032852992, 250967179904,
  250896455040, 250820678400, 250739849984, 250653969792, 250563037824, 250467054080, 250366018560, 250259931264, 250148792192, 250032601344,
  249911358720, 249785064320, 249653718144, 249517320192, 249375870464, 249229368960, 249077815680, 248921210624, 248759553792, 248592845184,
  248421084800, 248244272640, 248062408704, 247875492992, 247683525504, 247486506240, 247284435200, 247077312384, 246865137792, 246647911424,
  246425633280, 246198303360, 245965921664, 245728488192, 245486002944, 245238465920, 244985877120, 244728236544, 244465544192, 244197800064,
  243925004160, 243647156480, 243364257024, 243076305792, 242783302784, 242485248000, 242182141440, 241873983104, 241560772992, 241242511104,
  240919197440, 240590832000, 240257414784, 239918945792, 239575425024, 239226852480, 238873228160, 238514552064, 238150824192, 237782044544,
  237408213120, 237029329920, 236645394944, 236256408192, 235862369664, 235463279360, 235059137280, 234649943424, 234235697792, 233816400384,
  233392051200, 232962650240, 232528197504, 232088692992, 231644136704, 231194528640, 230739868800, 230280157184, 229815393792, 229345578624,
  228870711680, 228390792960, 227905822464, 227415800192, 226920726144, 226420600320, 225915422720, 225405193344, 224889912192, 224369579264,
  223844194560, 223313758080, 222778269824, 222237729792, 221692137984, 221141494400, 220585799040, 220025051904, 219459252992, 218888402304,
  218312499840, 217731545600, 217145539584, 216554481792, 215958372224, 215357210880, 214750997760, 214139732864, 213523416192, 212902047744,
  212275627520, 211644155520, 211007631744, 210366056192, 209719428864, 209067749760, 208411018880, 207749236224, 207082401792, 206410515584,
  205733577600, 205051587840, 204364546304, 203672452992, 202975307904, 202273111040, 201565862400, 200853561984, 200136209792, 199413805824,
  198686350080, 197953842560, 197216283264, 196473672192, 195726009344, 194973294720, 194215528320, 193452710144, 192684840192, 191911918464,
  191133944960, 190350919680, 189562842624, 188769713792, 187971533184, 187168300800, 186360016640, 185546680704, 184728292992, 183904853504,
  183076362240, 182242819200, 181404224384, 180560577792, 179711879424, 178858129280, 177999327360, 177135473664, 176266568192, 175392610944,
  174513601920, 173629541120, 172740428544, 171846264192, 170947048064, 170042780160, 169133460480, 168219089024, 167299665792, 166375190784,
  165445664000, 164511085440, 163571455104, 162626772992, 161677039104, 160722253440, 159762416000, 158797526784, 157827585792, 156852593024,
  155872548480, 154887452160, 153897304064, 152902104192, 151901852544, 150896549120, 149886193920, 148870786944, 147850328192, 146824817664,
  145794255360, 144758641280, 143717975424, 142672257792, 141621488384, 140565667200, 139504794240, 138438869504, 137367892992, 136291864704,
  135210784640, 134124652800, 133033469184, 131937233792, 130835946624, 129729607680, 128618216960, 127501774464, 126380280192, 125253734144,
  124122136320, 122985486720, 121843785344, 120697032192, 119545227264, 118388370560, 117226462080, 116059501824, 114887489792, 113710425984,
  112528310400, 111341143040, 110148923904, 108951652992, 107749330304, 106541955840, 105329529600, 104112051584, 102889521792, 101661940224,
  100429306880, 99191621760, 97948884864, 96701096192, 95448255744, 94190363520, 92927419520, 91659423744, 90386376192, 89108276864,
  87825125760, 86536922880, 85243668224, 83945361792, 82642003584, 81333593600, 80020131840, 78701618304, 77378052992, 76049435904,
  74715767040, 73377046400, 72033273984, 70684449792, 69330573824, 67971646080, 66607666560, 65238635264, 63864552192, 62485417344,
  61101230720, 59711992320, 58317702144, 56918360192, 55513966464, 54104520960, 52690023680, 51270474624, 49845873792, 48416221184,
  46981516800, 45541760640, 44096952704, 42647092992, 41192181504, 39732218240, 38267203200, 36797136384, 35322017792, 33841847424,
  32356625280, 30866351360, 29371025664, 27870648192, 26365218944, 24854737920, 23339205120, 21818620544, 20292984192, 18762296064,
  17226556160, 15685764480, 14139921024, 12589025792, 11033078784, 9472080000, 7906029440, 6334927104, 4758772992, 3177567104,
  1591309440, 0]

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
[0, 227548918, 454378361, 680488327, 905878815, 1130549823, 1354501348, 1577733389, 1800245943, 2022039007,
  2243112580, 2463466658, 2683101239, 2902016320, 3120211897, 3337687968, 3554444530, 3770481580, 3985799114, 4200397130,
  4414275623, 4627434591, 4839874031, 5051593939, 5262594311, 5472875145, 5682436437, 5891278185, 6099400385, 6306803034,
  6513486129, 6719449667, 6924693645, 7129218061, 7333022912, 7536108196, 7738473910, 7940120052, 8141046621, 8341253614,
  8540741030, 8739508868, 8937557126, 9134885803, 9331494899, 9527384413, 9722554344, 9917004693, 10110735460, 10303746645,
  10496038248, 10687610271, 10878462715, 11068595581, 11258008871, 11446702587, 11634676731, 11821931306, 12008466314, 12194281759,
  12379377644, 12563753973, 12747410750, 12930347979, 13112565664, 13294063810, 13474842423, 13654901507, 13834241068, 14012861112,
  14190761645, 14367942673, 14544404203, 14720146241, 14895168795, 15069471871, 15243055477, 15415919620, 15588064308, 15759489548,
  15930195348, 16100181716, 16269448661, 16437996190, 16605824311, 16772933032, 16939322362, 17104992308, 17269942879, 17434174082,
  17597685925, 17760478416, 17922551562, 18083905370, 18244539847, 18404455000, 18563650835, 18722127357, 18879884572, 19036922485,
  19193241101, 19348840423, 19503720454, 19657881197, 19811322653, 19964044823, 20116047707, 20267331304, 20417895612, 20567740628,
  20716866348, 20865272765, 21012959873, 21159927663, 21306176124, 21451705245, 21596515012, 21740605409, 21883976421, 22026628030,
  22168560217, 22309772963, 22450266247, 22590040049, 22729094347, 22867429119, 23005044343, 23141939997, 23278116058, 23413572504,
  23548309312, 23682326461, 23815623928, 23948201692, 24080059731, 24211198025, 24341616554, 24471315299, 24600294241, 24728553363,
  24856092647, 24982912077, 25109011639, 25234391318, 25359051101, 25482990977, 25606210934, 25728710964, 25850491058, 25971551209,
  26091891411, 26211511660, 26330411952, 26448592287, 26566052663, 26682793082, 26798813547, 26914114061, 27028694630, 27142555261,
  27255695963, 27368116746, 27479817622, 27590798604, 27701059706, 27810600945, 27919422338, 28027523905, 28134905666, 28241567642,
  28347509858, 28452732337, 28557235106, 28661018191, 28764081621, 28866425425, 28968049634, 29068954279, 29169139393, 29268605010,
  29367351164, 29465377890, 29562685225, 29659273205, 29755141868, 29850291251, 29944721394, 30038432335, 30131424114, 30223696771,
  30315250345, 30406084876, 30496200404, 30585596969, 30674274611, 30762233369, 30849473281, 30935994387, 31021796724, 31106880329,
  31191245238, 31274891487, 31357819110, 31440028139, 31521518606, 31602290541, 31682343973, 31761678928, 31840295430, 31918193502,
  31995373164, 32071834434, 32147577327, 32222601855, 32296908027, 32370495849, 32443365324, 32515516451, 32586949225, 32657663637,
  32727659673, 32796937316, 32865496543, 32933337326, 33000459633, 33066863424, 33132548655, 33197515274, 33261763224, 33325292440,
  33388102850, 33450194374, 33511566924, 33572220402, 33632154702, 33691369709, 33749865296, 33807641326, 33864697649, 33921034105,
  33976650519, 34031546702, 34085722450, 34139177543, 34191911743, 34243924829, 34295216599, 34345786869, 34395635471, 34444762251,
  34493167074, 34540849823, 34587810393, 34634048693, 34679564647, 34724358192, 34768429281, 34811777878, 34854403960, 34896307518,
  34937488554, 34977947082, 35017683126, 35056696723, 35094987919, 35132556771, 35169403346, 35205527719, 35240929975, 35275610208,
  35309568520, 35342805021, 35375319829, 35407113068, 35438184870, 35468535373, 35498164722, 35527073067, 35555260565, 35582727376,
  35609473666, 35635499605, 35660805367, 35685391131, 35709257077, 35732403396, 35754830289, 35776537960, 35797526614, 35817796456,
  35837347692, 35856180528, 35874295170, 35891691824, 35908370699, 35924332002, 35939575940, 35954102717, 35967912533, 35981005586,
  35993382070, 36005042177, 36015986094, 36026214005, 36035726087, 36044522514, 36052603454, 36059969068, 36066619514, 36072554941,
  36077775495, 36082281315, 36086072532, 36089149269, 36091511639, 36093159747, 36094093687, 36094313545, 36093819395, 36092611300,
  36090689311, 36088053468, 36084703799, 36080640318, 36075863026, 36070371911, 36064166947, 36057248092, 36049615287, 36041268459,
  36032207516, 36022432349, 36011942831, 36000738816, 35988820139, 35976186613, 35962838031, 35948774164, 35933994760, 35918499544,
  35902288216, 35885360450, 35867715895, 35849354170, 35830274867, 35810477549, 35789961747, 35768726962, 35746772659, 35724098269,
  35700703186, 35676586765, 35651748322, 35626187129, 35599902416, 35572893365, 35545159111, 35516698738, 35487511274, 35457595691,
  35426950899, 35395575745, 35363469006, 35330629387, 35297055513, 35262745924, 35227699070, 35191913299, 35155386850, 35118117842,
  35080104257, 35041343927, 35001834507, 34961573442, 34920562856, 34878804916, 34836301670, 34793055004, 34749066851, 34704339108,
  34658874353, 34612673804, 34565739288, 34518072594, 34469675474, 34420549643, 34370696778, 34320118519, 34268816469, 34216792148,
  34164047084, 34110582767, 34056400649, 34001502145, 33945888632, 33889561401, 33832521752, 33774770949, 33716310215, 33657140736,
  33597263609, 33536679942, 33475390804, 33413397225, 33350700196, 33287300666, 33223199547, 33158397709, 33092895928, 33026694994,
  32959795656, 32892198621, 32823904555, 32754914081, 32685228457, 32614849456, 32543777442, 32472012852, 32399555961, 32326407002,
  32252566280, 32178033936, 32102810065, 32026895447, 31950290078, 31872993906, 31795006832, 31716328706, 31636959331, 31556898460,
  31476145925, 31394701376, 31312564410, 31229734570, 31146211484, 31061994587, 30977083256, 30891476956, 30805174950, 30718176884,
  30630482046, 30542089513, 30452998300, 30363207357, 30272715570, 30181521918, 30089625152, 29997023952, 29903716927, 29809702613,
  29714979645, 29619546407, 29523401203, 29426542258, 29328967976, 29230676550, 29131665685, 29031933414, 28931477581, 28830295763,
  28728385754, 28625744901, 28522370845, 28418260673, 28313411657, 28207820868, 28101485241, 27994401610, 27886566649, 27777976859,
  27668628625, 27558518177, 27447641585, 27335994767, 27223573425, 27110373262, 26996389588, 26881617505, 26766051894, 26649687401,
  26532518419, 26414539079, 26295743221, 26176124383, 26055675774, 25934390336, 25812260513, 25689278331, 25565435361, 25440722675,
  25315130792, 25188649625, 25061268404, 24932975632, 24803758891, 24673604775, 24542498733, 24410424868, 24277365694, 24143301770,
  24008211252, 23872069229, 23734846005, 23597147132, 23458980534, 23320332830, 23181185037, 23041545096, 22901410126, 22760870823,
  22619752887, 22478136603, 22336018959, 22193396903, 22050267340, 21906627131, 21762473095, 21617802005, 21472604686, 21326883726,
  21180635757, 21033857361, 20886545071, 20738695368, 20590298489, 20441357007, 20291867241, 20141825465, 19991227871, 19840064137,
  19688336822, 19536041962, 19383175501, 19229733331, 19075711277, 18921105095, 18765910470, 18610116087, 18453724419, 18296730928,
  18139130995, 17980919921, 17822092923, 17662732908, 17502908255, 17342437624, 17181330628, 17019566988, 16857141204, 16694063063,
  16530311477, 16365880652, 16200859705, 16035147444, 15868737688, 15701624161, 15533800426, 15365259926, 15195995985, 15026018900,
  14855304509, 14683845690, 14511635126, 14338683373, 14164964751, 13990471469, 13815214236, 13639166114, 13462376296, 13284797923,
  13106402739, 12927181739, 12747125645, 12566224961, 12384490797, 12201892242, 12018419015, 11834060574, 11648806040, 11462666723,
  11275608610, 11087619845, 10898688239, 10708835534, 10518032579, 10326213992, 10133420322, 9939625095, 9744791197, 9548944487,
  9352024805, 9154067575, 8954998402, 8754838487, 8553559038, 8351139232, 8147563160, 7942806548, 7736843918, 7529656374,
  7321220281, 7111511139, 6900505224, 6688170225, 6474502106, 6259445536, 6042968686, 5825037998, 5605617738, 5384669711,
  5162154137, 4938027462, 4712244259, 4484755191, 4255518810, 4024463254, 3791526723, 3556642189, 3319736131, 3080727859,
  2839528947, 2596040834, 2350157960, 2101749230, 1850673680, 1596769206, 1339846223, 1079682211, 816005508, 548484337,
  276698231, 0]

private def eVec130 : List Nat :=
[0, 6846904, 13678652, 20495101, 27296107, 34081530, 40851227, 47605058, 54342883, 61064564,
  67769961, 74458937, 81131356, 87787080, 94425974, 101047905, 107652736, 114240336, 120810572, 127363311,
  133898424, 140415778, 146915246, 153396697, 159860005, 166305040, 172731678, 179139792, 185529257, 191899949,
  198251744, 204584519, 210898153, 217192523, 223467511, 229722995, 235958857, 242174978, 248371242, 254547532,
  260703732, 266839726, 272955401, 279050643, 285125339, 291179377, 297212646, 303225037, 309216438, 315186742,
  321135840, 327063626, 332969992, 338854833, 344718045, 350559523, 356379164, 362176866, 367952526, 373706045,
  379437322, 385146257, 390832753, 396496712, 402138036, 407756630, 413352399, 418925248, 424475084, 430001813,
  435505344, 440985585, 446442446, 451875837, 457285670, 462671856, 468034309, 473372942, 478687669, 483978405,
  489245067, 494487571, 499705835, 504899777, 510069317, 515214374, 520334869, 525430725, 530501863, 535548206,
  540569679, 545566206, 550537714, 555484127, 560405375, 565301384, 570172083, 575017403, 579837273, 584631624,
  589400389, 594143500, 598860892, 603552497, 608218252, 612858091, 617471953, 622059774, 626621493, 631157049,
  635666381, 640149430, 644606137, 649036446, 653440298, 657817637, 662168408, 666492556, 670790027, 675060768,
  679304726, 683521851, 687712090, 691875395, 696011716, 700121005, 704203213, 708258295, 712286205, 716286897,
  720260327, 724206451, 728125228, 732016614, 735880570, 739717054, 743526028, 747307453, 751061291, 754787505,
  758486060, 762156920, 765800050, 769415418, 773002990, 776562734, 780094619, 783598615, 787074693, 790522823,
  793942979, 797335132, 800699257, 804035329, 807343322, 810623214, 813874981, 817098600, 820294052, 823461315,
  826600369, 829711196, 832793777, 835848096, 838874135, 841871879, 844841314, 847782424, 850695197, 853579620,
  856435681, 859263369, 862062675, 864833587, 867576099, 870290202, 872975888, 875633152, 878261987, 880862389,
  883434354, 885977877, 888492958, 890979593, 893437781, 895867522, 898268817, 900641665, 902986070, 905302033,
  907589557, 909848646, 912079306, 914281540, 916455355, 918600758, 920717756, 922806357, 924866569, 926898402,
  928901867, 930876973, 932823732, 934742156, 936632258, 938494051, 940327549, 942132766, 943909719, 945658422,
  947378892, 949071147, 950735203, 952371081, 953978797, 955558373, 957109828, 958633183, 960128459, 961595678,
  963034863, 964446037, 965829224, 967184447, 968511732, 969811104, 971082590, 972326214, 973542005, 974729990,
  975890198, 977022656, 978127394, 979204441, 980253829, 981275587, 982269747, 983236341, 984175400, 985086958,
  985971048, 986827703, 987656958, 988458847, 989233405, 989980670, 990700677, 991393465, 992059075, 992697545,
  993308917, 993893234, 994450539, 994980876, 995484290, 995960828, 996410535, 996833461, 997229653, 997599160,
  997942034, 998258326, 998548086, 998811369, 999048226, 999258713, 999442884, 999600796, 999732503, 999838063,
  999917535, 999970975, 999998444, 1000000000, 999975704, 999925617, 999849801, 999748316, 999621226, 999468595,
  999290484, 999086960, 998858086, 998603928, 998324551, 998020022, 997690407, 997335774, 996956190, 996551724,
  996122442, 995668416, 995189713, 994686404, 994158558, 993606247, 993029540, 992428509, 991803226, 991153763,
  990480191, 989782584, 989061013, 988315553, 987546277, 986753258, 985936570, 985096287, 984232485, 983345238,
  982434621, 981500708, 980543577, 979563301, 978559958, 977533623, 976484372, 975412283, 974317431, 973199894,
  972059748, 970897070, 969711939, 968504431, 967274624, 966022596, 964748424, 963452186, 962133961, 960793827,
  959431862, 958048143, 956642751, 955215763, 953767258, 952297314, 950806011, 949293426, 947759640, 946204730,
  944628776, 943031857, 941414051, 939775438, 938116097, 936436106, 934735546, 933014494, 931273030, 929511233,
  927729183, 925926957, 924104636, 922262298, 920400022, 918517887, 916615972, 914694356, 912753117, 910792336,
  908812089, 906812456, 904793516, 902755347, 900698028, 898621637, 896526252, 894411951, 892278814, 890126917,
  887956339, 885767158, 883559452, 881333299, 879088839, 876826215, 874545566, 872247030, 869930746, 867596849,
  865245475, 862876759, 860490834, 858087832, 855667885, 853231123, 850777675, 848307670, 845821236, 843318498,
  840799581, 838264611, 835713711, 833147004, 830564610, 827966651, 825353247, 822724516, 820080575, 817421543,
  814747535, 812058667, 809355052, 806636804, 803904036, 801156860, 798395385, 795619723, 792829982, 790026271,
  787208697, 784377367, 781532386, 778673860, 775801892, 772916587, 770018046, 767106372, 764181666, 761244027,
  758293556, 755330351, 752354510, 749366130, 746365307, 743352138, 740326718, 737289139, 734239497, 731177884,
  728104392, 725019112, 721922135, 718813551, 715693450, 712561919, 709419047, 706264921, 703099628, 699923253,
  696735882, 693537599, 690328489, 687108634, 683878117, 680637021, 677385426, 674123414, 670851064, 667568456,
  664275669, 660972781, 657659870, 654337013, 651004287, 647661767, 644309529, 640947647, 637576197, 634195250,
  630804881, 627405162, 623996165, 620577960, 617150620, 613714214, 610268812, 606814483, 603351296, 599879319,
  596398620, 592909265, 589411321, 585904855, 582389932, 578866617, 575334974, 571795068, 568246962, 564690720,
  561126403, 557554074, 553973794, 550385626, 546789628, 543185863, 539574388, 535955265, 532328550, 528694304,
  525052584, 521403447, 517746950, 514083150, 510412104, 506733866, 503048493, 499356038, 495656558, 491950105,
  488236733, 484516496, 480789447, 477062398, 473335349, 469608300, 465881250, 462154200, 458427150, 454700100,
  450973050, 447246000, 443518950, 439791900, 436064850, 432337800, 428610750, 424883700, 421156650, 417429600,
  413702550, 409975500, 406248450, 402521400, 398794350, 395067300, 391340250, 387613200, 383886150, 380159100,
  376432050, 372705000, 368977950, 365250900, 361523850, 357796800, 354069750, 350342700, 346615650, 342888600,
  339161550, 335434500, 331707450, 327980400, 324253350, 320526300, 316799250, 313072200, 309345150, 305618100,
  301891050, 298164000, 294436950, 290709900, 286982850, 283255800, 279528750, 275801700, 272074650, 268347600,
  264620550, 260893500, 257166450, 253439400, 249712350, 245985300, 242258250, 238531200, 234804150, 231077100,
  227350050, 223623000, 219895950, 216168900, 212441850, 208714800, 204987750, 201260700, 197533650, 193806600,
  190079550, 186352500, 182625450, 178898400, 175171350, 171444300, 167717250, 163990200, 160263150, 156536100,
  152809050, 149082000, 145354950, 141627900, 137900850, 134173800, 130446750, 126719700, 122992650, 119265600,
  115538550, 111811500, 108084450, 104357400, 100630350, 96903300, 93176250, 89449200, 85722150, 81995100,
  78268050, 74541000, 70813950, 67086900, 63359850, 59632800, 55905750, 52178700, 48451650, 44724600,
  40997550, 37270500, 33543450, 29816400, 26089350, 22362300, 18635250, 14908200, 11181150, 7454100,
  3727050, 0]

private def u130 : List Nat :=
[0, 227548919, 454378362, 680488328, 905878816, 1130549824, 1354501349, 1577733390, 1800245944, 2022039008,
  2243112581, 2463466659, 2683101240, 2902016321, 3120211898, 3337687969, 3554444531, 3770481581, 3985799115, 4200397131,
  4414275624, 4627434592, 4839874032, 5051593940, 5262594312, 5472875146, 5682436438, 5891278186, 6099400386, 6306803035,
  6513486130, 6719449668, 6924693646, 7129218062, 7333022913, 7536108197, 7738473911, 7940120053, 8141046622, 8341253616,
  8540741032, 8739508870, 8937557128, 9134885805, 9331494901, 9527384415, 9722554346, 9917004695, 10110735462, 10303746647,
  10496038250, 10687610273, 10878462717, 11068595583, 11258008873, 11446702589, 11634676733, 11821931308, 12008466316, 12194281761,
  12379377646, 12563753975, 12747410752, 12930347981, 13112565666, 13294063812, 13474842425, 13654901509, 13834241070, 14012861114,
  14190761647, 14367942675, 14544404205, 14720146243, 14895168797, 15069471873, 15243055479, 15415919622, 15588064310, 15759489550,
  15930195350, 16100181718, 16269448663, 16437996193, 16605824314, 16772933035, 16939322365, 17104992311, 17269942882, 17434174085,
  17597685928, 17760478419, 17922551565, 18083905373, 18244539850, 18404455003, 18563650838, 18722127360, 18879884575, 19036922488,
  19193241104, 19348840426, 19503720457, 19657881200, 19811322656, 19964044826, 20116047710, 20267331307, 20417895615, 20567740631,
  20716866351, 20865272768, 21012959876, 21159927666, 21306176127, 21451705248, 21596515015, 21740605412, 21883976424, 22026628033,
  22168560220, 22309772966, 22450266250, 22590040052, 22729094350, 22867429122, 23005044346, 23141940000, 23278116061, 23413572507,
  23548309315, 23682326464, 23815623931, 23948201695, 24080059734, 24211198028, 24341616557, 24471315302, 24600294245, 24728553367,
  24856092651, 24982912081, 25109011643, 25234391322, 25359051105, 25482990981, 25606210938, 25728710968, 25850491062, 25971551213,
  26091891415, 26211511664, 26330411956, 26448592291, 26566052667, 26682793086, 26798813551, 26914114065, 27028694634, 27142555265,
  27255695967, 27368116750, 27479817626, 27590798608, 27701059710, 27810600949, 27919422342, 28027523909, 28134905670, 28241567646,
  28347509862, 28452732341, 28557235110, 28661018195, 28764081625, 28866425429, 28968049638, 29068954283, 29169139397, 29268605014,
  29367351168, 29465377894, 29562685229, 29659273209, 29755141872, 29850291255, 29944721398, 30038432339, 30131424118, 30223696775,
  30315250349, 30406084880, 30496200408, 30585596973, 30674274615, 30762233373, 30849473285, 30935994391, 31021796728, 31106880333,
  31191245242, 31274891491, 31357819114, 31440028143, 31521518610, 31602290545, 31682343977, 31761678932, 31840295434, 31918193506,
  31995373168, 32071834438, 32147577331, 32222601859, 32296908031, 32370495853, 32443365328, 32515516455, 32586949229, 32657663641,
  32727659677, 32796937320, 32865496547, 32933337330, 33000459637, 33066863428, 33132548659, 33197515278, 33261763228, 33325292444,
  33388102854, 33450194378, 33511566928, 33572220406, 33632154706, 33691369713, 33749865300, 33807641330, 33864697653, 33921034109,
  33976650523, 34031546706, 34085722454, 34139177547, 34191911747, 34243924833, 34295216603, 34345786873, 34395635475, 34444762255,
  34493167078, 34540849827, 34587810397, 34634048697, 34679564651, 34724358196, 34768429285, 34811777882, 34854403964, 34896307522,
  34937488558, 34977947086, 35017683130, 35056696727, 35094987923, 35132556775, 35169403350, 35205527723, 35240929979, 35275610212,
  35309568524, 35342805025, 35375319833, 35407113072, 35438184874, 35468535377, 35498164726, 35527073071, 35555260569, 35582727380,
  35609473670, 35635499609, 35660805371, 35685391135, 35709257081, 35732403400, 35754830293, 35776537964, 35797526618, 35817796460,
  35837347696, 35856180532, 35874295174, 35891691828, 35908370703, 35924332006, 35939575944, 35954102721, 35967912537, 35981005590,
  35993382074, 36005042181, 36015986098, 36026214009, 36035726091, 36044522518, 36052603458, 36059969072, 36066619518, 36072554945,
  36077775499, 36082281319, 36086072536, 36089149273, 36091511643, 36093159751, 36094093691, 36094313549, 36093819399, 36092611304,
  36090689315, 36088053472, 36084703803, 36080640322, 36075863030, 36070371915, 36064166951, 36057248096, 36049615291, 36041268463,
  36032207520, 36022432353, 36011942835, 36000738820, 35988820143, 35976186617, 35962838035, 35948774168, 35933994764, 35918499548,
  35902288220, 35885360454, 35867715899, 35849354174, 35830274871, 35810477553, 35789961751, 35768726966, 35746772663, 35724098273,
  35700703190, 35676586769, 35651748326, 35626187133, 35599902420, 35572893369, 35545159115, 35516698742, 35487511278, 35457595695,
  35426950903, 35395575749, 35363469010, 35330629391, 35297055517, 35262745928, 35227699074, 35191913303, 35155386854, 35118117846,
  35080104261, 35041343931, 35001834511, 34961573446, 34920562860, 34878804920, 34836301674, 34793055008, 34749066855, 34704339112,
  34658874357, 34612673808, 34565739292, 34518072598, 34469675478, 34420549647, 34370696782, 34320118523, 34268816473, 34216792152,
  34164047088, 34110582771, 34056400653, 34001502149, 33945888636, 33889561405, 33832521756, 33774770953, 33716310219, 33657140740,
  33597263613, 33536679946, 33475390808, 33413397229, 33350700200, 33287300670, 33223199551, 33158397713, 33092895932, 33026694998,
  32959795660, 32892198625, 32823904559, 32754914085, 32685228461, 32614849460, 32543777446, 32472012856, 32399555965, 32326407006,
  32252566284, 32178033940, 32102810069, 32026895450, 31950290081, 31872993909, 31795006835, 31716328709, 31636959334, 31556898463,
  31476145928, 31394701379, 31312564413, 31229734573, 31146211487, 31061994590, 30977083259, 30891476959, 30805174953, 30718176887,
  30630482049, 30542089516, 30452998303, 30363207360, 30272715573, 30181521921, 30089625155, 29997023955, 29903716930, 29809702616,
  29714979648, 29619546410, 29523401206, 29426542261, 29328967979, 29230676553, 29131665688, 29031933417, 28931477584, 28830295766,
  28728385757, 28625744904, 28522370848, 28418260676, 28313411660, 28207820871, 28101485244, 27994401613, 27886566652, 27777976862,
  27668628628, 27558518180, 27447641588, 27335994770, 27223573428, 27110373265, 26996389591, 26881617508, 26766051897, 26649687404,
  26532518422, 26414539082, 26295743224, 26176124386, 26055675777, 25934390339, 25812260516, 25689278334, 25565435364, 25440722678,
  25315130795, 25188649628, 25061268407, 24932975635, 24803758894, 24673604778, 24542498736, 24410424870, 24277365696, 24143301772,
  24008211254, 23872069231, 23734846007, 23597147134, 23458980536, 23320332832, 23181185039, 23041545098, 22901410128, 22760870825,
  22619752889, 22478136605, 22336018961, 22193396905, 22050267342, 21906627133, 21762473097, 21617802007, 21472604688, 21326883728,
  21180635759, 21033857363, 20886545073, 20738695370, 20590298491, 20441357009, 20291867243, 20141825467, 19991227873, 19840064139,
  19688336824, 19536041964, 19383175503, 19229733333, 19075711279, 18921105097, 18765910472, 18610116089, 18453724421, 18296730930,
  18139130997, 17980919923, 17822092925, 17662732910, 17502908257, 17342437626, 17181330630, 17019566990, 16857141206, 16694063065,
  16530311479, 16365880654, 16200859707, 16035147446, 15868737690, 15701624163, 15533800428, 15365259928, 15195995987, 15026018902,
  14855304511, 14683845692, 14511635128, 14338683375, 14164964752, 13990471470, 13815214237, 13639166115, 13462376297, 13284797924,
  13106402740, 12927181740, 12747125646, 12566224962, 12384490798, 12201892243, 12018419016, 11834060575, 11648806041, 11462666724,
  11275608611, 11087619846, 10898688240, 10708835535, 10518032580, 10326213993, 10133420323, 9939625096, 9744791198, 9548944488,
  9352024806, 9154067576, 8954998403, 8754838488, 8553559039, 8351139233, 8147563161, 7942806549, 7736843919, 7529656375,
  7321220282, 7111511140, 6900505225, 6688170226, 6474502107, 6259445537, 6042968687, 5825037999, 5605617739, 5384669712,
  5162154138, 4938027463, 4712244260, 4484755192, 4255518811, 4024463255, 3791526724, 3556642190, 3319736132, 3080727860,
  2839528948, 2596040835, 2350157961, 2101749231, 1850673681, 1596769207, 1339846224, 1079682212, 816005509, 548484338,
  276698232, 0]

private def c169_out : List Nat :=
[0, 206001361, 411366844, 616096159, 820189016, 1023645124, 1226464195, 1428645939, 1630190068, 1831096293,
  2031364327, 2230993883, 2429984674, 2628336415, 2826048821, 3023121607, 3219554491, 3415347189, 3610499420, 3805010904,
  3998881360, 4192110510, 4384698076, 4576643781, 4767947350, 4958608508, 5148626981, 5338002497, 5526734786, 5714823577,
  5902268601, 6089069591, 6275226280, 6460738404, 6645605699, 6829827902, 7013404753, 7196335991, 7378621358, 7560260597,
  7741253453, 7921599670, 8101298996, 8280351180, 8458755971, 8636513121, 8813622382, 8990083508, 9165896255, 9341060380,
  9515575641, 9689441797, 9862658610, 10035225841, 10207143255, 10378410616, 10549027691, 10718994247, 10888310054, 11056974881,
  11224988500, 11392350683, 11559061204, 11725119838, 11890526361, 12055280550, 12219382183, 12382831040, 12545626901, 12707769547,
  12869258761, 13030094325, 13190276024, 13349803643, 13508676968, 13666895785, 13824459881, 13981369044, 14137623062, 14293221725,
  14448164822, 14602452143, 14756083479, 14909058620, 15061377358, 15213039484, 15364044789, 15514393065, 15664084103, 15813117695,
  15961493632, 16109211706, 16256271708, 16402673428, 16548416657, 16693501184, 16837926798, 16981693288, 17124800441, 17267248044,
  17409035882, 17550163740, 17690631401, 17830438647, 17969585259, 18108071015, 18245895693, 18383059067, 18519560911, 18655400996,
  18790579091, 18925094961, 19058948370, 19192139078, 19324666843, 19456531419, 19587732556, 19718270001, 19848143496, 19977352780,
  20105897586, 20233777642, 20360992672, 20487542393, 20613426516, 20738644745, 20863196778, 20987082303, 21110301022, 21232852653,
  21354736930, 21475953599, 21596502419, 21716383160, 21835595605, 21954139549, 22072014798, 22189221169, 22305758491, 22421626604,
  22536825358, 22651354615, 22765214246, 22878404132, 22990924165, 23102774247, 23213954289, 23324464211, 23434303943, 23543473424,
  23651972601, 23759801431, 23866959881, 23973447925, 24079265545, 24184412732, 24288889484, 24392695807, 24495831714, 24598297226,
  24700092370, 24801217181, 24901671700, 25001455974, 25100570058, 25199014013, 25296787905, 25393891807, 25490325797, 25586089960,
  25681184386, 25775609168, 25869364407, 25962450210, 26054866687, 26146613952, 26237692123, 26328101324, 26417841682, 26506913328,
  26595316398, 26683051030, 26770117367, 26856515554, 26942245740, 27027308077, 27111702719, 27195429824, 27278489552, 27360882065,
  27442607527, 27523666105, 27604057967, 27683783283, 27762842224, 27841234964, 27918961677, 27996022537, 28072417722, 28148147408,
  28223211772, 28297610993, 28371345248, 28444414716, 28516819574, 28588560000, 28659636172, 28730048269, 28799796477, 28868880978,
  28937301954, 29005059585, 29072154049, 29138585522, 29204354178, 29269460188, 29333903723, 29397684952, 29460804040, 29523261149,
  29585056438, 29646190060, 29706662166, 29766472903, 29825622413, 29884110833, 29941938297, 29999104933, 30055610865, 30111456210,
  30166641082, 30221165587, 30275029827, 30328233900, 30380777896, 30432661899, 30483885984, 30534450221, 30584354672, 30633599391,
  30682184424, 30730109808, 30777375572, 30823981736, 30869928311, 30915215299, 30959842691, 31003810470, 31047118608, 31089767065,
  31131755791, 31173084724, 31213753790, 31253762903, 31293111963, 31331800859, 31369829465, 31407197642, 31443905235, 31479952075,
  31515337978, 31550062743, 31584126153, 31617527973, 31650267951, 31682345816, 31713761278, 31744514028, 31774603735, 31804030048,
  31832792594, 31860890975, 31888324771, 31915093534, 31941196792, 31966634043, 31991404759, 32015508380, 32038944314, 32061711938,
  32083810591, 32105239577, 32125998160, 32146085563, 32165500964, 32184243494, 32202312234, 32219706211, 32236424394, 32252465687,
  32267828927, 32282512873, 32296516199, 32309837484, 32322475198, 32334427677, 32345696670, 32356284271, 32366192723, 32375423695,
  32383978837, 32391859753, 32399068052, 32405605322, 32411473131, 32416673026, 32421206508, 32425075083, 32428280237, 32430823436,
  32432706124, 32433929698, 32434495509, 32434404940, 32433659409, 32432260204, 32430208563, 32427505816, 32424153245, 32420152138,
  32415503904, 32410209732, 32404270762, 32397688142, 32390463057, 32382596613, 32374089895, 32364943967, 32355159871, 32344738630,
  32333681274, 32321988813, 32309662205, 32296702387, 32283110305, 32268886883, 32254033088, 32238549800, 32222437784, 32205697846,
  32188330770, 32170337872, 32151719429, 32132476192, 32112608889, 32092118227, 32071004888, 32049269533, 32026912800, 32003935305,
  31980337604, 31956120266, 31931283838, 31905828842, 31879755776, 31853065115, 31825757274, 31797832680, 31769291735, 31740134818,
  31710362282, 31679974418, 31648971529, 31617353894, 31585121765, 31552275370, 31518814909, 31484740557, 31450052461, 31414750702,
  31378835374, 31342306544, 31305164251, 31267408505, 31229039290, 31190057078, 31150462744, 31110256086, 31069436958, 31028005095,
  30985960202, 30943302044, 30900030261, 30856144462, 30811644785, 30766530768, 30720801917, 30674457702, 30627497558, 30579920885,
  30531727047, 30482915473, 30433485451, 30383436233, 30332767031, 30281477124, 30229565643, 30177031678, 30123874389, 30070092780,
  30015686153, 29960653536, 29904993796, 29848705752, 29791788178, 29734239796, 29676059402, 29617245617, 29557797009, 29497712092,
  29436989324, 29375627238, 29313624177, 29250978421, 29187688189, 29123751839, 29059167566, 28993933189, 28928046779, 28861506263,
  28794309359, 28726453953, 28657937586, 28588758023, 28518912602, 28448398803, 28377213950, 28305355259, 28232819868, 28159604789,
  28085706900, 28011122985, 27935849708, 27859883607, 27783221100, 27705858435, 27627791857, 27549017306, 27469530557, 27389327212,
  27308402686, 27226752196, 27144370750, 27061253129, 26977393873, 26892787264, 26807427371, 26721307872, 26634422115, 26546763091,
  26458323396, 26369095190, 26279070156, 26188239440, 26096593613, 26004122525, 25910815247, 25816659951, 25721643752, 25625752515,
  25528970570, 25431280353, 25332661876, 25233091057, 25133130697, 25032840635, 24932248117, 24831258721, 24729870645, 24628077801,
  24525882613, 24423283222, 24320277747, 24216864289, 24113036540, 24008796950, 23904143560, 23799074387, 23693587430, 23587676144,
  23481333899, 23374567737, 23267384785, 23159764432, 23051699819, 22943207493, 22834280563, 22724921568, 22615152197, 22504936675,
  22394267858, 22283148238, 22171585242, 22059566665, 21947090077, 21834153010, 21720752986, 21606887485, 21492559062, 21377765167,
  21262498047, 21146755046, 21030538752, 20913846476, 20796686139, 20679044358, 20560902147, 20442267444, 20323137366, 20203602605,
  20083488858, 19962876409, 19841762242, 19720143302, 19598016490, 19475378665, 19352226642, 19228557192, 19104361136, 18979641059,
  18854393589, 18728615305, 18602302736, 18475452360, 18348054410, 18220111455, 18091619811, 17962575747, 17832975452, 17702808599,
  17572077744, 17440778919, 17308908063, 17176461064, 17043433743, 16909821851, 16775621068, 16640820075, 16505421340, 16369420320,
  16232812391, 16095592848, 15957756904, 15819387460, 15680552889, 15541071846, 15400953939, 15260178882, 15118741169, 14976650581,
  14833886024, 14690441698, 14546406713, 14401679870, 14256254981, 14110125763, 13963285771, 13815728442, 13667447090, 13518452006,
  13368719019, 13218240998, 13067010619, 12915038428, 12762298736, 12608783743, 12454504148, 12299433002, 12143619489, 11987016739,
  11829596485, 11671349710, 11512267125, 11352339222, 11191577098, 11029949829, 10867447120, 10704058416, 10539772822, 10374601635,
  10208510826, 10041488522, 9873522517, 9704634536, 9534795410, 9363939738, 9192108048, 9019273847, 8845399998, 8670512338,
  8494550683, 8317550431, 8139437162, 7960232049, 7779906271, 7598438974, 7415814217, 7232007692, 7046993886, 6860753863,
  6673263948, 6484499599, 6294437044, 6103043923, 5910316147, 5716198328, 5520658577, 5323663268, 5125176597, 4925160290,
  4723574483, 4520375528, 4315517897, 4108952139, 3900636681, 3690499519, 3478478697, 3264507007, 3048510723, 2830408919,
  2610112894, 2387523761, 2162535569, 1935016747, 1704825732, 1471799654, 1235747905, 996446531, 753621724, 506938123,
  255968100, 0]

private def c170_out : List Nat :=
[0, 191304364, 382005799, 572104266, 761599727, 950492146, 1138781488, 1326467718, 1513550802, 1700030707,
  1885907402, 2071180856, 2255851039, 2439917923, 2623381480, 2806241683, 2988498506, 3170151924, 3351201913, 3531648451,
  3711491516, 3890731086, 4069367142, 4247399665, 4424828637, 4601654040, 4777875858, 4953494076, 5128508680, 5302919656,
  5476726991, 5649930674, 5822530693, 5994527039, 6165919703, 6336708675, 6506893949, 6676475517, 6845453374, 7013827514,
  7181597933, 7348764627, 7515327593, 7681286829, 7846642333, 8011394104, 8175542141, 8339086445, 8502027017, 8664363857,
  8826096968, 8987226352, 9147752011, 9307673948, 9466992167, 9625706672, 9783817466, 9941324554, 10098227940, 10254527629,
  10410223625, 10565315934, 10719804560, 10873689508, 11026970783, 11179648390, 11331722334, 11483192619, 11634059249, 11784322229,
  11933981562, 12083037251, 12231489300, 12379337711, 12526582485, 12673223624, 12819261128, 12964694997, 13109525231, 13253751827,
  13397374783, 13540394095, 13682809758, 13824621766, 13965830112, 14106434788, 14246435784, 14385833089, 14524626690, 14662816572,
  14800402720, 14937385116, 15073763740, 15209538570, 15344709583, 15479276752, 15613240050, 15746599446, 15879354906, 16011506395,
  16143053874, 16273997302, 16404336635, 16534071825, 16663202821, 16791729569, 16919652010, 17046970084, 17173683724, 17299792861,
  17425297420, 17550197324, 17674492488, 17798182824, 17921268239, 18043748634, 18165623904, 18286893938, 18407558618, 18527617820,
  18647071414, 18765919260, 18884161210, 19001797109, 19118826792, 19235250103, 19351066895, 19466277033, 19580880394, 19694876863,
  19808266335, 19921048712, 20033223904, 20144791830, 20255752417, 20366105599, 20475851318, 20584989523, 20693520170, 20801443224,
  20908758654, 21015466439, 21121566562, 21227059013, 21331943789, 21436220894, 21539890335, 21642952128, 21745406293, 21847252856,
  21948491850, 22049123314, 22149147290, 22248563826, 22347372975, 22445574794, 22543169346, 22640156697, 22736536918, 22832310083,
  22927476272, 23022035567, 23115988055, 23209333825, 23302072971, 23394205590, 23485731783, 23576651654, 23666965308, 23756672855,
  23845774406, 23934270078, 24022159988, 24109444255, 24196123000, 24282196346, 24367664419, 24452527345, 24536785253, 24620438274,
  24703486538, 24785930179, 24867769330, 24949004125, 25029634701, 25109661193, 25189083738, 25267902473, 25346117536, 25423729064,
  25500737194, 25577142064, 25652943811, 25728142571, 25802738481, 25876731675, 25950122288, 26022910454, 26095096305, 26166679973,
  26237661586, 26308041273, 26377819161, 26446995374, 26515570034, 26583543266, 26650915196, 26717685947, 26783855641, 26849424396,
  26914392325, 26978759540, 27042526148, 27105692252, 27168257955, 27230223354, 27291588543, 27352353611, 27412518642, 27472083714,
  27531048901, 27589414272, 27647179891, 27704345814, 27760912093, 27816878774, 27872245897, 27927013495, 27981181595, 28034750217,
  28087719376, 28140089079, 28191859328, 28243030115, 28293601424, 28343573232, 28392945507, 28441718208, 28489891286, 28537464682,
  28584438328, 28630812146, 28676586048, 28721759936, 28766333702, 28810307226, 28853680379, 28896453019, 28938624992, 28980196132,
  29021166260, 29061535185, 29101302702, 29140468592, 29179032623, 29216994546, 29254354100, 29291111006, 29327264971, 29362815683,
  29397762815, 29432106022, 29465844940, 29498979186, 29531508357, 29563432031, 29594749766, 29625461096, 29655565534, 29685062568,
  29713951663, 29742232257, 29769903762, 29796965563, 29823417014, 29849257439, 29874486132, 29899102352, 29923105324, 29946494234,
  29969268231, 29991426420, 30012967864, 30033891577, 30054196524, 30073881617, 30092945708, 30111387586, 30129205973, 30146399512,
  30162966765, 30178906196, 30194216162, 30208894889, 30222943808, 30236364332, 30249158219, 30261327375, 30272873141, 30283796839,
  30294099746, 30303783148, 30312848312, 30321296485, 30329128897, 30336346732, 30342951184, 30348943426, 30354324614, 30359095885,
  30363258330, 30366812996, 30369760964, 30372103352, 30373841148, 30374975296, 30375506831, 30375436741, 30374766023, 30373495797,
  30371626964, 30369160380, 30366096909, 30362437453, 30358182839, 30353333874, 30347891344, 30341856019, 30335228647, 30328009988,
  30320200781, 30311801717, 30302813467, 30293236712, 30283072114, 30272320377, 30260982124, 30249057861, 30236548137, 30223453483,
  30209774959, 30195512594, 30180666889, 30165238323, 30149227356, 30132634427, 30115459953, 30097704330, 30079367932, 30060451079,
  30040954102, 30020877312, 30000220997, 29978985423, 29957170833, 29934777413, 29911805362, 29888254856, 29864126047, 29839419066,
  29814133981, 29788270875, 29761829808, 29734810814, 29707213903, 29679039062, 29650286251, 29620955406, 29591046397, 29560559108,
  29529493399, 29497849101, 29465626021, 29432823937, 29399443117, 29365484229, 29330946871, 29295830699, 29260135253, 29223860042,
  29187004635, 29149568482, 29111551000, 29072952134, 29033771234, 28994007617, 28953660569, 28912729340, 28871213147, 28829111172,
  28786422662, 28743146727, 28699282440, 28654828836, 28609785018, 28564149943, 28517922529, 28471101762, 28423686476, 28375675802,
  28327068599, 28277863568, 28228059363, 28177654592, 28126647816, 28075037669, 28022822610, 27970001049, 27916571341, 27862531788,
  27807880768, 27752616468, 27696737016, 27640240480, 27583125066, 27525388820, 27467029414, 27408044772, 27348432675, 27288190698,
  27227316583, 27165807731, 27103661766, 27040875889, 26977447441, 26913373610, 26848651478, 26783278049, 26717250203, 26650564688,
  26583218160, 26515207154, 26446528083, 26377177239, 26307150748, 26236444733, 26165055015, 26092977251, 26020206926, 25946739341,
  25872569600, 25797692601, 25722103016, 25645795279, 25568763566, 25491001844, 25412503692, 25333262360, 25253270745, 25172521351,
  25091006250, 25008717039, 24925644783, 24841779975, 24757112392, 24671631037, 24585324020, 24498178400, 24410179995, 24321313094,
  24231560108, 24140901035, 24049311804, 23957334772, 23864968199, 23772271924, 23679273193, 23585877585, 23492083297, 23397884240,
  23303282839, 23208277235, 23112865548, 23017045877, 22920811915, 22824166113, 22727106510, 22629631125, 22531737956, 22433420457,
  22334671999, 22235499624, 22135910459, 22035883893, 21935413067, 21834514528, 21733181385, 21631416177, 21529240594, 21426618859,
  21323543829, 21220017996, 21116048787, 21011623997, 20906741197, 20801397917, 20695591680, 20589319966, 20482585330, 20375385223,
  20267711891, 20159562678, 20050940171, 19941841683, 19832275133, 19722227140, 19611678716, 19500637801, 19389101510, 19277160537,
  19164640578, 19051621916, 18938101537, 18824076384, 18709543359, 18594499321, 18478941086, 18362865423, 18246263155, 18129136865,
  18011483182, 17893298685, 17774579904, 17655323315, 17535519153, 17415169986, 17294272129, 17172821853, 17050815345, 16928242280,
  16805105213, 16681400175, 16557123107, 16432269896, 16306836362, 16180818257, 16054211261, 15927004055, 15799199107, 15670791874,
  15541777732, 15412151976, 15281909819, 15151134163, 15019893379, 14888006124, 14755482004, 14622300735, 14488456810, 14353960010,
  14218789241, 14082938703, 13946497506, 13809364450, 13671533349, 13532997918, 13393751713, 13253788171, 13113100607, 12971699310,
  12829560110, 12686675877, 12543039286, 12398660882, 12253514977, 12107593771, 11960907963, 11813430605, 11665210879, 11516201916,
  11366375449, 11215722462, 11064233665, 10911899549, 10758731212, 10604697730, 10449788808, 10293993891, 10137302085, 9979724686,
  9821227664, 9661799147, 9501426930, 9340132736, 9177887398, 9014625514, 8850387612, 8685147198, 8518867136, 8351573263,
  8183205395, 8013798931, 7843279449, 7671668123, 7498936132, 7325062623, 7150031654, 6973818917, 6796398898, 6617752663,
  6437856536, 6256685974, 6074217206, 5890417873, 5705283885, 5518759854, 5330813890, 5141412369, 4950519485, 4758096966,
  4564104947, 4368499780, 4171235936, 3972263965, 3771542294, 3568998919, 3364571884, 3158193981, 2949791484, 2739283467,
  2526581229, 2311585884, 2094191480, 1874266445, 1651669218, 1426236928, 1197778967, 966071381, 730840361, 491750548,
  248374312, 0]

private def c171_out : List Nat :=
[0, 189504602, 378411941, 566721999, 754434759, 941550205, 1128068321, 1313989093, 1499312507, 1684038550,
  1868167210, 2051698475, 2234632335, 2416968780, 2598707801, 2779849389, 2960393537, 3140340239, 3319689489, 3498441281,
  3676595612, 3854152477, 4031111874, 4207473801, 4383238257, 4558405241, 4732974753, 4906946794, 5080321365, 5253098469,
  5425278109, 5596860288, 5767845010, 5938232280, 6108022104, 6277214488, 6445809438, 6613806962, 6781207067, 6948009762,
  7114215056, 7279822958, 7444833477, 7609246625, 7773062412, 7936280849, 8098901947, 8260925719, 8422352176, 8583181331,
  8743413196, 8903047785, 9062085110, 9220525184, 9378368021, 9535613634, 9692262036, 9848313240, 10003767260, 10158624109,
  10312883799, 10466546344, 10619611756, 10772080047, 10923951230, 11075225316, 11225902316, 11375982241, 11525465101, 11674350906,
  11822639664, 11970331385, 12117426075, 12263923742, 12409824391, 12555128028, 12699834656, 12843944279, 12987456898, 13130372515,
  13272691128, 13414412736, 13555537335, 13696064921, 13835995488, 13975329027, 14114065529, 14252204982, 14389747373, 14526692687,
  14663040906, 14798792011, 14933945980, 15068502788, 15202462409, 15335824814, 15468589970, 15600757843, 15732328394, 15863301583,
  15993677366, 16123455695, 16252636519, 16381219783, 16509205429, 16636593394, 16763383611, 16889576009, 17015170513, 17140167042,
  17264565510, 17388365827, 17511567896, 17634171615, 17756176876, 17877583564, 17998391558, 18118600729, 18238210941, 18357222049,
  18475633900, 18593446332, 18710659191, 18827272332, 18943285621, 19058698932, 19173512152, 19287725177, 19401337909, 19514350260,
  19626762149, 19738573502, 19849784254, 19960394346, 20070403726, 20179812350, 20288620180, 20396827186, 20504433343, 20611438634,
  20717843047, 20823646576, 20928849222, 21033450991, 21137451895, 21240851951, 21343651182, 21445849617, 21547447290, 21648444240,
  21748840512, 21848636154, 21947831219, 22046425766, 22144419856, 22241813555, 22338606934, 22434800066, 22530393029, 22625385904,
  22719778775, 22813571731, 22906764863, 22999358265, 23091352035, 23182746274, 23273541085, 23363736573, 23453332846, 23542330017,
  23630728199, 23718527506, 23805728055, 23892329964, 23978333354, 24063738346, 24148545063, 24232753630, 24316364173, 24399376818,
  24481791693, 24563608926, 24644828646, 24725450983, 24805476066, 24884904025, 24963734991, 25041969094, 25119606464, 25196647230,
  25273091521, 25348939467, 25424191195, 25498846832, 25572906504, 25646370337, 25719238454, 25791510978, 25863188030, 25934269729,
  26004756192, 26074647535, 26143943871, 26212645314, 26280751981, 26348263987, 26415181443, 26481504457, 26547233133, 26612367572,
  26676907872, 26740854125, 26804206424, 26866964857, 26929129506, 26990700450, 27051677763, 27112061513, 27171851763, 27231048572,
  27289651992, 27347662070, 27405078847, 27461902358, 27518132632, 27573769692, 27628813554, 27683264227, 27737121715, 27790386016,
  27843057119, 27895135007, 27946619653, 27997511022, 28047809072, 28097513752, 28146625002, 28195142752, 28243066922, 28290397425,
  28337134163, 28383277027, 28428825897, 28473780644, 28518141128, 28561907197, 28605078686, 28647655420, 28689637209, 28731023852,
  28771815134, 28812010826, 28851610686, 28890614456, 28929021865, 28966832624, 29004046431, 29040662965, 29076681890, 29112102851,
  29146925475, 29181149371, 29214774128, 29247799315, 29280224481, 29312049152, 29343272834, 29373895007, 29403915128, 29433332628,
  29462146912, 29490357357, 29517963312, 29544964095, 29571358993, 29597147260, 29622328115, 29646900740, 29670864278, 29694217831,
  29716960457, 29739091168, 29760608926, 29781512639, 29801801159, 29821473274, 29840527704, 29858963094, 29876778006, 29893970908,
  29910540159, 29926483989, 29941803798, 29956500968, 29970576861, 29984033183, 29996871788, 30009093968, 30020700996, 30031694102,
  30042074523, 30051843479, 30061002171, 30069551782, 30077493451, 30084828324, 30091557531, 30097682181, 30103203367, 30108122137,
  30112439493, 30116156473, 30119274151, 30121793474, 30123715342, 30125040749, 30125770641, 30125905973, 30125447823, 30124397053,
  30122754477, 30120520920, 30117697245, 30114284238, 30110282668, 30105693284, 30100516816, 30094753975, 30088405483, 30081472042,
  30073954306, 30065852910, 30057168498, 30047901697, 30038053175, 30027623518, 30016613199, 30005022733, 29992852615, 29980103869,
  29966776493, 29952870955, 29938387701, 29923327158, 29907689732, 29891475808, 29874685750, 29857319902, 29839378551, 29820861999,
  29801770525, 29782104387, 29761863821, 29741049041, 29719660203, 29697697477, 29675161010, 29652050927, 29628367330, 29604110259,
  29579279770, 29553875894, 29527898640, 29501347991, 29474223907, 29446526323, 29418255148, 29389410227, 29359991420, 29329998561,
  29299431457, 29268289890, 29236573615, 29204282872, 29171418302, 29137979479, 29103966037, 29069377493, 29034213336, 28998473114,
  28962156254, 28925262153, 28887790732, 28849741322, 28811113221, 28771905693, 28732117971, 28691749253, 28650798702, 28609265547,
  28567148880, 28524447757, 28481161195, 28437288280, 28392827952, 28347779113, 28302140733, 28255911631, 28209090920, 28161677444,
  28113669889, 28065066896, 28015867059, 27966068924, 27915671113, 27864672072, 27813070199, 27760863837, 27708051276, 27654630883,
  27600600834, 27545959247, 27490704179, 27434833827, 27378346226, 27321239041, 27263510188, 27205157440, 27146178365, 27086570698,
  27026331833, 26965459389, 26903950561, 26841802686, 26779012948, 26715578424, 26651496117, 26586762904, 26521375531, 26455330653,
  26388624805, 26321254400, 26253215733, 26184504930, 26115118117, 26045051118, 25974299596, 25902859042, 25830724763, 25757891871,
  25684355274, 25610109653, 25535149454, 25459468868, 25383061874, 25305922068, 25228042720, 25149416745, 25070036671, 24989894594,
  24908982139, 24827290400, 24744809906, 24661530470, 24577441137, 24492530065, 24406784364, 24320189912, 24232731068, 24144390321,
  24055147761, 23964979433, 23874425035, 23783482836, 23692151096, 23600489654, 23508525756, 23416164981, 23323405526, 23230241302,
  23136674734, 23042703963, 22948327109, 22853542271, 22758343142, 22662732173, 22566707403, 22470266851, 22373408515, 22276125849,
  22178412224, 22080274682, 21981720350, 21882728617, 21783292624, 21683428918, 21583130608, 21482400233, 21381259483, 21279672581,
  21177632384, 21075141384, 20972207008, 20868817051, 20764969084, 20660660637, 20555889233, 20450652352, 20344952549, 20238787274,
  20132148774, 20025034394, 19917446720, 19809383065, 19700851348, 19591838188, 19482324597, 19372318515, 19261817057, 19150910917,
  19039425791, 18927441962, 18814956415, 18701966095, 18588467903, 18474458698, 18359935296, 18244894466, 18129327031, 18013235574,
  17896616724, 17779467060, 17661783112, 17543561356, 17424792027, 17305477693, 17185614669, 17065199226, 16944227551, 16822689319,
  16700587085, 16577916880, 16454674645, 16330856267, 16206457566, 16081474294, 15955902131, 15829729758, 15702959643, 15575587243,
  15447607934, 15319017011, 15189809687, 15060068864, 14929862913, 14799010491, 14667521204, 14535374768, 14402565676, 14269103709,
  14134967773, 14000152068, 13864745704, 13728647481, 13591851212, 13454350614, 13316139242, 13177210533, 13037557802, 12897191338,
  12756086971, 12614237571, 12471635813, 12328292242, 12184181170, 12039294797, 11893643822, 11747201297, 11600016404, 11452042274,
  11303250640, 11153632486, 11003178522, 10851879239, 10699745735, 10546747086, 10392872997, 10238112913, 10082455940, 9925913374,
  9768451185, 9610057501, 9450720116, 9290460755, 9129250250, 8967023198, 8803820129, 8639614548, 8474369319, 8308110279,
  8140777244, 7972405613, 7802920964, 7632344471, 7460647313, 7287808637, 7113812501, 6938634597, 6762249411, 6584638009,
  6405776715, 6225640986, 6044207051, 5861442551, 5677343396, 5491854198, 5304943067, 5116576379, 4926718328, 4735330642,
  4542373456, 4347803122, 4151574111, 3953636973, 3753950135, 3552441593, 3349049391, 3143706321, 2936338657, 2726865473,
  2515198068, 2301237556, 2084877985, 1865987783, 1644425389, 1420027932, 1192604803, 961932050, 727735863, 489680882,
  247339479, 0]

private def c172_m0 : List Nat :=
[0, 187773218, 374954294, 561543230, 747540029, 932944696, 1117757235, 1301977652, 1485605952, 1668642143,
  1851086232, 2032938227, 2214198136, 2394865970, 2574941738, 2754425451, 2933317121, 3111616760, 3289324380, 3466439995,
  3642963619, 3818895267, 3994234954, 4168982696, 4343138509, 4516702410, 4689674417, 4862054547, 5033842820, 5205039254,
  5375643869, 5545656686, 5715077724, 5883907005, 6052144551, 6219790384, 6386844526, 6553306999, 6719177827, 6884457034,
  7049144643, 7213240679, 7376745166, 7539658128, 7701979591, 7863709579, 8024848118, 8185395232, 8345350948, 8504715290,
  8663488284, 8821669955, 8979260329, 9136259431, 9292667285, 9448483917, 9603709351, 9758343612, 9912386724, 10065838710,
  10218699594, 10370969399, 10522648147, 10673735860, 10824232559, 10974138265, 11123452998, 11272176777, 11420309621, 11567851547,
  11714802572, 11861162711, 12006931979, 12152110390, 12296697956, 12440694689, 12584100598, 12726915692, 12869139978, 13010773462,
  13151816148, 13292268038, 13432129132, 13571399430, 13710078929, 13848167623, 13985665506, 14122572568, 14258888797, 14394614180,
  14529748700, 14664292338, 14798245073, 14931606880, 15064377732, 15196557598, 15328146445, 15459144236, 15589550931, 15719366486,
  15848590853, 15977223981, 16105265814, 16232716292, 16359575351, 16485842922, 16611518932, 16736603301, 16861095946, 16984996777,
  17108305698, 17231022608, 17353147398, 17474679954, 17595620154, 17715967867, 17835722957, 17954885276, 18073454668, 18191430987,
  18308814094, 18425603859, 18541800160, 18657402887, 18772411939, 18886827224, 19000648658, 19113876163, 19226509669, 19338549114,
  19449994443, 19560845607, 19671102564, 19780765278, 19889833721, 19998307871, 20106187711, 20213473231, 20320164427, 20426261299,
  20531763855, 20636672107, 20740986073, 20844705775, 20947831242, 21050362506, 21152299606, 21253642586, 21354391493, 21454546380,
  21554107303, 21653074322, 21751447502, 21849226911, 21946412620, 22043004705, 22139003245, 22234408322, 22329220022, 22423438433,
  22517063646, 22610095755, 22702534858, 22794381055, 22885634448, 22976295141, 23066363241, 23155838858, 23244722104, 23333013091,
  23420711933, 23507818746, 23594333648, 23680256757, 23765588193, 23850328077, 23934476531, 24018033678, 24100999642, 24183374546,
  24265158515, 24346351674, 24426954148, 24506966062, 24586387541, 24665218710, 24743459694, 24821110616, 24898171600, 24974642768,
  25050524242, 25125816143, 25200518591, 25274631704, 25348155600, 25421090394, 25493436200, 25565193130, 25636361294, 25706940801,
  25776931756, 25846334266, 25915148440, 25983374385, 26051012204, 26118061997, 26184523860, 26250397886, 26315684163, 26380382777,
  26444493811, 26508017344, 26570953451, 26633302202, 26695063661, 26756237888, 26816824937, 26876824857, 26936237692, 26995063480,
  27053302253, 27110954036, 27168018850, 27224496708, 27280387617, 27335691577, 27390408582, 27444538621, 27498081674, 27551037714,
  27603406705, 27655188603, 27706383356, 27756990904, 27807011177, 27856444096, 27905289573, 27953547510, 28001217800, 28048300325,
  28094794956, 28140701555, 28186019972, 28230750046, 28274891604, 28318444460, 28361408417, 28403783264, 28445568777, 28486764719,
  28527370839, 28567386871, 28606812534, 28645647532, 28683891554, 28721544271, 28758605338, 28795074393, 28830951055, 28866234925,
  28900925585, 28935022596, 28968525499, 29001433815, 29033747041, 29065464651, 29096586095, 29127110799, 29157038161, 29186367552,
  29215098315, 29243229763, 29270761178, 29297691809, 29324020871, 29349747541, 29374870959, 29399390223, 29423304388, 29446612463,
  29469313408, 29491406131, 29512889481, 29533762246, 29554023147, 29573670830, 29592703858, 29611120702, 29628919726, 29646099165,
  29662660386, 29678604740, 29693933558, 29708648153, 29722750180, 29736241443, 29749123184, 29761396630, 29773062963, 29784123374,
  29794579036, 29804431104, 29813680716, 29822328965, 29830376953, 29837825764, 29844676465, 29850930104, 29856587685, 29861650168,
  29866118548, 29869993856, 29873276998, 29875968833, 29878070312, 29879582341, 29880505835, 29880841829, 29880591146, 29879754561,
  29878332859, 29876326864, 29873737325, 29870564972, 29866810516, 29862474649, 29857558046, 29852061391, 29845985351, 29839330543,
  29832097565, 29824287027, 29815899520, 29806935676, 29797396048, 29787281073, 29776591233, 29765326990, 29753489331, 29741078224,
  29728094103, 29714537383, 29700408458, 29685707702, 29670435469, 29654592092, 29638177883, 29621193099, 29603638011, 29585512868,
  29566817898, 29547553309, 29527719285, 29507315953, 29486343454, 29464801908, 29442691411, 29420012037, 29396763800, 29372946727,
  29348560824, 29323606073, 29298082431, 29271989831, 29245328183, 29218097371, 29190297215, 29161927549, 29132988183, 29103478901,
  29073399461, 29042749593, 29011529512, 28979739829, 28947380098, 28914449929, 28880948819, 28846876235, 28812231703, 28777014630,
  28741224392, 28704860888, 28667923429, 28630411292, 28592323725, 28553659940, 28514419117, 28474600401, 28434203002, 28393225995,
  28351668418, 28309529272, 28266807626, 28223502404, 28179612491, 28135136842, 28090074259, 28044423839, 27998184412, 27951354648,
  27903933175, 27855918573, 27807309376, 27758104191, 27708301453, 27657899546, 27606896803, 27555291503, 27503082000, 27450266460,
  27396842991, 27342809641, 27288164595, 27232905880, 27177031153, 27120538322, 27063425151, 27005689203, 26947328204, 26888339544,
  26828720834, 26768469266, 26707582172, 26646056730, 26583890016, 26521079028, 26457620642, 26393511602, 26328748562, 26263328057,
  26197246501, 26130500189, 26063085250, 25994997812, 25926233703, 25856788590, 25786657970, 25715837157, 25644321271, 25572105229,
  25499183722, 25425551208, 25351201890, 25276129763, 25200328438, 25123791203, 25046510995, 24968480362, 24889691425, 24810135836,
  24729804721, 24648688640, 24566777444, 24484060220, 24400525171, 24316159461, 24230949026, 24144878292, 24057929826, 23970083810,
  23881316404, 23792164633, 23702626793, 23612701152, 23522385970, 23431741086, 23340793746, 23249449528, 23157706630, 23065558964,
  22973008954, 22880054741, 22786694444, 22692926164, 22598743593, 22504149182, 22409140970, 22313716975, 22217875196, 22121609088,
  22024912021, 21927791037, 21830253263, 21732278088, 21633858653, 21535011505, 21435729753, 21336015936, 21235891743, 21135321399,
  21034297760, 20932823318, 20830905500, 20728532101, 20625700691, 20522408802, 20418653956, 20314433633, 20209750388, 20104601671,
  19998979729, 19892881906, 19786310790, 19679263692, 19571748533, 19463751930, 19355254897, 19246265372, 19136780472, 19026890889,
  18916422320, 18805455049, 18693986060, 18582012298, 18469530664, 18356538017, 18243031172, 18129006900, 18014456022, 17899381123,
  17783778831, 17667645725, 17550978334, 17433773136, 17316020364, 17197722587, 17078876121, 16959477235, 16839522118, 16719000443,
  16597914766, 16476261119, 16354035441, 16231233620, 16107851477, 15983884763, 15859329158, 15734173343, 15608419786, 15482063944,
  15355101193, 15227526828, 15099336062, 14970611796, 14841422403, 14711586538, 14581113809, 14449983930, 14318191395, 14185745985,
  14052626606, 13918827458, 13784437651, 13649355986, 13513576275, 13377092235, 13239897421, 13101985270, 12963349096, 12823999190,
  12683911381, 12543078538, 12401493337, 12259166324, 12116071810, 11972201995, 11827567578, 11682141610, 11535973275, 11389015703,
  11241240627, 11092639030, 10943201623, 10792918898, 10641801952, 10489819861, 10336962330, 10183218804, 10028578388, 9873052379,
  9716606748, 9559229622, 9400908795, 9241665992, 9081472044, 8920261550, 8758075038, 8594886015, 8430657344, 8265414862,
  8099098385, 7931743311, 7763275220, 7593715285, 7423034685, 7251212566, 7078232987, 6904071640, 6728703012, 6552108167,
  6374263430, 6195144259, 6014726882, 5832978939, 5649896341, 5465423700, 5279529127, 5092178996, 4903337503, 4712966374,
  4521025745, 4327471968, 4132259515, 3935338935, 3736668655, 3536176671, 3333801027, 3129474515, 2923123409, 2714666783,
  2504015936, 2291071981, 2075728967, 1857855323, 1637309486, 1413928586, 1187522015, 957865819, 724686190, 487647767,
  246322922, 0]

private def c172_out : List Nat :=
[0, 187766066, 374940011, 561521838, 747511550, 932909151, 1117714646, 1301928040, 1485549340, 1668578552,
  1851015684, 2032860745, 2214113743, 2394774688, 2574843590, 2754320460, 2933205310, 3111498151, 3289198997, 3466307861,
  3642824758, 3818749702, 3994082708, 4168823793, 4342972973, 4516530265, 4689495687, 4861869257, 5033650993, 5204840915,
  5375439042, 5545445395, 5714859995, 5883682862, 6051914019, 6219553487, 6386601289, 6553057448, 6718921987, 6884194930,
  7048876301, 7212966124, 7376464423, 7539371223, 7701686550, 7863410428, 8024542882, 8185083938, 8345033621, 8504391957,
  8663158971, 8821334689, 8978919136, 9135912337, 9292314317, 9448125102, 9603344716, 9757973183, 9912010528, 10065456774,
  10218311945, 10370576064, 10522249153, 10673331234, 10823822329, 10973722458, 11123031641, 11271749898, 11419877247, 11567413706,
  11714359291, 11860714019, 12006477904, 12151650959, 12296233198, 12440224631, 12583625268, 12726435118, 12868654189, 13010282486,
  13151320013, 13291766772, 13431622764, 13570887988, 13709562441, 13847646118, 13985139012, 14122041114, 14258352412, 14394072893,
  14529202540, 14663741334, 14797689253, 14931046274, 15063812368, 15195987506, 15327571654, 15458564775, 15588966829, 15718777772,
  15847997556, 15976626130, 16104663439, 16232109422, 16358964016, 16485227151, 16610898754, 16735978746, 16860467043, 16984363555,
  17107668187, 17230380838, 17352501399, 17474029755, 17594965785, 17715309358, 17835060337, 17954218575, 18072783917, 18190756215,
  18308135331, 18424921134, 18541113504, 18656712329, 18771717509, 18886128953, 18999946575, 19113170298, 19225800053, 19337835777,
  19449277415, 19560124917, 19670378242, 19780037355, 19889102227, 19997572836, 20105449165, 20212731204, 20319418949, 20425512401,
  20531011566, 20635916458, 20740227094, 20843943496, 20947065692, 21049593716, 21151527606, 21252867406, 21353613163, 21453764930,
  21553322763, 21652286722, 21750656872, 21848433281, 21945616021, 22042205167, 22138200797, 22233602995, 22328411845, 22422627436,
  22516249859, 22609279208, 22701715581, 22793559078, 22884809800, 22975467852, 23065533341, 23155006377, 23243887072, 23332175537,
  23419871887, 23506976238, 23593488707, 23679409413, 23764738475, 23849476015, 23933622155, 24017177017, 24100140725, 24182513403,
  24264295176, 24345486168, 24426086504, 24506096310, 24585515710, 24664344829, 24742583792, 24820232722, 24897291743, 24973760977,
  25049640547, 25124930573, 25199631174, 25273742470, 25347264577, 25420197611, 25492541686, 25564296914, 25635463405, 25706041267,
  25776030606, 25845431528, 25914244143, 25982468557, 26050104874, 26117153193, 26183613611, 26249486220, 26314771109, 26379468363,
  26443578065, 26507100294, 26570035125, 26632382628, 26694142867, 26755315902, 26815901787, 26875900571, 26935312298, 26994137005,
  27052374725, 27110025483, 27167089299, 27223566187, 27279456153, 27334759197, 27389475314, 27443604493, 27497146713, 27550101947,
  27602470159, 27654251305, 27705445333, 27756052183, 27806071785, 27855504060, 27904348920, 27952606267, 28000275993, 28047357981,
  28093852102, 28139758217, 28185076177, 28229805820, 28273946973, 28317499451, 28360463056, 28402837577, 28444622790, 28485818459,
  28526424331, 28566440141, 28605865608, 28644700436, 28682944314, 28720596913, 28757657888, 28794126876, 28830003497, 28865287351,
  28899978020, 28934075066, 28967578029, 29000486430, 29032799766, 29064517512, 29095639117, 29126164007, 29156091580, 29185421207,
  29214152231, 29242283965, 29269815690, 29296746656, 29323076077, 29348803130, 29373926955, 29398446651, 29422361272, 29445669828,
  29468371278, 29490464530, 29511948433, 29532821776, 29553083278, 29572731586, 29591765263, 29610182780, 29627982500, 29645162659,
  29661724624, 29677669744, 29692999351, 29707714759, 29721817622, 29735309743, 29748192365, 29760466714, 29772133973, 29783195333,
  29793651966, 29803505027, 29812755653, 29821404938, 29829453984, 29836903875, 29843755677, 29850010438, 29855669162, 29860732809,
  29865202374, 29869078888, 29872363256, 29875056338, 29877159084, 29878672401, 29879597203, 29879934525, 29879685190, 29878849972,
  29877429657, 29875425069, 29872836957, 29869666050, 29865913059, 29861578676, 29856663576, 29851168444, 29845093945, 29838440697,
  29831209297, 29823400356, 29815014464, 29806052254, 29796514277, 29786400972, 29775712820, 29764450283, 29752614348, 29740204982,
  29727222620, 29713667676, 29699540544, 29684841599, 29669571193, 29653729660, 29637317312, 29620334406, 29602781213, 29584657982,
  29565964941, 29546702296, 29526870233, 29506468878, 29485498373, 29463958836, 29441850364, 29419173031, 29395926851, 29372111851,
  29347728037, 29322775390, 29297253867, 29271163402, 29244503903, 29217275256, 29189477280, 29161109809, 29132172653, 29102665596,
  29072588395, 29041940781, 29010722969, 28978935570, 28946578136, 28913650279, 28880151495, 28846081251, 28811439073, 28776224368,
  28740436512, 28704075404, 28667140354, 28629630641, 28591545510, 28552884175, 28513645815, 28473829576, 28433434668, 28392460165,
  28350905105, 28308768489, 28266049386, 28222746719, 28178859375, 28134386307, 28089326318, 28043678505, 27997441696, 27950614563,
  27903195733, 27855183787, 27806577258, 27757374753, 27707574707, 27657175505, 27606175478, 27554572906, 27502366143, 27449553355,
  27396132649, 27342102074, 27287459814, 27232203897, 27176331980, 27119841969, 27062731630, 27004998525, 26946640380, 26887654585,
  26828038751, 26767790070, 26706905873, 26645383340, 26583219545, 26520411487, 26456956041, 26392849952, 26328089874, 26262672341,
  26196593767, 26129850448, 26062438512, 25994354087, 25925593001, 25856150921, 25786023344, 25715205585, 25643692763, 25571479794,
  25498561370, 25424931949, 25350585734, 25275516720, 25199718517, 25123184414, 25045907346, 24967879863, 24889094086, 24809541666,
  24729213729, 24648100835, 24566192835, 24483478816, 24399946981, 24315584494, 24230377291, 24144309798, 24057364582, 23969521825,
  23880757686, 23791609183, 23702074610, 23612152236, 23521840321, 23431198704, 23340254631, 23248913681, 23157174051, 23065029652,
  22972482909, 22879531963, 22786174934, 22692409921, 22598230617, 22503639473, 22408634528, 22313213801, 22217375290, 22121112449,
  22024418649, 21927300932, 21829766425, 21731794517, 21633378349, 21534534468, 21435255983, 21335545433, 21235424508, 21134857431,
  21033837059, 20932365884, 20830451333, 20728081201, 20625253059, 20521964437, 20418212858, 20313995802, 20209315824, 20104170374,
  19998551699, 19892457144, 19785889295, 19678845465, 19571333573, 19463340238, 19354846472, 19245860215, 19136378582, 19026492267,
  18916026966, 18805062962, 18693597240, 18581626745, 18469148378, 18356158998, 18242655421, 18128634416, 18014086806, 17899015174,
  17783416149, 17667286310, 17550622187, 17433420256, 17315670752, 17197376243, 17078533044, 16959137426, 16839185576, 16718667169,
  16597584760, 16475934380, 16353711970, 16230913417, 16107534541, 15983571094, 15859018756, 15733866208, 15608115918, 15481763343,
  15354803859, 15227232761, 15099045262, 14970324264, 14841138138, 14711305541, 14580836079, 14449709468, 14317920201, 14185478059,
  14052361948, 13918566068, 13784179529, 13649101131, 13513324687, 13376843914, 13239652367, 13101743483, 12963110577, 12823763938,
  12683679396, 12542849821, 12401267888, 12258944142, 12115852895, 11971986347, 11827355197, 11681932497, 11535767429, 11388813124,
  11241041315, 11092442986, 10943008847, 10792729389, 10641615710, 10489636886, 10336782622, 10183042363, 10028405215, 9872882474,
  9716440110, 9559066251, 9400748691, 9241509155, 9081318475, 8920111248, 8757928004, 8594742248, 8430516844, 8265277629,
  8098964419, 7931612613, 7763147789, 7593591121, 7422913788, 7251094937, 7078118626, 6903960547, 6728595186, 6552003609,
  6374162140, 6195046236, 6014632126, 5832887451, 5649808121, 5465338748, 5279447442, 5092100579, 4903262353, 4712894492,
  4520957131, 4327406622, 4132197436, 3935280123, 3736613110, 3536124393, 3333752016, 3129428771, 2923080932, 2714627573,
  2503979993, 2291039306, 2075699560, 1857829183, 1637286614, 1413908982, 1187505678, 957852750, 724676388, 487641232,
  246319654, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 631 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 501 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 104389122 105198340 1000000 tailC_130_1024 501 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 352721645538 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    352721645538 * 809218 ^ 120 ≤ 4 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 4 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 631, (runPrimalTours 631 130 1024 120 (gsInitList180 631)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 631) (b := 130) (epsP := 1024) (s_sub_b := 501) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 104389122) (bp := 105198340) (p := 809218) (q := 1000000)
    (D := 1000000000) (A := 352721645538) (B := 4) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 631 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 462) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 631 170 44000 6 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 461) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 631 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 460) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 631 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 459) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 631 172 44000 3 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 459) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 631 172 44000 17 c171_out = c172_out := by
  have ha0 : runPrimalTours 631 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 631 172 44000 17 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 631 172 44000 t c171_out) (show (17 : Nat) = 14 + 3 from rfl)).trans
      ((runPrimalTours_add 631 172 44000 14 3 c171_out).trans
        ((congrArg (runPrimalTours 631 172 44000 3) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 631 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 631 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 187763748 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 631 W14_D_FIN W14_EPS_172 (runCone 631 w14OuterCone c172_out) = 187763748 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 187763748 D24 (2692919 * 2692919) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 631 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 631 631 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 631 631 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 631, (gsSchedUQ24_180 631 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 631 w14OuterStages = (runPrimalTours 631 172 W14_EPS_172 17 (runPrimalTours 631 171 W14_EPS_172 3 (runPrimalTours 631 170 W14_EPS_172 6 (runPrimalTours 631 169 W14_EPS_172 3 (runPrimalTours 631 130 W14_EPS_PRE 120 (gsInitList180 631)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 631 w14OuterStages = (runPrimalTours 631 172 44000 17 (runPrimalTours 631 171 44000 3 (runPrimalTours 631 170 44000 6 (runPrimalTours 631 169 44000 3 (runPrimalTours 631 130 1024 120 (gsInitList180 631)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 631, (runPrimalTours 631 169 44000 3 (runPrimalTours 631 130 1024 120 (gsInitList180 631))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 631, (runPrimalTours 631 170 44000 6 (runPrimalTours 631 169 44000 3 (runPrimalTours 631 130 1024 120 (gsInitList180 631)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h1 r hr
  have h3 : ∀ r ≤ 631, (runPrimalTours 631 171 44000 3 (runPrimalTours 631 170 44000 6 (runPrimalTours 631 169 44000 3 (runPrimalTours 631 130 1024 120 (gsInitList180 631))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 17 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 631 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 631) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 631) (le_refl 631)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 631) (le_refl 631)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 187763748 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 631 W14_D_FIN W14_EPS_172
            (runCone 631 w14OuterCone (gsSchedUQ24_180 631 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 631 W14_D_FIN W14_EPS_172 (runCone 631 w14OuterCone c172_out) := hmono_n
      _ = 187763748 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((187763748 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2692919 * 2692919 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
