import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 472` Hermite Multiplier (`gamma = 670795 / 10000 = 67.079500`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 171x6 -> 172x20` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `141125828` (`gamma_exact = 67.079429 <= 67.079500`).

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
def W14_GAMMA_NUM : Nat := 670795
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 171 6 W14_EPS_172
  , .primal 172 20 W14_EPS_172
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
[0, 1189693248, 2374334720, 3553924416, 4728462336, 5897948480, 7062382848, 8221765440, 9376096256, 10525375296,
  11669602560, 12808778048, 13942901760, 15071973696, 16195993856, 17314962240, 18428878848, 19537743680, 20641556736, 21740318016,
  22834027520, 23922685248, 25006291200, 26084845376, 27158347776, 28226798400, 29290197248, 30348544320, 31401839616, 32450083136,
  33493274880, 34531414848, 35564503040, 36592539456, 37615524096, 38633456960, 39646338048, 40654167360, 41656944896, 42654670656,
  43647344640, 44634966848, 45617537280, 46595055936, 47567522816, 48534937920, 49497301248, 50454612800, 51406872576, 52354080576,
  53296236800, 54233341248, 55165393920, 56092394816, 57014343936, 57931241280, 58843086848, 59749880640, 60651622656, 61548312896,
  62439951360, 63326538048, 64208072960, 65084556096, 65955987456, 66822367040, 67683694848, 68539970880, 69391195136, 70237367616,
  71078488320, 71914557248, 72745574400, 73571539776, 74392453376, 75208315200, 76019125248, 76824883520, 77625590016, 78421244736,
  79211847680, 79997398848, 80777898240, 81553345856, 82323741696, 83089085760, 83849378048, 84604618560, 85354807296, 86099944256,
  86840029440, 87575062848, 88305044480, 89029974336, 89749852416, 90464678720, 91174453248, 91879176000, 92578846976, 93273466176,
  93963033600, 94647549248, 95327013120, 96001425216, 96670785536, 97335094080, 97994350848, 98648555840, 99297709056, 99941810496,
  100580860160, 101214858048, 101843804160, 102467698496, 103086541056, 103700331840, 104309070848, 104912758080, 105511393536, 106104977216,
  106693509120, 107276989248, 107855417600, 108428794176, 108997118976, 109560392000, 110118613248, 110671782720, 111219900416, 111762966336,
  112300980480, 112833942848, 113361853440, 113884712256, 114402519296, 114915274560, 115422978048, 115925629760, 116423229696, 116915777856,
  117403274240, 117885718848, 118363111680, 118835452736, 119302742016, 119764979520, 120222165248, 120674299200, 121121381376, 121563411776,
  122000390400, 122432317248, 122859192320, 123281015616, 123697787136, 124109506880, 124516174848, 124917791040, 125314355456, 125705868096,
  126092328960, 126473738048, 126850095360, 127221400896, 127587654656, 127948856640, 128305006848, 128656105280, 129002151936, 129343146816,
  129679089920, 130009981248, 130335820800, 130656608576, 130972344576, 131283028800, 131588661248, 131889241920, 132184770816, 132475247936,
  132760673280, 133041046848, 133316368640, 133586638656, 133851856896, 134112023360, 134367138048, 134617200960, 134862212096, 135102171456,
  135337079040, 135566934848, 135791738880, 136011491136, 136226191616, 136435840320, 136640437248, 136839982400, 137034475776, 137223917376,
  137408307200, 137587645248, 137761931520, 137931166016, 138095348736, 138254479680, 138408558848, 138557586240, 138701561856, 138840485696,
  138974357760, 139103178048, 139226946560, 139345663296, 139459328256, 139567941440, 139671502848, 139770012480, 139863470336, 139951876416,
  140035230720, 140113533248, 140186784000, 140254982976, 140318130176, 140376225600, 140429269248, 140477261120, 140520201216, 140558089536,
  140590926080, 140618710848, 140641443840, 140659125056, 140671754496, 140679332160, 140681858048, 140679332160, 140671754496, 140659125056,
  140641443840, 140618710848, 140590926080, 140558089536, 140520201216, 140477261120, 140429269248, 140376225600, 140318130176, 140254982976,
  140186784000, 140113533248, 140035230720, 139951876416, 139863470336, 139770012480, 139671502848, 139567941440, 139459328256, 139345663296,
  139226946560, 139103178048, 138974357760, 138840485696, 138701561856, 138557586240, 138408558848, 138254479680, 138095348736, 137931166016,
  137761931520, 137587645248, 137408307200, 137223917376, 137034475776, 136839982400, 136640437248, 136435840320, 136226191616, 136011491136,
  135791738880, 135566934848, 135337079040, 135102171456, 134862212096, 134617200960, 134367138048, 134112023360, 133851856896, 133586638656,
  133316368640, 133041046848, 132760673280, 132475247936, 132184770816, 131889241920, 131588661248, 131283028800, 130972344576, 130656608576,
  130335820800, 130009981248, 129679089920, 129343146816, 129002151936, 128656105280, 128305006848, 127948856640, 127587654656, 127221400896,
  126850095360, 126473738048, 126092328960, 125705868096, 125314355456, 124917791040, 124516174848, 124109506880, 123697787136, 123281015616,
  122859192320, 122432317248, 122000390400, 121563411776, 121121381376, 120674299200, 120222165248, 119764979520, 119302742016, 118835452736,
  118363111680, 117885718848, 117403274240, 116915777856, 116423229696, 115925629760, 115422978048, 114915274560, 114402519296, 113884712256,
  113361853440, 112833942848, 112300980480, 111762966336, 111219900416, 110671782720, 110118613248, 109560392000, 108997118976, 108428794176,
  107855417600, 107276989248, 106693509120, 106104977216, 105511393536, 104912758080, 104309070848, 103700331840, 103086541056, 102467698496,
  101843804160, 101214858048, 100580860160, 99941810496, 99297709056, 98648555840, 97994350848, 97335094080, 96670785536, 96001425216,
  95327013120, 94647549248, 93963033600, 93273466176, 92578846976, 91879176000, 91174453248, 90464678720, 89749852416, 89029974336,
  88305044480, 87575062848, 86840029440, 86099944256, 85354807296, 84604618560, 83849378048, 83089085760, 82323741696, 81553345856,
  80777898240, 79997398848, 79211847680, 78421244736, 77625590016, 76824883520, 76019125248, 75208315200, 74392453376, 73571539776,
  72745574400, 71914557248, 71078488320, 70237367616, 69391195136, 68539970880, 67683694848, 66822367040, 65955987456, 65084556096,
  64208072960, 63326538048, 62439951360, 61548312896, 60651622656, 59749880640, 58843086848, 57931241280, 57014343936, 56092394816,
  55165393920, 54233341248, 53296236800, 52354080576, 51406872576, 50454612800, 49497301248, 48534937920, 47567522816, 46595055936,
  45617537280, 44634966848, 43647344640, 42654670656, 41656944896, 40654167360, 39646338048, 38633456960, 37615524096, 36592539456,
  35564503040, 34531414848, 33493274880, 32450083136, 31401839616, 30348544320, 29290197248, 28226798400, 27158347776, 26084845376,
  25006291200, 23922685248, 22834027520, 21740318016, 20641556736, 19537743680, 18428878848, 17314962240, 16195993856, 15071973696,
  13942901760, 12808778048, 11669602560, 10525375296, 9376096256, 8221765440, 7062382848, 5897948480, 4728462336, 3553924416,
  2374334720, 1189693248, 0]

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
[0, 170646116, 340572313, 509778602, 678264997, 846031513, 1013078166, 1179404973, 1345011953, 1509899127,
  1674066517, 1837514146, 2000242039, 2162250221, 2323538720, 2484107564, 2643956782, 2803086405, 2961496464, 3119186992,
  3276158023, 3432409591, 3587941731, 3742754479, 3896847873, 4050221949, 4202876746, 4354812303, 4506028658, 4656525851,
  4806303921, 4955362909, 5103702854, 5251323796, 5398225775, 5544408830, 5689873001, 5834618327, 5978644846, 6121952596,
  6264541615, 6406411938, 6547563601, 6687996637, 6827711080, 6966706961, 7104984310, 7242543156, 7379383525, 7515505441,
  7650908927, 7785594003, 7919560687, 8052808994, 8185338936, 8317150522, 8448243758, 8578618647, 8708275188, 8837213375,
  8965433200, 9092934650, 9219717707, 9345782348, 9471128545, 9595756265, 9719665470, 9842856115, 9965328148, 10087081512,
  10208116142, 10328431966, 10448028904, 10566906867, 10685065759, 10802505473, 10919225893, 11035226893, 11150508336, 11265070073,
  11378911943, 11492033771, 11604435368, 11716116530, 11827077037, 11937316650, 12046835150, 12155632334, 12263708018, 12371062033,
  12477694227, 12583604463, 12688792625, 12793258608, 12897002321, 13000023688, 13102322647, 13203899149, 13304753159, 13404884655,
  13504293627, 13602980077, 13700944018, 13798185476, 13894704487, 13990501097, 14085575363, 14179927351, 14273557138, 14366464808,
  14458650455, 14550114181, 14640856096, 14730876317, 14820174969, 14908752184, 14996608101, 15083742864, 15170156623, 15255849534,
  15340821759, 15425073463, 15508604816, 15591415992, 15673507169, 15754878529, 15835530261, 15915462568, 15994675653, 16073169720,
  16150944975, 16228001624, 16304339873, 16379959929, 16454861996, 16529046284, 16602513001, 16675262353, 16747294543, 16818609773,
  16889208240, 16959090138, 17028255659, 17096704990, 17164438314, 17231455809, 17297757649, 17363344002, 17428215030, 17492370890,
  17555811731, 17618537699, 17680548933, 17741845564, 17802427715, 17862295499, 17921449020, 17979888374, 18037613646, 18094624910,
  18150922228, 18206505652, 18261375223, 18315530968, 18368972901, 18421701022, 18473715320, 18525015770, 18575602328, 18625474937,
  18674633523, 18723077993, 18770808240, 18817824135, 18864125534, 18909712270, 18954584157, 18998740989, 19042182536, 19084908546,
  19126918744, 19168212830, 19208790478, 19248651336, 19287795025, 19326221136, 19363929231, 19400918843, 19437189471, 19472740582,
  19507571606, 19541681937, 19575070930, 19607737900, 19639682121, 19670902822, 19701399185, 19731170345, 19760215385, 19788533335,
  19816123165, 19842983787, 19869114047, 19894512722, 19919178516, 19943110055, 19966305880, 19988764439, 20010484081, 20031463046,
  20051699451, 20071191280, 20089936363, 20107932357, 20125176706, 20141671533, 20157419006, 20172421173, 20186679921, 20200197182,
  20212974852, 20225015510, 20236320375, 20246891272, 20256729991, 20265838285, 20274217867, 20281870416, 20288797571, 20295000935,
  20300482028, 20305242378, 20309283474, 20312606770, 20315213680, 20317105581, 20318283763, 20318749528, 20318504138, 20317548818,
  20315884753, 20313513040, 20310434787, 20306651063, 20302162898, 20296971282, 20291077166, 20284481461, 20277185036, 20269188669,
  20260493149, 20251099224, 20241007602, 20230218949, 20218733889, 20206553679, 20193680092, 20180113492, 20165854315, 20150902838,
  20135259293, 20118923985, 20101897055, 20084178598, 20065769394, 20046669439, 20026878681, 20006397020, 19985224308, 19963360347,
  19940804889, 19917557768, 19893618633, 19868987080, 19843662654, 19817644982, 19790933498, 19763527581, 19735426695, 19706630103,
  19677137451, 19646948027, 19616060908, 19584475109, 19552189580, 19519203207, 19485514969, 19451123617, 19416027830, 19380226218,
  19343717318, 19306499764, 19268571940, 19229932150, 19190578618, 19150509750, 19109723738, 19068218286, 19025991428, 18983041009,
  18939364605, 18894960009, 18849824570, 18803955928, 18757351170, 18710007567, 18661922192, 18613091978, 18563513761, 18513184213,
  18462099837, 18410257017, 18357651982, 18304280804, 18250139400, 18195223472, 18139528722, 18083050461, 18025783791, 17967723594,
  17908864515, 17849200947, 17788727021, 17727436577, 17665323153, 17602379958, 17538599934, 17473975525, 17408498756, 17342161200,
  17274953928, 17206867459, 17137891705, 17068015898, 16997228540, 16925517213, 16852868510, 16779267881, 16704699430, 16629145670,
  16552587160, 16475002056, 16396365447, 16316647636, 16236454177, 16155792992, 16074650702, 15993008323, 15910873796, 15828244240,
  15745210351, 15661597828, 15577486958, 15492874728, 15407758086, 15322133936, 15235999141, 15149350518, 15062184842, 14974492937,
  14886277391, 14797534835, 14708261853, 14618454977, 14528110688, 14437219223, 14345783155, 14253798803, 14161262441, 14068170260,
  13974511939, 13880290037, 13785500590, 13690139543, 13594202787, 13497686147, 13400585379, 13302896167, 13204607198, 13105720944,
  13006232867, 12906138348, 12805432687, 12704111103, 12602256502, 12499937262, 12396972045, 12293370463, 12189112237, 12084191866,
  11978619138, 11872372965, 11765447554, 11657932021, 11549725174, 11440820832, 11331212719, 11220894397, 11109859311, 10998100784,
  10885629113, 10772420135, 10658466729, 10543761579, 10428315240, 10312102031, 10195114163, 10077362344, 9958819636, 9839535232,
  9719462273, 9598572503, 9476856917, 9354306237, 9230910967, 9106682217, 8981589076, 8855621262, 8728768235, 8601019114,
  8472385211, 8342832512, 8212349160, 8080922967, 7948575675, 7815278134, 7680964961, 7545676704, 7409386891, 7272058407,
  7133717111, 6994302843, 6853851027, 6712287268, 6569632767, 6425858732, 6280944340, 6134873681, 5987622482, 5839165266,
  5689483135, 5538552455, 5386348727, 5232848226, 5078018641, 4921855936, 4764304780, 4605333344, 4444908070, 4282993224,
  4119550611, 3954540451, 3787919189, 3619641400, 3449657745, 3277926778, 3104376635, 2928945518, 2751566398, 2572165753,
  2390662894, 2206969396, 2020986697, 1832609237, 1641705921, 1448135784, 1251736724, 1052319155, 849660556, 643489267,
  433473510, 219192818, 0]

private def eVec130 : List Nat :=
[0, 10122273, 20203861, 30244446, 40243717, 50201361, 60117074, 69990550, 79821490, 89609596,
  99354576, 109056139, 118713998, 128327870, 137897473, 147422531, 156902770, 166337919, 175727711, 185071882,
  194370172, 203622322, 212828079, 221987191, 231099410, 240164492, 249182195, 258152281, 267074516, 275948666,
  284774504, 293551803, 302280342, 310959900, 319590262, 328171216, 336702549, 345184057, 353615534, 361996781,
  370327600, 378607795, 386837176, 395015554, 403142742, 411218559, 419242825, 427215364, 435136000, 443004565,
  450820889, 458584809, 466296161, 473954787, 481560531, 489113239, 496612760, 504058947, 511451655, 518790742,
  526076068, 533307496, 540484894, 547608130, 554677075, 561691604, 568651594, 575556925, 582407478, 589203140,
  595943798, 602629341, 609259664, 615834661, 622354230, 628818273, 635226692, 641579392, 647876283, 654117275,
  660302281, 666431216, 672503999, 678520551, 684480793, 690384652, 696232057, 702022942, 707757246, 713434912,
  719055887, 724620122, 730127573, 735578198, 740971962, 746308831, 751588777, 756811774, 761977802, 767086843,
  772138882, 777133910, 782071920, 786952909, 791776876, 796543824, 801253762, 805906698, 810502647, 815041624,
  819523649, 823948745, 828316937, 832628254, 836882728, 841080393, 845221286, 849305447, 853332919, 857303748,
  861217982, 865075671, 868876869, 872621632, 876310018, 879942088, 883517904, 887037534, 890501043, 893908503,
  897259987, 900555567, 903795322, 906979330, 910107673, 913180432, 916197693, 919159544, 922066073, 924917371,
  927713531, 930454647, 933140816, 935772136, 938348706, 940870630, 943338009, 945750948, 948109555, 950413938,
  952664205, 954860469, 957002842, 959091438, 961126373, 963107764, 965035728, 966910387, 968731860, 970500271,
  972215743, 973878400, 975488369, 977045777, 978550752, 980003424, 981403924, 982752383, 984048934, 985293711,
  986486848, 987628482, 988718749, 989757787, 990745735, 991682732, 992568919, 993404437, 994189427, 994924034,
  995608400, 996242671, 996826991, 997361506, 997846364, 998281710, 998667694, 999004465, 999292171, 999530962,
  999720989, 999862403, 999955356, 1000000000, 999996488, 999944972, 999845607, 999698547, 999503947, 999261961,
  998972746, 998636457, 998253250, 997823282, 997346711, 996823694, 996254389, 995638953, 994977545, 994270324,
  993517449, 992719079, 991875373, 990986492, 990052595, 989074029, 988051136, 986984259, 985873735, 984719901,
  983523088, 982283629, 981001851, 979678079, 978312637, 976905845, 975458021, 973969480, 972440537, 970871502,
  969262683, 967614386, 965926915, 964200571, 962435654, 960632459, 958791282, 956912414, 954996147, 953042766,
  951052558, 949025806, 946962791, 944863792, 942729086, 940558947, 938353649, 936113461, 933838652, 931529488,
  929186234, 926809151, 924398500, 921954540, 919477526, 916967712, 914425352, 911850695, 909243989, 906605482,
  903935418, 901234039, 898501587, 895738301, 892944417, 890120172, 887265798, 884381527, 881467590, 878524214,
  875551627, 872550052, 869519713, 866460831, 863373626, 860258315, 857115114, 853944239, 850745902, 847520314,
  844267685, 840988223, 837682134, 834349624, 830990894, 827606148, 824195585, 820759404, 817297802, 813810974,
  810299115, 806762416, 803201070, 799615266, 796005191, 792371032, 788712976, 785031205, 781325902, 777597248,
  773845423, 770070604, 766272970, 762452694, 758609952, 754744917, 750857759, 746948649, 743017755, 739065246,
  735091288, 731096045, 727079682, 723042361, 718984242, 714905486, 710806253, 706686698, 702546979, 698387251,
  694207667, 690008381, 685789543, 681551305, 677293816, 673017223, 668721673, 664407313, 660074287, 655722739,
  651352811, 646964644, 642558380, 638134156, 633692111, 629232383, 624755107, 620260418, 615748451, 611219337,
  606673210, 602110200, 597530436, 592934049, 588337662, 583741275, 579144888, 574548500, 569952112, 565355724,
  560759336, 556162948, 551566560, 546970172, 542373784, 537777396, 533181008, 528584620, 523988232, 519391844,
  514795456, 510199068, 505602680, 501006292, 496409904, 491813516, 487217128, 482620740, 478024352, 473427964,
  468831576, 464235188, 459638800, 455042412, 450446024, 445849636, 441253248, 436656860, 432060472, 427464084,
  422867696, 418271308, 413674920, 409078532, 404482144, 399885756, 395289368, 390692980, 386096592, 381500204,
  376903816, 372307428, 367711040, 363114652, 358518264, 353921876, 349325488, 344729100, 340132712, 335536324,
  330939936, 326343548, 321747160, 317150772, 312554384, 307957996, 303361608, 298765220, 294168832, 289572444,
  284976056, 280379668, 275783280, 271186892, 266590504, 261994116, 257397728, 252801340, 248204952, 243608564,
  239012176, 234415788, 229819400, 225223012, 220626624, 216030236, 211433848, 206837460, 202241072, 197644684,
  193048296, 188451908, 183855520, 179259132, 174662744, 170066356, 165469968, 160873580, 156277192, 151680804,
  147084416, 142488028, 137891640, 133295252, 128698864, 124102476, 119506088, 114909700, 110313312, 105716924,
  101120536, 96524148, 91927760, 87331372, 82734984, 78138596, 73542208, 68945820, 64349432, 59753044,
  55156656, 50560268, 45963880, 41367492, 36771104, 32174716, 27578328, 22981940, 18385552, 13789164,
  9192776, 4596388, 0]

private def u130 : List Nat :=
[0, 170646117, 340572314, 509778603, 678264998, 846031515, 1013078168, 1179404975, 1345011955, 1509899130,
  1674066520, 1837514149, 2000242042, 2162250224, 2323538724, 2484107568, 2643956786, 2803086409, 2961496469, 3119186997,
  3276158028, 3432409596, 3587941736, 3742754485, 3896847879, 4050221955, 4202876752, 4354812309, 4506028665, 4656525858,
  4806303928, 4955362916, 5103702861, 5251323804, 5398225783, 5544408838, 5689873009, 5834618335, 5978644855, 6121952605,
  6264541624, 6406411947, 6547563610, 6687996647, 6827711090, 6966706971, 7104984320, 7242543166, 7379383536, 7515505452,
  7650908938, 7785594014, 7919560698, 8052809005, 8185338948, 8317150534, 8448243770, 8578618659, 8708275200, 8837213387,
  8965433213, 9092934663, 9219717720, 9345782361, 9471128558, 9595756278, 9719665484, 9842856129, 9965328162, 10087081526,
  10208116156, 10328431980, 10448028919, 10566906882, 10685065774, 10802505488, 10919225908, 11035226908, 11150508351, 11265070089,
  11378911959, 11492033787, 11604435384, 11716116546, 11827077053, 11937316666, 12046835167, 12155632351, 12263708035, 12371062050,
  12477694244, 12583604480, 12688792642, 12793258625, 12897002339, 13000023706, 13102322665, 13203899167, 13304753177, 13404884673,
  13504293645, 13602980095, 13700944036, 13798185495, 13894704506, 13990501116, 14085575382, 14179927370, 14273557157, 14366464827,
  14458650474, 14550114200, 14640856116, 14730876337, 14820174989, 14908752204, 14996608121, 15083742884, 15170156643, 15255849554,
  15340821779, 15425073483, 15508604836, 15591416013, 15673507190, 15754878550, 15835530282, 15915462589, 15994675674, 16073169741,
  16150944996, 16228001645, 16304339894, 16379959950, 16454862017, 16529046306, 16602513023, 16675262375, 16747294565, 16818609795,
  16889208262, 16959090160, 17028255681, 17096705012, 17164438336, 17231455831, 17297757671, 17363344024, 17428215052, 17492370912,
  17555811753, 17618537721, 17680548956, 17741845587, 17802427738, 17862295522, 17921449043, 17979888397, 18037613669, 18094624933,
  18150922251, 18206505675, 18261375246, 18315530991, 18368972924, 18421701045, 18473715343, 18525015793, 18575602351, 18625474960,
  18674633546, 18723078016, 18770808263, 18817824158, 18864125557, 18909712293, 18954584180, 18998741012, 19042182559, 19084908569,
  19126918767, 19168212853, 19208790501, 19248651359, 19287795048, 19326221159, 19363929254, 19400918866, 19437189494, 19472740605,
  19507571629, 19541681960, 19575070953, 19607737923, 19639682144, 19670902845, 19701399208, 19731170368, 19760215408, 19788533358,
  19816123188, 19842983810, 19869114070, 19894512745, 19919178539, 19943110078, 19966305903, 19988764462, 20010484104, 20031463069,
  20051699474, 20071191303, 20089936386, 20107932380, 20125176729, 20141671556, 20157419029, 20172421196, 20186679944, 20200197205,
  20212974875, 20225015533, 20236320398, 20246891295, 20256730014, 20265838308, 20274217890, 20281870439, 20288797594, 20295000958,
  20300482051, 20305242401, 20309283497, 20312606793, 20315213703, 20317105604, 20318283786, 20318749551, 20318504160, 20317548840,
  20315884775, 20313513062, 20310434809, 20306651085, 20302162920, 20296971304, 20291077188, 20284481483, 20277185058, 20269188691,
  20260493171, 20251099246, 20241007624, 20230218971, 20218733911, 20206553701, 20193680114, 20180113513, 20165854336, 20150902859,
  20135259314, 20118924006, 20101897076, 20084178619, 20065769415, 20046669460, 20026878702, 20006397041, 19985224329, 19963360368,
  19940804910, 19917557789, 19893618653, 19868987100, 19843662674, 19817645002, 19790933518, 19763527601, 19735426715, 19706630123,
  19677137471, 19646948047, 19616060928, 19584475129, 19552189600, 19519203227, 19485514988, 19451123636, 19416027849, 19380226237,
  19343717337, 19306499783, 19268571959, 19229932169, 19190578637, 19150509769, 19109723757, 19068218305, 19025991446, 18983041027,
  18939364623, 18894960027, 18849824588, 18803955946, 18757351188, 18710007585, 18661922210, 18613091996, 18563513779, 18513184230,
  18462099854, 18410257034, 18357651999, 18304280821, 18250139417, 18195223489, 18139528739, 18083050478, 18025783808, 17967723611,
  17908864531, 17849200963, 17788727037, 17727436593, 17665323169, 17602379974, 17538599950, 17473975541, 17408498772, 17342161216,
  17274953943, 17206867474, 17137891720, 17068015913, 16997228555, 16925517228, 16852868525, 16779267896, 16704699445, 16629145685,
  16552587174, 16475002070, 16396365461, 16316647650, 16236454191, 16155793006, 16074650716, 15993008337, 15910873810, 15828244254,
  15745210364, 15661597841, 15577486971, 15492874741, 15407758099, 15322133949, 15235999154, 15149350531, 15062184855, 14974492949,
  14886277403, 14797534847, 14708261865, 14618454989, 14528110700, 14437219235, 14345783167, 14253798815, 14161262452, 14068170271,
  13974511950, 13880290048, 13785500601, 13690139554, 13594202798, 13497686158, 13400585390, 13302896178, 13204607208, 13105720954,
  13006232877, 12906138358, 12805432697, 12704111113, 12602256512, 12499937272, 12396972055, 12293370472, 12189112246, 12084191875,
  11978619147, 11872372974, 11765447563, 11657932030, 11549725183, 11440820841, 11331212728, 11220894405, 11109859319, 10998100792,
  10885629121, 10772420143, 10658466737, 10543761587, 10428315248, 10312102039, 10195114170, 10077362351, 9958819643, 9839535239,
  9719462280, 9598572510, 9476856924, 9354306244, 9230910974, 9106682224, 8981589082, 8855621268, 8728768241, 8601019120,
  8472385217, 8342832518, 8212349166, 8080922973, 7948575681, 7815278139, 7680964966, 7545676709, 7409386896, 7272058412,
  7133717116, 6994302848, 6853851032, 6712287273, 6569632772, 6425858736, 6280944344, 6134873685, 5987622486, 5839165270,
  5689483139, 5538552459, 5386348731, 5232848230, 5078018644, 4921855939, 4764304783, 4605333347, 4444908073, 4282993227,
  4119550614, 3954540454, 3787919192, 3619641403, 3449657747, 3277926780, 3104376637, 2928945520, 2751566400, 2572165755,
  2390662896, 2206969398, 2020986699, 1832609238, 1641705922, 1448135785, 1251736725, 1052319156, 849660557, 643489268,
  433473511, 219192819, 0]

private def c171_out : List Nat :=
[0, 142523396, 284446520, 425769447, 566492253, 706615019, 846137829, 985060770, 1123383931, 1261107404,
  1398231285, 1534755672, 1670680664, 1806006362, 1940732869, 2074860291, 2208388734, 2341318308, 2473649123, 2605381290,
  2736514922, 2867050132, 2996987035, 3126325747, 3255066385, 3383209065, 3510753904, 3637701020, 3764050530, 3889802552,
  4014957203, 4139514601, 4263474862, 4386838103, 4509604439, 4631773985, 4753346855, 4874323162, 4994703018, 5114486532,
  5233673813, 5352264969, 5470260104, 5587659321, 5704462725, 5820670423, 5936282520, 6051299118, 6165720315, 6279546206,
  6392776883, 6505412435, 6617452945, 6728898498, 6839749172, 6950005042, 7059666179, 7168732648, 7277204509, 7385081817,
  7492364623, 7599052972, 7705146903, 7810646450, 7915551641, 8019862498, 8123579036, 8226701265, 8329229187, 8431162800,
  8532502094, 8633247053, 8733397652, 8832953858, 8931915632, 9030282924, 9128055678, 9225233828, 9321817298, 9417806004,
  9513199852, 9607998739, 9702202550, 9795811161, 9888824438, 9981242236, 10073064398, 10164290754, 10254921124, 10344955315,
  10434393120, 10523234320, 10611478683, 10699125961, 10786175893, 10872628203, 10958482600, 11043738776, 11128396408, 11212455155,
  11295914660, 11378774546, 11461034418, 11542693862, 11623752443, 11704209708, 11784065180, 11863318361, 11941968729, 12020015738,
  12097458817, 12174297367, 12250530764, 12326158353, 12401179450, 12475593340, 12549399274, 12622596469, 12695184105, 12767161323,
  12838527223, 12909280861, 12979421247, 13048947342, 13117858052, 13186152227, 13253828653, 13320886049, 13387323059, 13453138243,
  13518330067, 13582896890, 13646836940, 13710151625, 13772842335, 13834910440, 13896357653, 13957185836, 14017396289, 14076990292,
  14135969084, 14194333909, 14252085994, 14309226547, 14365756759, 14421677777, 14476990754, 14531696826, 14585797111, 14639292709,
  14692184674, 14744474016, 14796161780, 14847249046, 14897736769, 14947625856, 14996917307, 15045612076, 15093711125, 15141215538,
  15188126183, 15234443882, 15280169466, 15325303805, 15369847692, 15413801902, 15457167190, 15499944293, 15542133929, 15583736826,
  15624753693, 15665185189, 15705031955, 15744294643, 15782973885, 15821070355, 15858584646, 15895517237, 15931868649, 15967639383,
  16002830469, 16037441911, 16071474182, 16104927735, 16137803002, 16170100396, 16201820307, 16232963105, 16263529140, 16293518704,
  16322932105, 16351769627, 16380031534, 16407718068, 16434829449, 16461365838, 16487327410, 16512714318, 16537526692, 16561764639,
  16585428205, 16608517451, 16631032414, 16652973107, 16674339519, 16695131615, 16715349334, 16734992592, 16754061239, 16772555139,
  16790474131, 16807818028, 16824586616, 16840779655, 16856397391, 16871440469, 16885908468, 16899801027, 16913117668, 16925857884,
  16938021228, 16949607132, 16960614997, 16971044750, 16980895726, 16990167227, 16998858523, 17006968851, 17014497412, 17021443376,
  17027805975, 17033584305, 17038777426, 17043384361, 17047404200, 17050835888, 17053678330, 17055930501, 17057591224, 17058659616,
  17059134526, 17059014643, 17058298613, 17056985034, 17055072457, 17052559506, 17049444633, 17045726239, 17041402671, 17036472224,
  17030933268, 17024783983, 17018022491, 17010646854, 17002655272, 16994045784, 16984816059, 16974964016, 16964487432, 16953383880,
  16941651097, 16929286483, 16916287658, 16902651823, 16888376318, 16873458330, 16857894940, 16841683154, 16824819853, 16807301787,
  16789125614, 16770287873, 16750784981, 16730613235, 16709768765, 16688247701, 16666045870, 16643158939, 16619582401, 16595311568,
  16570341555, 16544667272, 16518283404, 16491184401, 16463364456, 16434817553, 16405537290, 16375516940, 16344749422, 16313227266,
  16280942572, 16247886968, 16214051551, 16179426853, 16144002690, 16107768111, 16070711276, 16032819299, 15994078060, 15954471921,
  15913983374, 15872592513, 15830275385, 15787572188, 15744481190, 15701000651, 15657190410, 15613077712, 15568568137, 15523659882,
  15478346858, 15432631491, 15386511921, 15339986267, 15293052629, 15245704700, 15197944931, 15149771362, 15101182010, 15052174874,
  15002743409, 14952880984, 14902594643, 14851891512, 14800750979, 14749166186, 14697153681, 14644706571, 14591827396, 14538537846,
  14484802145, 14430613149, 14375973349, 14320890174, 14265351418, 14209354651, 14152897404, 14095977200, 14038591520, 13980742917,
  13922428843, 13863641544, 13804378364, 13744641891, 13684429436, 13623748920, 13562586960, 13500924569, 13438769687, 13376119430,
  13313064490, 13249430564, 13185297935, 13120663589, 13055524469, 12989877478, 12923719474, 12857047272, 12789857642, 12722141407,
  12653901150, 12585133500, 12515835036, 12446002288, 12375631732, 12304713603, 12233250469, 12161238645, 12088674402, 12015553928,
  11941866896, 11867615862, 11792796857, 11717405822, 11641438644, 11564891143, 11487759072, 11410038109, 11331716936, 11252798021,
  11173276821, 11093148712, 11012408989, 10931052866, 10849163243, 10766808493, 10683807271, 10600169184, 10515873948, 10430916056,
  10345305289, 10259020553, 10172056048, 10084500884, 9996253862, 9907308794, 9817659397, 9727299226, 9636221717, 9544420186,
  9451904922, 9358651755, 9264653555, 9169902997, 9074410627, 8978150755, 8881115582, 8783315807, 8684724482, 8585390789,
  8485267859, 8384327425, 8282560471, 8179957707, 8076509625, 7972227322, 7867079873, 7761056984, 7654148101, 7546342328,
  7437650962, 7328039973, 7217497489, 7106011305, 6993603145, 6880243840, 6765867989, 6650516120, 6534161739, 6416767711,
  6298359871, 6178878036, 6058357605, 5936724156, 5813998863, 5690152905, 5565165429, 5439020493, 5311693789, 5183159804,
  5053399602, 4922389508, 4790104979, 4656522245, 4521608945, 4385360990, 4247722992, 4108663061, 3968147573, 3826140722,
  3682604236, 3537498250, 3390779116, 3242401306, 3092315368, 2940479730, 2786822389, 2631281387, 2473789517, 2314273053,
  2152651069, 1988834864, 1822725552, 1654217181, 1483178179, 1309466985, 1132920728, 953348800, 770527247, 584182261,
  393978481, 199488279, 0]

private def c172_m0 : List Nat :=
[0, 141125950, 281658840, 421598768, 560945833, 699700138, 837861786, 975430884, 1112407543, 1248791874,
  1384583989, 1519784003, 1654392031, 1788408191, 1921832601, 2054665381, 2186906652, 2318556537, 2449615157, 2580082637,
  2709959100, 2839244671, 2967939475, 3096043636, 3223557280, 3350480532, 3476813516, 3602556357, 3727709179, 3852272105,
  3976245257, 4099628758, 4222422728, 4344627287, 4466242554, 4587268645, 4707705676, 4827553761, 4946813012, 5065483539,
  5183565450, 5301058851, 5417963849, 5534280553, 5650009069, 5765149500, 5879701946, 5993666503, 6107043264, 6219832318,
  6332033750, 6443647643, 6554674076, 6665113124, 6774964856, 6884229337, 6992906626, 7100996778, 7208499842, 7315415861,
  7421744873, 7527486910, 7632641998, 7737210157, 7841191400, 7944585734, 8047393159, 8149613669, 8251247252, 8352293889,
  8452753552, 8552626206, 8651911806, 8750610301, 8848721630, 8946245723, 9043182501, 9139531876, 9235293750, 9330468016,
  9425054555, 9519053239, 9612463929, 9705286476, 9797520718, 9889166482, 9980223583, 10070691823, 10160570991, 10249860863,
  10338561202, 10426671756, 10514192260, 10601122433, 10687461979, 10773210585, 10858367924, 10942933651, 11026907403, 11110288799,
  11193077440, 11275272907, 11356874762, 11437882546, 11518295779, 11598113959, 11677336560, 11755963032, 11833992799, 11911425260,
  11988259787, 12064495722, 12140132378, 12215169037, 12289604947, 12363439323, 12436671343, 12509300146, 12581324831, 12652744452,
  12723558018, 12793764490, 12863362774, 12932351720, 13000730116, 13068496683, 13135650066, 13202188829, 13268111442, 13333416270,
  13398101547, 13462168640, 13525618899, 13588453656, 13650674224, 13712282258, 13773279560, 13833667373, 13893446923, 13952619393,
  14011185974, 14069147838, 14126506140, 14183262017, 14239416563, 14294970879, 14349926050, 14404283141, 14458043201, 14511207234,
  14563776199, 14615751092, 14667132943, 14717922657, 14768121094, 14817729205, 14866747895, 14915178079, 14963020793, 15010276858,
  15056947050, 15103032154, 15148532994, 15193450318, 15237784856, 15281537318, 15324708398, 15367298769, 15409309116, 15450740105,
  15491592353, 15531866458, 15571563030, 15610682659, 15649225978, 15687193539, 15724585779, 15761403180, 15797646204, 15833315838,
  15868412050, 15902935273, 15936885922, 15970264391, 16003071055, 16035306266, 16066970357, 16098063641, 16128586375, 16158538829,
  16187921252, 16216733873, 16244976898, 16272650511, 16299754840, 16326290026, 16352256188, 16377653422, 16402481802, 16426741342,
  16450432069, 16473553989, 16496107083, 16518091308, 16539506597, 16560352860, 16580629981, 16600337780, 16619476092, 16638044725,
  16656043463, 16673472064, 16690330259, 16706618262, 16722336684, 16737485078, 16752063056, 16766070113, 16779505716, 16792369392,
  16804660547, 16816378558, 16827523323, 16838094152, 16848090324, 16857511084, 16866355646, 16874623189, 16882312859, 16889423866,
  16895955284, 16901906151, 16907275468, 16912062303, 16916265581, 16919884187, 16922917074, 16925363047, 16927221201, 16928490365,
  16929169211, 16929256365, 16928750408, 16927649874, 16925953370, 16923659330, 16920766139, 16917272129, 16913175579, 16908474843,
  16903168087, 16897253419, 16890728887, 16883592676, 16875842812, 16867476953, 16858493006, 16848888736, 16838661705, 16827809639,
  16816329928, 16804220183, 16791477596, 16778099498, 16764083068, 16749425381, 16734123436, 16718174108, 16701574142, 16684320191,
  16666408790, 16647836353, 16628599175, 16608693385, 16588115110, 16566860179, 16544924259, 16522302846, 16498991255, 16474984606,
  16450277815, 16424865573, 16398742338, 16371902314, 16344339494, 16316047490, 16287019590, 16257248730, 16226727459, 16195447898,
  16163401698, 16130579985, 16096973320, 16062571553, 16027363771, 15991338177, 15954481935, 15916780981, 15878219741, 15838780782,
  15798444286, 15757186412, 15715544174, 15673515866, 15631099757, 15588294107, 15545158755, 15501720947, 15457886262, 15413652896,
  15369014762, 15323974284, 15278529603, 15232678838, 15186420090, 15139747051, 15092662172, 15045163492, 14997249030, 14948916784,
  14900160208, 14850972673, 14801361221, 14751332979, 14700867336, 14649957433, 14598619817, 14546847597, 14494643312, 14442028651,
  14388967839, 14335453732, 14281488822, 14227080536, 14172216669, 14116894791, 14061112434, 14004867120, 13948156329, 13890982616,
  13833343431, 13775231021, 13716642730, 13657581146, 13598043580, 13538037953, 13477550882, 13416563381, 13355083388, 13293108020,
  13230727970, 13167768934, 13104311195, 13040351738, 12975887508, 12910915406, 12845432291, 12779434978, 12712920238, 12645878892,
  12578313525, 12510220765, 12441597191, 12372439332, 12302743666, 12232500426, 12161712182, 12090375248, 12018485895, 11946040310,
  11873028168, 11799452024, 11725307909, 11650591763, 11575299474, 11499426863, 11422969681, 11345923608, 11268277325, 11190033300,
  11111186990, 11031733771, 10951668938, 10870987704, 10789772970, 10708093109, 10625766777, 10542803580, 10459183233, 10374900230,
  10289964353, 10204354506, 10118064890, 10031184615, 9943612482, 9855342303, 9766367795, 9676682513, 9586279894, 9495153253,
  9403312879, 9310734602, 9217411291, 9123335622, 9028518141, 8932933159, 8836572876, 8739447991, 8641531555, 8542872752,
  8443424712, 8343159168, 8242067103, 8140139228, 8037366035, 7933758621, 7829286062, 7723938063, 7617704069, 7510573186,
  7402556709, 7293620610, 7183753016, 7072941721, 6961208450, 6848524034, 6734823072, 6620146092, 6504466601, 6387747462,
  6270014512, 6151207567, 6031362026, 5910403467, 5788353064, 5665181996, 5540869410, 5415399363, 5288747548, 5160888452,
  5031803139, 4901467934, 4769858295, 4636950450, 4502712039, 4367138973, 4230175865, 4091790824, 3951950226, 3810618265,
  3667756668, 3523325571, 3377281326, 3229578405, 3080167357, 2929006609, 2776024157, 2621158045, 2464341065, 2305499491,
  2144552397, 1981411082, 1815976659, 1648143178, 1477779066, 1304742761, 1128871393, 949974354, 767827691, 582157594,
  392628703, 198813390, 0]

private def c172_out : List Nat :=
[0, 141125830, 281658601, 421598410, 560945357, 699699544, 837861075, 975430057, 1112406601, 1248790817,
  1384582818, 1519782718, 1654390633, 1788406680, 1921830978, 2054663647, 2186904808, 2318554583, 2449613094, 2580080465,
  2709956820, 2839242284, 2967936982, 3096041038, 3223554577, 3350477725, 3476810606, 3602553344, 3727706064, 3852268888,
  3976241940, 4099625341, 4222419212, 4344623673, 4466238842, 4587264836, 4707701771, 4827549761, 4946808917, 5065479350,
  5183561168, 5301054476, 5417959381, 5534275993, 5650004418, 5765144759, 5879697116, 5993661585, 6107038259, 6219827226,
  6332028571, 6443642378, 6554668726, 6665107690, 6774959339, 6884223737, 6992900944, 7100991015, 7208493998, 7315409937,
  7421738870, 7527480829, 7632635840, 7737203922, 7841185089, 7944579347, 8047386697, 8149607133, 8251240643, 8352287207,
  8452746798, 8552619380, 8651904910, 8750603335, 8848714594, 8946238618, 9043175328, 9139524636, 9235286444, 9330460644,
  9425047118, 9519045738, 9612456365, 9705278850, 9797513030, 9889158733, 9980215774, 10070683954, 10160563063, 10249852877,
  10338553158, 10426663656, 10514184104, 10601114221, 10687453712, 10773202264, 10858359550, 10942925224, 11026898924, 11110280269,
  11193068859, 11275264276, 11356866082, 11437873818, 11518287004, 11598105137, 11677327691, 11755954117, 11833983839, 11911416256,
  11988250739, 12064486631, 12140123245, 12215159862, 12289595732, 12363430068, 12436662049, 12509290813, 12581315460, 12652735044,
  12723548574, 12793755010, 12863353259, 12932342171, 13000720534, 13068487068, 13135640419, 13202179151, 13268101733, 13333406530,
  13398091777, 13462158841, 13525609072, 13588443801, 13650664342, 13712272349, 13773269625, 13833657413, 13893436939, 13952609386,
  14011175944, 14069137786, 14126496066, 14183251922, 14239406447, 14294960743, 14349915895, 14404272968, 14458033010, 14511197025,
  14563765973, 14615740850, 14667122685, 14717912384, 14768110807, 14817718904, 14866737581, 14915167753, 14963010455, 15010266509,
  15056936690, 15103021784, 15148522614, 15193439929, 15237774458, 15281526912, 15324697984, 15367288348, 15409298688, 15450729671,
  15491581913, 15531856013, 15571552580, 15610672205, 15649215521, 15687183079, 15724575317, 15761392717, 15797635740, 15833305374,
  15868401585, 15902924808, 15936875458, 15970253929, 16003060594, 16035295807, 16066959901, 16098053188, 16128575925, 16158528383,
  16187910811, 16216723437, 16244966467, 16272640086, 16299744422, 16326279615, 16352245784, 16377643026, 16402471415, 16426730964,
  16450421701, 16473543631, 16496096735, 16518080971, 16539496272, 16560342547, 16580619681, 16600327493, 16619465817, 16638034464,
  16656033216, 16673461831, 16690320040, 16706608058, 16722326496, 16737474906, 16752052900, 16766059974, 16779495594, 16792359287,
  16804650460, 16816368489, 16827513272, 16838084120, 16848080311, 16857501091, 16866345673, 16874613237, 16882302928, 16889413956,
  16895945395, 16901896284, 16907265623, 16912052481, 16916255782, 16919874411, 16922907322, 16925353319, 16927211498, 16928480687,
  16929159558, 16929246738, 16928740807, 16927640300, 16925943822, 16923649809, 16920756646, 16917262664, 16913166142, 16908465435,
  16903158708, 16897244069, 16890719566, 16883583385, 16875833551, 16867467723, 16858483807, 16848879568, 16838652568, 16827800534,
  16816320855, 16804211142, 16791468588, 16778090523, 16764074127, 16749416474, 16734114563, 16718165269, 16701565337, 16684311421,
  16666400056, 16647827655, 16628590513, 16608684759, 16588106521, 16566851627, 16544915744, 16522294369, 16498982816, 16474976205,
  16450269452, 16424857249, 16398734053, 16371894068, 16344331288, 16316039324, 16287011464, 16257240644, 16226719413, 16195439892,
  16163393733, 16130572061, 16096965437, 16062563712, 16027355972, 15991330421, 15954474222, 15916773311, 15878212114, 15838773198,
  15798436745, 15757178915, 15715536720, 15673508456, 15631092391, 15588286785, 15545151477, 15501713713, 15457879071, 15413645749,
  15369007659, 15323967225, 15278522588, 15232671867, 15186413163, 15139740167, 15092655331, 15045156695, 14997242276, 14948910073,
  14900153541, 14850966050, 14801354642, 14751326444, 14700860845, 14649950986, 14598613414, 14546841238, 14494636996, 14442022379,
  14388961611, 14335447548, 14281482682, 14227074440, 14172210617, 14116888783, 14061106470, 14004861200, 13948150453, 13890976783,
  13833337642, 13775225276, 13716637029, 13657575489, 13598037967, 13538032384, 13477545357, 13416557900, 13355077951, 13293102627,
  13230722620, 13167763627, 13104305932, 13040346519, 12975882333, 12910910275, 12845427204, 12779429935, 12712915239, 12645873937,
  12578308614, 12510215898, 12441592368, 12372434553, 12302738931, 12232495735, 12161707534, 12090370644, 12018481334, 11946035793,
  11873023694, 11799447593, 11725303522, 11650587420, 11575295175, 11499422608, 11422965470, 11345919441, 11268273202, 11190029221,
  11111182955, 11031729780, 10951664991, 10870983801, 10789769111, 10708089294, 10625763005, 10542799852, 10459179549, 10374896590,
  10289960756, 10204350953, 10118061381, 10031181150, 9943609061, 9855338926, 9766364462, 9676679224, 9586276649, 9495150051,
  9403309721, 9310731488, 9217408221, 9123332596, 9028515159, 8932930221, 8836569982, 8739445141, 8641528749, 8542869990,
  8443421994, 8343156494, 8242064473, 8140136642, 8037363493, 7933756123, 7829283608, 7723935653, 7617701703, 7510570863,
  7402554430, 7293618375, 7183750824, 7072939573, 6961206346, 6848521974, 6734821056, 6620144120, 6504464673, 6387745578,
  6270012672, 6151205770, 6031360272, 5910401757, 5788351397, 5665180373, 5540867830, 5415397827, 5288746056, 5160887004,
  5031801735, 4901466574, 4769856979, 4636949178, 4502710811, 4367137789, 4230174724, 4091789727, 3951949172, 3810617255,
  3667755702, 3523324649, 3377280448, 3229577571, 3080166567, 2929005863, 2776023455, 2621157387, 2464340451, 2305498921,
  2144551871, 1981410600, 1815976221, 1648142783, 1477778715, 1304742454, 1128871130, 949974135, 767827515, 582157462,
  392628615, 198813346, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 472 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 342 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 87963552 88645440 1000000 tailC_130_1024 342 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 211144148406 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    211144148406 * 681888 ^ 60 ≤ 23 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 23 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 472, (runPrimalTours 472 130 1024 60 (gsInitList180 472)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 472) (b := 130) (epsP := 1024) (s_sub_b := 342) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 87963552) (bp := 88645440) (p := 681888) (q := 1000000)
    (D := 1000000000) (A := 211144148406) (B := 23) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c171_all : runPrimalTours 472 171 44000 6 u130 = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 301) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 472 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 300) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 472 172 44000 6 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 300) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 472 172 44000 20 c171_out = c172_out := by
  have ha0 : runPrimalTours 472 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 472 172 44000 20 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 472 172 44000 t c171_out) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 472 172 44000 14 6 c171_out).trans
        ((congrArg (runPrimalTours 472 172 44000 6) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 472 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 472 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 141125828 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 472 W14_D_FIN W14_EPS_172 (runCone 472 w14OuterCone c172_out) = 141125828 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 141125828 D24 (670795 * 670795) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 472 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 472 472 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 472 472 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 472, (gsSchedUQ24_180 472 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 472 w14OuterStages = (runPrimalTours 472 172 W14_EPS_172 20 (runPrimalTours 472 171 W14_EPS_172 6 (runPrimalTours 472 130 W14_EPS_PRE 60 (gsInitList180 472)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 472 w14OuterStages = (runPrimalTours 472 172 44000 20 (runPrimalTours 472 171 44000 6 (runPrimalTours 472 130 1024 60 (gsInitList180 472)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 472, (runPrimalTours 472 171 44000 6 (runPrimalTours 472 130 1024 60 (gsInitList180 472))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 472 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 472) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 472) (le_refl 472)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 472) (le_refl 472)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 141125828 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 472 W14_D_FIN W14_EPS_172
            (runCone 472 w14OuterCone (gsSchedUQ24_180 472 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 472 W14_D_FIN W14_EPS_172 (runCone 472 w14OuterCone c172_out) := hmono_n
      _ = 141125828 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((141125828 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((670795 * 670795 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
