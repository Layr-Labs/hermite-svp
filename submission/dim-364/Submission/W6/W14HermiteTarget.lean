import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 364` Hermite Multiplier (`gamma = 26484730 / 1000000 = 26.484730`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x14` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `109943361` (`gamma_exact = 26.484707 <= 26.484730`).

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
def W14_GAMMA_NUM : Nat := 26484730
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 14 W14_EPS_172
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
[0, 916897344, 1828742912, 2735536704, 3637278720, 4533968960, 5425607424, 6312194112, 7193729024, 8070212160,
  8941643520, 9808023104, 10669350912, 11525626944, 12376851200, 13223023680, 14064144384, 14900213312, 15731230464, 16557195840,
  17378109440, 18193971264, 19004781312, 19810539584, 20611246080, 21406900800, 22197503744, 22983054912, 23763554304, 24539001920,
  25309397760, 26074741824, 26835034112, 27590274624, 28340463360, 29085600320, 29825685504, 30560718912, 31290700544, 32015630400,
  32735508480, 33450334784, 34160109312, 34864832064, 35564503040, 36259122240, 36948689664, 37633205312, 38312669184, 38987081280,
  39656441600, 40320750144, 40980006912, 41634211904, 42283365120, 42927466560, 43566516224, 44200514112, 44829460224, 45453354560,
  46072197120, 46685987904, 47294726912, 47898414144, 48497049600, 49090633280, 49679165184, 50262645312, 50841073664, 51414450240,
  51982775040, 52546048064, 53104269312, 53657438784, 54205556480, 54748622400, 55286636544, 55819598912, 56347509504, 56870368320,
  57388175360, 57900930624, 58408634112, 58911285824, 59408885760, 59901433920, 60388930304, 60871374912, 61348767744, 61821108800,
  62288398080, 62750635584, 63207821312, 63659955264, 64107037440, 64549067840, 64986046464, 65417973312, 65844848384, 66266671680,
  66683443200, 67095162944, 67501830912, 67903447104, 68300011520, 68691524160, 69077985024, 69459394112, 69835751424, 70207056960,
  70573310720, 70934512704, 71290662912, 71641761344, 71987808000, 72328802880, 72664745984, 72995637312, 73321476864, 73642264640,
  73958000640, 74268684864, 74574317312, 74874897984, 75170426880, 75460904000, 75746329344, 76026702912, 76302024704, 76572294720,
  76837512960, 77097679424, 77352794112, 77602857024, 77847868160, 78087827520, 78322735104, 78552590912, 78777394944, 78997147200,
  79211847680, 79421496384, 79626093312, 79825638464, 80020131840, 80209573440, 80393963264, 80573301312, 80747587584, 80916822080,
  81081004800, 81240135744, 81394214912, 81543242304, 81687217920, 81826141760, 81960013824, 82088834112, 82212602624, 82331319360,
  82444984320, 82553597504, 82657158912, 82755668544, 82849126400, 82937532480, 83020886784, 83099189312, 83172440064, 83240639040,
  83303786240, 83361881664, 83414925312, 83462917184, 83505857280, 83543745600, 83576582144, 83604366912, 83627099904, 83644781120,
  83657410560, 83664988224, 83667514112, 83664988224, 83657410560, 83644781120, 83627099904, 83604366912, 83576582144, 83543745600,
  83505857280, 83462917184, 83414925312, 83361881664, 83303786240, 83240639040, 83172440064, 83099189312, 83020886784, 82937532480,
  82849126400, 82755668544, 82657158912, 82553597504, 82444984320, 82331319360, 82212602624, 82088834112, 81960013824, 81826141760,
  81687217920, 81543242304, 81394214912, 81240135744, 81081004800, 80916822080, 80747587584, 80573301312, 80393963264, 80209573440,
  80020131840, 79825638464, 79626093312, 79421496384, 79211847680, 78997147200, 78777394944, 78552590912, 78322735104, 78087827520,
  77847868160, 77602857024, 77352794112, 77097679424, 76837512960, 76572294720, 76302024704, 76026702912, 75746329344, 75460904000,
  75170426880, 74874897984, 74574317312, 74268684864, 73958000640, 73642264640, 73321476864, 72995637312, 72664745984, 72328802880,
  71987808000, 71641761344, 71290662912, 70934512704, 70573310720, 70207056960, 69835751424, 69459394112, 69077985024, 68691524160,
  68300011520, 67903447104, 67501830912, 67095162944, 66683443200, 66266671680, 65844848384, 65417973312, 64986046464, 64549067840,
  64107037440, 63659955264, 63207821312, 62750635584, 62288398080, 61821108800, 61348767744, 60871374912, 60388930304, 59901433920,
  59408885760, 58911285824, 58408634112, 57900930624, 57388175360, 56870368320, 56347509504, 55819598912, 55286636544, 54748622400,
  54205556480, 53657438784, 53104269312, 52546048064, 51982775040, 51414450240, 50841073664, 50262645312, 49679165184, 49090633280,
  48497049600, 47898414144, 47294726912, 46685987904, 46072197120, 45453354560, 44829460224, 44200514112, 43566516224, 42927466560,
  42283365120, 41634211904, 40980006912, 40320750144, 39656441600, 38987081280, 38312669184, 37633205312, 36948689664, 36259122240,
  35564503040, 34864832064, 34160109312, 33450334784, 32735508480, 32015630400, 31290700544, 30560718912, 29825685504, 29085600320,
  28340463360, 27590274624, 26835034112, 26074741824, 25309397760, 24539001920, 23763554304, 22983054912, 22197503744, 21406900800,
  20611246080, 19810539584, 19004781312, 18193971264, 17378109440, 16557195840, 15731230464, 14900213312, 14064144384, 13223023680,
  12376851200, 11525626944, 10669350912, 9808023104, 8941643520, 8070212160, 7193729024, 6312194112, 5425607424, 4533968960,
  3637278720, 2735536704, 1828742912, 916897344, 0]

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
[0, 132120739, 263519455, 394196250, 524151234, 653384524, 781896246, 909686531, 1036755517, 1163103349,
  1288730177, 1413636158, 1537821452, 1661286225, 1784030647, 1906054892, 2027359138, 2147943567, 2267808369, 2386953745,
  2505379899, 2623087035, 2740075359, 2856345077, 2971896396, 3086729521, 3200844657, 3314242014, 3426921800, 3538884221,
  3650129480, 3760657779, 3870469315, 3979564282, 4087942872, 4195605272, 4302551665, 4408782230, 4514297139, 4619096561,
  4723180658, 4826549587, 4929203497, 5031142534, 5132366837, 5232876537, 5332671757, 5431752610, 5530119200, 5627771623,
  5724709964, 5820934297, 5916444684, 6011241177, 6105323817, 6198692631, 6291347633, 6383288824, 6474516192, 6565029711,
  6654829338, 6743915016, 6832286671, 6919944210, 7006887526, 7093116490, 7178630958, 7263430763, 7347515720, 7430885621,
  7513540237, 7595479316, 7676702583, 7757209738, 7837000455, 7916074382, 7994431140, 8072070320, 8148991485, 8225194166,
  8300677863, 8375442043, 8449486136, 8522809536, 8595411598, 8667291638, 8738448928, 8808882698, 8878592130, 8947576359,
  9015834468, 9083365487, 9150168386, 9216242077, 9281585406, 9346197150, 9410076013, 9473220621, 9535629515, 9597301143,
  9658233854, 9718425888, 9777875362, 9836580260, 9894538413, 9951747476, 10008204894, 10063912790, 10118873332, 10173088569,
  10226560386, 10279290716, 10331281455, 10382535182, 10433053116, 10482837082, 10531888870, 10580210233, 10627802885, 10674668503,
  10720808727, 10766225160, 10810919322, 10854892741, 10898146906, 10940683271, 10982503250, 11023608220, 11063999471, 11103678305,
  11142645984, 11180903733, 11218452737, 11255294093, 11291428909, 11326858254, 11361583158, 11395604611, 11428923564, 11461540928,
  11493457572, 11524674274, 11555191823, 11585010967, 11614132414, 11642556830, 11670284839, 11697317698, 11723657180, 11749303649,
  11774257541, 11798519133, 11822088657, 11844966418, 11867152557, 11888647169, 11909451034, 11929564148, 11948986459, 11967717867,
  11985758224, 12003107332, 12019764943, 12035730891, 12051004825, 12065586342, 12079474985, 12092670382, 12105171967, 12116979119,
  12128091302, 12138507779, 12148228196, 12157251841, 12165577791, 12173205061, 12180132601, 12186359297, 12191884128, 12196705845,
  12200823127, 12204234584, 12206938753, 12208934268, 12210219513, 12210792792, 12210652329, 12209796530, 12208223587, 12205931204,
  12202917415, 12199180065, 12194716730, 12189525203, 12183602833, 12176947260, 12169555571, 12161425038, 12152552732, 12142935587,
  12132570439, 12121453960, 12109582653, 12096952902, 12083560937, 12069402828, 12054474493, 12038771634, 12022289953, 12005024762,
  11986971161, 11968124033, 11948478023, 11928027524, 11906766667, 11884689292, 11861788937, 11838058811, 11813491856, 11788080516,
  11761816816, 11734692329, 11706698126, 11677824726, 11648062041, 11617399303, 11585825014, 11553326756, 11519891122, 11485503562,
  11450148180, 11413807489, 11376462048, 11338090013, 11298666473, 11258161731, 11217181341, 11175733225, 11133804004, 11091374694,
  11048453236, 11005036749, 10961215929, 10916816475, 10871918674, 10826519513, 10780615940, 10734204859, 10687283133, 10639847579,
  10591894972, 10543416136, 10494413659, 10444884173, 10394824260, 10344230453, 10293099233, 10241420837, 10189197838, 10136426555,
  10083103262, 10029224151, 9974778899, 9919770066, 9864193688, 9808045710, 9751322023, 9694018452, 9636130753, 9577654610,
  9518578710, 9458905525, 9398630517, 9337749067, 9276256475, 9214147960, 9151506428, 9088400257, 9024648109, 8960259596,
  8895214439, 8829507137, 8763147478, 8696114374, 8628402032, 8560099568, 8491105790, 8421414517, 8351019473, 8279914220,
  8208092203, 8135546745, 8062288143, 7988292234, 7913551897, 7838059816, 7761826546, 7684826406, 7607051607, 7528512857,
  7449183218, 7369111883, 7288251993, 7206575292, 7124072775, 7040735164, 6956552963, 6871537282, 6785657210, 6698902465,
  6611262507, 6522726455, 6433305621, 6342965991, 6251695708, 6159482584, 6066348361, 5972263889, 5877163785, 5781088597,
  5684011853, 5585896438, 5486768211, 5386567012, 5285328265, 5182977575, 5079536143, 4974975177, 4869273854, 4762416264,
  4654378134, 4545133987, 4434664926, 4322947316, 4209956657, 4095669225, 3980052709, 3863103073, 3744764986, 3625006619,
  3503794414, 3381092637, 3256863093, 3131066002, 3003657809, 2874593089, 2743822503, 2611304605, 2476967531, 2340749483,
  2202583432, 2062395856, 1920106066, 1775625637, 1628856007, 1479691616, 1328001369, 1173644301, 1016458310, 856253810,
  692808280, 525850060, 355047372, 179979749, 0]

private def eVec130 : List Nat :=
[0, 14739976, 29377738, 43912788, 58344643, 72672831, 86896898, 101016398, 115030902, 128939992,
  142743263, 156440321, 170030787, 183514292, 196890480, 210159007, 223319540, 236371757, 249315349, 262150016,
  274875472, 287491438, 299997650, 312393851, 324679795, 336855249, 348919988, 360873796, 372716469, 384447812,
  396067638, 407575773, 418972048, 430256307, 441428400, 452488188, 463435540, 474270334, 484992456, 495601800,
  506098270, 516481777, 526752240, 536909585, 546953749, 556884672, 566702307, 576406610, 585997546, 595475087,
  604839214, 614089912, 623227175, 632251002, 641161401, 649958385, 658641974, 667212195, 675669080, 684012668,
  692243004, 700360138, 708364129, 716255039, 724032935, 731697893, 739249991, 746689316, 754015957, 761230010,
  768331576, 775320762, 782197678, 788962440, 795615170, 802155992, 808585038, 814902442, 821108343, 827202887,
  833186220, 839058496, 844819872, 850470508, 856010570, 861440227, 866759653, 871969023, 877068519, 882058325,
  886938630, 891709624, 896371504, 900924469, 905368719, 909704462, 913931905, 918051260, 922062743, 925966572,
  929762968, 933452155, 937034360, 940509813, 943878748, 947141398, 950298004, 953349379, 956296335, 959139673,
  961880191, 964518681, 967055926, 969492706, 971829793, 974067954, 976207951, 978250538, 980196465, 982046475,
  983801306, 985461690, 987028354, 988502018, 989883398, 991173205, 992372141, 993480907, 994500196, 995430696,
  996273090, 997028056, 997696267, 998278389, 998775085, 999187013, 999514823, 999759164, 999920677, 1000000000,
  999997764, 999914598, 999751123, 999507957, 999185714, 998785002, 998306423, 997750578, 997118061, 996409461,
  995625364, 994766350, 993832995, 992825873, 991745549, 990592587, 989367546, 988070980, 986703440, 985265471,
  983757616, 982180411, 980534390, 978820083, 977038015, 975188707, 973272676, 971290436, 969242495, 967129360,
  964951532, 962709508, 960403782, 958034844, 955603181, 953109275, 950553605, 947936646, 945258868, 942520742,
  939722729, 936865291, 933948886, 930973967, 927940983, 924850382, 921702606, 918498096, 915237288, 911920615,
  908548507, 905121390, 901639687, 898103818, 894514201, 890871247, 887175369, 883426972, 879626460, 875774235,
  871870695, 867916234, 863911243, 859856112, 855751226, 851596968, 847393718, 843141852, 838841745, 834493768,
  830098288, 825655672, 821166281, 816630476, 812048614, 807421049, 802748132, 798030213, 793267637, 788460748,
  783609887, 778715393, 773777600, 768796842, 763773450, 758707751, 753600070, 748450732, 743260055, 738028359,
  732755958, 727443167, 722090294, 716697650, 711265539, 705794266, 700322993, 694851720, 689380447, 683909174,
  678437901, 672966628, 667495355, 662024082, 656552809, 651081536, 645610263, 640138990, 634667717, 629196444,
  623725171, 618253898, 612782625, 607311352, 601840079, 596368806, 590897533, 585426260, 579954987, 574483714,
  569012441, 563541168, 558069895, 552598622, 547127349, 541656076, 536184803, 530713530, 525242257, 519770984,
  514299711, 508828438, 503357165, 497885892, 492414619, 486943346, 481472073, 476000800, 470529527, 465058254,
  459586981, 454115708, 448644435, 443173162, 437701889, 432230616, 426759343, 421288070, 415816797, 410345524,
  404874251, 399402978, 393931705, 388460432, 382989159, 377517886, 372046613, 366575340, 361104067, 355632794,
  350161521, 344690248, 339218975, 333747702, 328276429, 322805156, 317333883, 311862610, 306391337, 300920064,
  295448791, 289977518, 284506245, 279034972, 273563699, 268092426, 262621152, 257149878, 251678604, 246207330,
  240736056, 235264782, 229793508, 224322234, 218850960, 213379686, 207908412, 202437138, 196965864, 191494590,
  186023316, 180552042, 175080768, 169609494, 164138220, 158666946, 153195672, 147724398, 142253124, 136781850,
  131310576, 125839302, 120368028, 114896754, 109425480, 103954206, 98482932, 93011658, 87540384, 82069110,
  76597836, 71126562, 65655288, 60184014, 54712740, 49241466, 43770192, 38298918, 32827644, 27356370,
  21885096, 16413822, 10942548, 5471274, 0]

private def u130 : List Nat :=
[0, 132120740, 263519456, 394196251, 524151235, 653384525, 781896247, 909686532, 1036755518, 1163103350,
  1288730178, 1413636159, 1537821453, 1661286226, 1784030648, 1906054893, 2027359139, 2147943568, 2267808370, 2386953746,
  2505379900, 2623087036, 2740075360, 2856345078, 2971896397, 3086729522, 3200844658, 3314242015, 3426921801, 3538884222,
  3650129481, 3760657780, 3870469316, 3979564283, 4087942873, 4195605273, 4302551666, 4408782231, 4514297140, 4619096562,
  4723180659, 4826549588, 4929203498, 5031142535, 5132366838, 5232876538, 5332671758, 5431752611, 5530119201, 5627771624,
  5724709965, 5820934298, 5916444685, 6011241178, 6105323818, 6198692632, 6291347634, 6383288825, 6474516193, 6565029712,
  6654829339, 6743915017, 6832286672, 6919944211, 7006887527, 7093116491, 7178630959, 7263430764, 7347515721, 7430885622,
  7513540238, 7595479317, 7676702584, 7757209739, 7837000456, 7916074383, 7994431141, 8072070321, 8148991486, 8225194167,
  8300677864, 8375442044, 8449486137, 8522809537, 8595411599, 8667291639, 8738448929, 8808882699, 8878592131, 8947576360,
  9015834469, 9083365488, 9150168387, 9216242078, 9281585407, 9346197151, 9410076014, 9473220622, 9535629516, 9597301144,
  9658233855, 9718425889, 9777875363, 9836580261, 9894538414, 9951747477, 10008204895, 10063912791, 10118873333, 10173088570,
  10226560387, 10279290717, 10331281456, 10382535183, 10433053117, 10482837083, 10531888871, 10580210234, 10627802886, 10674668504,
  10720808728, 10766225161, 10810919323, 10854892742, 10898146907, 10940683272, 10982503251, 11023608221, 11063999472, 11103678306,
  11142645985, 11180903734, 11218452738, 11255294094, 11291428910, 11326858255, 11361583159, 11395604612, 11428923565, 11461540929,
  11493457573, 11524674275, 11555191824, 11585010968, 11614132415, 11642556831, 11670284840, 11697317699, 11723657181, 11749303650,
  11774257542, 11798519134, 11822088658, 11844966419, 11867152558, 11888647170, 11909451035, 11929564149, 11948986460, 11967717868,
  11985758225, 12003107333, 12019764944, 12035730892, 12051004826, 12065586343, 12079474986, 12092670383, 12105171968, 12116979120,
  12128091303, 12138507780, 12148228197, 12157251842, 12165577792, 12173205062, 12180132602, 12186359298, 12191884129, 12196705846,
  12200823128, 12204234585, 12206938754, 12208934269, 12210219514, 12210792793, 12210652330, 12209796531, 12208223588, 12205931205,
  12202917416, 12199180066, 12194716731, 12189525204, 12183602834, 12176947261, 12169555572, 12161425039, 12152552733, 12142935588,
  12132570440, 12121453961, 12109582654, 12096952903, 12083560938, 12069402829, 12054474494, 12038771635, 12022289954, 12005024763,
  11986971162, 11968124034, 11948478024, 11928027525, 11906766668, 11884689293, 11861788938, 11838058812, 11813491857, 11788080517,
  11761816817, 11734692330, 11706698127, 11677824727, 11648062042, 11617399304, 11585825015, 11553326757, 11519891123, 11485503563,
  11450148181, 11413807490, 11376462049, 11338090014, 11298666474, 11258161732, 11217181342, 11175733226, 11133804005, 11091374695,
  11048453237, 11005036750, 10961215930, 10916816476, 10871918675, 10826519514, 10780615941, 10734204860, 10687283134, 10639847580,
  10591894973, 10543416137, 10494413660, 10444884174, 10394824261, 10344230454, 10293099234, 10241420838, 10189197839, 10136426556,
  10083103263, 10029224152, 9974778900, 9919770067, 9864193689, 9808045711, 9751322024, 9694018453, 9636130754, 9577654611,
  9518578711, 9458905526, 9398630518, 9337749068, 9276256476, 9214147961, 9151506429, 9088400258, 9024648110, 8960259597,
  8895214440, 8829507138, 8763147479, 8696114375, 8628402033, 8560099569, 8491105791, 8421414518, 8351019474, 8279914221,
  8208092204, 8135546746, 8062288144, 7988292235, 7913551898, 7838059817, 7761826547, 7684826407, 7607051608, 7528512858,
  7449183219, 7369111884, 7288251994, 7206575293, 7124072776, 7040735165, 6956552964, 6871537283, 6785657211, 6698902466,
  6611262508, 6522726456, 6433305622, 6342965992, 6251695709, 6159482585, 6066348362, 5972263890, 5877163786, 5781088598,
  5684011854, 5585896439, 5486768212, 5386567013, 5285328266, 5182977576, 5079536144, 4974975178, 4869273855, 4762416265,
  4654378135, 4545133988, 4434664927, 4322947317, 4209956658, 4095669226, 3980052710, 3863103074, 3744764987, 3625006620,
  3503794415, 3381092638, 3256863094, 3131066003, 3003657810, 2874593090, 2743822504, 2611304606, 2476967532, 2340749484,
  2202583433, 2062395857, 1920106067, 1775625638, 1628856008, 1479691617, 1328001370, 1173644302, 1016458311, 856253811,
  692808281, 525850061, 355047373, 179979750, 0]

private def c172_out : List Nat :=
[0, 109943364, 219288794, 328035633, 436183194, 543730758, 650677574, 757022857, 862765785, 967905496,
  1072441089, 1176371619, 1279696096, 1382413479, 1484522675, 1586022533, 1686911842, 1787189322, 1886853619, 1985903297,
  2084336826, 2182152570, 2279348764, 2375926775, 2471887952, 2567233628, 2661965116, 2756084070, 2849592292, 2942491026,
  3034781498, 3126464891, 3217542395, 3308015183, 3397884409, 3487151211, 3575816682, 3663881925, 3751348023, 3838216042,
  3924487030, 4010161991, 4095241885, 4179727708, 4263620489, 4346921134, 4429630503, 4511749546, 4593279169, 4674220286,
  4754573934, 4834340934, 4913522061, 4992118100, 5070129876, 5147558136, 5224403610, 5300667010, 5376349028, 5451450337,
  5525971623, 5599913551, 5673276739, 5746061785, 5818269298, 5889899868, 5960954129, 6031432632, 6101335815, 6170664160,
  6239418129, 6307598708, 6375205865, 6442240034, 6508701629, 6574591045, 6639908656, 6704654815, 6768829855, 6832434088,
  6895467771, 6957931174, 7019824547, 7081148118, 7141902093, 7202086658, 7261701939, 7320748077, 7379225191, 7437133378,
  7494472712, 7551243206, 7607444888, 7663077763, 7718141812, 7772636993, 7826563239, 7879920459, 7932708538, 7984927295,
  8036576564, 8087656156, 8138165853, 8188105413, 8237474567, 8286273530, 8334502913, 8382162268, 8429251207, 8475769226,
  8521715791, 8567090429, 8611892547, 8656121521, 8699777249, 8742859042, 8785366178, 8827297903, 8868653430, 8909431939,
  8949632575, 8989254548, 9028296932, 9066758765, 9104639049, 9141936852, 9178651098, 9214780672, 9250324528, 9285281470,
  9319650593, 9353430727, 9386620543, 9419218668, 9451223682, 9482634119, 9513448586, 9543665518, 9573283299, 9602300261,
  9630714684, 9658524921, 9685729139, 9712325445, 9738311887, 9763686650, 9788447761, 9812592877, 9836119905, 9859026610,
  9881310555, 9902969465, 9924000731, 9944401963, 9964170353, 9983303232, 10001797780, 10019651072, 10036860106, 10053421757,
  10069332770, 10084589798, 10099189377, 10113127920, 10126401722, 10139006912, 10150939618, 10162195668, 10172770729, 10182660298,
  10191859689, 10200364022, 10208168213, 10215266954, 10221654702, 10227325661, 10232273825, 10236492805, 10239975889, 10242716013,
  10244705726, 10245937149, 10246401934, 10246091206, 10244995526, 10243104745, 10240407949, 10236893342, 10232548087, 10227358120,
  10221307867, 10214379895, 10206554386, 10197807500, 10188676249, 10179158929, 10169253808, 10158959146, 10148334782, 10137407962,
  10126084264, 10114361886, 10102234740, 10089705250, 10076771557, 10063431780, 10049684020, 10035521968, 10020948076, 10005960384,
  9990556909, 9974735650, 9958490062, 9941813515, 9924713051, 9907195797, 9889241142, 9870842227, 9852015599, 9832754367,
  9813061069, 9792957396, 9772407572, 9751404453, 9729950531, 9708053233, 9685700354, 9662889464, 9639618095, 9615883769,
  9591683966, 9567021240, 9541893043, 9516291621, 9490214318, 9463663722, 9436637144, 9409142505, 9381166422, 9352689909,
  9323720904, 9294256524, 9264387461, 9233939412, 9202992661, 9171544192, 9139590950, 9107129836, 9074157709, 9040671384,
  9006667632, 8972137274, 8937082895, 8901501123, 8865388537, 8828741666, 8791556988, 8753824736, 8715547479, 8676721532,
  8637343166, 8597408569, 8556907414, 8515842257, 8474209130, 8432003972, 8389222671, 8345861048, 8301914854, 8257379769,
  8212244473, 8166511436, 8120176114, 8073233883, 8025680038, 7977509792, 7928806046, 7879637173, 7829821828, 7779369619,
  7728260260, 7676488245, 7624063355, 7570964496, 7517185868, 7462816581, 7407755436, 7351996245, 7295532725, 7238358431,
  7180466800, 7121851146, 7062521760, 7002454470, 6941642147, 6880077466, 6817770973, 6754696979, 6690847684, 6626233786,
  6560828338, 6494680523, 6427743470, 6359988914, 6291407837, 6221990950, 6151728745, 6080632319, 6008670748, 5935833737,
  5862110731, 5787490835, 5711985346, 5635560234, 5558203627, 5479903320, 5400681037, 5320507609, 5239317635, 5157151643,
  5073983140, 4989774989, 4904553027, 4818257069, 4730922515, 4642474944, 4552935528, 4462275448, 4370473849, 4277514790,
  4183373963, 4088025855, 3991451530, 3893627313, 3794528661, 3694131804, 3592404381, 3489342303, 3384890182, 3279016129,
  3171686518, 3062865545, 2952514936, 2840594827, 2727061570, 2611869637, 2494969576, 2376319816, 2255848352, 2133493227,
  2009187235, 1882856649, 1754420543, 1623790216, 1490866781, 1355544287, 1217691163, 1077165846, 933805466, 787419415,
  637783739, 484624630, 327606727, 166302402, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 364 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 234 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 67073292 67593240 1000000 tailC_130_1024 234 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 134688482975 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    134688482975 * 519948 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 364, (runPrimalTours 364 130 1024 40 (gsInitList180 364)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 364) (b := 130) (epsP := 1024) (s_sub_b := 234) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 67073292) (bp := 67593240) (p := 519948) (q := 1000000)
    (D := 1000000000) (A := 134688482975) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 364 172 44000 14 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 192) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 364 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 364 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 109943361 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 364 W14_D_FIN W14_EPS_172 (runCone 364 w14OuterCone c172_out) = 109943361 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 109943361 D24 (26484730 * 26484730) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 364 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 364 364 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 364 364 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 364, (gsSchedUQ24_180 364 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 364 w14OuterStages = (runPrimalTours 364 172 W14_EPS_172 14 (runPrimalTours 364 130 W14_EPS_PRE 40 (gsInitList180 364))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 364 w14OuterStages = (runPrimalTours 364 172 44000 14 (runPrimalTours 364 130 1024 40 (gsInitList180 364))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 14 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 364 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 364) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 364) (le_refl 364)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 364) (le_refl 364)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 109943361 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 364 W14_D_FIN W14_EPS_172
            (runCone 364 w14OuterCone (gsSchedUQ24_180 364 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 364 W14_D_FIN W14_EPS_172 (runCone 364 w14OuterCone c172_out) := hmono_n
      _ = 109943361 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((109943361 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((26484730 * 26484730 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
