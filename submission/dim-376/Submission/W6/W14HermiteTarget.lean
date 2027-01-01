import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 376` Hermite Multiplier (`gamma = 29397495 / 1000000 = 29.397495`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x15` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `113444289` (`gamma_exact = 29.397313 <= 29.397495`).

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
def W14_GAMMA_NUM : Nat := 29397495
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 15 W14_EPS_172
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
[0, 947208000, 1889364224, 2826468672, 3758521344, 4685522240, 5607471360, 6524368704, 7436214272, 8343008064,
  9244750080, 10141440320, 11033078784, 11919665472, 12801200384, 13677683520, 14549114880, 15415494464, 16276822272, 17133098304,
  17984322560, 18830495040, 19671615744, 20507684672, 21338701824, 22164667200, 22985580800, 23801442624, 24612252672, 25418010944,
  26218717440, 27014372160, 27804975104, 28590526272, 29371025664, 30146473280, 30916869120, 31682213184, 32442505472, 33197745984,
  33947934720, 34693071680, 35433156864, 36168190272, 36898171904, 37623101760, 38342979840, 39057806144, 39767580672, 40472303424,
  41171974400, 41866593600, 42556161024, 43240676672, 43920140544, 44594552640, 45263912960, 45928221504, 46587478272, 47241683264,
  47890836480, 48534937920, 49173987584, 49807985472, 50436931584, 51060825920, 51679668480, 52293459264, 52902198272, 53505885504,
  54104520960, 54698104640, 55286636544, 55870116672, 56448545024, 57021921600, 57590246400, 58153519424, 58711740672, 59264910144,
  59813027840, 60356093760, 60894107904, 61427070272, 61954980864, 62477839680, 62995646720, 63508401984, 64016105472, 64518757184,
  65016357120, 65508905280, 65996401664, 66478846272, 66956239104, 67428580160, 67895869440, 68358106944, 68815292672, 69267426624,
  69714508800, 70156539200, 70593517824, 71025444672, 71452319744, 71874143040, 72290914560, 72702634304, 73109302272, 73510918464,
  73907482880, 74298995520, 74685456384, 75066865472, 75443222784, 75814528320, 76180782080, 76541984064, 76898134272, 77249232704,
  77595279360, 77936274240, 78272217344, 78603108672, 78928948224, 79249736000, 79565472000, 79876156224, 80181788672, 80482369344,
  80777898240, 81068375360, 81353800704, 81634174272, 81909496064, 82179766080, 82444984320, 82705150784, 82960265472, 83210328384,
  83455339520, 83695298880, 83930206464, 84160062272, 84384866304, 84604618560, 84819319040, 85028967744, 85233564672, 85433109824,
  85627603200, 85817044800, 86001434624, 86180772672, 86355058944, 86524293440, 86688476160, 86847607104, 87001686272, 87150713664,
  87294689280, 87433613120, 87567485184, 87696305472, 87820073984, 87938790720, 88052455680, 88161068864, 88264630272, 88363139904,
  88456597760, 88545003840, 88628358144, 88706660672, 88779911424, 88848110400, 88911257600, 88969353024, 89022396672, 89070388544,
  89113328640, 89151216960, 89184053504, 89211838272, 89234571264, 89252252480, 89264881920, 89272459584, 89274985472, 89272459584,
  89264881920, 89252252480, 89234571264, 89211838272, 89184053504, 89151216960, 89113328640, 89070388544, 89022396672, 88969353024,
  88911257600, 88848110400, 88779911424, 88706660672, 88628358144, 88545003840, 88456597760, 88363139904, 88264630272, 88161068864,
  88052455680, 87938790720, 87820073984, 87696305472, 87567485184, 87433613120, 87294689280, 87150713664, 87001686272, 86847607104,
  86688476160, 86524293440, 86355058944, 86180772672, 86001434624, 85817044800, 85627603200, 85433109824, 85233564672, 85028967744,
  84819319040, 84604618560, 84384866304, 84160062272, 83930206464, 83695298880, 83455339520, 83210328384, 82960265472, 82705150784,
  82444984320, 82179766080, 81909496064, 81634174272, 81353800704, 81068375360, 80777898240, 80482369344, 80181788672, 79876156224,
  79565472000, 79249736000, 78928948224, 78603108672, 78272217344, 77936274240, 77595279360, 77249232704, 76898134272, 76541984064,
  76180782080, 75814528320, 75443222784, 75066865472, 74685456384, 74298995520, 73907482880, 73510918464, 73109302272, 72702634304,
  72290914560, 71874143040, 71452319744, 71025444672, 70593517824, 70156539200, 69714508800, 69267426624, 68815292672, 68358106944,
  67895869440, 67428580160, 66956239104, 66478846272, 65996401664, 65508905280, 65016357120, 64518757184, 64016105472, 63508401984,
  62995646720, 62477839680, 61954980864, 61427070272, 60894107904, 60356093760, 59813027840, 59264910144, 58711740672, 58153519424,
  57590246400, 57021921600, 56448545024, 55870116672, 55286636544, 54698104640, 54104520960, 53505885504, 52902198272, 52293459264,
  51679668480, 51060825920, 50436931584, 49807985472, 49173987584, 48534937920, 47890836480, 47241683264, 46587478272, 45928221504,
  45263912960, 44594552640, 43920140544, 43240676672, 42556161024, 41866593600, 41171974400, 40472303424, 39767580672, 39057806144,
  38342979840, 37623101760, 36898171904, 36168190272, 35433156864, 34693071680, 33947934720, 33197745984, 32442505472, 31682213184,
  30916869120, 30146473280, 29371025664, 28590526272, 27804975104, 27014372160, 26218717440, 25418010944, 24612252672, 23801442624,
  22985580800, 22164667200, 21338701824, 20507684672, 19671615744, 18830495040, 17984322560, 17133098304, 16276822272, 15415494464,
  14549114880, 13677683520, 12801200384, 11919665472, 11033078784, 10141440320, 9244750080, 8343008064, 7436214272, 6524368704,
  5607471360, 4685522240, 3758521344, 2826468672, 1889364224, 947208000, 0]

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
[0, 136423105, 272123718, 407101817, 541357392, 674890445, 807700989, 939789050, 1071154663, 1201797876,
  1331718745, 1460917336, 1589393725, 1717147998, 1844180248, 1970490577, 2096079095, 2220945919, 2345091174, 2468514992,
  2591217511, 2713198876, 2834459238, 2954998752, 3074817579, 3193915885, 3312293840, 3429951619, 3546889399, 3663107362,
  3778605697, 3893384607, 4007444294, 4120784964, 4233406822, 4345310074, 4456494926, 4566961585, 4676710255, 4785741146,
  4894054466, 5001650421, 5108529214, 5214691046, 5320136115, 5424864616, 5528876740, 5632172674, 5734752601, 5836616699,
  5937765142, 6038198098, 6137915729, 6236918191, 6335205634, 6432778204, 6529636041, 6625779275, 6721208029, 6815922416,
  6909922540, 7003208497, 7095780371, 7187638237, 7278782158, 7369212185, 7458928358, 7547930705, 7636219241, 7723793965,
  7810654866, 7896801919, 7982235080, 8066954292, 8150959481, 8234250554, 8316827404, 8398689902, 8479837904, 8560271243,
  8639989733, 8718993167, 8797281316, 8874853929, 8951710730, 9027851419, 9103275670, 9177983131, 9251973423, 9325246137,
  9397800835, 9469637050, 9540754281, 9611151995, 9680829622, 9749786555, 9818022151, 9885535724, 9952326548, 10018393852,
  10083736818, 10148354581, 10212246224, 10275410776, 10337847209, 10399554434, 10460531296, 10520776574, 10580288971, 10639067113,
  10697109541, 10754414703, 10810980948, 10866806516, 10921889524, 10976227956, 11029819642, 11082662238, 11134753190, 11186094620,
  11236688696, 11286537466, 11335642817, 11384006681, 11431630954, 11478518215, 11524669682, 11570087182, 11614772504, 11658727400,
  11701953585, 11744452737, 11786226495, 11827276462, 11867604158, 11907211110, 11946098809, 11984268708, 12021722221, 12058460724,
  12094485509, 12129797877, 12164399090, 12198290373, 12231472911, 12263947800, 12295716149, 12326779028, 12357137466, 12386792453,
  12415744940, 12443995837, 12471546015, 12498396250, 12524547332, 12550000010, 12574754991, 12598812941, 12622174484, 12644840877,
  12666813893, 12688093896, 12708681322, 12728576448, 12747779505, 12766290799, 12784110471, 12801238617, 12817676016, 12833422664,
  12848478509, 12862843451, 12876517342, 12889499984, 12901791129, 12913390611, 12924298079, 12934513129, 12944035305, 12952864236,
  12960999355, 12968440040, 12975185757, 12981235768, 12986589718, 12991246897, 12995206381, 12998467184, 13001028258, 13002888487,
  13004046852, 13004502102, 13004252918, 13003297909, 13001635612, 12999264661, 12996183439, 12992390252, 12987883323, 12982661058,
  12976721649, 12970062800, 12962682545, 12954578729, 12945748928, 12936190935, 12925902099, 12914880060, 12903121904, 12890624904,
  12877386132, 12863402521, 12848670907, 12833187962, 12816950189, 12799953972, 12782195540, 12763670964, 12744376163, 12724306837,
  12703458690, 12681827032, 12659406965, 12636193370, 12612180894, 12587363929, 12561736605, 12535292763, 12508025942, 12479929350,
  12450995929, 12421218122, 12390587956, 12359097003, 12326736334, 12293496468, 12259367317, 12224338113, 12188397357, 12151532633,
  12113730533, 12074976507, 12035254659, 11994547502, 11952835595, 11910097093, 11866307087, 11821435879, 11776089023, 11730274441,
  11683978754, 11637182977, 11589895053, 11542112100, 11493924814, 11445158894, 11395894626, 11346128999, 11295858960, 11245081413,
  11193793221, 11141991201, 11089672127, 11036826825, 10983457882, 10929561929, 10875135550, 10820175277, 10764677590, 10708632728,
  10652043263, 10594905513, 10537215753, 10478970175, 10420158457, 10360783158, 10300840314, 10240325869, 10179235715, 10117565677,
  10055311512, 9992468903, 9929026536, 9864986885, 9800345411, 9735097495, 9669238437, 9602763456, 9535755458, 9468282821,
  9400164206, 9331409227, 9261997603, 9191923835, 9121197710, 9049798140, 8977719332, 8905050402, 8831690157, 8757632418,
  8682870908, 8607399189, 8531210706, 8454298781, 8376673712, 8298311337, 8219204534, 8139345987, 8058746250, 7977379644,
  7895238379, 7812333163, 7728637058, 7644199256, 7558972899, 7472929732, 7386060749, 7298356672, 7209808005, 7120425858,
  7030179320, 6939058109, 6847051685, 6754149167, 6660361867, 6565655770, 6470019021, 6373439431, 6275938742, 6177487804,
  6078021234, 5977579580, 5876136370, 5773654489, 5670159796, 5565592131, 5459986918, 5353269762, 5245461863, 5136534430,
  5026466641, 4915242585, 4802837989, 4689227376, 4574391848, 4458307771, 4340950646, 4222296748, 4102313766, 3980997664,
  3858293111, 3734168278, 3608589606, 3481521362, 3352925351, 3222761794, 3090987135, 2957555949, 2822418897, 2685534533,
  2546830993, 2406246478, 2263713961, 2119159919, 1972503663, 1823656767, 1672520671, 1518989813, 1362933099, 1204209565,
  1042657107, 878086141, 710274145, 538949459, 363780304, 184346215, 0]

private def eVec130 : List Nat :=
[0, 14049575, 28007963, 41874660, 55649172, 69331021, 82919738, 96414871, 109815978, 123122629,
  136334408, 149450909, 162471740, 175396518, 188224873, 200956448, 213590895, 226127877, 238567069, 250908156,
  263150835, 275294811, 287339803, 299285536, 311131747, 322878185, 334524605, 346070774, 357516468, 368861472,
  380105581, 391248598, 402290337, 413230618, 424069272, 434806138, 445441063, 455973904, 466404523, 476732793,
  486958595, 497081815, 507102351, 517020106, 526834990, 536546923, 546155830, 555661643, 565064305, 574363761,
  583559965, 592652880, 601642472, 610528715, 619311591, 627991087, 636567196, 645039918, 653409259, 661675230,
  669837851, 677897143, 685853137, 693705867, 701455375, 709101706, 716644913, 724085051, 731422183, 738656376,
  745787702, 752816239, 759742069, 766565279, 773285960, 779904209, 786420127, 792833818, 799145395, 805354969,
  811462660, 817468592, 823372889, 829175684, 834877112, 840477311, 845976424, 851374598, 856671983, 861868733,
  866965005, 871960960, 876856764, 881652583, 886348590, 890944958, 895441866, 899839494, 904138027, 908337651,
  912438557, 916440938, 920344989, 924150909, 927858900, 931469166, 934981913, 938397351, 941715693, 944937151,
  948061944, 951090290, 954022412, 956858533, 959598879, 962243679, 964793163, 967247564, 969607117, 971872551,
  974044590, 976123953, 978111352, 980007496, 981813085, 983528816, 985155382, 986693467, 988143752, 989506913,
  990783620, 991974537, 993080325, 994101639, 995039128, 995893437, 996665207, 997355071, 997963660, 998491600,
  998939510, 999308006, 999597699, 999809196, 999943097, 1000000000, 999980497, 999885175, 999714619, 999469406,
  999150110, 998757303, 998291549, 997753409, 997143440, 996462195, 995710223, 994888066, 993996265, 993035355,
  992005869, 990908334, 989743273, 988511205, 987212647, 985848109, 984418099, 982923121, 981363675, 979740256,
  978053356, 976303464, 974491065, 972616638, 970680662, 968683610, 966625951, 964508152, 962330676, 960093980,
  957798522, 955444753, 953033122, 950564073, 948038048, 945455486, 942816822, 940122486, 937372908, 934568512,
  931709720, 928796951, 925830619, 922811136, 919738912, 916614352, 913437859, 910209832, 906930668, 903600759,
  900220497, 896790269, 893310458, 889781447, 886203614, 882577334, 878902981, 875180923, 871411528, 867595160,
  863732181, 859822948, 855867818, 851867144, 847821275, 843730561, 839595345, 835415970, 831192776, 826926099,
  822616275, 818263635, 813868508, 809431222, 804952100, 800431465, 795869636, 791266929, 786623659, 781940138,
  777216676, 772453580, 767651155, 762809703, 757929525, 753010918, 748054178, 743059599, 738027471, 732958084,
  727851723, 722708674, 717529218, 712313636, 707062206, 701775202, 696452900, 691095570, 685738240, 680380910,
  675023580, 669666250, 664308920, 658951590, 653594260, 648236930, 642879600, 637522270, 632164940, 626807610,
  621450280, 616092950, 610735620, 605378290, 600020960, 594663630, 589306300, 583948970, 578591640, 573234310,
  567876980, 562519650, 557162320, 551804990, 546447660, 541090330, 535733000, 530375670, 525018340, 519661010,
  514303680, 508946350, 503589020, 498231690, 492874360, 487517030, 482159700, 476802370, 471445040, 466087710,
  460730380, 455373050, 450015720, 444658390, 439301060, 433943730, 428586400, 423229070, 417871740, 412514410,
  407157080, 401799750, 396442420, 391085090, 385727760, 380370430, 375013100, 369655770, 364298440, 358941110,
  353583780, 348226450, 342869120, 337511790, 332154460, 326797130, 321439800, 316082470, 310725140, 305367810,
  300010480, 294653150, 289295820, 283938490, 278581160, 273223830, 267866500, 262509170, 257151840, 251794510,
  246437180, 241079850, 235722520, 230365190, 225007860, 219650530, 214293200, 208935870, 203578540, 198221210,
  192863880, 187506550, 182149220, 176791890, 171434560, 166077230, 160719900, 155362570, 150005240, 144647910,
  139290580, 133933250, 128575920, 123218590, 117861260, 112503930, 107146600, 101789270, 96431940, 91074610,
  85717280, 80359950, 75002620, 69645290, 64287960, 58930630, 53573300, 48215970, 42858640, 37501310,
  32143980, 26786650, 21429320, 16071990, 10714660, 5357330, 0]

private def u130 : List Nat :=
[0, 136423106, 272123719, 407101818, 541357393, 674890446, 807700990, 939789051, 1071154664, 1201797877,
  1331718746, 1460917337, 1589393726, 1717147999, 1844180249, 1970490578, 2096079096, 2220945920, 2345091175, 2468514994,
  2591217513, 2713198878, 2834459240, 2954998754, 3074817581, 3193915887, 3312293842, 3429951621, 3546889401, 3663107364,
  3778605699, 3893384609, 4007444296, 4120784966, 4233406824, 4345310076, 4456494928, 4566961587, 4676710257, 4785741148,
  4894054468, 5001650423, 5108529217, 5214691049, 5320136118, 5424864619, 5528876743, 5632172677, 5734752604, 5836616702,
  5937765145, 6038198101, 6137915732, 6236918194, 6335205637, 6432778207, 6529636044, 6625779278, 6721208032, 6815922419,
  6909922543, 7003208500, 7095780374, 7187638240, 7278782161, 7369212188, 7458928361, 7547930708, 7636219244, 7723793968,
  7810654869, 7896801923, 7982235084, 8066954296, 8150959485, 8234250558, 8316827408, 8398689906, 8479837908, 8560271247,
  8639989737, 8718993171, 8797281320, 8874853933, 8951710734, 9027851423, 9103275674, 9177983135, 9251973427, 9325246141,
  9397800839, 9469637054, 9540754285, 9611151999, 9680829626, 9749786559, 9818022155, 9885535728, 9952326552, 10018393856,
  10083736822, 10148354585, 10212246228, 10275410780, 10337847213, 10399554438, 10460531300, 10520776578, 10580288975, 10639067117,
  10697109545, 10754414707, 10810980952, 10866806520, 10921889528, 10976227960, 11029819646, 11082662242, 11134753194, 11186094624,
  11236688700, 11286537470, 11335642821, 11384006685, 11431630958, 11478518219, 11524669686, 11570087186, 11614772508, 11658727404,
  11701953589, 11744452741, 11786226499, 11827276466, 11867604162, 11907211114, 11946098813, 11984268712, 12021722225, 12058460728,
  12094485513, 12129797881, 12164399094, 12198290377, 12231472915, 12263947804, 12295716153, 12326779032, 12357137470, 12386792457,
  12415744944, 12443995841, 12471546019, 12498396254, 12524547336, 12550000014, 12574754995, 12598812945, 12622174488, 12644840881,
  12666813897, 12688093900, 12708681326, 12728576452, 12747779509, 12766290803, 12784110475, 12801238621, 12817676020, 12833422668,
  12848478513, 12862843455, 12876517346, 12889499988, 12901791133, 12913390615, 12924298083, 12934513133, 12944035309, 12952864240,
  12960999359, 12968440044, 12975185761, 12981235772, 12986589722, 12991246901, 12995206385, 12998467188, 13001028262, 13002888491,
  13004046856, 13004502106, 13004252922, 13003297913, 13001635616, 12999264665, 12996183443, 12992390256, 12987883327, 12982661062,
  12976721653, 12970062804, 12962682549, 12954578733, 12945748932, 12936190939, 12925902103, 12914880064, 12903121908, 12890624908,
  12877386136, 12863402525, 12848670911, 12833187966, 12816950193, 12799953976, 12782195544, 12763670968, 12744376167, 12724306841,
  12703458694, 12681827036, 12659406969, 12636193374, 12612180898, 12587363933, 12561736609, 12535292767, 12508025946, 12479929354,
  12450995933, 12421218126, 12390587960, 12359097007, 12326736338, 12293496472, 12259367320, 12224338116, 12188397360, 12151532636,
  12113730536, 12074976510, 12035254662, 11994547505, 11952835598, 11910097096, 11866307090, 11821435882, 11776089026, 11730274444,
  11683978757, 11637182980, 11589895056, 11542112103, 11493924817, 11445158897, 11395894629, 11346129002, 11295858963, 11245081416,
  11193793224, 11141991204, 11089672130, 11036826828, 10983457885, 10929561932, 10875135553, 10820175280, 10764677593, 10708632731,
  10652043266, 10594905516, 10537215756, 10478970178, 10420158460, 10360783161, 10300840317, 10240325872, 10179235718, 10117565680,
  10055311515, 9992468906, 9929026539, 9864986887, 9800345413, 9735097497, 9669238439, 9602763458, 9535755460, 9468282823,
  9400164208, 9331409229, 9261997605, 9191923837, 9121197712, 9049798142, 8977719334, 8905050404, 8831690159, 8757632420,
  8682870910, 8607399191, 8531210708, 8454298783, 8376673714, 8298311339, 8219204536, 8139345989, 8058746252, 7977379646,
  7895238381, 7812333165, 7728637060, 7644199258, 7558972901, 7472929734, 7386060751, 7298356674, 7209808007, 7120425860,
  7030179322, 6939058111, 6847051687, 6754149169, 6660361869, 6565655772, 6470019023, 6373439433, 6275938744, 6177487806,
  6078021235, 5977579581, 5876136371, 5773654490, 5670159797, 5565592132, 5459986919, 5353269763, 5245461864, 5136534431,
  5026466642, 4915242586, 4802837990, 4689227377, 4574391849, 4458307772, 4340950647, 4222296749, 4102313767, 3980997665,
  3858293112, 3734168279, 3608589607, 3481521363, 3352925352, 3222761795, 3090987136, 2957555950, 2822418898, 2685534534,
  2546830994, 2406246479, 2263713962, 2119159920, 1972503664, 1823656768, 1672520672, 1518989814, 1362933100, 1204209566,
  1042657108, 878086142, 710274146, 538949460, 363780305, 184346216, 0]

private def c172_m0 : List Nat :=
[0, 113444299, 226296623, 338556592, 450223807, 561297849, 671778279, 781664639, 890956449, 999653206,
  1107754384, 1215259434, 1322167780, 1428478821, 1534191928, 1639306444, 1743821681, 1847736922, 1951051415, 2053764375,
  2155874979, 2257382367, 2358285637, 2458583844, 2558275997, 2657361056, 2755837928, 2853705462, 2950962447, 3047607603,
  3143639576, 3239056930, 3333858135, 3428041554, 3521605423, 3614551109, 3706879962, 3798593313, 3889692476, 3980179105,
  4070055003, 4159321413, 4247979560, 4336030628, 4423475807, 4510316270, 4596553171, 4682187648, 4767220794, 4851653711,
  4935487483, 5018723176, 5101361839, 5183404475, 5264852044, 5345705541, 5425965997, 5505634316, 5584711359, 5663198076,
  5741095373, 5818404165, 5895125487, 5971260161, 6046808962, 6121772675, 6196152125, 6269948059, 6343161207, 6415792281,
  6487841972, 6559310955, 6630199915, 6700509517, 6770240379, 6839393098, 6907968284, 6975966528, 7043388462, 7110234638,
  7176505495, 7242201513, 7307323155, 7371871407, 7435846237, 7499248079, 7562077347, 7624334436, 7686019720, 7747133551,
  7807676263, 7867648168, 7927049523, 7985880599, 8044141645, 8101832889, 8158954537, 8215506774, 8271489727, 8326903538,
  8381748325, 8436024184, 8489731190, 8542869356, 8595438710, 8647439257, 8698870978, 8749733831, 8800027749, 8849752641,
  8898908392, 8947494821, 8995511762, 9042959025, 9089836394, 9136143626, 9181880452, 9227047087, 9271644141, 9315671168,
  9359127779, 9402013469, 9444327706, 9486070016, 9527239805, 9567836450, 9607859849, 9647309313, 9686184120, 9724483516,
  9762206715, 9799352895, 9835921202, 9871910846, 9907320901, 9942150406, 9976398361, 10010063835, 10043145752, 10075642997,
  10107554524, 10138879136, 10169615930, 10199763735, 10229321222, 10258287017, 10286659702, 10314437810, 10341619948, 10368204551,
  10394190003, 10419574636, 10444356729, 10468534637, 10492106525, 10515070501, 10537424613, 10559167047, 10580295828, 10600808615,
  10620703314, 10639977690, 10658629305, 10676655886, 10694054822, 10710823724, 10726959784, 10742460334, 10757322552, 10771543514,
  10785120218, 10798049539, 10810328222, 10821952920, 10832920169, 10843226382, 10852867854, 10861840714, 10870141090, 10877764810,
  10884707541, 10890964780, 10896531841, 10901403844, 10905575705, 10909042115, 10911797533, 10913836161, 10915151995, 10915738645,
  10915589399, 10914697193, 10913054576, 10910653669, 10907486124, 10903543066, 10898815056, 10893291944, 10886962818, 10879815880,
  10871838294, 10863015996, 10853333413, 10842773111, 10831315272, 10818936055, 10806172474, 10793022823, 10779485371, 10765558378,
  10751301683, 10736742532, 10721786504, 10706431796, 10690672319, 10674510498, 10657944474, 10640972367, 10623592276, 10605797894,
  10587591672, 10568971649, 10549935844, 10530482255, 10510604336, 10490295458, 10469562663, 10448413078, 10426826092, 10404794846,
  10382335887, 10359442324, 10336116696, 10312380692, 10288198537, 10263563087, 10238476834, 10212947205, 10186961995, 10160518774,
  10133615074, 10106248417, 10078416283, 10050121227, 10021360699, 9992126946, 9962417312, 9932234385, 9901575476, 9870448506,
  9838840093, 9806731249, 9774129914, 9741033203, 9707531810, 9673451431, 9638872349, 9603791549, 9568205976, 9532112531,
  9495508073, 9458389417, 9420753334, 9382590645, 9343903935, 9304689832, 9264944915, 9224665714, 9183848705, 9142484122,
  9100574535, 9058116258, 9015105562, 8971538634, 8927405149, 8882707662, 8837442204, 8791604715, 8745191083, 8698197129,
  8650618604, 8602451188, 8553683562, 8504318194, 8454350541, 8403775979, 8352589803, 8300787226, 8248451149, 8195649945,
  8142202270, 8088117730, 8033376040, 7977971694, 7921914474, 7865183284, 7807772325, 7749770707, 7691077231, 7631685709,
  7571589858, 7510783233, 7449259271, 7387011287, 7324049570, 7260349950, 7195905296, 7130708284, 7064769460, 6998063135,
  6930581509, 6862335281, 6793297503, 6723517357, 6652947974, 6581561087, 6509347679, 6436298462, 6362403926, 6287675169,
  6212081267, 6135611925, 6058256588, 5980004362, 5900866543, 5820809101, 5739820164, 5657887526, 5575032912, 5491227153,
  5406404848, 5320606525, 5233805691, 5145965209, 5057110916, 4967182628, 4876215744, 4784135842, 4690964096, 4596671685,
  4501237756, 4404646366, 4306873208, 4207892769, 4107686113, 4006229565, 3903498583, 3799469395, 3694109641, 3587415232,
  3479330781, 3369824397, 3258862456, 3146409152, 3032426213, 2916873773, 2799708185, 2680883921, 2560351530, 2438069439,
  2313965644, 2187978189, 2060039866, 1930076949, 1798008512, 1663745854, 1527190088, 1388235264, 1246749809, 1102592161,
  955599451, 805581069, 652313063, 495521623, 334871389, 169934733, 0]

private def c172_out : List Nat :=
[0, 113444292, 226296610, 338556573, 450223781, 561297816, 671778240, 781664594, 890956398, 999653149,
  1107754321, 1215259365, 1322167705, 1428478740, 1534191841, 1639306351, 1743821582, 1847736817, 1951051304, 2053764258,
  2155874856, 2257382238, 2358285502, 2458583703, 2558275850, 2657360904, 2755837770, 2853705299, 2950962279, 3047607430,
  3143639398, 3239056747, 3333857947, 3428041362, 3521605226, 3614550908, 3706879756, 3798593103, 3889692262, 3980178887,
  4070054780, 4159321185, 4247979328, 4336030392, 4423475567, 4510316026, 4596552923, 4682187396, 4767220538, 4851653452,
  4935487221, 5018722911, 5101361570, 5183404202, 5264851767, 5345705261, 5425965713, 5505634029, 5584711069, 5663197783,
  5741095077, 5818403865, 5895125184, 5971259855, 6046808653, 6121772363, 6196151810, 6269947741, 6343160887, 6415791958,
  6487841647, 6559310627, 6630199584, 6700509183, 6770240042, 6839392759, 6907967943, 6975966184, 7043388116, 7110234290,
  7176505144, 7242201160, 7307322800, 7371871050, 7435845878, 7499247718, 7562076984, 7624334071, 7686019353, 7747133183,
  7807675894, 7867647798, 7927049152, 7985880226, 8044141270, 8101832512, 8158954159, 8215506395, 8271489347, 8326903156,
  8381747941, 8436023799, 8489730804, 8542868969, 8595438322, 8647438868, 8698870588, 8749733440, 8800027357, 8849752248,
  8898907998, 8947494426, 8995511366, 9042958629, 9089835997, 9136143228, 9181880054, 9227046688, 9271643742, 9315670768,
  9359127378, 9402013068, 9444327304, 9486069613, 9527239402, 9567836047, 9607859446, 9647308910, 9686183717, 9724483113,
  9762206311, 9799352491, 9835920798, 9871910442, 9907320497, 9942150002, 9976397957, 10010063431, 10043145348, 10075642593,
  10107554120, 10138878733, 10169615527, 10199763332, 10229320819, 10258286615, 10286659300, 10314437408, 10341619546, 10368204149,
  10394189601, 10419574235, 10444356329, 10468534237, 10492106126, 10515070103, 10537424216, 10559166650, 10580295432, 10600808219,
  10620702918, 10639977295, 10658628911, 10676655492, 10694054429, 10710823332, 10726959393, 10742459944, 10757322163, 10771543126,
  10785119831, 10798049153, 10810327837, 10821952536, 10832919786, 10843226000, 10852867473, 10861840334, 10870140711, 10877764432,
  10884707164, 10890964404, 10896531466, 10901403470, 10905575332, 10909041744, 10911797164, 10913835794, 10915151629, 10915738280,
  10915589035, 10914696831, 10913054215, 10910653310, 10907485767, 10903542711, 10898814703, 10893291593, 10886962468, 10879815532,
  10871837948, 10863015652, 10853333070, 10842772770, 10831314933, 10818935718, 10806172139, 10793022490, 10779485040, 10765558049,
  10751301356, 10736742207, 10721786181, 10706431474, 10690671999, 10674510180, 10657944158, 10640972053, 10623591964, 10605797584,
  10587591364, 10568971343, 10549935540, 10530481953, 10510604036, 10490295160, 10469562367, 10448412784, 10426825800, 10404794556,
  10382335599, 10359442038, 10336116412, 10312380410, 10288198257, 10263562809, 10238476558, 10212946931, 10186961723, 10160518504,
  10133614806, 10106248151, 10078416019, 10050120965, 10021360439, 9992126688, 9962417056, 9932234131, 9901575224, 9870448256,
  9838839844, 9806731002, 9774129668, 9741032959, 9707531568, 9673451191, 9638872111, 9603791313, 9568205742, 9532112299,
  9495507843, 9458389189, 9420753108, 9382590421, 9343903713, 9304689612, 9264944697, 9224665498, 9183848491, 9142483910,
  9100574325, 9058116050, 9015105356, 8971538430, 8927404947, 8882707462, 8837442006, 8791604519, 8745190889, 8698196937,
  8650618414, 8602451000, 8553683376, 8504318010, 8454350359, 8403775799, 8352589625, 8300787050, 8248450975, 8195649773,
  8142202100, 8088117562, 8033375874, 7977971530, 7921914312, 7865183124, 7807772167, 7749770551, 7691077077, 7631685557,
  7571589708, 7510783085, 7449259125, 7387011143, 7324049428, 7260349810, 7195905158, 7130708148, 7064769326, 6998063003,
  6930581379, 6862335153, 6793297377, 6723517233, 6652947852, 6581560967, 6509347561, 6436298345, 6362403811, 6287675056,
  6212081156, 6135611816, 6058256481, 5980004257, 5900866439, 5820808999, 5739820064, 5657887428, 5575032816, 5491227059,
  5406404756, 5320606435, 5233805603, 5145965123, 5057110832, 4967182546, 4876215664, 4784135764, 4690964020, 4596671611,
  4501237684, 4404646296, 4306873140, 4207892703, 4107686049, 4006229503, 3903498523, 3799469337, 3694109585, 3587415178,
  3479330729, 3369824347, 3258862408, 3146409106, 3032426169, 2916873731, 2799708145, 2680883883, 2560351494, 2438069405,
  2313965612, 2187978159, 2060039838, 1930076923, 1798008488, 1663745832, 1527190068, 1388235246, 1246749793, 1102592147,
  955599439, 805581059, 652313055, 495521617, 334871385, 169934731, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 376 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 246 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 69981339 70523830 1000000 tailC_130_1024 246 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 142395892171 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    142395892171 * 542491 ^ 40 ≤ 4 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 4 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 376, (runPrimalTours 376 130 1024 40 (gsInitList180 376)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 376) (b := 130) (epsP := 1024) (s_sub_b := 246) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 69981339) (bp := 70523830) (p := 542491) (q := 1000000)
    (D := 1000000000) (A := 142395892171) (B := 4) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 376 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 204) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 376 172 44000 1 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 204) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 376 172 44000 15 u130 = c172_out := by
  have ha0 : runPrimalTours 376 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 376 172 44000 15 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 376 172 44000 t u130) (show (15 : Nat) = 14 + 1 from rfl)).trans
      ((runPrimalTours_add 376 172 44000 14 1 u130).trans
        ((congrArg (runPrimalTours 376 172 44000 1) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 376 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 376 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 113444289 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 376 W14_D_FIN W14_EPS_172 (runCone 376 w14OuterCone c172_out) = 113444289 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 113444289 D24 (29397495 * 29397495) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 376 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 376 376 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 376 376 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 376, (gsSchedUQ24_180 376 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 376 w14OuterStages = (runPrimalTours 376 172 W14_EPS_172 15 (runPrimalTours 376 130 W14_EPS_PRE 40 (gsInitList180 376))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 376 w14OuterStages = (runPrimalTours 376 172 44000 15 (runPrimalTours 376 130 1024 40 (gsInitList180 376))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 15 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 376 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 376) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 376) (le_refl 376)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 376) (le_refl 376)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 113444289 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 376 W14_D_FIN W14_EPS_172
            (runCone 376 w14OuterCone (gsSchedUQ24_180 376 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 376 W14_D_FIN W14_EPS_172 (runCone 376 w14OuterCone c172_out) := hmono_n
      _ = 113444289 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((113444289 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((29397495 * 29397495 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
