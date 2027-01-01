import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 348` Hermite Multiplier (`gamma = 22941946 / 1000000 = 22.941946`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x13` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `105124925` (`gamma_exact = 22.941945 <= 22.941946`).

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
def W14_GAMMA_NUM : Nat := 22941946
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 13 W14_EPS_172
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
[0, 876483136, 1747914496, 2614294080, 3475621888, 4331897920, 5183122176, 6029294656, 6870415360, 7706484288,
  8537501440, 9363466816, 10184380416, 11000242240, 11811052288, 12616810560, 13417517056, 14213171776, 15003774720, 15789325888,
  16569825280, 17345272896, 18115668736, 18881012800, 19641305088, 20396545600, 21146734336, 21891871296, 22631956480, 23366989888,
  24096971520, 24821901376, 25541779456, 26256605760, 26966380288, 27671103040, 28370774016, 29065393216, 29754960640, 30439476288,
  31118940160, 31793352256, 32462712576, 33127021120, 33786277888, 34440482880, 35089636096, 35733737536, 36372787200, 37006785088,
  37635731200, 38259625536, 38878468096, 39492258880, 40100997888, 40704685120, 41303320576, 41896904256, 42485436160, 43068916288,
  43647344640, 44220721216, 44789046016, 45352319040, 45910540288, 46463709760, 47011827456, 47554893376, 48092907520, 48625869888,
  49153780480, 49676639296, 50194446336, 50707201600, 51214905088, 51717556800, 52215156736, 52707704896, 53195201280, 53677645888,
  54155038720, 54627379776, 55094669056, 55556906560, 56014092288, 56466226240, 56913308416, 57355338816, 57792317440, 58224244288,
  58651119360, 59072942656, 59489714176, 59901433920, 60308101888, 60709718080, 61106282496, 61497795136, 61884256000, 62265665088,
  62642022400, 63013327936, 63379581696, 63740783680, 64096933888, 64448032320, 64794078976, 65135073856, 65471016960, 65801908288,
  66127747840, 66448535616, 66764271616, 67074955840, 67380588288, 67681168960, 67976697856, 68267174976, 68552600320, 68832973888,
  69108295680, 69378565696, 69643783936, 69903950400, 70159065088, 70409128000, 70654139136, 70894098496, 71129006080, 71358861888,
  71583665920, 71803418176, 72018118656, 72227767360, 72432364288, 72631909440, 72826402816, 73015844416, 73200234240, 73379572288,
  73553858560, 73723093056, 73887275776, 74046406720, 74200485888, 74349513280, 74493488896, 74632412736, 74766284800, 74895105088,
  75018873600, 75137590336, 75251255296, 75359868480, 75463429888, 75561939520, 75655397376, 75743803456, 75827157760, 75905460288,
  75978711040, 76046910016, 76110057216, 76168152640, 76221196288, 76269188160, 76312128256, 76350016576, 76382853120, 76410637888,
  76433370880, 76451052096, 76463681536, 76471259200, 76473785088, 76471259200, 76463681536, 76451052096, 76433370880, 76410637888,
  76382853120, 76350016576, 76312128256, 76269188160, 76221196288, 76168152640, 76110057216, 76046910016, 75978711040, 75905460288,
  75827157760, 75743803456, 75655397376, 75561939520, 75463429888, 75359868480, 75251255296, 75137590336, 75018873600, 74895105088,
  74766284800, 74632412736, 74493488896, 74349513280, 74200485888, 74046406720, 73887275776, 73723093056, 73553858560, 73379572288,
  73200234240, 73015844416, 72826402816, 72631909440, 72432364288, 72227767360, 72018118656, 71803418176, 71583665920, 71358861888,
  71129006080, 70894098496, 70654139136, 70409128000, 70159065088, 69903950400, 69643783936, 69378565696, 69108295680, 68832973888,
  68552600320, 68267174976, 67976697856, 67681168960, 67380588288, 67074955840, 66764271616, 66448535616, 66127747840, 65801908288,
  65471016960, 65135073856, 64794078976, 64448032320, 64096933888, 63740783680, 63379581696, 63013327936, 62642022400, 62265665088,
  61884256000, 61497795136, 61106282496, 60709718080, 60308101888, 59901433920, 59489714176, 59072942656, 58651119360, 58224244288,
  57792317440, 57355338816, 56913308416, 56466226240, 56014092288, 55556906560, 55094669056, 54627379776, 54155038720, 53677645888,
  53195201280, 52707704896, 52215156736, 51717556800, 51214905088, 50707201600, 50194446336, 49676639296, 49153780480, 48625869888,
  48092907520, 47554893376, 47011827456, 46463709760, 45910540288, 45352319040, 44789046016, 44220721216, 43647344640, 43068916288,
  42485436160, 41896904256, 41303320576, 40704685120, 40100997888, 39492258880, 38878468096, 38259625536, 37635731200, 37006785088,
  36372787200, 35733737536, 35089636096, 34440482880, 33786277888, 33127021120, 32462712576, 31793352256, 31118940160, 30439476288,
  29754960640, 29065393216, 28370774016, 27671103040, 26966380288, 26256605760, 25541779456, 24821901376, 24096971520, 23366989888,
  22631956480, 21891871296, 21146734336, 20396545600, 19641305088, 18881012800, 18115668736, 17345272896, 16569825280, 15789325888,
  15003774720, 14213171776, 13417517056, 12616810560, 11811052288, 11000242240, 10184380416, 9363466816, 8537501440, 7706484288,
  6870415360, 6029294656, 5183122176, 4331897920, 3475621888, 2614294080, 1747914496, 876483136, 0]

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
[0, 126410174, 252100720, 377071841, 501323739, 624856620, 747670689, 869766152, 991143215, 1111802085,
  1231742966, 1350966068, 1469471599, 1587259765, 1704330769, 1820684812, 1936322092, 2051242804, 2165447139, 2278935284,
  2391707422, 2503763731, 2615104385, 2725729552, 2835639394, 2944834067, 3053313721, 3161078502, 3268128550, 3374463995,
  3480084960, 3584991558, 3689183893, 3792662061, 3895426146, 3997476223, 4098812355, 4199434593, 4299342977, 4398537535,
  4497018281, 4594785216, 4691838328, 4788177592, 4883802964, 4978714387, 5072911786, 5166395070, 5259164131, 5351218840,
  5442559053, 5533184603, 5623095304, 5712290949, 5800771309, 5888536133, 5975585145, 6061918045, 6147534507, 6232434179,
  6316616681, 6400081606, 6482828515, 6564856941, 6646166383, 6726756307, 6806626144, 6885775288, 6964203095, 7041908879,
  7118891914, 7195151429, 7270686606, 7345496580, 7419580434, 7492937197, 7565565841, 7637465277, 7708634350, 7779071839,
  7848776447, 7917746800, 7985981439, 8053478812, 8120237268, 8186255046, 8251530265, 8316060908, 8379844805, 8442879612,
  8505162775, 8566696416, 8627482703, 8687523684, 8746821246, 8805377321, 8863193805, 8920273277, 8976616955, 9032226666,
  9087104199, 9141251306, 9194669702, 9247361065, 9299327034, 9350569212, 9401089119, 9450888282, 9499968192, 9548330301,
  9595976025, 9642906739, 9689123735, 9734628314, 9779421738, 9823505231, 9866879979, 9909547079, 9951507639, 9992762729,
  10033313378, 10073160576, 10112305274, 10150748382, 10188490771, 10225533217, 10261876510, 10297521399, 10332468591, 10366718752,
  10400272506, 10433131110, 10465296336, 10496768550, 10527548187, 10557635524, 10587030792, 10615734297, 10643746180, 10671066537,
  10697696147, 10723635006, 10748883062, 10773440215, 10797306317, 10820481170, 10842964526, 10864756219, 10885855898, 10906263159,
  10925977546, 10944998688, 10963326018, 10980958914, 10997896842, 11014139063, 11029685224, 11044534614, 11058686309, 11072139323,
  11084892607, 11096945047, 11108295623, 11118943084, 11128886111, 11138123313, 11146653226, 11154474486, 11161585475, 11167984499,
  11173669781, 11178639726, 11182892528, 11186425890, 11189237846, 11191326241, 11192688651, 11193322869, 11193226244, 11192396416,
  11190830471, 11188525682, 11185479121, 11181687721, 11177148318, 11171857584, 11165812022, 11159008015, 11151441794, 11143109429,
  11134006839, 11124129724, 11113473788, 11102034341, 11089806485, 11076785101, 11062964835, 11048340081, 11032904968, 11016653337,
  10999578727, 10981674346, 10962933136, 10943347540, 10922909585, 10901610843, 10879442385, 10856394730, 10832457790, 10807620796,
  10781872251, 10755199737, 10727589848, 10699028033, 10669498396, 10638983450, 10607463753, 10574917462, 10541319667, 10506640670,
  10471486025, 10435863654, 10399760178, 10363156612, 10326060899, 10288470157, 10250475082, 10211901373, 10172829316, 10133255900,
  10093178072, 10052592736, 10011496754, 9969886945, 9927760082, 9885106991, 9841930259, 9798226517, 9753992349, 9709224287,
  9663918811, 9618066160, 9571668906, 9524723367, 9477225818, 9429172451, 9380552944, 9331369856, 9281619223, 9231296989,
  9180399046, 9128921219, 9076859265, 9024208867, 8970958711, 8917111271, 8862662008, 8807606303, 8751939456, 8695656686,
  8638840899, 8581560473, 8523634069, 8465071300, 8405851887, 8345970330, 8285436416, 8224229057, 8162342459, 8099865740,
  8036697706, 7972832178, 7908262878, 7842983370, 7776987098, 7710267384, 7642834526, 7574664362, 7505749770, 7436083434,
  7365675908, 7294501513, 7222552459, 7149839453, 7076335558, 7002089967, 6927055821, 6851204865, 6774528093, 6697016227,
  6618659771, 6539469835, 6459415508, 6378486508, 6296672295, 6213961988, 6130366899, 6045853013, 5960408475, 5874021096,
  5786712618, 5698453891, 5609179532, 5518930089, 5427679090, 5335389420, 5242086938, 5147711484, 5052298482, 4955773536,
  4858157848, 4759422626, 4659547048, 4558515203, 4456302818, 4352884416, 4248241099, 4142349233, 4035184319, 3926722631,
  3816931860, 3705807968, 3593295625, 3479363003, 3363976542, 3247100509, 3128696709, 3008725363, 2887142915, 2763903940,
  2638959099, 2512266946, 2383755617, 2253363313, 2121023007, 1986661176, 1850197131, 1711542446, 1570598561, 1427259914,
  1281395411, 1132864088, 981503841, 827125086, 669505301, 508372826, 343395882, 174154004, 0]

private def eVec130 : List Nat :=
[0, 15767208, 31415054, 46943041, 62350686, 77637524, 92803099, 107846974, 122768723, 137567934,
  152244210, 166797167, 181226432, 195531648, 209712469, 223768562, 237699607, 251505297, 265185334, 278739435,
  292167329, 305468754, 318643462, 331691215, 344611786, 357404960, 370070532, 382608308, 395018105, 407299750,
  419453079, 431477940, 443374191, 455141697, 466780337, 478289995, 489670568, 500921960, 512044085, 523036866,
  533900235, 544634132, 555238506, 565713314, 576058522, 586274104, 596360043, 606316327, 616142955, 625839932,
  635407272, 644844994, 654153126, 663331705, 672380772, 681300375, 690090573, 698751426, 707283006, 715685388,
  723958655, 732102896, 740118207, 748004688, 755762448, 763391600, 770892264, 778264565, 785508633, 792624605,
  799612623, 806472835, 813205393, 819810454, 826288182, 832638746, 838862317, 844959074, 850929199, 856772880,
  862490308, 868081680, 873547198, 878887065, 884101492, 889190693, 894154884, 898994290, 903709134, 908299648,
  912766064, 917109338, 921330417, 925430240, 929409740, 933269843, 937011468, 940635526, 944142920, 947534549,
  950811303, 953974065, 957023714, 959961117, 962787140, 965502639, 968108463, 970605457, 972994458, 975276297,
  977451797, 979521777, 981487049, 983348417, 985106682, 986762636, 988317067, 989770755, 991124475, 992378996,
  993535082, 994593489, 995554968, 996420267, 997190123, 997865272, 998446442, 998934356, 999329732, 999633280,
  999845708, 999967716, 1000000000, 999943250, 999798151, 999565383, 999245620, 998839531, 998347780, 997771026,
  997109923, 996365120, 995537261, 994626984, 993634924, 992561710, 991407966, 990174311, 988861360, 987469723,
  986000005, 984452808, 982828726, 981128352, 979352272, 977501068, 975575320, 973575598, 971502474, 969356512,
  967138271, 964848308, 962487175, 960055419, 957553583, 954982206, 952341823, 949632966, 946856160, 944011929,
  941100791, 938123261, 935079850, 931971063, 928797405, 925559374, 922257466, 918892171, 915463977, 911973369,
  908420826, 904806825, 901131838, 897396334, 893600780, 889745637, 885831363, 881858413, 877827239, 873738289,
  869592006, 865388833, 861129205, 856813559, 852442325, 848015929, 843534798, 838999351, 834410006, 829767179,
  825071280, 820322718, 815521897, 810669221, 805765087, 800809892, 795804028, 790747885, 785641851, 780486307,
  775281636, 770028216, 764726421, 759376623, 753979193, 748534495, 743042894, 737504750, 731920422, 726290265,
  720660108, 715029951, 709399794, 703769637, 698139480, 692509323, 686879166, 681249009, 675618852, 669988695,
  664358538, 658728381, 653098224, 647468067, 641837910, 636207753, 630577596, 624947439, 619317282, 613687125,
  608056968, 602426811, 596796654, 591166497, 585536340, 579906183, 574276026, 568645869, 563015712, 557385555,
  551755398, 546125241, 540495084, 534864927, 529234770, 523604613, 517974456, 512344299, 506714142, 501083985,
  495453828, 489823671, 484193514, 478563357, 472933200, 467303043, 461672886, 456042729, 450412572, 444782415,
  439152258, 433522101, 427891944, 422261787, 416631630, 411001473, 405371316, 399741159, 394111002, 388480845,
  382850688, 377220531, 371590374, 365960217, 360330060, 354699903, 349069746, 343439589, 337809432, 332179275,
  326549118, 320918961, 315288804, 309658647, 304028490, 298398333, 292768176, 287138019, 281507862, 275877705,
  270247548, 264617391, 258987234, 253357077, 247726920, 242096763, 236466606, 230836449, 225206292, 219576135,
  213945978, 208315821, 202685664, 197055507, 191425350, 185795193, 180165036, 174534879, 168904722, 163274565,
  157644408, 152014251, 146384094, 140753937, 135123780, 129493623, 123863466, 118233309, 112603152, 106972995,
  101342838, 95712681, 90082524, 84452367, 78822210, 73192053, 67561896, 61931738, 56301580, 50671422,
  45041264, 39411106, 33780948, 28150790, 22520632, 16890474, 11260316, 5630158, 0]

private def u130 : List Nat :=
[0, 126410175, 252100721, 377071842, 501323740, 624856621, 747670690, 869766153, 991143216, 1111802086,
  1231742967, 1350966069, 1469471600, 1587259766, 1704330770, 1820684813, 1936322093, 2051242805, 2165447140, 2278935285,
  2391707423, 2503763732, 2615104386, 2725729553, 2835639395, 2944834068, 3053313722, 3161078503, 3268128551, 3374463996,
  3480084961, 3584991559, 3689183894, 3792662062, 3895426147, 3997476224, 4098812356, 4199434594, 4299342978, 4398537536,
  4497018282, 4594785217, 4691838329, 4788177593, 4883802965, 4978714388, 5072911787, 5166395071, 5259164132, 5351218841,
  5442559054, 5533184604, 5623095305, 5712290950, 5800771310, 5888536134, 5975585146, 6061918046, 6147534508, 6232434180,
  6316616682, 6400081607, 6482828516, 6564856942, 6646166384, 6726756308, 6806626145, 6885775289, 6964203096, 7041908880,
  7118891915, 7195151430, 7270686607, 7345496581, 7419580435, 7492937198, 7565565842, 7637465278, 7708634351, 7779071840,
  7848776448, 7917746801, 7985981440, 8053478813, 8120237269, 8186255047, 8251530266, 8316060909, 8379844806, 8442879613,
  8505162776, 8566696417, 8627482704, 8687523685, 8746821247, 8805377322, 8863193806, 8920273278, 8976616956, 9032226667,
  9087104200, 9141251307, 9194669703, 9247361066, 9299327035, 9350569213, 9401089120, 9450888283, 9499968193, 9548330302,
  9595976026, 9642906740, 9689123736, 9734628315, 9779421739, 9823505232, 9866879980, 9909547080, 9951507640, 9992762730,
  10033313379, 10073160577, 10112305275, 10150748383, 10188490772, 10225533218, 10261876511, 10297521400, 10332468592, 10366718753,
  10400272507, 10433131111, 10465296337, 10496768551, 10527548188, 10557635525, 10587030793, 10615734298, 10643746181, 10671066538,
  10697696148, 10723635007, 10748883063, 10773440216, 10797306318, 10820481171, 10842964527, 10864756220, 10885855899, 10906263160,
  10925977547, 10944998689, 10963326019, 10980958915, 10997896843, 11014139064, 11029685225, 11044534615, 11058686310, 11072139324,
  11084892608, 11096945048, 11108295624, 11118943085, 11128886112, 11138123314, 11146653227, 11154474487, 11161585476, 11167984500,
  11173669782, 11178639727, 11182892529, 11186425891, 11189237847, 11191326242, 11192688652, 11193322870, 11193226245, 11192396417,
  11190830472, 11188525683, 11185479122, 11181687722, 11177148319, 11171857585, 11165812023, 11159008016, 11151441795, 11143109430,
  11134006840, 11124129725, 11113473789, 11102034342, 11089806486, 11076785102, 11062964836, 11048340082, 11032904969, 11016653338,
  10999578728, 10981674347, 10962933137, 10943347541, 10922909586, 10901610844, 10879442386, 10856394731, 10832457791, 10807620797,
  10781872252, 10755199738, 10727589849, 10699028034, 10669498397, 10638983451, 10607463754, 10574917463, 10541319668, 10506640671,
  10471486026, 10435863655, 10399760179, 10363156613, 10326060900, 10288470158, 10250475083, 10211901374, 10172829317, 10133255901,
  10093178073, 10052592737, 10011496755, 9969886946, 9927760083, 9885106992, 9841930260, 9798226518, 9753992350, 9709224288,
  9663918812, 9618066161, 9571668907, 9524723368, 9477225819, 9429172452, 9380552945, 9331369857, 9281619224, 9231296990,
  9180399047, 9128921220, 9076859266, 9024208868, 8970958712, 8917111272, 8862662009, 8807606304, 8751939457, 8695656687,
  8638840900, 8581560474, 8523634070, 8465071301, 8405851888, 8345970331, 8285436417, 8224229058, 8162342460, 8099865741,
  8036697707, 7972832179, 7908262879, 7842983371, 7776987099, 7710267385, 7642834527, 7574664363, 7505749771, 7436083435,
  7365675909, 7294501514, 7222552460, 7149839454, 7076335559, 7002089968, 6927055822, 6851204866, 6774528094, 6697016228,
  6618659772, 6539469836, 6459415509, 6378486509, 6296672296, 6213961989, 6130366900, 6045853014, 5960408476, 5874021097,
  5786712619, 5698453892, 5609179533, 5518930090, 5427679091, 5335389421, 5242086939, 5147711485, 5052298483, 4955773537,
  4858157849, 4759422627, 4659547049, 4558515204, 4456302819, 4352884417, 4248241100, 4142349234, 4035184320, 3926722632,
  3816931861, 3705807969, 3593295626, 3479363004, 3363976543, 3247100510, 3128696710, 3008725364, 2887142916, 2763903941,
  2638959100, 2512266947, 2383755618, 2253363314, 2121023008, 1986661177, 1850197132, 1711542447, 1570598562, 1427259915,
  1281395412, 1132864089, 981503842, 827125087, 669505302, 508372827, 343395883, 174154005, 0]

private def c172_out : List Nat :=
[0, 105124928, 209636673, 313533798, 416814774, 519477965, 621521606, 722947064, 823755689, 923948812,
  1023527747, 1122494148, 1220849818, 1318596000, 1415733919, 1512264759, 1608189710, 1703509945, 1798226619, 1892340868,
  1985853787, 2078766477, 2171080022, 2262795488, 2353913923, 2444436332, 2534363674, 2623696944, 2712437173, 2800585266,
  2888142082, 2975108572, 3061485642, 3147274207, 3232475302, 3317089749, 3401118323, 3484561810, 3567421033, 3649696741,
  3731389663, 3812500510, 3893029975, 3972978732, 4052347465, 4131136841, 4209347477, 4286979970, 4364034930, 4440512948,
  4516414657, 4591740608, 4666491239, 4740667032, 4814268448, 4887296475, 4959751079, 5031632695, 5102941738, 5173678602,
  5243843660, 5313437266, 5382459753, 5450911433, 5518792563, 5586103414, 5652844235, 5719015254, 5784616677, 5849648689,
  5914111417, 5978005003, 6041329565, 6104085200, 6166271981, 6227889922, 6288939051, 6349419373, 6409330870, 6468673498,
  6527447191, 6585651859, 6643287385, 6700353589, 6756850306, 6812777345, 6868134490, 6922921498, 6977138100, 7030784511,
  7083861341, 7136368144, 7188304531, 7239669997, 7290464010, 7340686096, 7390335661, 7439412083, 7487915259, 7535844499,
  7583199083, 7629978256, 7676181231, 7721807188, 7766855272, 7811324693, 7855214525, 7898523806, 7941251538, 7983396788,
  8024958482, 8065935504, 8106326808, 8146131197, 8185347768, 8223975350, 8262012614, 8299458186, 8336310648, 8372568533,
  8408230448, 8443294828, 8477760057, 8511624467, 8544886337, 8577544022, 8609595687, 8641039441, 8671873331, 8702095542,
  8731704101, 8760696665, 8789071141, 8816825294, 8843956686, 8870463044, 8896341758, 8921590438, 8946206276, 8970186603,
  8993528599, 9016229338, 9038285820, 9059694919, 9080453379, 9100557855, 9120004882, 9138790873, 9156912123, 9174364761,
  9191144915, 9207248413, 9222670922, 9237407939, 9251454778, 9264806559, 9277458198, 9289404387, 9300639583, 9311157990,
  9320953602, 9330020030, 9338350562, 9345938134, 9352775295, 9358854166, 9364166399, 9368703119, 9372454887, 9375411554,
  9377562206, 9378895047, 9379397240, 9379054721, 9377851916, 9375771392, 9372793331, 9368893893, 9364610090, 9359940218,
  9354882545, 9349435331, 9343658415, 9337579043, 9331102793, 9324227863, 9316948165, 9309266123, 9301179878, 9292687549,
  9283787237, 9274472633, 9264746189, 9254605945, 9244049918, 9233076107, 9221677967, 9209848868, 9197595852, 9184926046,
  9171818839, 9158267372, 9144288192, 9129874408, 9115028558, 9099772333, 9084069957, 9067914286, 9051307812, 9034257962,
  9016752531, 8998789089, 8980365168, 8961478290, 8942125935, 8922310657, 8902029908, 8881275934, 8860046079, 8838342931,
  8816163801, 8793516610, 8770387975, 8746758910, 8722637353, 8698020421, 8672998806, 8647398205, 8621298902, 8594697881,
  8567592087, 8539978421, 8511853742, 8483214865, 8454058561, 8424375651, 8394168720, 8363434395, 8332169257, 8300369834,
  8268032604, 8235147800, 8201717991, 8167739492, 8133208574, 8098121425, 8062467718, 8026250009, 7989464330, 7952106620,
  7914172767, 7875658592, 7836559846, 7796872209, 7756584361, 7715698772, 7674210898, 7632116115, 7589409718, 7546086920,
  7502230622, 7457909197, 7412941300, 7367336539, 7321074628, 7274150061, 7226572619, 7178321208, 7129390028, 7079868189,
  7029654492, 6978742749, 6927126677, 6874799831, 6821755648, 6767987442, 6713505504, 6658285662, 6602320787, 6545603554,
  6488144509, 6429917963, 6370916116, 6311149666, 6250591666, 6189291299, 6127201694, 6064294586, 6000560957, 5935991518,
  5870576761, 5804327783, 5737213660, 5669224097, 5600348539, 5530576091, 5459918050, 5388340386, 5315831227, 5242378368,
  5168003533, 5092677553, 5016335027, 4939016483, 4860695428, 4781334725, 4700960211, 4619511701, 4537024595, 4453424472,
  4368732504, 4282919872, 4195965721, 4107854110, 4018560731, 3928060071, 3836333194, 3743356425, 3649105221, 3553555812,
  3456675837, 3358461207, 3258856534, 3157829929, 3055347766, 2951374241, 2845871080, 2738798419, 2630112610, 2519768125,
  2407715512, 2293913200, 2178289184, 2060781507, 1941322963, 1819839825, 1696251167, 1570468288, 1442392301, 1311917255,
  1178911579, 1043233710, 904720778, 763182175, 618393947, 470082286, 317911831, 161454954, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 348 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 218 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 62928522 63416340 1000000 tailC_130_1024 218 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 124744124766 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    124744124766 * 487818 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 348, (runPrimalTours 348 130 1024 40 (gsInitList180 348)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 348) (b := 130) (epsP := 1024) (s_sub_b := 218) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 62928522) (bp := 63416340) (p := 487818) (q := 1000000)
    (D := 1000000000) (A := 124744124766) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 348 172 44000 13 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 176) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 348 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 348 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 105124925 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 348 W14_D_FIN W14_EPS_172 (runCone 348 w14OuterCone c172_out) = 105124925 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 105124925 D24 (22941946 * 22941946) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 348 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 348 348 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 348 348 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 348, (gsSchedUQ24_180 348 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 348 w14OuterStages = (runPrimalTours 348 172 W14_EPS_172 13 (runPrimalTours 348 130 W14_EPS_PRE 40 (gsInitList180 348))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 348 w14OuterStages = (runPrimalTours 348 172 44000 13 (runPrimalTours 348 130 1024 40 (gsInitList180 348))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 13 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 348 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 348) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 348) (le_refl 348)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 348) (le_refl 348)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 105124925 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 348 W14_D_FIN W14_EPS_172
            (runCone 348 w14OuterCone (gsSchedUQ24_180 348 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 348 W14_D_FIN W14_EPS_172 (runCone 348 w14OuterCone c172_out) := hmono_n
      _ = 105124925 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((105124925 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((22941946 * 22941946 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
