import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 477` Hermite Multiplier (`gamma = 700808 / 10000 = 70.080800`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 171x5 -> 172x23` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `142594516` (`gamma_exact = 70.080721 <= 70.080800`).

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
def W14_GAMMA_NUM : Nat := 700808
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 171 5 W14_EPS_172
  , .primal 172 23 W14_EPS_172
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
[0, 1202322688, 2399593600, 3591812736, 4778980096, 5961095680, 7138159488, 8310171520, 9477131776, 10639040256,
  11795896960, 12947701888, 14094455040, 15236156416, 16372806016, 17504403840, 18630949888, 19752444160, 20868886656, 21980277376,
  23086616320, 24187903488, 25284138880, 26375322496, 27461454336, 28542534400, 29618562688, 30689539200, 31755463936, 32816336896,
  33872158080, 34922927488, 35968645120, 37009310976, 38044925056, 39075487360, 40100997888, 41121456640, 42136863616, 43147218816,
  44152522240, 45152773888, 46147973760, 47138121856, 48123218176, 49103262720, 50078255488, 51048196480, 52013085696, 52972923136,
  53927708800, 54877442688, 55822124800, 56761755136, 57696333696, 58625860480, 59550335488, 60469758720, 61384130176, 62293449856,
  63197717760, 64096933888, 64991098240, 65880210816, 66764271616, 67643280640, 68517237888, 69386143360, 70249997056, 71108798976,
  71962549120, 72811247488, 73654894080, 74493488896, 75327031936, 76155523200, 76978962688, 77797350400, 78610686336, 79418970496,
  80222202880, 81020383488, 81813512320, 82601589376, 83384614656, 84162588160, 84935509888, 85703379840, 86466198016, 87223964416,
  87976679040, 88724341888, 89466952960, 90204512256, 90937019776, 91664475520, 92386879488, 93104231680, 93816532096, 94523780736,
  95225977600, 95923122688, 96615216000, 97302257536, 97984247296, 98661185280, 99333071488, 99999905920, 100661688576, 101318419456,
  101970098560, 102616725888, 103258301440, 103894825216, 104526297216, 105152717440, 105774085888, 106390402560, 107001667456, 107607880576,
  108209041920, 108805151488, 109396209280, 109982215296, 110563169536, 111139072000, 111709922688, 112275721600, 112836468736, 113392164096,
  113942807680, 114488399488, 115028939520, 115564427776, 116094864256, 116620248960, 117140581888, 117655863040, 118166092416, 118671270016,
  119171395840, 119666469888, 120156492160, 120641462656, 121121381376, 121596248320, 122066063488, 122530826880, 122990538496, 123445198336,
  123894806400, 124339362688, 124778867200, 125213319936, 125642720896, 126067070080, 126486367488, 126900613120, 127309806976, 127713949056,
  128113039360, 128507077888, 128896064640, 129279999616, 129658882816, 130032714240, 130401493888, 130765221760, 131123897856, 131477522176,
  131826094720, 132169615488, 132508084480, 132841501696, 133169867136, 133493180800, 133811442688, 134124652800, 134432811136, 134735917696,
  135033972480, 135326975488, 135614926720, 135897826176, 136175673856, 136448469760, 136716213888, 136978906240, 137236546816, 137489135616,
  137736672640, 137979157888, 138216591360, 138448973056, 138676302976, 138898581120, 139115807488, 139327982080, 139535104896, 139737175936,
  139934195200, 140126162688, 140313078400, 140494942336, 140671754496, 140843514880, 141010223488, 141171880320, 141328485376, 141480038656,
  141626540160, 141767989888, 141904387840, 142035734016, 142162028416, 142283271040, 142399461888, 142510600960, 142616688256, 142717723776,
  142813707520, 142904639488, 142990519680, 143071348096, 143147124736, 143217849600, 143283522688, 143344144000, 143399713536, 143450231296,
  143495697280, 143536111488, 143571473920, 143601784576, 143627043456, 143647250560, 143662405888, 143672509440, 143677561216, 143677561216,
  143672509440, 143662405888, 143647250560, 143627043456, 143601784576, 143571473920, 143536111488, 143495697280, 143450231296, 143399713536,
  143344144000, 143283522688, 143217849600, 143147124736, 143071348096, 142990519680, 142904639488, 142813707520, 142717723776, 142616688256,
  142510600960, 142399461888, 142283271040, 142162028416, 142035734016, 141904387840, 141767989888, 141626540160, 141480038656, 141328485376,
  141171880320, 141010223488, 140843514880, 140671754496, 140494942336, 140313078400, 140126162688, 139934195200, 139737175936, 139535104896,
  139327982080, 139115807488, 138898581120, 138676302976, 138448973056, 138216591360, 137979157888, 137736672640, 137489135616, 137236546816,
  136978906240, 136716213888, 136448469760, 136175673856, 135897826176, 135614926720, 135326975488, 135033972480, 134735917696, 134432811136,
  134124652800, 133811442688, 133493180800, 133169867136, 132841501696, 132508084480, 132169615488, 131826094720, 131477522176, 131123897856,
  130765221760, 130401493888, 130032714240, 129658882816, 129279999616, 128896064640, 128507077888, 128113039360, 127713949056, 127309806976,
  126900613120, 126486367488, 126067070080, 125642720896, 125213319936, 124778867200, 124339362688, 123894806400, 123445198336, 122990538496,
  122530826880, 122066063488, 121596248320, 121121381376, 120641462656, 120156492160, 119666469888, 119171395840, 118671270016, 118166092416,
  117655863040, 117140581888, 116620248960, 116094864256, 115564427776, 115028939520, 114488399488, 113942807680, 113392164096, 112836468736,
  112275721600, 111709922688, 111139072000, 110563169536, 109982215296, 109396209280, 108805151488, 108209041920, 107607880576, 107001667456,
  106390402560, 105774085888, 105152717440, 104526297216, 103894825216, 103258301440, 102616725888, 101970098560, 101318419456, 100661688576,
  99999905920, 99333071488, 98661185280, 97984247296, 97302257536, 96615216000, 95923122688, 95225977600, 94523780736, 93816532096,
  93104231680, 92386879488, 91664475520, 90937019776, 90204512256, 89466952960, 88724341888, 87976679040, 87223964416, 86466198016,
  85703379840, 84935509888, 84162588160, 83384614656, 82601589376, 81813512320, 81020383488, 80222202880, 79418970496, 78610686336,
  77797350400, 76978962688, 76155523200, 75327031936, 74493488896, 73654894080, 72811247488, 71962549120, 71108798976, 70249997056,
  69386143360, 68517237888, 67643280640, 66764271616, 65880210816, 64991098240, 64096933888, 63197717760, 62293449856, 61384130176,
  60469758720, 59550335488, 58625860480, 57696333696, 56761755136, 55822124800, 54877442688, 53927708800, 52972923136, 52013085696,
  51048196480, 50078255488, 49103262720, 48123218176, 47138121856, 46147973760, 45152773888, 44152522240, 43147218816, 42136863616,
  41121456640, 40100997888, 39075487360, 38044925056, 37009310976, 35968645120, 34922927488, 33872158080, 32816336896, 31755463936,
  30689539200, 29618562688, 28542534400, 27461454336, 26375322496, 25284138880, 24187903488, 23086616320, 21980277376, 20868886656,
  19752444160, 18630949888, 17504403840, 16372806016, 15236156416, 14094455040, 12947701888, 11795896960, 10639040256, 9477131776,
  8310171520, 7138159488, 5961095680, 4778980096, 3591812736, 2399593600, 1202322688, 0]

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
[0, 172434450, 344148945, 515143490, 685418090, 854972752, 1023807485, 1191922299, 1359317206, 1525992218,
  1691947351, 1857182621, 2021698045, 2185493642, 2348569433, 2510925440, 2672561686, 2833478196, 2993674995, 3153152111,
  3311909572, 3469947407, 3627265647, 3783864323, 3939743468, 4094903116, 4249343301, 4403064058, 4556065423, 4708347434,
  4859910127, 5010753541, 5160877715, 5310282687, 5458968497, 5606935184, 5754182789, 5900711351, 6046520910, 6191611506,
  6335983178, 6479635966, 6622569909, 6764785045, 6906281413, 7047059049, 7187117989, 7326458269, 7465079922, 7602982982,
  7740167480, 7876633446, 8012380909, 8147409895, 8281720428, 8415312531, 8548186224, 8680341525, 8811778449, 8942497008,
  9072497211, 9201779064, 9330342570, 9458187728, 9585314532, 9711722974, 9837413041, 9962384715, 10086637973, 10210172787,
  10332989124, 10455086946, 10576466208, 10697126858, 10817068839, 10936292086, 11054796527, 11172582082, 11289648662, 11405996171,
  11521624502, 11636533540, 11750723158, 11864193218, 11976943572, 12088974059, 12200284504, 12310874718, 12420744497, 12529893621,
  12638321851, 12746028968, 12853014769, 12959279070, 13064821702, 13169642513, 13273741366, 13377118146, 13479772746, 13581705076,
  13682915060, 13783402636, 13883167755, 13982210382, 14080530495, 14178128084, 14275003151, 14371155709, 14466585784, 14561293412,
  14655278639, 14748541522, 14841082127, 14932900531, 15023996818, 15114371082, 15204023425, 15292953957, 15381162795, 15468650065,
  15555415897, 15641460431, 15726783811, 15811386187, 15895267716, 15978428558, 16060868879, 16142588849, 16223588642, 16303868436,
  16383428413, 16462268763, 16540389687, 16617791389, 16694474073, 16770437945, 16845683211, 16920210078, 16994018751, 17067109435,
  17139482340, 17211137674, 17282075643, 17352296450, 17421800297, 17490587381, 17558657896, 17626012034, 17692649982, 17758571923,
  17823778036, 17888268493, 17952043463, 18015103108, 18077447585, 18139077043, 18199991628, 18260191479, 18319676727, 18378447495,
  18436503896, 18493846034, 18550474005, 18606387894, 18661587775, 18716073710, 18769845751, 18822903939, 18875248301, 18926878851,
  18977795590, 19027998506, 19077487573, 19126262748, 19174323974, 19221671177, 19268304264, 19314223128, 19359427640, 19403917656,
  19447693009, 19490753514, 19533098963, 19574729127, 19615643754, 19655842569, 19695325272, 19734091537, 19772141012, 19809473318,
  19846088046, 19881984759, 19917162988, 19951622233, 19985361961, 20018381602, 20050680550, 20082258160, 20113113748, 20143246586,
  20172655904, 20201340884, 20229300661, 20256534318, 20283040885, 20308819332, 20333868571, 20358187448, 20381774740, 20404629151,
  20426749307, 20448133749, 20468780925, 20488689184, 20507856766, 20526281788, 20543962234, 20560895934, 20577080545, 20592513511,
  20607196955, 20621133045, 20634323829, 20646771194, 20658477072, 20669443359, 20679672634, 20689166116, 20697925630, 20705952966,
  20713249877, 20719818077, 20725659243, 20730775015, 20735166996, 20738836706, 20741785673, 20744015386, 20745527299, 20746322826,
  20746403344, 20745770143, 20744424525, 20742367752, 20739601049, 20736125601, 20731942505, 20727052869, 20721457762, 20715158214,
  20708155215, 20700449716, 20692042628, 20682934820, 20673127070, 20662620167, 20651414859, 20639511854, 20626911818, 20613615375,
  20599623782, 20584938812, 20569560829, 20553490269, 20536727409, 20519272481, 20501125790, 20482287477, 20462757637, 20442537050,
  20421625712, 20400023571, 20377730527, 20354746432, 20331071088, 20306704247, 20281645743, 20255895225, 20229452290, 20202316481,
  20174487426, 20145964559, 20116747259, 20086834990, 20056227015, 20024922980, 19992922173, 19960223671, 19926826489, 19892729577,
  19857931821, 19822432200, 19786229465, 19749322295, 19711709300, 19673389017, 19634360080, 19594620873, 19554169700, 19513004785,
  19471124534, 19428527139, 19385210304, 19341172063, 19296410261, 19250922474, 19204706495, 19157759673, 19110079648, 19061663507,
  19012508522, 18962611764, 18911970167, 18860580567, 18808439636, 18755543877, 18701889674, 18647473257, 18592290696, 18536337909,
  18479610598, 18422104465, 18363814822, 18304736769, 18244865189, 18184194727, 18122719776, 18060434467, 17997332640, 17933407833,
  17868653255, 17803061848, 17736626056, 17669337904, 17601188965, 17532170310, 17462272458, 17391485321, 17319798131, 17247199390,
  17173676680, 17099216594, 17023804582, 16947424748, 16870059605, 16791689712, 16712293225, 16631845233, 16550316039, 16468311197,
  16385838629, 16302884956, 16219431194, 16135485284, 16051044345, 15966199073, 15880775167, 15794852914, 15708429301, 15621501276,
  15534065743, 15446119565, 15357659559, 15268682500, 15179179212, 15089152283, 14998598345, 14907513980, 14815895721, 14723740049,
  14631037201, 14537789750, 14443994015, 14349646270, 14254742707, 14159273003, 14063239718, 13966638888, 13869466458, 13771718319,
  13673390296, 13574478145, 13474977550, 13374877198, 13274179561, 13172880101, 13070974199, 12968457155, 12865324188, 12761658204,
  12657527581, 12552750981, 12447338016, 12341268407, 12234536653, 12127152542, 12019094986, 11910358192, 11801031276, 11691013046,
  11580297321, 11468877825, 11356748120, 11243901651, 11130331741, 11016048687, 10901028326, 10785263537, 10668747004, 10551489282,
  10433464690, 10314665439, 10195102237, 10074748146, 9953652359, 9831768017, 9709066864, 9585539895, 9461177832, 9335971179,
  9209931046, 9083026522, 8955247325, 8826582915, 8697022411, 8566577125, 8435213043, 8302918308, 8169680732, 8035522057,
  7900413133, 7764288577, 7627188937, 7489087741, 7349947874, 7209795195, 7068569544, 6926306345, 6782931203, 6638465319,
  6492879901, 6346154126, 6198272084, 6049209502, 5898940903, 5747447390, 5594705328, 5440690217, 5285378333, 5128737365,
  4970763277, 4811400738, 4650617919, 4488381262, 4324655033, 4159401037, 3992579494, 3824146849, 3654057677, 3482262639,
  3308720289, 3133358763, 2956116263, 2776925760, 2595713732, 2412399490, 2226894609, 2039100527, 1848911684, 1656196985,
  1460815465, 1262605022, 1061376070, 856906088, 648923416, 437096276, 221004201, 0]

private def eVec130 : List Nat :=
[0, 9975121, 19911005, 29807343, 39663830, 49480161, 59256038, 68991165, 78685247, 88337995,
  97949122, 107518344, 117045380, 126529952, 135971787, 145370613, 154726162, 164038169, 173306372, 182530512,
  191710334, 200845586, 209936017, 218981382, 227981437, 236935943, 245844661, 254707359, 263523805, 272293771,
  281017033, 289693369, 298322560, 306904389, 315438646, 323925119, 332363601, 340753890, 349095785, 357389086,
  365633600, 373829135, 381975501, 390072512, 398119986, 406117741, 414065600, 421963389, 429810936, 437608071,
  445354629, 453050447, 460695364, 468289222, 475831867, 483323146, 490762910, 498151012, 505487309, 512771659,
  520003924, 527183967, 534311657, 541386861, 548409453, 555379307, 562296301, 569160315, 575971230, 582728934,
  589433312, 596084255, 602681657, 609225413, 615715419, 622151578, 628533791, 634861963, 641136003, 647355820,
  653521328, 659632440, 665689074, 671691150, 677638590, 683531318, 689369260, 695152347, 700880508, 706553678,
  712171793, 717734792, 723242619, 728695223, 734092557, 739434576, 744721242, 749952517, 755128371, 760248775,
  765313705, 770323139, 775277061, 780175457, 785018317, 789805634, 794537404, 799213629, 803834310, 808399454,
  812909072, 817363176, 821761782, 826104909, 830392578, 834624816, 838801649, 842923108, 846989227, 851000043,
  854955593, 858855919, 862701067, 866491082, 870226014, 873905914, 877530839, 881100843, 884615986, 888076330,
  891481938, 894832877, 898129214, 901371021, 904558369, 907691334, 910769992, 913794422, 916764705, 919680924,
  922543163, 925351509, 928106050, 930806878, 933454083, 936047760, 938588004, 941074913, 943508585, 945889122,
  948216624, 950491197, 952712945, 954881976, 956998396, 959062317, 961073850, 963033106, 964940200, 966795247,
  968598364, 970349669, 972049280, 973697319, 975293906, 976839164, 978333218, 979776192, 981168213, 982509408,
  983799904, 985039832, 986229322, 987368504, 988457512, 989496479, 990485538, 991424825, 992314475, 993154626,
  993945415, 994686980, 995379461, 996022997, 996617730, 997163800, 997661351, 998110524, 998511463, 998864313,
  999169219, 999426325, 999635778, 999797725, 999912312, 999979688, 1000000000, 999973398, 999900030, 999780047,
  999613599, 999400836, 999141909, 998836970, 998486171, 998089665, 997647603, 997160139, 996627426, 996049618,
  995426869, 994759333, 994047165, 993290520, 992489552, 991644418, 990755272, 989822271, 988845570, 987825327,
  986761875, 985655547, 984506673, 983315580, 982082593, 980808035, 979492224, 978135479, 976738114, 975300441,
  973822772, 972305413, 970748669, 969152844, 967518239, 965845151, 964133877, 962384710, 960597942, 958773862,
  956912757, 955014912, 953080609, 951110130, 949103752, 947061751, 944984401, 942871975, 940724742, 938542970,
  936326925, 934076869, 931793066, 929475774, 927125251, 924741753, 922325533, 919876843, 917395933, 914883050,
  912338441, 909762350, 907155018, 904516687, 901847594, 899147976, 896418069, 893658104, 890868314, 888048927,
  885200172, 882322273, 879415456, 876479943, 873515955, 870523710, 867503427, 864455319, 861379603, 858276490,
  855146190, 851988913, 848804867, 845594258, 842357289, 839094163, 835805082, 832490246, 829149851, 825784096,
  822393175, 818977282, 815536609, 812071346, 808581683, 805067807, 801529904, 797968160, 794382758, 790773879,
  787141704, 783486414, 779808184, 776107192, 772383614, 768637621, 764869388, 761079085, 757266882, 753432947,
  749577448, 745700550, 741802418, 737883216, 733943105, 729982246, 726000799, 721998922, 717976773, 713934507,
  709872279, 705790242, 701688550, 697567353, 693426801, 689267043, 685088227, 680890500, 676674006, 672438891,
  668185297, 663913367, 659623242, 655315061, 650988964, 646645088, 642283571, 637904547, 633508152, 629094519,
  624663780, 620216068, 615751513, 611270245, 606772391, 602258080, 597727438, 593180591, 588617664, 584054737,
  579491810, 574928883, 570365956, 565803029, 561240102, 556677175, 552114248, 547551321, 542988394, 538425467,
  533862540, 529299613, 524736686, 520173759, 515610832, 511047905, 506484978, 501922051, 497359124, 492796197,
  488233270, 483670343, 479107416, 474544489, 469981562, 465418635, 460855708, 456292781, 451729854, 447166927,
  442604000, 438041073, 433478146, 428915219, 424352292, 419789365, 415226438, 410663511, 406100584, 401537657,
  396974730, 392411803, 387848876, 383285949, 378723022, 374160095, 369597168, 365034240, 360471312, 355908384,
  351345456, 346782528, 342219600, 337656672, 333093744, 328530816, 323967888, 319404960, 314842032, 310279104,
  305716176, 301153248, 296590320, 292027392, 287464464, 282901536, 278338608, 273775680, 269212752, 264649824,
  260086896, 255523968, 250961040, 246398112, 241835184, 237272256, 232709328, 228146400, 223583472, 219020544,
  214457616, 209894688, 205331760, 200768832, 196205904, 191642976, 187080048, 182517120, 177954192, 173391264,
  168828336, 164265408, 159702480, 155139552, 150576624, 146013696, 141450768, 136887840, 132324912, 127761984,
  123199056, 118636128, 114073200, 109510272, 104947344, 100384416, 95821488, 91258560, 86695632, 82132704,
  77569776, 73006848, 68443920, 63880992, 59318064, 54755136, 50192208, 45629280, 41066352, 36503424,
  31940496, 27377568, 22814640, 18251712, 13688784, 9125856, 4562928, 0]

private def u130 : List Nat :=
[0, 172434451, 344148946, 515143492, 685418092, 854972754, 1023807488, 1191922302, 1359317209, 1525992222,
  1691947355, 1857182626, 2021698050, 2185493647, 2348569439, 2510925446, 2672561692, 2833478203, 2993675002, 3153152118,
  3311909580, 3469947415, 3627265655, 3783864332, 3939743477, 4094903126, 4249343311, 4403064068, 4556065434, 4708347445,
  4859910138, 5010753553, 5160877727, 5310282699, 5458968509, 5606935197, 5754182802, 5900711364, 6046520924, 6191611520,
  6335983192, 6479635981, 6622569924, 6764785060, 6906281429, 7047059065, 7187118005, 7326458286, 7465079939, 7602982999,
  7740167497, 7876633464, 8012380927, 8147409913, 8281720447, 8415312550, 8548186243, 8680341544, 8811778469, 8942497028,
  9072497231, 9201779085, 9330342591, 9458187749, 9585314553, 9711722996, 9837413063, 9962384737, 10086637995, 10210172810,
  10332989147, 10455086969, 10576466231, 10697126882, 10817068863, 10936292110, 11054796551, 11172582107, 11289648687, 11405996196,
  11521624527, 11636533566, 11750723184, 11864193244, 11976943598, 12088974085, 12200284531, 12310874745, 12420744524, 12529893648,
  12638321879, 12746028996, 12853014797, 12959279098, 13064821730, 13169642542, 13273741395, 13377118175, 13479772775, 13581705105,
  13682915090, 13783402666, 13883167785, 13982210412, 14080530525, 14178128115, 14275003182, 14371155740, 14466585815, 14561293443,
  14655278670, 14748541554, 14841082159, 14932900563, 15023996850, 15114371114, 15204023457, 15292953990, 15381162828, 15468650098,
  15555415930, 15641460464, 15726783844, 15811386220, 15895267750, 15978428592, 16060868913, 16142588883, 16223588676, 16303868470,
  16383428447, 16462268798, 16540389722, 16617791424, 16694474108, 16770437980, 16845683246, 16920210113, 16994018786, 17067109470,
  17139482376, 17211137710, 17282075679, 17352296486, 17421800333, 17490587417, 17558657932, 17626012070, 17692650018, 17758571959,
  17823778073, 17888268530, 17952043500, 18015103145, 18077447622, 18139077080, 18199991665, 18260191516, 18319676764, 18378447532,
  18436503933, 18493846071, 18550474042, 18606387932, 18661587813, 18716073748, 18769845789, 18822903977, 18875248339, 18926878889,
  18977795628, 19027998544, 19077487611, 19126262786, 19174324012, 19221671215, 19268304302, 19314223166, 19359427678, 19403917694,
  19447693047, 19490753552, 19533099001, 19574729165, 19615643792, 19655842607, 19695325310, 19734091575, 19772141050, 19809473356,
  19846088084, 19881984797, 19917163026, 19951622271, 19985361999, 20018381640, 20050680588, 20082258198, 20113113786, 20143246624,
  20172655942, 20201340922, 20229300699, 20256534356, 20283040923, 20308819370, 20333868609, 20358187486, 20381774778, 20404629189,
  20426749345, 20448133787, 20468780963, 20488689222, 20507856804, 20526281826, 20543962272, 20560895972, 20577080583, 20592513549,
  20607196993, 20621133083, 20634323867, 20646771232, 20658477110, 20669443397, 20679672672, 20689166154, 20697925668, 20705953004,
  20713249915, 20719818114, 20725659280, 20730775052, 20735167033, 20738836743, 20741785710, 20744015423, 20745527336, 20746322863,
  20746403381, 20745770180, 20744424562, 20742367789, 20739601086, 20736125637, 20731942541, 20727052905, 20721457798, 20715158250,
  20708155251, 20700449752, 20692042664, 20682934856, 20673127106, 20662620203, 20651414895, 20639511889, 20626911853, 20613615410,
  20599623817, 20584938847, 20569560864, 20553490304, 20536727444, 20519272516, 20501125825, 20482287511, 20462757671, 20442537084,
  20421625746, 20400023605, 20377730561, 20354746466, 20331071122, 20306704281, 20281645776, 20255895258, 20229452323, 20202316514,
  20174487459, 20145964592, 20116747292, 20086835023, 20056227048, 20024923012, 19992922205, 19960223703, 19926826521, 19892729609,
  19857931853, 19822432232, 19786229496, 19749322326, 19711709331, 19673389048, 19634360111, 19594620904, 19554169731, 19513004816,
  19471124564, 19428527169, 19385210334, 19341172093, 19296410291, 19250922504, 19204706525, 19157759702, 19110079677, 19061663536,
  19012508551, 18962611793, 18911970196, 18860580596, 18808439664, 18755543905, 18701889702, 18647473285, 18592290724, 18536337937,
  18479610625, 18422104492, 18363814849, 18304736796, 18244865216, 18184194754, 18122719803, 18060434493, 17997332666, 17933407859,
  17868653281, 17803061874, 17736626082, 17669337929, 17601188990, 17532170335, 17462272483, 17391485346, 17319798156, 17247199414,
  17173676704, 17099216618, 17023804606, 16947424772, 16870059629, 16791689735, 16712293248, 16631845256, 16550316062, 16468311220,
  16385838652, 16302884978, 16219431216, 16135485306, 16051044367, 15966199095, 15880775188, 15794852935, 15708429322, 15621501297,
  15534065764, 15446119586, 15357659579, 15268682520, 15179179232, 15089152303, 14998598365, 14907514000, 14815895740, 14723740068,
  14631037220, 14537789769, 14443994034, 14349646289, 14254742725, 14159273021, 14063239736, 13966638906, 13869466476, 13771718336,
  13673390313, 13574478162, 13474977567, 13374877215, 13274179578, 13172880117, 13070974215, 12968457171, 12865324204, 12761658220,
  12657527597, 12552750996, 12447338031, 12341268422, 12234536668, 12127152557, 12019095001, 11910358206, 11801031290, 11691013060,
  11580297335, 11468877839, 11356748134, 11243901664, 11130331754, 11016048700, 10901028339, 10785263550, 10668747016, 10551489294,
  10433464702, 10314665451, 10195102249, 10074748158, 9953652370, 9831768028, 9709066875, 9585539906, 9461177843, 9335971190,
  9209931056, 9083026532, 8955247335, 8826582925, 8697022421, 8566577135, 8435213052, 8302918317, 8169680741, 8035522066,
  7900413142, 7764288585, 7627188945, 7489087749, 7349947882, 7209795203, 7068569552, 6926306352, 6782931210, 6638465326,
  6492879908, 6346154133, 6198272091, 6049209508, 5898940909, 5747447396, 5594705334, 5440690223, 5285378339, 5128737370,
  4970763282, 4811400743, 4650617924, 4488381267, 4324655037, 4159401041, 3992579498, 3824146853, 3654057681, 3482262643,
  3308720292, 3133358766, 2956116266, 2776925763, 2595713735, 2412399493, 2226894611, 2039100529, 1848911686, 1656196987,
  1460815467, 1262605024, 1061376071, 856906089, 648923417, 437096277, 221004202, 0]

private def c171_out : List Nat :=
[0, 144932187, 289258847, 432980019, 576095746, 718606075, 860511058, 1001810749, 1142505208, 1282594497,
  1422078683, 1560957836, 1699232029, 1836901338, 1973965841, 2110425624, 2246280770, 2381531367, 2516177505, 2650219276,
  2783656774, 2916490095, 3048719338, 3180344602, 3311365990, 3441783604, 3571597550, 3700807933, 3829414860, 3957418439,
  4084818778, 4211615987, 4337810176, 4463401455, 4588389935, 4712775727, 4836558941, 4959739688, 5082318078, 5204294221,
  5325668226, 5446440203, 5566610259, 5686178501, 5805145034, 5923509963, 6041273390, 6158435417, 6274996144, 6390955672,
  6506314105, 6621071545, 6735228090, 6848783837, 6961738879, 7074093305, 7185847202, 7297000653, 7407553740, 7517506541,
  7626859129, 7735611574, 7843763941, 7951316289, 8058268674, 8164621146, 8270373750, 8375526526, 8480079508, 8584032725,
  8687386199, 8790139947, 8892293979, 8993848299, 9094802907, 9195157794, 9294912946, 9394068341, 9492623948, 9590579729,
  9687935638, 9784691620, 9880847613, 9976403544, 10071359332, 10165714886, 10259470106, 10352624882, 10445179093, 10537132608,
  10628485287, 10719236976, 10809387511, 10898936715, 10987884399, 11076230362, 11163974389, 11251116253, 11337655712, 11423592509,
  11508926374, 11593657020, 11677784146, 11761307434, 11844226549, 11926541139, 12008250834, 12089355245, 12169853963, 12249746561,
  12329032591, 12407711584, 12485783048, 12563246467, 12640101302, 12716346989, 12791982937, 12867008527, 12941423113, 13015226018,
  13088416534, 13160993920, 13232957400, 13304306162, 13375039354, 13445156085, 13514655418, 13583536372, 13651797914, 13719438960,
  13786458368, 13852854932, 13918627380, 13983774363, 14048294451, 14112186118, 14175447732, 14238077530, 14300076949, 14361447408,
  14422190307, 14482307387, 14541800540, 14600671093, 14658920356, 14716549596, 14773560085, 14829953077, 14885729810, 14940891501,
  14995439324, 15049374460, 15102698073, 15155411307, 15207515289, 15259011100, 15309899776, 15360182389, 15409860046, 15458933726,
  15507404364, 15555272985, 15602540568, 15649208101, 15695276693, 15740747238, 15785620582, 15829897581, 15873579130, 15916666047,
  15959159131, 16001059162, 16042366900, 16083083087, 16123208475, 16162743798, 16201689738, 16240046959, 16277816137, 16314997926,
  16351593024, 16387602047, 16423025496, 16457863915, 16492117828, 16525788287, 16558875318, 16591379417, 16623301059, 16654640697,
  16685398766, 16715575678, 16745171824, 16774187575, 16802623245, 16830479163, 16857755634, 16884452943, 16910571352, 16936111102,
  16961072374, 16985455364, 17009260246, 17032487169, 17055136261, 17077207587, 17098701228, 17119617241, 17139955658, 17159716488,
  17178899715, 17197505298, 17215533172, 17232983205, 17249855280, 17266149255, 17281864962, 17297002206, 17311560765, 17325540903,
  17338943282, 17351767501, 17364013217, 17375679969, 17386767268, 17397274685, 17407201670, 17416547642, 17425312544, 17433495728,
  17441096514, 17448114189, 17454548007, 17460397187, 17465660914, 17470338437, 17474428870, 17477931288, 17480844731, 17483168305,
  17484900971, 17486041651, 17486589336, 17486542864, 17485901369, 17484663714, 17482828606, 17480394704, 17477360623, 17473724929,
  17469486262, 17464643089, 17459193825, 17453136834, 17446470424, 17439192981, 17431302700, 17422797717, 17413676108, 17403936088,
  17393575711, 17382592660, 17370984868, 17358750127, 17345886023, 17332390307, 17318260393, 17303493916, 17288088089, 17272040267,
  17255347650, 17238007333, 17220016335, 17201371551, 17182069744, 17162107585, 17141481626, 17120188297, 17098223908, 17075584603,
  17052266523, 17028265509, 17003577239, 16978197221, 16952120778, 16925343038, 16897858923, 16869663131, 16840750124, 16811114107,
  16780749076, 16749648641, 16717806087, 16685214345, 16651865957, 16617753034, 16582867216, 16547199613, 16510740767, 16473480506,
  16435407890, 16396511090, 16356777232, 16316192207, 16274740389, 16232404280, 16189163984, 16144995561, 16100441068, 16055498774,
  16010166939, 15964505402, 15918541409, 15872180539, 15825420989, 15778256670, 15730690007, 15682719141, 15634342192, 15585557259,
  15536358035, 15486746971, 15436722106, 15386281459, 15335423028, 15284140267, 15232426547, 15180288910, 15127734483, 15074742655,
  15021306567, 14967442767, 14913144362, 14858413892, 14803273047, 14747686051, 14691645759, 14635154664, 14578220193, 14520830142,
  14462982080, 14404673538, 14345902039, 14286665063, 14226965165, 14166799796, 14106161202, 14045046727, 13983458959, 13921395209,
  13858863397, 13795850142, 13732336456, 13668330279, 13603828727, 13538922492, 13473437271, 13407453347, 13340967706, 13273977291,
  13206479005, 13138469706, 13069946209, 13000905284, 12931337754, 12861246202, 12790627257, 12719477498, 12647793455, 12575571604,
  12502802180, 12429487751, 12355624632, 12281209094, 12206237325, 12130698998, 12054596669, 11977926369, 11900684039, 11822865566,
  11744466770, 11665483403, 11585911145, 11505738677, 11424968467, 11343595972, 11261616568, 11179025550, 11095818131, 11012077213,
  10927871167, 10843018650, 10757529268, 10671382737, 10584573550, 10497111488, 10408975457, 10320159657, 10230753198, 10140654880,
  10049858517, 9958357824, 9866146357, 9773217553, 9679564727, 9585198168, 9490093706, 9394244211, 9297642358, 9200298693,
  9102187526, 9003301058, 8903649988, 8803207368, 8702022380, 8600048155, 8497256426, 8393638177, 8289184118, 8183884740,
  8077751141, 7970752397, 7862878213, 7754118034, 7644460966, 7533918305, 7422456021, 7310062242, 7196724763, 7082465308,
  6967254708, 6851027562, 6733824398, 6615618722, 6496373399, 6376114264, 6254781134, 6132409408, 6008924664, 5884348076,
  5758650823, 5631812052, 5503815821, 5374637822, 5244252541, 5112641044, 4979779655, 4845643831, 4710209801, 4573445206,
  4435345956, 4295856663, 4154945437, 4012578654, 3868720508, 3723332727, 3576375446, 3427805017, 3277575912, 3125638679,
  2971951746, 2816443110, 2659050813, 2499707648, 2338339889, 2174866610, 2009199110, 1841238503, 1670878837, 1497988540,
  1322426051, 1144028499, 962605276, 777932428, 589736146, 397681071, 201339574, 0]

private def c172_m0 : List Nat :=
[0, 142594748, 284595994, 426003820, 566818312, 707039557, 846667648, 985702678, 1124144745, 1261993949,
  1399250391, 1535914176, 1671985411, 1807464206, 1942350673, 2076644923, 2210347071, 2343457233, 2475975526, 2607902068,
  2739236980, 2869980383, 3000132398, 3129693148, 3258662757, 3387041349, 3514829048, 3642025979, 3768632267, 3894648037,
  4020073414, 4144908523, 4269153488, 4392808433, 4515873482, 4638348757, 4760234380, 4881530471, 5002237151, 5122354538,
  5241882749, 5360821899, 5479172102, 5596933471, 5714106115, 5830690143, 5946685660, 6062092773, 6176911591, 6291142220,
  6404784764, 6517839323, 6630305992, 6742184865, 6853476030, 6964179572, 7074295574, 7183824116, 7292765272, 7401119112,
  7508885700, 7616065096, 7722657354, 7828662523, 7934080646, 8038911762, 8143155902, 8246813093, 8349883354, 8452366698,
  8554263132, 8655572656, 8756295265, 8856430947, 8955979682, 9054941443, 9153316193, 9251103889, 9348304479, 9444917902,
  9540944089, 9636382961, 9731234429, 9825498395, 9919174752, 10012263382, 10104764156, 10196676936, 10288001572, 10378737903,
  10468885755, 10558444943, 10647415269, 10735796523, 10823588480, 10910790904, 10997403543, 11083426131, 11168858387, 11253700015,
  11337950703, 11421610123, 11504677930, 11587153761, 11669037236, 11750327955, 11831025500, 11911129432, 11990639293, 12069554603,
  12147874859, 12225599535, 12302728081, 12379259922, 12455194456, 12530531055, 12605269062, 12679407789, 12752946518, 12825884498,
  12898220944, 12969955033, 13041085904, 13111612656, 13181534344, 13250849977, 13319558515, 13387658864, 13455149875, 13522030335,
  13588298965, 13653954411, 13718995236, 13783419911, 13847226800, 13910414137, 13972983290, 14034935609, 14096272425, 14156995051,
  14217105142, 14276604501, 14335494371, 14393775977, 14451450503, 14508519139, 14564983057, 14620843413, 14676101343, 14730757941,
  14784814309, 14838271531, 14891130673, 14943392783, 14995058866, 15046129881, 15096606823, 15146490722, 15195782484, 15244482968,
  15292593126, 15340113863, 15387046093, 15433390852, 15479148962, 15524321198, 15568908346, 15612911229, 15656330596, 15699167176,
  15741421680, 15783094801, 15824187213, 15864699600, 15904632629, 15943986916, 15982763060, 16020961670, 16058583337, 16095628693,
  16132098291, 16167992568, 16203312006, 16238057066, 16272228736, 16305826982, 16338852240, 16371304923, 16403185426, 16434494123,
  16465231367, 16495397491, 16524992807, 16554017572, 16582472057, 16610356511, 16637671162, 16664416216, 16690591859, 16716198217,
  16741235432, 16765703622, 16789602884, 16812933292, 16835694859, 16857887613, 16879511559, 16900566678, 16921052928, 16940970243,
  16960318531, 16979097677, 16997307500, 17014947835, 17032018491, 17048519252, 17064449876, 17079810093, 17094600118, 17108820562,
  17122470977, 17135550976, 17148060054, 17159997677, 17171363372, 17182156546, 17192376576, 17202023359, 17211096206, 17219594395,
  17227517173, 17234863752, 17241633312, 17247824999, 17253438022, 17258471455, 17262924337, 17266795669, 17270084519, 17272789811,
  17274910431, 17276445332, 17277393318, 17277753485, 17277524662, 17276705520, 17275294686, 17273290741, 17270692219, 17267497726,
  17263705697, 17259314517, 17254322518, 17248727978, 17242529252, 17235724506, 17228311847, 17220289324, 17211655121, 17202407266,
  17192543415, 17182061476, 17170959213, 17159234189, 17146884130, 17133906426, 17120298687, 17106058106, 17091182014, 17075667590,
  17059511909, 17042711969, 17025264646, 17007166684, 16988414737, 16969005341, 16948934908, 16928199733, 16906795946, 16884719674,
  16861966746, 16838532828, 16814413418, 16789603830, 16764099183, 16737894393, 16710984152, 16683362919, 16655024895, 16625964076,
  16596174073, 16565648173, 16534379313, 16502360041, 16469582479, 16436038279, 16401718565, 16366613899, 16330714131, 16294008347,
  16256484751, 16218130507, 16178931551, 16138872309, 16097935347, 16056100848, 16013344971, 15970204729, 15926678418, 15882764306,
  15838460653, 15793827298, 15748891487, 15703558798, 15657827429, 15611691292, 15565152811, 15518210127, 15470861359, 15423104608,
  15374933565, 15326350682, 15277353999, 15227941533, 15178111283, 15127856704, 15077171165, 15026061710, 14974535465, 14922571818,
  14870163912, 14817328293, 14764058070, 14710355781, 14656243117, 14601684302, 14546672192, 14491209279, 14435302990, 14378941120,
  14322121239, 14264840879, 14207097562, 14148888768, 14090217051, 14031079863, 13971469450, 13911383156, 13850823569, 13789788000,
  13728284370, 13666299296, 13603813792, 13540835796, 13477362425, 13413484371, 13349027331, 13284071589, 13218614129, 13152651895,
  13086181790, 13019200672, 12951705356, 12883692613, 12815153264, 12746089894, 12676499130, 12606377553, 12535721691, 12464528021,
  12392786778, 12320500530, 12247665592, 12174278235, 12100334647, 12025824501, 11950750353, 11875108235, 11798894086, 11722103794,
  11644733179, 11566777994, 11488233918, 11409089631, 11329347603, 11249003290, 11168052068, 11086489232, 11004309995, 10921597258,
  10838419394, 10754595058, 10670133858, 10585015508, 10499234502, 10412800621, 10325692771, 10237905152, 10149526874, 10060456738,
  9970688556, 9880216045, 9789032760, 9697132138, 9604507493, 9511169116, 9417092835, 9322271521, 9226697849, 9130382365,
  9033299380, 8935441094, 8836818205, 8737403766, 8637246960, 8536300916, 8434537369, 8331947301, 8228521423, 8124250227,
  8019144810, 7913174247, 7806328245, 7698596248, 7589967361, 7480452881, 7370018778, 7258653180, 7146343882, 7033112608,
  6918930189, 6803731224, 6687556241, 6570378747, 6452161605, 6332930652, 6212625703, 6091282158, 5968825596, 5845277189,
  5720608118, 5594797528, 5467829478, 5339679660, 5210322561, 5079739245, 4947906037, 4814798394, 4680392546, 4544656132,
  4407585063, 4269123951, 4129240906, 3987902304, 3845072339, 3700712739, 3554783639, 3407241391, 3258040467, 3107131415,
  2954472664, 2799992209, 2643628093, 2485313110, 2324973532, 2162528435, 1997889117, 1830956691, 1661625206, 1489763091,
  1315228783, 1137859412, 957464370, 773819703, 586651603, 395624709, 200311393, 0]

private def c172_out : List Nat :=
[0, 142594517, 284595533, 426003130, 566817394, 707038413, 846666279, 985701085, 1124142929, 1261991912,
  1399248135, 1535911702, 1671982719, 1807461298, 1942347550, 2076641587, 2210343523, 2343453474, 2475971557, 2607897891,
  2739232596, 2869975793, 3000127604, 3129688151, 3258657558, 3387035949, 3514823449, 3642020182, 3768626274, 3894641849,
  4020067033, 4144901950, 4269146724, 4392801480, 4515866340, 4638341428, 4760226865, 4881522772, 5002229269, 5122346474,
  5241874504, 5360813475, 5479163501, 5596924693, 5714097162, 5830681016, 5946676361, 6062083303, 6176901951, 6291132412,
  6404774789, 6517829182, 6630295687, 6742174397, 6853465400, 6964168782, 7074284626, 7183813011, 7292754011, 7401107696,
  7508874131, 7616053375, 7722645482, 7828650501, 7934068477, 8038899446, 8143143441, 8246800488, 8349870606, 8452353809,
  8554250103, 8655559489, 8756281961, 8856417507, 8955966108, 9054927736, 9153302355, 9251089921, 9348290382, 9444903678,
  9540929739, 9636368486, 9731219830, 9825483674, 9919159911, 10012248422, 10104749078, 10196661741, 10287986262, 10378722479,
  10468870219, 10558429296, 10647399512, 10735780657, 10823572507, 10910774825, 10997387359, 11083409843, 11168841997, 11253683524,
  11337934113, 11421593435, 11504661146, 11587136882, 11669020263, 11750310890, 11831008344, 11911112187, 11990621960, 12069537182,
  12147857352, 12225581943, 12302710406, 12379242165, 12455176619, 12530513139, 12605251068, 12679389719, 12752928373, 12825866280,
  12898202653, 12969936671, 13041067472, 13111594155, 13181515776, 13250831343, 13319539816, 13387640102, 13455131051, 13522011451,
  13588280022, 13653935410, 13718976178, 13783400797, 13847207631, 13910394915, 13972964016, 14034916284, 14096253050, 14156975628,
  14217085672, 14276584985, 14335474810, 14393756373, 14451430857, 14508499452, 14564963331, 14620823648, 14676081541, 14730738103,
  14784794436, 14838251625, 14891110735, 14943372814, 14995038866, 15046109851, 15096586765, 15146470638, 15195762374, 15244462834,
  15292572968, 15340093682, 15387025891, 15433370630, 15479128721, 15524300939, 15568888070, 15612890937, 15656310289, 15699146855,
  15741401346, 15783074455, 15824166856, 15864679233, 15904612253, 15943966533, 15982742670, 16020941274, 16058562936, 16095608289,
  16132077884, 16167972159, 16203291596, 16238036657, 16272208328, 16305806577, 16338831838, 16371284525, 16403165033, 16434473736,
  16465210987, 16495377119, 16524972444, 16553997219, 16582451714, 16610336179, 16637650842, 16664395910, 16690571567, 16716177940,
  16741215170, 16765683377, 16789582656, 16812913082, 16835674668, 16857867442, 16879491409, 16900546550, 16921032823, 16940950161,
  16960298473, 16979077644, 16997287493, 17014927855, 17031998539, 17048499329, 17064429982, 17079790229, 17094580285, 17108800760,
  17122451208, 17135531240, 17148040351, 17159978009, 17171343740, 17182136950, 17192357016, 17202003837, 17211076722, 17219574951,
  17227497769, 17234844389, 17241613991, 17247805720, 17253418786, 17258452263, 17262905189, 17266776566, 17270065462, 17272770801,
  17274891468, 17276426417, 17277374451, 17277734667, 17277505894, 17276686803, 17275276021, 17273272128, 17270673658, 17267479218,
  17263687243, 17259296117, 17254304173, 17248709689, 17242511019, 17235706330, 17228293729, 17220271264, 17211637120, 17202389324,
  17192525533, 17182043654, 17170941453, 17159216491, 17146866494, 17133888853, 17120281178, 17106040661, 17091164634, 17075650276,
  17059494661, 17042694788, 17025247532, 17007149638, 16988397759, 16968988431, 16948918067, 16928182962, 16906779246, 16884703046,
  16861950190, 16838516345, 16814397007, 16789587492, 16764082919, 16737878204, 16710968038, 16683346880, 16655008932, 16625948189,
  16596158263, 16565632441, 16534363659, 16502344466, 16469566983, 16436022862, 16401703228, 16366598642, 16330698955, 16293993253,
  16256469739, 16218115577, 16178916704, 16138857545, 16097920667, 16056086252, 16013330460, 15970190303, 15926664077, 15882750050,
  15838446482, 15793813212, 15748877485, 15703544881, 15657813597, 15611677544, 15565139148, 15518196549, 15470847866, 15423091200,
  15374920242, 15326337444, 15277340846, 15227928465, 15178098300, 15127843806, 15077158352, 15026048982, 14974522822, 14922559260,
  14870151438, 14817315904, 14764045765, 14710343561, 14656230982, 14601672252, 14546660227, 14491197398, 14435291194, 14378929409,
  14322109613, 14264829337, 14207086104, 14148877395, 14090205763, 14031068660, 13971458332, 13911372123, 13850812621, 13789777137,
  13728273592, 13666288603, 13603803184, 13540825273, 13477351987, 13413474018, 13349017063, 13284061405, 13218604030, 13152641881,
  13086171861, 13019190828, 12951695597, 12883682939, 12815143675, 12746080389, 12676489710, 12606368217, 12535712440, 12464518855,
  12392777697, 12320491534, 12247656681, 12174269409, 12100325906, 12025815845, 11950741782, 11875099748, 11798885684, 11722095477,
  11644724947, 11566769847, 11488225856, 11409081654, 11329339710, 11248995481, 11168044343, 11086481591, 11004302439, 10921589787,
  10838412008, 10754587757, 10670126641, 10585008376, 10499227455, 10412793659, 10325685894, 10237898360, 10149520167, 10060450116,
  9970682019, 9880209593, 9789026393, 9697125856, 9604501296, 9511163004, 9417086808, 9322265579, 9226691992, 9130376593,
  9033293692, 8935435491, 8836812687, 8737398333, 8637241612, 8536295653, 8434532191, 8331942208, 8228516415, 8124245304,
  8019139972, 7913169494, 7806323576, 7698591664, 7589962862, 7480448467, 7370014449, 7258648936, 7146339723, 7033108534,
  6918926200, 6803727320, 6687552422, 6570375012, 6452157955, 6332927086, 6212622222, 6091278762, 5968822284, 5845273962,
  5720604975, 5594794470, 5467826505, 5339676772, 5210319758, 5079736527, 4947903404, 4814795846, 4680390083, 4544653754,
  4407582770, 4269121743, 4129238783, 3987900266, 3845070386, 3700710871, 3554781856, 3407239693, 3258038854, 3107129887,
  2954471220, 2799990850, 2643626819, 2485311921, 2324972428, 2162527416, 1997888182, 1830955841, 1661624441, 1489762411,
  1315228188, 1137858902, 957463945, 773819363, 586651348, 395624539, 200311308, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 477 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 347 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 88686339 89373830 1000000 tailC_130_1024 347 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 215063329293 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    215063329293 * 687491 ^ 60 ≤ 38 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 38 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 477, (runPrimalTours 477 130 1024 60 (gsInitList180 477)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 477) (b := 130) (epsP := 1024) (s_sub_b := 347) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 88686339) (bp := 89373830) (p := 687491) (q := 1000000)
    (D := 1000000000) (A := 215063329293) (B := 38) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c171_all : runPrimalTours 477 171 44000 5 u130 = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 306) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 477 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 305) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 477 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 305) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 477 172 44000 23 c171_out = c172_out := by
  have ha0 : runPrimalTours 477 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 477 172 44000 23 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 477 172 44000 t c171_out) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 477 172 44000 14 9 c171_out).trans
        ((congrArg (runPrimalTours 477 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 477 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 477 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 142594516 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 477 W14_D_FIN W14_EPS_172 (runCone 477 w14OuterCone c172_out) = 142594516 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 142594516 D24 (700808 * 700808) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 477 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 477 477 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 477 477 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 477, (gsSchedUQ24_180 477 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 477 w14OuterStages = (runPrimalTours 477 172 W14_EPS_172 23 (runPrimalTours 477 171 W14_EPS_172 5 (runPrimalTours 477 130 W14_EPS_PRE 60 (gsInitList180 477)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 477 w14OuterStages = (runPrimalTours 477 172 44000 23 (runPrimalTours 477 171 44000 5 (runPrimalTours 477 130 1024 60 (gsInitList180 477)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 477, (runPrimalTours 477 171 44000 5 (runPrimalTours 477 130 1024 60 (gsInitList180 477))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 477 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 477) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 477) (le_refl 477)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 477) (le_refl 477)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 142594516 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 477 W14_D_FIN W14_EPS_172
            (runCone 477 w14OuterCone (gsSchedUQ24_180 477 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 477 W14_D_FIN W14_EPS_172 (runCone 477 w14OuterCone c172_out) := hmono_n
      _ = 142594516 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((142594516 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((700808 * 700808 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
