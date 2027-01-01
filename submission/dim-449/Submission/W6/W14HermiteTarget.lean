import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 449` Hermite Multiplier (`gamma = 549102 / 10000 = 54.910200`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x22` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `134408952` (`gamma_exact = 54.910189 <= 54.910200`).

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
def W14_GAMMA_NUM : Nat := 549102
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 22 W14_EPS_172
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
[0, 1131597824, 2258143872, 3379638144, 4496080640, 5607471360, 6713810304, 7815097472, 8911332864, 10002516480,
  11088648320, 12169728384, 13245756672, 14316733184, 15382657920, 16443530880, 17499352064, 18550121472, 19595839104, 20636504960,
  21672119040, 22702681344, 23728191872, 24748650624, 25764057600, 26774412800, 27779716224, 28779967872, 29775167744, 30765315840,
  31750412160, 32730456704, 33705449472, 34675390464, 35640279680, 36600117120, 37554902784, 38504636672, 39449318784, 40388949120,
  41323527680, 42253054464, 43177529472, 44096952704, 45011324160, 45920643840, 46824911744, 47724127872, 48618292224, 49507404800,
  50391465600, 51270474624, 52144431872, 53013337344, 53877191040, 54735992960, 55589743104, 56438441472, 57282088064, 58120682880,
  58954225920, 59782717184, 60606156672, 61424544384, 62237880320, 63046164480, 63849396864, 64647577472, 65440706304, 66228783360,
  67011808640, 67789782144, 68562703872, 69330573824, 70093392000, 70851158400, 71603873024, 72351535872, 73094146944, 73831706240,
  74564213760, 75291669504, 76014073472, 76731425664, 77443726080, 78150974720, 78853171584, 79550316672, 80242409984, 80929451520,
  81611441280, 82288379264, 82960265472, 83627099904, 84288882560, 84945613440, 85597292544, 86243919872, 86885495424, 87522019200,
  88153491200, 88779911424, 89401279872, 90017596544, 90628861440, 91235074560, 91836235904, 92432345472, 93023403264, 93609409280,
  94190363520, 94766265984, 95337116672, 95902915584, 96463662720, 97019358080, 97570001664, 98115593472, 98656133504, 99191621760,
  99722058240, 100247442944, 100767775872, 101283057024, 101793286400, 102298464000, 102798589824, 103293663872, 103783686144, 104268656640,
  104748575360, 105223442304, 105693257472, 106158020864, 106617732480, 107072392320, 107522000384, 107966556672, 108406061184, 108840513920,
  109269914880, 109694264064, 110113561472, 110527807104, 110937000960, 111341143040, 111740233344, 112134271872, 112523258624, 112907193600,
  113286076800, 113659908224, 114028687872, 114392415744, 114751091840, 115104716160, 115453288704, 115796809472, 116135278464, 116468695680,
  116797061120, 117120374784, 117438636672, 117751846784, 118060005120, 118363111680, 118661166464, 118954169472, 119242120704, 119525020160,
  119802867840, 120075663744, 120343407872, 120606100224, 120863740800, 121116329600, 121363866624, 121606351872, 121843785344, 122076167040,
  122303496960, 122525775104, 122743001472, 122955176064, 123162298880, 123364369920, 123561389184, 123753356672, 123940272384, 124122136320,
  124298948480, 124470708864, 124637417472, 124799074304, 124955679360, 125107232640, 125253734144, 125395183872, 125531581824, 125662928000,
  125789222400, 125910465024, 126026655872, 126137794944, 126243882240, 126344917760, 126440901504, 126531833472, 126617713664, 126698542080,
  126774318720, 126845043584, 126910716672, 126971337984, 127026907520, 127077425280, 127122891264, 127163305472, 127198667904, 127228978560,
  127254237440, 127274444544, 127289599872, 127299703424, 127304755200, 127304755200, 127299703424, 127289599872, 127274444544, 127254237440,
  127228978560, 127198667904, 127163305472, 127122891264, 127077425280, 127026907520, 126971337984, 126910716672, 126845043584, 126774318720,
  126698542080, 126617713664, 126531833472, 126440901504, 126344917760, 126243882240, 126137794944, 126026655872, 125910465024, 125789222400,
  125662928000, 125531581824, 125395183872, 125253734144, 125107232640, 124955679360, 124799074304, 124637417472, 124470708864, 124298948480,
  124122136320, 123940272384, 123753356672, 123561389184, 123364369920, 123162298880, 122955176064, 122743001472, 122525775104, 122303496960,
  122076167040, 121843785344, 121606351872, 121363866624, 121116329600, 120863740800, 120606100224, 120343407872, 120075663744, 119802867840,
  119525020160, 119242120704, 118954169472, 118661166464, 118363111680, 118060005120, 117751846784, 117438636672, 117120374784, 116797061120,
  116468695680, 116135278464, 115796809472, 115453288704, 115104716160, 114751091840, 114392415744, 114028687872, 113659908224, 113286076800,
  112907193600, 112523258624, 112134271872, 111740233344, 111341143040, 110937000960, 110527807104, 110113561472, 109694264064, 109269914880,
  108840513920, 108406061184, 107966556672, 107522000384, 107072392320, 106617732480, 106158020864, 105693257472, 105223442304, 104748575360,
  104268656640, 103783686144, 103293663872, 102798589824, 102298464000, 101793286400, 101283057024, 100767775872, 100247442944, 99722058240,
  99191621760, 98656133504, 98115593472, 97570001664, 97019358080, 96463662720, 95902915584, 95337116672, 94766265984, 94190363520,
  93609409280, 93023403264, 92432345472, 91836235904, 91235074560, 90628861440, 90017596544, 89401279872, 88779911424, 88153491200,
  87522019200, 86885495424, 86243919872, 85597292544, 84945613440, 84288882560, 83627099904, 82960265472, 82288379264, 81611441280,
  80929451520, 80242409984, 79550316672, 78853171584, 78150974720, 77443726080, 76731425664, 76014073472, 75291669504, 74564213760,
  73831706240, 73094146944, 72351535872, 71603873024, 70851158400, 70093392000, 69330573824, 68562703872, 67789782144, 67011808640,
  66228783360, 65440706304, 64647577472, 63849396864, 63046164480, 62237880320, 61424544384, 60606156672, 59782717184, 58954225920,
  58120682880, 57282088064, 56438441472, 55589743104, 54735992960, 53877191040, 53013337344, 52144431872, 51270474624, 50391465600,
  49507404800, 48618292224, 47724127872, 46824911744, 45920643840, 45011324160, 44096952704, 43177529472, 42253054464, 41323527680,
  40388949120, 39449318784, 38504636672, 37554902784, 36600117120, 35640279680, 34675390464, 33705449472, 32730456704, 31750412160,
  30765315840, 29775167744, 28779967872, 27779716224, 26774412800, 25764057600, 24748650624, 23728191872, 22702681344, 21672119040,
  20636504960, 19595839104, 18550121472, 17499352064, 16443530880, 15382657920, 14316733184, 13245756672, 12169728384, 11088648320,
  10002516480, 8911332864, 7815097472, 6713810304, 5607471360, 4496080640, 3379638144, 2258143872, 1131597824, 0]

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
[0, 162429150, 324138982, 485129535, 645400848, 804952959, 963785908, 1121899734, 1279294478, 1435970179,
  1591926877, 1747164612, 1901683423, 2055483350, 2208564432, 2360926707, 2512570214, 2663494989, 2813701068, 2963188487,
  3111957279, 3260007478, 3407339115, 3553952220, 3699846822, 3845022947, 3989480619, 4133219861, 4276240693, 4418543133,
  4560127196, 4700992894, 4841140236, 4980569228, 5119279873, 5257272170, 5394546113, 5531101694, 5666938900, 5802057713,
  5936458110, 6070140063, 6203103540, 6335348501, 6466874902, 6597682691, 6727771811, 6857142197, 6985793777, 7113726471,
  7240940190, 7367434838, 7493210308, 7618266485, 7742603242, 7866220441, 7989117934, 8111295560, 8232753144, 8353490497,
  8473507415, 8592803678, 8711379048, 8829233304, 8946366244, 9062777684, 9178467455, 9293435405, 9407681397, 9521205316,
  9634007055, 9746086524, 9857443647, 9968078362, 10077990620, 10187180386, 10295647638, 10403392366, 10510414572, 10616714269,
  10722291483, 10827146250, 10931278616, 11034688638, 11137376382, 11239341925, 11340585351, 11441106754, 11540906236, 11639983907,
  11738339884, 11835974293, 11932887265, 12029078938, 12124549457, 12219298972, 12313327640, 12406635621, 12499223081, 12591090190,
  12682237122, 12772664055, 12862371171, 12951358660, 13039626723, 13127175564, 13214005387, 13300116398, 13385508803, 13470182809,
  13554138621, 13637376444, 13719896488, 13801698961, 13882784069, 13963152015, 14042803001, 14121737224, 14199954878, 14277456155,
  14354241242, 14430310322, 14505663574, 14580301170, 14654223279, 14727430063, 14799921679, 14871698276, 14942760000, 15013106990,
  15082739377, 15151657284, 15219860824, 15287350101, 15354125211, 15420186239, 15485533259, 15550166333, 15614085513, 15677290840,
  15739782341, 15801560030, 15862623908, 15922973963, 15982610169, 16041532483, 16099740848, 16157235190, 16214015417, 16270081420,
  16325433071, 16380070226, 16433992718, 16487200362, 16539692950, 16591470253, 16642532019, 16692877973, 16742507815, 16791421219,
  16839617833, 16887097278, 16933859145, 16979902997, 17025228365, 17069834749, 17113721616, 17156888396, 17199334483, 17241059232,
  17282061959, 17322341936, 17361898393, 17400730512, 17438837428, 17476218224, 17512871930, 17548797516, 17583993894, 17618459910,
  17652194341, 17685195891, 17717463186, 17748994767, 17779789082, 17809844481, 17839159202, 17867731363, 17895558948, 17922639788,
  17948971538, 17974551643, 17999382226, 18023465455, 18046803379, 18069397883, 18091250900, 18112364326, 18132740740, 18152381361,
  18171288014, 18189462490, 18206906540, 18223621879, 18239610184, 18254873095, 18269412215, 18283229064, 18296325170, 18308702022,
  18320361074, 18331303740, 18341531397, 18351045335, 18359846856, 18367937222, 18375317658, 18381989349, 18387953392, 18393210895,
  18397762927, 18401610518, 18404754658, 18407196298, 18408936349, 18409975680, 18410315069, 18409955305, 18408897136, 18407141271,
  18404688374, 18401539070, 18397694616, 18393156785, 18387925941, 18382002520, 18375386799, 18368079010, 18360079458, 18351388284,
  18342005583, 18331932135, 18321167936, 18309712934, 18297567029, 18284730073, 18271201868, 18256982166, 18242070801, 18226467422,
  18210171626, 18193182956, 18175501040, 18157125312, 18138055151, 18118290021, 18097829185, 18076672289, 18054818621, 18032267258,
  18009017215, 17985067442, 17960416825, 17935064343, 17909008747, 17882248716, 17854782860, 17826609716, 17797727918, 17768135850,
  17737831816, 17706814040, 17675080928, 17642630672, 17609460976, 17575569874, 17540955211, 17505614563, 17469545724, 17432746041,
  17395213155, 17356944153, 17317936307, 17278186688, 17237692230, 17196449769, 17154455977, 17111707357, 17068200293, 17023931015,
  16978895593, 16933089945, 16886509773, 16839150779, 16791008275, 16742077361, 16692352920, 16641829597, 16590501785, 16538363615,
  16485408927, 16431631259, 16377023820, 16321579552, 16265290899, 16208149886, 16150148086, 16091276570, 16031525857, 15970885859,
  15909345808, 15846894206, 15783518635, 15719205688, 15653940815, 15587708120, 15520490116, 15452267362, 15383018014, 15312717161,
  15241335106, 15169477403, 15097151974, 15024345440, 14951038817, 14877240046, 14802946246, 14728248113, 14652971346, 14577196232,
  14500919758, 14424138872, 14346850478, 14269051439, 14190738572, 14111908652, 14032552503, 13952672713, 13872265914, 13791328688,
  13709857568, 13627849035, 13545293326, 13462193014, 13378544418, 13294343812, 13209587388, 13124264823, 13038378678, 12951924987,
  12864899696, 12777298696, 12689117812, 12600352800, 12510999344, 12421046131, 12330495633, 12239343312, 12147584549, 12055214644,
  11962228816, 11868709971, 11774726487, 11680097026, 11584831200, 11488908730, 11392324116, 11295087144, 11197176727, 11098587072,
  10999407295, 10899536204, 10798967618, 10697695261, 10595712695, 10493013365, 10389590594, 10285454679, 10180581457, 10074963807,
  9968594413, 9861483830, 9753606377, 9644954265, 9535538202, 9425331250, 9314382602, 9202645399, 9090091385, 8976711555,
  8862496631, 8747437117, 8631544123, 8514786738, 8397154680, 8278637409, 8159224044, 8038925897, 7917708954, 7795561358,
  7672470921, 7548459385, 7423497600, 7297520183, 7170567682, 7042613625, 6913620897, 6783615357, 6652536845, 6520420785,
  6387192782, 6252874037, 6117435758, 5980857122, 5843122219, 5704206776, 5564085316, 5422738942, 5280144019, 5136276047,
  4991111302, 4844617473, 4696790524, 4547575124, 4396939444, 4244849926, 4091270836, 3936163979, 3779489575, 3621204069,
  3461262036, 3299614137, 3136218926, 2971004539, 2803909178, 2634865814, 2463800925, 2290633822, 2115276080, 1937629137,
  1757587433, 1575019873, 1389785492, 1201722188, 1010640375, 816317532, 618481999, 416801998, 210857062, 0]

private def eVec130 : List Nat :=
[0, 10856549, 21664788, 32424361, 43134917, 53796107, 64407588, 74969020, 85480066, 95940396,
  106349682, 116707599, 127013830, 137268058, 147469972, 157619265, 167715632, 177758775, 187748398, 197684209,
  207565921, 217393249, 227165915, 236883641, 246546156, 256153192, 265704485, 275199772, 284638799, 294021311,
  303347059, 312615799, 321827288, 330981288, 340077565, 349115888, 358096030, 367017769, 375880884, 384685159,
  393430382, 402116344, 410742839, 419309667, 427816628, 436263528, 444650175, 452976383, 461241966, 469446744,
  477590539, 485673177, 493694488, 501654304, 509552461, 517388798, 525163159, 532875389, 540525336, 548112855,
  555637799, 563100028, 570499405, 577835796, 585109075, 592319123, 599465822, 606549065, 613568746, 620524767,
  627417034, 634245459, 641009959, 647710455, 654346875, 660919150, 667427216, 673871015, 680250493, 686565601,
  692816294, 699002532, 705124278, 711181502, 717174176, 723102277, 728965787, 734764691, 740498977, 746168641,
  751773679, 757314092, 762789885, 768201066, 773547650, 778829650, 784047088, 789199985, 794288370, 799312271,
  804271722, 809166760, 813997425, 818763760, 823465811, 828103627, 832677261, 837186769, 841632208, 846013640,
  850331130, 854584743, 858774550, 862900622, 866963036, 870961868, 874897199, 878769112, 882577691, 886323025,
  890005203, 893624318, 897180465, 900673740, 904104244, 907472076, 910777342, 914020146, 917200597, 920318804,
  923374879, 926368935, 929301090, 932171459, 934980163, 937727323, 940413062, 943037504, 945600777, 948103008,
  950544328, 952924867, 955244759, 957504138, 959703141, 961841905, 963920569, 965939273, 967898160, 969797372,
  971637055, 973417354, 975138417, 976800391, 978403426, 979947673, 981433285, 982860414, 984229214, 985539841,
  986792451, 987987202, 989124253, 990203761, 991225889, 992190797, 993098647, 993949603, 994743828, 995481488,
  996162748, 996787775, 997356735, 997869797, 998327130, 998728902, 999075285, 999366448, 999602564, 999783804,
  999910341, 999982348, 1000000000, 999963470, 999872934, 999728566, 999530544, 999279043, 998974240, 998616312,
  998205438, 997741795, 997225789, 996657824, 996038298, 995367609, 994646150, 993874312, 993052481, 992181043,
  991260379, 990290869, 989272886, 988206806, 987092996, 985931826, 984723658, 983468855, 982167775, 980820774,
  979428205, 977990420, 976507765, 974980586, 973409225, 971794023, 970135316, 968433439, 966688724, 964901502,
  963072098, 961200837, 959288041, 957334030, 955339120, 953303627, 951227863, 949112136, 946956756, 944762026,
  942528249, 940255726, 937944755, 935595632, 933208649, 930784099, 928322270, 925823449, 923287921, 920715967,
  918107869, 915463904, 912784347, 910069474, 907319555, 904534860, 901715657, 898862211, 895974785, 893053641,
  890099038, 887111234, 884090484, 881037041, 877951157, 874833081, 871683061, 868501344, 865288172, 862043787,
  858768430, 855462339, 852125750, 848758898, 845362016, 841935335, 838479083, 834993489, 831478778, 827935174,
  824362900, 820762175, 817133219, 813476249, 809791480, 806079127, 802339401, 798572513, 794778672, 790958085,
  787110958, 783237495, 779337899, 775412371, 771461110, 767484314, 763482180, 759454902, 755402674, 751325688,
  747224134, 743098201, 738948078, 734773949, 730575999, 726354413, 722109371, 717841054, 713549641, 709235310,
  704898236, 700538596, 696156562, 691752307, 687326002, 682877816, 678407918, 673916475, 669403652, 664869614,
  660314523, 655738543, 651141834, 646524555, 641886864, 637228918, 632550874, 627852885, 623135106, 618397688,
  613640783, 608883878, 604126973, 599370068, 594613163, 589856258, 585099353, 580342448, 575585543, 570828638,
  566071733, 561314828, 556557923, 551801018, 547044113, 542287208, 537530303, 532773398, 528016493, 523259588,
  518502683, 513745778, 508988873, 504231968, 499475063, 494718158, 489961253, 485204348, 480447443, 475690538,
  470933633, 466176728, 461419823, 456662918, 451906013, 447149108, 442392203, 437635298, 432878393, 428121488,
  423364583, 418607678, 413850773, 409093868, 404336963, 399580058, 394823153, 390066248, 385309343, 380552438,
  375795533, 371038628, 366281723, 361524818, 356767913, 352011008, 347254103, 342497198, 337740293, 332983388,
  328226483, 323469578, 318712673, 313955768, 309198863, 304441958, 299685053, 294928148, 290171243, 285414338,
  280657433, 275900528, 271143623, 266386718, 261629813, 256872908, 252116003, 247359098, 242602193, 237845288,
  233088383, 228331478, 223574573, 218817668, 214060763, 209303858, 204546953, 199790048, 195033143, 190276238,
  185519333, 180762428, 176005522, 171248616, 166491710, 161734804, 156977898, 152220992, 147464086, 142707180,
  137950274, 133193368, 128436462, 123679556, 118922650, 114165744, 109408838, 104651932, 99895026, 95138120,
  90381214, 85624308, 80867402, 76110496, 71353590, 66596684, 61839778, 57082872, 52325966, 47569060,
  42812154, 38055248, 33298342, 28541436, 23784530, 19027624, 14270718, 9513812, 4756906, 0]

private def u130 : List Nat :=
[0, 162429151, 324138983, 485129536, 645400849, 804952960, 963785909, 1121899735, 1279294479, 1435970180,
  1591926878, 1747164613, 1901683424, 2055483351, 2208564433, 2360926708, 2512570215, 2663494990, 2813701069, 2963188488,
  3111957280, 3260007479, 3407339116, 3553952221, 3699846823, 3845022948, 3989480620, 4133219862, 4276240694, 4418543134,
  4560127197, 4700992895, 4841140237, 4980569229, 5119279874, 5257272171, 5394546114, 5531101695, 5666938901, 5802057714,
  5936458111, 6070140064, 6203103541, 6335348502, 6466874903, 6597682692, 6727771812, 6857142198, 6985793778, 7113726472,
  7240940191, 7367434839, 7493210309, 7618266487, 7742603244, 7866220443, 7989117936, 8111295562, 8232753146, 8353490499,
  8473507417, 8592803680, 8711379050, 8829233306, 8946366246, 9062777686, 9178467457, 9293435407, 9407681399, 9521205318,
  9634007057, 9746086526, 9857443649, 9968078364, 10077990622, 10187180388, 10295647640, 10403392368, 10510414574, 10616714271,
  10722291485, 10827146252, 10931278618, 11034688640, 11137376384, 11239341927, 11340585353, 11441106756, 11540906238, 11639983909,
  11738339886, 11835974295, 11932887267, 12029078940, 12124549459, 12219298974, 12313327642, 12406635623, 12499223083, 12591090192,
  12682237124, 12772664057, 12862371173, 12951358662, 13039626725, 13127175566, 13214005389, 13300116400, 13385508805, 13470182811,
  13554138623, 13637376446, 13719896490, 13801698963, 13882784071, 13963152017, 14042803003, 14121737226, 14199954880, 14277456157,
  14354241244, 14430310324, 14505663576, 14580301172, 14654223281, 14727430065, 14799921681, 14871698278, 14942760002, 15013106992,
  15082739379, 15151657286, 15219860826, 15287350103, 15354125213, 15420186241, 15485533261, 15550166335, 15614085515, 15677290842,
  15739782343, 15801560032, 15862623910, 15922973965, 15982610171, 16041532485, 16099740850, 16157235192, 16214015419, 16270081422,
  16325433073, 16380070228, 16433992720, 16487200364, 16539692952, 16591470255, 16642532021, 16692877975, 16742507817, 16791421221,
  16839617835, 16887097280, 16933859147, 16979902999, 17025228367, 17069834751, 17113721618, 17156888398, 17199334485, 17241059234,
  17282061961, 17322341938, 17361898395, 17400730514, 17438837430, 17476218226, 17512871932, 17548797518, 17583993896, 17618459912,
  17652194343, 17685195893, 17717463188, 17748994769, 17779789084, 17809844483, 17839159204, 17867731365, 17895558950, 17922639790,
  17948971540, 17974551645, 17999382228, 18023465457, 18046803381, 18069397885, 18091250902, 18112364328, 18132740742, 18152381363,
  18171288016, 18189462492, 18206906542, 18223621881, 18239610186, 18254873097, 18269412217, 18283229066, 18296325172, 18308702024,
  18320361076, 18331303742, 18341531399, 18351045337, 18359846858, 18367937224, 18375317660, 18381989351, 18387953394, 18393210897,
  18397762929, 18401610520, 18404754660, 18407196300, 18408936351, 18409975682, 18410315071, 18409955307, 18408897138, 18407141273,
  18404688376, 18401539072, 18397694618, 18393156787, 18387925943, 18382002522, 18375386801, 18368079012, 18360079460, 18351388286,
  18342005585, 18331932137, 18321167938, 18309712936, 18297567031, 18284730075, 18271201870, 18256982168, 18242070803, 18226467424,
  18210171628, 18193182958, 18175501042, 18157125314, 18138055153, 18118290023, 18097829187, 18076672291, 18054818623, 18032267260,
  18009017217, 17985067444, 17960416827, 17935064345, 17909008749, 17882248718, 17854782862, 17826609718, 17797727920, 17768135852,
  17737831818, 17706814042, 17675080930, 17642630674, 17609460978, 17575569876, 17540955213, 17505614565, 17469545726, 17432746043,
  17395213157, 17356944155, 17317936309, 17278186690, 17237692232, 17196449771, 17154455979, 17111707359, 17068200295, 17023931017,
  16978895595, 16933089947, 16886509775, 16839150781, 16791008277, 16742077363, 16692352922, 16641829599, 16590501787, 16538363617,
  16485408929, 16431631261, 16377023822, 16321579554, 16265290901, 16208149888, 16150148088, 16091276572, 16031525859, 15970885861,
  15909345810, 15846894208, 15783518637, 15719205690, 15653940817, 15587708122, 15520490118, 15452267364, 15383018016, 15312717163,
  15241335108, 15169477405, 15097151976, 15024345442, 14951038819, 14877240048, 14802946248, 14728248115, 14652971348, 14577196234,
  14500919760, 14424138874, 14346850480, 14269051441, 14190738574, 14111908654, 14032552505, 13952672715, 13872265916, 13791328690,
  13709857570, 13627849037, 13545293328, 13462193016, 13378544419, 13294343813, 13209587389, 13124264824, 13038378679, 12951924988,
  12864899697, 12777298697, 12689117813, 12600352801, 12510999345, 12421046132, 12330495634, 12239343313, 12147584550, 12055214645,
  11962228817, 11868709972, 11774726488, 11680097027, 11584831201, 11488908731, 11392324117, 11295087145, 11197176728, 11098587073,
  10999407296, 10899536205, 10798967619, 10697695262, 10595712696, 10493013366, 10389590595, 10285454680, 10180581458, 10074963808,
  9968594414, 9861483831, 9753606378, 9644954266, 9535538203, 9425331251, 9314382603, 9202645400, 9090091386, 8976711556,
  8862496632, 8747437118, 8631544124, 8514786739, 8397154681, 8278637410, 8159224045, 8038925898, 7917708955, 7795561359,
  7672470922, 7548459386, 7423497601, 7297520184, 7170567683, 7042613626, 6913620898, 6783615358, 6652536846, 6520420786,
  6387192783, 6252874038, 6117435759, 5980857123, 5843122220, 5704206777, 5564085317, 5422738943, 5280144020, 5136276048,
  4991111303, 4844617474, 4696790525, 4547575125, 4396939445, 4244849927, 4091270837, 3936163980, 3779489576, 3621204070,
  3461262037, 3299614138, 3136218927, 2971004540, 2803909179, 2634865815, 2463800926, 2290633823, 2115276081, 1937629138,
  1757587434, 1575019874, 1389785493, 1201722189, 1010640376, 816317533, 618482000, 416801999, 210857063, 0]

private def c172_m0 : List Nat :=
[0, 134410146, 268229893, 401459366, 534098689, 666147986, 797607381, 928476996, 1058756953, 1188447372,
  1317548374, 1446060077, 1573982598, 1701316052, 1828060553, 1954216214, 2079783144, 2204761451, 2329151242, 2452952622,
  2576165701, 2698790586, 2820827379, 2942276181, 3063137087, 3183410191, 3303095581, 3422193341, 3540703556, 3658626304,
  3775961660, 3892709693, 4008870468, 4124444045, 4239430477, 4353829814, 4467642100, 4580867372, 4693505662, 4805556996,
  4917021394, 5027898869, 5138189428, 5247893071, 5357009792, 5465539580, 5573482414, 5680838267, 5787607104, 5893788880,
  5999383544, 6104391035, 6208811283, 6312644210, 6415889726, 6518547735, 6620618128, 6722100788, 6822995585, 6923302382,
  7023021029, 7122151364, 7220693214, 7318646394, 7416010705, 7512785938, 7608971868, 7704568258, 7799574856, 7893991397,
  7987817599, 8081053167, 8173697789, 8265751137, 8357212866, 8448082612, 8538359996, 8628044618, 8717136059, 8805633881,
  8893537625, 8980846812, 9067560938, 9153679478, 9239201882, 9324127575, 9408455955, 9492186393, 9575318233, 9657850787,
  9739783337, 9821115131, 9901845384, 9981973274, 10061497940, 10140418481, 10218733952, 10296443361, 10373545669, 10450039782,
  10525924550, 10601198762, 10675861137, 10749910322, 10823344880, 10896163282, 10968363891, 11039944942, 11110907803, 11181253823,
  11250984334, 11320100650, 11388604425, 11456497461, 11523781002, 11590456274, 11656524460, 11721986750, 11786844317, 11851098315,
  11914749882, 11977800112, 12040250106, 12102100948, 12163353704, 12224009423, 12284069109, 12343533721, 12402404255, 12460681741,
  12518367084, 12575461144, 12631964872, 12687879174, 12743204964, 12797943278, 12852094937, 12905660717, 12958641404, 13011037821,
  13062850716, 13114080820, 13164728843, 13214795478, 13264281398, 13313187289, 13361513816, 13409261597, 13456431230, 13503023324,
  13549038470, 13594477301, 13639340368, 13683628110, 13727341008, 13770479524, 13813044645, 13855036338, 13896455037, 13937301157,
  13977575093, 14017277218, 14056407885, 14094967428, 14132956159, 14170374334, 14207222225, 14243500080, 14279208128, 14314346575,
  14348915606, 14382915348, 14416345943, 14449207509, 14481500143, 14513223918, 14544378848, 14574964961, 14604982262, 14634430733,
  14663310330, 14691620988, 14719362615, 14746535096, 14773138250, 14799171912, 14824635892, 14849529973, 14873853912, 14897607441,
  14920790774, 14943404522, 14965448238, 14986921533, 15007823903, 15028154815, 15047913796, 15067100252, 15085713560, 15103753618,
  15121219736, 15138111193, 15154427235, 15170167075, 15185329892, 15199914832, 15213921105, 15227347785, 15240193910, 15252458481,
  15264140567, 15275239092, 15285752941, 15295681068, 15305022277, 15313775664, 15321940057, 15329514128, 15336496504, 15342885766,
  15348680447, 15353879154, 15358480322, 15362482335, 15365883526, 15368682174, 15370876632, 15372465067, 15373445587, 15373816239,
  15373575209, 15372720523, 15371249838, 15369161062, 15366451960, 15363120093, 15359163188, 15354578635, 15349364045, 15343516610,
  15337033661, 15329912377, 15322149833, 15313743028, 15304688837, 15294984004, 15284625183, 15273608910, 15261931597, 15249589540,
  15236578868, 15222895709, 15208535891, 15193495081, 15177768775, 15161352289, 15144240741, 15126429048, 15107911902, 15088683760,
  15068738826, 15048071094, 15026674175, 15004541357, 14981665576, 14958039381, 14933654894, 14908503766, 14882577122, 14855865523,
  14828358819, 14800046098, 14770915562, 14740954376, 14710148475, 14678482285, 14645938374, 14612496923, 14578134092, 14543386896,
  14508253631, 14472732565, 14436821958, 14400581649, 14364038884, 14327099241, 14289760918, 14252017827, 14213872392, 14175322754,
  14136367032, 14097003327, 14057225330, 14017035493, 13976431856, 13935412436, 13893975232, 13852113699, 13809821207, 13767104798,
  13723971599, 13680400999, 13636386139, 13591943566, 13547066389, 13501757146, 13456037528, 13409871759, 13363252695, 13316182828,
  13268669585, 13220700761, 13172273926, 13123386612, 13074036341, 13024220593, 12973941922, 12923197780, 12871980413, 12820287165,
  12768120624, 12715478101, 12662367517, 12608775489, 12554683031, 12500098081, 12445017756, 12389532748, 12333468754, 12276906058,
  12219841644, 12162272457, 12104195398, 12045607326, 11986505056, 11926885359, 11866739056, 11806068732, 11744871015, 11683142484,
  11620879668, 11558079045, 11494730848, 11430837646, 11366395754, 11301401443, 11235850901, 11169733801, 11103052699, 11035803627,
  10967982524, 10899585278, 10830607710, 10761045571, 10690894541, 10620143300, 10548794318, 10476843051, 10404284875, 10331115085,
  10257328894, 10183009203, 10108224385, 10032793095, 9956724941, 9879999637, 9802611677, 9724570842, 9645856038, 9566461465,
  9486476233, 9405799143, 9324424007, 9242344542, 9159554303, 9076046727, 8991815128, 8906869797, 8821186563, 8734758295,
  8647577669, 8559655231, 8470965292, 8381500052, 8291270209, 8200248816, 8108485056, 8015932058, 7922561557, 7828364535,
  7733331703, 7637453553, 7540741182, 7443163666, 7344710710, 7245371759, 7145135918, 7044014484, 6941973427, 6839000875,
  6735084623, 6630246395, 6524457022, 6417651103, 6309869166, 6201084718, 6091260622, 5980422715, 5868510812, 5755560313,
  5641496797, 5526341436, 5410065411, 5292647867, 5174072863, 5054316091, 4933352038, 4811161768, 4687721606, 4563007009,
  4436994207, 4309650839, 4180972816, 4050904750, 3919414752, 3786469196, 3652032278, 3516065724, 3378529670, 3239380468,
  3098572590, 2956056585, 2811790880, 2665703471, 2517732402, 2367810465, 2215863934, 2061811883, 1905565611, 1747026231,
  1586087792, 1422618723, 1256477461, 1087501136, 915499140, 740247519, 561472465, 378838617, 191918347, 0]

private def c172_out : List Nat :=
[0, 134408954, 268227517, 401455813, 534093966, 666142101, 797600341, 928468808, 1058747624, 1188436910,
  1317536786, 1446047370, 1573968779, 1701301129, 1828044534, 1954199105, 2079764953, 2204742186, 2329130910, 2452931231,
  2576143258, 2698767098, 2820802854, 2942250626, 3063110510, 3183382599, 3303066981, 3422163742, 3540672964, 3658594727,
  3775929106, 3892676170, 4008835983, 4124408605, 4239394091, 4353792489, 4467603843, 4580828191, 4693465565, 4805515991,
  4916979488, 5027856070, 5138145743, 5247848508, 5356964359, 5465493284, 5573435263, 5680790269, 5787558266, 5893739211,
  5999333051, 6104339725, 6208759164, 6312591289, 6415836012, 6518493235, 6620562850, 6722044739, 6822938774, 6923244816,
  7022962715, 7122092310, 7220633428, 7318585884, 7415949479, 7512724003, 7608909232, 7704504928, 7799510840, 7893926703,
  7987752235, 8080987141, 8173631108, 8265683809, 8357144898, 8448014013, 8538290773, 8627974778, 8717065610, 8805562831,
  8893465982, 8980774583, 9067488131, 9153606100, 9239127941, 9324053078, 9408380910, 9492110808, 9575242115, 9657774144,
  9739706176, 9821037461, 9901767212, 9981894608, 10061418787, 10140338848, 10218653846, 10296362791, 10373464642, 10449958306,
  10525842633, 10601116410, 10675778358, 10749827124, 10823261270, 10896079267, 10968279479, 11039860141, 11110822620, 11181168266,
  11250898410, 11320014366, 11388517788, 11456410479, 11523693682, 11590368622, 11656436483, 11721898455, 11786755711, 11851009406,
  11914660676, 11977710616, 12040160327, 12102010893, 12163263380, 12223918837, 12283978267, 12343442630, 12402312921, 12460590171,
  12518275285, 12575369122, 12631872634, 12687786725, 12743112311, 12797850427, 12852001895, 12905567491, 12958547999, 13010944243,
  13062756972, 13113986915, 13164634784, 13214701270, 13264187048, 13313092803, 13361419200, 13409166857, 13456336372, 13502928354,
  13548943393, 13594382123, 13639245095, 13683532747, 13727245561, 13770383999, 13812949047, 13854940673, 13896359311, 13937205375,
  13977479260, 14017181340, 14056311968, 14094871477, 14132860179, 14170278331, 14207126203, 14243404045, 14279112085, 14314250530,
  14348819564, 14382819314, 14416249921, 14449111505, 14481404161, 14513127964, 14544282927, 14574869078, 14604886422, 14634334940,
  14663214590, 14691525305, 14719266994, 14746439542, 14773042768, 14799076507, 14824540568, 14849434735, 14873758765, 14897512389,
  14920695821, 14943309673, 14965353498, 14986826906, 15007729394, 15028060428, 15047819535, 15067006122, 15085619565, 15103659762,
  15121126024, 15138017629, 15154333824, 15170073821, 15185236799, 15199821904, 15213828346, 15227255200, 15240101503, 15252366257,
  15264048529, 15275147244, 15285661288, 15295589614, 15304931025, 15313684618, 15321849221, 15329423506, 15336406100, 15342795584,
  15348590491, 15353789428, 15358390829, 15362393080, 15365794512, 15368593404, 15370788111, 15372376798, 15373357573, 15373728484,
  15373487717, 15372633298, 15371162884, 15369074382, 15366365557, 15363033971, 15359077351, 15354493086, 15349278788, 15343431648,
  15336948997, 15329828015, 15322065776, 15313659279, 15304605400, 15294900882, 15284542380, 15273526429, 15261849442, 15249507714,
  15236497374, 15222814550, 15208455070, 15193414601, 15177688640, 15161272501, 15144161304, 15126349965, 15107833176, 15088605394,
  15068660823, 15047993457, 15026596907, 15004464461, 14981589055, 14957963238, 14933579131, 14908428386, 14882502128, 14855790918,
  14828284607, 14799972281, 14770842144, 14740881359, 14710075862, 14678410079, 14645866577, 14612425538, 14578063122, 14543316341,
  14508183491, 14472662840, 14436752648, 14400512754, 14363970404, 14327031176, 14289693268, 14251950592, 14213805572, 14175256349,
  14136301042, 14096937752, 14057160170, 14016970748, 13976367526, 13935348521, 13893911732, 13852050614, 13809758537, 13767042543,
  13723909759, 13680339574, 13636325129, 13591882971, 13547006209, 13501697381, 13455978178, 13409812824, 13363194175, 13316124723,
  13268611895, 13220643486, 13172217066, 13123330167, 13073980311, 13024164978, 12973886722, 12923142995, 12871926043, 12820233210,
  12768067084, 12715424976, 12662314807, 12608723194, 12554631151, 12500046616, 12444966706, 12389482113, 12333418534, 12276856253,
  12219792254, 12162223482, 12104146838, 12045559181, 11986457326, 11926838044, 11866692156, 11806022247, 11744824945, 11683096829,
  11620834428, 11558034220, 11494686438, 11430793651, 11366352175, 11301358279, 11235808152, 11169691467, 11103010780, 11035762123,
  10967941435, 10899544604, 10830567451, 10761005727, 10690855112, 10620104287, 10548755720, 10476804868, 10404247107, 10331077732,
  10257291956, 10182972680, 10108188277, 10032757402, 9956689663, 9879964774, 9802577229, 9724536809, 9645822420, 9566428262,
  9486443445, 9405766770, 9324392049, 9242312999, 9159523175, 9076016014, 8991784830, 8906839914, 8821157095, 8734729242,
  8647549031, 8559627008, 8470937484, 8381472659, 8291243232, 8200222254, 8108458909, 8015906327, 7922536241, 7828339634,
  7733307217, 7637429482, 7540717526, 7443140425, 7344687884, 7245349348, 7145113922, 7043992903, 6941952262, 6838980125,
  6735064288, 6630226475, 6524437517, 6417632013, 6309850491, 6201066458, 6091242777, 5980405285, 5868493797, 5755543713,
  5641480612, 5526325666, 5410050056, 5292632927, 5174058338, 5054301981, 4933338343, 4811148488, 4687708741, 4562994559,
  4436982172, 4309639219, 4180961611, 4050893960, 3919404377, 3786459236, 3652022733, 3516056594, 3378520955, 3239372168,
  3098564705, 2956049115, 2811783825, 2665696831, 2517726177, 2367804655, 2215858539, 2061806903, 1905561046, 1747022081,
  1586084057, 1422615403, 1256474556, 1087498646, 915497065, 740245859, 561471220, 378837787, 191917932, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 449 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 319 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 84401346 85055620 1000000 tailC_130_1024 319 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 193558746379 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    193558746379 * 654274 ^ 60 ≤ 2 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 449, (runPrimalTours 449 130 1024 60 (gsInitList180 449)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 449) (b := 130) (epsP := 1024) (s_sub_b := 319) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 84401346) (bp := 85055620) (p := 654274) (q := 1000000)
    (D := 1000000000) (A := 193558746379) (B := 2) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 449 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 277) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 449 172 44000 8 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 277) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 449 172 44000 22 u130 = c172_out := by
  have ha0 : runPrimalTours 449 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 449 172 44000 22 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 449 172 44000 t u130) (show (22 : Nat) = 14 + 8 from rfl)).trans
      ((runPrimalTours_add 449 172 44000 14 8 u130).trans
        ((congrArg (runPrimalTours 449 172 44000 8) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 449 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 449 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 134408952 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 449 W14_D_FIN W14_EPS_172 (runCone 449 w14OuterCone c172_out) = 134408952 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 134408952 D24 (549102 * 549102) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 449 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 449 449 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 449 449 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 449, (gsSchedUQ24_180 449 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 449 w14OuterStages = (runPrimalTours 449 172 W14_EPS_172 22 (runPrimalTours 449 130 W14_EPS_PRE 60 (gsInitList180 449))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 449 w14OuterStages = (runPrimalTours 449 172 44000 22 (runPrimalTours 449 130 1024 60 (gsInitList180 449))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 22 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 449 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 449) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 449) (le_refl 449)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 449) (le_refl 449)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 134408952 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 449 W14_D_FIN W14_EPS_172
            (runCone 449 w14OuterCone (gsSchedUQ24_180 449 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 449 W14_D_FIN W14_EPS_172 (runCone 449 w14OuterCone c172_out) := hmono_n
      _ = 134408952 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((134408952 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((549102 * 549102 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
