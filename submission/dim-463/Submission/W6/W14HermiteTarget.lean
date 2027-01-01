import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 463` Hermite Multiplier (`gamma = 620103 / 10000 = 62.010300`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x26` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `138489171` (`gamma_exact = 62.010202 <= 62.010300`).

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
def W14_GAMMA_NUM : Nat := 620103
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 26 W14_EPS_172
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
[0, 1166960256, 2328868736, 3485725440, 4637530368, 5784283520, 6925984896, 8062634496, 9194232320, 10320778368,
  11442272640, 12558715136, 13670105856, 14776444800, 15877731968, 16973967360, 18065150976, 19151282816, 20232362880, 21308391168,
  22379367680, 23445292416, 24506165376, 25561986560, 26612755968, 27658473600, 28699139456, 29734753536, 30765315840, 31790826368,
  32811285120, 33826692096, 34837047296, 35842350720, 36842602368, 37837802240, 38827950336, 39813046656, 40793091200, 41768083968,
  42738024960, 43702914176, 44662751616, 45617537280, 46567271168, 47511953280, 48451583616, 49386162176, 50315688960, 51240163968,
  52159587200, 53073958656, 53983278336, 54887546240, 55786762368, 56680926720, 57570039296, 58454100096, 59333109120, 60207066368,
  61075971840, 61939825536, 62798627456, 63652377600, 64501075968, 65344722560, 66183317376, 67016860416, 67845351680, 68668791168,
  69487178880, 70300514816, 71108798976, 71912031360, 72710211968, 73503340800, 74291417856, 75074443136, 75852416640, 76625338368,
  77393208320, 78156026496, 78913792896, 79666507520, 80414170368, 81156781440, 81894340736, 82626848256, 83354304000, 84076707968,
  84794060160, 85506360576, 86213609216, 86915806080, 87612951168, 88305044480, 88992086016, 89674075776, 90351013760, 91022899968,
  91689734400, 92351517056, 93008247936, 93659927040, 94306554368, 94948129920, 95584653696, 96216125696, 96842545920, 97463914368,
  98080231040, 98691495936, 99297709056, 99898870400, 100494979968, 101086037760, 101672043776, 102252998016, 102828900480, 103399751168,
  103965550080, 104526297216, 105081992576, 105632636160, 106178227968, 106718768000, 107254256256, 107784692736, 108310077440, 108830410368,
  109345691520, 109855920896, 110361098496, 110861224320, 111356298368, 111846320640, 112331291136, 112811209856, 113286076800, 113755891968,
  114220655360, 114680366976, 115135026816, 115584634880, 116029191168, 116468695680, 116903148416, 117332549376, 117756898560, 118176195968,
  118590441600, 118999635456, 119403777536, 119802867840, 120196906368, 120585893120, 120969828096, 121348711296, 121722542720, 122091322368,
  122455050240, 122813726336, 123167350656, 123515923200, 123859443968, 124197912960, 124531330176, 124859695616, 125183009280, 125501271168,
  125814481280, 126122639616, 126425746176, 126723800960, 127016803968, 127304755200, 127587654656, 127865502336, 128138298240, 128406042368,
  128668734720, 128926375296, 129178964096, 129426501120, 129668986368, 129906419840, 130138801536, 130366131456, 130588409600, 130805635968,
  131017810560, 131224933376, 131427004416, 131624023680, 131815991168, 132002906880, 132184770816, 132361582976, 132533343360, 132700051968,
  132861708800, 133018313856, 133169867136, 133316368640, 133457818368, 133594216320, 133725562496, 133851856896, 133973099520, 134089290368,
  134200429440, 134306516736, 134407552256, 134503536000, 134594467968, 134680348160, 134761176576, 134836953216, 134907678080, 134973351168,
  135033972480, 135089542016, 135140059776, 135185525760, 135225939968, 135261302400, 135291613056, 135316871936, 135337079040, 135352234368,
  135362337920, 135367389696, 135367389696, 135362337920, 135352234368, 135337079040, 135316871936, 135291613056, 135261302400, 135225939968,
  135185525760, 135140059776, 135089542016, 135033972480, 134973351168, 134907678080, 134836953216, 134761176576, 134680348160, 134594467968,
  134503536000, 134407552256, 134306516736, 134200429440, 134089290368, 133973099520, 133851856896, 133725562496, 133594216320, 133457818368,
  133316368640, 133169867136, 133018313856, 132861708800, 132700051968, 132533343360, 132361582976, 132184770816, 132002906880, 131815991168,
  131624023680, 131427004416, 131224933376, 131017810560, 130805635968, 130588409600, 130366131456, 130138801536, 129906419840, 129668986368,
  129426501120, 129178964096, 128926375296, 128668734720, 128406042368, 128138298240, 127865502336, 127587654656, 127304755200, 127016803968,
  126723800960, 126425746176, 126122639616, 125814481280, 125501271168, 125183009280, 124859695616, 124531330176, 124197912960, 123859443968,
  123515923200, 123167350656, 122813726336, 122455050240, 122091322368, 121722542720, 121348711296, 120969828096, 120585893120, 120196906368,
  119802867840, 119403777536, 118999635456, 118590441600, 118176195968, 117756898560, 117332549376, 116903148416, 116468695680, 116029191168,
  115584634880, 115135026816, 114680366976, 114220655360, 113755891968, 113286076800, 112811209856, 112331291136, 111846320640, 111356298368,
  110861224320, 110361098496, 109855920896, 109345691520, 108830410368, 108310077440, 107784692736, 107254256256, 106718768000, 106178227968,
  105632636160, 105081992576, 104526297216, 103965550080, 103399751168, 102828900480, 102252998016, 101672043776, 101086037760, 100494979968,
  99898870400, 99297709056, 98691495936, 98080231040, 97463914368, 96842545920, 96216125696, 95584653696, 94948129920, 94306554368,
  93659927040, 93008247936, 92351517056, 91689734400, 91022899968, 90351013760, 89674075776, 88992086016, 88305044480, 87612951168,
  86915806080, 86213609216, 85506360576, 84794060160, 84076707968, 83354304000, 82626848256, 81894340736, 81156781440, 80414170368,
  79666507520, 78913792896, 78156026496, 77393208320, 76625338368, 75852416640, 75074443136, 74291417856, 73503340800, 72710211968,
  71912031360, 71108798976, 70300514816, 69487178880, 68668791168, 67845351680, 67016860416, 66183317376, 65344722560, 64501075968,
  63652377600, 62798627456, 61939825536, 61075971840, 60207066368, 59333109120, 58454100096, 57570039296, 56680926720, 55786762368,
  54887546240, 53983278336, 53073958656, 52159587200, 51240163968, 50315688960, 49386162176, 48451583616, 47511953280, 46567271168,
  45617537280, 44662751616, 43702914176, 42738024960, 41768083968, 40793091200, 39813046656, 38827950336, 37837802240, 36842602368,
  35842350720, 34837047296, 33826692096, 32811285120, 31790826368, 30765315840, 29734753536, 28699139456, 27658473600, 26612755968,
  25561986560, 24506165376, 23445292416, 22379367680, 21308391168, 20232362880, 19151282816, 18065150976, 16973967360, 15877731968,
  14776444800, 13670105856, 12558715136, 11442272640, 10320778368, 9194232320, 8062634496, 6925984896, 5784283520, 4637530368,
  3485725440, 2328868736, 1166960256, 0]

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
[0, 167428511, 334137261, 500126275, 665395578, 829945198, 993775163, 1156885502, 1319276246, 1480947426,
  1641899075, 1802131227, 1961643916, 2120437177, 2278511047, 2435865562, 2592500760, 2748416678, 2903613356, 3058090832,
  3211849146, 3364888337, 3517208446, 3668809512, 3819691575, 3969854675, 4119298852, 4268024145, 4416030592, 4563318233,
  4709887105, 4855737245, 5000868689, 5145281473, 5288975631, 5431951195, 5574208197, 5715746667, 5856566634, 5996668124,
  6136051161, 6274715768, 6412661965, 6549889770, 6686399198, 6822190261, 6957262968, 7091617325, 7225253335, 7358170997,
  7490370306, 7621851253, 7752613824, 7882658002, 8011983764, 8140591082, 8268479924, 8395650250, 8522102016, 8647835170,
  8772849655, 8897145406, 9020722351, 9143580410, 9265719494, 9387139507, 9507840342, 9627821884, 9747084006, 9865626570,
  9983449428, 10100552419, 10216935368, 10332598086, 10447540369, 10561761997, 10675262732, 10788042353, 10900100658, 11011437463,
  11122052600, 11231945915, 11341117272, 11449566556, 11557293661, 11664298496, 11770580985, 11876141065, 11980978689, 12085093821,
  12188486438, 12291156531, 12393104102, 12494329165, 12594831744, 12694611876, 12793669607, 12892004994, 12989618104, 13086509012,
  13182677803, 13278124571, 13372849418, 13466852454, 13560133797, 13652693571, 13744531908, 13835648946, 13926044830, 14015719710,
  14104673743, 14192907089, 14280419914, 14367212388, 14453284685, 14538636983, 14623269464, 14707182318, 14790375746, 14872849952,
  14954605140, 15035641517, 15115959287, 15195558658, 15274439835, 15352603023, 15430048432, 15506776270, 15582786743, 15658080055,
  15732656406, 15806515994, 15879659013, 15952085655, 16023796107, 16094790553, 16165069170, 16234632132, 16303479606, 16371611755,
  16439028736, 16505730698, 16571717787, 16636990142, 16701547894, 16765391166, 16828520071, 16890934714, 16952635189, 17013621582,
  17073893967, 17133452407, 17192296953, 17250427645, 17307844511, 17364547565, 17420536808, 17475812228, 17530373799, 17584221479,
  17637355209, 17689774916, 17741480508, 17792471876, 17842748893, 17892311413, 17941159270, 17989292279, 18036710232, 18083412900,
  18129400031, 18174671350, 18219226557, 18263065326, 18306187306, 18348592116, 18390279348, 18431248565, 18471499298, 18511031048,
  18549843280, 18587935425, 18625306877, 18661956991, 18697885083, 18733090425, 18767572247, 18801329731, 18834362012, 18866668174,
  18898247245, 18929098196, 18959219939, 18988611320, 19017271116, 19045198031, 19072390691, 19098847637, 19124567317, 19149548081,
  19173788167, 19197285694, 19220038644, 19242044849, 19263301964, 19283807434, 19303563382, 19322571977, 19340835266, 19358355135,
  19375133517, 19391172308, 19406474087, 19421040073, 19434872092, 19447971933, 19460341348, 19471982052, 19482895722, 19493083998,
  19502548483, 19511290697, 19519312168, 19526614386, 19533198803, 19539066834, 19544219856, 19548659160, 19552386046, 19555401778,
  19557707579, 19559304635, 19560194043, 19560376911, 19559854308, 19558627264, 19556696769, 19554063774, 19550729190, 19546693886,
  19541958640, 19536524241, 19530391437, 19523560937, 19516033406, 19507809467, 19498890378, 19489277912, 19478972433, 19467974378,
  19456284022, 19443901598, 19430827411, 19417061602, 19402604266, 19387456183, 19371617349, 19355087712, 19337867173, 19319955582,
  19301352742, 19282058406, 19262072406, 19241394392, 19220023961, 19197960656, 19175204105, 19151753743, 19127608947, 19102769182,
  19077233711, 19051002180, 19024073877, 18996447879, 18968123201, 18939098793, 18909373541, 18878946424, 18847816193, 18815981527,
  18783441036, 18750193257, 18716236824, 18681570121, 18646191452, 18610099042, 18573291295, 18535766404, 18497522074, 18458556337,
  18418867039, 18378451756, 18337308282, 18295433964, 18252826443, 18209482806, 18165400325, 18120576071, 18075006978, 18028689882,
  17981621455, 17933798200, 17885216501, 17835872588, 17785762531, 17734882248, 17683227441, 17630793812, 17577576673, 17523571125,
  17468772049, 17413174091, 17356771644, 17299558839, 17241529516, 17182677213, 17122995139, 17062476236, 17001112948, 16938897300,
  16875820865, 16811874714, 16747049366, 16681334733, 16614720047, 16547193810, 16478743604, 16409356022, 16339016515, 16267709185,
  16195416546, 16122119157, 16047795174, 15972419686, 15895962997, 15819030659, 15741630595, 15663749426, 15585368168, 15506494762,
  15427126327, 15347353559, 15267002157, 15186152408, 15104801299, 15022945778, 14940582750, 14857709076, 14774321575, 14690417020,
  14605986236, 14521031811, 14435550377, 14349538516, 14262992761, 14175909593, 14088279249, 14000104302, 13911381071, 13822105830,
  13732274771, 13641877571, 13550916791, 13459388466, 13367288540, 13274612905, 13181357386, 13087517739, 12993089649, 12898061801,
  12802436668, 12706209712, 12609376314, 12511931775, 12413871312, 12315277832, 12216219713, 12116515617, 12016175156, 11915178051,
  11813518802, 11711207196, 11608222145, 11504557855, 11400303443, 11295357717, 11189714496, 11083367504, 10976310304, 10868536339,
  10760038933, 10650828383, 10540880526, 10430188241, 10318744212, 10206558994, 10093606907, 9979880160, 9865389462, 9750107875,
  9634084592, 9517272754, 9399644105, 9281189640, 9161900081, 9041765932, 8920798303, 8798966283, 8676259591, 8552667685,
  8428179686, 8302806904, 8176515326, 8049293096, 7921128025, 7792041854, 7662005434, 7530953382, 7398926247, 7265897555,
  7131830192, 6996750017, 6860596870, 6723406175, 6585103537, 6445710157, 6305197243, 6163543972, 6020734435, 5876744358,
  5731548263, 5585127254, 5437457696, 5288515089, 5138275709, 4986707245, 4833805661, 4679515626, 4523805311, 4366641158,
  4207987433, 4047805941, 3886056902, 3722696762, 3557680094, 3390957561, 3222487715, 3052198694, 2880028698, 2705910699,
  2529771176, 2351529439, 2171097062, 1988375484, 1803259145, 1615616950, 1425307935, 1232169996, 1036013548, 836616071,
  633705903, 426951267, 215931696, 0]

private def eVec130 : List Nat :=
[0, 10397791, 20752115, 31062639, 41329035, 51550981, 61728154, 71860239, 81946922, 91987894,
  101982847, 111931481, 121833496, 131688596, 141496490, 151256889, 160969509, 170634069, 180250291, 189817900,
  199336627, 208806204, 218226367, 227596856, 236917415, 246187790, 255407732, 264576993, 273695332, 282762508,
  291778285, 300742430, 309654714, 318514912, 327322799, 336078157, 344780769, 353430423, 362026909, 370570021,
  379059556, 387495314, 395877099, 404204717, 412477977, 420696694, 428860684, 436969765, 445023760, 453022495,
  460965799, 468853504, 476685444, 484461457, 492181384, 499845070, 507452362, 515003109, 522497164, 529934385,
  537314628, 544637757, 551903636, 559112133, 566263118, 573356465, 580392050, 587369753, 594289454, 601151039,
  607954395, 614699412, 621385984, 628014006, 634583377, 641093997, 647545770, 653938606, 660272417, 666547122,
  672762645, 678918913, 685015858, 691053418, 697031534, 702950152, 708809222, 714608699, 720348542, 726028713,
  731649180, 737209914, 742710888, 748152084, 753533483, 758855072, 764116841, 769318785, 774460901, 779543190,
  784565657, 789528311, 794431163, 799274228, 804057524, 808781073, 813444900, 818049033, 822593502, 827078342,
  831503590, 835869287, 840175474, 844422198, 848609507, 852737453, 856806090, 860815475, 864765668, 868656730,
  872488725, 876261722, 879975789, 883630999, 887227426, 890765147, 894244240, 897664787, 901026872, 904330580,
  907575998, 910763218, 913892330, 916963429, 919976610, 922931973, 925829615, 928669641, 931452152, 934177254,
  936845055, 939455664, 942009191, 944505748, 946945449, 949328411, 951654750, 953924585, 956138037, 958295226,
  960396277, 962441314, 964430463, 966363851, 968241608, 970063863, 971830747, 973542395, 975198938, 976800513,
  978347256, 979839303, 981276795, 982659870, 983988669, 985263334, 986484008, 987650835, 988763959, 989823526,
  990829683, 991782578, 992682359, 993529176, 994323178, 995064517, 995753345, 996389814, 996974078, 997506291,
  997986607, 998415183, 998792174, 999117737, 999392030, 999615212, 999787440, 999908874, 999979674, 1000000000,
  999970014, 999889876, 999759750, 999579796, 999350179, 999071062, 998742607, 998364980, 997938345, 997462867,
  996938711, 996366043, 995745029, 995075836, 994358629, 993593575, 992781044, 991921400, 991015005, 990062219,
  989063398, 988018898, 986929070, 985794261, 984614818, 983391085, 982123402, 980812106, 979457535, 978060020,
  976619892, 975137479, 973613105, 972047094, 970439767, 968791440, 967102429, 965373047, 963603605, 961794411,
  959945771, 958057987, 956131362, 954166194, 952162779, 950121412, 948042384, 945925986, 943772504, 941582224,
  939355430, 937092401, 934793417, 932458754, 930088687, 927683488, 925243427, 922768773, 920259791, 917716746,
  915139899, 912529512, 909885840, 907209142, 904499670, 901757677, 898983413, 896177126, 893339063, 890469468,
  887568583, 884636650, 881673907, 878680591, 875656937, 872603178, 869519547, 866406273, 863263584, 860091706,
  856890864, 853661281, 850403177, 847116773, 843802285, 840459930, 837089922, 833692474, 830267797, 826816100,
  823337592, 819832478, 816300964, 812743251, 809159543, 805550038, 801914935, 798254431, 794568722, 790858001,
  787122461, 783362293, 779577686, 775768828, 771935905, 768079103, 764198606, 760294595, 756367253, 752416757,
  748443286, 744447017, 740428126, 736386786, 732323169, 728237448, 724129793, 720000372, 715849352, 711676899,
  707483180, 703268356, 699032591, 694776046, 690498880, 686201251, 681883319, 677545238, 673187163, 668809249,
  664411648, 659994512, 655557990, 651102232, 646627386, 642133598, 637621015, 633089781, 628540039, 623971932,
  619385600, 614781186, 610158826, 605518660, 600860825, 596202990, 591545155, 586887320, 582229485, 577571650,
  572913815, 568255980, 563598145, 558940310, 554282475, 549624640, 544966805, 540308970, 535651135, 530993300,
  526335465, 521677630, 517019795, 512361960, 507704124, 503046288, 498388452, 493730616, 489072780, 484414944,
  479757108, 475099272, 470441436, 465783600, 461125764, 456467928, 451810092, 447152256, 442494420, 437836584,
  433178748, 428520912, 423863076, 419205240, 414547404, 409889568, 405231732, 400573896, 395916060, 391258224,
  386600388, 381942552, 377284716, 372626880, 367969044, 363311208, 358653372, 353995536, 349337700, 344679864,
  340022028, 335364192, 330706356, 326048520, 321390684, 316732848, 312075012, 307417176, 302759340, 298101504,
  293443668, 288785832, 284127996, 279470160, 274812324, 270154488, 265496652, 260838816, 256180980, 251523144,
  246865308, 242207472, 237549636, 232891800, 228233964, 223576128, 218918292, 214260456, 209602620, 204944784,
  200286948, 195629112, 190971276, 186313440, 181655604, 176997768, 172339932, 167682096, 163024260, 158366424,
  153708588, 149050752, 144392916, 139735080, 135077244, 130419408, 125761572, 121103736, 116445900, 111788064,
  107130228, 102472392, 97814556, 93156720, 88498884, 83841048, 79183212, 74525376, 69867540, 65209704,
  60551868, 55894032, 51236196, 46578360, 41920524, 37262688, 32604852, 27947016, 23289180, 18631344,
  13973508, 9315672, 4657836, 0]

private def u130 : List Nat :=
[0, 167428512, 334137262, 500126276, 665395579, 829945199, 993775164, 1156885503, 1319276247, 1480947427,
  1641899076, 1802131229, 1961643918, 2120437179, 2278511049, 2435865564, 2592500762, 2748416680, 2903613358, 3058090834,
  3211849148, 3364888339, 3517208448, 3668809515, 3819691578, 3969854678, 4119298855, 4268024148, 4416030595, 4563318236,
  4709887108, 4855737248, 5000868692, 5145281476, 5288975634, 5431951199, 5574208201, 5715746671, 5856566638, 5996668128,
  6136051165, 6274715772, 6412661969, 6549889774, 6686399202, 6822190265, 6957262972, 7091617329, 7225253340, 7358171002,
  7490370311, 7621851258, 7752613829, 7882658007, 8011983769, 8140591087, 8268479929, 8395650255, 8522102021, 8647835175,
  8772849660, 8897145411, 9020722356, 9143580416, 9265719500, 9387139513, 9507840348, 9627821890, 9747084012, 9865626576,
  9983449434, 10100552425, 10216935374, 10332598092, 10447540375, 10561762003, 10675262738, 10788042359, 10900100664, 11011437469,
  11122052607, 11231945922, 11341117279, 11449566563, 11557293668, 11664298503, 11770580992, 11876141072, 11980978696, 12085093828,
  12188486445, 12291156538, 12393104109, 12494329172, 12594831751, 12694611883, 12793669614, 12892005001, 12989618111, 13086509020,
  13182677811, 13278124579, 13372849426, 13466852462, 13560133805, 13652693579, 13744531916, 13835648954, 13926044838, 14015719718,
  14104673751, 14192907097, 14280419922, 14367212396, 14453284693, 14538636991, 14623269472, 14707182326, 14790375754, 14872849960,
  14954605148, 15035641525, 15115959295, 15195558666, 15274439843, 15352603032, 15430048441, 15506776279, 15582786752, 15658080064,
  15732656415, 15806516003, 15879659022, 15952085664, 16023796116, 16094790562, 16165069179, 16234632141, 16303479615, 16371611764,
  16439028745, 16505730707, 16571717796, 16636990151, 16701547903, 16765391175, 16828520080, 16890934723, 16952635198, 17013621591,
  17073893976, 17133452416, 17192296962, 17250427654, 17307844520, 17364547574, 17420536817, 17475812237, 17530373808, 17584221488,
  17637355218, 17689774925, 17741480517, 17792471885, 17842748902, 17892311422, 17941159279, 17989292288, 18036710241, 18083412909,
  18129400040, 18174671359, 18219226566, 18263065335, 18306187315, 18348592125, 18390279357, 18431248574, 18471499307, 18511031057,
  18549843289, 18587935434, 18625306886, 18661957000, 18697885092, 18733090434, 18767572256, 18801329740, 18834362021, 18866668183,
  18898247254, 18929098205, 18959219948, 18988611329, 19017271125, 19045198040, 19072390700, 19098847646, 19124567326, 19149548090,
  19173788176, 19197285703, 19220038653, 19242044858, 19263301973, 19283807443, 19303563391, 19322571986, 19340835275, 19358355144,
  19375133526, 19391172317, 19406474096, 19421040082, 19434872101, 19447971942, 19460341357, 19471982061, 19482895731, 19493084007,
  19502548492, 19511290706, 19519312177, 19526614395, 19533198812, 19539066843, 19544219865, 19548659169, 19552386055, 19555401787,
  19557707588, 19559304644, 19560194052, 19560376920, 19559854317, 19558627273, 19556696778, 19554063783, 19550729199, 19546693895,
  19541958649, 19536524250, 19530391446, 19523560946, 19516033415, 19507809476, 19498890387, 19489277921, 19478972442, 19467974387,
  19456284031, 19443901607, 19430827420, 19417061611, 19402604275, 19387456192, 19371617358, 19355087721, 19337867182, 19319955591,
  19301352750, 19282058414, 19262072414, 19241394400, 19220023969, 19197960664, 19175204113, 19151753751, 19127608955, 19102769190,
  19077233719, 19051002188, 19024073885, 18996447887, 18968123209, 18939098801, 18909373549, 18878946432, 18847816201, 18815981535,
  18783441044, 18750193265, 18716236832, 18681570129, 18646191460, 18610099050, 18573291303, 18535766412, 18497522082, 18458556345,
  18418867047, 18378451764, 18337308290, 18295433971, 18252826450, 18209482813, 18165400332, 18120576078, 18075006985, 18028689889,
  17981621462, 17933798207, 17885216508, 17835872595, 17785762538, 17734882255, 17683227448, 17630793819, 17577576680, 17523571132,
  17468772056, 17413174098, 17356771651, 17299558846, 17241529523, 17182677220, 17122995146, 17062476243, 17001112955, 16938897307,
  16875820871, 16811874720, 16747049372, 16681334739, 16614720053, 16547193816, 16478743610, 16409356028, 16339016521, 16267709191,
  16195416552, 16122119163, 16047795180, 15972419692, 15895963003, 15819030665, 15741630601, 15663749432, 15585368174, 15506494768,
  15427126333, 15347353565, 15267002163, 15186152414, 15104801304, 15022945783, 14940582755, 14857709081, 14774321580, 14690417025,
  14605986241, 14521031816, 14435550382, 14349538521, 14262992766, 14175909598, 14088279254, 14000104307, 13911381076, 13822105835,
  13732274776, 13641877576, 13550916796, 13459388471, 13367288545, 13274612910, 13181357391, 13087517744, 12993089653, 12898061805,
  12802436672, 12706209716, 12609376318, 12511931779, 12413871316, 12315277836, 12216219717, 12116515621, 12016175160, 11915178055,
  11813518806, 11711207200, 11608222149, 11504557859, 11400303447, 11295357721, 11189714500, 11083367508, 10976310308, 10868536343,
  10760038937, 10650828387, 10540880529, 10430188244, 10318744215, 10206558997, 10093606910, 9979880163, 9865389465, 9750107878,
  9634084595, 9517272757, 9399644108, 9281189643, 9161900084, 9041765935, 8920798306, 8798966286, 8676259594, 8552667688,
  8428179689, 8302806907, 8176515329, 8049293099, 7921128028, 7792041857, 7662005436, 7530953384, 7398926249, 7265897557,
  7131830194, 6996750019, 6860596872, 6723406177, 6585103539, 6445710159, 6305197245, 6163543974, 6020734437, 5876744360,
  5731548265, 5585127256, 5437457698, 5288515091, 5138275711, 4986707247, 4833805663, 4679515628, 4523805313, 4366641160,
  4207987434, 4047805942, 3886056903, 3722696763, 3557680095, 3390957562, 3222487716, 3052198695, 2880028699, 2705910700,
  2529771177, 2351529440, 2171097063, 1988375485, 1803259146, 1615616951, 1425307936, 1232169997, 1036013549, 836616072,
  633705904, 426951268, 215931697, 0]

private def c172_m0 : List Nat :=
[0, 138491487, 276390860, 413698235, 550413729, 686537460, 822069549, 957010117, 1091359285, 1225117177,
  1358283915, 1490859624, 1622844428, 1754238452, 1885041821, 2015254659, 2144877092, 2273909245, 2402351242, 2530203206,
  2657465261, 2784137530, 2910220134, 3035713195, 3160616831, 3284931162, 3408656304, 3531792373, 3654339483, 3776297746,
  3897667271, 4018448167, 4138640540, 4258244496, 4377260145, 4495687592, 4613526941, 4730778292, 4847441741, 4963517381,
  5079005300, 5193905584, 5308218315, 5421943573, 5535081432, 5647631962, 5759595228, 5870971288, 5981760198, 6091962006,
  6201576756, 6310604486, 6419045227, 6526899005, 6634165841, 6740845747, 6846938730, 6952444791, 7057363924, 7161696116,
  7265441349, 7368599594, 7471170816, 7573154971, 7674552007, 7775361863, 7875584470, 7975219749, 8074267611, 8172727959,
  8270600685, 8367885671, 8464582788, 8560691898, 8656212851, 8751145486, 8845489629, 8939245096, 9032411688, 9124989195,
  9216977392, 9308376043, 9399184896, 9489403685, 9579032129, 9668069932, 9756516783, 9844372353, 9931636297, 10018308253,
  10104387840, 10189874658, 10274768289, 10359068295, 10442774217, 10525885575, 10608401866, 10690322564, 10771647120, 10852374958,
  10932505477, 11012038048, 11090972014, 11169306688, 11247041351, 11324175253, 11400707608, 11476637593, 11551964348, 11626686971,
  11700804518, 11774315997, 11847220368, 11919516539, 11991203359, 12062279616, 12132744030, 12202595248, 12271831833, 12340452255,
  12408454878, 12475837937, 12542602800, 12608750816, 12674283317, 12739201617, 12803507370, 12867202378, 12930287885, 12992765117,
  13054635257, 13115899495, 13176559004, 13236614939, 13296068437, 13354920592, 13413172506, 13470825262, 13527879927, 13584337549,
  13640199133, 13695465638, 13750138059, 13804217427, 13857704646, 13910600577, 13962906171, 14014622333, 14065749978, 14116290142,
  14166243646, 14215611266, 14264393787, 14312592033, 14360206752, 14407238675, 14453688512, 14499556956, 14544844680, 14589552370,
  14633680692, 14677230263, 14720201680, 14762595554, 14804412475, 14845653076, 14886317909, 14926407412, 14965922066, 15004862333,
  15043229200, 15081022635, 15118243072, 15154890926, 15190966590, 15226470439, 15261402826, 15295764084, 15329554525, 15362774407,
  15395424000, 15427503553, 15459013294, 15489953430, 15520324146, 15550125569, 15579357840, 15608021078, 15636115380, 15663640819,
  15690597409, 15716985178, 15742804131, 15768054249, 15792735490, 15816847787, 15840391050, 15863365163, 15885769945, 15907605231,
  15928870831, 15949566528, 15969692080, 15989247217, 16008232155, 16026647504, 16044492817, 16061767706, 16078471666, 16094604164,
  16110164727, 16125152762, 16139567645, 16153409274, 16166676960, 16179369981, 16191487584, 16203028981, 16213993352, 16224379842,
  16234187662, 16243415885, 16252063550, 16260129658, 16267613278, 16274513333, 16280828709, 16286558360, 16291701089, 16296255992,
  16300221899, 16303597481, 16306381364, 16308572130, 16310168312, 16311168517, 16311571180, 16311374685, 16310577364, 16309177497,
  16307173437, 16304563351, 16301345347, 16297517472, 16293077912, 16288024693, 16282355473, 16276068158, 16269160514, 16261630103,
  16253474651, 16244691548, 16235278405, 16225232413, 16214550905, 16203231059, 16191269950, 16178664577, 16165411815, 16151508409,
  16136951013, 16121736162, 16105860268, 16089319628, 16072110370, 16054228622, 16035670212, 16016430807, 15996505904, 15975890818,
  15954580668, 15932570370, 15909854616, 15886427865, 15862284318, 15837417971, 15811822435, 15785490997, 15758416594, 15730591774,
  15702008659, 15672658901, 15642533625, 15611623391, 15579918051, 15547406691, 15514077514, 15479917684, 15444913137, 15409048299,
  15372305737, 15334665633, 15296104147, 15257158296, 15217826376, 15178106655, 15137997393, 15097558429, 15056817008, 15015678710,
  14974141732, 14932199985, 14889855895, 14847107602, 14803953225, 14760390864, 14716414212, 14672025720, 14627223428, 14582005353,
  14536369494, 14490309306, 14443818158, 14396903094, 14349571240, 14301801984, 14253588468, 14204947240, 14155871407, 14106363509,
  14056445236, 14006080812, 13955263093, 13903994570, 13852282672, 13800115193, 13747489703, 13694403733, 13640854806, 13586840403,
  13532363077, 13477420280, 13422004258, 13366112355, 13309747159, 13252905981, 13195596742, 13137806059, 13079514945, 13020731340,
  12961452360, 12901768697, 12841506048, 12780744696, 12719481627, 12657713784, 12595438070, 12532651343, 12469350418, 12405532065,
  12341187107, 12276318127, 12210921754, 12144994567, 12078533096, 12011533817, 11943986965, 11875895108, 11807254561, 11738061595,
  11668312398, 11597996643, 11527116886, 11455669158, 11383649400, 11311053499, 11237877275, 11164116481, 11089766795, 11014816899,
  10939269261, 10863119338, 10786362506, 10708994060, 10631009214, 10552490868, 10473507395, 10393877450, 10313610640, 10232686681,
  10151100066, 10068860576, 9985947117, 9902353889, 9818170002, 9733294257, 9647720466, 9561442346, 9474453452, 9386747220,
  9298316966, 9209172979, 9119291089, 9028664166, 8937284885, 8845163792, 8752275197, 8658611301, 8564182803, 8468962755,
  8373000339, 8276248686, 8178679529, 8080283852, 7981052365, 7880975560, 7780064534, 7678288362, 7575636750, 7472099143,
  7367664647, 7262344558, 7156104846, 7048933639, 6940818732, 6831781849, 6721793821, 6610789247, 6498808655, 6385825551,
  6271802800, 6156766237, 6040655679, 5923506525, 5805244353, 5685890337, 5565415656, 5443799457, 5321025798, 5197070371,
  5071907663, 4945518738, 4817879921, 4688966669, 4558755212, 4427213189, 4294336511, 4160069790, 4024381136, 3887236925,
  3748601351, 3608436142, 3466701433, 3323353576, 3178347043, 3031632382, 2883168021, 2732881957, 2580712232, 2426591639,
  2270446452, 2112195745, 1951750817, 1789012782, 1623875688, 1456207963, 1285868046, 1112693066, 936492415, 757042139,
  574068430, 387235927, 196117002, 0]

private def c172_out : List Nat :=
[0, 138489172, 276386243, 413691329, 550404547, 686526016, 822055856, 956994188, 1091341134, 1225096816,
  1358261358, 1490834884, 1622817519, 1754209387, 1885010614, 2015221324, 2144841643, 2273871695, 2402311604, 2530161495,
  2657421490, 2784091713, 2910172285, 3035663327, 3160564959, 3284877299, 3408600464, 3531734570, 3654279731, 3776236058,
  3897603662, 4018382651, 4138573131, 4258175208, 4377188991, 4495614587, 4613452099, 4730701627, 4847363267, 4963437112,
  5078923250, 5193821767, 5308132746, 5421856266, 5534992401, 5647541221, 5759502791, 5870877170, 5981664412, 6091864566,
  6201477677, 6310503782, 6418942912, 6526795094, 6634060347, 6740738685, 6846830114, 6952334635, 7057252242, 7161582923,
  7265326659, 7368483422, 7471053176, 7573035877, 7674431473, 7775239904, 7875461100, 7975094982, 8074141461, 8172600440,
  8270471812, 8367755458, 8464451249, 8560559047, 8656078703, 8751010055, 8845352930, 8939107142, 9032272493, 9124848773,
  9216835758, 9308233211, 9399040880, 9489258499, 9578885788, 9667922450, 9756368174, 9844222631, 9931485477, 10018156348,
  10104234864, 10189720626, 10274613215, 10358912193, 10442617101, 10525727459, 10608242764, 10690162490, 10771486088, 10852212982,
  10932342571, 11011874226, 11090807290, 11169141076, 11246874865, 11324007907, 11400539415, 11476468568, 11551794504, 11626516322,
  11700633078, 11774143780, 11847047388, 11919342809, 11991028893, 12062104428, 12132568134, 12202418657, 12271654560, 12340274314,
  12408276283, 12475658702, 12542422938, 12608570341, 12674102242, 12739019955, 12803325134, 12867019582, 12930104542, 12992581240,
  13054450859, 13115714589, 13176373603, 13236429055, 13295882083, 13354733780, 13412985249, 13470637573, 13527691818, 13584149032,
  13640010220, 13695276341, 13749948390, 13804027398, 13857514269, 13910409864, 13962715133, 14014430982, 14065558326, 14116098200,
  14166051426, 14215418779, 14264201045, 14312399047, 14360013534, 14407045235, 14453494861, 14499363105, 14544650641, 14589358154,
  14633486309, 14677035724, 14720006996, 14762400736, 14804217533, 14845458021, 14886122751, 14926212161, 14965726733, 15004666929,
  15043033735, 15080827119, 15118047515, 15154695337, 15190770980, 15226274818, 15261207204, 15295568471, 15329358931, 15362578841,
  15395228471, 15427308071, 15458817869, 15489758072, 15520128864, 15549930372, 15579162737, 15607826079, 15635920493, 15663446054,
  15690402775, 15716790684, 15742609786, 15767860062, 15792541470, 15816653943, 15840197390, 15863171696, 15885576680, 15907412177,
  15928677996, 15949373921, 15969499709, 15989055091, 16008040282, 16026455892, 16044301475, 16061576642, 16078280888, 16094413681,
  16109974547, 16124962892, 16139378094, 16153220050, 16166488071, 16179181435, 16191299388, 16202841143, 16213805880, 16224192744,
  16234000945, 16243229557, 16251877618, 16259944130, 16267428161, 16274328635, 16280644437, 16286374521, 16291517691, 16296073042,
  16300039404, 16303415448, 16306199801, 16308391043, 16309987708, 16310988403, 16311391563, 16311195572, 16310398763, 16308999414,
  16306995879, 16304386325, 16301168859, 16297341529, 16292902520, 16287849859, 16282181203, 16275894460, 16268987394, 16261457567,
  16253302706, 16244520200, 16235107660, 16225062278, 16214381386, 16203062163, 16191101683, 16178496945, 16165244824, 16151342065,
  16136785322, 16121571130, 16105695901, 16089155932, 16071947351, 16054066286, 16035508565, 16016269855, 15996345652, 15975731272,
  15954421834, 15932412254, 15909697223, 15886271200, 15862128388, 15837262781, 15811667990, 15785337303, 15758263656, 15730439598,
  15701857250, 15672508264, 15642383765, 15611474314, 15579769762, 15547259195, 15513930816, 15479771790, 15444768052, 15408904028,
  15372162285, 15334523005, 15295962348, 15257017326, 15217686235, 15177967343, 15137858910, 15097420775, 15056680184, 15015542715,
  14974006566, 14932065649, 14889722388, 14846974924, 14803821376, 14760259845, 14716284022, 14671896359, 14627094896, 14581877650,
  14536242620, 14490183261, 14443692942, 14396778707, 14349447682, 14301679255, 14253466569, 14204826170, 14155751167, 14106244098,
  14056326654, 14005963059, 13955146169, 13903878476, 13852167407, 13800000757, 13747376096, 13694290956, 13640742859, 13586729285,
  13532252788, 13477310820, 13421895627, 13366004553, 13309640186, 13252799837, 13195491427, 13137701573, 13079411289, 13020628513,
  12961350362, 12901667528, 12841405708, 12780645186, 12719382946, 12657615933, 12595341048, 12532555150, 12469255054, 12405437531,
  12341093402, 12276225252, 12210829708, 12144903351, 12078442709, 12011444259, 11943898236, 11875807208, 11807167490, 11737975353,
  11668226985, 11597912059, 11527033131, 11455586233, 11383567304, 11310972232, 11237796837, 11164036872, 11089688016, 11014738949,
  10939192141, 10863043048, 10786287046, 10708919430, 10630935413, 10552417896, 10473435252, 10393806136, 10313540156, 10232617026,
  10151031240, 10068792579, 9985879949, 9902287550, 9818104492, 9733229576, 9647656614, 9561379323, 9474391258, 9386685856,
  9298256431, 9209113274, 9119232213, 9028606119, 8937227667, 8845107403, 8752219638, 8658556572, 8564128903, 8468909684,
  8372948098, 8276197274, 8178628947, 8080234099, 7981003441, 7880927465, 7780017268, 7678241925, 7575591143, 7472054366,
  7367620699, 7262301439, 7156062556, 7048892178, 6940778100, 6831742046, 6721754847, 6610751102, 6498771339, 6385789065,
  6271767143, 6156731410, 6040621681, 5923473356, 5805212014, 5685858827, 5565384976, 5443769606, 5320996776, 5197042178,
  5071880299, 4945492203, 4817854215, 4688941792, 4558731164, 4427189970, 4294314121, 4160048229, 4024360405, 3887217023,
  3748582279, 3608417899, 3466684019, 3323336991, 3178331287, 3031617455, 2883153924, 2732868689, 2580699793, 2426580030,
  2270435672, 2112185795, 1951741697, 1789004491, 1623868226, 1456201331, 1285862243, 1112688092, 936488270, 757038823,
  574065943, 387234269, 196116173, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 463 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 333 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 86617308 87288760 1000000 tailC_130_1024 333 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 204178197773 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    204178197773 * 671452 ^ 60 ≤ 9 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 9 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 463, (runPrimalTours 463 130 1024 60 (gsInitList180 463)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 463) (b := 130) (epsP := 1024) (s_sub_b := 333) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 86617308) (bp := 87288760) (p := 671452) (q := 1000000)
    (D := 1000000000) (A := 204178197773) (B := 9) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 463 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 291) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 463 172 44000 12 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 291) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 463 172 44000 26 u130 = c172_out := by
  have ha0 : runPrimalTours 463 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 463 172 44000 26 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 463 172 44000 t u130) (show (26 : Nat) = 14 + 12 from rfl)).trans
      ((runPrimalTours_add 463 172 44000 14 12 u130).trans
        ((congrArg (runPrimalTours 463 172 44000 12) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 463 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 463 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 138489171 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 463 W14_D_FIN W14_EPS_172 (runCone 463 w14OuterCone c172_out) = 138489171 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 138489171 D24 (620103 * 620103) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 463 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 463 463 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 463 463 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 463, (gsSchedUQ24_180 463 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 463 w14OuterStages = (runPrimalTours 463 172 W14_EPS_172 26 (runPrimalTours 463 130 W14_EPS_PRE 60 (gsInitList180 463))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 463 w14OuterStages = (runPrimalTours 463 172 44000 26 (runPrimalTours 463 130 1024 60 (gsInitList180 463))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 26 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 463 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 463) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 463) (le_refl 463)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 463) (le_refl 463)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 138489171 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 463 W14_D_FIN W14_EPS_172
            (runCone 463 w14OuterCone (gsSchedUQ24_180 463 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 463 W14_D_FIN W14_EPS_172 (runCone 463 w14OuterCone c172_out) := hmono_n
      _ = 138489171 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((138489171 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((620103 * 620103 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
