import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 401` Hermite Multiplier (`gamma = 364001 / 10000 = 36.400100`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x17` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `120613756` (`gamma_exact = 36.400046 <= 36.400100`).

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
def W14_GAMMA_NUM : Nat := 364001
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 17 W14_EPS_172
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
[0, 1010355200, 2015658624, 3015910272, 4011110144, 5001258240, 5986354560, 6966399104, 7941391872, 8911332864,
  9876222080, 10836059520, 11790845184, 12740579072, 13685261184, 14624891520, 15559470080, 16488996864, 17413471872, 18332895104,
  19247266560, 20156586240, 21060854144, 21960070272, 22854234624, 23743347200, 24627408000, 25506417024, 26380374272, 27249279744,
  28113133440, 28971935360, 29825685504, 30674383872, 31518030464, 32356625280, 33190168320, 34018659584, 34842099072, 35660486784,
  36473822720, 37282106880, 38085339264, 38883519872, 39676648704, 40464725760, 41247751040, 42025724544, 42798646272, 43566516224,
  44329334400, 45087100800, 45839815424, 46587478272, 47330089344, 48067648640, 48800156160, 49527611904, 50250015872, 50967368064,
  51679668480, 52386917120, 53089113984, 53786259072, 54478352384, 55165393920, 55847383680, 56524321664, 57196207872, 57863042304,
  58524824960, 59181555840, 59833234944, 60479862272, 61121437824, 61757961600, 62389433600, 63015853824, 63637222272, 64253538944,
  64864803840, 65471016960, 66072178304, 66668287872, 67259345664, 67845351680, 68426305920, 69002208384, 69573059072, 70138857984,
  70699605120, 71255300480, 71805944064, 72351535872, 72892075904, 73427564160, 73958000640, 74483385344, 75003718272, 75518999424,
  76029228800, 76534406400, 77034532224, 77529606272, 78019628544, 78504599040, 78984517760, 79459384704, 79929199872, 80393963264,
  80853674880, 81308334720, 81757942784, 82202499072, 82642003584, 83076456320, 83505857280, 83930206464, 84349503872, 84763749504,
  85172943360, 85577085440, 85976175744, 86370214272, 86759201024, 87143136000, 87522019200, 87895850624, 88264630272, 88628358144,
  88987034240, 89340658560, 89689231104, 90032751872, 90371220864, 90704638080, 91033003520, 91356317184, 91674579072, 91987789184,
  92295947520, 92599054080, 92897108864, 93190111872, 93478063104, 93760962560, 94038810240, 94311606144, 94579350272, 94842042624,
  95099683200, 95352272000, 95599809024, 95842294272, 96079727744, 96312109440, 96539439360, 96761717504, 96978943872, 97191118464,
  97398241280, 97600312320, 97797331584, 97989299072, 98176214784, 98358078720, 98534890880, 98706651264, 98873359872, 99035016704,
  99191621760, 99343175040, 99489676544, 99631126272, 99767524224, 99898870400, 100025164800, 100146407424, 100262598272, 100373737344,
  100479824640, 100580860160, 100676843904, 100767775872, 100853656064, 100934484480, 101010261120, 101080985984, 101146659072, 101207280384,
  101262849920, 101313367680, 101358833664, 101399247872, 101434610304, 101464920960, 101490179840, 101510386944, 101525542272, 101535645824,
  101540697600, 101540697600, 101535645824, 101525542272, 101510386944, 101490179840, 101464920960, 101434610304, 101399247872, 101358833664,
  101313367680, 101262849920, 101207280384, 101146659072, 101080985984, 101010261120, 100934484480, 100853656064, 100767775872, 100676843904,
  100580860160, 100479824640, 100373737344, 100262598272, 100146407424, 100025164800, 99898870400, 99767524224, 99631126272, 99489676544,
  99343175040, 99191621760, 99035016704, 98873359872, 98706651264, 98534890880, 98358078720, 98176214784, 97989299072, 97797331584,
  97600312320, 97398241280, 97191118464, 96978943872, 96761717504, 96539439360, 96312109440, 96079727744, 95842294272, 95599809024,
  95352272000, 95099683200, 94842042624, 94579350272, 94311606144, 94038810240, 93760962560, 93478063104, 93190111872, 92897108864,
  92599054080, 92295947520, 91987789184, 91674579072, 91356317184, 91033003520, 90704638080, 90371220864, 90032751872, 89689231104,
  89340658560, 88987034240, 88628358144, 88264630272, 87895850624, 87522019200, 87143136000, 86759201024, 86370214272, 85976175744,
  85577085440, 85172943360, 84763749504, 84349503872, 83930206464, 83505857280, 83076456320, 82642003584, 82202499072, 81757942784,
  81308334720, 80853674880, 80393963264, 79929199872, 79459384704, 78984517760, 78504599040, 78019628544, 77529606272, 77034532224,
  76534406400, 76029228800, 75518999424, 75003718272, 74483385344, 73958000640, 73427564160, 72892075904, 72351535872, 71805944064,
  71255300480, 70699605120, 70138857984, 69573059072, 69002208384, 68426305920, 67845351680, 67259345664, 66668287872, 66072178304,
  65471016960, 64864803840, 64253538944, 63637222272, 63015853824, 62389433600, 61757961600, 61121437824, 60479862272, 59833234944,
  59181555840, 58524824960, 57863042304, 57196207872, 56524321664, 55847383680, 55165393920, 54478352384, 53786259072, 53089113984,
  52386917120, 51679668480, 50967368064, 50250015872, 49527611904, 48800156160, 48067648640, 47330089344, 46587478272, 45839815424,
  45087100800, 44329334400, 43566516224, 42798646272, 42025724544, 41247751040, 40464725760, 39676648704, 38883519872, 38085339264,
  37282106880, 36473822720, 35660486784, 34842099072, 34018659584, 33190168320, 32356625280, 31518030464, 30674383872, 29825685504,
  28971935360, 28113133440, 27249279744, 26380374272, 25506417024, 24627408000, 23743347200, 22854234624, 21960070272, 21060854144,
  20156586240, 19247266560, 18332895104, 17413471872, 16488996864, 15559470080, 14624891520, 13685261184, 12740579072, 11790845184,
  10836059520, 9876222080, 8911332864, 7941391872, 6966399104, 5986354560, 5001258240, 4011110144, 3015910272, 2015658624,
  1010355200, 0]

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
[0, 145353626, 289988277, 433903857, 577100259, 719577368, 861335057, 1002373188, 1142691613, 1282290171,
  1421168687, 1559326972, 1696764822, 1833482017, 1969478319, 2104753507, 2239307379, 2373139751, 2506250454, 2638639336,
  2770306260, 2901251111, 3031473783, 3160974185, 3289752241, 3417807888, 3545141079, 3671751778, 3797639962, 3922805622,
  4047248760, 4170969390, 4293967536, 4416243235, 4537796533, 4658627487, 4778736164, 4898122639, 5016786997, 5134729332,
  5251949746, 5368448349, 5484225259, 5599280600, 5713614504, 5827227109, 5940118560, 6052289007, 6163738607, 6274467520,
  6384475912, 6493763953, 6602331817, 6710179682, 6817307730, 6923716151, 7029405146, 7134374919, 7238625674, 7342157618,
  7444970955, 7547065893, 7648442637, 7749101392, 7849042368, 7948265773, 8046771813, 8144560692, 8241632610, 8337987765,
  8433626351, 8528548560, 8622754579, 8716244592, 8809018776, 8901077305, 8992420346, 9083048062, 9172960610, 9262158139,
  9350640795, 9438408717, 9525462036, 9611800875, 9697425347, 9782335557, 9866531599, 9950013559, 10032781511, 10114835518,
  10196175631, 10276801890, 10356714323, 10435912944, 10514397754, 10592168741, 10669225879, 10745569126, 10821198423, 10896113697,
  10970314856, 11043801791, 11116574375, 11188632462, 11259975886, 11330604462, 11400517982, 11469716217, 11538198915, 11605965801,
  11673016575, 11739350911, 11804968457, 11869868834, 11934051633, 11997516417, 12060262717, 12122290034, 12183597833, 12244185545,
  12304052564, 12363198245, 12421621904, 12479322813, 12536300202, 12592553253, 12648081101, 12702882830, 12756957468, 12810303986,
  12862921296, 12914808244, 12965963607, 13016386089, 13066074316, 13115026829, 13163242076, 13210718407, 13257454060, 13303447154,
  13348695671, 13393197443, 13436950125, 13479951162, 13522202677, 13563706838, 13604465694, 13644481130, 13683755079, 13722289437,
  13760086783, 13797148336, 13833475921, 13869071329, 13903936311, 13938072582, 13971481819, 14004165662, 14036125714, 14067363495,
  14097880533, 14127678318, 14156758302, 14185121900, 14212770489, 14239705360, 14265927813, 14291439111, 14316240479, 14340333102,
  14363718077, 14386396512, 14408369476, 14429637999, 14450203071, 14470065643, 14489226626, 14507686889, 14525447210, 14542508378,
  14558871141, 14574536208, 14589504244, 14603775872, 14617352350, 14630235451, 14642425539, 14653923051, 14664728262, 14674841405,
  14684262785, 14692992543, 14701030774, 14708378258, 14715034991, 14721000921, 14726275948, 14730859924, 14734752651, 14737953882,
  14740463449, 14742281002, 14743406138, 14743838400, 14743577416, 14742622620, 14740973391, 14738629193, 14735589289, 14731853325,
  14727420589, 14722290158, 14716461047, 14709932206, 14702702521, 14694770971, 14686136307, 14676797208, 14666752284, 14656000072,
  14644539206, 14632368070, 14619484968, 14605888125, 14591575945, 14576546621, 14560797858, 14544327688, 14527133957, 14509214241,
  14490566334, 14471187583, 14451075629, 14430227559, 14408640645, 14386311958, 14363238432, 14339416903, 14314844043, 14289516355,
  14263430223, 14236581877, 14208967387, 14180582671, 14151423431, 14121485369, 14090763797, 14059253816, 14026950307, 13993847916,
  13959941036, 13925223798, 13889690042, 13853333306, 13816146799, 13778123463, 13739255742, 13699535661, 13658954793, 13617504209,
  13575174428, 13531955362, 13487836243, 13442805573, 13396850934, 13349958919, 13302114979, 13253303216, 13203506144, 13152704322,
  13100875906, 13047995985, 12994034863, 12939598092, 12884693595, 12829307993, 12773422302, 12717044463, 12660171595, 12602894394,
  12545038559, 12486684377, 12427828835, 12368468881, 12308601420, 12248223313, 12187331378, 12125922390, 12063987173, 12001528315,
  11938542448, 11875026154, 11810975966, 11746388365, 11681253588, 11615574208, 11549346544, 11482566870, 11415231378, 11347329745,
  11278864532, 11209831773, 11140227414, 11070047346, 10999287394, 10927943314, 10856010791, 10783478510, 10710348944, 10636617555,
  10562279724, 10487330752, 10411765856, 10335667943, 10259105391, 10181896862, 10104051968, 10025550430, 9946386748, 9866570709,
  9786081224, 9704912501, 9623153656, 9540703497, 9457555843, 9373704418, 9289142784, 9203864386, 9117862547, 9031147564,
  8943695274, 8855498556, 8766550094, 8676860443, 8586403923, 8495172743, 8403177612, 8310391592, 8216863876, 8122547605,
  8027414523, 7931455625, 7834661633, 7737023051, 7638550989, 7539214536, 7439003410, 7337907071, 7235914638, 7133037423,
  7029241412, 6924514748, 6818845244, 6712254640, 6604713787, 6496157302, 6386625734, 6276092609, 6164520813, 6051936205,
  5938278625, 5823583497, 5707776426, 5590878613, 5472861266, 5353703562, 5233389592, 5111895082, 4989194554, 4865269112,
  4740095121, 4613648081, 4485904268, 4356831371, 4226425354, 4094630886, 3961416138, 3826747552, 3690589394, 3552903469,
  3413649997, 3272785424, 3130264323, 2986037357, 2840063078, 2692269623, 2542595194, 2390972762, 2237328806, 2081582636,
  1923645826, 1763419815, 1600799043, 1435652415, 1267838966, 1097196594, 923535713, 746633803, 566219202, 381960133,
  193436129, 0]

private def eVec130 : List Nat :=
[0, 12780631, 25489307, 38125549, 50688884, 63178842, 75594965, 87936796, 100203887, 112395797,
  124512088, 136552331, 148516103, 160402986, 172212568, 183944448, 195598237, 207173556, 218670035, 230087315,
  241425050, 252682899, 263860536, 274957641, 285973904, 296909028, 307762722, 318534704, 329224704, 339832458,
  350357713, 360800224, 371159754, 381436076, 391628971, 401738226, 411763640, 421705018, 431562172, 441334923,
  451023101, 460626541, 470145088, 479578593, 488926914, 498189917, 507367475, 516459468, 525465782, 534386312,
  543220958, 551969626, 560632231, 569208691, 577698933, 586102890, 594420499, 602651707, 610796462, 618854722,
  626826450, 634711611, 642510182, 650222140, 657847469, 665386161, 672838209, 680203615, 687482384, 694674526,
  701780057, 708798997, 715731372, 722577211, 729336549, 736009425, 742595883, 749095971, 755509741, 761837250,
  768078560, 774233736, 780302846, 786285965, 792183169, 797994539, 803720162, 809360124, 814914520, 820383445,
  825767000, 831065286, 836278411, 841406485, 846449622, 851407938, 856281554, 861070592, 865775179, 870395444,
  874931519, 879383540, 883751645, 888035975, 892236674, 896353888, 900387768, 904338463, 908206130, 911990926,
  915693009, 919312542, 922849689, 926304617, 929677496, 932968496, 936177791, 939305556, 942351971, 945317213,
  948201467, 951004915, 953727743, 956370141, 958932296, 961414401, 963816649, 966139236, 968382357, 970546213,
  972631003, 974636929, 976564193, 978413003, 980183563, 981876081, 983490767, 985027833, 986487488, 987869948,
  989175427, 990404141, 991556307, 992632144, 993632238, 994557173, 995407526, 996183872, 996886778, 997516812,
  998074532, 998560496, 998975254, 999319356, 999593344, 999797758, 999933133, 1000000000, 999998886, 999930314,
  999794803, 999592867, 999325019, 998991764, 998593606, 998131044, 997604573, 997014686, 996361870, 995646609,
  994869383, 994030669, 993130941, 992170667, 991150312, 990070340, 988931209, 987733374, 986477287, 985163395,
  983792143, 982363973, 980879322, 979338625, 977742312, 976090813, 974384551, 972623947, 970809419, 968941383,
  967020250, 965046428, 963020323, 960942337, 958812868, 956632314, 954401066, 952119515, 949788048, 947407049,
  944976898, 942497975, 939970653, 937395306, 934772302, 932102009, 929384790, 926621006, 923811015, 920955173,
  918053832, 915107343, 912116052, 909080305, 906000443, 902876806, 899709730, 896499549, 893246596, 889951199,
  886613684, 883234376, 879813596, 876351663, 872848894, 869305602, 865722100, 862098697, 858435699, 854733412,
  850992137, 847212175, 843393823, 839537376, 835643127, 831711368, 827742386, 823736468, 819693899, 815614959,
  811499929, 807349087, 803162708, 798941065, 794684430, 790393071, 786067256, 781707250, 777313316, 772885715,
  768424706, 763930545, 759403489, 754843789, 750251697, 745627463, 740971333, 736283552, 731564365, 726814013,
  722032735, 717220770, 712378353, 707505719, 702603101, 697670728, 692708829, 687717633, 682697364, 677648245,
  672570500, 667464347, 662330006, 657195665, 652061324, 646926983, 641792642, 636658301, 631523960, 626389619,
  621255278, 616120937, 610986596, 605852255, 600717914, 595583573, 590449232, 585314891, 580180550, 575046209,
  569911868, 564777527, 559643186, 554508845, 549374504, 544240163, 539105822, 533971481, 528837140, 523702799,
  518568458, 513434117, 508299776, 503165435, 498031094, 492896753, 487762412, 482628071, 477493730, 472359389,
  467225048, 462090707, 456956366, 451822025, 446687684, 441553343, 436419002, 431284661, 426150320, 421015979,
  415881638, 410747297, 405612956, 400478615, 395344274, 390209933, 385075592, 379941251, 374806910, 369672569,
  364538228, 359403887, 354269546, 349135205, 344000864, 338866523, 333732182, 328597841, 323463500, 318329159,
  313194818, 308060477, 302926136, 297791795, 292657454, 287523113, 282388772, 277254431, 272120090, 266985749,
  261851408, 256717067, 251582726, 246448385, 241314044, 236179703, 231045362, 225911021, 220776680, 215642339,
  210507998, 205373657, 200239316, 195104975, 189970634, 184836293, 179701952, 174567611, 169433270, 164298929,
  159164588, 154030247, 148895906, 143761565, 138627224, 133492883, 128358542, 123224201, 118089860, 112955519,
  107821178, 102686837, 97552496, 92418155, 87283814, 82149472, 77015130, 71880788, 66746446, 61612104,
  56477762, 51343420, 46209078, 41074736, 35940394, 30806052, 25671710, 20537368, 15403026, 10268684,
  5134342, 0]

private def u130 : List Nat :=
[0, 145353627, 289988278, 433903858, 577100260, 719577369, 861335058, 1002373189, 1142691614, 1282290172,
  1421168688, 1559326973, 1696764823, 1833482018, 1969478320, 2104753508, 2239307380, 2373139752, 2506250455, 2638639337,
  2770306261, 2901251112, 3031473784, 3160974186, 3289752242, 3417807889, 3545141080, 3671751779, 3797639963, 3922805623,
  4047248761, 4170969391, 4293967537, 4416243236, 4537796534, 4658627488, 4778736165, 4898122640, 5016786998, 5134729333,
  5251949747, 5368448350, 5484225260, 5599280601, 5713614505, 5827227110, 5940118561, 6052289008, 6163738608, 6274467521,
  6384475913, 6493763954, 6602331818, 6710179683, 6817307731, 6923716152, 7029405147, 7134374920, 7238625675, 7342157619,
  7444970956, 7547065894, 7648442638, 7749101393, 7849042369, 7948265774, 8046771814, 8144560693, 8241632611, 8337987766,
  8433626352, 8528548561, 8622754580, 8716244593, 8809018777, 8901077306, 8992420347, 9083048063, 9172960611, 9262158140,
  9350640796, 9438408718, 9525462037, 9611800876, 9697425348, 9782335558, 9866531600, 9950013560, 10032781512, 10114835519,
  10196175632, 10276801891, 10356714324, 10435912945, 10514397755, 10592168742, 10669225880, 10745569127, 10821198424, 10896113698,
  10970314857, 11043801792, 11116574376, 11188632463, 11259975887, 11330604463, 11400517983, 11469716218, 11538198916, 11605965802,
  11673016576, 11739350912, 11804968458, 11869868835, 11934051634, 11997516418, 12060262718, 12122290035, 12183597834, 12244185546,
  12304052565, 12363198246, 12421621905, 12479322814, 12536300203, 12592553254, 12648081102, 12702882831, 12756957469, 12810303987,
  12862921297, 12914808245, 12965963608, 13016386090, 13066074317, 13115026830, 13163242077, 13210718408, 13257454061, 13303447155,
  13348695672, 13393197444, 13436950126, 13479951163, 13522202678, 13563706839, 13604465695, 13644481131, 13683755080, 13722289438,
  13760086784, 13797148337, 13833475922, 13869071330, 13903936312, 13938072583, 13971481820, 14004165663, 14036125715, 14067363496,
  14097880534, 14127678319, 14156758303, 14185121901, 14212770490, 14239705361, 14265927814, 14291439112, 14316240480, 14340333103,
  14363718078, 14386396513, 14408369477, 14429638000, 14450203072, 14470065644, 14489226627, 14507686890, 14525447211, 14542508379,
  14558871142, 14574536209, 14589504245, 14603775873, 14617352351, 14630235452, 14642425540, 14653923052, 14664728263, 14674841406,
  14684262786, 14692992544, 14701030775, 14708378259, 14715034992, 14721000922, 14726275949, 14730859925, 14734752652, 14737953883,
  14740463450, 14742281003, 14743406139, 14743838401, 14743577417, 14742622621, 14740973392, 14738629194, 14735589290, 14731853326,
  14727420590, 14722290159, 14716461048, 14709932207, 14702702522, 14694770972, 14686136308, 14676797209, 14666752285, 14656000073,
  14644539207, 14632368071, 14619484969, 14605888126, 14591575946, 14576546622, 14560797859, 14544327689, 14527133958, 14509214242,
  14490566335, 14471187584, 14451075630, 14430227560, 14408640646, 14386311959, 14363238433, 14339416904, 14314844044, 14289516356,
  14263430224, 14236581878, 14208967388, 14180582672, 14151423432, 14121485370, 14090763798, 14059253817, 14026950308, 13993847917,
  13959941037, 13925223799, 13889690043, 13853333307, 13816146800, 13778123464, 13739255743, 13699535662, 13658954794, 13617504210,
  13575174429, 13531955363, 13487836244, 13442805574, 13396850935, 13349958920, 13302114980, 13253303217, 13203506145, 13152704323,
  13100875907, 13047995986, 12994034864, 12939598093, 12884693596, 12829307994, 12773422303, 12717044464, 12660171596, 12602894395,
  12545038560, 12486684378, 12427828836, 12368468882, 12308601421, 12248223314, 12187331379, 12125922391, 12063987174, 12001528316,
  11938542449, 11875026155, 11810975967, 11746388366, 11681253589, 11615574209, 11549346545, 11482566871, 11415231379, 11347329746,
  11278864533, 11209831774, 11140227415, 11070047347, 10999287395, 10927943315, 10856010792, 10783478511, 10710348945, 10636617556,
  10562279725, 10487330753, 10411765857, 10335667944, 10259105392, 10181896863, 10104051969, 10025550431, 9946386749, 9866570710,
  9786081225, 9704912502, 9623153657, 9540703498, 9457555844, 9373704419, 9289142785, 9203864387, 9117862548, 9031147565,
  8943695275, 8855498557, 8766550095, 8676860444, 8586403924, 8495172744, 8403177613, 8310391593, 8216863877, 8122547606,
  8027414524, 7931455626, 7834661634, 7737023052, 7638550990, 7539214537, 7439003411, 7337907072, 7235914639, 7133037424,
  7029241413, 6924514749, 6818845245, 6712254641, 6604713788, 6496157303, 6386625735, 6276092610, 6164520814, 6051936206,
  5938278626, 5823583498, 5707776427, 5590878614, 5472861267, 5353703563, 5233389593, 5111895083, 4989194555, 4865269113,
  4740095122, 4613648082, 4485904269, 4356831372, 4226425355, 4094630887, 3961416139, 3826747553, 3690589395, 3552903470,
  3413649998, 3272785425, 3130264324, 2986037358, 2840063079, 2692269624, 2542595195, 2390972763, 2237328807, 2081582637,
  1923645827, 1763419816, 1600799044, 1435652416, 1267838967, 1097196595, 923535714, 746633804, 566219203, 381960134,
  193436130, 0]

private def c172_m0 : List Nat :=
[0, 120613826, 240640547, 360080102, 478932421, 597197426, 714875028, 831965129, 948467622, 1064382389,
  1179709301, 1294448219, 1408598994, 1522161465, 1635135458, 1747520788, 1859317257, 1970524654, 2081142755, 2191171324,
  2300610108, 2409458842, 2517717245, 2625385021, 2732461858, 2838947428, 2944841385, 3050143367, 3154852994, 3258969866,
  3362493565, 3465423652, 3567759668, 3669501133, 3770647545, 3871198378, 3971153082, 4070511082, 4169271776, 4267434536,
  4364998704, 4461963593, 4558328485, 4654092629, 4749255239, 4843815493, 4937772530, 5031125448, 5123873303, 5216015104,
  5307549810, 5398476329, 5488793510, 5578500141, 5667594943, 5756076562, 5843943560, 5931194409, 6017827472, 6103840984,
  6189236313, 6274014808, 6358177801, 6441726605, 6524662875, 6606988413, 6688704463, 6769812250, 6850312957, 6930207775,
  7009497876, 7088184415, 7166268529, 7243751312, 7320633866, 7396917275, 7472602604, 7547690902, 7622183173, 7696080377,
  7769383508, 7842093598, 7914211551, 7985738227, 8056674577, 8127021506, 8196779929, 8265950882, 8334535187, 8402533618,
  8469946961, 8536776040, 8603021604, 8668684381, 8733765083, 8798264403, 8862183014, 8925521601, 8988280830, 9050461318,
  9112063664, 9173088476, 9233536346, 9293407906, 9352703708, 9411424189, 9469569832, 9527141098, 9584138974, 9640563427,
  9696414892, 9751693783, 9806400494, 9860535399, 9914098852, 9967091186, 10019512712, 10071363688, 10122644384, 10173355050,
  10223495913, 10273067180, 10322069036, 10370501608, 10418365037, 10465659442, 10512384919, 10558541542, 10604129325, 10649148296,
  10693598459, 10737479796, 10780792265, 10823535798, 10865710305, 10907315670, 10948351713, 10988818269, 11028715146, 11068042129,
  11106798975, 11144985414, 11182601662, 11219648329, 11256124968, 11292031191, 11327366493, 11362130341, 11396322262, 11429941662,
  11462987918, 11495460928, 11527360002, 11558684419, 11589433425, 11619606233, 11649202022, 11678219938, 11706659191, 11734518855,
  11761797968, 11788495531, 11814610612, 11840142136, 11865088988, 11889450122, 11913224341, 11936410741, 11959008152, 11981015244,
  12002430645, 12023252935, 12043480648, 12063112390, 12082146597, 12100581653, 12118415890, 12135647587, 12152275098, 12168296589,
  12183710168, 12198513883, 12212705919, 12226284303, 12239246692, 12251590993, 12263314971, 12274416187, 12284892369, 12294740906,
  12303959409, 12312545070, 12320495220, 12327807039, 12334477601, 12340503905, 12345882825, 12350611107, 12354685404, 12358102252,
  12360858064, 12362949135, 12364371594, 12365121568, 12365194886, 12364587215, 12363294051, 12361310710, 12358632310, 12355253768,
  12351169775, 12346374790, 12340863015, 12334628445, 12327664691, 12319965041, 12311522431, 12302329409, 12292378097, 12281660147,
  12270166684, 12257888269, 12244814752, 12230935220, 12216237876, 12200709884, 12184337180, 12167104190, 12148993481, 12129985235,
  12110055612, 12089741624, 12069041566, 12047953707, 12026476307, 12004669205, 11982559647, 11960053212, 11937148097, 11913838213,
  11890125985, 11866009554, 11841487040, 11816556542, 11791211753, 11765455124, 11739284694, 11712698482, 11685694486, 11658266160,
  11630406875, 11602123673, 11573423681, 11544286288, 11514704635, 11484695269, 11454251299, 11423375264, 11392088854, 11360356292,
  11328170435, 11295533775, 11262453739, 11228918122, 11194924495, 11160470388, 11125553324, 11090170783, 11054325320, 11018014386,
  10981230227, 10943970187, 10906236853, 10868027538, 10829350161, 10790191341, 10750532090, 10710380348, 10669733230, 10628681430,
  10587050644, 10544921155, 10502289949, 10459153969, 10415510117, 10371355253, 10326686191, 10281499701, 10235786606, 10189549489,
  10142784979, 10095489655, 10047660047, 9999292631, 9950377642, 9900917648, 9850908964, 9800347861, 9749230526, 9697546634,
  9645298740, 9592482875, 9539094980, 9485130942, 9430586581, 9375457649, 9319739826, 9263421793, 9206506018, 9148987958,
  9090862989, 9032126406, 8972773422, 8912886939, 8852535328, 8791537246, 8729902299, 8667610203, 8604655451, 8541047824,
  8476766228, 8411804863, 8346252839, 8280008956, 8213067028, 8145420770, 8077063738, 8007989369, 7938190978, 7867678854,
  7796428827, 7724433767, 7651686349, 7578197118, 7503940386, 7428908353, 7353111718, 7276523533, 7199192980, 7121073190,
  7042135896, 6962372082, 6881772458, 6800327515, 6718048351, 6634904042, 6550884293, 6465978549, 6380175916, 6293487690,
  6205879841, 6117340497, 6027857453, 5937452432, 5846096267, 5753723556, 5660374827, 5566023586, 5470632697, 5374227997,
  5276749302, 5178232011, 5078601702, 4977879549, 4876036731, 4773052395, 4668910599, 4563587035, 4457056189, 4349299127,
  4240292173, 4130010784, 4018431189, 3905521029, 3791276214, 3675641356, 3558584565, 3440072217, 3320068506, 3198535160,
  3075432314, 2950716320, 2824341649, 2696258851, 2566426353, 2434772151, 2301234289, 2165745559, 2028232235, 1888613391,
  1746800326, 1602694154, 1456188923, 1307153061, 1155445007, 1000901890, 843333102, 682514689, 518172842, 349972202,
  177485139, 0]

private def c172_out : List Nat :=
[0, 120613760, 240640415, 360079905, 478932160, 597197101, 714874639, 831964677, 948467107, 1064381812,
  1179708662, 1294447519, 1408598234, 1522160645, 1635134578, 1747519849, 1859316259, 1970523598, 2081141642, 2191170153,
  2300608881, 2409457559, 2517715906, 2625383627, 2732460409, 2838945925, 2944839829, 3050141759, 3154851333, 3258968153,
  3362491800, 3465421836, 3567757802, 3669499218, 3770645581, 3871196365, 3971151021, 4070508973, 4169269620, 4267432333,
  4364996455, 4461961298, 4558326145, 4654090244, 4749252810, 4843813020, 4937770014, 5031122890, 5123870703, 5216012462,
  5307547127, 5398473605, 5488790746, 5578497338, 5667592101, 5756073681, 5843940642, 5931191454, 6017824481, 6103837957,
  6189233251, 6274011711, 6358174669, 6441723439, 6524659675, 6606985180, 6688701197, 6769808952, 6850309628, 6930204415,
  7009494486, 7088180995, 7166265080, 7243747834, 7320630359, 7396913739, 7472599041, 7547687312, 7622179556, 7696076733,
  7769379838, 7842089902, 7914207830, 7985734482, 8056670808, 8127017714, 8196776114, 8265947045, 8334531328, 8402529738,
  8469943060, 8536772119, 8603017662, 8668680419, 8733761102, 8798260403, 8862178995, 8925517564, 8988276775, 9050457246,
  9112059575, 9173084371, 9233532224, 9293403768, 9352699554, 9411420020, 9469565648, 9527136900, 9584134762, 9640559202,
  9696410654, 9751689532, 9806396231, 9860531125, 9914094567, 9967086890, 10019508406, 10071359372, 10122640058, 10173350714,
  10223491568, 10273062826, 10322064674, 10370497238, 10418360659, 10465655056, 10512380526, 10558537143, 10604124920, 10649143885,
  10693594043, 10737475375, 10780787839, 10823531368, 10865705871, 10907311233, 10948347273, 10988813825, 11028710700, 11068037680,
  11106794523, 11144980960, 11182597206, 11219643872, 11256120510, 11292026732, 11327362034, 11362125882, 11396317803, 11429937204,
  11462983461, 11495456472, 11527355548, 11558679967, 11589428975, 11619601785, 11649197577, 11678215496, 11706654752, 11734514419,
  11761793536, 11788491103, 11814606189, 11840137718, 11865084575, 11889445714, 11913219939, 11936406345, 11959003762, 11981010861,
  12002426269, 12023248566, 12043476286, 12063108036, 12082142251, 12100577315, 12118411561, 12135643267, 12152270787, 12168292288,
  12183705877, 12198509602, 12212701648, 12226280042, 12239242441, 12251586752, 12263310740, 12274411968, 12284888161, 12294736710,
  12303955225, 12312540898, 12320491060, 12327802891, 12334473466, 12340499783, 12345878717, 12350607013, 12354681324, 12358098186,
  12360854012, 12362945097, 12364367570, 12365117559, 12365190892, 12364583236, 12363290088, 12361306762, 12358628378, 12355249852,
  12351165876, 12346370907, 12340859149, 12334624596, 12327660859, 12319961226, 12311518633, 12302325629, 12292374336, 12281656405,
  12270162961, 12257884564, 12244811066, 12230931553, 12216234229, 12200706257, 12184333573, 12167100603, 12148989914, 12129981688,
  12110052085, 12089738117, 12069038080, 12047950242, 12026472863, 12004665782, 11982556245, 11960049830, 11937144735, 11913834872,
  11890122665, 11866006255, 11841483761, 11816553284, 11791208516, 11765451908, 11739281499, 11712695308, 11685691332, 11658263027,
  11630403763, 11602120582, 11573420611, 11544283239, 11514701607, 11484692262, 11454248313, 11423372299, 11392085909, 11360353368,
  11328167532, 11295530893, 11262450878, 11228915282, 11194921675, 11160467589, 11125550546, 11090168026, 11054322584, 11018011670,
  10981227531, 10943967511, 10906234198, 10868024903, 10829347547, 10790188747, 10750529517, 10710377795, 10669730698, 10628678918,
  10587048152, 10544918684, 10502287498, 10459151539, 10415507708, 10371352864, 10326683822, 10281497353, 10235784278, 10189547182,
  10142782693, 10095487390, 10047657802, 9999290407, 9950375438, 9900915465, 9850906802, 9800345719, 9749228405, 9697544534,
  9645296660, 9592480816, 9539092941, 9485128923, 9430584583, 9375455672, 9319737870, 9263419858, 9206504104, 9148986065,
  9090861117, 9032124555, 8972771592, 8912885129, 8852533539, 8791535477, 8729900551, 8667608475, 8604653743, 8541046136,
  8476764560, 8411803215, 8346251211, 8280007349, 8213065441, 8145419204, 8077062193, 8007987845, 7938189475, 7867677372,
  7796427366, 7724432326, 7651684928, 7578195718, 7503939007, 7428906995, 7353110381, 7276522216, 7199191684, 7121071915,
  7042134642, 6962370848, 6881771244, 6800326322, 6718047179, 6634902891, 6550883163, 6465977440, 6380174828, 6293486622,
  6205878794, 6117339471, 6027856447, 5937451447, 5846095302, 5753722611, 5660373902, 5566022682, 5470631814, 5374227135,
  5276748461, 5178231191, 5078600903, 4977878771, 4876035974, 4773051658, 4668909882, 4563586338, 4457055513, 4349298471,
  4240291537, 4130010169, 4018430595, 3905520455, 3791275660, 3675640822, 3558584052, 3440071724, 3320068034, 3198534708,
  3075431882, 2950715908, 2824341258, 2696258481, 2566426004, 2434771823, 2301233982, 2165745273, 2028231970, 1888613147,
  1746800103, 1602693951, 1456188740, 1307152899, 1155444865, 1000901768, 843333000, 682514607, 518172781, 349972161,
  177485119, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 401 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 271 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 75519825 76105250 1000000 tailC_130_1024 271 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 159108814918 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    159108814918 * 585425 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 401, (runPrimalTours 401 130 1024 60 (gsInitList180 401)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 401) (b := 130) (epsP := 1024) (s_sub_b := 271) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 75519825) (bp := 76105250) (p := 585425) (q := 1000000)
    (D := 1000000000) (A := 159108814918) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 401 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 229) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 401 172 44000 3 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 229) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 401 172 44000 17 u130 = c172_out := by
  have ha0 : runPrimalTours 401 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 401 172 44000 17 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 401 172 44000 t u130) (show (17 : Nat) = 14 + 3 from rfl)).trans
      ((runPrimalTours_add 401 172 44000 14 3 u130).trans
        ((congrArg (runPrimalTours 401 172 44000 3) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 401 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 401 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 120613756 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 401 W14_D_FIN W14_EPS_172 (runCone 401 w14OuterCone c172_out) = 120613756 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 120613756 D24 (364001 * 364001) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 401 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 401 401 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 401 401 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 401, (gsSchedUQ24_180 401 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 401 w14OuterStages = (runPrimalTours 401 172 W14_EPS_172 17 (runPrimalTours 401 130 W14_EPS_PRE 60 (gsInitList180 401))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 401 w14OuterStages = (runPrimalTours 401 172 44000 17 (runPrimalTours 401 130 1024 60 (gsInitList180 401))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 17 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 401 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 401) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 401) (le_refl 401)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 401) (le_refl 401)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 120613756 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 401 W14_D_FIN W14_EPS_172
            (runCone 401 w14OuterCone (gsSchedUQ24_180 401 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 401 W14_D_FIN W14_EPS_172 (runCone 401 w14OuterCone c172_out) := hmono_n
      _ = 120613756 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((120613756 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((364001 * 364001 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
