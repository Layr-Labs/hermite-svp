import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 426` Hermite Multiplier (`gamma = 450487 / 10000 = 45.048700`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x20` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `127766573` (`gamma_exact = 45.048541 <= 45.048700`).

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
def W14_GAMMA_NUM : Nat := 450487
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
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
[0, 1073502400, 2141953024, 3205351872, 4263698944, 5316994240, 6365237760, 7408429504, 8446569472, 9479657664,
  10507694080, 11530678720, 12548611584, 13561492672, 14569321984, 15572099520, 16569825280, 17562499264, 18550121472, 19532691904,
  20510210560, 21482677440, 22450092544, 23412455872, 24369767424, 25322027200, 26269235200, 27211391424, 28148495872, 29080548544,
  30007549440, 30929498560, 31846395904, 32758241472, 33665035264, 34566777280, 35463467520, 36355105984, 37241692672, 38123227584,
  38999710720, 39871142080, 40737521664, 41598849472, 42455125504, 43306349760, 44152522240, 44993642944, 45829711872, 46660729024,
  47486694400, 48307608000, 49123469824, 49934279872, 50740038144, 51540744640, 52336399360, 53127002304, 53912553472, 54693052864,
  55468500480, 56238896320, 57004240384, 57764532672, 58519773184, 59269961920, 60015098880, 60755184064, 61490217472, 62220199104,
  62945128960, 63665007040, 64379833344, 65089607872, 65794330624, 66494001600, 67188620800, 67878188224, 68562703872, 69242167744,
  69916579840, 70585940160, 71250248704, 71909505472, 72563710464, 73212863680, 73856965120, 74496014784, 75130012672, 75758958784,
  76382853120, 77001695680, 77615486464, 78224225472, 78827912704, 79426548160, 80020131840, 80608663744, 81192143872, 81770572224,
  82343948800, 82912273600, 83475546624, 84033767872, 84586937344, 85135055040, 85678120960, 86216135104, 86749097472, 87277008064,
  87799866880, 88317673920, 88830429184, 89338132672, 89840784384, 90338384320, 90830932480, 91318428864, 91800873472, 92278266304,
  92750607360, 93217896640, 93680134144, 94137319872, 94589453824, 95036536000, 95478566400, 95915545024, 96347471872, 96774346944,
  97196170240, 97612941760, 98024661504, 98431329472, 98832945664, 99229510080, 99621022720, 100007483584, 100388892672, 100765249984,
  101136555520, 101502809280, 101864011264, 102220161472, 102571259904, 102917306560, 103258301440, 103594244544, 103925135872, 104250975424,
  104571763200, 104887499200, 105198183424, 105503815872, 105804396544, 106099925440, 106390402560, 106675827904, 106956201472, 107231523264,
  107501793280, 107767011520, 108027177984, 108282292672, 108532355584, 108777366720, 109017326080, 109252233664, 109482089472, 109706893504,
  109926645760, 110141346240, 110350994944, 110555591872, 110755137024, 110949630400, 111139072000, 111323461824, 111502799872, 111677086144,
  111846320640, 112010503360, 112169634304, 112323713472, 112472740864, 112616716480, 112755640320, 112889512384, 113018332672, 113142101184,
  113260817920, 113374482880, 113483096064, 113586657472, 113685167104, 113778624960, 113867031040, 113950385344, 114028687872, 114101938624,
  114170137600, 114233284800, 114291380224, 114344423872, 114392415744, 114435355840, 114473244160, 114506080704, 114533865472, 114556598464,
  114574279680, 114586909120, 114594486784, 114597012672, 114594486784, 114586909120, 114574279680, 114556598464, 114533865472, 114506080704,
  114473244160, 114435355840, 114392415744, 114344423872, 114291380224, 114233284800, 114170137600, 114101938624, 114028687872, 113950385344,
  113867031040, 113778624960, 113685167104, 113586657472, 113483096064, 113374482880, 113260817920, 113142101184, 113018332672, 112889512384,
  112755640320, 112616716480, 112472740864, 112323713472, 112169634304, 112010503360, 111846320640, 111677086144, 111502799872, 111323461824,
  111139072000, 110949630400, 110755137024, 110555591872, 110350994944, 110141346240, 109926645760, 109706893504, 109482089472, 109252233664,
  109017326080, 108777366720, 108532355584, 108282292672, 108027177984, 107767011520, 107501793280, 107231523264, 106956201472, 106675827904,
  106390402560, 106099925440, 105804396544, 105503815872, 105198183424, 104887499200, 104571763200, 104250975424, 103925135872, 103594244544,
  103258301440, 102917306560, 102571259904, 102220161472, 101864011264, 101502809280, 101136555520, 100765249984, 100388892672, 100007483584,
  99621022720, 99229510080, 98832945664, 98431329472, 98024661504, 97612941760, 97196170240, 96774346944, 96347471872, 95915545024,
  95478566400, 95036536000, 94589453824, 94137319872, 93680134144, 93217896640, 92750607360, 92278266304, 91800873472, 91318428864,
  90830932480, 90338384320, 89840784384, 89338132672, 88830429184, 88317673920, 87799866880, 87277008064, 86749097472, 86216135104,
  85678120960, 85135055040, 84586937344, 84033767872, 83475546624, 82912273600, 82343948800, 81770572224, 81192143872, 80608663744,
  80020131840, 79426548160, 78827912704, 78224225472, 77615486464, 77001695680, 76382853120, 75758958784, 75130012672, 74496014784,
  73856965120, 73212863680, 72563710464, 71909505472, 71250248704, 70585940160, 69916579840, 69242167744, 68562703872, 67878188224,
  67188620800, 66494001600, 65794330624, 65089607872, 64379833344, 63665007040, 62945128960, 62220199104, 61490217472, 60755184064,
  60015098880, 59269961920, 58519773184, 57764532672, 57004240384, 56238896320, 55468500480, 54693052864, 53912553472, 53127002304,
  52336399360, 51540744640, 50740038144, 49934279872, 49123469824, 48307608000, 47486694400, 46660729024, 45829711872, 44993642944,
  44152522240, 43306349760, 42455125504, 41598849472, 40737521664, 39871142080, 38999710720, 38123227584, 37241692672, 36355105984,
  35463467520, 34566777280, 33665035264, 32758241472, 31846395904, 30929498560, 30007549440, 29080548544, 28148495872, 27211391424,
  26269235200, 25322027200, 24369767424, 23412455872, 22450092544, 21482677440, 20510210560, 19532691904, 18550121472, 17562499264,
  16569825280, 15572099520, 14569321984, 13561492672, 12548611584, 11530678720, 10507694080, 9479657664, 8446569472, 7408429504,
  6365237760, 5316994240, 4263698944, 3205351872, 2141953024, 1073502400, 0]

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
[0, 154237212, 307755947, 460556230, 612638083, 764001526, 914646577, 1064573251, 1213781560, 1362271513,
  1510043116, 1657096372, 1803431279, 1949047833, 2093946025, 2238125842, 2381587266, 2524330274, 2666354838, 2807660925,
  2948248497, 3088117508, 3227267908, 3365699639, 3503412636, 3640406827, 3776682132, 3912238462, 4047075721, 4181193802,
  4314592589, 4447271956, 4579231766, 4710471870, 4840992107, 4970792301, 5099872265, 5228231794, 5355870668, 5482788648,
  5608985515, 5734461066, 5859215117, 5983247499, 6106558060, 6229146663, 6351013192, 6472157542, 6592579622, 6712279356,
  6831256682, 6949511551, 7067043928, 7183853791, 7299941130, 7415305947, 7529948255, 7643868080, 7757065457, 7869540434,
  7981293067, 8092323422, 8202631575, 8312217612, 8421081626, 8529223719, 8636644001, 8743342589, 8849319608, 8954575190,
  9059109474, 9162922604, 9266014730, 9368386008, 9470036600, 9570966670, 9671176389, 9770665932, 9869435476, 9967485203,
  10064815302, 10161425976, 10257317428, 10352489862, 10446943484, 10540678500, 10633695116, 10725993539, 10817573973, 10908436628,
  10998581712, 11088009431, 11176719988, 11264713584, 11351990417, 11438550682, 11524394570, 11609522268, 11693933959, 11777629821,
  11860610028, 11942874748, 12024424143, 12105258369, 12185377577, 12264781912, 12343471513, 12421446511, 12498707029, 12575253180,
  12651085068, 12726202789, 12800606428, 12874296058, 12947271743, 13019533534, 13091081472, 13161915583, 13232035883, 13301442371,
  13370135036, 13438113853, 13505378778, 13571929754, 13637766707, 13702889544, 13767298158, 13830992420, 13893972186, 13956237289,
  14017787543, 14078622742, 14138742656, 14198147033, 14256835598, 14314808051, 14372064066, 14428603291, 14484425347, 14539529825,
  14593916287, 14647584266, 14700533261, 14752762739, 14804272130, 14855060828, 14905128188, 14954473525, 15003096113, 15050995181,
  15098169911, 15144619438, 15190342845, 15235339162, 15279607359, 15323146348, 15365954975, 15408032017, 15449376178, 15489986084,
  15529860276, 15568997202, 15607395211, 15645052543, 15681967315, 15718137511, 15753560961, 15788235321, 15822158037, 15855331231,
  15887757071, 15919437605, 15950374720, 15980570348, 16010026385, 16038745410, 16066728641, 16093977905, 16120494991, 16146281652,
  16171339601, 16195670517, 16219276039, 16242157770, 16264317230, 16285755946, 16306475409, 16326477072, 16345762349, 16364332617,
  16382189166, 16399333298, 16415766275, 16431489322, 16446503624, 16460810278, 16474410392, 16487305035, 16499495237, 16510981988,
  16521766239, 16531848900, 16541230842, 16549912842, 16557895689, 16565180131, 16571766876, 16577656590, 16582849897, 16587348054,
  16591152834, 16594264601, 16596683791, 16598410681, 16599445503, 16599788562, 16599439999, 16598399909, 16596669072, 16594247484,
  16591135093, 16587331799, 16582837454, 16577651860, 16571774769, 16565206015, 16557945247, 16549992061, 16541346002, 16532006697,
  16521973580, 16511246030, 16499823511, 16487705286, 16474891001, 16461379944, 16447171192, 16432263760, 16416656598, 16400348592,
  16383338721, 16365625735, 16347208315, 16328085070, 16308254537, 16287715350, 16266465892, 16244504469, 16221829304, 16198438803,
  16174331158, 16149504073, 16123955582, 16097683530, 16070685493, 16042959264, 16014502192, 15985311917, 15955385526, 15924720290,
  15893313282, 15861161435, 15828261585, 15794610404, 15760204395, 15725039942, 15689113274, 15652420463, 15614957426, 15576719865,
  15537703482, 15497903588, 15457315285, 15415933455, 15373752743, 15330767542, 15286971983, 15242359906, 15196924849, 15150660021,
  15103558364, 15055612321, 15006813919, 14957154730, 14906625825, 14855217723, 14802920336, 14749722896, 14695613905, 14640580945,
  14584610609, 14527688347, 14469798263, 14410922870, 14351042727, 14290135989, 14228177747, 14165138303, 14101623211, 14037640393,
  13973176470, 13908212458, 13842756298, 13776805109, 13710449587, 13643515431, 13576082928, 13508149065, 13439710790, 13370765007,
  13301308579, 13231338323, 13160851014, 13089837476, 13018300297, 12946236108, 12873641493, 12800512984, 12726847062, 12652633964,
  12577876263, 12502570277, 12426712282, 12350298468, 12273318514, 12195774979, 12117663899, 12038981218, 11959722829, 11879884555,
  11799462154, 11718451309, 11636840706, 11554632819, 11471823109, 11388406957, 11304379663, 11219736446, 11134560212, 11048919339,
  10962632489, 10875709274, 10788129415, 10699887411, 10610993050, 10521425244, 10431178200, 10340341034, 10248812554, 10156586579,
  10063656833, 9970016878, 9875660159, 9780579998, 9684786694, 9588256083, 9490981044, 9392954261, 9294186289, 9194651447,
  9094341946, 8993268494, 8891404153, 8788798116, 8685403523, 8581192120, 8476154901, 8370282588, 8263565685, 8156015302,
  8047600528, 7938311081, 7828136421, 7717065667, 7605110131, 7492235799, 7378430814, 7263682988, 7148014063, 7031394889,
  6913760083, 6795150193, 6675538747, 6554888630, 6433225701, 6310489800, 6186716351, 6061830959, 5935854824, 5808759156,
  5680523131, 5551130839, 5420558007, 5288779158, 5155775394, 5021523081, 4885997720, 4749175586, 4611024368, 4471540030,
  4330667241, 4188374172, 4044627265, 3899390785, 3752626539, 3604294746, 3454351851, 3302752429, 3149447141, 2994394541,
  2837522765, 2678770015, 2518069262, 2355346984, 2190522492, 2023507360, 1854203028, 1682503935, 1508278986, 1331387216,
  1151666523, 968927321, 782947089, 593454167, 400116776, 202514451, 0]

private def eVec130 : List Nat :=
[0, 11702878, 23347780, 34934299, 46462034, 57930590, 69339577, 80688607, 91977301, 103205283,
  114372181, 125477630, 136521269, 147502741, 158421696, 169277787, 180070672, 190800015, 201465483, 212066749,
  222603492, 233075392, 243482138, 253823420, 264098935, 274308384, 284451471, 294527908, 304537409, 314479693,
  324354484, 334161509, 343900502, 353571199, 363173342, 372706677, 382170954, 391565928, 400891357, 410147005,
  419332642, 428448047, 437493007, 446467315, 455370771, 464203185, 472964371, 481654151, 490272355, 498818820,
  507293387, 515695907, 524026236, 532284236, 540469777, 548582733, 556622987, 564590425, 572484942, 580306437,
  588054815, 595729988, 603331873, 610860391, 618315473, 625697050, 633005061, 640239452, 647400170, 654487172,
  661500416, 668439866, 675305493, 682097271, 688815178, 695459199, 702029321, 708525539, 714947849, 721296252,
  727570756, 733771371, 739898111, 745950995, 751930046, 757835291, 763666760, 769424490, 775108517, 780718885,
  786255639, 791718830, 797108510, 802424737, 807667570, 812837074, 817933316, 822956365, 827906296, 832783186,
  837587114, 842318163, 846976420, 851561974, 856074917, 860515344, 864883352, 869179042, 873402518, 877553885,
  881633252, 885640730, 889576433, 893440478, 897232982, 900954068, 904603859, 908182480, 911690059, 915126728,
  918492618, 921787865, 925012605, 928166977, 931251122, 934265182, 937209304, 940083633, 942888319, 945623512,
  948289363, 950886028, 953413663, 955872424, 958262471, 960583965, 962837068, 965021944, 967138758, 969187679,
  971168873, 973082512, 974928765, 976707807, 978419810, 980064951, 981643405, 983155350, 984600966, 985980433,
  987293931, 988541644, 989723754, 990840447, 991891908, 992878324, 993799882, 994656771, 995449181, 996177302,
  996841326, 997441444, 997977849, 998450737, 998860300, 999206735, 999490238, 999711005, 999869234, 999965407,
  1000000000, 999973487, 999886339, 999739022, 999531998, 999265727, 998940664, 998557262, 998115970, 997617233,
  997061493, 996449188, 995780753, 995056620, 994277218, 993442972, 992554304, 991611631, 990615371, 989565934,
  988463730, 987309165, 986102642, 984844560, 983535316, 982175304, 980764913, 979304532, 977794545, 976235333,
  974627276, 972970749, 971266125, 969513774, 967714062, 965867355, 963974014, 962034397, 960048861, 958017758,
  955941440, 953820254, 951654544, 949444655, 947190925, 944893692, 942553290, 940170051, 937744306, 935276380,
  932766599, 930215285, 927622756, 924989330, 922315321, 919601042, 916846803, 914052910, 911219669, 908347383,
  905436352, 902486873, 899499243, 896473756, 893410701, 890310369, 887173046, 883999017, 880788563, 877541966,
  874259503, 870941450, 867588081, 864199667, 860776478, 857318782, 853826844, 850300928, 846741294, 843148202,
  839521910, 835862673, 832170744, 828446375, 824689815, 820901312, 817081112, 813229459, 809346593, 805432757,
  801488187, 797513121, 793507792, 789472434, 785407277, 781312551, 777188484, 773035300, 768853224, 764642479,
  760403284, 756135859, 751840420, 747517184, 743166363, 738788171, 734382818, 729950512, 725491461, 721005871,
  716493946, 711955889, 707391899, 702802178, 698186923, 693546330, 688880594, 684189909, 679474467, 674734457,
  669970070, 665181492, 660368909, 655532507, 650672468, 645788975, 640882207, 635952344, 631022481, 626092618,
  621162755, 616232892, 611303029, 606373166, 601443303, 596513440, 591583577, 586653714, 581723851, 576793988,
  571864125, 566934262, 562004399, 557074536, 552144673, 547214810, 542284947, 537355084, 532425221, 527495358,
  522565495, 517635632, 512705769, 507775906, 502846043, 497916180, 492986317, 488056454, 483126591, 478196728,
  473266865, 468337002, 463407139, 458477276, 453547413, 448617550, 443687687, 438757824, 433827961, 428898098,
  423968235, 419038372, 414108509, 409178646, 404248783, 399318920, 394389057, 389459194, 384529331, 379599468,
  374669605, 369739742, 364809879, 359880016, 354950153, 350020290, 345090427, 340160564, 335230701, 330300838,
  325370975, 320441112, 315511249, 310581386, 305651523, 300721660, 295791797, 290861934, 285932071, 281002208,
  276072345, 271142482, 266212619, 261282756, 256352893, 251423030, 246493167, 241563304, 236633441, 231703578,
  226773715, 221843852, 216913989, 211984126, 207054263, 202124400, 197194537, 192264674, 187334811, 182404948,
  177475085, 172545222, 167615359, 162685496, 157755633, 152825770, 147895907, 142966044, 138036181, 133106318,
  128176455, 123246592, 118316729, 113386866, 108457003, 103527140, 98597277, 93667414, 88737551, 83807688,
  78877824, 73947960, 69018096, 64088232, 59158368, 54228504, 49298640, 44368776, 39438912, 34509048,
  29579184, 24649320, 19719456, 14789592, 9859728, 4929864, 0]

private def u130 : List Nat :=
[0, 154237213, 307755948, 460556231, 612638084, 764001527, 914646578, 1064573252, 1213781561, 1362271514,
  1510043117, 1657096373, 1803431280, 1949047834, 2093946026, 2238125843, 2381587267, 2524330275, 2666354839, 2807660926,
  2948248498, 3088117509, 3227267909, 3365699640, 3503412637, 3640406828, 3776682133, 3912238463, 4047075722, 4181193803,
  4314592590, 4447271957, 4579231767, 4710471871, 4840992108, 4970792302, 5099872266, 5228231795, 5355870669, 5482788649,
  5608985516, 5734461067, 5859215118, 5983247500, 6106558061, 6229146664, 6351013193, 6472157543, 6592579623, 6712279357,
  6831256683, 6949511552, 7067043929, 7183853792, 7299941131, 7415305948, 7529948256, 7643868081, 7757065458, 7869540435,
  7981293068, 8092323423, 8202631576, 8312217613, 8421081627, 8529223720, 8636644002, 8743342590, 8849319609, 8954575191,
  9059109475, 9162922605, 9266014731, 9368386009, 9470036601, 9570966671, 9671176390, 9770665933, 9869435477, 9967485204,
  10064815303, 10161425977, 10257317429, 10352489863, 10446943485, 10540678501, 10633695117, 10725993540, 10817573974, 10908436629,
  10998581713, 11088009432, 11176719989, 11264713585, 11351990418, 11438550683, 11524394571, 11609522269, 11693933960, 11777629822,
  11860610029, 11942874749, 12024424144, 12105258370, 12185377578, 12264781913, 12343471514, 12421446512, 12498707030, 12575253181,
  12651085069, 12726202790, 12800606429, 12874296059, 12947271744, 13019533535, 13091081473, 13161915584, 13232035884, 13301442372,
  13370135037, 13438113854, 13505378779, 13571929755, 13637766708, 13702889545, 13767298159, 13830992421, 13893972187, 13956237290,
  14017787544, 14078622743, 14138742657, 14198147034, 14256835599, 14314808052, 14372064067, 14428603292, 14484425348, 14539529826,
  14593916288, 14647584267, 14700533262, 14752762740, 14804272131, 14855060829, 14905128189, 14954473526, 15003096114, 15050995182,
  15098169912, 15144619439, 15190342846, 15235339163, 15279607360, 15323146349, 15365954976, 15408032018, 15449376179, 15489986085,
  15529860277, 15568997203, 15607395212, 15645052544, 15681967316, 15718137512, 15753560962, 15788235322, 15822158038, 15855331232,
  15887757072, 15919437606, 15950374721, 15980570349, 16010026386, 16038745411, 16066728642, 16093977906, 16120494992, 16146281653,
  16171339602, 16195670518, 16219276040, 16242157771, 16264317231, 16285755947, 16306475410, 16326477073, 16345762350, 16364332618,
  16382189167, 16399333299, 16415766276, 16431489323, 16446503625, 16460810279, 16474410393, 16487305036, 16499495238, 16510981989,
  16521766240, 16531848901, 16541230843, 16549912843, 16557895690, 16565180132, 16571766877, 16577656591, 16582849898, 16587348055,
  16591152835, 16594264602, 16596683792, 16598410682, 16599445504, 16599788563, 16599440000, 16598399910, 16596669073, 16594247485,
  16591135094, 16587331800, 16582837455, 16577651861, 16571774770, 16565206016, 16557945248, 16549992062, 16541346003, 16532006698,
  16521973581, 16511246031, 16499823512, 16487705287, 16474891002, 16461379945, 16447171193, 16432263761, 16416656599, 16400348593,
  16383338722, 16365625736, 16347208316, 16328085071, 16308254538, 16287715351, 16266465893, 16244504470, 16221829305, 16198438804,
  16174331159, 16149504074, 16123955583, 16097683531, 16070685494, 16042959265, 16014502193, 15985311918, 15955385527, 15924720291,
  15893313283, 15861161436, 15828261586, 15794610405, 15760204396, 15725039943, 15689113275, 15652420464, 15614957427, 15576719866,
  15537703483, 15497903589, 15457315286, 15415933456, 15373752744, 15330767543, 15286971984, 15242359907, 15196924850, 15150660022,
  15103558365, 15055612322, 15006813920, 14957154731, 14906625826, 14855217724, 14802920337, 14749722897, 14695613906, 14640580946,
  14584610610, 14527688348, 14469798264, 14410922871, 14351042728, 14290135990, 14228177748, 14165138304, 14101623212, 14037640394,
  13973176471, 13908212459, 13842756299, 13776805110, 13710449588, 13643515432, 13576082929, 13508149066, 13439710791, 13370765008,
  13301308580, 13231338324, 13160851015, 13089837477, 13018300298, 12946236109, 12873641494, 12800512985, 12726847063, 12652633965,
  12577876264, 12502570278, 12426712283, 12350298469, 12273318515, 12195774980, 12117663900, 12038981219, 11959722830, 11879884556,
  11799462155, 11718451310, 11636840707, 11554632820, 11471823110, 11388406958, 11304379664, 11219736447, 11134560213, 11048919340,
  10962632490, 10875709275, 10788129416, 10699887412, 10610993051, 10521425245, 10431178201, 10340341035, 10248812555, 10156586580,
  10063656834, 9970016879, 9875660160, 9780579999, 9684786695, 9588256084, 9490981045, 9392954262, 9294186290, 9194651448,
  9094341947, 8993268495, 8891404154, 8788798117, 8685403524, 8581192121, 8476154902, 8370282589, 8263565686, 8156015303,
  8047600529, 7938311082, 7828136422, 7717065668, 7605110132, 7492235800, 7378430815, 7263682989, 7148014064, 7031394890,
  6913760084, 6795150194, 6675538748, 6554888631, 6433225702, 6310489801, 6186716352, 6061830960, 5935854825, 5808759157,
  5680523132, 5551130840, 5420558008, 5288779159, 5155775395, 5021523082, 4885997721, 4749175587, 4611024369, 4471540031,
  4330667242, 4188374173, 4044627266, 3899390786, 3752626540, 3604294747, 3454351852, 3302752430, 3149447142, 2994394542,
  2837522766, 2678770016, 2518069263, 2355346985, 2190522493, 2023507361, 1854203029, 1682503936, 1508278987, 1331387217,
  1151666524, 968927322, 782947090, 593454168, 400116777, 202514452, 0]

private def c172_m0 : List Nat :=
[0, 127766920, 254946043, 381537457, 507541247, 632957496, 757786284, 882027685, 1005681769, 1128748600,
  1251228238, 1373120737, 1494426146, 1615144509, 1735275863, 1854820240, 1973777667, 2092148163, 2209931741, 2327128408,
  2443738164, 2559761004, 2675196916, 2790045880, 2904307868, 3017982845, 3131070767, 3243571582, 3355485229, 3466811639,
  3577550732, 3687702420, 3797266606, 3906243182, 4014632029, 4122433019, 4229646014, 4336270864, 4442307408, 4547755472,
  4652614871, 4756885407, 4860566870, 4963659035, 5066161665, 5168074509, 5269397301, 5370129760, 5470271590, 5569822479,
  5668782099, 5767150105, 5864926134, 5962109805, 6058700720, 6154698459, 6250102584, 6344912637, 6439128137, 6532748582,
  6625773446, 6718202179, 6810034206, 6901268926, 6991905709, 7081943899, 7171382808, 7260221718, 7348459878, 7436096502,
  7523130768, 7609561815, 7695388742, 7780610604, 7865226410, 7949235119, 8032635639, 8115426819, 8197607448, 8279176245,
  8360131857, 8440472847, 8520197686, 8599304737, 8677792236, 8755661549, 8832914027, 8909551001, 8985573784, 9060984031,
  9135783544, 9209973567, 9283555326, 9356530003, 9428898789, 9500662857, 9571823361, 9642381438, 9712338183, 9781694696,
  9850452062, 9918611347, 9986173599, 10053139823, 10119510978, 10185288059, 10250472096, 10315063995, 10379064615, 10442474908,
  10505295778, 10567528141, 10629173032, 10690231273, 10750703639, 10810590916, 10869893927, 10928613421, 10986750127, 11044304757,
  11101278002, 11157670537, 11213483047, 11268716198, 11323370606, 11377446870, 11430945599, 11483867384, 11536212858, 11587982572,
  11639176964, 11689796516, 11739841690, 11789313473, 11838211832, 11886537201, 11934289995, 11981470608, 12028079414, 12074116766,
  12119582997, 12164478419, 12208803290, 12252557880, 12295742438, 12338357192, 12380402349, 12421878093, 12462784552, 12503121866,
  12542890155, 12582089515, 12620720020, 12658781684, 12696274534, 12733198575, 12769553789, 12805340133, 12840557541, 12875205921,
  12909285158, 12942795072, 12975735497, 13008106243, 13039907093, 13071137805, 13101798109, 13131888221, 13161408751, 13190359252,
  13218739335, 13246548496, 13273786202, 13300451980, 13326545236, 13352065347, 13377012211, 13401385138, 13425183407, 13448406263,
  13471052920, 13493122558, 13514614321, 13535527420, 13555860929, 13575613886, 13594785292, 13613374215, 13631379580, 13648800272,
  13665635245, 13681883302, 13697543540, 13712614787, 13727095715, 13740984950, 13754281073, 13766982618, 13779088192, 13790596229,
  13801505114, 13811813180, 13821518705, 13830620043, 13839115360, 13847002764, 13854280303, 13860946162, 13866998368, 13872434578,
  13877252699, 13881450496, 13885025531, 13887975530, 13890297884, 13891990203, 13893049679, 13893473643, 13893259275, 13892403649,
  13890903764, 13888756495, 13885958587, 13882506693, 13878397349, 13873626968, 13868191845, 13862088109, 13855311888, 13847859010,
  13839725142, 13830905781, 13821396241, 13811191642, 13800286900, 13788676707, 13776355521, 13763317544, 13749556771, 13735066813,
  13719840958, 13703872143, 13687152916, 13669675398, 13651431241, 13632411570, 13612606946, 13592007220, 13570601478, 13548377923,
  13525323720, 13501424804, 13476665601, 13451028679, 13424494219, 13397038381, 13369198178, 13340971905, 13312357831, 13283354216,
  13254020899, 13224385126, 13194352476, 13163921146, 13133085047, 13101846604, 13070203958, 13038155229, 13005698516, 12972827512,
  12939544668, 12905848023, 12871735596, 12837205385, 12802250844, 12766865344, 12731055927, 12694829720, 12658166112, 12621058244,
  12583522663, 12545552478, 12507150228, 12468337603, 12429078826, 12389366754, 12349203879, 12308597628, 12267535796, 12226015954,
  12184035632, 12141592353, 12098683597, 12055311919, 12011474769, 11967164395, 11922378140, 11877118591, 11831383061, 11785179469,
  11738494434, 11691308968, 11643631011, 11595457678, 11546879663, 11497722662, 11448066958, 11397909537, 11347247342, 11296077275,
  11244396195, 11192200918, 11139488213, 11086248903, 11032485571, 10978194846, 10923373307, 10868017484, 10812123853, 10755682649,
  10698696440, 10641161541, 10583074223, 10524430673, 10465220566, 10405446457, 10345104377, 10284190267, 10222700014, 10160629438,
  10097974291, 10034730253, 9970886005, 9906444015, 9841399740, 9775748556, 9709485758, 9642606559, 9575193861, 9507316035,
  9438791738, 9369630576, 9299812265, 9229331298, 9158197456, 9086389645, 9013902065, 8940823826, 8867053728, 8792585584,
  8717413111, 8641529864, 8564929280, 8487604674, 8409566335, 8330790093, 8251268818, 8170995185, 8089979739, 8008196792,
  7925638544, 7842315694, 7758201294, 7673344526, 7587698521, 7501235012, 7413944983, 7325819144, 7236847986, 7147042607,
  7056372083, 6964826119, 6872394160, 6779065312, 6684850871, 6589716807, 6493651248, 6396641989, 6298710753, 6199828373,
  6099929447, 5999054503, 5897177047, 5794259943, 5690329028, 5585324118, 5479280612, 5372124088, 5263875720, 5154506687,
  5043996136, 4932328125, 4819478346, 4705421285, 4590138008, 4473604839, 4355797235, 4236691425, 4116255050, 3994484020,
  3871322947, 3746739941, 3620701378, 3493171452, 3364111891, 3233482830, 3101240621, 2967339735, 2831730722, 2694372009,
  2555191592, 2414127515, 2271112570, 2126073031, 1978927972, 1829588692, 1677956305, 1523924859, 1367362782, 1208128513,
  1046059181, 880964178, 712619550, 540751488, 365024632, 185011354, 0]

private def c172_out : List Nat :=
[0, 127766575, 254945355, 381536429, 507539881, 632955795, 757784250, 882025320, 1005679075, 1128745580,
  1251224894, 1373117071, 1494422161, 1615140207, 1735271247, 1854815312, 1973772429, 2092142617, 2209925890, 2327122254,
  2443731710, 2559754252, 2675189868, 2790038539, 2904300237, 3017974926, 3131062562, 3243563093, 3355476459, 3466802590,
  3577541407, 3687692821, 3797256735, 3906233041, 4014621622, 4122422348, 4229635081, 4336259672, 4442295959, 4547743768,
  4652602915, 4756873201, 4860554416, 4963646336, 5066148724, 5168061328, 5269383882, 5370116106, 5470257703, 5569808362,
  5668767754, 5767135534, 5864911340, 5962094791, 6058685488, 6154683012, 6250086924, 6344896766, 6439112058, 6532732297,
  6625756958, 6718185490, 6810017318, 6901251841, 6991888431, 7081926429, 7171365149, 7260203873, 7348441849, 7436078292,
  7523112379, 7609543250, 7695370003, 7780591693, 7865207329, 7949215871, 8032616226, 8115407244, 8197587713, 8279156353,
  8360111810, 8440452648, 8520177337, 8599284240, 8677771593, 8755640763, 8832893100, 8909529935, 8985552582, 9060962695,
  9135762077, 9209951971, 9283533603, 9356508156, 9428876820, 9500640768, 9571801154, 9642359116, 9712315747, 9781672150,
  9850429408, 9918588587, 9986150735, 10053116856, 10119487911, 10185264894, 10250448836, 10315040641, 10379041170, 10442451373,
  10505272156, 10567504434, 10629149242, 10690207402, 10750679689, 10810566889, 10869869825, 10928589246, 10986725881, 11044280441,
  11101253619, 11157646089, 11213458535, 11268691624, 11323345972, 11377422178, 11430920851, 11483842582, 11536188004, 11587957668,
  11639152012, 11689771518, 11739816647, 11789288387, 11838186704, 11886512033, 11934264789, 11981445366, 12028054137, 12074091456,
  12119557656, 12164453049, 12208777892, 12252532456, 12295716990, 12338331722, 12380376858, 12421852583, 12462759025, 12503096324,
  12542864599, 12582063947, 12620694442, 12658756096, 12696248939, 12733172975, 12769528185, 12805314526, 12840531933, 12875180314,
  12909259553, 12942769470, 12975709900, 13008080652, 13039881510, 13071112231, 13101772546, 13131862670, 13161383214, 13190333730,
  13218713830, 13246523010, 13273760736, 13300426535, 13326519814, 13352039949, 13376986838, 13401359792, 13425158089, 13448380975,
  13471027663, 13493097333, 13514589130, 13535502264, 13555835809, 13575588804, 13594760249, 13613349213, 13631354620, 13648775355,
  13665610372, 13681858475, 13697518759, 13712590054, 13727071031, 13740960317, 13754256492, 13766958090, 13779063718, 13790571811,
  13801480753, 13811788877, 13821494461, 13830595859, 13839091238, 13846978705, 13854256308, 13860922232, 13866974504, 13872410782,
  13877228972, 13881426839, 13885001945, 13887952017, 13890274444, 13891966837, 13893026388, 13893450429, 13893236139, 13892380592,
  13890880787, 13888733599, 13885935773, 13882483963, 13878374703, 13873604407, 13868169371, 13862065723, 13855289591, 13847836803,
  13839703026, 13830883756, 13821374309, 13811169804, 13800265157, 13788655059, 13776333969, 13763296089, 13749535415, 13735045557,
  13719819803, 13703851089, 13687131964, 13669654549, 13651410496, 13632390930, 13612586412, 13591986793, 13570581159, 13548357713,
  13525303619, 13501404814, 13476645723, 13451008913, 13424474566, 13397018842, 13369178753, 13340952595, 13312338636, 13283335136,
  13254001934, 13224366275, 13194333739, 13163902523, 13133066538, 13101828210, 13070185679, 13038137064, 13005680465, 12972809575,
  12939526845, 12905830315, 12871718002, 12837187905, 12802233479, 12766848093, 12731038791, 12694812699, 12658149205, 12621041451,
  12583505985, 12545535914, 12507133778, 12468321267, 12429062605, 12389350648, 12349187887, 12308581751, 12267520034, 12226000306,
  12184020098, 12141576933, 12098668292, 12055296728, 12011459693, 11967149433, 11922363292, 11877103858, 11831368442, 11785164965,
  11738480044, 11691294692, 11643616849, 11595443631, 11546865730, 11497708843, 11448053253, 11397895946, 11347233865, 11296063913,
  11244382948, 11192187785, 11139475194, 11086235998, 11032472780, 10978182169, 10923360744, 10868005035, 10812111518, 10755670428,
  10698684333, 10641149548, 10583062344, 10524418909, 10465208916, 10405434921, 10345092955, 10284178959, 10222688820, 10160618358,
  10097963326, 10034719403, 9970875269, 9906433393, 9841389232, 9775738162, 9709475478, 9642596394, 9575183810, 9507306099,
  9438781916, 9369620868, 9299802671, 9229321818, 9158188090, 9086380393, 9013892927, 8940814802, 8867044819, 8792576790,
  8717404432, 8641521300, 8564920830, 8487596338, 8409558114, 8330781986, 8251260825, 8170987306, 8089971975, 8008189142,
  7925631008, 7842308272, 7758193986, 7673337332, 7587691441, 7501228046, 7413938131, 7325812406, 7236841363, 7147036099,
  7056365689, 6964819839, 6872387995, 6779059261, 6684844934, 6589710984, 6493645539, 6396636394, 6298705273, 6199823007,
  6099924195, 5999049365, 5897172023, 5794255034, 5690324233, 5585319437, 5479276045, 5372119635, 5263871381, 5154502462,
  5043992025, 4932324128, 4819474463, 4705417517, 4590134354, 4473601299, 4355793809, 4236688114, 4116251853, 3994480937,
  3871319978, 3746737086, 3620698637, 3493168825, 3364109378, 3233480431, 3101238336, 2967337565, 2831728666, 2694370067,
  2555189765, 2414125802, 2271110971, 2126071546, 1978926601, 1829587435, 1677955162, 1523923830, 1367361867, 1208127712,
  1046058494, 880963605, 712619091, 540751144, 365024403, 185011240, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 426 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 296 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 80410473 81033810 1000000 tailC_130_1024 296 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 176675857387 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    176675857387 * 623337 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 426, (runPrimalTours 426 130 1024 60 (gsInitList180 426)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 426) (b := 130) (epsP := 1024) (s_sub_b := 296) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 80410473) (bp := 81033810) (p := 623337) (q := 1000000)
    (D := 1000000000) (A := 176675857387) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 426 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 254) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 426 172 44000 6 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 254) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 426 172 44000 20 u130 = c172_out := by
  have ha0 : runPrimalTours 426 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 426 172 44000 20 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 426 172 44000 t u130) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 426 172 44000 14 6 u130).trans
        ((congrArg (runPrimalTours 426 172 44000 6) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 426 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 426 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 127766573 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 426 W14_D_FIN W14_EPS_172 (runCone 426 w14OuterCone c172_out) = 127766573 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 127766573 D24 (450487 * 450487) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 426 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 426 426 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 426 426 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 426, (gsSchedUQ24_180 426 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 426 w14OuterStages = (runPrimalTours 426 172 W14_EPS_172 20 (runPrimalTours 426 130 W14_EPS_PRE 60 (gsInitList180 426))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 426 w14OuterStages = (runPrimalTours 426 172 44000 20 (runPrimalTours 426 130 1024 60 (gsInitList180 426))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 426 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 426) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 426) (le_refl 426)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 426) (le_refl 426)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 127766573 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 426 W14_D_FIN W14_EPS_172
            (runCone 426 w14OuterCone (gsSchedUQ24_180 426 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 426 W14_D_FIN W14_EPS_172 (runCone 426 w14OuterCone c172_out) := hmono_n
      _ = 127766573 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((127766573 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((450487 * 450487 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
