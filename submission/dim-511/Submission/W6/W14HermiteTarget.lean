import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 511` Hermite Multiplier (`gamma = 944596 / 10000 = 94.459600`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 170x7 -> 172x25` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `152611321` (`gamma_exact = 94.459558 <= 94.459600`).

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
def W14_GAMMA_NUM : Nat := 944596
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 170 7 W14_EPS_172
  , .primal 172 25 W14_EPS_172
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
[0, 1288202880, 2571353984, 3849453312, 5122500864, 6390496640, 7653440640, 8911332864, 10164173312, 11411961984,
  12654698880, 13892384000, 15125017344, 16352598912, 17575128704, 18792606720, 20005032960, 21212407424, 22414730112, 23612001024,
  24804220160, 25991387520, 27173503104, 28350566912, 29522578944, 30689539200, 31851447680, 33008304384, 34160109312, 35306862464,
  36448563840, 37585213440, 38716811264, 39843357312, 40964851584, 42081294080, 43192684800, 44299023744, 45400310912, 46496546304,
  47587729920, 48673861760, 49754941824, 50830970112, 51901946624, 52967871360, 54028744320, 55084565504, 56135334912, 57181052544,
  58221718400, 59257332480, 60287894784, 61313405312, 62333864064, 63349271040, 64359626240, 65364929664, 66365181312, 67360381184,
  68350529280, 69335625600, 70315670144, 71290662912, 72260603904, 73225493120, 74185330560, 75140116224, 76089850112, 77034532224,
  77974162560, 78908741120, 79838267904, 80762742912, 81682166144, 82596537600, 83505857280, 84410125184, 85309341312, 86203505664,
  87092618240, 87976679040, 88855688064, 89729645312, 90598550784, 91462404480, 92321206400, 93174956544, 94023654912, 94867301504,
  95705896320, 96539439360, 97367930624, 98191370112, 99009757824, 99823093760, 100631377920, 101434610304, 102232790912, 103025919744,
  103813996800, 104597022080, 105374995584, 106147917312, 106915787264, 107678605440, 108436371840, 109189086464, 109936749312, 110679360384,
  111416919680, 112149427200, 112876882944, 113599286912, 114316639104, 115028939520, 115736188160, 116438385024, 117135530112, 117827623424,
  118514664960, 119196654720, 119873592704, 120545478912, 121212313344, 121874096000, 122530826880, 123182505984, 123829133312, 124470708864,
  125107232640, 125738704640, 126365124864, 126986493312, 127602809984, 128214074880, 128820288000, 129421449344, 130017558912, 130608616704,
  131194622720, 131775576960, 132351479424, 132922330112, 133488129024, 134048876160, 134604571520, 135155215104, 135700806912, 136241346944,
  136776835200, 137307271680, 137832656384, 138352989312, 138868270464, 139378499840, 139883677440, 140383803264, 140878877312, 141368899584,
  141853870080, 142333788800, 142808655744, 143278470912, 143743234304, 144202945920, 144657605760, 145107213824, 145551770112, 145991274624,
  146425727360, 146855128320, 147279477504, 147698774912, 148113020544, 148522214400, 148926356480, 149325446784, 149719485312, 150108472064,
  150492407040, 150871290240, 151245121664, 151613901312, 151977629184, 152336305280, 152689929600, 153038502144, 153382022912, 153720491904,
  154053909120, 154382274560, 154705588224, 155023850112, 155337060224, 155645218560, 155948325120, 156246379904, 156539382912, 156827334144,
  157110233600, 157388081280, 157660877184, 157928621312, 158191313664, 158448954240, 158701543040, 158949080064, 159191565312, 159428998784,
  159661380480, 159888710400, 160110988544, 160328214912, 160540389504, 160747512320, 160949583360, 161146602624, 161338570112, 161525485824,
  161707349760, 161884161920, 162055922304, 162222630912, 162384287744, 162540892800, 162692446080, 162838947584, 162980397312, 163116795264,
  163248141440, 163374435840, 163495678464, 163611869312, 163723008384, 163829095680, 163930131200, 164026114944, 164117046912, 164202927104,
  164283755520, 164359532160, 164430257024, 164495930112, 164556551424, 164612120960, 164662638720, 164708104704, 164748518912, 164783881344,
  164814192000, 164839450880, 164859657984, 164874813312, 164884916864, 164889968640, 164889968640, 164884916864, 164874813312, 164859657984,
  164839450880, 164814192000, 164783881344, 164748518912, 164708104704, 164662638720, 164612120960, 164556551424, 164495930112, 164430257024,
  164359532160, 164283755520, 164202927104, 164117046912, 164026114944, 163930131200, 163829095680, 163723008384, 163611869312, 163495678464,
  163374435840, 163248141440, 163116795264, 162980397312, 162838947584, 162692446080, 162540892800, 162384287744, 162222630912, 162055922304,
  161884161920, 161707349760, 161525485824, 161338570112, 161146602624, 160949583360, 160747512320, 160540389504, 160328214912, 160110988544,
  159888710400, 159661380480, 159428998784, 159191565312, 158949080064, 158701543040, 158448954240, 158191313664, 157928621312, 157660877184,
  157388081280, 157110233600, 156827334144, 156539382912, 156246379904, 155948325120, 155645218560, 155337060224, 155023850112, 154705588224,
  154382274560, 154053909120, 153720491904, 153382022912, 153038502144, 152689929600, 152336305280, 151977629184, 151613901312, 151245121664,
  150871290240, 150492407040, 150108472064, 149719485312, 149325446784, 148926356480, 148522214400, 148113020544, 147698774912, 147279477504,
  146855128320, 146425727360, 145991274624, 145551770112, 145107213824, 144657605760, 144202945920, 143743234304, 143278470912, 142808655744,
  142333788800, 141853870080, 141368899584, 140878877312, 140383803264, 139883677440, 139378499840, 138868270464, 138352989312, 137832656384,
  137307271680, 136776835200, 136241346944, 135700806912, 135155215104, 134604571520, 134048876160, 133488129024, 132922330112, 132351479424,
  131775576960, 131194622720, 130608616704, 130017558912, 129421449344, 128820288000, 128214074880, 127602809984, 126986493312, 126365124864,
  125738704640, 125107232640, 124470708864, 123829133312, 123182505984, 122530826880, 121874096000, 121212313344, 120545478912, 119873592704,
  119196654720, 118514664960, 117827623424, 117135530112, 116438385024, 115736188160, 115028939520, 114316639104, 113599286912, 112876882944,
  112149427200, 111416919680, 110679360384, 109936749312, 109189086464, 108436371840, 107678605440, 106915787264, 106147917312, 105374995584,
  104597022080, 103813996800, 103025919744, 102232790912, 101434610304, 100631377920, 99823093760, 99009757824, 98191370112, 97367930624,
  96539439360, 95705896320, 94867301504, 94023654912, 93174956544, 92321206400, 91462404480, 90598550784, 89729645312, 88855688064,
  87976679040, 87092618240, 86203505664, 85309341312, 84410125184, 83505857280, 82596537600, 81682166144, 80762742912, 79838267904,
  78908741120, 77974162560, 77034532224, 76089850112, 75140116224, 74185330560, 73225493120, 72260603904, 71290662912, 70315670144,
  69335625600, 68350529280, 67360381184, 66365181312, 65364929664, 64359626240, 63349271040, 62333864064, 61313405312, 60287894784,
  59257332480, 58221718400, 57181052544, 56135334912, 55084565504, 54028744320, 52967871360, 51901946624, 50830970112, 49754941824,
  48673861760, 47587729920, 46496546304, 45400310912, 44299023744, 43192684800, 42081294080, 40964851584, 39843357312, 38716811264,
  37585213440, 36448563840, 35306862464, 34160109312, 33008304384, 31851447680, 30689539200, 29522578944, 28350566912, 27173503104,
  25991387520, 24804220160, 23612001024, 22414730112, 21212407424, 20005032960, 18792606720, 17575128704, 16352598912, 15125017344,
  13892384000, 12654698880, 11411961984, 10164173312, 8911332864, 7653440640, 6390496640, 5122500864, 3849453312, 2571353984,
  1288202880, 0]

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
[0, 184595447, 368471432, 551627935, 734064934, 915782407, 1096780332, 1277058687, 1456617449, 1635456596,
  1813576105, 1990975955, 2167656123, 2343616588, 2518857328, 2693378323, 2867179553, 3040260999, 3212622642, 3384264465,
  3555186450, 3725388581, 3894870844, 4063633224, 4231675708, 4398998285, 4565600943, 4731483674, 4896646469, 5061089321,
  5224812224, 5387815174, 5550098167, 5711661203, 5872504280, 6032627400, 6192030566, 6350713781, 6508677051, 6665920383,
  6822443786, 6978247270, 7133330847, 7287694530, 7441338333, 7594262273, 7746466367, 7897950635, 8048715097, 8198759774,
  8348084691, 8496689871, 8644575341, 8791741127, 8938187258, 9083913763, 9228920673, 9373208019, 9516775834, 9659624152,
  9801753007, 9943162434, 10083852470, 10223823151, 10363074515, 10501606599, 10639419443, 10776513085, 10912887565, 11048542923,
  11183479198, 11317696430, 11451194659, 11583973925, 11716034268, 11847375727, 11977998340, 12107902147, 12237087185, 12365553491,
  12493301101, 12620330051, 12746640375, 12872232105, 12997105273, 13121259909, 13244696042, 13367413698, 13489412901, 13610693674,
  13731256037, 13851100008, 13970225602, 14088632831, 14206321704, 14323292227, 14439544403, 14555078231, 14669893706, 14783990819,
  14897369556, 15010029900, 15121971828, 15233195312, 15343700320, 15453486812, 15562554744, 15670904064, 15778534715, 15885446632,
  15991639743, 16097113968, 16201869219, 16305905398, 16409222399, 16511820107, 16613698395, 16714857126, 16815296150, 16915015307,
  17014014422, 17112293306, 17209851755, 17306689549, 17402806450, 17498202237, 17592876708, 17686829679, 17780060982, 17872570463,
  17964357987, 18055423437, 18145766708, 18235387709, 18324286364, 18412462610, 18499916400, 18586647698, 18672656481, 18757942740,
  18842506477, 18926347706, 19009466451, 19091862749, 19173536646, 19254488199, 19334717475, 19414224549, 19493009506, 19571072440,
  19648413453, 19725032655, 19800930164, 19876106104, 19950560607, 20024293811, 20097305861, 20169596907, 20241167106, 20312016618,
  20382145609, 20451554249, 20520242712, 20588211177, 20655459824, 20721988844, 20787798438, 20852888810, 20917260165, 20980912708,
  21043846645, 21106062182, 21167559525, 21228338880, 21288400456, 21347744460, 21406371099, 21464280577, 21521473094, 21577948848,
  21633708033, 21688750841, 21743077459, 21796688071, 21849582854, 21901761982, 21953225623, 22003973938, 22054007085, 22103325213,
  22151928468, 22199816989, 22246990907, 22293450345, 22339195416, 22384226225, 22428542866, 22472145425, 22515033976, 22557208582,
  22598669294, 22639416152, 22679449184, 22718768404, 22757373813, 22795265399, 22832443136, 22868906982, 22904656878, 22939692751,
  22974014509, 23007622043, 23040515226, 23072693912, 23104157936, 23134907111, 23164941230, 23194260064, 23222863361, 23250750846,
  23277922219, 23304377154, 23330115300, 23355136276, 23379439674, 23403025057, 23425891956, 23448039872, 23469468270, 23490176581,
  23510164199, 23529430479, 23547974737, 23565796245, 23582894233, 23599267883, 23614916331, 23629838659, 23644033896, 23657501014,
  23670238923, 23682246470, 23693522432, 23704065514, 23713874341, 23722947453, 23731283300, 23738880230, 23745736482, 23751850175,
  23757219291, 23761841662, 23765714943, 23768836579, 23771208694, 23772833455, 23773712910, 23773848945, 23773243493, 23771898451,
  23769816397, 23766998549, 23763446734, 23759162741, 23754148322, 23748405192, 23741935028, 23734739470, 23726820121, 23718178501,
  23708816138, 23698734522, 23687935105, 23676419302, 23664188490, 23651243960, 23637587012, 23623218910, 23608140877, 23592354099,
  23575859673, 23558658707, 23540752270, 23522141392, 23502827064, 23482810235, 23462091817, 23440672680, 23418553600, 23395735367,
  23372218730, 23348004396, 23323093031, 23297485258, 23271182335, 23244186035, 23216496722, 23188114833, 23159040643, 23129274385,
  23098816364, 23067666721, 23035825551, 23003293634, 22970070966, 22936157495, 22901553122, 22866257697, 22830271023, 22793592853,
  22756223020, 22718161172, 22679406907, 22639959768, 22599819383, 22558985187, 22517456557, 22475232958, 22432313653, 22388698288,
  22344386151, 22299376319, 22253667807, 22207259565, 22160150479, 22112339528, 22063825463, 22014606964, 21964682640, 21914051027,
  21862710760, 21810660223, 21757897720, 21704421476, 21650229895, 21595321170, 21539693006, 21483343436, 21426270304, 21368471187,
  21309943879, 21250685727, 21190694372, 21129966901, 21068500586, 21006292498, 20943339572, 20879638642, 20815186382, 20749979293,
  20684013760, 20617286013, 20549792122, 20481528005, 20412489364, 20342671902, 20272070929, 20200681547, 20128498637, 20055516845,
  19981730564, 19907133925, 19831720768, 19755484631, 19678418723, 19600515986, 19521768864, 19442169383, 19361709114, 19280379129,
  19198169947, 19115071481, 19031072961, 18946162890, 18860328850, 18773557435, 18685834094, 18597142930, 18507466457, 18416785234,
  18325077417, 18232318095, 18138477572, 18044161400, 17949377503, 17854112500, 17758347408, 17662090168, 17565337899, 17468181297,
  17370446062, 17272212479, 17173477536, 17074238181, 16974491319, 16874233811, 16773462476, 16672174087, 16570359469, 16468021210,
  16365155942, 16261760247, 16157830658, 16053363656, 15948349478, 15842790697, 15736683632, 15630024557, 15522809664, 15415028631,
  15306684017, 15197771858, 15088288098, 14978228629, 14867589276, 14756365795, 14644553871, 14532142189, 14419133222, 14305522432,
  14191305200, 14076476827, 13961032530, 13845055216, 13728613264, 13611525334, 13493801039, 13375420100, 13256377017, 13136681577,
  13016312692, 12895264568, 12773626322, 12651296762, 12528269707, 12404538881, 12280097847, 12154940049, 12029058809, 11902464425,
  11775132735, 11647056617, 11518228754, 11388659702, 11258323781, 11127213200, 10995338668, 10862673247, 10729266130, 10595070458,
  10460057975, 10324219676, 10187546284, 10050028301, 9911676838, 9772460984, 9632370458, 9491394718, 9349522885, 9206766269,
  9063090857, 8918484793, 8772935888, 8626465884, 8479045630, 8330609744, 8181198775, 8030786249, 7879335052, 7726871043,
  7573334062, 7418759534, 7263073062, 7106295848, 6948399100, 6789361995, 6629168624, 6467794713, 6305214784, 6141409941,
  5976356549, 5810030108, 5642406894, 5473454596, 5303169178, 5131495309, 4958401160, 4783853173, 4607815614, 4430250288,
  4251117415, 4070373441, 3887972939, 3703866572, 3518012892, 3330340037, 3140786207, 2949284374, 2755761017, 2560135446,
  2362319235, 2162213823, 1959713650, 1754687621, 1546994772, 1336472999, 1122932717, 906151406, 685857405, 461718935,
  233315530, 0]

private def eVec130 : List Nat :=
[0, 9073215, 18115487, 27126554, 36106159, 45054045, 53969957, 62853643, 71704853, 80523339,
  89308856, 98061160, 106780009, 115465164, 124116390, 132733450, 141316113, 149864148, 158377328, 166855426,
  175298220, 183705488, 192077011, 200412573, 208711959, 216974957, 225201357, 233390951, 241543535, 249658905,
  257736860, 265777202, 273779735, 281744264, 289670599, 297558549, 305407927, 313218549, 320990233, 328722797,
  336416063, 344069856, 351684003, 359258332, 366792673, 374286861, 381740731, 389154119, 396526867, 403858817,
  411149812, 418399700, 425608330, 432775551, 439901218, 446985187, 454027314, 461027460, 467985486, 474901257,
  481774640, 488605502, 495393715, 502139151, 508841685, 515501195, 522117560, 528690660, 535220381, 541706606,
  548149224, 554548125, 560903200, 567214344, 573481451, 579704422, 585883154, 592017552, 598107517, 604152958,
  610153782, 616109899, 622021221, 627887662, 633709139, 639485570, 645216874, 650902973, 656543792, 662139256,
  667689292, 673193831, 678652804, 684066144, 689433787, 694755669, 700031729, 705261909, 710446151, 715584398,
  720676598, 725722699, 730722649, 735676402, 740583909, 745445126, 750260010, 755028520, 759750615, 764426258,
  769055412, 773638042, 778174116, 782663602, 787106470, 791502693, 795852243, 800155097, 804411230, 808620622,
  812783252, 816899101, 820968153, 824990392, 828965805, 832894381, 836776111, 840610991, 844399018, 848140193,
  851834520, 855482005, 859082655, 862636484, 866143504, 869603733, 873017189, 876383894, 879703872, 882977150,
  886203755, 889383720, 892517077, 895603863, 898644114, 901637872, 904585177, 907486075, 910340612, 913148835,
  915910796, 918626546, 921296140, 923919634, 926497086, 929028555, 931514104, 933953796, 936347696, 938695870,
  940998388, 943255319, 945466736, 947632712, 949753321, 951828640, 953858748, 955843723, 957783647, 959678602,
  961528672, 963333942, 965094499, 966810429, 968481824, 970108771, 971691364, 973229696, 974723859, 976173950,
  977580065, 978942301, 980260757, 981535533, 982766728, 983954446, 985098788, 986199859, 987257763, 988272607,
  989244495, 990173537, 991059840, 991903514, 992704669, 993463416, 994179866, 994854132, 995486328, 996076567,
  996624964, 997131636, 997596697, 998020265, 998402458, 998743393, 999043190, 999301968, 999519847, 999696948,
  999833392, 999929300, 999984795, 1000000000, 999975038, 999910032, 999805108, 999660389, 999476002, 999252070,
  998988722, 998686082, 998344278, 997963436, 997543685, 997085152, 996587966, 996052254, 995478147, 994865772,
  994215260, 993526740, 992800342, 992036196, 991234432, 990395182, 989518577, 988604746, 987653823, 986665937,
  985641221, 984579807, 983481826, 982347410, 981176693, 979969805, 978726881, 977448051, 976133449, 974783208,
  973397460, 971976338, 970519976, 969028506, 967502198, 965941320, 964346138, 962716917, 961053917, 959357399,
  957627621, 955864838, 954069304, 952241271, 950380990, 948488708, 946564671, 944609124, 942622309, 940604466,
  938555835, 936476652, 934367152, 932227568, 930058132, 927859074, 925630620, 923372998, 921086432, 918771144,
  916427356, 914055285, 911655151, 909227169, 906771554, 904288516, 901778269, 899241021, 896676979, 894086350,
  891469338, 888826147, 886156977, 883462029, 880741500, 877995588, 875224488, 872428394, 869607497, 866761989,
  863892058, 860997894, 858079682, 855137606, 852171852, 849182600, 846170033, 843134328, 840075664, 836994218,
  833890164, 830763677, 827614930, 824444093, 821251336, 818036829, 814800738, 811543229, 808264468, 804964617,
  801643839, 798302295, 794940144, 791557546, 788154657, 784731633, 781288630, 777825800, 774343298, 770841273,
  767319876, 763779256, 760219562, 756640938, 753043533, 749427488, 745792949, 742140058, 738468955, 734779780,
  731072674, 727347773, 723605214, 719845134, 716067666, 712272946, 708461105, 704632275, 700786588, 696924172,
  693045156, 689149668, 685237835, 681309782, 677365635, 673405516, 669429549, 665437856, 661430558, 657407775,
  653369625, 649316228, 645247700, 641164157, 637065716, 632952491, 628824595, 624682142, 620525243, 616354010,
  612168553, 607968980, 603755402, 599527925, 595286657, 591031703, 586763169, 582481159, 578185777, 573877126,
  569555308, 565220424, 560872575, 556524726, 552176877, 547829028, 543481179, 539133330, 534785481, 530437632,
  526089783, 521741934, 517394085, 513046236, 508698387, 504350538, 500002689, 495654840, 491306991, 486959142,
  482611293, 478263444, 473915595, 469567746, 465219897, 460872048, 456524199, 452176350, 447828501, 443480652,
  439132803, 434784954, 430437105, 426089256, 421741407, 417393558, 413045709, 408697860, 404350011, 400002162,
  395654313, 391306464, 386958615, 382610766, 378262917, 373915068, 369567219, 365219370, 360871521, 356523672,
  352175823, 347827974, 343480125, 339132276, 334784427, 330436578, 326088729, 321740880, 317393031, 313045182,
  308697333, 304349484, 300001635, 295653786, 291305937, 286958088, 282610239, 278262390, 273914541, 269566692,
  265218843, 260870994, 256523145, 252175296, 247827447, 243479598, 239131749, 234783900, 230436050, 226088200,
  221740350, 217392500, 213044650, 208696800, 204348950, 200001100, 195653250, 191305400, 186957550, 182609700,
  178261850, 173914000, 169566150, 165218300, 160870450, 156522600, 152174750, 147826900, 143479050, 139131200,
  134783350, 130435500, 126087650, 121739800, 117391950, 113044100, 108696250, 104348400, 100000550, 95652700,
  91304850, 86957000, 82609150, 78261300, 73913450, 69565600, 65217750, 60869900, 56522050, 52174200,
  47826350, 43478500, 39130650, 34782800, 30434950, 26087100, 21739250, 17391400, 13043550, 8695700,
  4347850, 0]

private def u130 : List Nat :=
[0, 184595448, 368471433, 551627936, 734064935, 915782408, 1096780333, 1277058688, 1456617450, 1635456597,
  1813576106, 1990975956, 2167656124, 2343616589, 2518857329, 2693378324, 2867179554, 3040261000, 3212622643, 3384264466,
  3555186451, 3725388582, 3894870845, 4063633225, 4231675709, 4398998286, 4565600944, 4731483675, 4896646470, 5061089322,
  5224812225, 5387815175, 5550098168, 5711661204, 5872504281, 6032627401, 6192030567, 6350713782, 6508677052, 6665920384,
  6822443787, 6978247271, 7133330848, 7287694531, 7441338334, 7594262274, 7746466368, 7897950636, 8048715098, 8198759775,
  8348084692, 8496689872, 8644575342, 8791741128, 8938187259, 9083913764, 9228920674, 9373208020, 9516775835, 9659624153,
  9801753008, 9943162435, 10083852471, 10223823153, 10363074517, 10501606601, 10639419445, 10776513087, 10912887567, 11048542925,
  11183479200, 11317696432, 11451194661, 11583973927, 11716034270, 11847375729, 11977998342, 12107902149, 12237087187, 12365553493,
  12493301103, 12620330053, 12746640377, 12872232107, 12997105275, 13121259911, 13244696044, 13367413700, 13489412903, 13610693676,
  13731256039, 13851100010, 13970225604, 14088632833, 14206321706, 14323292229, 14439544405, 14555078233, 14669893708, 14783990821,
  14897369558, 15010029902, 15121971830, 15233195314, 15343700322, 15453486814, 15562554746, 15670904066, 15778534717, 15885446634,
  15991639745, 16097113970, 16201869221, 16305905400, 16409222401, 16511820109, 16613698397, 16714857128, 16815296152, 16915015309,
  17014014424, 17112293308, 17209851757, 17306689551, 17402806452, 17498202239, 17592876710, 17686829681, 17780060984, 17872570465,
  17964357989, 18055423439, 18145766710, 18235387711, 18324286366, 18412462612, 18499916402, 18586647700, 18672656483, 18757942742,
  18842506479, 18926347708, 19009466453, 19091862751, 19173536648, 19254488201, 19334717477, 19414224551, 19493009508, 19571072442,
  19648413455, 19725032657, 19800930166, 19876106106, 19950560609, 20024293813, 20097305863, 20169596909, 20241167108, 20312016620,
  20382145611, 20451554251, 20520242714, 20588211179, 20655459826, 20721988846, 20787798440, 20852888812, 20917260167, 20980912710,
  21043846647, 21106062184, 21167559527, 21228338882, 21288400458, 21347744462, 21406371101, 21464280579, 21521473096, 21577948850,
  21633708035, 21688750843, 21743077461, 21796688073, 21849582856, 21901761984, 21953225625, 22003973940, 22054007087, 22103325215,
  22151928470, 22199816991, 22246990909, 22293450347, 22339195418, 22384226227, 22428542868, 22472145427, 22515033978, 22557208584,
  22598669296, 22639416154, 22679449186, 22718768406, 22757373815, 22795265401, 22832443138, 22868906984, 22904656880, 22939692753,
  22974014511, 23007622045, 23040515228, 23072693914, 23104157938, 23134907113, 23164941232, 23194260066, 23222863363, 23250750848,
  23277922221, 23304377156, 23330115302, 23355136278, 23379439676, 23403025059, 23425891958, 23448039874, 23469468272, 23490176583,
  23510164201, 23529430481, 23547974739, 23565796247, 23582894235, 23599267885, 23614916333, 23629838661, 23644033898, 23657501016,
  23670238925, 23682246472, 23693522434, 23704065516, 23713874343, 23722947455, 23731283302, 23738880232, 23745736484, 23751850177,
  23757219293, 23761841664, 23765714945, 23768836581, 23771208696, 23772833457, 23773712912, 23773848947, 23773243495, 23771898453,
  23769816399, 23766998551, 23763446736, 23759162743, 23754148324, 23748405194, 23741935030, 23734739472, 23726820123, 23718178503,
  23708816140, 23698734524, 23687935107, 23676419304, 23664188492, 23651243962, 23637587014, 23623218912, 23608140879, 23592354101,
  23575859675, 23558658709, 23540752272, 23522141394, 23502827066, 23482810237, 23462091819, 23440672682, 23418553602, 23395735369,
  23372218732, 23348004398, 23323093033, 23297485260, 23271182337, 23244186037, 23216496724, 23188114835, 23159040645, 23129274387,
  23098816366, 23067666723, 23035825553, 23003293636, 22970070968, 22936157497, 22901553124, 22866257699, 22830271025, 22793592855,
  22756223022, 22718161174, 22679406909, 22639959770, 22599819385, 22558985189, 22517456559, 22475232960, 22432313655, 22388698290,
  22344386153, 22299376321, 22253667809, 22207259567, 22160150481, 22112339530, 22063825465, 22014606966, 21964682642, 21914051029,
  21862710762, 21810660225, 21757897722, 21704421478, 21650229897, 21595321172, 21539693008, 21483343438, 21426270306, 21368471189,
  21309943881, 21250685729, 21190694374, 21129966903, 21068500588, 21006292500, 20943339574, 20879638644, 20815186384, 20749979295,
  20684013762, 20617286015, 20549792124, 20481528007, 20412489366, 20342671904, 20272070931, 20200681549, 20128498639, 20055516847,
  19981730566, 19907133927, 19831720770, 19755484633, 19678418725, 19600515988, 19521768866, 19442169385, 19361709116, 19280379131,
  19198169949, 19115071483, 19031072963, 18946162892, 18860328852, 18773557437, 18685834096, 18597142932, 18507466459, 18416785236,
  18325077419, 18232318097, 18138477574, 18044161402, 17949377505, 17854112502, 17758347410, 17662090170, 17565337901, 17468181299,
  17370446064, 17272212481, 17173477538, 17074238183, 16974491321, 16874233813, 16773462478, 16672174088, 16570359470, 16468021211,
  16365155943, 16261760248, 16157830659, 16053363657, 15948349479, 15842790698, 15736683633, 15630024558, 15522809665, 15415028632,
  15306684018, 15197771859, 15088288099, 14978228630, 14867589277, 14756365796, 14644553872, 14532142190, 14419133223, 14305522433,
  14191305201, 14076476828, 13961032531, 13845055217, 13728613265, 13611525335, 13493801040, 13375420101, 13256377018, 13136681578,
  13016312693, 12895264569, 12773626323, 12651296763, 12528269708, 12404538882, 12280097848, 12154940050, 12029058810, 11902464426,
  11775132736, 11647056618, 11518228755, 11388659703, 11258323782, 11127213201, 10995338669, 10862673248, 10729266131, 10595070459,
  10460057976, 10324219677, 10187546285, 10050028302, 9911676839, 9772460985, 9632370459, 9491394719, 9349522886, 9206766270,
  9063090858, 8918484794, 8772935889, 8626465885, 8479045631, 8330609745, 8181198776, 8030786250, 7879335053, 7726871044,
  7573334063, 7418759535, 7263073063, 7106295849, 6948399101, 6789361996, 6629168625, 6467794714, 6305214785, 6141409942,
  5976356550, 5810030109, 5642406895, 5473454597, 5303169179, 5131495310, 4958401161, 4783853174, 4607815615, 4430250289,
  4251117416, 4070373442, 3887972940, 3703866573, 3518012893, 3330340038, 3140786208, 2949284375, 2755761018, 2560135447,
  2362319236, 2162213824, 1959713651, 1754687622, 1546994773, 1336473000, 1122932718, 906151407, 685857406, 461718936,
  233315531, 0]

private def c170_out : List Nat :=
[0, 154752047, 308902453, 462451047, 615397649, 767742090, 919484209, 1070623856, 1221160894, 1371095195,
  1520426639, 1669155114, 1817280516, 1964802751, 2111721731, 2258037376, 2403749614, 2548858381, 2693363619, 2837265278,
  2980563315, 3123257693, 3265348382, 3406835359, 3547718607, 3687998116, 3827673880, 3966745900, 4105214184, 4243078743,
  4380339597, 4516996771, 4653050294, 4788500200, 4923346529, 5057589325, 5191228637, 5324264518, 5456697025, 5588526219,
  5719752166, 5850374935, 5980394600, 6109811237, 6238624927, 6366835753, 6494443803, 6621449168, 6747851941, 6873652217,
  6998850095, 7123445679, 7247439073, 7370830382, 7493619715, 7615807183, 7737392898, 7858376973, 7978759525, 8098540671,
  8217720530, 8336299222, 8454276867, 8571653588, 8688429507, 8804604749, 8920179437, 9035153696, 9149527650, 9263301425,
  9376475145, 9489048936, 9601022922, 9712397227, 9823171975, 9933347289, 10042923291, 10151900103, 10260277845, 10368056635,
  10475236592, 10581817831, 10687800466, 10793184610, 10897970374, 11002157869, 11105747210, 11208738509, 11311131875, 11412927414,
  11514125228, 11614725417, 11714728076, 11814133296, 11912941168, 12011151779, 12108765210, 12205781538, 12302200836, 12398023171,
  12493248605, 12587877195, 12681908993, 12775344046, 12868182393, 12960424069, 13052069102, 13143117514, 13233569321, 13323424532,
  13412683150, 13501345172, 13589410588, 13676879379, 13763751518, 13850026971, 13935705695, 14020787638, 14105272740, 14189160932,
  14272452134, 14355146257, 14437243203, 14518742863, 14599645118, 14679949838, 14759656883, 14838766099, 14917277323, 14995190378,
  15072505074, 15149221210, 15225338570, 15300856925, 15375776032, 15450095633, 15523815455, 15596935210, 15669454593, 15741373284,
  15812690944, 15883407218, 15953521732, 16023034093, 16091943889, 16160250686, 16227954032, 16295053453, 16361548450, 16427438502,
  16492723064, 16557401564, 16621473405, 16684937960, 16747794575, 16810042564, 16871681211, 16932709766, 16993127443, 17052933419,
  17112126833, 17170706781, 17228672316, 17286022443, 17342756118, 17398872242, 17454369659, 17509247149, 17563503423, 17617137116,
  17670146779, 17722530869, 17774287732, 17825415585, 17875915847, 17925789917, 17975039540, 18023666610, 18071672454, 18119058382,
  18165825659, 18211975557, 18257509331, 18302428216, 18346733429, 18390426143, 18433507538, 18475978776, 18517841001, 18559095337,
  18599742864, 18639784617, 18679221665, 18718055113, 18756285940, 18793915077, 18830943547, 18867372327, 18903202403, 18938434883,
  18973070658, 19007110571, 19040555476, 19073406264, 19105663751, 19137328732, 19168401984, 19198884265, 19228776312, 19258078875,
  19286792683, 19314918415, 19342456732, 19369408305, 19395773785, 19421553867, 19446749162, 19471360167, 19495387421, 19518831444,
  19541693287, 19563972968, 19585670979, 19606787789, 19627323848, 19647279585, 19666655408, 19685451703, 19703668836, 19721307115,
  19738366863, 19754848381, 19770751948, 19786077821, 19800826234, 19814997363, 19828591398, 19841608507, 19854048833, 19865912497,
  19877199559, 19887910092, 19898044148, 19907601752, 19916582906, 19924987587, 19932815748, 19940067316, 19946742152, 19952840132,
  19958361107, 19963304901, 19967671311, 19971460108, 19974671551, 19977306300, 19979363945, 19980844135, 19981746401, 19982070244,
  19981815226, 19980980788, 19979566340, 19977571818, 19974996566, 19971839893, 19968101076, 19963779359, 19958873951, 19953384026,
  19947308824, 19940647448, 19933398963, 19925562397, 19917136845, 19908121258, 19898514546, 19888315688, 19877523511, 19866137139,
  19854155424, 19841577060, 19828400694, 19814624927, 19800248313, 19785269479, 19769686878, 19753498913, 19736703932, 19719300231,
  19701286180, 19682659961, 19663419695, 19643563443, 19623089405, 19601995620, 19580279754, 19557939725, 19534973307, 19511378070,
  19487151749, 19462291738, 19436795656, 19410660697, 19383884196, 19356463336, 19328395191, 19299676761, 19270304919, 19240276408,
  19209587877, 19178235856, 19146216751, 19113526850, 19080162272, 19046119135, 19011393253, 18975980279, 18939875691, 18903074786,
  18865572662, 18827364211, 18788444099, 18748806755, 18708446350, 18667356846, 18625531815, 18582964503, 18539647802, 18495574210,
  18450735793, 18405124144, 18358730322, 18311544816, 18263557397, 18214757064, 18165131921, 18114669022, 18063354180, 18011171680,
  17958103927, 17904130915, 17849228567, 17793938418, 17738258728, 17682249336, 17625937488, 17569228763, 17512121358, 17454609184,
  17396694666, 17338375945, 17279651141, 17220518353, 17160971274, 17101012355, 17040639635, 16979851133, 16918644847, 16857014231,
  16794952656, 16732467164, 16669564882, 16606225199, 16542441256, 16478229601, 16413583341, 16348505016, 16283016316, 16217081465,
  16150693318, 16083854368, 16016572042, 15948834136, 15880638219, 15811981822, 15742862468, 15673277637, 15603229884, 15532716660,
  15461730211, 15390267881, 15318332257, 15245920652, 15173040985, 15099679875, 15025818334, 14951464302, 14876614894, 14801360804,
  14725527728, 14649195949, 14572362453, 14495024183, 14417178042, 14338820888, 14259949536, 14180560756, 14100645371, 14020205964,
  13939239164, 13857741550, 13775709652, 13693139946, 13610022667, 13526360383, 13442149409, 13357386016, 13272066391, 13186180209,
  13099730025, 13012711870, 12925121685, 12836955357, 12748208706, 12658877484, 12568957371, 12478437048, 12387318983, 12295598633,
  12203271374, 12110332501, 12016777227, 11922688454, 11828134553, 11732934181, 11637096944, 11540602558, 11443445516, 11345635599,
  11247151713, 11147988058, 11048233744, 10947787571, 10846643353, 10744794805, 10642235483, 10538958824, 10434958143, 10330243729,
  10224791412, 10118594062, 10011644354, 9903952834, 9795493812, 9686259489, 9576260564, 9465470089, 9353937246, 9241615166,
  9128475582, 9014509478, 8899707564, 8784060331, 8667578877, 8550232278, 8432010239, 8312902205, 8192897282, 8072006766,
  7950196627, 7827454993, 7703769659, 7579162349, 7453603894, 7327028893, 7199477874, 7070924343, 6941331165, 6810724175,
  6679043190, 6546323609, 6412491010, 6277566567, 6141521459, 6004334833, 5865990747, 5726464893, 5585731757, 5443772405,
  5300563161, 5156079482, 5010297597, 4863185147, 4714738042, 4564900894, 4413641813, 4260927175, 4106721174, 3950985538,
  3793680402, 3634762118, 3474185158, 3311900070, 3147865282, 2982008790, 2814268638, 2644577618, 2472862004, 2299040870,
  2123025515, 1944717053, 1764009532, 1580771380, 1394861036, 1206115629, 1014344551, 819323848, 620779711, 418376781,
  211687429, 0]

private def c172_m0 : List Nat :=
[0, 152612159, 304630895, 456056097, 606887665, 757125506, 906769536, 1055819678, 1204275862, 1352138025,
  1499406112, 1646080074, 1792159870, 1937645464, 2082536827, 2226833937, 2370536778, 2513645339, 2656159616, 2798079610,
  2939405328, 3080136783, 3220273992, 3359816978, 3498765768, 3637120396, 3774880900, 3912047324, 4048619716, 4184598127,
  4319982615, 4454773239, 4588970064, 4722573158, 4855582593, 4987998444, 5119820790, 5251049713, 5381685298, 5511727634,
  5641176812, 5770032926, 5898296074, 6025966356, 6153043873, 6279528730, 6405421033, 6530720894, 6655428423, 6779543733,
  6903066937, 7025998152, 7148337495, 7270085084, 7391241040, 7511805483, 7631778536, 7751160321, 7869950961, 7988150581,
  8105759305, 8222777258, 8339204565, 8455041351, 8570287741, 8684943859, 8799009830, 8912485778, 9025371827, 9137668098,
  9249374714, 9360491796, 9471019463, 9580957834, 9690307025, 9799067153, 9907238331, 10014820671, 10121814283, 10228219275,
  10334035754, 10439263825, 10543903598, 10647955180, 10751418673, 10854294178, 10956581790, 11058281603, 11159393705, 11259918180,
  11359855113, 11459204582, 11557966662, 11656141423, 11753728929, 11850729239, 11947142408, 12042968485, 12138207514, 12232859532,
  12326924572, 12420402659, 12513293813, 12605598047, 12697315368, 12788445776, 12878989266, 12968945826, 13058315436, 13147098068,
  13235293687, 13322902248, 13409923700, 13496357983, 13582205026, 13667464751, 13752137069, 13836221882, 13919719083, 14002628554,
  14084950166, 14166683781, 14247829249, 14328386409, 14408355087, 14487735098, 14566526244, 14644728315, 14722341086, 14799364321,
  14875797767, 14951641159, 15026894217, 15101556644, 15175628128, 15249108341, 15321996938, 15394293556, 15465997815, 15537109316,
  15607627639, 15677552347, 15746882980, 15815619059, 15883760081, 15951305520, 16018254827, 16084607426, 16150362715, 16215520066,
  16280078822, 16344038295, 16407397768, 16470156489, 16532313672, 16593868496, 16654820099, 16715167580, 16774909994, 16834046350,
  16892575608, 16950496675, 17007808401, 17064509574, 17120598914, 17176075067, 17230936596, 17285181972, 17338809559, 17391817592,
  17444207438, 17495980446, 17547137949, 17597681260, 17647612033, 17696932071, 17745642617, 17793744897, 17841240094, 17888129398,
  17934413982, 17980095001, 18025173592, 18069650848, 18113527872, 18156805747, 18199485540, 18241568298, 18283055026, 18323946684,
  18364244266, 18403948804, 18443061202, 18481582320, 18519513109, 18556854474, 18593607330, 18629772713, 18665351445, 18700344300,
  18734752064, 18768575562, 18801815541, 18834472731, 18866547843, 18898041569, 18928954584, 18959287572, 18989041199, 19018216083,
  19046812821, 19074832023, 19102274280, 19129140224, 19155430407, 19181145267, 19206285286, 19230850926, 19254843173, 19278261995,
  19301107826, 19323381080, 19345082152, 19366211416, 19386769225, 19406755912, 19426171789, 19445017113, 19463292155, 19480997164,
  19498132368, 19514697973, 19530694165, 19546121070, 19560978830, 19575267563, 19588987366, 19602138313, 19614720418, 19626733708,
  19638178188, 19649053840, 19659360621, 19669098464, 19678267279, 19686866950, 19694897296, 19702358153, 19709249329, 19715570608,
  19721321748, 19726502480, 19731113018, 19735153973, 19738624898, 19741525405, 19743854989, 19745613117, 19746799315, 19747412990,
  19747453519, 19746920800, 19745814143, 19744132827, 19741876098, 19739043169, 19735633219, 19731645394, 19727078904, 19721932823,
  19716206189, 19709898003, 19703007334, 19695533106, 19687474204, 19678829582, 19669598043, 19659778683, 19649370332, 19638371661,
  19626781296, 19614597819, 19601819763, 19588445735, 19574474169, 19559903450, 19544731911, 19528957830, 19512579561, 19495595271,
  19478003067, 19459800997, 19440987247, 19421559842, 19401516441, 19380854950, 19359573134, 19337668555, 19315138940, 19291981679,
  19268194382, 19243774241, 19218718588, 19193024602, 19166689357, 19139709853, 19112082964, 19083805435, 19054873920, 19025284954,
  18995034950, 18964120203, 18932536843, 18900280997, 18867348493, 18833734998, 18799436009, 18764446841, 18728762613, 18692378241,
  18655288418, 18617487601, 18578969992, 18539729587, 18499759996, 18459054508, 18417606058, 18375407196, 18332450042, 18288726249,
  18244226941, 18198942679, 18152863314, 18105977933, 18058274739, 18009740896, 17960362339, 17910123495, 17859006931, 17806992828,
  17754057346, 17700737500, 17647031584, 17592937867, 17538454609, 17483641649, 17428526233, 17373013940, 17317102967, 17260787225,
  17204069139, 17146946850, 17089418478, 17031482122, 16973131475, 16914368988, 16855192700, 16795600630, 16735590776, 16675156592,
  16614291449, 16553002389, 16491296539, 16429153288, 16366565777, 16303550553, 16240100725, 16176218832, 16111926563, 16047188143,
  15981996428, 15916353910, 15850268016, 15783726541, 15716727055, 15649267090, 15581344168, 15512955769, 15444104448, 15374787655,
  15304997637, 15234731738, 15163992546, 15092777373, 15021094138, 14948929460, 14876264351, 14803106751, 14729453775, 14655396117,
  14580759473, 14505624126, 14429987061, 14353845223, 14277195513, 14200034790, 14122359869, 14044167521, 13965448568, 13886205593,
  13806435225, 13726134043, 13645298577, 13563925303, 13482004456, 13399538604, 13316524062, 13232957101, 13148833908, 13064144158,
  12978890406, 12893068683, 12806674930, 12719705034, 12632154815, 12544020025, 12455296344, 12365972453, 12276050820, 12185526902,
  12094396075, 12002653634, 11910294792, 11817402451, 11724044982, 11630041042, 11535400237, 11440102282, 11344141672, 11247528187,
  11150240733, 11052273509, 10953715627, 10854465886, 10754518099, 10653865983, 10552503093, 10450422866, 10347618617, 10244100635,
  10139844750, 10034843832, 9929090556, 9822595467, 9715332877, 9607294986, 9498492493, 9388898450, 9278562039, 9167436391,
  9055493239, 8942723567, 8829118085, 8714667284, 8599382262, 8483232095, 8366206488, 8248294886, 8129486395, 8009792311,
  7889178604, 7767633402, 7645144499, 7521733620, 7397371597, 7271993027, 7145638440, 7018281341, 6889884594, 6760474036,
  6629989483, 6498466334, 6365830167, 6232102156, 6097253480, 5961263286, 5824115632, 5685786210, 5546249506, 5405486586,
  5263473774, 5120186527, 4975601074, 4829685056, 4682434382, 4533793666, 4383731017, 4232212811, 4079203242, 3924664038,
  3768555334, 3610833482, 3451452953, 3290364297, 3127525941, 2962865881, 2796322161, 2627827573, 2457308391, 2284683689,
  2109864766, 1932752736, 1753241647, 1571199927, 1386486015, 1198937040, 1008362393, 814538122, 617190417, 415983918,
  210490997, 0]

private def c172_out : List Nat :=
[0, 152611322, 304629225, 456053598, 606884340, 757121360, 906764573, 1055813902, 1204269276, 1352130634,
  1499397920, 1646071085, 1792150087, 1937634892, 2082525470, 2226821799, 2370523863, 2513631651, 2656145159, 2798064388,
  2939389346, 3080120045, 3220256502, 3359798740, 3498746786, 3637100674, 3774860443, 3912026136, 4048597801, 4184575490,
  4319959259, 4454749169, 4588945284, 4722547673, 4855556407, 4987971561, 5119793214, 5251021449, 5381656350, 5511698006,
  5641146509, 5770001953, 5898264435, 6025934055, 6153010915, 6279495119, 6405386774, 6530685990, 6655392879, 6779507553,
  6903030126, 7025960714, 7148299434, 7270046405, 7391201747, 7511765581, 7631738029, 7751119213, 7869909257, 7988108285,
  8105716422, 8222733793, 8339160522, 8454996734, 8570242555, 8684898109, 8798963520, 8912438913, 9025324410, 9137620135,
  9249326209, 9360442753, 9470969887, 9580907729, 9690256396, 9799016004, 9907186667, 10014768496, 10121761602, 10228166093,
  10333982074, 10439209653, 10543848938, 10647900036, 10751363050, 10854238080, 10956525222, 11058224569, 11159336209, 11259860228,
  11359796708, 11459145729, 11557907366, 11656081688, 11753668759, 11850668640, 11947081384, 12042907040, 12138145652, 12232797258,
  12326861890, 12420339574, 12513230329, 12605534169, 12697251100, 12788381123, 12878924232, 12968880415, 13058249653, 13147031917,
  13235227173, 13322835376, 13409856474, 13496290407, 13582137105, 13667396489, 13752068470, 13836152951, 13919649824, 14002558972,
  14084880265, 14166613565, 14247758723, 14328315577, 14408283953, 14487663667, 14566454520, 14644656302, 14722268789, 14799291744,
  14875724915, 14951568036, 15026820827, 15101482991, 15175554217, 15249034176, 15321922523, 15394218896, 15465922914, 15537034178,
  15607552269, 15677476748, 15746807157, 15815543016, 15883683822, 15951229050, 16018178149, 16084530545, 16150285636, 16215442793,
  16280001359, 16343960646, 16407319937, 16470078480, 16532235490, 16593790144, 16654741582, 16715088902, 16774831159, 16833967362,
  16892496471, 16950417394, 17007728979, 17064430015, 17120519222, 17175995246, 17230856651, 17285101907, 17338729378, 17391737299,
  17444127037, 17495899942, 17547057345, 17597600560, 17647531241, 17696851191, 17745561653, 17793663852, 17841158972, 17888048203,
  17934332718, 17980013672, 18025092201, 18069569400, 18113446370, 18156724195, 18199403941, 18241486657, 18282973346, 18323864968,
  18364162518, 18403867027, 18442979400, 18481500496, 18519431267, 18556772618, 18593525463, 18629690839, 18665269566, 18700262421,
  18734670188, 18768493692, 18801733680, 18834390882, 18866466010, 18897959756, 18928872793, 18959205807, 18988959464, 19018134380,
  19046731154, 19074750395, 19102192694, 19129058683, 19155348914, 19181063826, 19206203899, 19230769596, 19254761903, 19278180788,
  19301026685, 19323300009, 19345001153, 19366130492, 19386688379, 19406675147, 19426091108, 19444936519, 19463211651, 19480916753,
  19498052053, 19514617757, 19530614050, 19546041059, 19560898926, 19575187769, 19588907685, 19602058747, 19614640969, 19626654379,
  19638098982, 19648974760, 19659281669, 19669019643, 19678188592, 19686788399, 19694818884, 19702279882, 19709171202, 19715492628,
  19721243917, 19726424800, 19731035492, 19735076604, 19738547688, 19741448356, 19743778104, 19745536398, 19746722765, 19747336612,
  19747377315, 19746844772, 19745738294, 19744057159, 19741800613, 19738967869, 19735558107, 19731570472, 19727004174, 19721858287,
  19716131850, 19709823863, 19702933395, 19695459370, 19687400673, 19678756258, 19669524929, 19659705781, 19649297644, 19638299189,
  19626709043, 19614525786, 19601747952, 19588374148, 19574402809, 19559832319, 19544661011, 19528887163, 19512509129, 19495525076,
  19477933111, 19459731282, 19440917775, 19421490615, 19401447461, 19380786219, 19359504654, 19337600328, 19315070968, 19291913963,
  19268126924, 19243707044, 19218651653, 19192957931, 19166622952, 19139643715, 19112017095, 19083739837, 19054808595, 19025219904,
  18994970176, 18964055708, 18932472628, 18900217064, 18867284844, 18833671635, 18799372934, 18764384055, 18728700118, 18692316039,
  18655226510, 18617425988, 18578908677, 18539668571, 18499699281, 18458994095, 18417545949, 18375347392, 18332390545, 18288667060,
  18244168062, 18198884112, 18152805061, 18105919995, 18058217118, 18009683593, 17960305356, 17910066833, 17858950591, 17806936812,
  17754001656, 17700682135, 17646976545, 17592883154, 17538400222, 17483587588, 17428472498, 17372960530, 17317049882, 17260734466,
  17204016706, 17146894743, 17089366696, 17031430666, 16973080345, 16914318183, 16855142221, 16795550476, 16735540947, 16675107089,
  16614242272, 16552953538, 16491248014, 16429105089, 16366517904, 16303503006, 16240053504, 16176171937, 16111879994, 16047141900,
  15981950511, 15916308319, 15850222751, 15783681602, 15716682442, 15649222803, 15581300207, 15512912134, 15444061138, 15374744671,
  15304954979, 15234689406, 15163950540, 15092735692, 15021052783, 14948888430, 14876223647, 14803066372, 14729413722, 14655356389,
  14580720070, 14505585049, 14429948310, 14353806798, 14277157414, 14199997017, 14122322422, 14044130400, 13965411772, 13886169123,
  13806399081, 13726098225, 13645263084, 13563890136, 13481969614, 13399504087, 13316489871, 13232923235, 13148800368, 13064110943,
  12978857516, 12893036119, 12806642691, 12719673120, 12632123227, 12543988763, 12455265408, 12365941843, 12276020536, 12185496944,
  12094366443, 12002624328, 11910265812, 11817373796, 11724016653, 11630013038, 11535372559, 11440074930, 11344114645, 11247501485,
  11150214356, 11052247458, 10953689901, 10854440486, 10754493025, 10653841235, 10552478671, 10450398770, 10347594846, 10244077190,
  10139821631, 10034821038, 9929068087, 9822573324, 9715311060, 9607273495, 9498471328, 9388877610, 9278541525, 9167416203,
  9055473377, 8942704030, 8829098873, 8714648398, 8599363702, 8483213861, 8366188580, 8248277304, 8129469138, 8009775379,
  7889161998, 7767617122, 7645128545, 7521717992, 7397356294, 7271978050, 7145623788, 7018267015, 6889870594, 6760460362,
  6629976135, 6498453311, 6365817470, 6232089785, 6097241435, 5961251566, 5824104237, 5685775140, 5546238762, 5405476167,
  5263463680, 5120176759, 4975591632, 4829675939, 4682425591, 4533785200, 4383722877, 4232204996, 4079195753, 3924656874,
  3768548495, 3610826968, 3451446765, 3290358435, 3127520405, 2962860671, 2796317277, 2627823015, 2457304159, 2284679783,
  2109861186, 1932749481, 1753238717, 1571197323, 1386483736, 1198935086, 1008360765, 814536819, 617189440, 415983267,
  210490672, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 511 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 381 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 93165606 93887820 1000000 tailC_130_1024 381 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 242622756075 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    242622756075 * 722214 ^ 80 ≤ 2 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 511, (runPrimalTours 511 130 1024 80 (gsInitList180 511)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 511) (b := 130) (epsP := 1024) (s_sub_b := 381) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 93165606) (bp := 93887820) (p := 722214) (q := 1000000)
    (D := 1000000000) (A := 242622756075) (B := 2) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 511 170 44000 7 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 341) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 511 172 44000 14 c170_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 339) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 511 172 44000 11 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 339) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 511 172 44000 25 c170_out = c172_out := by
  have ha0 : runPrimalTours 511 172 44000 14 c170_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 511 172 44000 25 c170_out = c172_out :=
    (congrArg (fun t => runPrimalTours 511 172 44000 t c170_out) (show (25 : Nat) = 14 + 11 from rfl)).trans
      ((runPrimalTours_add 511 172 44000 14 11 c170_out).trans
        ((congrArg (runPrimalTours 511 172 44000 11) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 511 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 511 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 152611321 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 511 W14_D_FIN W14_EPS_172 (runCone 511 w14OuterCone c172_out) = 152611321 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 152611321 D24 (944596 * 944596) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 511 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 511 511 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 511 511 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 511, (gsSchedUQ24_180 511 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 511 w14OuterStages = (runPrimalTours 511 172 W14_EPS_172 25 (runPrimalTours 511 170 W14_EPS_172 7 (runPrimalTours 511 130 W14_EPS_PRE 80 (gsInitList180 511)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 511 w14OuterStages = (runPrimalTours 511 172 44000 25 (runPrimalTours 511 170 44000 7 (runPrimalTours 511 130 1024 80 (gsInitList180 511)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 511, (runPrimalTours 511 170 44000 7 (runPrimalTours 511 130 1024 80 (gsInitList180 511))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 25 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 511 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 511) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 511) (le_refl 511)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 511) (le_refl 511)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 152611321 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 511 W14_D_FIN W14_EPS_172
            (runCone 511 w14OuterCone (gsSchedUQ24_180 511 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 511 W14_D_FIN W14_EPS_172 (runCone 511 w14OuterCone c172_out) := hmono_n
      _ = 152611321 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((152611321 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((944596 * 944596 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
