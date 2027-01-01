import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 395` Hermite Multiplier (`gamma = 34587470 / 1000000 = 34.587470`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x20` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `118899843` (`gamma_exact = 34.587469 <= 34.587470`).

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
def W14_GAMMA_NUM : Nat := 34587470
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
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
[0, 995199872, 1985347968, 2970444288, 3950488832, 4925481600, 5895422592, 6860311808, 7820149248, 8774934912,
  9724668800, 10669350912, 11608981248, 12543559808, 13473086592, 14397561600, 15316984832, 16231356288, 17140675968, 18044943872,
  18944160000, 19838324352, 20727436928, 21611497728, 22490506752, 23364464000, 24233369472, 25097223168, 25956025088, 26809775232,
  27658473600, 28502120192, 29340715008, 30174258048, 31002749312, 31826188800, 32644576512, 33457912448, 34266196608, 35069428992,
  35867609600, 36660738432, 37448815488, 38231840768, 39009814272, 39782736000, 40550605952, 41313424128, 42071190528, 42823905152,
  43571568000, 44314179072, 45051738368, 45784245888, 46511701632, 47234105600, 47951457792, 48663758208, 49371006848, 50073203712,
  50770348800, 51462442112, 52149483648, 52831473408, 53508411392, 54180297600, 54847132032, 55508914688, 56165645568, 56817324672,
  57463952000, 58105527552, 58742051328, 59373523328, 59999943552, 60621312000, 61237628672, 61848893568, 62455106688, 63056268032,
  63652377600, 64243435392, 64829441408, 65410395648, 65986298112, 66557148800, 67122947712, 67683694848, 68239390208, 68790033792,
  69335625600, 69876165632, 70411653888, 70942090368, 71467475072, 71987808000, 72503089152, 73013318528, 73518496128, 74018621952,
  74513696000, 75003718272, 75488688768, 75968607488, 76443474432, 76913289600, 77378052992, 77837764608, 78292424448, 78742032512,
  79186588800, 79626093312, 80060546048, 80489947008, 80914296192, 81333593600, 81747839232, 82157033088, 82561175168, 82960265472,
  83354304000, 83743290752, 84127225728, 84506108928, 84879940352, 85248720000, 85612447872, 85971123968, 86324748288, 86673320832,
  87016841600, 87355310592, 87688727808, 88017093248, 88340406912, 88658668800, 88971878912, 89280037248, 89583143808, 89881198592,
  90174201600, 90462152832, 90745052288, 91022899968, 91295695872, 91563440000, 91826132352, 92083772928, 92336361728, 92583898752,
  92826384000, 93063817472, 93296199168, 93523529088, 93745807232, 93963033600, 94175208192, 94382331008, 94584402048, 94781421312,
  94973388800, 95160304512, 95342168448, 95518980608, 95690740992, 95857449600, 96019106432, 96175711488, 96327264768, 96473766272,
  96615216000, 96751613952, 96882960128, 97009254528, 97130497152, 97246688000, 97357827072, 97463914368, 97564949888, 97660933632,
  97751865600, 97837745792, 97918574208, 97994350848, 98065075712, 98130748800, 98191370112, 98246939648, 98297457408, 98342923392,
  98383337600, 98418700032, 98449010688, 98474269568, 98494476672, 98509632000, 98519735552, 98524787328, 98524787328, 98519735552,
  98509632000, 98494476672, 98474269568, 98449010688, 98418700032, 98383337600, 98342923392, 98297457408, 98246939648, 98191370112,
  98130748800, 98065075712, 97994350848, 97918574208, 97837745792, 97751865600, 97660933632, 97564949888, 97463914368, 97357827072,
  97246688000, 97130497152, 97009254528, 96882960128, 96751613952, 96615216000, 96473766272, 96327264768, 96175711488, 96019106432,
  95857449600, 95690740992, 95518980608, 95342168448, 95160304512, 94973388800, 94781421312, 94584402048, 94382331008, 94175208192,
  93963033600, 93745807232, 93523529088, 93296199168, 93063817472, 92826384000, 92583898752, 92336361728, 92083772928, 91826132352,
  91563440000, 91295695872, 91022899968, 90745052288, 90462152832, 90174201600, 89881198592, 89583143808, 89280037248, 88971878912,
  88658668800, 88340406912, 88017093248, 87688727808, 87355310592, 87016841600, 86673320832, 86324748288, 85971123968, 85612447872,
  85248720000, 84879940352, 84506108928, 84127225728, 83743290752, 83354304000, 82960265472, 82561175168, 82157033088, 81747839232,
  81333593600, 80914296192, 80489947008, 80060546048, 79626093312, 79186588800, 78742032512, 78292424448, 77837764608, 77378052992,
  76913289600, 76443474432, 75968607488, 75488688768, 75003718272, 74513696000, 74018621952, 73518496128, 73013318528, 72503089152,
  71987808000, 71467475072, 70942090368, 70411653888, 69876165632, 69335625600, 68790033792, 68239390208, 67683694848, 67122947712,
  66557148800, 65986298112, 65410395648, 64829441408, 64243435392, 63652377600, 63056268032, 62455106688, 61848893568, 61237628672,
  60621312000, 59999943552, 59373523328, 58742051328, 58105527552, 57463952000, 56817324672, 56165645568, 55508914688, 54847132032,
  54180297600, 53508411392, 52831473408, 52149483648, 51462442112, 50770348800, 50073203712, 49371006848, 48663758208, 47951457792,
  47234105600, 46511701632, 45784245888, 45051738368, 44314179072, 43571568000, 42823905152, 42071190528, 41313424128, 40550605952,
  39782736000, 39009814272, 38231840768, 37448815488, 36660738432, 35867609600, 35069428992, 34266196608, 33457912448, 32644576512,
  31826188800, 31002749312, 30174258048, 29340715008, 28502120192, 27658473600, 26809775232, 25956025088, 25097223168, 24233369472,
  23364464000, 22490506752, 21611497728, 20727436928, 19838324352, 18944160000, 18044943872, 17140675968, 16231356288, 15316984832,
  14397561600, 13473086592, 12543559808, 11608981248, 10669350912, 9724668800, 8774934912, 7820149248, 6860311808, 5895422592,
  4925481600, 3950488832, 2970444288, 1985347968, 995199872, 0]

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
[0, 143218727, 285717747, 427496900, 568556011, 708894891, 848513336, 987411126, 1125588023, 1263043806,
  1399778273, 1535791240, 1671082539, 1805652016, 1939499535, 2072624981, 2205028248, 2336709245, 2467667896, 2597904138,
  2727417924, 2856209218, 2984277997, 3111624252, 3238247985, 3364149210, 3489327951, 3613784245, 3737518138, 3860529687,
  3982818959, 4104386029, 4225230982, 4345353912, 4464754921, 4583434119, 4701391624, 4818627560, 4935142059, 5050935259,
  5166007305, 5280358347, 5393988542, 5506898050, 5619087037, 5730555673, 5841304132, 5951332592, 6060641235, 6169230251,
  6277099841, 6384250209, 6490681560, 6596394099, 6701388031, 6805663564, 6909220903, 7012060254, 7114181826, 7215585826,
  7316272461, 7416241935, 7515494448, 7614030198, 7711849379, 7808952183, 7905338797, 8001009405, 8095964184, 8190203308,
  8283726945, 8376535256, 8468628399, 8560006523, 8650669774, 8740618291, 8829852205, 8918371639, 9006176706, 9093267511,
  9179644148, 9265306703, 9350255250, 9434489852, 9518010560, 9600817414, 9682910442, 9764289658, 9844955063, 9924906645,
  10004144378, 10082668220, 10160478112, 10237573981, 10313955735, 10389623265, 10464576444, 10538815126, 10612339145, 10685148316,
  10757242431, 10828621261, 10899284554, 10969232035, 11038463404, 11106978335, 11174776477, 11241857449, 11308220843, 11373866222,
  11438793117, 11503001029, 11566489423, 11629257730, 11691305344, 11752631620, 11813235874, 11873117378, 11932275362, 11990709008,
  12048417451, 12105399775, 12161655008, 12217182122, 12271980027, 12326047570, 12379383528, 12431986605, 12483855427, 12534988535,
  12585384378, 12635041304, 12683957552, 12732131241, 12779560353, 12826242720, 12872175997, 12917357629, 12961789740, 13005474497,
  13048413948, 13090609979, 13132064523, 13172779476, 13212757417, 13251999565, 13290507746, 13328283749, 13365329326, 13401646192,
  13437236024, 13472100462, 13506241109, 13539659485, 13572357118, 13604335498, 13635596077, 13666140270, 13695969454, 13725084920,
  13753487968, 13781179862, 13808161825, 13834435043, 13860000613, 13884859643, 13909013202, 13932462320, 13955207988, 13977251155,
  13998592733, 14019233591, 14039174507, 14058416270, 14076959629, 14094805291, 14111953922, 14128406145, 14144163218, 14159226914,
  14173597597, 14187275704, 14200261510, 14212555248, 14224157223, 14235067576, 14245286402, 14254814481, 14263651809, 14271798334,
  14279253957, 14286018528, 14292091850, 14297473676, 14302163838, 14306161986, 14309467717, 14312080574, 14314000185, 14315225985,
  14315757351, 14315593748, 14314734439, 14313179070, 14310926929, 14307977093, 14304328577, 14299980331, 14294931241, 14289180286,
  14282726217, 14275567713, 14267703385, 14259131768, 14249851497, 14239860956, 14229158449, 14217742201, 14205610616, 14192761887,
  14179193719, 14164904144, 14149891008, 14134151887, 14117684575, 14100486419, 14082555060, 14063887585, 14044481266, 14024333174,
  14003440244, 13981799310, 13959407045, 13936259952, 13912354415, 13887686664, 13862252769, 13836048648, 13809070003, 13781312537,
  13752771560, 13723442174, 13693319260, 13662397464, 13630671179, 13598134536, 13564781375, 13530605234, 13495599322, 13459756581,
  13423069455, 13385529970, 13347129697, 13307859708, 13267710522, 13226672051, 13184733527, 13141883452, 13098109408, 13053397989,
  13007734644, 12961103476, 12913486999, 12864865772, 12815217951, 12764518625, 12712738098, 12660481922, 12607758020, 12554553013,
  12500847917, 12446650673, 12391958400, 12336861794, 12281186555, 12225012968, 12168338021, 12111158662, 12053471796, 11995274284,
  11936562945, 11877334552, 11817579930, 11757301667, 11696496395, 11635160696, 11573291103, 11510884097, 11447929915, 11384431130,
  11320384061, 11255784982, 11190630085, 11124909047, 11058624429, 10991772266, 10924348502, 10856349029, 10787769672, 10718606187,
  10648854259, 10578502573, 10507553602, 10436002808, 10363845572, 10291077195, 10217692894, 10143775576, 10069393619, 9994365685,
  9918701386, 9842380443, 9765397356, 9687761912, 9609453023, 9530464895, 9450886645, 9370617081, 9289650022, 9207979192,
  9125598154, 9042500351, 8958679107, 8874144719, 8788873024, 8702856901, 8616089034, 8528579978, 8440304053, 8351253468,
  8261438932, 8170833507, 8079486386, 7987350710, 7894398223, 7800619920, 7706006523, 7610548536, 7514257069, 7417101211,
  7319070681, 7220154937, 7120343100, 7019646480, 6918031064, 6815484996, 6711996087, 6607586078, 6502225820, 6395849930,
  6288498957, 6180146427, 6070755226, 5960351213, 5848874228, 5736359695, 5622733219, 5508016001, 5392179249, 5275202140,
  5157068765, 5037754850, 4917234917, 4795490070, 4672496674, 4548230229, 4422667011, 4295774709, 4167549287, 4037935414,
  3906901261, 3774413270, 3640435707, 3504930377, 3367857500, 3229173522, 3088833016, 2946786645, 2802992961, 2657380102,
  2509886268, 2360444431, 2208981070, 2055415495, 1899659280, 1741613864, 1581173687, 1418207654, 1252574801, 1084113024,
  912632738, 737911423, 559677417, 377598943, 191255534, 0]

private def eVec130 : List Nat :=
[0, 13066921, 26057782, 38972083, 51809327, 64569026, 77250696, 89853863, 102378057, 114822822,
  127187711, 139472292, 151676142, 163798848, 175840013, 187799246, 199676168, 211470413, 223181624, 234809452,
  246353563, 257813630, 269189336, 280480374, 291686448, 302807271, 313842565, 324792061, 335655499, 346432631,
  357123214, 367727015, 378243812, 388673389, 399015539, 409270063, 419436772, 429515484, 439506023, 449408225,
  459221931, 468946990, 478583259, 488130601, 497588890, 506958003, 516237826, 525428253, 534529183, 543540523,
  552462187, 561294094, 570036172, 578688354, 587250578, 595722791, 604104944, 612396996, 620598910, 628710656,
  636732209, 644663551, 652504670, 660255556, 667916208, 675486630, 682966830, 690356822, 697656624, 704866261,
  711985761, 719015159, 725954493, 732803805, 739563146, 746232566, 752812123, 759301879, 765701899, 772012254,
  778233018, 784364270, 790406092, 796358572, 802221800, 807995870, 813680882, 819276936, 824784140, 830202602,
  835532435, 840773757, 845926687, 850991349, 855967869, 860856378, 865657008, 870369896, 874995182, 879533008,
  883983520, 888346866, 892623198, 896812669, 900915437, 904931662, 908861505, 912705133, 916462711, 920134411,
  923720405, 927220868, 930635977, 933965912, 937210855, 940370991, 943446505, 946437586, 949344426, 952167216,
  954906151, 957561429, 960133247, 962621807, 965027311, 967349963, 969589968, 971747536, 973822875, 975816196,
  977727712, 979557637, 981306188, 982973581, 984560035, 986065770, 987491009, 988835974, 990101283, 991287548,
  992395377, 993425375, 994378138, 995254263, 996054337, 996778947, 997428672, 998004089, 998505769, 998934279,
  999290183, 999574039, 999786400, 999927818, 999998837, 1000000000, 999931843, 999794900, 999589700, 999316768,
  998976625, 998569788, 998096770, 997558080, 996954224, 996285702, 995553012, 994756648, 993897099, 992974851,
  991990388, 990944186, 989836722, 988668467, 987439887, 986151448, 984803609, 983396828, 981931558, 980408248,
  978827346, 977189294, 975494533, 973743497, 971936620, 970074332, 968157059, 966185223, 964159246, 962079542,
  959946525, 957760606, 955522190, 953231684, 950889485, 948495994, 946051603, 943556705, 941011688, 938416938,
  935772836, 933079764, 930338097, 927548209, 924710471, 921825252, 918892916, 915913827, 912888343, 909816821,
  906699616, 903537079, 900329559, 897077401, 893780950, 890440545, 887056526, 883629227, 880158981, 876646119,
  873090969, 869493855, 865855101, 862175027, 858453951, 854692188, 850890051, 847047851, 843165896, 839244492,
  835283942, 831284547, 827246606, 823170416, 819056271, 814904462, 810715280, 806489012, 802225943, 797926357,
  793590534, 789218753, 784811291, 780368421, 775890418, 771377549, 766830085, 762248291, 757632431, 752982767,
  748299559, 743583066, 738833543, 734051244, 729236421, 724389325, 719510204, 714599305, 709656871, 704683145,
  699678368, 694642779, 689576615, 684480111, 679353500, 674197014, 669010884, 663824754, 658638624, 653452494,
  648266364, 643080234, 637894104, 632707974, 627521844, 622335714, 617149584, 611963454, 606777324, 601591194,
  596405064, 591218934, 586032803, 580846672, 575660541, 570474410, 565288279, 560102148, 554916017, 549729886,
  544543755, 539357624, 534171493, 528985362, 523799231, 518613100, 513426969, 508240838, 503054707, 497868576,
  492682445, 487496314, 482310183, 477124052, 471937921, 466751790, 461565659, 456379528, 451193397, 446007266,
  440821135, 435635004, 430448873, 425262742, 420076611, 414890480, 409704349, 404518218, 399332087, 394145956,
  388959825, 383773694, 378587563, 373401432, 368215301, 363029170, 357843039, 352656908, 347470777, 342284646,
  337098515, 331912384, 326726253, 321540122, 316353991, 311167860, 305981729, 300795598, 295609467, 290423336,
  285237205, 280051074, 274864943, 269678812, 264492681, 259306550, 254120419, 248934288, 243748157, 238562026,
  233375895, 228189764, 223003633, 217817502, 212631371, 207445240, 202259109, 197072978, 191886847, 186700716,
  181514585, 176328454, 171142323, 165956192, 160770061, 155583930, 150397799, 145211668, 140025537, 134839406,
  129653275, 124467144, 119281013, 114094882, 108908751, 103722620, 98536489, 93350358, 88164227, 82978096,
  77791965, 72605834, 67419703, 62233572, 57047441, 51861310, 46675179, 41489048, 36302917, 31116786,
  25930655, 20744524, 15558393, 10372262, 5186131, 0]

private def u130 : List Nat :=
[0, 143218728, 285717749, 427496902, 568556014, 708894894, 848513340, 987411130, 1125588028, 1263043811,
  1399778279, 1535791246, 1671082546, 1805652023, 1939499543, 2072624989, 2205028256, 2336709254, 2467667905, 2597904148,
  2727417934, 2856209229, 2984278008, 3111624264, 3238247997, 3364149223, 3489327964, 3613784258, 3737518152, 3860529701,
  3982818974, 4104386044, 4225230998, 4345353928, 4464754937, 4583434136, 4701391641, 4818627578, 4935142077, 5050935277,
  5166007324, 5280358366, 5393988562, 5506898070, 5619087057, 5730555694, 5841304153, 5951332614, 6060641257, 6169230273,
  6277099864, 6384250232, 6490681583, 6596394123, 6701388055, 6805663588, 6909220928, 7012060279, 7114181851, 7215585852,
  7316272487, 7416241961, 7515494475, 7614030225, 7711849406, 7808952211, 7905338825, 8001009433, 8095964212, 8190203337,
  8283726974, 8376535285, 8468628429, 8560006553, 8650669804, 8740618321, 8829852236, 8918371670, 9006176737, 9093267542,
  9179644180, 9265306735, 9350255282, 9434489884, 9518010593, 9600817447, 9682910475, 9764289691, 9844955096, 9924906679,
  10004144412, 10082668254, 10160478146, 10237574016, 10313955770, 10389623300, 10464576479, 10538815161, 10612339180, 10685148352,
  10757242467, 10828621297, 10899284590, 10969232071, 11038463441, 11106978372, 11174776514, 11241857486, 11308220880, 11373866259,
  11438793154, 11503001067, 11566489461, 11629257768, 11691305382, 11752631658, 11813235912, 11873117416, 11932275400, 11990709047,
  12048417490, 12105399814, 12161655047, 12217182161, 12271980066, 12326047609, 12379383567, 12431986644, 12483855466, 12534988575,
  12585384418, 12635041344, 12683957592, 12732131281, 12779560393, 12826242760, 12872176037, 12917357669, 12961789780, 13005474537,
  13048413988, 13090610019, 13132064563, 13172779516, 13212757457, 13251999605, 13290507786, 13328283789, 13365329366, 13401646232,
  13437236064, 13472100502, 13506241149, 13539659525, 13572357158, 13604335538, 13635596117, 13666140310, 13695969494, 13725084960,
  13753488008, 13781179902, 13808161865, 13834435083, 13860000653, 13884859683, 13909013242, 13932462360, 13955208028, 13977251195,
  13998592773, 14019233631, 14039174547, 14058416310, 14076959669, 14094805331, 14111953962, 14128406185, 14144163258, 14159226954,
  14173597637, 14187275744, 14200261550, 14212555287, 14224157262, 14235067615, 14245286441, 14254814520, 14263651848, 14271798373,
  14279253996, 14286018567, 14292091889, 14297473715, 14302163877, 14306162024, 14309467755, 14312080612, 14314000223, 14315226023,
  14315757389, 14315593786, 14314734477, 14313179108, 14310926966, 14307977130, 14304328614, 14299980368, 14294931278, 14289180323,
  14282726254, 14275567750, 14267703422, 14259131804, 14249851533, 14239860992, 14229158485, 14217742237, 14205610652, 14192761923,
  14179193754, 14164904179, 14149891043, 14134151922, 14117684610, 14100486454, 14082555095, 14063887619, 14044481300, 14024333208,
  14003440278, 13981799344, 13959407079, 13936259985, 13912354448, 13887686697, 13862252802, 13836048681, 13809070036, 13781312569,
  13752771592, 13723442206, 13693319292, 13662397496, 13630671211, 13598134567, 13564781406, 13530605265, 13495599353, 13459756612,
  13423069485, 13385530000, 13347129727, 13307859738, 13267710552, 13226672080, 13184733556, 13141883481, 13098109437, 13053398018,
  13007734672, 12961103504, 12913487027, 12864865800, 12815217979, 12764518652, 12712738125, 12660481949, 12607758047, 12554553040,
  12500847943, 12446650699, 12391958426, 12336861820, 12281186581, 12225012993, 12168338046, 12111158687, 12053471821, 11995274309,
  11936562969, 11877334576, 11817579954, 11757301691, 11696496419, 11635160719, 11573291126, 11510884120, 11447929938, 11384431152,
  11320384083, 11255785004, 11190630107, 11124909069, 11058624450, 10991772287, 10924348523, 10856349050, 10787769693, 10718606207,
  10648854279, 10578502593, 10507553622, 10436002828, 10363845591, 10291077214, 10217692913, 10143775595, 10069393638, 9994365703,
  9918701404, 9842380461, 9765397374, 9687761930, 9609453040, 9530464912, 9450886662, 9370617098, 9289650038, 9207979208,
  9125598170, 9042500367, 8958679123, 8874144734, 8788873039, 8702856916, 8616089049, 8528579993, 8440304067, 8351253482,
  8261438946, 8170833521, 8079486400, 7987350723, 7894398236, 7800619933, 7706006536, 7610548549, 7514257081, 7417101223,
  7319070693, 7220154949, 7120343111, 7019646491, 6918031075, 6815485007, 6711996098, 6607586088, 6502225830, 6395849940,
  6288498967, 6180146437, 6070755235, 5960351222, 5848874237, 5736359704, 5622733228, 5508016009, 5392179257, 5275202148,
  5157068773, 5037754858, 4917234924, 4795490077, 4672496681, 4548230236, 4422667018, 4295774715, 4167549293, 4037935420,
  3906901267, 3774413275, 3640435712, 3504930382, 3367857505, 3229173527, 3088833020, 2946786649, 2802992965, 2657380106,
  2509886272, 2360444434, 2208981073, 2055415498, 1899659283, 1741613867, 1581173689, 1418207656, 1252574803, 1084113026,
  912632740, 737911424, 559677418, 377598944, 191255535, 0]

private def c172_m0 : List Nat :=
[0, 118899889, 237212170, 354936725, 472073425, 588622132, 704582696, 819954955, 934738737, 1048933856,
  1162540114, 1275557301, 1387985192, 1499823550, 1611072124, 1721730648, 1831798841, 1941276407, 2050163035, 2158458396,
  2266162145, 2373273919, 2479793337, 2585720001, 2691053492, 2795793371, 2899939179, 3003490437, 3106446642, 3208807268,
  3310571765, 3411739558, 3512310045, 3612282598, 3711656560, 3810431243, 3908605929, 4006179867, 4103152271, 4199522320,
  4295289152, 4390451866, 4485009516, 4578961112, 4672305614, 4765041929, 4857168906, 4948685333, 5039589931, 5129881346,
  5219558141, 5308618787, 5397061647, 5484884957, 5572090084, 5658678377, 5744651168, 5830009771, 5914755839, 5998891176,
  6082417024, 6165334610, 6247645116, 6329349733, 6410449633, 6490945972, 6570839886, 6650132469, 6728824823, 6806918032,
  6884413161, 6961311259, 7037613331, 7113320335, 7188433267, 7262953158, 7336880912, 7410217389, 7482963540, 7555120271,
  7626688496, 7697669251, 7768063358, 7837871592, 7907094738, 7975733620, 8043788986, 8111261566, 8178152071, 8244461194,
  8310189608, 8375337999, 8439907032, 8503897324, 8567309474, 8630144090, 8692401764, 8754083128, 8815188734, 8875719020,
  8935674467, 8995055538, 9053863219, 9112097477, 9169758747, 9226847443, 9283363960, 9339308671, 9394681930, 9449484070,
  9503715402, 9557376184, 9610466687, 9662987159, 9714937829, 9766318903, 9817130566, 9867372945, 9917046181, 9966150393,
  10014685678, 10062652109, 10110049700, 10156878479, 10203138450, 10248829595, 10293951872, 10338505214, 10382489529, 10425904703,
  10468750555, 10511026919, 10552733605, 10593870397, 10634437052, 10674433301, 10713859358, 10752715834, 10791002283, 10828718315,
  10865863427, 10902437085, 10938438816, 10973868026, 11008724092, 11043006912, 11076715797, 11109850025, 11142408842, 11174391461,
  11205797061, 11236624788, 11266873852, 11296543327, 11325632251, 11354139625, 11382064518, 11409405854, 11436162518, 11462333464,
  11487917495, 11512913707, 11537320930, 11561137834, 11584363047, 11606995149, 11629032674, 11650474229, 11671318249, 11691563118,
  11711207168, 11730248678, 11748686002, 11766517307, 11783740700, 11800354228, 11816356078, 11831744275, 11846516477, 11860670591,
  11874204382, 11887115412, 11899401408, 11911059759, 11922088076, 11932483551, 11942243515, 11951365148, 11959845524, 11967681642,
  11974870377, 11981408474, 11987292586, 11992519249, 11997084875, 12000985760, 12004218034, 12006777823, 12008660956, 12009863100,
  12010379752, 12010206226, 12009337642, 12007768915, 12005494738, 12002509568, 11998807609, 11994382855, 11989228917, 11983339083,
  11976706289, 11969323083, 11961181588, 11952273454, 11942589807, 11932121208, 11920857507, 11908787792, 11895900265, 11882182090,
  11867619203, 11852196030, 11835895138, 11818696709, 11800576903, 11782072732, 11763182491, 11743904449, 11724236866, 11704239581,
  11683939840, 11663243222, 11642147924, 11620647857, 11598745446, 11576438832, 11553726135, 11530605454, 11507070482, 11483123670,
  11458763057, 11433986662, 11408792483, 11383173974, 11357124506, 11330651121, 11303760946, 11276433370, 11248661534, 11220461985,
  11191827832, 11162761614, 11133285021, 11103362276, 11072986236, 11042159393, 11010889174, 10979163374, 10946979564, 10914335274,
  10881228027, 10847655303, 10813619657, 10779118540, 10744144198, 10708693975, 10672770458, 10636370960, 10599503400, 10562154397,
  10524304963, 10485963038, 10447125737, 10407883754, 10368062785, 10327743113, 10286921724, 10245595561, 10203761526, 10161416479,
  10118557234, 10075180561, 10031277283, 9986849983, 9941895290, 9896409783, 9850389992, 9803832393, 9756727221, 9709077044,
  9660878177, 9612126891, 9562819373, 9512945298, 9462507221, 9411501173, 9359923095, 9307768874, 9255034330, 9201715215,
  9147807209, 9093298993, 9038193035, 8982484792, 8926169640, 8869242874, 8811699707, 8753623041, 8695081247, 8635892982,
  8576067852, 8515585573, 8454440638, 8392642828, 8330171049, 8267019501, 8203277294, 8138843228, 8073711117, 8007874676,
  7941327461, 7874062909, 7806074335, 7737372028, 7667931818, 7597746575, 7526808974, 7455129560, 7382682645, 7309460429,
  7235473611, 7160695243, 7085174507, 7008864534, 6931737057, 6853783060, 6774993253, 6695358127, 6614888780, 6533554288,
  6451344356, 6368248429, 6284255613, 6199377204, 6113579172, 6026849645, 5939176418, 5850581214, 5761034866, 5670471972,
  5578933060, 5486391636, 5392810564, 5298215681, 5202546803, 5105839329, 5008018837, 4909106501, 4809073500, 4707898981,
  4605567002, 4502053255, 4397332226, 4291384981, 4184187844, 4075716272, 3965946494, 3854846151, 3742411153, 3628586112,
  3513339138, 3396636607, 3278442713, 3158719184, 3037426155, 2914519978, 2789955125, 2663682144, 2535659463, 2405815078,
  2274087033, 2140408120, 2004704613, 1866895586, 1726892338, 1584595983, 1439900569, 1292674524, 1142776287, 990042987,
  834284016, 675275420, 512743390, 346352567, 175675322, 0]

private def c172_out : List Nat :=
[0, 118899844, 237212080, 354936590, 472073246, 588621909, 704582429, 819954645, 934738384, 1048933460,
  1162539676, 1275556821, 1387984670, 1499822987, 1611071520, 1721730004, 1831798157, 1941275684, 2050162272, 2158457594,
  2266161304, 2373273040, 2479792421, 2585719047, 2691052500, 2795792342, 2899938114, 3003489336, 3106445505, 3208806096,
  3310570558, 3411738316, 3512308769, 3612281288, 3711655216, 3810429866, 3908604519, 4006178425, 4103150798, 4199520815,
  4295287616, 4390450299, 4485007919, 4578959485, 4672303957, 4765040242, 4857167190, 4948683589, 5039588159, 5129879546,
  5219556314, 5308616933, 5397059767, 5484883050, 5572088151, 5658676418, 5744649184, 5830007762, 5914753806, 5998889118,
  6082414943, 6165332505, 6247642988, 6329347582, 6410447460, 6490943777, 6570837669, 6650130231, 6728822564, 6806915752,
  6884410861, 6961308939, 7037610991, 7113317976, 7188430889, 7262950761, 7336878497, 7410214956, 7482961090, 7555117804,
  7626686012, 7697666750, 7768060840, 7837869058, 7907092188, 7975731055, 8043786406, 8111258971, 8178149462, 8244458571,
  8310186971, 8375335348, 8439904368, 8503894647, 8567306784, 8630141388, 8692399050, 8754080402, 8815185996, 8875716271,
  8935671707, 8995052767, 9053860437, 9112094685, 9169755945, 9226844632, 9283361139, 9339305841, 9394679091, 9449481222,
  9503712546, 9557373320, 9610463815, 9662984280, 9714934943, 9766316010, 9817127666, 9867370038, 9917043268, 9966147474,
  10014682753, 10062649178, 10110046763, 10156875537, 10203135504, 10248826645, 10293948917, 10338502255, 10382486567, 10425901737,
  10468747586, 10511023947, 10552730631, 10593867420, 10634434072, 10674430318, 10713856373, 10752712848, 10790999295, 10828715326,
  10865860437, 10902434094, 10938435824, 10973865034, 11008721100, 11043003920, 11076712805, 11109847033, 11142405850, 11174388470,
  11205794071, 11236621799, 11266870864, 11296540341, 11325629267, 11354136643, 11382061538, 11409402876, 11436159542, 11462330491,
  11487914525, 11512910741, 11537317967, 11561134875, 11584360092, 11606992199, 11629029729, 11650471289, 11671315314, 11691560188,
  11711204243, 11730245758, 11748683088, 11766514398, 11783737797, 11800351332, 11816353188, 11831741392, 11846513601, 11860667722,
  11874201520, 11887112557, 11899398560, 11911056919, 11922085244, 11932480727, 11942240699, 11951362340, 11959842725, 11967678852,
  11974867596, 11981405702, 11987289823, 11992516495, 11997082131, 12000983026, 12004215309, 12006775108, 12008658251, 12009860405,
  12010377067, 12010203551, 12009334977, 12007766261, 12005492095, 12002506937, 11998804989, 11994380246, 11989226319, 11983336496,
  11976703714, 11969320520, 11961179037, 11952270916, 11942587282, 11932118696, 11920855008, 11908785306, 11895897792, 11882179630,
  11867616756, 11852193597, 11835892719, 11818694304, 11800574512, 11782070355, 11763180128, 11743902100, 11724234531, 11704237260,
  11683937533, 11663240929, 11642145645, 11620645592, 11598743195, 11576436595, 11553723912, 11530603245, 11507068287, 11483121489,
  11458760890, 11433984509, 11408790344, 11383171849, 11357122395, 11330649024, 11303758863, 11276431301, 11248659479, 11220459944,
  11191825805, 11162759601, 11133283022, 11103360291, 11072984265, 11042157436, 11010887231, 10979161445, 10946977649, 10914333373,
  10881226140, 10847653430, 10813617798, 10779116695, 10744142367, 10708692158, 10672768655, 10636369171, 10599501625, 10562152636,
  10524303216, 10485961305, 10447124018, 10407882049, 10368061094, 10327741436, 10286920061, 10245593912, 10203759891, 10161414857,
  10118555626, 10075178967, 10031275703, 9986848417, 9941893738, 9896408245, 9850388468, 9803830883, 9756725725, 9709075562,
  9660876709, 9612125437, 9562817933, 9512943872, 9462505809, 9411499775, 9359921711, 9307767504, 9255032974, 9201713873,
  9147805881, 9093297679, 9038191735, 8982483506, 8926168368, 8869241616, 8811698463, 8753621811, 8695080031, 8635891780,
  8576066664, 8515584399, 8454439478, 8392641682, 8330169917, 8267018383, 8203276190, 8138842138, 8073710041, 8007873614,
  7941326413, 7874061875, 7806073315, 7737371022, 7667930826, 7597745597, 7526808010, 7455128610, 7382681709, 7309459507,
  7235472703, 7160694349, 7085173627, 7008863668, 6931736205, 6853782222, 6774992429, 6695357317, 6614887984, 6533553506,
  6451343588, 6368247675, 6284254873, 6199376478, 6113578460, 6026848947, 5939175734, 5850580544, 5761034210, 5670471330,
  5578932432, 5486391022, 5392809964, 5298215095, 5202546231, 5105838771, 5008018293, 4909105971, 4809072984, 4707898479,
  4605566514, 4502052781, 4397331766, 4291384535, 4184187412, 4075715854, 3965946090, 3854845761, 3742410777, 3628585750,
  3513338790, 3396636273, 3278442393, 3158718878, 3037425863, 2914519700, 2789954860, 2663681893, 2535659226, 2405814855,
  2274086824, 2140407925, 2004704432, 1866895419, 1726892185, 1584595844, 1439900444, 1292674413, 1142776190, 990042904,
  834283947, 675275365, 512743349, 346352540, 175675308, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 395 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 265 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 74252400 74828000 1000000 tailC_130_1024 265 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 155018131629 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    155018131629 * 575600 ^ 40 ≤ 40 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 40 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 395, (runPrimalTours 395 130 1024 40 (gsInitList180 395)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 395) (b := 130) (epsP := 1024) (s_sub_b := 265) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 74252400) (bp := 74828000) (p := 575600) (q := 1000000)
    (D := 1000000000) (A := 155018131629) (B := 40) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 395 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 223) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 395 172 44000 6 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 223) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 395 172 44000 20 u130 = c172_out := by
  have ha0 : runPrimalTours 395 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 395 172 44000 20 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 395 172 44000 t u130) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 395 172 44000 14 6 u130).trans
        ((congrArg (runPrimalTours 395 172 44000 6) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 395 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 395 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 118899843 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 395 W14_D_FIN W14_EPS_172 (runCone 395 w14OuterCone c172_out) = 118899843 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 118899843 D24 (34587470 * 34587470) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 395 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 395 395 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 395 395 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 395, (gsSchedUQ24_180 395 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 395 w14OuterStages = (runPrimalTours 395 172 W14_EPS_172 20 (runPrimalTours 395 130 W14_EPS_PRE 40 (gsInitList180 395))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 395 w14OuterStages = (runPrimalTours 395 172 44000 20 (runPrimalTours 395 130 1024 40 (gsInitList180 395))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 395 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 395) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 395) (le_refl 395)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 395) (le_refl 395)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 118899843 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 395 W14_D_FIN W14_EPS_172
            (runCone 395 w14OuterCone (gsSchedUQ24_180 395 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 395 W14_D_FIN W14_EPS_172 (runCone 395 w14OuterCone c172_out) := hmono_n
      _ = 118899843 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((118899843 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((34587470 * 34587470 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
