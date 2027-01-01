import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 419` Hermite Multiplier (`gamma = 424322 / 10000 = 42.432200`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x20` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `125758825` (`gamma_exact = 42.432096 <= 42.432200`).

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
def W14_GAMMA_NUM : Nat := 424322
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
[0, 1055821184, 2106590592, 3152308224, 4192974080, 5228588160, 6259150464, 7284660992, 8305119744, 9320526720,
  10330881920, 11336185344, 12336436992, 13331636864, 14321784960, 15306881280, 16286925824, 17261918592, 18231859584, 19196748800,
  20156586240, 21111371904, 22061105792, 23005787904, 23945418240, 24879996800, 25809523584, 26733998592, 27653421824, 28567793280,
  29477112960, 30381380864, 31280596992, 32174761344, 33063873920, 33947934720, 34826943744, 35700900992, 36569806464, 37433660160,
  38292462080, 39146212224, 39994910592, 40838557184, 41677152000, 42510695040, 43339186304, 44162625792, 44981013504, 45794349440,
  46602633600, 47405865984, 48204046592, 48997175424, 49785252480, 50568277760, 51346251264, 52119172992, 52887042944, 53649861120,
  54407627520, 55160342144, 55908004992, 56650616064, 57388175360, 58120682880, 58848138624, 59570542592, 60287894784, 61000195200,
  61707443840, 62409640704, 63106785792, 63798879104, 64485920640, 65167910400, 65844848384, 66516734592, 67183569024, 67845351680,
  68502082560, 69153761664, 69800388992, 70441964544, 71078488320, 71709960320, 72336380544, 72957748992, 73574065664, 74185330560,
  74791543680, 75392705024, 75988814592, 76579872384, 77165878400, 77746832640, 78322735104, 78893585792, 79459384704, 80020131840,
  80575827200, 81126470784, 81672062592, 82212602624, 82748090880, 83278527360, 83803912064, 84324244992, 84839526144, 85349755520,
  85854933120, 86355058944, 86850132992, 87340155264, 87825125760, 88305044480, 88779911424, 89249726592, 89714489984, 90174201600,
  90628861440, 91078469504, 91523025792, 91962530304, 92396983040, 92826384000, 93250733184, 93670030592, 94084276224, 94493470080,
  94897612160, 95296702464, 95690740992, 96079727744, 96463662720, 96842545920, 97216377344, 97585156992, 97948884864, 98307560960,
  98661185280, 99009757824, 99353278592, 99691747584, 100025164800, 100353530240, 100676843904, 100995105792, 101308315904, 101616474240,
  101919580800, 102217635584, 102510638592, 102798589824, 103081489280, 103359336960, 103632132864, 103899876992, 104162569344, 104420209920,
  104672798720, 104920335744, 105162820992, 105400254464, 105632636160, 105859966080, 106082244224, 106299470592, 106511645184, 106718768000,
  106920839040, 107117858304, 107309825792, 107496741504, 107678605440, 107855417600, 108027177984, 108193886592, 108355543424, 108512148480,
  108663701760, 108810203264, 108951652992, 109088050944, 109219397120, 109345691520, 109466934144, 109583124992, 109694264064, 109800351360,
  109901386880, 109997370624, 110088302592, 110174182784, 110255011200, 110330787840, 110401512704, 110467185792, 110527807104, 110583376640,
  110633894400, 110679360384, 110719774592, 110755137024, 110785447680, 110810706560, 110830913664, 110846068992, 110856172544, 110861224320,
  110861224320, 110856172544, 110846068992, 110830913664, 110810706560, 110785447680, 110755137024, 110719774592, 110679360384, 110633894400,
  110583376640, 110527807104, 110467185792, 110401512704, 110330787840, 110255011200, 110174182784, 110088302592, 109997370624, 109901386880,
  109800351360, 109694264064, 109583124992, 109466934144, 109345691520, 109219397120, 109088050944, 108951652992, 108810203264, 108663701760,
  108512148480, 108355543424, 108193886592, 108027177984, 107855417600, 107678605440, 107496741504, 107309825792, 107117858304, 106920839040,
  106718768000, 106511645184, 106299470592, 106082244224, 105859966080, 105632636160, 105400254464, 105162820992, 104920335744, 104672798720,
  104420209920, 104162569344, 103899876992, 103632132864, 103359336960, 103081489280, 102798589824, 102510638592, 102217635584, 101919580800,
  101616474240, 101308315904, 100995105792, 100676843904, 100353530240, 100025164800, 99691747584, 99353278592, 99009757824, 98661185280,
  98307560960, 97948884864, 97585156992, 97216377344, 96842545920, 96463662720, 96079727744, 95690740992, 95296702464, 94897612160,
  94493470080, 94084276224, 93670030592, 93250733184, 92826384000, 92396983040, 91962530304, 91523025792, 91078469504, 90628861440,
  90174201600, 89714489984, 89249726592, 88779911424, 88305044480, 87825125760, 87340155264, 86850132992, 86355058944, 85854933120,
  85349755520, 84839526144, 84324244992, 83803912064, 83278527360, 82748090880, 82212602624, 81672062592, 81126470784, 80575827200,
  80020131840, 79459384704, 78893585792, 78322735104, 77746832640, 77165878400, 76579872384, 75988814592, 75392705024, 74791543680,
  74185330560, 73574065664, 72957748992, 72336380544, 71709960320, 71078488320, 70441964544, 69800388992, 69153761664, 68502082560,
  67845351680, 67183569024, 66516734592, 65844848384, 65167910400, 64485920640, 63798879104, 63106785792, 62409640704, 61707443840,
  61000195200, 60287894784, 59570542592, 58848138624, 58120682880, 57388175360, 56650616064, 55908004992, 55160342144, 54407627520,
  53649861120, 52887042944, 52119172992, 51346251264, 50568277760, 49785252480, 48997175424, 48204046592, 47405865984, 46602633600,
  45794349440, 44981013504, 44162625792, 43339186304, 42510695040, 41677152000, 40838557184, 39994910592, 39146212224, 38292462080,
  37433660160, 36569806464, 35700900992, 34826943744, 33947934720, 33063873920, 32174761344, 31280596992, 30381380864, 29477112960,
  28567793280, 27653421824, 26733998592, 25809523584, 24879996800, 23945418240, 23005787904, 22061105792, 21111371904, 20156586240,
  19196748800, 18231859584, 17261918592, 16286925824, 15306881280, 14321784960, 13331636864, 12336436992, 11336185344, 10330881920,
  9320526720, 8305119744, 7284660992, 6259150464, 5228588160, 4192974080, 3152308224, 2106590592, 1055821184, 0]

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
[0, 151749056, 302779756, 453092107, 602686110, 751561765, 899719067, 1047158007, 1193878571, 1339880742,
  1485164497, 1629729809, 1773576644, 1916704963, 2059114722, 2200805870, 2341778349, 2482032094, 2621567032, 2760383084,
  2898480162, 3035858168, 3172516997, 3308456532, 3443676647, 3578177205, 3711958057, 3845019041, 3977359983, 4108980694,
  4239880971, 4370060593, 4499519321, 4628256935, 4756273234, 4883568033, 5010141163, 5135992472, 5261121823, 5385529100,
  5509214198, 5632177026, 5754417508, 5875935582, 5996731199, 6116804324, 6236154935, 6354783022, 6472688586, 6589871642,
  6706332215, 6822070340, 6937086064, 7051379444, 7164950547, 7277799448, 7389926232, 7501330993, 7612013834, 7721974863,
  7831214199, 7939731966, 8047528296, 8154603327, 8260957204, 8366590078, 8471502104, 8575693443, 8679164261, 8781914728,
  8883945018, 8985255310, 9085845785, 9185716632, 9284868054, 9383300253, 9481013435, 9578007805, 9674283569, 9769840933,
  9864680103, 9958801285, 10052204688, 10144890520, 10236858987, 10328110292, 10418644636, 10508462217, 10597563229, 10685947864,
  10773616310, 10860568749, 10946805359, 11032326314, 11117131782, 11201221925, 11284596899, 11367256854, 11449201936, 11530432284,
  11610948030, 11690749296, 11769836195, 11848208831, 11925867300, 12002811686, 12079042064, 12154558497, 12229361036, 12303449721,
  12376824580, 12449485627, 12521432863, 12592666276, 12663185841, 12732991514, 12802083238, 12870460938, 12938124523, 13005073884,
  13071308894, 13136829408, 13201635259, 13265726261, 13329102207, 13391762868, 13453707993, 13514937306, 13575450506, 13635247269,
  13694327242, 13752690045, 13810335271, 13867262481, 13923471208, 13978960951, 14033731176, 14087781314, 14141110759, 14193718867,
  14245604952, 14296768288, 14347208103, 14396923581, 14445913856, 14494178011, 14541715075, 14588524020, 14634603756, 14679953130,
  14724570919, 14768455828, 14811606482, 14854021421, 14895699095, 14936637852, 14976835931, 15016291451, 15055002395, 15092966593,
  15130181701, 15166645164, 15202359106, 15237325694, 15271546976, 15305024838, 15337761214, 15369757999, 15401017772, 15431541751,
  15461331763, 15490389597, 15518717005, 15546315702, 15573187365, 15599333635, 15624756114, 15649456321, 15673435785, 15696695996,
  15719238406, 15741064430, 15762175445, 15782572742, 15802257622, 15821231347, 15839495141, 15857050190, 15873897591, 15890038452,
  15905473843, 15920204793, 15934232292, 15947557291, 15960180700, 15972103390, 15983326137, 15993849731, 16003674921, 16012802414,
  16021232876, 16028966931, 16036005835, 16042351362, 16048003877, 16052963815, 16057231453, 16060807022, 16063690828, 16065883012,
  16067383669, 16068193580, 16068312740, 16067741097, 16066478551, 16064524954, 16061880108, 16058543765, 16054515759, 16049795738,
  16044383300, 16038277988, 16031479431, 16023987062, 16015800259, 16006918488, 15997341010, 15987067472, 15976097163, 15964429159,
  15952062474, 15938996059, 15925228800, 15910759677, 15895587439, 15879710767, 15863128270, 15845838484, 15827840044, 15809131334,
  15789710658, 15769576241, 15748726487, 15727159590, 15704873253, 15681865510, 15658134206, 15633676916, 15608491435, 15582575110,
  15555925582, 15528539938, 15500415450, 15471549189, 15441938090, 15411578987, 15380468554, 15348603293, 15315979587, 15282593667,
  15248441603, 15213519314, 15177822500, 15141346865, 15104087719, 15066040164, 15027199081, 14987559116, 14947114663, 14905859851,
  14863788521, 14820894212, 14777170132, 14732609223, 14687203928, 14640946274, 14593827832, 14545839674, 14496972320, 14447215681,
  14396558988, 14344990744, 14292498531, 14239068943, 14184687429, 14129338092, 14073003446, 14015664050, 13957298060, 13897880566,
  13837381870, 13776407525, 13714965455, 13653042280, 13590619015, 13527703602, 13464293161, 13400478386, 13336084978, 13271193222,
  13205800107, 13139902579, 13073497544, 13006581863, 12939152355, 12871205793, 12802733003, 12733736571, 12664213130, 12594159262,
  12523571501, 12452446326, 12380773976, 12308557022, 12235791784, 12162474536, 12088601470, 12014162264, 11939159477, 11863589145,
  11787447212, 11710729570, 11633432044, 11555550390, 11477080293, 11398010438, 11318343298, 11238074335, 11157198931, 11075712385,
  10993609916, 10910974430, 10827874305, 10744128202, 10659745734, 10574706622, 10489005366, 10402651753, 10315624695, 10227918398,
  10139621980, 10050634247, 9960949019, 9870560020, 9779460813, 9687644842, 9595105429, 9501852872, 9407863009, 9313128718,
  9217642683, 9121415458, 9024421364, 8926652610, 8828119905, 8728796311, 8628731021, 8527877176, 8426206520, 8323710048,
  8220378483, 8116202328, 8011192693, 7905318666, 7798569967, 7690936054, 7582406048, 7472991259, 7362657674, 7251393437,
  7139186359, 7026058182, 6911979755, 6796885696, 6680816554, 6563745855, 6445636485, 6326514304, 6206319151, 6085086450,
  5962741805, 5839306418, 5714751497, 5589056219, 5462204675, 5334172591, 5204934489, 5074471473, 4942759908, 4809775294,
  4675493907, 4539883437, 4402939846, 4264607804, 4124855482, 3983649322, 3840953590, 3696730091, 3550939045, 3403536898,
  3254478224, 3103713684, 2951201831, 2796870803, 2640658800, 2482498794, 2322317264, 2160033520, 1995559136, 1828795551,
  1659637205, 1487953003, 1313601981, 1136422035, 956223581, 772784097, 585831923, 395035280, 199973703, 0]

private def eVec130 : List Nat :=
[0, 11986840, 23912221, 35775720, 47576918, 59315402, 70990763, 82602599, 94150513, 105634113,
  117053011, 128406826, 139695182, 150917707, 162074037, 173163809, 184186669, 195142265, 206030252, 216850290,
  227602043, 238285181, 248899379, 259444315, 269919675, 280325147, 290660426, 300925212, 311119207, 321242120,
  331293666, 341273562, 351181531, 361017305, 370780624, 380471235, 390088894, 399633367, 409104425, 418501849,
  427825426, 437074952, 446250230, 455351070, 464377289, 473328714, 482205174, 491006511, 499732569, 508383202,
  516958268, 525457635, 533881174, 542228764, 550500292, 558695648, 566814730, 574857443, 582823697, 590713406,
  598526493, 606262885, 613922516, 621505323, 629011250, 636440248, 643792271, 651067279, 658265237, 665386116,
  672429891, 679396541, 686286054, 693098417, 699833626, 706491680, 713072584, 719576345, 726002976, 732352494,
  738624921, 744820283, 750938609, 756979933, 762944294, 768831734, 774642297, 780376035, 786033000, 791613250,
  797116846, 802543851, 807894335, 813168369, 818366028, 823487389, 828532536, 833501552, 838394525, 843211548,
  847952714, 852618121, 857207869, 861722061, 866160804, 870524207, 874812381, 879025441, 883163505, 887226692,
  891215125, 895128928, 898968230, 902733160, 906423851, 910040438, 913583057, 917051848, 920446953, 923768515,
  927016680, 930191596, 933293415, 936322286, 939278365, 942161808, 944972773, 947711419, 950377908, 952972404,
  955495072, 957946079, 960325593, 962633785, 964870826, 967036890, 969132152, 971156789, 973110978, 974994899,
  976808732, 978552661, 980226867, 981831537, 983366857, 984833013, 986230194, 987558591, 988818393, 990009794,
  991132986, 992188164, 993175523, 994095259, 994947570, 995732653, 996450709, 997101937, 997686538, 998204715,
  998656670, 999042606, 999363031, 999618450, 999809361, 999936263, 999999646, 1000000000, 999937809, 999813555,
  999627714, 999380761, 999073166, 998705395, 998277911, 997791173, 997245638, 996641757, 995979979, 995260750,
  994484512, 993651703, 992762758, 991818109, 990818184, 989763410, 988654207, 987490995, 986274188, 985004200,
  983681438, 982306310, 980879218, 979400562, 977870738, 976290139, 974659158, 972978180, 971247591, 969467773,
  967639103, 965761958, 963836711, 961863731, 959843386, 957776040, 955662055, 953501790, 951295600, 949043839,
  946746857, 944405002, 942018620, 939588052, 937113639, 934595718, 932034624, 929430689, 926784242, 924095610,
  921365118, 918593088, 915779839, 912925689, 910030952, 907095940, 904120963, 901106329, 898052342, 894959306,
  891827520, 888657282, 885448890, 882202635, 878918810, 875597703, 872239600, 868844788, 865413547, 861946159,
  858442901, 854904049, 851329878, 847720657, 844076659, 840398149, 836685393, 832938655, 829158196, 825344276,
  821497151, 817617078, 813704310, 809759097, 805781691, 801772338, 797731285, 793658774, 789555049, 785420349,
  781254912, 777058975, 772832773, 768576538, 764290501, 759974892, 755629938, 751255864, 746852896, 742421254,
  737961160, 733472833, 728956489, 724412345, 719840613, 715241507, 710615236, 705962010, 701282037, 696575521,
  691842667, 687083678, 682298754, 677488096, 672651901, 667790365, 662903684, 657992050, 653055657, 648094694,
  643109351, 638124008, 633138665, 628153322, 623167979, 618182636, 613197293, 608211950, 603226607, 598241264,
  593255921, 588270578, 583285235, 578299892, 573314549, 568329206, 563343863, 558358520, 553373177, 548387834,
  543402491, 538417148, 533431805, 528446462, 523461119, 518475776, 513490432, 508505088, 503519744, 498534400,
  493549056, 488563712, 483578368, 478593024, 473607680, 468622336, 463636992, 458651648, 453666304, 448680960,
  443695616, 438710272, 433724928, 428739584, 423754240, 418768896, 413783552, 408798208, 403812864, 398827520,
  393842176, 388856832, 383871488, 378886144, 373900800, 368915456, 363930112, 358944768, 353959424, 348974080,
  343988736, 339003392, 334018048, 329032704, 324047360, 319062016, 314076672, 309091328, 304105984, 299120640,
  294135296, 289149952, 284164608, 279179264, 274193920, 269208576, 264223232, 259237888, 254252544, 249267200,
  244281856, 239296512, 234311168, 229325824, 224340480, 219355136, 214369792, 209384448, 204399104, 199413760,
  194428416, 189443072, 184457728, 179472384, 174487040, 169501696, 164516352, 159531008, 154545664, 149560320,
  144574976, 139589632, 134604288, 129618944, 124633600, 119648256, 114662912, 109677568, 104692224, 99706880,
  94721536, 89736192, 84750848, 79765504, 74780160, 69794816, 64809472, 59824128, 54838784, 49853440,
  44868096, 39882752, 34897408, 29912064, 24926720, 19941376, 14956032, 9970688, 4985344, 0]

private def u130 : List Nat :=
[0, 151749057, 302779757, 453092108, 602686111, 751561766, 899719068, 1047158008, 1193878572, 1339880743,
  1485164498, 1629729810, 1773576645, 1916704964, 2059114723, 2200805871, 2341778350, 2482032095, 2621567033, 2760383085,
  2898480163, 3035858169, 3172516998, 3308456533, 3443676648, 3578177206, 3711958058, 3845019042, 3977359984, 4108980695,
  4239880972, 4370060594, 4499519322, 4628256936, 4756273235, 4883568034, 5010141164, 5135992473, 5261121824, 5385529101,
  5509214199, 5632177027, 5754417509, 5875935583, 5996731200, 6116804325, 6236154936, 6354783023, 6472688587, 6589871643,
  6706332216, 6822070341, 6937086065, 7051379445, 7164950548, 7277799449, 7389926233, 7501330994, 7612013835, 7721974864,
  7831214200, 7939731967, 8047528297, 8154603328, 8260957205, 8366590079, 8471502105, 8575693444, 8679164262, 8781914729,
  8883945019, 8985255311, 9085845786, 9185716633, 9284868055, 9383300254, 9481013436, 9578007806, 9674283570, 9769840934,
  9864680104, 9958801286, 10052204689, 10144890521, 10236858988, 10328110293, 10418644637, 10508462218, 10597563230, 10685947865,
  10773616311, 10860568750, 10946805360, 11032326315, 11117131783, 11201221926, 11284596900, 11367256855, 11449201937, 11530432285,
  11610948031, 11690749297, 11769836196, 11848208832, 11925867301, 12002811687, 12079042065, 12154558498, 12229361037, 12303449722,
  12376824581, 12449485628, 12521432864, 12592666277, 12663185842, 12732991515, 12802083239, 12870460939, 12938124524, 13005073885,
  13071308895, 13136829409, 13201635260, 13265726262, 13329102208, 13391762869, 13453707994, 13514937307, 13575450507, 13635247270,
  13694327243, 13752690046, 13810335272, 13867262482, 13923471209, 13978960952, 14033731177, 14087781315, 14141110760, 14193718868,
  14245604953, 14296768289, 14347208104, 14396923582, 14445913857, 14494178012, 14541715076, 14588524021, 14634603757, 14679953131,
  14724570920, 14768455829, 14811606483, 14854021422, 14895699096, 14936637853, 14976835932, 15016291452, 15055002396, 15092966594,
  15130181702, 15166645165, 15202359107, 15237325695, 15271546977, 15305024839, 15337761215, 15369758000, 15401017773, 15431541752,
  15461331764, 15490389598, 15518717006, 15546315703, 15573187366, 15599333636, 15624756115, 15649456322, 15673435786, 15696695997,
  15719238407, 15741064431, 15762175446, 15782572743, 15802257623, 15821231348, 15839495142, 15857050191, 15873897592, 15890038453,
  15905473844, 15920204794, 15934232293, 15947557292, 15960180701, 15972103391, 15983326138, 15993849732, 16003674922, 16012802415,
  16021232877, 16028966932, 16036005836, 16042351363, 16048003878, 16052963816, 16057231454, 16060807023, 16063690829, 16065883013,
  16067383670, 16068193581, 16068312741, 16067741098, 16066478552, 16064524955, 16061880109, 16058543766, 16054515760, 16049795739,
  16044383301, 16038277989, 16031479432, 16023987063, 16015800260, 16006918489, 15997341011, 15987067473, 15976097164, 15964429160,
  15952062475, 15938996060, 15925228801, 15910759678, 15895587440, 15879710768, 15863128271, 15845838485, 15827840045, 15809131335,
  15789710659, 15769576242, 15748726488, 15727159591, 15704873254, 15681865511, 15658134207, 15633676917, 15608491436, 15582575111,
  15555925583, 15528539939, 15500415451, 15471549190, 15441938091, 15411578988, 15380468555, 15348603294, 15315979588, 15282593668,
  15248441604, 15213519315, 15177822501, 15141346866, 15104087720, 15066040165, 15027199082, 14987559117, 14947114664, 14905859852,
  14863788522, 14820894213, 14777170133, 14732609224, 14687203929, 14640946275, 14593827833, 14545839675, 14496972321, 14447215682,
  14396558989, 14344990745, 14292498532, 14239068944, 14184687430, 14129338093, 14073003447, 14015664051, 13957298061, 13897880567,
  13837381871, 13776407526, 13714965456, 13653042281, 13590619016, 13527703603, 13464293162, 13400478387, 13336084979, 13271193223,
  13205800108, 13139902580, 13073497545, 13006581864, 12939152356, 12871205794, 12802733004, 12733736572, 12664213131, 12594159263,
  12523571502, 12452446327, 12380773977, 12308557023, 12235791785, 12162474537, 12088601471, 12014162265, 11939159478, 11863589146,
  11787447213, 11710729571, 11633432045, 11555550391, 11477080294, 11398010439, 11318343299, 11238074336, 11157198932, 11075712386,
  10993609917, 10910974431, 10827874306, 10744128203, 10659745735, 10574706623, 10489005367, 10402651754, 10315624696, 10227918399,
  10139621981, 10050634248, 9960949020, 9870560021, 9779460814, 9687644843, 9595105430, 9501852873, 9407863010, 9313128719,
  9217642684, 9121415459, 9024421365, 8926652611, 8828119906, 8728796312, 8628731022, 8527877177, 8426206521, 8323710049,
  8220378484, 8116202329, 8011192694, 7905318667, 7798569968, 7690936055, 7582406049, 7472991260, 7362657675, 7251393438,
  7139186360, 7026058183, 6911979756, 6796885697, 6680816555, 6563745856, 6445636486, 6326514305, 6206319152, 6085086451,
  5962741806, 5839306419, 5714751498, 5589056220, 5462204676, 5334172592, 5204934490, 5074471474, 4942759909, 4809775295,
  4675493908, 4539883438, 4402939847, 4264607805, 4124855483, 3983649323, 3840953591, 3696730092, 3550939046, 3403536899,
  3254478225, 3103713685, 2951201832, 2796870804, 2640658801, 2482498795, 2322317265, 2160033521, 1995559137, 1828795552,
  1659637206, 1487953004, 1313601982, 1136422036, 956223582, 772784098, 585831924, 395035281, 199973704, 0]

private def c172_m0 : List Nat :=
[0, 125759054, 250930856, 375515465, 499512936, 622923318, 745746655, 867982984, 989632337, 1110694740,
  1231170213, 1351058769, 1470360415, 1589075151, 1707202971, 1824743864, 1941697810, 2058064781, 2173844741, 2289037647,
  2403643447, 2517662080, 2631093476, 2743937556, 2856194232, 2967863407, 3078944972, 3189438810, 3299344792, 3408662779,
  3517392622, 3625534159, 3733087217, 3840051611, 3946427143, 4052213602, 4157410764, 4262018393, 4366036236, 4469464028,
  4572301487, 4674548318, 4776204209, 4877268832, 4977741842, 5077622876, 5176911553, 5275607474, 5373710220, 5471219353,
  5568134415, 5664454925, 5760180380, 5855310255, 5949844000, 6043781040, 6137120773, 6229862570, 6322005775, 6413549700,
  6504493626, 6594836803, 6684578445, 6773717730, 6862253797, 6950185745, 7037512628, 7124233456, 7210347188, 7295852731,
  7380748936, 7465034590, 7548708413, 7631769052, 7714215070, 7796044937, 7877257017, 7957849545, 8037823889, 8117181398,
  8195923404, 8274051220, 8351566500, 8428471048, 8504766106, 8580452900, 8655532614, 8730006437, 8803875542, 8877141084,
  8949804201, 9021865986, 9093327540, 9164189948, 9234454275, 9304121570, 9373192837, 9441669036, 9509551162, 9576840245,
  9643537190, 9709642857, 9775158197, 9840084116, 9904421528, 9968171469, 10031334760, 10093912177, 10155904505, 10217312568,
  10278137115, 10338378875, 10398038559, 10457116859, 10515614450, 10573532016, 10630870223, 10687629688, 10743811010, 10799414798,
  10854441642, 10908892175, 10962766949, 11016066402, 11068791016, 11120941252, 11172518097, 11223521519, 11273951952, 11323809810,
  11373095487, 11421809358, 11469951776, 11517523073, 11564523562, 11610953500, 11656813158, 11702102784, 11746822607, 11790972833,
  11834553647, 11877565176, 11920007562, 11961880923, 12003185356, 12043920934, 12084087671, 12123685595, 12162714711, 12201175000,
  12239066420, 12276388904, 12313142361, 12349326675, 12384941666, 12419987169, 12454462993, 12488368922, 12521704713, 12554470097,
  12586665289, 12618290899, 12649346481, 12679831646, 12709745890, 12739088679, 12767859540, 12796057880, 12823683075, 12850735023,
  12877213035, 12903116389, 12928444331, 12953196075, 12977370799, 13000967649, 13023985835, 13046424432, 13068282477, 13089558972,
  13110252985, 13130363440, 13149889222, 13168829285, 13187182433, 13204947762, 13222124101, 13238710121, 13254704449, 13270105665,
  13284912303, 13299122971, 13312736103, 13325750083, 13338163244, 13349973864, 13361180297, 13371780710, 13381773211, 13391155847,
  13399926803, 13408084106, 13415625414, 13422548633, 13428851529, 13434531663, 13439586762, 13444014215, 13447811634, 13450976210,
  13453505275, 13455396008, 13456645484, 13457250701, 13457208534, 13456515729, 13455168938, 13453164697, 13450499420, 13447169401,
  13443170770, 13438499654, 13433151881, 13427123118, 13420408862, 13413004428, 13404904935, 13396105300, 13386600214, 13376384135,
  13365451265, 13353795600, 13341410750, 13328290004, 13314426297, 13299812179, 13284439770, 13268300722, 13251386161, 13233686647,
  13215192031, 13195891400, 13175772957, 13154823865, 13133030061, 13110375970, 13086844160, 13062414812, 13037064086, 13011328996,
  12985207836, 12958698875, 12931800373, 12904572169, 12877041509, 12849113972, 12820787755, 12792056769, 12762923439, 12733385906,
  12703442290, 12673090690, 12642324799, 12611147068, 12579555536, 12547548222, 12515123124, 12482273696, 12448993309, 12415289005,
  12381167911, 12346609416, 12311606661, 12276176193, 12240311121, 12204013984, 12167306471, 12130152807, 12092545848, 12054488086,
  12015986948, 11977030229, 11937615499, 11897740290, 11857402124, 11816598481, 11775331916, 11733599879, 11691394617, 11648713474,
  11605559038, 11561928621, 11517830142, 11473250220, 11428169867, 11382597023, 11336528803, 11290055901, 11243004013, 11195453422,
  11147401113, 11098844031, 11049779077, 11000203110, 10950112945, 10899505353, 10848371155, 10796712936, 10744527324, 10691810898,
  10638560188, 10584771670, 10530435578, 10475554482, 10420124696, 10364142491, 10307604054, 10250499060, 10192830064, 10134593097,
  10075784100, 10016398960, 9956433497, 9895883463, 9834744538, 9773005403, 9710668526, 9647729364, 9584183293, 9520025608,
  9455251522, 9389943936, 9324171223, 9257752039, 9190695990, 9122982791, 9054606937, 8985578208, 8915875509, 8845493041,
  8774519914, 8702854929, 8630491898, 8557424538, 8483646404, 8409150933, 8333931440, 8257998214, 8181327085, 8103910923,
  8025742402, 7946832069, 7867154235, 7786701100, 7705483363, 7623474076, 7540722421, 7457181529, 7372823133, 7287638216,
  7201617490, 7114751445, 7027051179, 6938485768, 6849044917, 6758718071, 6667494336, 6575385008, 6482356057, 6388395611,
  6293491464, 6197665341, 6100888074, 6003094260, 5904324428, 5804552085, 5703740094, 5601914292, 5499014495, 5395076102,
  5290024691, 5183881436, 5076617516, 4968212078, 4858649179, 4747904513, 4635952565, 4522774400, 4408346343, 4292643852,
  4175643155, 4057311892, 3937645974, 3816590014, 3694112121, 3570178671, 3444753858, 3317799410, 3189275461, 3059138364,
  2927342591, 2793838691, 2658585091, 2521509787, 2382550823, 2241640991, 2098706565, 1953666619, 1806432452, 1656905177,
  1504978844, 1350521880, 1193392723, 1033428504, 870438613, 704199098, 534436149, 360814406, 182906241, 0]

private def c172_out : List Nat :=
[0, 125758826, 250930402, 375514787, 499512035, 622922196, 745745313, 867981424, 989630561, 1110692749,
  1231168009, 1351056353, 1470357789, 1589072316, 1707199930, 1824740618, 1941694360, 2058061129, 2173840889, 2289033596,
  2403639199, 2517657636, 2631088838, 2743932726, 2856189212, 2967858198, 3078939576, 3189433228, 3299339026, 3408656831,
  3517386493, 3625527851, 3733080732, 3840044951, 3946420309, 4052206596, 4157403588, 4262011047, 4366028723, 4469456349,
  4572293644, 4674540313, 4776196043, 4877260507, 4977733359, 5077614237, 5176902760, 5275598528, 5373701123, 5471210107,
  5568125021, 5664445385, 5760170696, 5855300429, 5949834033, 6043770933, 6137110528, 6229852189, 6321995259, 6413539051,
  6504482846, 6594825894, 6684567408, 6773706567, 6862242510, 6950174335, 7037501097, 7124221805, 7210335419, 7295840846,
  7380736936, 7465022477, 7548696189, 7631756718, 7714202628, 7796032388, 7877244363, 7957836788, 8037811030, 8117168439,
  8195910346, 8274038065, 8351553250, 8428457704, 8504752670, 8580439374, 8655518999, 8729992735, 8803861755, 8877127213,
  8949790247, 9021851950, 9093313425, 9164175755, 9234440006, 9304107226, 9373178420, 9441654547, 9509536602, 9576825616,
  9643522493, 9709628094, 9775143369, 9840069224, 9904406574, 9968156454, 10031319686, 10093897045, 10155889317, 10217297325,
  10278121818, 10338363525, 10398023157, 10457101407, 10515598949, 10573516467, 10630854628, 10687614049, 10743795327, 10799399072,
  10854425875, 10908876369, 10962751105, 11016050521, 11068775099, 11120925300, 11172502112, 11223505502, 11273935904, 11323793732,
  11373079381, 11421793225, 11469935617, 11517506889, 11564507355, 11610937271, 11656796907, 11702086513, 11746806317, 11790956525,
  11834537323, 11877548837, 11919991208, 11961864555, 12003168975, 12043904542, 12084071269, 12123669184, 12162698292, 12201158574,
  12239049988, 12276372467, 12313125920, 12349310232, 12384925222, 12419970725, 12454446550, 12488352480, 12521688274, 12554453662,
  12586648858, 12618274474, 12649330063, 12679815236, 12709729488, 12739072286, 12767843157, 12796041508, 12823666715, 12850718677,
  12877196703, 12903100072, 12928428031, 12953179792, 12977354534, 13000951403, 13023969609, 13046408227, 13068266294, 13089542812,
  13110236848, 13130347327, 13149873135, 13168813225, 13187166400, 13204931757, 13222108124, 13238694174, 13254688532, 13270089780,
  13284896451, 13299107152, 13312720318, 13325734333, 13338147529, 13349958185, 13361164656, 13371765107, 13381757647, 13391140323,
  13399911320, 13408068665, 13415610015, 13422533277, 13428836216, 13434516395, 13439571539, 13443999039, 13447796505, 13450961129,
  13453490242, 13455381024, 13456630550, 13457235818, 13457193703, 13456500950, 13455154212, 13453150025, 13450484802, 13447154838,
  13443156262, 13438485202, 13433137486, 13427108781, 13420394584, 13412990209, 13404890776, 13396091201, 13386586176, 13376370159,
  13365437352, 13353781750, 13341396964, 13328276282, 13314412641, 13299798588, 13284426246, 13268287266, 13251372773, 13233673328,
  13215178781, 13195878220, 13175759847, 13154810826, 13133017093, 13110363075, 13086831338, 13062402064, 13037051412, 13011316396,
  12985195310, 12958686423, 12931787995, 12904559865, 12877029279, 12849101816, 12820775673, 12792044761, 12762911505, 12733374046,
  12703430504, 12673078978, 12642313161, 12611135504, 12579544046, 12547536806, 12515111782, 12482262428, 12448982115, 12415277885,
  12381156865, 12346598444, 12311595763, 12276165369, 12240300371, 12204003308, 12167295870, 12130142280, 12092535395, 12054477707,
  12015976643, 11977019998, 11937605343, 11897730208, 11857392116, 11816588547, 11775322056, 11733590093, 11691384905, 11648703836,
  11605549474, 11561919131, 11517820726, 11473240878, 11428160599, 11382587829, 11336519683, 11290046855, 11242995041, 11195444524,
  11147392289, 11098835281, 11049770401, 11000194508, 10950104417, 10899496899, 10848362776, 10796704631, 10744519093, 10691802741,
  10638552105, 10584763661, 10530427644, 10475546622, 10420116910, 10364134779, 10307596416, 10250491496, 10192822574, 10134585681,
  10075776758, 10016391692, 9956426303, 9895876343, 9834737492, 9772998431, 9710661628, 9647722540, 9584176543, 9520018932,
  9455244920, 9389937409, 9324164770, 9257745660, 9190689685, 9122976560, 9054600780, 8985572125, 8915869501, 8845487108,
  8774514056, 8702849145, 8630486188, 8557418902, 8483640842, 8409145445, 8333926026, 8257992874, 8181321819, 8103905731,
  8025737285, 7946827026, 7867149266, 7786696205, 7705478542, 7623469329, 7540717748, 7457176930, 7372818608, 7287633766,
  7201613114, 7114747143, 7027046951, 6938481614, 6849040837, 6758714065, 6667490404, 6575381150, 6482352273, 6388391901,
  6293487828, 6197661779, 6100884586, 6003090846, 5904321089, 5804548820, 5703736903, 5601911175, 5499011452, 5395073133,
  5290021796, 5183878615, 5076614769, 4968209405, 4858646581, 4747901989, 4635950115, 4522772025, 4408344043, 4292641626,
  4175641003, 4057309815, 3937643972, 3816588086, 3694110267, 3570176891, 3444752152, 3317797778, 3189273904, 3059136882,
  2927341183, 2793837357, 2658583831, 2521508601, 2382549711, 2241639953, 2098705601, 1953665729, 1806431636, 1656904436,
  1504978177, 1350521287, 1193392205, 1033428060, 870438243, 704198802, 534435927, 360814258, 182906167, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 419 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 289 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 79102155 79715350 1000000 tailC_130_1024 289 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 171672703228 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    171672703228 * 613195 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 419, (runPrimalTours 419 130 1024 60 (gsInitList180 419)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 419) (b := 130) (epsP := 1024) (s_sub_b := 289) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 79102155) (bp := 79715350) (p := 613195) (q := 1000000)
    (D := 1000000000) (A := 171672703228) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 419 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 247) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 419 172 44000 6 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 247) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 419 172 44000 20 u130 = c172_out := by
  have ha0 : runPrimalTours 419 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 419 172 44000 20 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 419 172 44000 t u130) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 419 172 44000 14 6 u130).trans
        ((congrArg (runPrimalTours 419 172 44000 6) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 419 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 419 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 125758825 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 419 W14_D_FIN W14_EPS_172 (runCone 419 w14OuterCone c172_out) = 125758825 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 125758825 D24 (424322 * 424322) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 419 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 419 419 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 419 419 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 419, (gsSchedUQ24_180 419 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 419 w14OuterStages = (runPrimalTours 419 172 W14_EPS_172 20 (runPrimalTours 419 130 W14_EPS_PRE 60 (gsInitList180 419))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 419 w14OuterStages = (runPrimalTours 419 172 44000 20 (runPrimalTours 419 130 1024 60 (gsInitList180 419))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 419 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 419) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 419) (le_refl 419)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 419) (le_refl 419)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 125758825 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 419 W14_D_FIN W14_EPS_172
            (runCone 419 w14OuterCone (gsSchedUQ24_180 419 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 419 W14_D_FIN W14_EPS_172 (runCone 419 w14OuterCone c172_out) := hmono_n
      _ = 125758825 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((125758825 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((424322 * 424322 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
