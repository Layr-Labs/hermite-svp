import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 417` Hermite Multiplier (`gamma = 417141 / 10000 = 41.714100`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x24` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `125186135` (`gamma_exact = 41.714031 <= 41.714100`).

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
def W14_GAMMA_NUM : Nat := 417141
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 24 W14_EPS_172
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
[0, 1050769408, 2096487040, 3137152896, 4172766976, 5203329280, 6228839808, 7249298560, 8264705536, 9275060736,
  10280364160, 11280615808, 12275815680, 13265963776, 14251060096, 15231104640, 16206097408, 17176038400, 18140927616, 19100765056,
  20055550720, 21005284608, 21949966720, 22889597056, 23824175616, 24753702400, 25678177408, 26597600640, 27511972096, 28421291776,
  29325559680, 30224775808, 31118940160, 32008052736, 32892113536, 33771122560, 34645079808, 35513985280, 36377838976, 37236640896,
  38090391040, 38939089408, 39782736000, 40621330816, 41454873856, 42283365120, 43106804608, 43925192320, 44738528256, 45546812416,
  46350044800, 47148225408, 47941354240, 48729431296, 49512456576, 50290430080, 51063351808, 51831221760, 52594039936, 53351806336,
  54104520960, 54852183808, 55594794880, 56332354176, 57064861696, 57792317440, 58514721408, 59232073600, 59944374016, 60651622656,
  61353819520, 62050964608, 62743057920, 63430099456, 64112089216, 64789027200, 65460913408, 66127747840, 66789530496, 67446261376,
  68097940480, 68744567808, 69386143360, 70022667136, 70654139136, 71280559360, 71901927808, 72518244480, 73129509376, 73735722496,
  74336883840, 74932993408, 75524051200, 76110057216, 76691011456, 77266913920, 77837764608, 78403563520, 78964310656, 79520006016,
  80070649600, 80616241408, 81156781440, 81692269696, 82222706176, 82748090880, 83268423808, 83783704960, 84293934336, 84799111936,
  85299237760, 85794311808, 86284334080, 86769304576, 87249223296, 87724090240, 88193905408, 88658668800, 89118380416, 89573040256,
  90022648320, 90467204608, 90906709120, 91341161856, 91770562816, 92194912000, 92614209408, 93028455040, 93437648896, 93841790976,
  94240881280, 94634919808, 95023906560, 95407841536, 95786724736, 96160556160, 96529335808, 96893063680, 97251739776, 97605364096,
  97953936640, 98297457408, 98635926400, 98969343616, 99297709056, 99621022720, 99939284608, 100252494720, 100560653056, 100863759616,
  101161814400, 101454817408, 101742768640, 102025668096, 102303515776, 102576311680, 102844055808, 103106748160, 103364388736, 103616977536,
  103864514560, 104106999808, 104344433280, 104576814976, 104804144896, 105026423040, 105243649408, 105455824000, 105662946816, 105865017856,
  106062037120, 106254004608, 106440920320, 106622784256, 106799596416, 106971356800, 107138065408, 107299722240, 107456327296, 107607880576,
  107754382080, 107895831808, 108032229760, 108163575936, 108289870336, 108411112960, 108527303808, 108638442880, 108744530176, 108845565696,
  108941549440, 109032481408, 109118361600, 109199190016, 109274966656, 109345691520, 109411364608, 109471985920, 109527555456, 109578073216,
  109623539200, 109663953408, 109699315840, 109729626496, 109754885376, 109775092480, 109790247808, 109800351360, 109805403136, 109805403136,
  109800351360, 109790247808, 109775092480, 109754885376, 109729626496, 109699315840, 109663953408, 109623539200, 109578073216, 109527555456,
  109471985920, 109411364608, 109345691520, 109274966656, 109199190016, 109118361600, 109032481408, 108941549440, 108845565696, 108744530176,
  108638442880, 108527303808, 108411112960, 108289870336, 108163575936, 108032229760, 107895831808, 107754382080, 107607880576, 107456327296,
  107299722240, 107138065408, 106971356800, 106799596416, 106622784256, 106440920320, 106254004608, 106062037120, 105865017856, 105662946816,
  105455824000, 105243649408, 105026423040, 104804144896, 104576814976, 104344433280, 104106999808, 103864514560, 103616977536, 103364388736,
  103106748160, 102844055808, 102576311680, 102303515776, 102025668096, 101742768640, 101454817408, 101161814400, 100863759616, 100560653056,
  100252494720, 99939284608, 99621022720, 99297709056, 98969343616, 98635926400, 98297457408, 97953936640, 97605364096, 97251739776,
  96893063680, 96529335808, 96160556160, 95786724736, 95407841536, 95023906560, 94634919808, 94240881280, 93841790976, 93437648896,
  93028455040, 92614209408, 92194912000, 91770562816, 91341161856, 90906709120, 90467204608, 90022648320, 89573040256, 89118380416,
  88658668800, 88193905408, 87724090240, 87249223296, 86769304576, 86284334080, 85794311808, 85299237760, 84799111936, 84293934336,
  83783704960, 83268423808, 82748090880, 82222706176, 81692269696, 81156781440, 80616241408, 80070649600, 79520006016, 78964310656,
  78403563520, 77837764608, 77266913920, 76691011456, 76110057216, 75524051200, 74932993408, 74336883840, 73735722496, 73129509376,
  72518244480, 71901927808, 71280559360, 70654139136, 70022667136, 69386143360, 68744567808, 68097940480, 67446261376, 66789530496,
  66127747840, 65460913408, 64789027200, 64112089216, 63430099456, 62743057920, 62050964608, 61353819520, 60651622656, 59944374016,
  59232073600, 58514721408, 57792317440, 57064861696, 56332354176, 55594794880, 54852183808, 54104520960, 53351806336, 52594039936,
  51831221760, 51063351808, 50290430080, 49512456576, 48729431296, 47941354240, 47148225408, 46350044800, 45546812416, 44738528256,
  43925192320, 43106804608, 42283365120, 41454873856, 40621330816, 39782736000, 38939089408, 38090391040, 37236640896, 36377838976,
  35513985280, 34645079808, 33771122560, 32892113536, 32008052736, 31118940160, 30224775808, 29325559680, 28421291776, 27511972096,
  26597600640, 25678177408, 24753702400, 23824175616, 22889597056, 21949966720, 21005284608, 20055550720, 19100765056, 18140927616,
  17176038400, 16206097408, 15231104640, 14251060096, 13265963776, 12275815680, 11280615808, 10280364160, 9275060736, 8264705536,
  7249298560, 6228839808, 5203329280, 4172766976, 3137152896, 2096487040, 1050769408, 0]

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
[0, 151038441, 301358535, 450960281, 599843673, 748008703, 895455358, 1042183620, 1188193466, 1333484868,
  1478057794, 1621912204, 1765048054, 1907465292, 2049163861, 2190143696, 2330404725, 2469946868, 2608770036, 2746874133,
  2884259052, 3020924678, 3156870884, 3292097532, 3426604474, 3560391549, 3693458582, 3825805384, 3957431751, 4088337463,
  4218522282, 4347985987, 4476728376, 4604749265, 4732048485, 4858625884, 4984481325, 5109614693, 5234025881, 5357714799,
  5480681371, 5602925535, 5724447242, 5845246457, 5965323158, 6084677335, 6203308990, 6321218136, 6438404799, 6554869015,
  6670610830, 6785630301, 6899927494, 7013502486, 7126355361, 7238486213, 7349895144, 7460582264, 7570547690, 7679791548,
  7788313969, 7896115091, 8003195059, 8109554023, 8215192140, 8320109570, 8424306479, 8527783037, 8630539418, 8732575800,
  8833892365, 8934489303, 9034366815, 9133525105, 9231964377, 9329684837, 9426686691, 9522970146, 9618535407, 9713382679,
  9807512172, 9900924094, 9993618651, 10085596046, 10176856481, 10267400153, 10357227256, 10446337982, 10534732518, 10622411047,
  10709373748, 10795620793, 10881152351, 10965968584, 11050069649, 11133455695, 11216126868, 11298083307, 11379325143, 11459852499,
  11539665488, 11618764215, 11697148774, 11774819251, 11851775720, 11928018243, 12003546872, 12078361648, 12152462598, 12225849736,
  12298523063, 12370482567, 12441728222, 12512259985, 12582077799, 12651181590, 12719571266, 12787246718, 12854207819, 12920454423,
  12985986364, 13050803457, 13114905494, 13178292246, 13240963461, 13302918864, 13364158155, 13424681008, 13484487071, 13543575965,
  13601947281, 13659600582, 13716535399, 13772751232, 13828247548, 13883023777, 13937079313, 13990413511, 14043025687, 14094915113,
  14146081019, 14196522587, 14246238952, 14295229197, 14343492352, 14391027387, 14437833214, 14483908679, 14529252559, 14573863558,
  14617740302, 14660881332, 14703285096, 14744949944, 14785874114, 14826055724, 14865492758, 14904183047, 14942124246, 14979313800,
  15015753832, 15051446510, 15086393883, 15120597836, 15154060302, 15186783177, 15218769040, 15250019110, 15280535212, 15310319137,
  15339372636, 15367697424, 15395295178, 15422167538, 15448316107, 15473742405, 15498447960, 15522434261, 15545702762, 15568254877,
  15590091983, 15611215370, 15631626340, 15651326155, 15670316040, 15688597180, 15706170672, 15723037624, 15739199105, 15754656145,
  15769409734, 15783460823, 15796810323, 15809459103, 15821407941, 15832657626, 15843208906, 15853062490, 15862219042, 15870679187,
  15878444182, 15885515800, 15891894405, 15897580433, 15902574161, 15906875821, 15910485718, 15913403993, 15915630741, 15917166742,
  15918011992, 15918166439, 15917629983, 15916402476, 15914483720, 15911873467, 15908571551, 15904577621, 15899891274, 15894512053,
  15888439586, 15881673307, 15874212595, 15866056914, 15857205527, 15847658080, 15837413861, 15826471947, 15814831353, 15802491029,
  15789449861, 15775706828, 15761260681, 15746110099, 15730253692, 15713689997, 15696417648, 15678435029, 15659740444, 15640332117,
  15620208454, 15599367647, 15577807400, 15555525747, 15532520533, 15508789334, 15484329944, 15459139710, 15433216273, 15406556720,
  15379158323, 15351018153, 15322133144, 15292500132, 15262115789, 15230976618, 15199079003, 15166419174, 15132993201, 15098797002,
  15063826279, 15028076734, 14991543679, 14954222214, 14916107222, 14877193348, 14837474985, 14796946264, 14755601025, 14713432806,
  14670434816, 14626599997, 14581920793, 14536389229, 14489996878, 14442734811, 14394593547, 14345562998, 14295632396, 14244790243,
  14193024121, 14140320623, 14086665199, 14032041953, 13976433398, 13919820093, 13862180194, 13803488790, 13743716184, 13683467930,
  13622751950, 13561554865, 13499857691, 13437668369, 13374984018, 13311895334, 13248228016, 13184062351, 13119395326, 13054223889,
  12988544944, 12922355354, 12855651936, 12788431465, 12720684765, 12652414424, 12583617074, 12514289297, 12444427626, 12374028542,
  12303082282, 12231591419, 12159552272, 12086961115, 12013814140, 11940101024, 11865824328, 11790980086, 11715564244, 11639572693,
  11563001258, 11485845695, 11408101688, 11329757924, 11250816875, 11171274003, 11091124689, 11010364233, 10928987854, 10847078458,
  10764704423, 10681684411, 10598028034, 10513715013, 10428739848, 10343112325, 10256811357, 10169831151, 10082260823, 9993999181,
  9905040044, 9815377136, 9725004019, 9633914138, 9542100816, 9449574350, 9356310577, 9262302376, 9167542431, 9072041297,
  8975773293, 8878730630, 8780924016, 8682326513, 8582987314, 8482859560, 8381914995, 8280144614, 8177539139, 8074089074,
  7969805529, 7864657593, 7758634984, 7651727162, 7543923246, 7435234548, 7325627054, 7215088907, 7103607919, 6991205832,
  6877853496, 6763485528, 6648142476, 6531797868, 6414414589, 6296018498, 6176549435, 6056042824, 5934424270, 5811714974,
  5687886144, 5562916957, 5436791503, 5309485509, 5180973498, 5051236573, 4920251099, 4787992576, 4654437280, 4519552900,
  4383335400, 4245729449, 4106703218, 3966223149, 3824253508, 3680756100, 3535691145, 3389015088, 3240682504, 3090644054,
  2938858292, 2785253354, 2629767442, 2472333527, 2312878087, 2151320433, 1987572140, 1821534646, 1653102391, 1482144280,
  1308519348, 1132065493, 952593129, 769879735, 583653651, 393583099, 199247612, 0]

private def eVec130 : List Nat :=
[0, 12070407, 24078306, 36023267, 47904865, 59722683, 71476307, 83165329, 94789346, 106347962,
  117840786, 129267430, 140627514, 151920662, 163146504, 174304674, 185394813, 196416565, 207369581, 218253517,
  229068033, 239812795, 250487474, 261091745, 271625290, 282087794, 292478948, 302798447, 313045993, 323221291,
  333324051, 343353992, 353310842, 363194337, 373004221, 382740249, 392402180, 401989783, 411502836, 420941124,
  430304438, 439592580, 448805357, 457942583, 467004081, 475989682, 484899221, 493732542, 502489496, 511169940,
  519773738, 528300762, 536750887, 545123999, 553419987, 561638747, 569780182, 577844200, 585830716, 593739649,
  601570928, 609324482, 617000250, 624598175, 632118206, 639560296, 646924405, 654210498, 661418544, 668548517,
  675600398, 682574172, 689469828, 696287360, 703026767, 709688054, 716271228, 722776303, 729203295, 735552226,
  741823122, 748016012, 754130932, 760167920, 766127017, 772008270, 777811730, 783537450, 789185488, 794755905,
  800248768, 805664144, 811002106, 816262729, 821446093, 826552281, 831581377, 836533472, 841408657, 846207028,
  850928684, 855573725, 860142257, 864634386, 869050224, 873389883, 877653478, 881841130, 885952958, 889989088,
  893949645, 897834758, 901644559, 905379183, 909038764, 912623443, 916133360, 919568658, 922929482, 926215982,
  929428305, 932566605, 935631035, 938621751, 941538911, 944382675, 947153204, 949850663, 952475217, 955027032,
  957506279, 959913127, 962247749, 964510318, 966701011, 968820005, 970867478, 972843610, 974748583, 976582580,
  978345785, 980038384, 981660565, 983212515, 984694425, 986106485, 987448887, 988721825, 989925493, 991060087,
  992125803, 993122840, 994051395, 994911669, 995703862, 996428177, 997084815, 997673980, 998195877, 998650711,
  999038997, 999361248, 999617972, 999809672, 999936850, 1000000000, 999999616, 999936186, 999810196, 999622127,
  999372455, 999061656, 998690198, 998258550, 997767173, 997216528, 996607070, 995939251, 995213521, 994430325,
  993590105, 992693299, 991740344, 990731670, 989667707, 988548880, 987375610, 986148317, 984867417, 983533320,
  982146438, 980707175, 979215935, 977673117, 976079119, 974434334, 972739152, 970993962, 969199148, 967355091,
  965462171, 963520763, 961531241, 959493974, 957409329, 955277672, 953099364, 950874763, 948604226, 946288107,
  943926755, 941520518, 939069743, 936574771, 934035943, 931453596, 928828064, 926159680, 923448774, 920695672,
  917900699, 915064178, 912186427, 909267765, 906308505, 903308960, 900269440, 897190252, 894071702, 890914092,
  887717723, 884482893, 881209897, 877899030, 874550583, 871164844, 867742101, 864282638, 860786738, 857254680,
  853686744, 850083205, 846444337, 842770412, 839061699, 835318466, 831540979, 827729500, 823884293, 820005615,
  816093724, 812148877, 808171326, 804161323, 800119117, 796044957, 791939088, 787801754, 783633197, 779433658,
  775203374, 770942582, 766651517, 762330411, 757979497, 753599002, 749189155, 744750181, 740282304, 735785748,
  731260731, 726707474, 722126194, 717517105, 712880422, 708216358, 703525123, 698806925, 694061973, 689290471,
  684492625, 679668637, 674818709, 669943038, 665041824, 660115264, 655163551, 650186880, 645185443, 640184006,
  635182569, 630181132, 625179695, 620178258, 615176821, 610175384, 605173947, 600172510, 595171073, 590169636,
  585168199, 580166762, 575165325, 570163888, 565162451, 560161014, 555159577, 550158140, 545156703, 540155266,
  535153829, 530152392, 525150955, 520149518, 515148081, 510146644, 505145207, 500143770, 495142333, 490140896,
  485139459, 480138022, 475136585, 470135148, 465133711, 460132274, 455130837, 450129400, 445127963, 440126526,
  435125089, 430123652, 425122215, 420120778, 415119341, 410117904, 405116467, 400115030, 395113593, 390112156,
  385110719, 380109282, 375107845, 370106408, 365104971, 360103534, 355102097, 350100660, 345099222, 340097784,
  335096346, 330094908, 325093470, 320092032, 315090594, 310089156, 305087718, 300086280, 295084842, 290083404,
  285081966, 280080528, 275079090, 270077652, 265076214, 260074776, 255073338, 250071900, 245070462, 240069024,
  235067586, 230066148, 225064710, 220063272, 215061834, 210060396, 205058958, 200057520, 195056082, 190054644,
  185053206, 180051768, 175050330, 170048892, 165047454, 160046016, 155044578, 150043140, 145041702, 140040264,
  135038826, 130037388, 125035950, 120034512, 115033074, 110031636, 105030198, 100028760, 95027322, 90025884,
  85024446, 80023008, 75021570, 70020132, 65018694, 60017256, 55015818, 50014380, 45012942, 40011504,
  35010066, 30008628, 25007190, 20005752, 15004314, 10002876, 5001438, 0]

private def u130 : List Nat :=
[0, 151038442, 301358536, 450960282, 599843674, 748008704, 895455359, 1042183621, 1188193467, 1333484869,
  1478057795, 1621912205, 1765048055, 1907465293, 2049163862, 2190143697, 2330404726, 2469946869, 2608770037, 2746874134,
  2884259053, 3020924679, 3156870885, 3292097533, 3426604475, 3560391550, 3693458583, 3825805385, 3957431752, 4088337464,
  4218522283, 4347985988, 4476728377, 4604749266, 4732048486, 4858625885, 4984481326, 5109614694, 5234025882, 5357714800,
  5480681372, 5602925536, 5724447243, 5845246458, 5965323159, 6084677336, 6203308991, 6321218137, 6438404800, 6554869016,
  6670610831, 6785630302, 6899927495, 7013502487, 7126355362, 7238486214, 7349895145, 7460582265, 7570547691, 7679791549,
  7788313970, 7896115092, 8003195060, 8109554024, 8215192141, 8320109571, 8424306480, 8527783038, 8630539419, 8732575801,
  8833892366, 8934489304, 9034366816, 9133525106, 9231964378, 9329684838, 9426686692, 9522970147, 9618535408, 9713382680,
  9807512173, 9900924095, 9993618652, 10085596047, 10176856482, 10267400154, 10357227257, 10446337983, 10534732519, 10622411048,
  10709373749, 10795620794, 10881152352, 10965968585, 11050069650, 11133455696, 11216126869, 11298083308, 11379325144, 11459852500,
  11539665489, 11618764216, 11697148775, 11774819252, 11851775721, 11928018244, 12003546873, 12078361649, 12152462599, 12225849737,
  12298523064, 12370482568, 12441728223, 12512259986, 12582077800, 12651181591, 12719571267, 12787246719, 12854207820, 12920454424,
  12985986365, 13050803458, 13114905495, 13178292247, 13240963462, 13302918865, 13364158156, 13424681009, 13484487072, 13543575966,
  13601947282, 13659600583, 13716535400, 13772751233, 13828247549, 13883023778, 13937079314, 13990413512, 14043025688, 14094915114,
  14146081020, 14196522588, 14246238953, 14295229198, 14343492353, 14391027388, 14437833215, 14483908680, 14529252560, 14573863559,
  14617740303, 14660881333, 14703285097, 14744949945, 14785874115, 14826055725, 14865492759, 14904183048, 14942124247, 14979313801,
  15015753833, 15051446511, 15086393884, 15120597837, 15154060303, 15186783178, 15218769041, 15250019111, 15280535213, 15310319138,
  15339372637, 15367697425, 15395295179, 15422167539, 15448316108, 15473742406, 15498447961, 15522434262, 15545702763, 15568254878,
  15590091984, 15611215371, 15631626341, 15651326156, 15670316041, 15688597181, 15706170673, 15723037625, 15739199106, 15754656146,
  15769409735, 15783460824, 15796810324, 15809459104, 15821407942, 15832657627, 15843208907, 15853062491, 15862219043, 15870679188,
  15878444183, 15885515801, 15891894406, 15897580434, 15902574162, 15906875822, 15910485719, 15913403994, 15915630742, 15917166743,
  15918011993, 15918166440, 15917629984, 15916402477, 15914483721, 15911873468, 15908571552, 15904577622, 15899891275, 15894512054,
  15888439587, 15881673308, 15874212596, 15866056915, 15857205528, 15847658081, 15837413862, 15826471948, 15814831354, 15802491030,
  15789449862, 15775706829, 15761260682, 15746110100, 15730253693, 15713689998, 15696417649, 15678435030, 15659740445, 15640332118,
  15620208455, 15599367648, 15577807401, 15555525748, 15532520534, 15508789335, 15484329945, 15459139711, 15433216274, 15406556721,
  15379158324, 15351018154, 15322133145, 15292500133, 15262115790, 15230976619, 15199079004, 15166419175, 15132993202, 15098797003,
  15063826280, 15028076735, 14991543680, 14954222215, 14916107223, 14877193349, 14837474986, 14796946265, 14755601026, 14713432807,
  14670434817, 14626599998, 14581920794, 14536389230, 14489996879, 14442734812, 14394593548, 14345562999, 14295632397, 14244790244,
  14193024122, 14140320624, 14086665200, 14032041954, 13976433399, 13919820094, 13862180195, 13803488791, 13743716185, 13683467931,
  13622751951, 13561554866, 13499857692, 13437668370, 13374984019, 13311895335, 13248228017, 13184062352, 13119395327, 13054223890,
  12988544945, 12922355355, 12855651937, 12788431466, 12720684766, 12652414425, 12583617075, 12514289298, 12444427627, 12374028543,
  12303082283, 12231591420, 12159552273, 12086961116, 12013814141, 11940101025, 11865824329, 11790980087, 11715564245, 11639572694,
  11563001259, 11485845696, 11408101689, 11329757925, 11250816876, 11171274004, 11091124690, 11010364234, 10928987855, 10847078459,
  10764704424, 10681684412, 10598028035, 10513715014, 10428739849, 10343112326, 10256811358, 10169831152, 10082260824, 9993999182,
  9905040045, 9815377137, 9725004020, 9633914139, 9542100817, 9449574351, 9356310578, 9262302377, 9167542432, 9072041298,
  8975773294, 8878730631, 8780924017, 8682326514, 8582987315, 8482859561, 8381914996, 8280144615, 8177539140, 8074089075,
  7969805530, 7864657594, 7758634985, 7651727163, 7543923247, 7435234549, 7325627055, 7215088908, 7103607920, 6991205833,
  6877853497, 6763485529, 6648142477, 6531797869, 6414414590, 6296018499, 6176549436, 6056042825, 5934424271, 5811714975,
  5687886145, 5562916958, 5436791504, 5309485510, 5180973499, 5051236574, 4920251100, 4787992577, 4654437281, 4519552901,
  4383335401, 4245729450, 4106703219, 3966223150, 3824253509, 3680756101, 3535691146, 3389015089, 3240682505, 3090644055,
  2938858293, 2785253355, 2629767443, 2472333528, 2312878088, 2151320434, 1987572141, 1821534647, 1653102392, 1482144281,
  1308519349, 1132065494, 952593130, 769879736, 583653652, 393583100, 199247613, 0]

private def c172_m0 : List Nat :=
[0, 125186337, 249785536, 373797647, 497222712, 620060770, 742311852, 863975984, 985053186, 1105543471,
  1225446847, 1344763313, 1463492863, 1581635486, 1699191162, 1816159864, 1932541555, 2048336192, 2163543723, 2278164087,
  2392197215, 2505643027, 2618501435, 2730772342, 2842455640, 2953551210, 3064058924, 3173978644, 3283310220, 3392053491,
  3500208283, 3607774411, 3714751677, 3821139870, 3926938767, 4032148130, 4136767708, 4240797234, 4344236428, 4447084994,
  4549342620, 4651008978, 4752083723, 4852566492, 4952456905, 5051754562, 5150459045, 5248569915, 5346086713, 5443008960,
  5539336152, 5635067764, 5730203246, 5824742023, 5918683494, 6012027029, 6104771972, 6196917635, 6288463300, 6379408216,
  6469751597, 6559492621, 6648630427, 6737164114, 6825092737, 6912415304, 6999130776, 7085238059, 7170736004, 7255623398,
  7339898962, 7423561341, 7506609100, 7589040708, 7670854529, 7752048799, 7832624885, 7912584136, 7991927884, 8070657442,
  8148774465, 8226280755, 8303177556, 8379466093, 8455147550, 8530223116, 8604693965, 8678561251, 8751826111, 8824489639,
  8896552937, 8968017089, 9038883161, 9109152201, 9178825213, 9247903157, 9316387027, 9384277855, 9451576545, 9518283958,
  9584401044, 9649928708, 9714867866, 9779219553, 9842984591, 9906163755, 9968757830, 10030767640, 10092193933, 10153037439,
  10213298870, 10272978917, 10332078255, 10390597568, 10448537523, 10505898736, 10562681806, 10618887342, 10674515934, 10729568216,
  10784044739, 10837945941, 10891272303, 10944024288, 10996202882, 11047808053, 11098840235, 11149299842, 11199187269, 11248502889,
  11297247056, 11345420103, 11393022342, 11440054030, 11486515438, 11532406815, 11577728389, 11622480366, 11666662931, 11710276211,
  11753320348, 11795795460, 11837701644, 11879038973, 11919807461, 11960007136, 11999638003, 12038700044, 12077193215, 12115117451,
  12152472660, 12189258727, 12225475471, 12261122727, 12296200304, 12330707986, 12364645530, 12398012667, 12430809612, 12463036976,
  12494694311, 12525781229, 12556297226, 12586241768, 12615614383, 12644414476, 12672641425, 12700295127, 12727374893, 12753880001,
  12779809698, 12805163196, 12829939675, 12854138280, 12877758221, 12900798573, 12923258373, 12945136623, 12966432391, 12987144601,
  13007272138, 13026813957, 13045768860, 13064135944, 13081914038, 13099101813, 13115697896, 13131700868, 13147109263, 13161921687,
  13176136575, 13189752311, 13202767228, 13215179604, 13226987794, 13238189964, 13248784221, 13258768614, 13268141327, 13276900387,
  13285043452, 13292568428, 13299473081, 13305754972, 13311411828, 13316441039, 13320840216, 13324606550, 13327737373, 13330229864,
  13332081098, 13333288073, 13333847665, 13333756618, 13333011586, 13331609104, 13329545585, 13326817325, 13323420452, 13319351094,
  13314605080, 13309178076, 13303065579, 13296262904, 13288765170, 13280567294, 13271663967, 13262049647, 13251718537, 13240664631,
  13228881541, 13216362554, 13203100607, 13189088248, 13174317599, 13158780311, 13142467510, 13125369756, 13107476900, 13088778029,
  13069261346, 13048914014, 13027721970, 13005669640, 12982739590, 12958912003, 12934163038, 12909029708, 12883510309, 12857603109,
  12831306368, 12804679925, 12777751025, 12750425248, 12722700791, 12694571565, 12666039996, 12637104224, 12607762368, 12578012529,
  12547848398, 12517272427, 12486282656, 12454877102, 12423053764, 12390806097, 12358127470, 12325024927, 12291505594, 12257548859,
  12223147864, 12188319157, 12153055845, 12117360468, 12081254716, 12044702813, 12007697615, 11970241614, 11932342237, 11893987279,
  11855174310, 11815900861, 11776164456, 11735962574, 11695297769, 11654167493, 11612563992, 11570484610, 11527931935, 11484903278,
  11441406560, 11397428398, 11352949806, 11307978722, 11262512263, 11216641121, 11170190993, 11123242162, 11075791614, 11027836292,
  10979373099, 10930398893, 10880910489, 10830904658, 10780372221, 10729315762, 10677731910, 10625617245, 10572968295, 10519781537,
  10466047206, 10411767870, 10356939844, 10301559399, 10245622723, 10189119489, 10132052253, 10074417046, 10016209809, 9957426429,
  9898062726, 9838114453, 9777577289, 9716439914, 9654704797, 9592367395, 9529423085, 9465867160, 9401694835, 9336989010,
  9271818058, 9206000634, 9139546345, 9072434907, 9004660813, 8936233844, 8867132906, 8797352199, 8726980833, 8655917609,
  8584156339, 8511690740, 8438514367, 8364620657, 8290002924, 8214671459, 8138602090, 8061787688, 7984220928, 7905912356,
  7826836282, 7746984908, 7666368931, 7584961404, 7502811510, 7419872378, 7336115743, 7251532587, 7166113621, 7079849337,
  6992750832, 6904787181, 6815948090, 6726223005, 6635601030, 6544093462, 6451666271, 6358307585, 6264005199, 6168780837,
  6072605330, 5975413277, 5877245206, 5778074623, 5677864393, 5576640352, 5474342315, 5371005682, 5266556031, 5161014536,
  5054352376, 4946548698, 4837587560, 4727444654, 4616094467, 4503518063, 4389691767, 4274591036, 4158192100, 4040462598,
  3921398441, 3800944241, 3679068108, 3555736418, 3430913365, 3304560677, 3176638489, 3047103153, 2915909141, 2783007001,
  2648355161, 2511881618, 2373524414, 2233216343, 2090883677, 1946445492, 1799813085, 1650887571, 1499562998, 1345707795,
  1189180399, 1029817940, 867429810, 701792055, 532630867, 359610885, 182304481, 0]

private def c172_out : List Nat :=
[0, 125186136, 249785135, 373797046, 497221914, 620059775, 742310662, 863974601, 985051611, 1105541706,
  1225444892, 1344761170, 1463490534, 1581632972, 1699188465, 1816156985, 1932538496, 2048332954, 2163540307, 2278160495,
  2392193448, 2505639087, 2618497323, 2730768059, 2842451188, 2953546591, 3064054139, 3173973694, 3283305107, 3392048216,
  3500202848, 3607768817, 3714745925, 3821133962, 3926932704, 4032141914, 4136761340, 4240790716, 4344229762, 4447078181,
  4549335662, 4651001876, 4752076479, 4852559107, 4952449380, 5051746899, 5150451245, 5248561980, 5346078645, 5443000760,
  5539327822, 5635059305, 5730194660, 5824733311, 5918674657, 6012018069, 6104762890, 6196908433, 6288453979, 6379398778,
  6469742043, 6559482953, 6648620646, 6737154222, 6825082735, 6912405194, 6999120559, 7085227737, 7170725578, 7255612870,
  7339888333, 7423550613, 7506598274, 7589029785, 7670843511, 7752037687, 7832613680, 7912572840, 7991916498, 8070645968,
  8148762904, 8226269109, 8303165826, 8379454281, 8455135657, 8530211144, 8604681915, 8678549124, 8751813909, 8824477364,
  8896540590, 8968004671, 9038870673, 9109139644, 9178812589, 9247890467, 9316374273, 9384265038, 9451563667, 9518271019,
  9584388046, 9649915652, 9714854753, 9779206384, 9842971367, 9906150477, 9968744500, 10030754259, 10092180503, 10153023961,
  10213285345, 10272965346, 10332064639, 10390583909, 10448523821, 10505884993, 10562668023, 10618873520, 10674502074, 10729554319,
  10784030806, 10837931973, 10891258302, 10944010255, 10996188818, 11047793959, 11098826112, 11149285692, 11199173092, 11248488687,
  11297232830, 11345405854, 11393008071, 11440039738, 11486501126, 11532392484, 11577714039, 11622465999, 11666648548, 11710261813,
  11753305936, 11795781035, 11837687207, 11879024525, 11919793003, 11959992669, 11999623528, 12038685562, 12077178727, 12115102957,
  12152458162, 12189244225, 12225460966, 12261108220, 12296185796, 12330693478, 12364631023, 12397998162, 12430795110, 12463022478,
  12494679818, 12525766742, 12556282746, 12586227296, 12615599919, 12644400022, 12672626981, 12700280694, 12727360472, 12753865593,
  12779795303, 12805148815, 12829925309, 12854123930, 12877743888, 12900784257, 12923244076, 12945122345, 12966418133, 12987130364,
  13007257923, 13026799765, 13045754692, 13064121801, 13081899920, 13099087721, 13115683831, 13131686831, 13147095254, 13161907707,
  13176122624, 13189738391, 13202753339, 13215165747, 13226973970, 13238176173, 13248770464, 13258754891, 13268127640, 13276886737,
  13285029839, 13292554853, 13299459544, 13305741474, 13311398370, 13316427621, 13320826839, 13324593215, 13327724080, 13330216614,
  13332067891, 13333274911, 13333834548, 13333743547, 13332998561, 13331596126, 13329532655, 13326804443, 13323407619, 13319338311,
  13314592347, 13309165394, 13303052949, 13296250326, 13288752645, 13280554822, 13271651549, 13262037284, 13251706229, 13240652379,
  13228869345, 13216350415, 13203088526, 13189076225, 13174305635, 13158768407, 13142455666, 13125357973, 13107465178, 13088766368,
  13069249747, 13048902478, 13027710497, 13005658231, 12982728246, 12958900724, 12934151824, 12909018560, 12883499226, 12857592091,
  12831295415, 12804669037, 12777740203, 12750414492, 12722690101, 12694560941, 12666029437, 12637093730, 12607751940, 12578002166,
  12547838101, 12517262196, 12486272490, 12454867002, 12423043730, 12390796128, 12358117567, 12325015089, 12291495821, 12257539152,
  12223138223, 12188309581, 12153046335, 12117351024, 12081245337, 12044693499, 12007688366, 11970232430, 11932333118, 11893978225,
  11855165321, 11815891938, 11776155598, 11735953781, 11695289042, 11654158831, 11612555395, 11570476078, 11527923468, 11484894877,
  11441398224, 11397420128, 11352941601, 11307970583, 11262504189, 11216633113, 11170183051, 11123234286, 11075783803, 11027828547,
  10979365419, 10930391278, 10880902939, 10830897173, 10780364802, 10729308409, 10677724623, 10625610023, 10572961139, 10519774447,
  10466040182, 10411760912, 10356932952, 10301552573, 10245615962, 10189112794, 10132045624, 10074410483, 10016203312, 9957419998,
  9898056361, 9838108153, 9777571054, 9716433745, 9654698694, 9592361358, 9529417113, 9465861254, 9401688994, 9336983235,
  9271812348, 9205994990, 9139540767, 9072429394, 9004655366, 8936228463, 8867127591, 8797346949, 8726975649, 8655912490,
  8584151285, 8511685751, 8438509443, 8364615798, 8289998131, 8214666731, 8138597428, 8061783092, 7984216398, 7905907891,
  7826831883, 7746980574, 7666364663, 7584957202, 7502807373, 7419868307, 7336111737, 7251528647, 7166109747, 7079845528,
  6992747088, 6904783503, 6815944478, 6726219458, 6635597549, 6544090047, 6451662922, 6358304302, 6264001981, 6168777684,
  6072602243, 5975410255, 5877242250, 5778071733, 5677861568, 5576637592, 5474339621, 5371003054, 5266553469, 5161012040,
  5054349946, 4946546334, 4837585262, 4727442422, 4616092300, 4503515962, 4389689732, 4274589067, 4158190196, 4040460760,
  3921396668, 3800942534, 3679066467, 3555734843, 3430911856, 3304559234, 3176637112, 3047101842, 2915907895, 2783005821,
  2648354047, 2511880569, 2373523431, 2233215425, 2090882825, 1946444705, 1799812364, 1650886916, 1499562409, 1345707271,
  1189179941, 1029817548, 867429483, 701791794, 532630671, 359610754, 182304415, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 417 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 287 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 78719799 79330030 1000000 tailC_130_1024 287 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 170255393749 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    170255393749 * 610231 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 417, (runPrimalTours 417 130 1024 60 (gsInitList180 417)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 417) (b := 130) (epsP := 1024) (s_sub_b := 287) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 78719799) (bp := 79330030) (p := 610231) (q := 1000000)
    (D := 1000000000) (A := 170255393749) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 417 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 245) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 417 172 44000 10 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 245) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 417 172 44000 24 u130 = c172_out := by
  have ha0 : runPrimalTours 417 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 417 172 44000 24 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 417 172 44000 t u130) (show (24 : Nat) = 14 + 10 from rfl)).trans
      ((runPrimalTours_add 417 172 44000 14 10 u130).trans
        ((congrArg (runPrimalTours 417 172 44000 10) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 417 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 417 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 125186135 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 417 W14_D_FIN W14_EPS_172 (runCone 417 w14OuterCone c172_out) = 125186135 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 125186135 D24 (417141 * 417141) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 417 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 417 417 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 417 417 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 417, (gsSchedUQ24_180 417 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 417 w14OuterStages = (runPrimalTours 417 172 W14_EPS_172 24 (runPrimalTours 417 130 W14_EPS_PRE 60 (gsInitList180 417))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 417 w14OuterStages = (runPrimalTours 417 172 44000 24 (runPrimalTours 417 130 1024 60 (gsInitList180 417))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 24 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 417 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 417) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 417) (le_refl 417)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 417) (le_refl 417)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 125186135 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 417 W14_D_FIN W14_EPS_172
            (runCone 417 w14OuterCone (gsSchedUQ24_180 417 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 417 W14_D_FIN W14_EPS_172 (runCone 417 w14OuterCone c172_out) := hmono_n
      _ = 125186135 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((125186135 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((417141 * 417141 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
