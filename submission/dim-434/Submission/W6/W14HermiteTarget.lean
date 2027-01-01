import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 434` Hermite Multiplier (`gamma = 482480 / 10000 = 48.248000`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x23` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `130068608` (`gamma_exact = 48.247624 <= 48.248000`).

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
def W14_GAMMA_NUM : Nat := 482480
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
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
[0, 1093709504, 2182367232, 3265973184, 4344527360, 5418029760, 6486480384, 7549879232, 8608226304, 9661521600,
  10709765120, 11752956864, 12791096832, 13824185024, 14852221440, 15875206080, 16893138944, 17906020032, 18913849344, 19916626880,
  20914352640, 21907026624, 22894648832, 23877219264, 24854737920, 25827204800, 26794619904, 27756983232, 28714294784, 29666554560,
  30613762560, 31555918784, 32493023232, 33425075904, 34352076800, 35274025920, 36190923264, 37102768832, 38009562624, 38911304640,
  39807994880, 40699633344, 41586220032, 42467754944, 43344238080, 44215669440, 45082049024, 45943376832, 46799652864, 47650877120,
  48497049600, 49338170304, 50174239232, 51005256384, 51831221760, 52652135360, 53467997184, 54278807232, 55084565504, 55885272000,
  56680926720, 57471529664, 58257080832, 59037580224, 59813027840, 60583423680, 61348767744, 62109060032, 62864300544, 63614489280,
  64359626240, 65099711424, 65834744832, 66564726464, 67289656320, 68009534400, 68724360704, 69434135232, 70138857984, 70838528960,
  71533148160, 72222715584, 72907231232, 73586695104, 74261107200, 74930467520, 75594776064, 76254032832, 76908237824, 77557391040,
  78201492480, 78840542144, 79474540032, 80103486144, 80727380480, 81346223040, 81960013824, 82568752832, 83172440064, 83771075520,
  84364659200, 84953191104, 85536671232, 86115099584, 86688476160, 87256800960, 87820073984, 88378295232, 88931464704, 89479582400,
  90022648320, 90560662464, 91093624832, 91621535424, 92144394240, 92662201280, 93174956544, 93682660032, 94185311744, 94682911680,
  95175459840, 95662956224, 96145400832, 96622793664, 97095134720, 97562424000, 98024661504, 98481847232, 98933981184, 99381063360,
  99823093760, 100260072384, 100691999232, 101118874304, 101540697600, 101957469120, 102369188864, 102775856832, 103177473024, 103574037440,
  103965550080, 104352010944, 104733420032, 105109777344, 105481082880, 105847336640, 106208538624, 106564688832, 106915787264, 107261833920,
  107602828800, 107938771904, 108269663232, 108595502784, 108916290560, 109232026560, 109542710784, 109848343232, 110148923904, 110444452800,
  110734929920, 111020355264, 111300728832, 111576050624, 111846320640, 112111538880, 112371705344, 112626820032, 112876882944, 113121894080,
  113361853440, 113596761024, 113826616832, 114051420864, 114271173120, 114485873600, 114695522304, 114900119232, 115099664384, 115294157760,
  115483599360, 115667989184, 115847327232, 116021613504, 116190848000, 116355030720, 116514161664, 116668240832, 116817268224, 116961243840,
  117100167680, 117234039744, 117362860032, 117486628544, 117605345280, 117719010240, 117827623424, 117931184832, 118029694464, 118123152320,
  118211558400, 118294912704, 118373215232, 118446465984, 118514664960, 118577812160, 118635907584, 118688951232, 118736943104, 118779883200,
  118817771520, 118850608064, 118878392832, 118901125824, 118918807040, 118931436480, 118939014144, 118941540032, 118939014144, 118931436480,
  118918807040, 118901125824, 118878392832, 118850608064, 118817771520, 118779883200, 118736943104, 118688951232, 118635907584, 118577812160,
  118514664960, 118446465984, 118373215232, 118294912704, 118211558400, 118123152320, 118029694464, 117931184832, 117827623424, 117719010240,
  117605345280, 117486628544, 117362860032, 117234039744, 117100167680, 116961243840, 116817268224, 116668240832, 116514161664, 116355030720,
  116190848000, 116021613504, 115847327232, 115667989184, 115483599360, 115294157760, 115099664384, 114900119232, 114695522304, 114485873600,
  114271173120, 114051420864, 113826616832, 113596761024, 113361853440, 113121894080, 112876882944, 112626820032, 112371705344, 112111538880,
  111846320640, 111576050624, 111300728832, 111020355264, 110734929920, 110444452800, 110148923904, 109848343232, 109542710784, 109232026560,
  108916290560, 108595502784, 108269663232, 107938771904, 107602828800, 107261833920, 106915787264, 106564688832, 106208538624, 105847336640,
  105481082880, 105109777344, 104733420032, 104352010944, 103965550080, 103574037440, 103177473024, 102775856832, 102369188864, 101957469120,
  101540697600, 101118874304, 100691999232, 100260072384, 99823093760, 99381063360, 98933981184, 98481847232, 98024661504, 97562424000,
  97095134720, 96622793664, 96145400832, 95662956224, 95175459840, 94682911680, 94185311744, 93682660032, 93174956544, 92662201280,
  92144394240, 91621535424, 91093624832, 90560662464, 90022648320, 89479582400, 88931464704, 88378295232, 87820073984, 87256800960,
  86688476160, 86115099584, 85536671232, 84953191104, 84364659200, 83771075520, 83172440064, 82568752832, 81960013824, 81346223040,
  80727380480, 80103486144, 79474540032, 78840542144, 78201492480, 77557391040, 76908237824, 76254032832, 75594776064, 74930467520,
  74261107200, 73586695104, 72907231232, 72222715584, 71533148160, 70838528960, 70138857984, 69434135232, 68724360704, 68009534400,
  67289656320, 66564726464, 65834744832, 65099711424, 64359626240, 63614489280, 62864300544, 62109060032, 61348767744, 60583423680,
  59813027840, 59037580224, 58257080832, 57471529664, 56680926720, 55885272000, 55084565504, 54278807232, 53467997184, 52652135360,
  51831221760, 51005256384, 50174239232, 49338170304, 48497049600, 47650877120, 46799652864, 45943376832, 45082049024, 44215669440,
  43344238080, 42467754944, 41586220032, 40699633344, 39807994880, 38911304640, 38009562624, 37102768832, 36190923264, 35274025920,
  34352076800, 33425075904, 32493023232, 31555918784, 30613762560, 29666554560, 28714294784, 27756983232, 26794619904, 25827204800,
  24854737920, 23877219264, 22894648832, 21907026624, 20914352640, 19916626880, 18913849344, 17906020032, 16893138944, 15875206080,
  14852221440, 13824185024, 12791096832, 11752956864, 10709765120, 9661521600, 8608226304, 7549879232, 6486480384, 5418029760,
  4344527360, 3265973184, 2182367232, 1093709504, 0]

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
[0, 157083430, 313448128, 469094130, 624021472, 778230188, 931720310, 1084491870, 1236544899, 1387879424,
  1538495472, 1688393067, 1837572232, 1986032988, 2133775351, 2280799337, 2427104958, 2572692223, 2717561138, 2861711706,
  3005143926, 3147857793, 3289853298, 3431130427, 3571689163, 3711529483, 3850651360, 3989054760, 4126739644, 4263705968,
  4399953681, 4535482724, 4670293033, 4804384536, 4937757153, 5070410796, 5202345367, 5333560761, 5464056861, 5593833541,
  5722890664, 5851228081, 5978845630, 6105743137, 6231920413, 6357377255, 6482113441, 6606128734, 6729422913, 6851995777,
  6973847140, 7094976835, 7215384708, 7335070624, 7454034466, 7572276129, 7689795522, 7806592569, 7922667207, 8038019389,
  8152649079, 8266556254, 8379740905, 8492203034, 8603942655, 8714959792, 8825254482, 8934826771, 9043676716, 9151804384,
  9259209850, 9365893199, 9471854525, 9577093930, 9681611524, 9785407425, 9888481757, 9990834652, 10092466248, 10193376690,
  10293566128, 10393034719, 10491782623, 10589810006, 10687117038, 10783703893, 10879570750, 10974717789, 11069145201, 11162853187,
  11255841951, 11348111698, 11439662633, 11530494962, 11620608891, 11710004626, 11798682373, 11886642341, 11973884738, 12060409769,
  12146217639, 12231308548, 12315682694, 12399340271, 12482281471, 12564506482, 12646015486, 12726808661, 12806886181, 12886248214,
  12964894921, 13042826460, 13120042980, 13196544627, 13272331540, 13347403851, 13421761681, 13495405145, 13568334346, 13640549379,
  13712050330, 13782837273, 13852910271, 13922269375, 13990914625, 14058846049, 14126063661, 14192567462, 14258357440, 14323433569,
  14387795807, 14451444095, 14514378360, 14576598510, 14638104436, 14698896011, 14758973089, 14818335505, 14876983072, 14934915583,
  14992132809, 15048634498, 15104420375, 15159490140, 15213843468, 15267480006, 15320399374, 15372601164, 15424084939, 15474850230,
  15524896538, 15574223328, 15622830031, 15670716041, 15717880713, 15764323363, 15810043264, 15855039644, 15899311686, 15942858526,
  15985679246, 16027772875, 16069138385, 16109774686, 16149680625, 16188854979, 16227296453, 16265003672, 16301975176, 16338209415,
  16373704737, 16408459381, 16442471466, 16475738974, 16508259737, 16540031410, 16571051438, 16601321945, 16630845098, 16659622945,
  16687657372, 16714950312, 16741503662, 16767320000, 16792400544, 16816747121, 16840361520, 16863245493, 16885400755, 16906828983,
  16927531817, 16947510860, 16966767632, 16985303661, 17003120437, 17020219412, 17036602001, 17052269581, 17067223443, 17081464887,
  17094995177, 17107815536, 17119927150, 17131331116, 17142028542, 17152020497, 17161308011, 17169892075, 17177773638, 17184953612,
  17191432867, 17197212179, 17202292338, 17206674093, 17210358151, 17213345178, 17215635797, 17217231266, 17218133358, 17218342437,
  17217858940, 17216683142, 17214815276, 17212255647, 17209004396, 17205061618, 17200428093, 17195103817, 17189088738, 17182382757,
  17174985724, 17166897442, 17158117664, 17148646223, 17138482767, 17127626894, 17116078147, 17103836154, 17090900350, 17077270112,
  17062944905, 17047923992, 17032207019, 17015793274, 16998681834, 16980871714, 16962361864, 16943151170, 16923238612, 16902622939,
  16881302832, 16859276900, 16836543679, 16813101804, 16788949659, 16764085548, 16738507696, 16712214507, 16685204174, 16657474402,
  16629023224, 16599848484, 16569947759, 16539318843, 16507959083, 16475866120, 16443037041, 16409469118, 16375159422, 16340104888,
  16304302350, 16267748482, 16230439785, 16192372644, 16153543289, 16113947790, 16073582065, 16032441816, 15990522746, 15947820165,
  15904329175, 15860044657, 15814961257, 15769073368, 15722375121, 15674860356, 15626522611, 15577355095, 15527350750, 15476502020,
  15424800931, 15372239054, 15318807461, 15264496671, 15209296597, 15153196469, 15096184790, 15038249142, 14979376119, 14919551170,
  14858758398, 14796980317, 14734197486, 14670388061, 14605527131, 14539585000, 14473167220, 14406281715, 14338915104, 14271048404,
  14202689556, 14133835679, 14064577469, 13994740626, 13924405435, 13853568885, 13782227922, 13710379452, 13638020336, 13565147393,
  13491757396, 13417841170, 13343401303, 13268434427, 13192937124, 13116905927, 13040337317, 12963221531, 12885561142, 12807352469,
  12728591786, 12649275285, 12569392644, 12488946422, 12407932655, 12326347287, 12244186210, 12161445249, 12078120160, 11994206628,
  11909693338, 11824582763, 11738870365, 11652551525, 11565621544, 11478075639, 11389996717, 11301453157, 11212263619, 11122437716,
  11031955169, 10940810478, 10849013430, 10756542937, 10663393205, 10569653351, 10475222183, 10380093520, 10284261086, 10187718444,
  10090459038, 9992476190, 9893780198, 9794346900, 9694169174, 9593239703, 9491569043, 9389131514, 9285919325, 9181943185,
  9077176156, 8971667431, 8865370151, 8758256060, 8650316153, 8541541153, 8431921563, 8321468492, 8210151030, 8097958896,
  7984881548, 7870908107, 7756049883, 7640272863, 7523565191, 7405914678, 7287343066, 7167821204, 7047283710, 6925771133,
  6803256999, 6679704194, 6555138577, 6429499988, 6302823852, 6175035772, 6046156950, 5916158594, 5785019881, 5652724902,
  5519249383, 5384567846, 5248661395, 5111506395, 4973078346, 4833353524, 4692299619, 4549912593, 4406137116, 4260941359,
  4114291764, 3966152597, 3816485663, 3665251182, 3512405600, 3357903490, 3201695515, 3043740227, 2883965764, 2722310326,
  2558706885, 2393081920, 2225354741, 2055436922, 1883229902, 1708628121, 1531500484, 1351706027, 1169082646, 983440757,
  794557838, 602162229, 405922151, 205417138, 0]

private def eVec130 : List Nat :=
[0, 11394154, 22733975, 34019076, 45249075, 56423595, 67542262, 78604708, 89610569, 100559486,
  111451106, 122285077, 133061056, 143778700, 154437675, 165037648, 175578293, 186059287, 196480311, 206841053,
  217141202, 227380455, 237558511, 247675074, 257729851, 267722557, 277652908, 287520624, 297325433, 307067063,
  316745249, 326359729, 335910245, 345396545, 354818378, 364175500, 373467671, 382694652, 391856211, 400952120,
  409982153, 418946091, 427843715, 436674814, 445439178, 454136603, 462766886, 471329832, 479825249, 488252955,
  496612772, 504904531, 513128070, 521283230, 529369862, 537387823, 545336974, 553217184, 561028328, 568770287,
  576442947, 584046200, 591579946, 599044087, 606438534, 613763201, 621018008, 628202882, 635317754, 642362560,
  649337240, 656241743, 663076018, 669840023, 676533718, 683157069, 689710048, 696192628, 702604791, 708946519,
  715217802, 721418633, 727549009, 733608931, 739598405, 745517440, 751366051, 757144254, 762852073, 768489531,
  774056658, 779553487, 784980055, 790336401, 795622569, 800838607, 805984565, 811060496, 816066459, 821002514,
  825868724, 830665156, 835391881, 840048971, 844636503, 849154555, 853603210, 857982551, 862292668, 866533649,
  870705588, 874808581, 878842726, 882808124, 886704878, 890533094, 894292880, 897984348, 901607609, 905162780,
  908649978, 912069323, 915420936, 918704943, 921921468, 925070641, 928152592, 931167453, 934115358, 936996443,
  939810847, 942558709, 945240170, 947855375, 950404468, 952887597, 955304909, 957656554, 959942685, 962163455,
  964319017, 966409529, 968435148, 970396033, 972292345, 974124246, 975891898, 977595466, 979235116, 980811016,
  982323332, 983772235, 985157894, 986480483, 987740173, 988937138, 990071554, 991143595, 992153440, 993101266,
  993987251, 994811576, 995574421, 996275968, 996916398, 997495896, 998014645, 998472830, 998870636, 999208250,
  999485859, 999703649, 999861810, 999960531, 1000000000, 999980408, 999901947, 999765067, 999570220, 999317851,
  999008402, 998642313, 998220019, 997741952, 997208542, 996620215, 995977392, 995280492, 994529933, 993726126,
  992869482, 991960406, 990999302, 989986571, 988922609, 987807810, 986642566, 985427264, 984162290, 982848025,
  981484850, 980073139, 978613267, 977105604, 975550517, 973948371, 972299529, 970604350, 968863189, 967076401,
  965244337, 963367344, 961445769, 959479955, 957470241, 955416965, 953320464, 951181068, 948999108, 946774912,
  944508804, 942201106, 939852140, 937462221, 935031666, 932560786, 930049892, 927499292, 924909290, 922280191,
  919612295, 916905901, 914161304, 911378798, 908558675, 905701225, 902806734, 899875487, 896907768, 893903857,
  890864031, 887788568, 884677741, 881531823, 878351084, 875135791, 871886210, 868602604, 865285237, 861934366,
  858550251, 855133147, 851683307, 848200983, 844686426, 841139883, 837561599, 833951821, 830310789, 826638744,
  822935924, 819202567, 815438908, 811645178, 807821610, 803968434, 800085876, 796174163, 792233519, 788264168,
  784266328, 780240221, 776186062, 772104069, 767994455, 763857432, 759693211, 755502002, 751284013, 747039448,
  742768513, 738471410, 734148342, 729799506, 725425103, 721025328, 716600376, 712150441, 707675716, 703176391,
  698652655, 694104697, 689532701, 684936854, 680317339, 675674338, 671008031, 666318598, 661606216, 656871063,
  652113313, 647333141, 642530718, 637706215, 632859804, 627991652, 623123500, 618255348, 613387196, 608519044,
  603650892, 598782740, 593914588, 589046436, 584178284, 579310132, 574441980, 569573828, 564705676, 559837524,
  554969372, 550101220, 545233068, 540364916, 535496764, 530628612, 525760460, 520892308, 516024156, 511156004,
  506287852, 501419700, 496551548, 491683396, 486815244, 481947092, 477078940, 472210788, 467342636, 462474484,
  457606332, 452738180, 447870028, 443001876, 438133724, 433265572, 428397420, 423529268, 418661116, 413792964,
  408924812, 404056660, 399188508, 394320356, 389452204, 384584052, 379715900, 374847748, 369979596, 365111444,
  360243292, 355375140, 350506988, 345638836, 340770684, 335902532, 331034380, 326166228, 321298076, 316429924,
  311561772, 306693620, 301825468, 296957316, 292089164, 287221012, 282352860, 277484708, 272616556, 267748404,
  262880252, 258012100, 253143948, 248275796, 243407644, 238539492, 233671340, 228803188, 223935036, 219066884,
  214198732, 209330579, 204462426, 199594273, 194726120, 189857967, 184989814, 180121661, 175253508, 170385355,
  165517202, 160649049, 155780896, 150912743, 146044590, 141176437, 136308284, 131440131, 126571978, 121703825,
  116835672, 111967519, 107099366, 102231213, 97363060, 92494907, 87626754, 82758601, 77890448, 73022295,
  68154142, 63285989, 58417836, 53549683, 48681530, 43813377, 38945224, 34077071, 29208918, 24340765,
  19472612, 14604459, 9736306, 4868153, 0]

private def u130 : List Nat :=
[0, 157083431, 313448129, 469094131, 624021473, 778230189, 931720311, 1084491871, 1236544900, 1387879425,
  1538495473, 1688393068, 1837572233, 1986032989, 2133775352, 2280799338, 2427104959, 2572692224, 2717561139, 2861711707,
  3005143927, 3147857794, 3289853299, 3431130428, 3571689164, 3711529484, 3850651361, 3989054761, 4126739645, 4263705969,
  4399953682, 4535482725, 4670293034, 4804384537, 4937757154, 5070410797, 5202345368, 5333560762, 5464056862, 5593833542,
  5722890665, 5851228082, 5978845631, 6105743138, 6231920414, 6357377256, 6482113442, 6606128735, 6729422914, 6851995778,
  6973847141, 7094976836, 7215384709, 7335070625, 7454034467, 7572276130, 7689795523, 7806592570, 7922667208, 8038019390,
  8152649080, 8266556255, 8379740906, 8492203035, 8603942656, 8714959793, 8825254483, 8934826772, 9043676717, 9151804385,
  9259209851, 9365893200, 9471854526, 9577093931, 9681611525, 9785407426, 9888481758, 9990834653, 10092466249, 10193376691,
  10293566129, 10393034720, 10491782624, 10589810007, 10687117039, 10783703894, 10879570751, 10974717790, 11069145202, 11162853188,
  11255841952, 11348111699, 11439662634, 11530494963, 11620608892, 11710004627, 11798682374, 11886642342, 11973884739, 12060409770,
  12146217640, 12231308549, 12315682695, 12399340272, 12482281472, 12564506483, 12646015487, 12726808662, 12806886182, 12886248215,
  12964894922, 13042826461, 13120042981, 13196544628, 13272331541, 13347403852, 13421761682, 13495405146, 13568334347, 13640549380,
  13712050331, 13782837274, 13852910272, 13922269376, 13990914626, 14058846050, 14126063662, 14192567463, 14258357441, 14323433570,
  14387795808, 14451444096, 14514378361, 14576598511, 14638104437, 14698896012, 14758973090, 14818335506, 14876983073, 14934915584,
  14992132810, 15048634499, 15104420376, 15159490141, 15213843469, 15267480007, 15320399375, 15372601165, 15424084940, 15474850231,
  15524896539, 15574223329, 15622830032, 15670716042, 15717880714, 15764323364, 15810043265, 15855039645, 15899311687, 15942858527,
  15985679247, 16027772876, 16069138386, 16109774687, 16149680626, 16188854980, 16227296454, 16265003673, 16301975177, 16338209416,
  16373704738, 16408459382, 16442471467, 16475738975, 16508259738, 16540031411, 16571051439, 16601321946, 16630845099, 16659622946,
  16687657373, 16714950313, 16741503663, 16767320001, 16792400545, 16816747122, 16840361521, 16863245494, 16885400756, 16906828984,
  16927531818, 16947510861, 16966767633, 16985303662, 17003120438, 17020219413, 17036602002, 17052269582, 17067223444, 17081464888,
  17094995178, 17107815537, 17119927151, 17131331117, 17142028543, 17152020498, 17161308012, 17169892076, 17177773639, 17184953613,
  17191432868, 17197212180, 17202292339, 17206674094, 17210358152, 17213345179, 17215635798, 17217231267, 17218133359, 17218342438,
  17217858941, 17216683143, 17214815277, 17212255648, 17209004397, 17205061619, 17200428094, 17195103818, 17189088739, 17182382758,
  17174985725, 17166897443, 17158117665, 17148646224, 17138482768, 17127626895, 17116078148, 17103836155, 17090900351, 17077270113,
  17062944906, 17047923993, 17032207020, 17015793275, 16998681835, 16980871715, 16962361865, 16943151171, 16923238613, 16902622940,
  16881302833, 16859276901, 16836543680, 16813101805, 16788949660, 16764085549, 16738507697, 16712214508, 16685204175, 16657474403,
  16629023225, 16599848485, 16569947760, 16539318844, 16507959084, 16475866121, 16443037042, 16409469119, 16375159423, 16340104889,
  16304302351, 16267748483, 16230439786, 16192372645, 16153543290, 16113947791, 16073582066, 16032441817, 15990522747, 15947820166,
  15904329176, 15860044658, 15814961258, 15769073369, 15722375122, 15674860357, 15626522612, 15577355096, 15527350751, 15476502021,
  15424800932, 15372239055, 15318807462, 15264496672, 15209296598, 15153196470, 15096184791, 15038249143, 14979376120, 14919551171,
  14858758399, 14796980318, 14734197487, 14670388062, 14605527132, 14539585001, 14473167221, 14406281716, 14338915105, 14271048405,
  14202689557, 14133835680, 14064577470, 13994740627, 13924405436, 13853568886, 13782227923, 13710379453, 13638020337, 13565147394,
  13491757397, 13417841171, 13343401304, 13268434428, 13192937125, 13116905928, 13040337318, 12963221532, 12885561143, 12807352470,
  12728591787, 12649275286, 12569392645, 12488946423, 12407932656, 12326347288, 12244186211, 12161445250, 12078120161, 11994206629,
  11909693339, 11824582764, 11738870366, 11652551526, 11565621545, 11478075640, 11389996718, 11301453158, 11212263620, 11122437717,
  11031955170, 10940810479, 10849013431, 10756542938, 10663393206, 10569653352, 10475222184, 10380093521, 10284261087, 10187718445,
  10090459039, 9992476191, 9893780199, 9794346901, 9694169175, 9593239704, 9491569044, 9389131515, 9285919326, 9181943186,
  9077176157, 8971667432, 8865370152, 8758256061, 8650316154, 8541541154, 8431921564, 8321468493, 8210151031, 8097958897,
  7984881549, 7870908108, 7756049884, 7640272864, 7523565192, 7405914679, 7287343067, 7167821205, 7047283711, 6925771134,
  6803257000, 6679704195, 6555138578, 6429499989, 6302823853, 6175035773, 6046156951, 5916158595, 5785019882, 5652724903,
  5519249384, 5384567847, 5248661396, 5111506396, 4973078347, 4833353525, 4692299620, 4549912594, 4406137117, 4260941360,
  4114291765, 3966152598, 3816485664, 3665251183, 3512405601, 3357903491, 3201695516, 3043740228, 2883965765, 2722310327,
  2558706886, 2393081921, 2225354742, 2055436923, 1883229903, 1708628122, 1531500485, 1351706028, 1169082647, 983440758,
  794557839, 602162230, 405922152, 205417139, 0]

private def c172_m0 : List Nat :=
[0, 130069154, 259549689, 388441711, 516745327, 644460646, 771587774, 898126815, 1024077868, 1149441030,
  1274216393, 1398404046, 1522004074, 1645016560, 1767441583, 1889279218, 2010529535, 2131192598, 2251268466, 2370757194,
  2489658831, 2607973420, 2725700999, 2842841600, 2959395249, 3075361966, 3190741764, 3305534650, 3419740624, 3533359680,
  3646391807, 3758836985, 3870695186, 3981966374, 4092650506, 4202747529, 4312257383, 4421179999, 4529515297, 4637263189,
  4744423577, 4850996354, 4956981401, 5062378590, 5167187782, 5271408828, 5375041566, 5478085823, 5580541414, 5682408141,
  5783685793, 5884374146, 5984472963, 6083981992, 6182900968, 6281229610, 6378967621, 6476114690, 6572670489, 6668634673,
  6764006878, 6858786725, 6952973814, 7046567726, 7139568023, 7231974246, 7323785915, 7415002528, 7505623559, 7595648457,
  7685076648, 7773907530, 7862140475, 7949774825, 8036809893, 8123244960, 8209079276, 8294312055, 8378942475, 8462969675,
  8546392753, 8629210765, 8711422719, 8793027576, 8874024242, 8954411567, 9034188339, 9113353279, 9191905032, 9269842162,
  9347163139, 9423866328, 9499949963, 9575415411, 9650264022, 9724497128, 9798116043, 9871122420, 9943518062, 10015304213,
  10086482098, 10157052900, 10227017810, 10296378000, 10365134626, 10433288824, 10500841688, 10567794320, 10634147804, 10699903205,
  10765061572, 10829623910, 10893591177, 10956964369, 11019744517, 11081932525, 11143529254, 11204535654, 11264952631, 11324781099,
  11384022095, 11442676439, 11500744907, 11558228285, 11615127396, 11671442989, 11727175793, 11782326520, 11836895861, 11890884491,
  11944293095, 11997122339, 12049372839, 12101045194, 12152140013, 12202657887, 12252599449, 12301965250, 12350755729, 12398971367,
  12446612625, 12493680491, 12540174932, 12586096383, 12631445257, 12676221949, 12720426833, 12764060263, 12807122571, 12849614069,
  12891535015, 12932885679, 12973666310, 13013877137, 13053518365, 13092590180, 13131092709, 13169026093, 13206390450, 13243185878,
  13279412450, 13315070179, 13350159094, 13384679200, 13418630477, 13452012884, 13484826353, 13517070794, 13548746092, 13579852065,
  13610388549, 13640355353, 13669752260, 13698579028, 13726835388, 13754521554, 13781638138, 13808184692, 13834160828, 13859566041,
  13884399798, 13908661626, 13932350932, 13955467092, 13978010004, 13999978978, 14021373293, 14042192195, 14062434898, 14082100580,
  14101188387, 14119697529, 14137627080, 14154976079, 14171743526, 14187928490, 14203529895, 14218546626, 14232977637, 14246821732,
  14260078006, 14272745289, 14284822252, 14296307522, 14307199680, 14317497259, 14327198866, 14336302936, 14344807853, 14352711950,
  14360013505, 14366710873, 14372802220, 14378285653, 14383159220, 14387421107, 14391069340, 14394101576, 14396515723, 14398309545,
  14399480605, 14400026628, 14399945005, 14399233347, 14397888845, 14395908831, 14393290484, 14390030879, 14386127014, 14381575765,
  14376373876, 14370518001, 14364004675, 14356830311, 14348991205, 14340483486, 14331303281, 14321446418, 14310908565, 14299685218,
  14287771692, 14275163106, 14261854377, 14247840196, 14233115021, 14217673055, 14201508292, 14184614344, 14166984499, 14148611692,
  14129488473, 14109606963, 14088958813, 14067535149, 14045326531, 14022322811, 13998513074, 13973885524, 13948427325, 13922124413,
  13894961214, 13866920295, 13837981837, 13808122001, 13777877800, 13747247529, 13716229458, 13684821846, 13653084532, 13621044761,
  13588608113, 13555772785, 13522532688, 13488890247, 13454843603, 13420390876, 13385530165, 13350255163, 13314568321, 13278467679,
  13241951254, 13205017045, 13167658507, 13129869009, 13091655595, 13053025391, 13013957785, 12974445919, 12934506341, 12894132158,
  12853325910, 12812109287, 12770446513, 12728330444, 12685763571, 12642753323, 12599287494, 12555363654, 12510979334, 12466132057,
  12420819304, 12375043628, 12328802481, 12282088109, 12234897856, 12187234310, 12139094782, 12090487193, 12041398160, 11991808696,
  11941726741, 11891149411, 11840167398, 11788606399, 11736546697, 11683985278, 11630919085, 11577345021, 11523259944, 11468660669,
  11413543966, 11357900658, 11301733328, 11245038605, 11187813068, 11130053247, 11071755618, 11012910416, 10953520209, 10893581312,
  10833089996, 10772042449, 10710428344, 10648250237, 10585504159, 10522186051, 10458291800, 10393817226, 10328758082, 10263110046,
  10196861800, 10130015812, 10062567539, 9994512357, 9925845561, 9856562365, 9786745669, 9716463846, 9645535551, 9573970391,
  9501748082, 9428863117, 9355325277, 9281113468, 9206221890, 9130739653, 9054565558, 8977693417, 8900116946, 8821829702,
  8742825120, 8663096516, 8582654179, 8501473939, 8419548666, 8336871035, 8253451592, 8169264647, 8084302401, 7998575553,
  7912057155, 7824796389, 7736746386, 7647878879, 7558184852, 7467655015, 7376279860, 7284070484, 7190995962, 7097046000,
  7002210043, 6906477197, 6809858758, 6712320696, 6613851139, 6514437882, 6414102649, 6312816271, 6210513347, 6107234405,
  6002952951, 5897631850, 5791296937, 5683888029, 5575440525, 5465880003, 5355227637, 5243454606, 5130540057, 5016468048,
  4901214271, 4784753213, 4667065938, 4548128771, 4427917169, 4306407362, 4183566989, 4059391961, 3933826890, 3806839886,
  3678397325, 3548463401, 3416999842, 3283966783, 3149320576, 3013015693, 2875002682, 2735239971, 2593655557, 2450187482,
  2304768539, 2157325002, 2007775945, 1856032667, 1701996282, 1545560838, 1386594763, 1224956496, 1060483166, 892984165,
  722235539, 547963480, 369832627, 187415352, 0]

private def c172_out : List Nat :=
[0, 130068609, 259548603, 388440087, 516743168, 644457956, 771584557, 898123074, 1024073607, 1149436252,
  1274211102, 1398398245, 1521997766, 1645009749, 1767434273, 1889271413, 2010521238, 2131183812, 2251259195, 2370747442,
  2489648601, 2607962716, 2725689825, 2842829960, 2959383147, 3075349405, 3190728748, 3305521182, 3419726708, 3533345320,
  3646377006, 3758821747, 3870679514, 3981950273, 4092633979, 4202730580, 4312240016, 4421162217, 4529497104, 4637244588,
  4744404572, 4850976948, 4956961599, 5062358395, 5167167198, 5271387859, 5375020216, 5478064095, 5580519312, 5682385668,
  5783662953, 5884350943, 5984449401, 6083958075, 6182876699, 6281204993, 6378942660, 6476089389, 6572644851, 6668608701,
  6763980577, 6858760098, 6952946865, 7046540459, 7139540441, 7231946353, 7323757715, 7414974024, 7505594755, 7595619357,
  7685047256, 7773877850, 7862110510, 7949744579, 8036779369, 8123214163, 8209048209, 8294280722, 8378910879, 8462937820,
  8546360643, 8629178403, 8711390110, 8792994723, 8873991149, 8954378237, 9034154776, 9113319486, 9191871014, 9269807922,
  9347128681, 9423831655, 9499915079, 9575380320, 9650228728, 9724461634, 9798080352, 9871086536, 9943481989, 10015267954,
  10086445657, 10157016280, 10226981015, 10296341033, 10365097490, 10433251523, 10500804225, 10567756698, 10634110026, 10699865275,
  10765023494, 10829585686, 10893552811, 10956925864, 11019705876, 11081893752, 11143490352, 11204496626, 11264913480, 11324741829,
  11383982708, 11442636939, 11500705297, 11558188567, 11615087574, 11671403065, 11727135771, 11782286402, 11836855651, 11890844192,
  11944252709, 11997081869, 12049332288, 12101004565, 12152099309, 12202617111, 12252558604, 12301924339, 12350714754, 12398930331,
  12446571531, 12493639342, 12540133730, 12586055131, 12631403958, 12676180606, 12720385448, 12764018838, 12807081109, 12849572573,
  12891493488, 12932844123, 12973624728, 13013835531, 13053476738, 13092548535, 13131051048, 13168984418, 13206348764, 13243144183,
  13279370749, 13315028475, 13350117389, 13384637496, 13418588777, 13451971190, 13484784668, 13517029120, 13548704431, 13579810420,
  13610346922, 13640313746, 13669710675, 13698537468, 13726793855, 13754480051, 13781596666, 13808143254, 13834119426, 13859524677,
  13884358475, 13908620345, 13932309695, 13955425901, 13977968862, 13999937887, 14021332255, 14042151213, 14062393973, 14082059714,
  14101147582, 14119656788, 14137586405, 14154935471, 14171702988, 14187888023, 14203489501, 14218506308, 14232937397, 14246781571,
  14260037927, 14272705294, 14284782343, 14296267700, 14307159947, 14317457617, 14327159317, 14336263482, 14344768496, 14352672691,
  14359974347, 14366671817, 14372763268, 14378246807, 14383120482, 14387382478, 14391030822, 14394063171, 14396477432, 14398271371,
  14399442549, 14399988692, 14399907191, 14399195656, 14397851279, 14395871392, 14393253173, 14389993698, 14386089965, 14381538849,
  14376337095, 14370481356, 14363968168, 14356793944, 14348954979, 14340447403, 14331267342, 14321410626, 14310872921, 14299649723,
  14287736348, 14275127915, 14261819339, 14247805313, 14233080295, 14217638487, 14201473884, 14184580098, 14166950416, 14148577774,
  14129454721, 14109573378, 14088925397, 14067501903, 14045293457, 14022289910, 13998480348, 13973852974, 13948394952, 13922092219,
  13894929200, 13866888462, 13837950187, 13808090535, 13777846518, 13747216432, 13716198545, 13684791117, 13653053987, 13621014400,
  13588577936, 13555742792, 13522502879, 13488860623, 13454814163, 13420361620, 13385501093, 13350226275, 13314539617, 13278439159,
  13241922918, 13204988893, 13167630539, 13129841225, 13091627995, 13052997975, 13013930553, 12974418871, 12934479477, 12894105478,
  12853299414, 12812082975, 12770420385, 12728304500, 12685737811, 12642727747, 12599262102, 12555338446, 12510954310, 12466107217,
  12420794648, 12375019156, 12328778193, 12282064005, 12234873936, 12187210574, 12139071230, 12090463825, 12041374976, 11991785696,
  11941703925, 11891126779, 11840144950, 11788584135, 11736524617, 11683963382, 11630897373, 11577323493, 11523238600, 11468639509,
  11413522990, 11357879866, 11301712720, 11245018181, 11187792828, 11130033191, 11071735746, 11012890728, 10953500705, 10893561992,
  10833070860, 10772023497, 10710409576, 10648231653, 10585485759, 10522167835, 10458273768, 10393799378, 10328740418, 10263092566,
  10196844504, 10129998700, 10062550611, 9994495613, 9925829001, 9856545989, 9786729477, 9716447838, 9645519727, 9573954751,
  9501732626, 9428847845, 9355310189, 9281098564, 9206207170, 9130725117, 9054551206, 8977679249, 8900102962, 8821815902,
  8742811504, 8663083084, 8582640931, 8501460875, 8419535786, 8336858339, 8253439080, 8169252319, 8084290257, 7998563593,
  7912045379, 7824784797, 7736734978, 7647867655, 7558173812, 7467644159, 7376269188, 7284059996, 7190985658, 7097035880,
  7002200107, 6906467445, 6809849190, 6712311312, 6613841939, 6514428866, 6414093817, 6312807623, 6210504883, 6107226125,
  6002944855, 5897623938, 5791289209, 5683880485, 5575433165, 5465872827, 5355220645, 5243447798, 5130533433, 5016461608,
  4901208015, 4784747141, 4667060050, 4548123067, 4427911649, 4306402026, 4183561837, 4059386993, 3933822106, 3806835286,
  3678392909, 3548459169, 3416995794, 3283962919, 3149316896, 3013012197, 2874999370, 2735236843, 2593652613, 2450184722,
  2304765963, 2157322610, 2007773737, 1856030643, 1701994442, 1545559182, 1386593291, 1224955208, 1060482062, 892983245,
  722234803, 547962928, 369832259, 187415168, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 434 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 304 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 81850629 82485130 1000000 tailC_130_1024 304 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 182470100262 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    182470100262 * 634501 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 434, (runPrimalTours 434 130 1024 60 (gsInitList180 434)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 434) (b := 130) (epsP := 1024) (s_sub_b := 304) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 81850629) (bp := 82485130) (p := 634501) (q := 1000000)
    (D := 1000000000) (A := 182470100262) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 434 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 262) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 434 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 262) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 434 172 44000 23 u130 = c172_out := by
  have ha0 : runPrimalTours 434 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 434 172 44000 23 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 434 172 44000 t u130) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 434 172 44000 14 9 u130).trans
        ((congrArg (runPrimalTours 434 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 434 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 434 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 130068608 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 434 W14_D_FIN W14_EPS_172 (runCone 434 w14OuterCone c172_out) = 130068608 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 130068608 D24 (482480 * 482480) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 434 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 434 434 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 434 434 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 434, (gsSchedUQ24_180 434 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 434 w14OuterStages = (runPrimalTours 434 172 W14_EPS_172 23 (runPrimalTours 434 130 W14_EPS_PRE 60 (gsInitList180 434))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 434 w14OuterStages = (runPrimalTours 434 172 44000 23 (runPrimalTours 434 130 1024 60 (gsInitList180 434))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 434 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 434) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 434) (le_refl 434)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 434) (le_refl 434)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 130068608 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 434 W14_D_FIN W14_EPS_172
            (runCone 434 w14OuterCone (gsSchedUQ24_180 434 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 434 W14_D_FIN W14_EPS_172 (runCone 434 w14OuterCone c172_out) := hmono_n
      _ = 130068608 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((130068608 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((482480 * 482480 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
