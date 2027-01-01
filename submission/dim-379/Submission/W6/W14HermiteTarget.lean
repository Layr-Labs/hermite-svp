import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 379` Hermite Multiplier (`gamma = 30166606 / 1000000 = 30.166606`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x16` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `114310767` (`gamma_exact = 30.166328 <= 30.166606`).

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
def W14_GAMMA_NUM : Nat := 30166606
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 16 W14_EPS_172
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
[0, 954785664, 1904519552, 2849201664, 3788832000, 4723410560, 5652937344, 6577412352, 7496835584, 8411207040,
  9320526720, 10224794624, 11124010752, 12018175104, 12907287680, 13791348480, 14670357504, 15544314752, 16413220224, 17277073920,
  18135875840, 18989625984, 19838324352, 20681970944, 21520565760, 22354108800, 23182600064, 24006039552, 24824427264, 25637763200,
  26446047360, 27249279744, 28047460352, 28840589184, 29628666240, 30411691520, 31189665024, 31962586752, 32730456704, 33493274880,
  34251041280, 35003755904, 35751418752, 36494029824, 37231589120, 37964096640, 38691552384, 39413956352, 40131308544, 40843608960,
  41550857600, 42253054464, 42950199552, 43642292864, 44329334400, 45011324160, 45688262144, 46360148352, 47026982784, 47688765440,
  48345496320, 48997175424, 49643802752, 50285378304, 50921902080, 51553374080, 52179794304, 52801162752, 53417479424, 54028744320,
  54634957440, 55236118784, 55832228352, 56423286144, 57009292160, 57590246400, 58166148864, 58736999552, 59302798464, 59863545600,
  60419240960, 60969884544, 61515476352, 62056016384, 62591504640, 63121941120, 63647325824, 64167658752, 64682939904, 65193169280,
  65698346880, 66198472704, 66693546752, 67183569024, 67668539520, 68148458240, 68623325184, 69093140352, 69557903744, 70017615360,
  70472275200, 70921883264, 71366439552, 71805944064, 72240396800, 72669797760, 73094146944, 73513444352, 73927689984, 74336883840,
  74741025920, 75140116224, 75534154752, 75923141504, 76307076480, 76685959680, 77059791104, 77428570752, 77792298624, 78150974720,
  78504599040, 78853171584, 79196692352, 79535161344, 79868578560, 80196944000, 80520257664, 80838519552, 81151729664, 81459888000,
  81762994560, 82061049344, 82354052352, 82642003584, 82924903040, 83202750720, 83475546624, 83743290752, 84005983104, 84263623680,
  84516212480, 84763749504, 85006234752, 85243668224, 85476049920, 85703379840, 85925657984, 86142884352, 86355058944, 86562181760,
  86764252800, 86961272064, 87153239552, 87340155264, 87522019200, 87698831360, 87870591744, 88037300352, 88198957184, 88355562240,
  88507115520, 88653617024, 88795066752, 88931464704, 89062810880, 89189105280, 89310347904, 89426538752, 89537677824, 89643765120,
  89744800640, 89840784384, 89931716352, 90017596544, 90098424960, 90174201600, 90244926464, 90310599552, 90371220864, 90426790400,
  90477308160, 90522774144, 90563188352, 90598550784, 90628861440, 90654120320, 90674327424, 90689482752, 90699586304, 90704638080,
  90704638080, 90699586304, 90689482752, 90674327424, 90654120320, 90628861440, 90598550784, 90563188352, 90522774144, 90477308160,
  90426790400, 90371220864, 90310599552, 90244926464, 90174201600, 90098424960, 90017596544, 89931716352, 89840784384, 89744800640,
  89643765120, 89537677824, 89426538752, 89310347904, 89189105280, 89062810880, 88931464704, 88795066752, 88653617024, 88507115520,
  88355562240, 88198957184, 88037300352, 87870591744, 87698831360, 87522019200, 87340155264, 87153239552, 86961272064, 86764252800,
  86562181760, 86355058944, 86142884352, 85925657984, 85703379840, 85476049920, 85243668224, 85006234752, 84763749504, 84516212480,
  84263623680, 84005983104, 83743290752, 83475546624, 83202750720, 82924903040, 82642003584, 82354052352, 82061049344, 81762994560,
  81459888000, 81151729664, 80838519552, 80520257664, 80196944000, 79868578560, 79535161344, 79196692352, 78853171584, 78504599040,
  78150974720, 77792298624, 77428570752, 77059791104, 76685959680, 76307076480, 75923141504, 75534154752, 75140116224, 74741025920,
  74336883840, 73927689984, 73513444352, 73094146944, 72669797760, 72240396800, 71805944064, 71366439552, 70921883264, 70472275200,
  70017615360, 69557903744, 69093140352, 68623325184, 68148458240, 67668539520, 67183569024, 66693546752, 66198472704, 65698346880,
  65193169280, 64682939904, 64167658752, 63647325824, 63121941120, 62591504640, 62056016384, 61515476352, 60969884544, 60419240960,
  59863545600, 59302798464, 58736999552, 58166148864, 57590246400, 57009292160, 56423286144, 55832228352, 55236118784, 54634957440,
  54028744320, 53417479424, 52801162752, 52179794304, 51553374080, 50921902080, 50285378304, 49643802752, 48997175424, 48345496320,
  47688765440, 47026982784, 46360148352, 45688262144, 45011324160, 44329334400, 43642292864, 42950199552, 42253054464, 41550857600,
  40843608960, 40131308544, 39413956352, 38691552384, 37964096640, 37231589120, 36494029824, 35751418752, 35003755904, 34251041280,
  33493274880, 32730456704, 31962586752, 31189665024, 30411691520, 29628666240, 28840589184, 28047460352, 27249279744, 26446047360,
  25637763200, 24824427264, 24006039552, 23182600064, 22354108800, 21520565760, 20681970944, 19838324352, 18989625984, 18135875840,
  17277073920, 16413220224, 15544314752, 14670357504, 13791348480, 12907287680, 12018175104, 11124010752, 10224794624, 9320526720,
  8411207040, 7496835584, 6577412352, 5652937344, 4723410560, 3788832000, 2849201664, 1904519552, 954785664, 0]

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
[0, 137499013, 274275680, 410329939, 545661741, 680271051, 814157847, 947322119, 1079763869, 1211483110,
  1342479868, 1472754178, 1602306088, 1731135654, 1859242942, 1986628028, 2113290998, 2239231945, 2364450971, 2488948186,
  2612723707, 2735777659, 2858110174, 2979721390, 3100611452, 3220780511, 3340228722, 3458956246, 3576963249, 3694249901,
  3810816377, 3926662854, 4041789514, 4156196546, 4269884153, 4382852537, 4495101904, 4606632459, 4717444408, 4827537957,
  4936913313, 5045570680, 5153510268, 5260732285, 5367236937, 5473024427, 5578094956, 5682448722, 5786085920, 5889006741,
  5991211372, 6092699996, 6193472791, 6293529931, 6392871584, 6491497912, 6589409071, 6686605211, 6783086478, 6878853012,
  6973904943, 7068242394, 7161865478, 7254774299, 7346968953, 7438449524, 7529216087, 7619268705, 7708607429, 7797232299,
  7885143343, 7972340576, 8058823997, 8144593595, 8229649345, 8313991203, 8397619112, 8480532998, 8562732768, 8644218315,
  8724989510, 8805046209, 8884388245, 8963015432, 9040927563, 9118124409, 9194605719, 9270371217, 9345420603, 9419753551,
  9493369709, 9566268698, 9638450109, 9709913504, 9780658416, 9850684344, 9919990754, 9988577078, 10056442708, 10123587001,
  10190009271, 10255708792, 10320684793, 10384936456, 10448462916, 10511263256, 10573336505, 10634681635, 10695297557, 10755183116,
  10814337091, 10872758185, 10930445024, 10987396149, 11043610008, 11099084950, 11153819215, 11207810920, 11261058049, 11313558432,
  11365309725, 11416309374, 11466559501, 11516062274, 11564819741, 11612833789, 11660106350, 11706639320, 11752435278, 11797495442,
  11841821639, 11885415658, 11928279251, 11970414133, 12011821982, 12052504437, 12092463101, 12131699494, 12170215143, 12208011539,
  12245090135, 12281452345, 12317099545, 12352033027, 12386254092, 12419764002, 12452563982, 12484655216, 12516038802, 12546715848,
  12576687424, 12605954559, 12634518243, 12662379427, 12689539021, 12715997896, 12741756828, 12766816607, 12791177982, 12814841660,
  12837808307, 12860078547, 12881653637, 12902535349, 12922724049, 12942220172, 12961023995, 12979135749, 12996555740, 13013284109,
  13029320952, 13044667048, 13059322393, 13073286935, 13086560574, 13099143162, 13111034501, 13122234343, 13132742522, 13142558687,
  13151682434, 13160113307, 13167850935, 13174894751, 13181244133, 13186898547, 13191857255, 13196119902, 13199685778, 13202553959,
  13204723459, 13206193229, 13206962155, 13207029217, 13206393164, 13205052677, 13203006365, 13200252765, 13196790511, 13192617986,
  13187733496, 13182135264, 13175821696, 13168790984, 13161040832, 13152569274, 13143374155, 13133453051, 13122803755, 13111423616,
  13099310274, 13086460815, 13072872512, 13058542437, 13043467523, 13027644606, 13011070358, 12993741282, 12975653762, 12956804027,
  12937188148, 12916802044, 12895641415, 12873701965, 12850979004, 12827467634, 12803162736, 12778058957, 12752150689, 12725432062,
  12697896917, 12669538793, 12640350898, 12610326174, 12579457064, 12547735595, 12515153339, 12481701367, 12447370198, 12412149744,
  12376029237, 12338997178, 12301041150, 12262147747, 12222302418, 12181489267, 12139690807, 12096887596, 12053057791, 12008176482,
  11962213971, 11915775812, 11868869927, 11821482937, 11773595857, 11725216630, 11676342374, 11627063785, 11577206562, 11526850991,
  11475994061, 11424632719, 11372763869, 11320384373, 11267491050, 11214080673, 11160144068, 11105683822, 11050696566, 10995178884,
  10939127308, 10882538318, 10825402153, 10767721385, 10709492332, 10650711269, 10591374388, 10531471367, 10471004765, 10409970618,
  10348364870, 10286183413, 10223422072, 10160076604, 10096142692, 10031609022, 9966478068, 9900745291, 9834406072, 9767455711,
  9699889427, 9631790126, 9563226186, 9494016268, 9424169985, 9353667058, 9282501987, 9210684559, 9138193686, 9065023574,
  8991263341, 8916811793, 8841662751, 8765809938, 8689246916, 8611967130, 8533963902, 8455247530, 8375793852, 8295595746,
  8214645896, 8132954856, 8050496947, 7967264379, 7883267860, 7798480451, 7712951346, 7626633686, 7539499216, 7451538930,
  7362743550, 7273103580, 7182630130, 7091292289, 6999079775, 6905982048, 6811988227, 6717109624, 6621312224, 6524584172,
  6426913279, 6328321287, 6228779046, 6128221173, 6026688216, 5924153703, 5820580519, 5715994523, 5610335555, 5503639039,
  5395830579, 5286931377, 5176912641, 5065753549, 4953438190, 4839942291, 4725240375, 4609313544, 4492138164, 4373689736,
  4253944535, 4132870250, 4010462845, 3886666989, 3761450853, 3634780878, 3506621331, 3376934017, 3245679157, 3112813195,
  2978290706, 2842062351, 2704086684, 2564291841, 2422616023, 2278992203, 2133346858, 1985599299, 1835661100, 1683433701,
  1528811540, 1371663523, 1211848686, 1049204925, 883542656, 714639357, 542223368, 365962910, 185437518, 0]

private def eVec130 : List Nat :=
[0, 13886142, 27683663, 41392053, 55010816, 68539471, 81977546, 95324584, 108580141, 121743783,
  134815089, 147793652, 160679072, 173470966, 186168958, 198772687, 211281800, 223695957, 236014828, 248238094,
  260365445, 272396585, 284331225, 296169087, 307909904, 319553417, 331099379, 342547550, 353897701, 365149613,
  376303075, 387357884, 398313849, 409170785, 419928517, 430586878, 441145710, 451604863, 461964196, 472223574,
  482382871, 492441971, 502400763, 512259144, 522017019, 531674300, 541230908, 550686770, 560041818, 569295995,
  578449247, 587501530, 596452805, 605303039, 614052207, 622700290, 631247274, 639693153, 648037925, 656281597,
  664424179, 672465688, 680406146, 688245583, 695984031, 703621530, 711158126, 718593866, 725928808, 733163011,
  740296540, 747329466, 754261863, 761093812, 767825398, 774456709, 780987840, 787418888, 793749957, 799981154,
  806112589, 812144379, 818076644, 823909506, 829643095, 835277540, 840812979, 846249549, 851587395, 856826663,
  861967502, 867010068, 871954516, 876801008, 881549707, 886200781, 890754400, 895210738, 899569972, 903832280,
  907997846, 912066856, 916039497, 919915962, 923696444, 927381140, 930970250, 934463975, 937862520, 941166092,
  944374901, 947489159, 950509079, 953434878, 956266776, 959004993, 961649752, 964201279, 966659801, 969025547,
  971298748, 973479639, 975568928, 977567321, 979475517, 981294210, 983024087, 984665833, 986220125, 987687636,
  989069034, 990364980, 991576133, 992703144, 993746661, 994707326, 995585776, 996382644, 997098557, 997734138,
  998290005, 998766772, 999165045, 999485431, 999728527, 999894928, 999985224, 1000000000, 999939838, 999805313,
  999596999, 999315462, 998961266, 998534969, 998037126, 997468289, 996829001, 996119807, 995341243, 994493843,
  993578136, 992594649, 991543901, 990426412, 989242693, 987993255, 986678603, 985299239, 983855661, 982348362,
  980777832, 979144559, 977449024, 975691707, 973873083, 971993623, 970053796, 968054066, 965994893, 963876735,
  961700045, 959465275, 957172869, 954823273, 952416926, 949954264, 947435721, 944861726, 942232706, 939549084,
  936811281, 934019713, 931174793, 928276933, 925326539, 922324015, 919269762, 916164179, 913007660, 909800597,
  906543379, 903236391, 899880016, 896474635, 893020625, 889518358, 885968207, 882370540, 878725723, 875034117,
  871296084, 867511980, 863682159, 859806973, 855886772, 851921901, 847912704, 843859522, 839762694, 835622554,
  831439437, 827213673, 822945590, 818635513, 814283765, 809890668, 805456539, 800981693, 796466445, 791911104,
  787315979, 782681376, 778007600, 773294950, 768543727, 763754226, 758926743, 754061569, 749158995, 744219308,
  739242794, 734229736, 729180414, 724095109, 718974096, 713817651, 708626046, 703399551, 698138435, 692842964,
  687513403, 682183842, 676854281, 671524720, 666195159, 660865598, 655536037, 650206476, 644876915, 639547354,
  634217793, 628888232, 623558671, 618229110, 612899549, 607569988, 602240427, 596910866, 591581305, 586251744,
  580922183, 575592622, 570263061, 564933500, 559603939, 554274378, 548944817, 543615256, 538285695, 532956134,
  527626573, 522297012, 516967451, 511637890, 506308329, 500978768, 495649207, 490319646, 484990085, 479660524,
  474330963, 469001402, 463671841, 458342280, 453012719, 447683158, 442353597, 437024036, 431694475, 426364914,
  421035353, 415705792, 410376231, 405046670, 399717109, 394387548, 389057987, 383728426, 378398865, 373069304,
  367739743, 362410182, 357080621, 351751060, 346421499, 341091938, 335762377, 330432816, 325103255, 319773694,
  314444133, 309114572, 303785011, 298455450, 293125889, 287796328, 282466767, 277137206, 271807645, 266478084,
  261148523, 255818962, 250489401, 245159840, 239830279, 234500718, 229171157, 223841596, 218512035, 213182474,
  207852913, 202523352, 197193791, 191864230, 186534669, 181205108, 175875546, 170545984, 165216422, 159886860,
  154557298, 149227736, 143898174, 138568612, 133239050, 127909488, 122579926, 117250364, 111920802, 106591240,
  101261678, 95932116, 90602554, 85272992, 79943430, 74613868, 69284306, 63954744, 58625182, 53295620,
  47966058, 42636496, 37306934, 31977372, 26647810, 21318248, 15988686, 10659124, 5329562, 0]

private def u130 : List Nat :=
[0, 137499014, 274275681, 410329940, 545661742, 680271052, 814157848, 947322120, 1079763870, 1211483111,
  1342479869, 1472754179, 1602306089, 1731135656, 1859242944, 1986628030, 2113291000, 2239231947, 2364450973, 2488948188,
  2612723709, 2735777661, 2858110176, 2979721392, 3100611454, 3220780513, 3340228724, 3458956249, 3576963252, 3694249904,
  3810816380, 3926662857, 4041789517, 4156196549, 4269884156, 4382852540, 4495101907, 4606632462, 4717444411, 4827537960,
  4936913316, 5045570683, 5153510272, 5260732289, 5367236941, 5473024431, 5578094960, 5682448726, 5786085924, 5889006745,
  5991211376, 6092700000, 6193472795, 6293529935, 6392871588, 6491497916, 6589409075, 6686605215, 6783086482, 6878853016,
  6973904947, 7068242399, 7161865483, 7254774304, 7346968958, 7438449529, 7529216092, 7619268710, 7708607434, 7797232304,
  7885143348, 7972340581, 8058824002, 8144593600, 8229649350, 8313991208, 8397619117, 8480533003, 8562732773, 8644218320,
  8724989515, 8805046214, 8884388250, 8963015437, 9040927568, 9118124415, 9194605725, 9270371223, 9345420609, 9419753557,
  9493369715, 9566268704, 9638450115, 9709913510, 9780658422, 9850684350, 9919990760, 9988577084, 10056442714, 10123587007,
  10190009277, 10255708798, 10320684799, 10384936462, 10448462922, 10511263262, 10573336511, 10634681641, 10695297563, 10755183122,
  10814337097, 10872758191, 10930445030, 10987396155, 11043610014, 11099084956, 11153819221, 11207810926, 11261058055, 11313558438,
  11365309731, 11416309380, 11466559507, 11516062280, 11564819747, 11612833795, 11660106356, 11706639326, 11752435284, 11797495448,
  11841821645, 11885415664, 11928279257, 11970414139, 12011821988, 12052504443, 12092463107, 12131699500, 12170215149, 12208011545,
  12245090141, 12281452351, 12317099551, 12352033033, 12386254098, 12419764008, 12452563988, 12484655222, 12516038808, 12546715854,
  12576687430, 12605954565, 12634518249, 12662379433, 12689539027, 12715997902, 12741756834, 12766816613, 12791177988, 12814841666,
  12837808313, 12860078553, 12881653643, 12902535355, 12922724055, 12942220178, 12961024001, 12979135755, 12996555746, 13013284115,
  13029320958, 13044667054, 13059322399, 13073286941, 13086560580, 13099143168, 13111034507, 13122234349, 13132742528, 13142558693,
  13151682440, 13160113313, 13167850941, 13174894757, 13181244139, 13186898553, 13191857261, 13196119908, 13199685784, 13202553965,
  13204723465, 13206193235, 13206962161, 13207029223, 13206393170, 13205052683, 13203006371, 13200252771, 13196790517, 13192617992,
  13187733502, 13182135270, 13175821702, 13168790990, 13161040838, 13152569280, 13143374161, 13133453057, 13122803761, 13111423622,
  13099310280, 13086460821, 13072872518, 13058542443, 13043467529, 13027644612, 13011070364, 12993741288, 12975653768, 12956804033,
  12937188153, 12916802049, 12895641420, 12873701970, 12850979009, 12827467639, 12803162741, 12778058962, 12752150694, 12725432067,
  12697896922, 12669538798, 12640350903, 12610326179, 12579457069, 12547735600, 12515153344, 12481701372, 12447370203, 12412149749,
  12376029242, 12338997183, 12301041155, 12262147752, 12222302423, 12181489272, 12139690812, 12096887601, 12053057796, 12008176487,
  11962213976, 11915775817, 11868869932, 11821482942, 11773595861, 11725216634, 11676342378, 11627063789, 11577206566, 11526850995,
  11475994065, 11424632723, 11372763873, 11320384377, 11267491054, 11214080677, 11160144072, 11105683826, 11050696570, 10995178888,
  10939127312, 10882538322, 10825402157, 10767721389, 10709492336, 10650711273, 10591374392, 10531471371, 10471004769, 10409970622,
  10348364874, 10286183417, 10223422076, 10160076608, 10096142696, 10031609026, 9966478071, 9900745294, 9834406075, 9767455714,
  9699889430, 9631790129, 9563226189, 9494016271, 9424169988, 9353667061, 9282501990, 9210684562, 9138193689, 9065023577,
  8991263344, 8916811796, 8841662754, 8765809941, 8689246919, 8611967133, 8533963905, 8455247533, 8375793855, 8295595749,
  8214645899, 8132954859, 8050496950, 7967264382, 7883267863, 7798480454, 7712951349, 7626633688, 7539499218, 7451538932,
  7362743552, 7273103582, 7182630132, 7091292291, 6999079777, 6905982050, 6811988229, 6717109626, 6621312226, 6524584174,
  6426913281, 6328321289, 6228779048, 6128221175, 6026688218, 5924153705, 5820580521, 5715994525, 5610335557, 5503639041,
  5395830581, 5286931379, 5176912643, 5065753551, 4953438192, 4839942293, 4725240377, 4609313546, 4492138165, 4373689737,
  4253944536, 4132870251, 4010462846, 3886666990, 3761450854, 3634780879, 3506621332, 3376934018, 3245679158, 3112813196,
  2978290707, 2842062352, 2704086685, 2564291842, 2422616024, 2278992204, 2133346859, 1985599300, 1835661101, 1683433702,
  1528811541, 1371663524, 1211848687, 1049204926, 883542657, 714639358, 542223369, 365962911, 185437519, 0]

private def c172_m0 : List Nat :=
[0, 114310780, 228030622, 341159197, 453696160, 565641149, 676993782, 787753661, 897920367, 1007493461,
  1116472485, 1224856959, 1332646380, 1439840223, 1546437937, 1652438947, 1757842652, 1862648423, 1966855603, 2070463504,
  2173471409, 2275878566, 2377684190, 2478887458, 2579487509, 2679483442, 2778874313, 2877659130, 2975836853, 3073406388,
  3170366586, 3266716235, 3362454055, 3457578692, 3552088709, 3645982577, 3739258660, 3831915193, 3923953543, 4015375059,
  4106181074, 4196372901, 4285952193, 4374920754, 4463279827, 4551030638, 4638174369, 4724712211, 4810645337, 4895974902,
  4980702042, 5064827852, 5148353433, 5231279869, 5313608226, 5395339552, 5476474851, 5557015083, 5636961243, 5716314362,
  5795075345, 5873245051, 5950824431, 6027814391, 6104215846, 6180029831, 6255257168, 6329898632, 6403955008, 6477427120,
  6550315717, 6622621528, 6694345264, 6765487618, 6836049264, 6906030886, 6975433151, 7044256675, 7112502057, 7180169906,
  7247260812, 7313775409, 7379714248, 7445077767, 7509866448, 7574080752, 7637721667, 7700789159, 7763283663, 7825205594,
  7886555346, 7947333292, 8007539786, 8067175161, 8126239729, 8184733747, 8242657485, 8300011193, 8356795099, 8413009409,
  8468654308, 8523729924, 8578236397, 8632173846, 8685542368, 8738342036, 8790572864, 8842234880, 8893328089, 8943852472,
  8993807987, 9043194567, 9092012121, 9140260534, 9187939625, 9235049228, 9281589153, 9327559184, 9372959078, 9417788566,
  9462047863, 9505737579, 9548857268, 9591406541, 9633384893, 9674791792, 9715626763, 9755889214, 9795578521, 9834694582,
  9873236708, 9911204177, 9948596235, 9985412095, 10021650937, 10057311906, 10092394212, 10126896929, 10160819095, 10194159712,
  10226917847, 10259092425, 10290682332, 10321686521, 10352103795, 10381933251, 10411173717, 10439823865, 10467882322, 10495347668,
  10522218437, 10548493236, 10574170500, 10599248613, 10623725908, 10647600663, 10670871232, 10693535782, 10715592420, 10737039194,
  10757874289, 10778095732, 10797701180, 10816688540, 10835055577, 10852799853, 10869919095, 10886410692, 10902272255, 10917500976,
  10932094187, 10946049067, 10959362690, 10972032055, 10984054037, 10995425381, 11006142740, 11016202650, 11025601524, 11034335657,
  11042401178, 11049794215, 11056510596, 11062545988, 11067895888, 11072555610, 11076520274, 11079784796, 11082343868, 11084191947,
  11085323237, 11085731732, 11085411043, 11084354458, 11082554913, 11080004957, 11076696711, 11072621827, 11067771430, 11062136081,
  11055705630, 11048469165, 11040414888, 11031529963, 11021800326, 11011210404, 10999742763, 10987377585, 10974091029, 10960420109,
  10946363119, 10931918328, 10917083996, 10901919962, 10886453472, 10870590105, 10854328057, 10837661241, 10820592081, 10803118718,
  10785239272, 10766951842, 10748250121, 10729136560, 10709609198, 10689666054, 10669305126, 10648519868, 10627303651, 10605663517,
  10583606593, 10561112268, 10538173683, 10514807385, 10491006483, 10466773516, 10442130173, 10417040679, 10391497890, 10365504298,
  10339067330, 10312174781, 10284824221, 10257013182, 10228739186, 10199999713, 10170797318, 10141129451, 10110988359, 10080371386,
  10049281120, 10017714872, 9985680563, 9953164810, 9920148627, 9886639952, 9852635902, 9818227170, 9783239452, 9747753031,
  9711764892, 9675271980, 9638271196, 9600759399, 9562733404, 9524189982, 9485119954, 9445525905, 9405404463, 9364752207,
  9323565667, 9281841319, 9239569397, 9196752471, 9153386855, 9109468820, 9064994553, 9019953729, 8974348903, 8928176106,
  8881431278, 8834110307, 8786209014, 8737723150, 8688648395, 8638973430, 8588700723, 8537825731, 8486343830, 8434250315,
  8381540399, 8328296983, 8274588440, 8220233426, 8165241547, 8109592518, 8053280833, 7996316274, 7938677745, 7880359447,
  7821450490, 7761849675, 7701550814, 7640547624, 7578833660, 7516402359, 7453247036, 7389377980, 7324771021, 7259419028,
  7193314677, 7126468514, 7058854850, 6990465885, 6921312318, 6851367201, 6780679716, 6709202994, 6636908768, 6563788021,
  6489831464, 6415029589, 6339393493, 6262892252, 6185515571, 6107252895, 6028093330, 5948048171, 5867083390, 5785187114,
  5702347137, 5618585184, 5533872086, 5448142442, 5361436780, 5273728607, 5184980786, 5095219154, 5004383527, 4912509304,
  4819522063, 4725442978, 4630243228, 4533901960, 4436403231, 4337722734, 4237834956, 4136720961, 4034357074, 3930718753,
  3825782226, 3719515133, 3611913385, 3502921595, 3392507872, 3280638592, 3167277949, 3052387671, 2935927892, 2817854965,
  2698123362, 2576683632, 2453494202, 2328483068, 2201588274, 2072742612, 1941872356, 1808896580, 1673726583, 1536263478,
  1396401315, 1254008521, 1108943534, 961043485, 810117764, 655942419, 498243640, 336686067, 170842072, 0]

private def c172_out : List Nat :=
[0, 114310769, 228030599, 341159163, 453696115, 565641093, 676993715, 787753583, 897920278, 1007493362,
  1116472376, 1224856840, 1332646251, 1439840083, 1546437787, 1652438787, 1757842482, 1862648243, 1966855413, 2070463305,
  2173471200, 2275878348, 2377683962, 2478887221, 2579487263, 2679483187, 2778874049, 2877658857, 2975836571, 3073406098,
  3170366288, 3266715928, 3362453740, 3457578369, 3552088378, 3645982238, 3739258313, 3831914838, 3923953180, 4015374689,
  4106180696, 4196372515, 4285951800, 4374920354, 4463279420, 4551030224, 4638173949, 4724711785, 4810644904, 4895974462,
  4980701596, 5064827399, 5148352973, 5231279402, 5313607752, 5395339072, 5476474365, 5557014591, 5636960745, 5716313858,
  5795074835, 5873244535, 5950823910, 6027813865, 6104215314, 6180029294, 6255256626, 6329898085, 6403954456, 6477426564,
  6550315156, 6622620963, 6694344695, 6765487045, 6836048686, 6906030304, 6975432565, 7044256085, 7112501463, 7180169308,
  7247260211, 7313774804, 7379713639, 7445077155, 7509865832, 7574080133, 7637721044, 7700788533, 7763283034, 7825204962,
  7886554710, 7947332653, 8007539144, 8067174516, 8126239081, 8184733096, 8242656832, 8300010538, 8356794441, 8413008749,
  8468653646, 8523729259, 8578235730, 8632173177, 8685541697, 8738341363, 8790572189, 8842234203, 8893327410, 8943851792,
  8993807305, 9043193883, 9092011435, 9140259846, 9187938935, 9235048537, 9281588461, 9327558491, 9372958384, 9417787871,
  9462047167, 9505736882, 9548856570, 9591405842, 9633384194, 9674791092, 9715626063, 9755888513, 9795577820, 9834693881,
  9873236007, 9911203476, 9948595534, 9985411394, 10021650236, 10057311205, 10092393511, 10126896228, 10160818394, 10194159011,
  10226917147, 10259091726, 10290681633, 10321685822, 10352103097, 10381932553, 10411173020, 10439823169, 10467881627, 10495346974,
  10522217744, 10548492544, 10574169809, 10599247923, 10623725219, 10647599975, 10670870545, 10693535096, 10715591735, 10737038510,
  10757873606, 10778095050, 10797700499, 10816687860, 10835054899, 10852799177, 10869918420, 10886410019, 10902271584, 10917500307,
  10932093520, 10946048401, 10959362026, 10972031393, 10984053377, 10995424723, 11006142084, 11016201996, 11025600872, 11034335007,
  11042400531, 11049793570, 11056509953, 11062545348, 11067895250, 11072554975, 11076519642, 11079784166, 11082343240, 11084191322,
  11085322614, 11085731111, 11085410424, 11084353842, 11082554300, 11080004347, 11076696104, 11072621223, 11067770829, 11062135483,
  11055705035, 11048468573, 11040414299, 11031529377, 11021799743, 11011209824, 10999742186, 10987377011, 10974090459, 10960419542,
  10946362555, 10931917767, 10917083438, 10901919407, 10886452920, 10870589556, 10854327512, 10837660699, 10820591542, 10803118182,
  10785238739, 10766951312, 10748249594, 10729136036, 10709608677, 10689665536, 10669304611, 10648519356, 10627303142, 10605663011,
  10583606090, 10561111768, 10538173186, 10514806892, 10491005993, 10466773029, 10442129690, 10417040200, 10391497414, 10365503825,
  10339066860, 10312174315, 10284823759, 10257012723, 10228738730, 10199999260, 10170796868, 10141129005, 10110987917, 10080370948,
  10049280686, 10017714442, 9985680136, 9953164387, 9920148207, 9886639536, 9852635489, 9818226760, 9783239045, 9747752627,
  9711764492, 9675271583, 9638270803, 9600759010, 9562733019, 9524189600, 9485119576, 9445525530, 9405404091, 9364751838,
  9323565301, 9281840956, 9239569038, 9196752115, 9153386502, 9109468470, 9064994207, 9019953386, 8974348563, 8928175769,
  8881430945, 8834109978, 8786208688, 8737722827, 8688648075, 8638973113, 8588700409, 8537825420, 8486343522, 8434250010,
  8381540097, 8328296685, 8274588145, 8220233134, 8165241258, 8109592233, 8053280552, 7996315996, 7938677471, 7880359177,
  7821450224, 7761849412, 7701550555, 7640547368, 7578833407, 7516402109, 7453246789, 7389377736, 7324770780, 7259418791,
  7193314444, 7126468285, 7058854624, 6990465662, 6921312098, 6851366984, 6780679502, 6709202783, 6636908560, 6563787817,
  6489831264, 6415029392, 6339393299, 6262892061, 6185515383, 6107252710, 6028093148, 5948047993, 5867083215, 5785186942,
  5702346969, 5618585020, 5533871926, 5448142286, 5361436628, 5273728458, 5184980641, 5095219012, 5004383388, 4912509168,
  4819521930, 4725442848, 4630243101, 4533901836, 4436403111, 4337722618, 4237834843, 4136720852, 4034356969, 3930718651,
  3825782127, 3719515038, 3611913294, 3502921507, 3392507787, 3280638510, 3167277870, 3052387595, 2935927820, 2817854897,
  2698123298, 2576683571, 2453494144, 2328483014, 2201588223, 2072742564, 1941872311, 1808896538, 1673726544, 1536263443,
  1396401283, 1254008492, 1108943509, 961043463, 810117746, 655942404, 498243628, 336686059, 170842068, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 379 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 249 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 70682454 71230380 1000000 tailC_130_1024 249 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 144354854302 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    144354854302 * 547926 ^ 40 ≤ 6 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 6 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 379, (runPrimalTours 379 130 1024 40 (gsInitList180 379)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 379) (b := 130) (epsP := 1024) (s_sub_b := 249) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 70682454) (bp := 71230380) (p := 547926) (q := 1000000)
    (D := 1000000000) (A := 144354854302) (B := 6) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 379 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 207) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 379 172 44000 2 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 207) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 379 172 44000 16 u130 = c172_out := by
  have ha0 : runPrimalTours 379 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 379 172 44000 16 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 379 172 44000 t u130) (show (16 : Nat) = 14 + 2 from rfl)).trans
      ((runPrimalTours_add 379 172 44000 14 2 u130).trans
        ((congrArg (runPrimalTours 379 172 44000 2) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 379 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 379 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 114310767 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 379 W14_D_FIN W14_EPS_172 (runCone 379 w14OuterCone c172_out) = 114310767 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 114310767 D24 (30166606 * 30166606) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 379 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 379 379 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 379 379 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 379, (gsSchedUQ24_180 379 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 379 w14OuterStages = (runPrimalTours 379 172 W14_EPS_172 16 (runPrimalTours 379 130 W14_EPS_PRE 40 (gsInitList180 379))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 379 w14OuterStages = (runPrimalTours 379 172 44000 16 (runPrimalTours 379 130 1024 40 (gsInitList180 379))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 16 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 379 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 379) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 379) (le_refl 379)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 379) (le_refl 379)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 114310767 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 379 W14_D_FIN W14_EPS_172
            (runCone 379 w14OuterCone (gsSchedUQ24_180 379 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 379 W14_D_FIN W14_EPS_172 (runCone 379 w14OuterCone c172_out) := hmono_n
      _ = 114310767 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((114310767 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((30166606 * 30166606 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
