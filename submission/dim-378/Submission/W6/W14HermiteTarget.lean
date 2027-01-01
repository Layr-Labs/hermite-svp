import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 378` Hermite Multiplier (`gamma = 29908287 / 1000000 = 29.908287`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x16` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `114022238` (`gamma_exact = 29.908045 <= 29.908287`).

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
def W14_GAMMA_NUM : Nat := 29908287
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
[0, 952259776, 1899467776, 2841624000, 3778728448, 4710781120, 5637782016, 6559731136, 7476628480, 8388474048,
  9295267840, 10197009856, 11093700096, 11985338560, 12871925248, 13753460160, 14629943296, 15501374656, 16367754240, 17229082048,
  18085358080, 18936582336, 19782754816, 20623875520, 21459944448, 22290961600, 23116926976, 23937840576, 24753702400, 25564512448,
  26370270720, 27170977216, 27966631936, 28757234880, 29542786048, 30323285440, 31098733056, 31869128896, 32634472960, 33394765248,
  34150005760, 34900194496, 35645331456, 36385416640, 37120450048, 37850431680, 38575361536, 39295239616, 40010065920, 40719840448,
  41424563200, 42124234176, 42818853376, 43508420800, 44192936448, 44872400320, 45546812416, 46216172736, 46880481280, 47539738048,
  48193943040, 48843096256, 49487197696, 50126247360, 50760245248, 51389191360, 52013085696, 52631928256, 53245719040, 53854458048,
  54458145280, 55056780736, 55650364416, 56238896320, 56822376448, 57400804800, 57974181376, 58542506176, 59105779200, 59664000448,
  60217169920, 60765287616, 61308353536, 61846367680, 62379330048, 62907240640, 63430099456, 63947906496, 64460661760, 64968365248,
  65471016960, 65968616896, 66461165056, 66948661440, 67431106048, 67908498880, 68380839936, 68848129216, 69310366720, 69767552448,
  70219686400, 70666768576, 71108798976, 71545777600, 71977704448, 72404579520, 72826402816, 73243174336, 73654894080, 74061562048,
  74463178240, 74859742656, 75251255296, 75637716160, 76019125248, 76395482560, 76766788096, 77133041856, 77494243840, 77850394048,
  78201492480, 78547539136, 78888534016, 79224477120, 79555368448, 79881208000, 80201995776, 80517731776, 80828416000, 81134048448,
  81434629120, 81730158016, 82020635136, 82306060480, 82586434048, 82861755840, 83132025856, 83397244096, 83657410560, 83912525248,
  84162588160, 84407599296, 84647558656, 84882466240, 85112322048, 85337126080, 85556878336, 85771578816, 85981227520, 86185824448,
  86385369600, 86579862976, 86769304576, 86953694400, 87133032448, 87307318720, 87476553216, 87640735936, 87799866880, 87953946048,
  88102973440, 88246949056, 88385872896, 88519744960, 88648565248, 88772333760, 88891050496, 89004715456, 89113328640, 89216890048,
  89315399680, 89408857536, 89497263616, 89580617920, 89658920448, 89732171200, 89800370176, 89863517376, 89921612800, 89974656448,
  90022648320, 90065588416, 90103476736, 90136313280, 90164098048, 90186831040, 90204512256, 90217141696, 90224719360, 90227245248,
  90224719360, 90217141696, 90204512256, 90186831040, 90164098048, 90136313280, 90103476736, 90065588416, 90022648320, 89974656448,
  89921612800, 89863517376, 89800370176, 89732171200, 89658920448, 89580617920, 89497263616, 89408857536, 89315399680, 89216890048,
  89113328640, 89004715456, 88891050496, 88772333760, 88648565248, 88519744960, 88385872896, 88246949056, 88102973440, 87953946048,
  87799866880, 87640735936, 87476553216, 87307318720, 87133032448, 86953694400, 86769304576, 86579862976, 86385369600, 86185824448,
  85981227520, 85771578816, 85556878336, 85337126080, 85112322048, 84882466240, 84647558656, 84407599296, 84162588160, 83912525248,
  83657410560, 83397244096, 83132025856, 82861755840, 82586434048, 82306060480, 82020635136, 81730158016, 81434629120, 81134048448,
  80828416000, 80517731776, 80201995776, 79881208000, 79555368448, 79224477120, 78888534016, 78547539136, 78201492480, 77850394048,
  77494243840, 77133041856, 76766788096, 76395482560, 76019125248, 75637716160, 75251255296, 74859742656, 74463178240, 74061562048,
  73654894080, 73243174336, 72826402816, 72404579520, 71977704448, 71545777600, 71108798976, 70666768576, 70219686400, 69767552448,
  69310366720, 68848129216, 68380839936, 67908498880, 67431106048, 66948661440, 66461165056, 65968616896, 65471016960, 64968365248,
  64460661760, 63947906496, 63430099456, 62907240640, 62379330048, 61846367680, 61308353536, 60765287616, 60217169920, 59664000448,
  59105779200, 58542506176, 57974181376, 57400804800, 56822376448, 56238896320, 55650364416, 55056780736, 54458145280, 53854458048,
  53245719040, 52631928256, 52013085696, 51389191360, 50760245248, 50126247360, 49487197696, 48843096256, 48193943040, 47539738048,
  46880481280, 46216172736, 45546812416, 44872400320, 44192936448, 43508420800, 42818853376, 42124234176, 41424563200, 40719840448,
  40010065920, 39295239616, 38575361536, 37850431680, 37120450048, 36385416640, 35645331456, 34900194496, 34150005760, 33394765248,
  32634472960, 31869128896, 31098733056, 30323285440, 29542786048, 28757234880, 27966631936, 27170977216, 26370270720, 25564512448,
  24753702400, 23937840576, 23116926976, 22290961600, 21459944448, 20623875520, 19782754816, 18936582336, 18085358080, 17229082048,
  16367754240, 15501374656, 14629943296, 13753460160, 12871925248, 11985338560, 11093700096, 10197009856, 9295267840, 8388474048,
  7476628480, 6559731136, 5637782016, 4710781120, 3778728448, 2841624000, 1899467776, 952259776, 0]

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
[0, 137140421, 273558434, 409253990, 544227054, 678477604, 812005630, 944811134, 1076894129, 1208254641,
  1338892705, 1468808369, 1598001689, 1726472731, 1854221571, 1981248295, 2107552996, 2233135776, 2357996745, 2482136020,
  2605553726, 2728249995, 2850224965, 2971478781, 3092011594, 3211823559, 3330914837, 3449285594, 3566936000, 3683866230,
  3800076461, 3915566875, 4030337661, 4144389022, 4257721160, 4370334281, 4482228590, 4593404293, 4703861596, 4813600706,
  4922621827, 5030925169, 5138510940, 5245379346, 5351530590, 5456964873, 5561682393, 5665683345, 5768967920, 5871536305,
  5973388683, 6074525232, 6174946126, 6274651533, 6373641615, 6471916528, 6569476422, 6666321443, 6762451731, 6857867416,
  6952568621, 7046555459, 7139828034, 7232386442, 7324230767, 7415361084, 7505777456, 7595479934, 7684468558, 7772743356,
  7860304343, 7947151518, 8033284870, 8118704374, 8203409986, 8287401649, 8370679289, 8453242813, 8535092114, 8616227063,
  8696647516, 8776353306, 8855344247, 8933620132, 9011180732, 9088025796, 9164155048, 9239568188, 9314264890, 9388244802,
  9461507545, 9534052710, 9605879859, 9676988525, 9747378207, 9817048371, 9885998449, 9954227833, 10021735880, 10088521904,
  10154585179, 10219924934, 10284540351, 10348430565, 10411594659, 10474031662, 10535740546, 10596720222, 10656969535, 10716487264,
  10775272112, 10833322705, 10890637584, 10947215197, 11003053893, 11058151912, 11112507371, 11166118254, 11218982391, 11271097438,
  11322460841, 11373074722, 11422941249, 11472062470, 11520440272, 11568076587, 11614973311, 11661133023, 11706556941, 11751246892,
  11795204665, 11838432012, 11880930648, 11922702251, 11963748460, 12004070878, 12043671025, 12082550428, 12120710578, 12158152928,
  12194878892, 12230889846, 12266187082, 12300771901, 12334645565, 12367809299, 12400264287, 12432011627, 12463052427, 12493387757,
  12523018646, 12551946084, 12580171022, 12607694370, 12634516999, 12660639685, 12686063218, 12710788347, 12734815779, 12758146180,
  12780780174, 12802719018, 12823964484, 12844516938, 12864376815, 12883544392, 12902019900, 12919803645, 12936895768, 12953296365,
  12969006215, 12984025314, 12998353610, 13011991003, 13024937345, 13037192438, 13048756034, 13059627967, 13069807886, 13079295387,
  13088090014, 13096191396, 13103598966, 13110312102, 13116330270, 13121652732, 13126279133, 13130208763, 13133440698, 13135973952,
  13137807477, 13138940157, 13139370973, 13139098674, 13138121941, 13136439383, 13134049537, 13130951037, 13127142266, 13122621530,
  13117387052, 13111437238, 13104770280, 13097383882, 13089276078, 13080444713, 13070887363, 13060601821, 13049585436, 13037835848,
  13025350143, 13012125594, 12998159273, 12983448113, 12967988950, 12951778456, 12934813134, 12917089368, 12898603387, 12879351262,
  12859328912, 12838532037, 12816956341, 12794597134, 12771449518, 12747508374, 12722768349, 12697223835, 12670868962, 12643697571,
  12615703201, 12586879060, 12557218090, 12526712734, 12495355019, 12463136517, 12430048299, 12396080884, 12361224184, 12325467431,
  12288799126, 12251206852, 12212677203, 12173195628, 12132746231, 12091311525, 12048872068, 12005406017, 11960888462, 11915289705,
  11869215300, 11822673169, 11775649933, 11728126607, 11680111134, 11631600632, 11582685797, 11533192328, 11483200511, 11432707335,
  11381709747, 11330204651, 11278188909, 11225659340, 11172612717, 11119039866, 11064943374, 11010319872, 10955165944, 10899478122,
  10843252886, 10786480475, 10729163461, 10671298162, 10612880853, 10553907726, 10494368459, 10434265611, 10373595218, 10312353224,
  10250535521, 10188137934, 10125156220, 10061586062, 9997416146, 9932648946, 9867279923, 9801304458, 9734717851, 9667515321,
  9599779774, 9531579588, 9462733424, 9393250895, 9323111722, 9252310405, 9180856731, 9108729612, 9035923254, 8962526775,
  8888438981, 8813653693, 8738164634, 8661965366, 8585049334, 8507409860, 8429057242, 8349967318, 8270132966, 8189546870,
  8108219584, 8026125429, 7943256615, 7859623850, 7775200195, 7690034844, 7604080938, 7517310222, 7429713690, 7341282064,
  7252005848, 7161896152, 7070922065, 6979073305, 6886339332, 6792709265, 6698194416, 6602760770, 6506396472, 6409089333,
  6310861095, 6211682608, 6111488489, 6010319286, 5908148527, 5804939097, 5700716855, 5595421641, 5489088879, 5381644173,
  5273108725, 5163453743, 5052658405, 4940706800, 4827574655, 4713236493, 4597673416, 4480861790, 4362777116, 4243395669,
  4122685138, 4000641487, 3877209385, 3752357003, 3626050782, 3498254989, 3368931429, 3238040323, 3105538115, 2971379380,
  2835514779, 2697902866, 2558471777, 2417159713, 2273899647, 2128618056, 1981234251, 1831659806, 1679796161, 1525537754,
  1368753491, 1209302408, 1047022401, 881723886, 713184341, 541132106, 365235402, 185073764, 0]

private def eVec130 : List Nat :=
[0, 13940225, 27790980, 41551759, 55222067, 68801423, 82289356, 95685411, 108989145, 122200125,
  135317932, 148342158, 161272408, 174108297, 186849453, 199495514, 212046130, 224500962, 236859682, 249121972,
  261287525, 273356044, 285327244, 297200847, 308976587, 320654210, 332233467, 343714122, 355095947, 366378725,
  377562245, 388646309, 399630726, 410515313, 421299897, 431984313, 442568404, 453052024, 463435031, 473717294,
  483898689, 493979101, 503958421, 513836549, 523613392, 533288864, 542862886, 552335389, 561706308, 570975586,
  580143172, 589209024, 598173106, 607035386, 615795842, 624454456, 633011217, 641466122, 649819170, 658070370,
  666219735, 674267285, 682213043, 690057041, 697799315, 705439905, 712978861, 720416232, 727752077, 734986459,
  742119445, 749151107, 756081524, 762910776, 769638952, 776266144, 782792446, 789217960, 795542791, 801767049,
  807890847, 813914303, 819837539, 825660682, 831383861, 837007211, 842530869, 847954977, 853279681, 858505130,
  863631476, 868658875, 873587487, 878417475, 883149006, 887782249, 892317377, 896754565, 901093994, 905335845,
  909480304, 913527558, 917477798, 921331218, 925088015, 928748388, 932312538, 935780671, 939152993, 942429713,
  945611044, 948697200, 951688398, 954584856, 957386797, 960094442, 962708019, 965227754, 967653878, 969986622,
  972226220, 974373389, 976428839, 978393276, 980267400, 982051906, 983747483, 985354816, 986874582, 988307457,
  989654107, 990915197, 992091384, 993183322, 994191659, 995117037, 995960095, 996721466, 997401779, 998001657,
  998521718, 998962578, 999324844, 999609122, 999816011, 999946107, 1000000000, 999978277, 999881519, 999710304,
  999465204, 999146788, 998755619, 998292257, 997757258, 997151172, 996474547, 995727925, 994911844, 994026839,
  993073440, 992052172, 990963559, 989808119, 988586364, 987298805, 985945950, 984528298, 983046350, 981500600,
  979891539, 978219653, 976485426, 974689337, 972831862, 970913474, 968934641, 966895828, 964797497, 962640104,
  960424105, 958149951, 955818088, 953428960, 950983009, 948480671, 945922380, 943308566, 940639657, 937916076,
  935138244, 932306578, 929421492, 926483397, 923492701, 920449809, 917355122, 914209038, 911011953, 907764259,
  904466346, 901118600, 897721403, 894275137, 890780179, 887236904, 883645682, 880006884, 876320874, 872588017,
  868808672, 864983197, 861111947, 857195274, 853233528, 849227055, 845176199, 841081301, 836942701, 832760735,
  828535735, 824268034, 819957960, 815605838, 811211992, 806776743, 802300410, 797783308, 793225752, 788628051,
  783990516, 779313452, 774597164, 769841954, 765048120, 760215959, 755345768, 750437838, 745492459, 740509919,
  735490506, 730434501, 725342187, 720213842, 715049745, 709850169, 704615389, 699345674, 694041294, 688702515,
  683363736, 678024957, 672686178, 667347399, 662008620, 656669841, 651331062, 645992283, 640653504, 635314725,
  629975946, 624637167, 619298388, 613959609, 608620830, 603282051, 597943272, 592604493, 587265714, 581926935,
  576588156, 571249377, 565910598, 560571819, 555233040, 549894261, 544555482, 539216703, 533877924, 528539145,
  523200366, 517861587, 512522808, 507184029, 501845250, 496506471, 491167692, 485828913, 480490134, 475151355,
  469812576, 464473797, 459135018, 453796239, 448457460, 443118681, 437779902, 432441123, 427102344, 421763565,
  416424786, 411086007, 405747228, 400408449, 395069670, 389730891, 384392112, 379053333, 373714554, 368375775,
  363036996, 357698217, 352359438, 347020659, 341681880, 336343101, 331004322, 325665543, 320326764, 314987985,
  309649206, 304310427, 298971648, 293632869, 288294090, 282955311, 277616532, 272277753, 266938974, 261600195,
  256261416, 250922637, 245583858, 240245079, 234906300, 229567521, 224228742, 218889963, 213551184, 208212405,
  202873626, 197534847, 192196068, 186857289, 181518510, 176179731, 170840952, 165502173, 160163394, 154824615,
  149485836, 144147057, 138808278, 133469499, 128130720, 122791940, 117453160, 112114380, 106775600, 101436820,
  96098040, 90759260, 85420480, 80081700, 74742920, 69404140, 64065360, 58726580, 53387800, 48049020,
  42710240, 37371460, 32032680, 26693900, 21355120, 16016340, 10677560, 5338780, 0]

private def u130 : List Nat :=
[0, 137140422, 273558435, 409253991, 544227055, 678477605, 812005631, 944811135, 1076894130, 1208254642,
  1338892706, 1468808370, 1598001690, 1726472732, 1854221572, 1981248296, 2107552998, 2233135778, 2357996747, 2482136022,
  2605553728, 2728249997, 2850224967, 2971478783, 3092011596, 3211823561, 3330914839, 3449285596, 3566936002, 3683866232,
  3800076463, 3915566877, 4030337663, 4144389025, 4257721163, 4370334284, 4482228593, 4593404296, 4703861599, 4813600709,
  4922621830, 5030925172, 5138510943, 5245379349, 5351530593, 5456964876, 5561682396, 5665683348, 5768967923, 5871536308,
  5973388686, 6074525235, 6174946129, 6274651537, 6373641619, 6471916532, 6569476426, 6666321447, 6762451735, 6857867420,
  6952568625, 7046555463, 7139828038, 7232386446, 7324230771, 7415361088, 7505777460, 7595479938, 7684468562, 7772743360,
  7860304347, 7947151522, 8033284874, 8118704378, 8203409990, 8287401653, 8370679293, 8453242817, 8535092118, 8616227068,
  8696647521, 8776353311, 8855344252, 8933620137, 9011180737, 9088025801, 9164155053, 9239568193, 9314264895, 9388244807,
  9461507550, 9534052715, 9605879864, 9676988530, 9747378212, 9817048376, 9885998454, 9954227838, 10021735885, 10088521909,
  10154585184, 10219924939, 10284540356, 10348430570, 10411594664, 10474031667, 10535740551, 10596720227, 10656969540, 10716487269,
  10775272117, 10833322710, 10890637589, 10947215202, 11003053898, 11058151917, 11112507376, 11166118259, 11218982396, 11271097443,
  11322460846, 11373074727, 11422941254, 11472062475, 11520440277, 11568076592, 11614973316, 11661133028, 11706556946, 11751246897,
  11795204670, 11838432017, 11880930653, 11922702256, 11963748465, 12004070883, 12043671030, 12082550433, 12120710583, 12158152933,
  12194878897, 12230889851, 12266187087, 12300771906, 12334645570, 12367809304, 12400264292, 12432011632, 12463052432, 12493387762,
  12523018651, 12551946089, 12580171027, 12607694375, 12634517004, 12660639690, 12686063223, 12710788352, 12734815784, 12758146185,
  12780780179, 12802719023, 12823964489, 12844516943, 12864376820, 12883544397, 12902019905, 12919803650, 12936895773, 12953296370,
  12969006220, 12984025319, 12998353615, 13011991008, 13024937350, 13037192443, 13048756039, 13059627972, 13069807891, 13079295392,
  13088090019, 13096191401, 13103598971, 13110312107, 13116330275, 13121652737, 13126279138, 13130208768, 13133440703, 13135973957,
  13137807482, 13138940162, 13139370978, 13139098679, 13138121946, 13136439388, 13134049542, 13130951042, 13127142271, 13122621535,
  13117387057, 13111437243, 13104770285, 13097383887, 13089276083, 13080444718, 13070887368, 13060601826, 13049585441, 13037835853,
  13025350148, 13012125599, 12998159278, 12983448118, 12967988955, 12951778461, 12934813139, 12917089373, 12898603392, 12879351267,
  12859328917, 12838532042, 12816956346, 12794597139, 12771449523, 12747508379, 12722768354, 12697223839, 12670868966, 12643697575,
  12615703205, 12586879064, 12557218094, 12526712738, 12495355023, 12463136521, 12430048303, 12396080888, 12361224188, 12325467435,
  12288799130, 12251206856, 12212677207, 12173195632, 12132746235, 12091311529, 12048872072, 12005406021, 11960888466, 11915289709,
  11869215304, 11822673173, 11775649937, 11728126611, 11680111138, 11631600636, 11582685801, 11533192332, 11483200515, 11432707339,
  11381709751, 11330204655, 11278188913, 11225659344, 11172612721, 11119039870, 11064943377, 11010319875, 10955165947, 10899478125,
  10843252889, 10786480478, 10729163464, 10671298165, 10612880856, 10553907729, 10494368462, 10434265614, 10373595221, 10312353227,
  10250535524, 10188137937, 10125156223, 10061586065, 9997416149, 9932648949, 9867279926, 9801304461, 9734717854, 9667515324,
  9599779777, 9531579591, 9462733427, 9393250898, 9323111725, 9252310408, 9180856734, 9108729615, 9035923257, 8962526778,
  8888438984, 8813653696, 8738164637, 8661965369, 8585049336, 8507409862, 8429057244, 8349967320, 8270132968, 8189546872,
  8108219586, 8026125431, 7943256617, 7859623852, 7775200197, 7690034846, 7604080940, 7517310224, 7429713692, 7341282066,
  7252005850, 7161896154, 7070922067, 6979073307, 6886339334, 6792709267, 6698194418, 6602760772, 6506396474, 6409089335,
  6310861097, 6211682610, 6111488491, 6010319288, 5908148529, 5804939099, 5700716857, 5595421643, 5489088881, 5381644175,
  5273108727, 5163453744, 5052658406, 4940706801, 4827574656, 4713236494, 4597673417, 4480861791, 4362777117, 4243395670,
  4122685139, 4000641488, 3877209386, 3752357004, 3626050783, 3498254990, 3368931430, 3238040324, 3105538116, 2971379381,
  2835514780, 2697902867, 2558471778, 2417159714, 2273899648, 2128618057, 1981234252, 1831659807, 1679796162, 1525537755,
  1368753492, 1209302409, 1047022402, 881723887, 713184342, 541132107, 365235403, 185073765, 0]

private def c172_m0 : List Nat :=
[0, 114022250, 227453233, 340292605, 452540002, 564195044, 675257332, 785726447, 895601950, 1004883383,
  1113570266, 1221662096, 1329158347, 1436058470, 1542361889, 1648068003, 1753176183, 1857685771, 1961596081, 2064906394,
  2167615960, 2269723992, 2371229669, 2472132129, 2572430471, 2672123750, 2771210975, 2869691106, 2967563050, 3064825657,
  3161477715, 3257517944, 3352944990, 3447757416, 3541953693, 3635532185, 3728491127, 3820831886, 3912555811, 4003664234,
  4094158469, 4184040170, 4273311140, 4361972622, 4450025842, 4537471982, 4624312233, 4710547768, 4796179742, 4881209291,
  4965637509, 5049465499, 5132694343, 5215325108, 5297358843, 5378796551, 5459639192, 5539887761, 5619543289, 5698606681,
  5777078796, 5854960585, 5932252954, 6008956818, 6085073212, 6160602958, 6235546831, 6309905616, 6383680138, 6456871144,
  6529479364, 6601505509, 6672950272, 6743814327, 6814098358, 6883803032, 6952928965, 7021476756, 7089447014, 7156840330,
  7223657336, 7289898584, 7355564512, 7420655602, 7485172316, 7549115640, 7612485542, 7675282456, 7737506796, 7799158957,
  7860239312, 7920748215, 7980685999, 8040052976, 8098849403, 8157075551, 8214731668, 8271817983, 8328334703, 8384282012,
  8439660037, 8494468919, 8548708777, 8602379708, 8655481786, 8708015023, 8759979448, 8811375066, 8862201859, 8912459783,
  8962148772, 9011268735, 9059819557, 9107801057, 9155213070, 9202055405, 9248327845, 9294030149, 9339162047, 9383723753,
  9427715879, 9471137977, 9513989659, 9556270421, 9597979729, 9639117110, 9679681970, 9719673687, 9759092158, 9797936693,
  9836206571, 9873901039, 9911019309, 9947560560, 9983523938, 10018908653, 10053713780, 10087938356, 10121581382, 10154641927,
  10187118915, 10219011231, 10250317829, 10281037513, 10311169378, 10340712254, 10369664812, 10398025678, 10425793434, 10452966613,
  10479543822, 10505523496, 10530904019, 10555683723, 10579860887, 10603433866, 10626400825, 10648759872, 10670509055, 10691646560,
  10712170412, 10732078270, 10751368040, 10770037487, 10788084173, 10805505825, 10822299832, 10838463805, 10853994936, 10868890557,
  10883147846, 10896763879, 10909735654, 10922060046, 10933733800, 10944753569, 10955115889, 10964817173, 10973853716, 10982221647,
  10989917094, 10996935885, 11003273687, 11008925997, 11013888129, 11018155203, 11021722135, 11024583616, 11026734105, 11028167804,
  11028878708, 11028860428, 11028106252, 11026609117, 11024361570, 11021355734, 11017583260, 11013035273, 11007702334, 11001574293,
  10994640237, 10986888370, 10978305855, 10968878628, 10958591115, 10947425883, 10935363114, 10922378968, 10909010457, 10895255877,
  10881113496, 10866581574, 10851719950, 10836555870, 10820994912, 10805035274, 10788670868, 10771904118, 10754733165, 10737156128,
  10719171108, 10700771796, 10681960644, 10662735692, 10643094957, 10623036438, 10602553590, 10581639782, 10560302058, 10538547544,
  10516355628, 10493719453, 10470655565, 10447157073, 10423226515, 10398885582, 10374098498, 10348858119, 10323166937, 10297032379,
  10270442240, 10243394090, 10215885461, 10187913875, 10159476812, 10130576826, 10101211369, 10071372687, 10041058124, 10010270268,
  9979006430, 9947274531, 9915061188, 9882347415, 9849141150, 9815439510, 9781333187, 9746647878, 9711463867, 9675778138,
  9639587636, 9602889262, 9565679875, 9527956290, 9489715278, 9450947660, 9411656021, 9371836988, 9331487142, 9290603011,
  9249181072, 9207211560, 9164697043, 9121633836, 9078018210, 9033846353, 8989107938, 8943805521, 8897935134, 8851492716,
  8804474155, 8756875271, 8708691817, 8659919472, 8610546916, 8560576619, 8510004037, 8458824546, 8407033441, 8354625935,
  8301684929, 8248278796, 8194226191, 8139536722, 8084190103, 8028180828, 7971518678, 7914182559, 7856166671, 7797560124,
  7738261719, 7678265268, 7617564488, 7556152934, 7494024043, 7431171129, 7367604483, 7303299933, 7238250350, 7172448409,
  7105904656, 7038593402, 6970506847, 6901655689, 6832012981, 6761627906, 6690453593, 6618461777, 6545643440, 6471989293,
  6397489828, 6322156142, 6245957310, 6168883039, 6090922773, 6012065617, 5932322868, 5851660496, 5770066629, 5687529062,
  5604069519, 5519658831, 5434231597, 5347828345, 5260422582, 5171977171, 5082517949, 4991984731, 4900412917, 4807728086,
  4713951410, 4619054070, 4523015211, 4425818892, 4327440805, 4227855437, 4127043852, 4024982375, 3921646463, 3817012346,
  3711047663, 3603748325, 3495058944, 3384947630, 3273380759, 3160322526, 3045734657, 2929577288, 2811806771, 2692377578,
  2571240257, 2448353237, 2323644513, 2197052128, 2068508876, 1937941029, 1805267663, 1670400076, 1533239381, 1393679627,
  1251589243, 1106826666, 959229026, 808605715, 654732779, 497336410, 336081247, 170539662, 0]

private def c172_out : List Nat :=
[0, 114022239, 227453212, 340292573, 452539960, 564194992, 675257269, 785726374, 895601867, 1004883290,
  1113570163, 1221661983, 1329158225, 1436058338, 1542361747, 1648067851, 1753176021, 1857685600, 1961595901, 2064906205,
  2167615762, 2269723786, 2371229454, 2472131906, 2572430240, 2672123511, 2771210728, 2869690851, 2967562787, 3064825386,
  3161477436, 3257517657, 3352944695, 3447757114, 3541953384, 3635531868, 3728490802, 3820831553, 3912555471, 4003663887,
  4094158115, 4184039809, 4273310772, 4361972247, 4450025460, 4537471594, 4624311839, 4710547368, 4796179335, 4881208878,
  4965637090, 5049465074, 5132693913, 5215324673, 5297358402, 5378796104, 5459638740, 5539887304, 5619542827, 5698606213,
  5777078323, 5854960107, 5932252471, 6008956330, 6085072719, 6160602460, 6235546328, 6309905109, 6383679626, 6456870628,
  6529478844, 6601504985, 6672949744, 6743813795, 6814097822, 6883802492, 6952928422, 7021476209, 7089446463, 7156839775,
  7223656778, 7289898023, 7355563948, 7420655035, 7485171745, 7549115066, 7612484964, 7675281875, 7737506212, 7799158370,
  7860238722, 7920747622, 7980685403, 8040052377, 8098848801, 8157074946, 8214731061, 8271817374, 8328334091, 8384281398,
  8439659421, 8494468301, 8548708157, 8602379086, 8655481162, 8708014398, 8759978822, 8811374439, 8862201230, 8912459153,
  8962148141, 9011268103, 9059818924, 9107800423, 9155212434, 9202054768, 9248327207, 9294029509, 9339161406, 9383723111,
  9427715236, 9471137333, 9513989014, 9556269775, 9597979082, 9639116462, 9679681322, 9719673038, 9759091508, 9797936043,
  9836205921, 9873900388, 9911018658, 9947559909, 9983523287, 10018908002, 10053713129, 10087937705, 10121580731, 10154641276,
  10187118264, 10219010580, 10250317179, 10281036863, 10311168729, 10340711605, 10369664163, 10398025030, 10425792787, 10452965967,
  10479543177, 10505522851, 10530903375, 10555683080, 10579860245, 10603433225, 10626400185, 10648759233, 10670508417, 10691645923,
  10712169776, 10732077635, 10751367406, 10770036854, 10788083541, 10805505194, 10822299202, 10838463177, 10853994310, 10868889932,
  10883147223, 10896763257, 10909735033, 10922059427, 10933733182, 10944752953, 10955115275, 10964816561, 10973853106, 10982221039,
  10989916488, 10996935281, 11003273085, 11008925397, 11013887531, 11018154607, 11021721541, 11024583025, 11026733516, 11028167218,
  11028878125, 11028859848, 11028105675, 11026608542, 11024360998, 11021355164, 11017582692, 11013034707, 11007701770, 11001573732,
  10994639679, 10986887815, 10978305303, 10968878079, 10958590569, 10947425340, 10935362574, 10922378431, 10909009923, 10895255346,
  10881112968, 10866581049, 10851719428, 10836555351, 10820994396, 10805034761, 10788670358, 10771903611, 10754732661, 10737155627,
  10719170610, 10700771302, 10681960154, 10662735205, 10643094473, 10623035957, 10602553112, 10581639308, 10560301587, 10538547076,
  10516355164, 10493718992, 10470655107, 10447156618, 10423226064, 10398885134, 10374098053, 10348857677, 10323166498, 10297031943,
  10270441807, 10243393660, 10215885034, 10187913451, 10159476391, 10130576409, 10101210955, 10071372276, 10041057716, 10010269863,
  9979006028, 9947274132, 9915060792, 9882347022, 9849140760, 9815439123, 9781332803, 9746647497, 9711463489, 9675777763,
  9639587264, 9602888893, 9565679509, 9527955927, 9489714918, 9450947303, 9411655667, 9371836638, 9331486795, 9290602667,
  9249180732, 9207211223, 9164696709, 9121633506, 9078017883, 9033846029, 8989107617, 8943805203, 8897934819, 8851492404,
  8804473846, 8756874966, 8708691515, 8659919173, 8610546621, 8560576327, 8510003748, 8458824260, 8407033158, 8354625655,
  8301684652, 8248278522, 8194225920, 8139536454, 8084189838, 8028180566, 7971518419, 7914182303, 7856166418, 7797559874,
  7738261472, 7678265024, 7617564247, 7556152696, 7494023808, 7431170897, 7367604254, 7303299708, 7238250128, 7172448190,
  7105904440, 7038593189, 6970506637, 6901655483, 6832012778, 6761627706, 6690453397, 6618461584, 6545643250, 6471989106,
  6397489644, 6322155961, 6245957133, 6168882865, 6090922602, 6012065449, 5932322703, 5851660335, 5770066472, 5687528908,
  5604069368, 5519658683, 5434231452, 5347828203, 5260422443, 5171977035, 5082517816, 4991984602, 4900412791, 4807727963,
  4713951291, 4619053954, 4523015098, 4425818782, 4327440698, 4227855333, 4127043751, 4024982277, 3921646369, 3817012255,
  3711047575, 3603748240, 3495058862, 3384947552, 3273380684, 3160322454, 3045734588, 2929577222, 2811806708, 2692377518,
  2571240201, 2448353184, 2323644463, 2197052082, 2068508833, 1937940990, 1805267627, 1670400043, 1533239351, 1393679600,
  1251589219, 1106826645, 959229008, 808605700, 654732767, 497336401, 336081241, 170539659, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 378 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 248 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 70449867 70995990 1000000 tailC_130_1024 248 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 143700622989 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    143700622989 * 546123 ^ 40 ≤ 5 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 5 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 378, (runPrimalTours 378 130 1024 40 (gsInitList180 378)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 378) (b := 130) (epsP := 1024) (s_sub_b := 248) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 70449867) (bp := 70995990) (p := 546123) (q := 1000000)
    (D := 1000000000) (A := 143700622989) (B := 5) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 378 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 206) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 378 172 44000 2 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 206) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 378 172 44000 16 u130 = c172_out := by
  have ha0 : runPrimalTours 378 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 378 172 44000 16 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 378 172 44000 t u130) (show (16 : Nat) = 14 + 2 from rfl)).trans
      ((runPrimalTours_add 378 172 44000 14 2 u130).trans
        ((congrArg (runPrimalTours 378 172 44000 2) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 378 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 378 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 114022238 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 378 W14_D_FIN W14_EPS_172 (runCone 378 w14OuterCone c172_out) = 114022238 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 114022238 D24 (29908287 * 29908287) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 378 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 378 378 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 378 378 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 378, (gsSchedUQ24_180 378 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 378 w14OuterStages = (runPrimalTours 378 172 W14_EPS_172 16 (runPrimalTours 378 130 W14_EPS_PRE 40 (gsInitList180 378))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 378 w14OuterStages = (runPrimalTours 378 172 44000 16 (runPrimalTours 378 130 1024 40 (gsInitList180 378))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 16 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 378 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 378) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 378) (le_refl 378)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 378) (le_refl 378)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 114022238 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 378 W14_D_FIN W14_EPS_172
            (runCone 378 w14OuterCone (gsSchedUQ24_180 378 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 378 W14_D_FIN W14_EPS_172 (runCone 378 w14OuterCone c172_out) := hmono_n
      _ = 114022238 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((114022238 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((29908287 * 29908287 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
