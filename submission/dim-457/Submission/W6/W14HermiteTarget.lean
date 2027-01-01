import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 457` Hermite Multiplier (`gamma = 588555 / 10000 = 58.855500`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x23` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `136737141` (`gamma_exact = 58.855445 <= 58.855500`).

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
def W14_GAMMA_NUM : Nat := 588555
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
[0, 1151804928, 2298558080, 3440259456, 4576909056, 5708506880, 6835052928, 7956547200, 9072989696, 10184380416,
  11290719360, 12392006528, 13488241920, 14579425536, 15665557376, 16746637440, 17822665728, 18893642240, 19959566976, 21020439936,
  22076261120, 23127030528, 24172748160, 25213414016, 26249028096, 27279590400, 28305100928, 29325559680, 30340966656, 31351321856,
  32356625280, 33356876928, 34352076800, 35342224896, 36327321216, 37307365760, 38282358528, 39252299520, 40217188736, 41177026176,
  42131811840, 43081545728, 44026227840, 44965858176, 45900436736, 46829963520, 47754438528, 48673861760, 49588233216, 50497552896,
  51401820800, 52301036928, 53195201280, 54084313856, 54968374656, 55847383680, 56721340928, 57590246400, 58454100096, 59312902016,
  60166652160, 61015350528, 61858997120, 62697591936, 63531134976, 64359626240, 65183065728, 66001453440, 66814789376, 67623073536,
  68426305920, 69224486528, 70017615360, 70805692416, 71588717696, 72366691200, 73139612928, 73907482880, 74670301056, 75428067456,
  76180782080, 76928444928, 77671056000, 78408615296, 79141122816, 79868578560, 80590982528, 81308334720, 82020635136, 82727883776,
  83430080640, 84127225728, 84819319040, 85506360576, 86188350336, 86865288320, 87537174528, 88204008960, 88865791616, 89522522496,
  90174201600, 90820828928, 91462404480, 92098928256, 92730400256, 93356820480, 93978188928, 94594505600, 95205770496, 95811983616,
  96413144960, 97009254528, 97600312320, 98186318336, 98767272576, 99343175040, 99914025728, 100479824640, 101040571776, 101596267136,
  102146910720, 102692502528, 103233042560, 103768530816, 104298967296, 104824352000, 105344684928, 105859966080, 106370195456, 106875373056,
  107375498880, 107870572928, 108360595200, 108845565696, 109325484416, 109800351360, 110270166528, 110734929920, 111194641536, 111649301376,
  112098909440, 112543465728, 112982970240, 113417422976, 113846823936, 114271173120, 114690470528, 115104716160, 115513910016, 115918052096,
  116317142400, 116711180928, 117100167680, 117484102656, 117862985856, 118236817280, 118605596928, 118969324800, 119328000896, 119681625216,
  120030197760, 120373718528, 120712187520, 121045604736, 121373970176, 121697283840, 122015545728, 122328755840, 122636914176, 122940020736,
  123238075520, 123531078528, 123819029760, 124101929216, 124379776896, 124652572800, 124920316928, 125183009280, 125440649856, 125693238656,
  125940775680, 126183260928, 126420694400, 126653076096, 126880406016, 127102684160, 127319910528, 127532085120, 127739207936, 127941278976,
  128138298240, 128330265728, 128517181440, 128699045376, 128875857536, 129047617920, 129214326528, 129375983360, 129532588416, 129684141696,
  129830643200, 129972092928, 130108490880, 130239837056, 130366131456, 130487374080, 130603564928, 130714704000, 130820791296, 130921826816,
  131017810560, 131108742528, 131194622720, 131275451136, 131351227776, 131421952640, 131487625728, 131548247040, 131603816576, 131654334336,
  131699800320, 131740214528, 131775576960, 131805887616, 131831146496, 131851353600, 131866508928, 131876612480, 131881664256, 131881664256,
  131876612480, 131866508928, 131851353600, 131831146496, 131805887616, 131775576960, 131740214528, 131699800320, 131654334336, 131603816576,
  131548247040, 131487625728, 131421952640, 131351227776, 131275451136, 131194622720, 131108742528, 131017810560, 130921826816, 130820791296,
  130714704000, 130603564928, 130487374080, 130366131456, 130239837056, 130108490880, 129972092928, 129830643200, 129684141696, 129532588416,
  129375983360, 129214326528, 129047617920, 128875857536, 128699045376, 128517181440, 128330265728, 128138298240, 127941278976, 127739207936,
  127532085120, 127319910528, 127102684160, 126880406016, 126653076096, 126420694400, 126183260928, 125940775680, 125693238656, 125440649856,
  125183009280, 124920316928, 124652572800, 124379776896, 124101929216, 123819029760, 123531078528, 123238075520, 122940020736, 122636914176,
  122328755840, 122015545728, 121697283840, 121373970176, 121045604736, 120712187520, 120373718528, 120030197760, 119681625216, 119328000896,
  118969324800, 118605596928, 118236817280, 117862985856, 117484102656, 117100167680, 116711180928, 116317142400, 115918052096, 115513910016,
  115104716160, 114690470528, 114271173120, 113846823936, 113417422976, 112982970240, 112543465728, 112098909440, 111649301376, 111194641536,
  110734929920, 110270166528, 109800351360, 109325484416, 108845565696, 108360595200, 107870572928, 107375498880, 106875373056, 106370195456,
  105859966080, 105344684928, 104824352000, 104298967296, 103768530816, 103233042560, 102692502528, 102146910720, 101596267136, 101040571776,
  100479824640, 99914025728, 99343175040, 98767272576, 98186318336, 97600312320, 97009254528, 96413144960, 95811983616, 95205770496,
  94594505600, 93978188928, 93356820480, 92730400256, 92098928256, 91462404480, 90820828928, 90174201600, 89522522496, 88865791616,
  88204008960, 87537174528, 86865288320, 86188350336, 85506360576, 84819319040, 84127225728, 83430080640, 82727883776, 82020635136,
  81308334720, 80590982528, 79868578560, 79141122816, 78408615296, 77671056000, 76928444928, 76180782080, 75428067456, 74670301056,
  73907482880, 73139612928, 72366691200, 71588717696, 70805692416, 70017615360, 69224486528, 68426305920, 67623073536, 66814789376,
  66001453440, 65183065728, 64359626240, 63531134976, 62697591936, 61858997120, 61015350528, 60166652160, 59312902016, 58454100096,
  57590246400, 56721340928, 55847383680, 54968374656, 54084313856, 53195201280, 52301036928, 51401820800, 50497552896, 49588233216,
  48673861760, 47754438528, 46829963520, 45900436736, 44965858176, 44026227840, 43081545728, 42131811840, 41177026176, 40217188736,
  39252299520, 38282358528, 37307365760, 36327321216, 35342224896, 34352076800, 33356876928, 32356625280, 31351321856, 30340966656,
  29325559680, 28305100928, 27279590400, 26249028096, 25213414016, 24172748160, 23127030528, 22076261120, 21020439936, 19959566976,
  18893642240, 17822665728, 16746637440, 15665557376, 14579425536, 13488241920, 12392006528, 11290719360, 10184380416, 9072989696,
  7956547200, 6835052928, 5708506880, 4576909056, 3440259456, 2298558080, 1151804928, 0]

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
[0, 165284902, 329850208, 493695951, 656822163, 819228877, 980916128, 1141883952, 1302132384, 1461661461,
  1620471221, 1778561702, 1935932942, 2092584981, 2248517858, 2403731612, 2558226283, 2712001912, 2865058538, 3017396201,
  3169014940, 3319914795, 3470095805, 3619558008, 3768301442, 3916326144, 4063632151, 4210219497, 4356088217, 4501238344,
  4645669909, 4789382942, 4932377471, 5074653523, 5216211123, 5357050293, 5497171053, 5636573421, 5775257412, 5913223038,
  6050470308, 6186999228, 6322809801, 6457902025, 6592275896, 6725931405, 6858868539, 6991087280, 7122587605, 7253369486,
  7383432890, 7512777779, 7641404107, 7769311824, 7896500872, 8022971186, 8148722694, 8273755316, 8398068963, 8521663539,
  8644538937, 8766695041, 8888131725, 9008848852, 9128846273, 9248123827, 9366681338, 9484518619, 9601635465, 9718031656,
  9833706953, 9948661137, 10062894005, 10176405373, 10289195072, 10401262950, 10512608870, 10623232716, 10733134383, 10842313780,
  10950770831, 11058505474, 11165517660, 11271807354, 11377374534, 11482219190, 11586341324, 11689740949, 11792418091, 11894372785,
  11995605079, 12096115029, 12195902701, 12294968171, 12393311525, 12490932856, 12587832266, 12684009865, 12779465770, 12874200106,
  12968213005, 13061504606, 13154075053, 13245924496, 13337053091, 13427461000, 13517148388, 13606115425, 13694362285, 13781889146,
  13868696190, 13954783606, 14040151597, 14124800366, 14208730117, 14291941056, 14374433389, 14456207322, 14537263062, 14617600813,
  14697220785, 14776123186, 14854308222, 14931776096, 15008527009, 15084561159, 15159878741, 15234479946, 15308364961, 15381533969,
  15453987148, 15525724672, 15596746709, 15667053421, 15736644964, 15805521489, 15873683141, 15941130059, 16007862374, 16073880209,
  16139183677, 16203772882, 16267647920, 16330808876, 16393255823, 16454988825, 16516007933, 16576313188, 16635904617, 16694782234,
  16752946039, 16810396021, 16867132155, 16923154397, 16978462690, 17033056960, 17086937114, 17140103045, 17192554624, 17244291707,
  17295314127, 17345621698, 17395214214, 17444091445, 17492253139, 17539699021, 17586428791, 17632442123, 17677738665, 17722318038,
  17766179833, 17809323612, 17851748908, 17893455220, 17934442015, 17974708723, 18014254738, 18053079415, 18091182069, 18128561974,
  18165218359, 18201150406, 18236357250, 18270837974, 18304591608, 18337617122, 18369913428, 18401479372, 18432313731, 18462415209,
  18491782432, 18520413941, 18548308184, 18575463510, 18601878159, 18627550248, 18652477761, 18676658528, 18700090205, 18722770238,
  18744700749, 18765883906, 18786321757, 18806016189, 18824969134, 18843182488, 18860658830, 18877399379, 18893405960, 18908680363,
  18923224341, 18937039607, 18950127840, 18962490679, 18974129727, 18985046504, 18995242537, 19004719317, 19013478297, 19021520891,
  19028848476, 19035462342, 19041363791, 19046554085, 19051034449, 19054806068, 19057870039, 19060227470, 19061879430, 19062826949,
  19063071017, 19062612585, 19061452563, 19059591822, 19057031139, 19053771303, 19049813062, 19045157124, 19039804155, 19033754779,
  19027010253, 19019572350, 19011441434, 19002617941, 18993102148, 18982894287, 18971994663, 18960403417, 18948120644, 18935147124,
  18921482853, 18907127779, 18892081802, 18876344774, 18859916497, 18842796723, 18824985286, 18806481835, 18787285966, 18767397224,
  18746815236, 18725539436, 18703569203, 18680904001, 18657543093, 18633486125, 18608732385, 18583280950, 18557130835, 18530280990,
  18502730301, 18474477747, 18445522079, 18415861976, 18385496048, 18354422832, 18322640962, 18290148822, 18256944716, 18223026868,
  18188393684, 18153043356, 18116973588, 18080182414, 18042667679, 18004426959, 17965458047, 17925758292, 17885325334, 17844156260,
  17802248341, 17759598650, 17716204120, 17672061587, 17627167723, 17581519031, 17535111895, 17487942544, 17440007050, 17391301330,
  17341821086, 17291562020, 17240519443, 17188688457, 17136063944, 17082640549, 17028412665, 16973374423, 16917519663, 16860841923,
  16803334412, 16744990072, 16685801347, 16625760262, 16564858390, 16503086802, 16440436017, 16376895947, 16312455824, 16247104150,
  16180828507, 16113615488, 16045450543, 15976317776, 15906199700, 15835076874, 15762927454, 15689726529, 15615444402, 15540686627,
  15465461126, 15389754520, 15313547825, 15236848982, 15159655110, 15082056905, 15003880066, 14925204880, 14846028334, 14766347376,
  14686158910, 14605459799, 14524246860, 14442516868, 14360260647, 14277480785, 14194173913, 14110336615, 14025965423, 13941056818,
  13855601037, 13769600653, 13683051985, 13595951307, 13508294810, 13420072173, 13331285955, 13241932192, 13152006829, 13061505757,
  12970424800, 12878759716, 12786506188, 12693652903, 12600202333, 12506149940, 12411491105, 12316221128, 12220335228, 12123916311,
  12027032755, 11929503222, 11831337324, 11732514782, 11633030095, 11532893051, 11432082562, 11330592835, 11228512986, 11125741823,
  11022273165, 10918100736, 10813218098, 10707618696, 10601295853, 10494259866, 10386486572, 10277968850, 10168699384, 10058688729,
  9947911204, 9836359020, 9724042885, 9610935861, 9497087141, 9382449866, 9266995780, 9150715878, 9033600882, 8915641296,
  8796848230, 8677190773, 8556658643, 8435241300, 8312927863, 8189729644, 8065612629, 7940564961, 7814574452, 7687662844,
  7559800987, 7430923498, 7301070925, 7170216796, 7038323996, 6905418384, 6771439800, 6636423668, 6500295593, 6363076775,
  6224738424, 6085259716, 5944624741, 5802809226, 5659787694, 5515541247, 5370046251, 5223278207, 5075213390, 4925819489,
  4775092468, 4622976996, 4469441244, 4314451654, 4157972492, 3999965563, 3840391087, 3679205509, 3516363404, 3351815433,
  3185520150, 3017405691, 2847410258, 2675466822, 2501501861, 2325434686, 2147176872, 1966629857, 1783688081, 1598220449,
  1410085996, 1219122620, 1025140735, 827917820, 627182215, 422602142, 213757134, 0]

private def eVec130 : List Nat :=
[0, 10589693, 21133925, 31632354, 42084643, 52490457, 62849466, 73161345, 83425770, 93642422,
  103810988, 113931155, 124002617, 134025069, 143998211, 153921749, 163795388, 173618841, 183391822, 193114051,
  202785248, 212405141, 221973460, 231489936, 240954308, 250366316, 259725705, 269032221, 278285616, 287485645,
  296632067, 305724644, 314763141, 323747326, 332676974, 341551859, 350371761, 359136463, 367845752, 376499416,
  385097250, 393639049, 402124614, 410553748, 418926257, 427241951, 435500644, 443702152, 451846294, 459932895,
  467961779, 475932777, 483845721, 491700446, 499496793, 507234603, 514913721, 522533996, 530095279, 537597424,
  545040291, 552423738, 559747630, 567011834, 574216219, 581360657, 588445026, 595469202, 602433067, 609336506,
  616179406, 622961660, 629683165, 636343825, 642943546, 649482243, 655959833, 662376239, 668731389, 675025215,
  681257655, 687428649, 693538144, 699586091, 705572445, 711497164, 717360214, 723161561, 728901178, 734579040,
  740195128, 745749426, 751241922, 756672607, 762041478, 767348533, 772593775, 777777212, 782898853, 787958711,
  792956805, 797893153, 802767782, 807580716, 812331987, 817021629, 821649677, 826216172, 830721156, 835164676,
  839546779, 843867518, 848126947, 852325123, 856462106, 860537959, 864552747, 868506538, 872399402, 876231413,
  880002646, 883713179, 887363093, 890952469, 894481394, 897949954, 901358239, 904706341, 907994353, 911222372,
  914390495, 917498823, 920547458, 923536503, 926466066, 929336254, 932147176, 934898944, 937591672, 940225475,
  942800469, 945316773, 947774508, 950173795, 952514757, 954797520, 957022211, 959188956, 961297886, 963349131,
  965342824, 967279099, 969158090, 970979935, 972744769, 974452734, 976103968, 977698613, 979236811, 980718707,
  982144445, 983514171, 984828032, 986086176, 987288752, 988435911, 989527803, 990564580, 991546396, 992473404,
  993345759, 994163617, 994927134, 995636467, 996291774, 996893215, 997440948, 997935135, 998375936, 998763513,
  999098029, 999379645, 999608527, 999784838, 999908744, 999980409, 1000000000, 999967683, 999883626, 999747996,
  999560960, 999322689, 999033349, 998693112, 998302147, 997860623, 997368712, 996826585, 996234412, 995592366,
  994900830, 994160185, 993370809, 992533076, 991647358, 990714025, 989733443, 988705975, 987631983, 986511823,
  985345851, 984134419, 982877877, 981576573, 980230850, 978841050, 977407512, 975930572, 974410565, 972847822,
  971242671, 969595439, 967906449, 966176023, 964404479, 962592134, 960739301, 958846292, 956913416, 954940980,
  952929288, 950878641, 948789340, 946661682, 944495962, 942292473, 940051505, 937773346, 935458284, 933106600,
  930718578, 928294497, 925834634, 923339264, 920808661, 918243095, 915642836, 913008150, 910339302, 907636555,
  904900170, 902130405, 899327518, 896491762, 893623392, 890722657, 887789807, 884825089, 881828747, 878801026,
  875742166, 872652407, 869531987, 866381142, 863200105, 859989109, 856748384, 853478159, 850178662, 846850116,
  843492746, 840106773, 836692418, 833249898, 829779430, 826281230, 822755510, 819202483, 815622357, 812015343,
  808381646, 804721472, 801035025, 797322506, 793584117, 789820055, 786030520, 782215706, 778375808, 774511019,
  770621530, 766707532, 762769213, 758806761, 754820360, 750810194, 746776448, 742719302, 738638936, 734535529,
  730409258, 726260298, 722088826, 717895012, 713679031, 709441051, 705181242, 700899773, 696596809, 692272516,
  687927059, 683560599, 679173299, 674765319, 670336817, 665887953, 661418882, 656929759, 652420740, 647891976,
  643343621, 638775825, 634188736, 629582505, 624957277, 620313199, 615650417, 610969073, 606269311, 601569549,
  596869787, 592170025, 587470263, 582770501, 578070739, 573370977, 568671215, 563971453, 559271691, 554571929,
  549872167, 545172405, 540472643, 535772881, 531073119, 526373357, 521673595, 516973833, 512274071, 507574309,
  502874547, 498174785, 493475023, 488775261, 484075499, 479375737, 474675975, 469976213, 465276451, 460576689,
  455876927, 451177165, 446477403, 441777641, 437077879, 432378117, 427678355, 422978593, 418278831, 413579069,
  408879307, 404179545, 399479783, 394780021, 390080259, 385380497, 380680735, 375980973, 371281211, 366581449,
  361881687, 357181925, 352482163, 347782401, 343082639, 338382877, 333683115, 328983353, 324283591, 319583829,
  314884067, 310184305, 305484543, 300784781, 296085019, 291385257, 286685495, 281985733, 277285971, 272586209,
  267886447, 263186685, 258486923, 253787161, 249087399, 244387637, 239687875, 234988113, 230288351, 225588589,
  220888827, 216189065, 211489303, 206789541, 202089779, 197390017, 192690255, 187990493, 183290731, 178590969,
  173891207, 169191445, 164491683, 159791921, 155092159, 150392397, 145692635, 140992873, 136293111, 131593349,
  126893587, 122193825, 117494063, 112794301, 108094539, 103394777, 98695015, 93995253, 89295491, 84595729,
  79895967, 75196205, 70496443, 65796681, 61096919, 56397156, 51697393, 46997630, 42297867, 37598104,
  32898341, 28198578, 23498815, 18799052, 14099289, 9399526, 4699763, 0]

private def u130 : List Nat :=
[0, 165284903, 329850209, 493695952, 656822164, 819228878, 980916129, 1141883953, 1302132385, 1461661462,
  1620471222, 1778561703, 1935932943, 2092584982, 2248517859, 2403731613, 2558226284, 2712001913, 2865058539, 3017396202,
  3169014942, 3319914797, 3470095807, 3619558010, 3768301444, 3916326146, 4063632153, 4210219499, 4356088219, 4501238346,
  4645669911, 4789382944, 4932377473, 5074653525, 5216211125, 5357050295, 5497171055, 5636573423, 5775257414, 5913223040,
  6050470310, 6186999230, 6322809804, 6457902028, 6592275899, 6725931408, 6858868542, 6991087283, 7122587608, 7253369489,
  7383432893, 7512777782, 7641404110, 7769311827, 7896500875, 8022971189, 8148722697, 8273755319, 8398068966, 8521663542,
  8644538940, 8766695044, 8888131728, 9008848855, 9128846276, 9248123830, 9366681341, 9484518622, 9601635469, 9718031660,
  9833706957, 9948661141, 10062894009, 10176405377, 10289195076, 10401262954, 10512608874, 10623232720, 10733134387, 10842313784,
  10950770835, 11058505478, 11165517664, 11271807358, 11377374538, 11482219194, 11586341328, 11689740953, 11792418095, 11894372789,
  11995605083, 12096115033, 12195902705, 12294968175, 12393311529, 12490932860, 12587832270, 12684009869, 12779465774, 12874200110,
  12968213009, 13061504610, 13154075058, 13245924501, 13337053096, 13427461005, 13517148393, 13606115430, 13694362290, 13781889151,
  13868696195, 13954783611, 14040151602, 14124800371, 14208730122, 14291941061, 14374433394, 14456207327, 14537263067, 14617600818,
  14697220790, 14776123191, 14854308227, 14931776101, 15008527014, 15084561164, 15159878746, 15234479951, 15308364966, 15381533974,
  15453987153, 15525724677, 15596746714, 15667053426, 15736644969, 15805521494, 15873683146, 15941130064, 16007862379, 16073880214,
  16139183682, 16203772887, 16267647925, 16330808881, 16393255828, 16454988830, 16516007938, 16576313193, 16635904622, 16694782239,
  16752946044, 16810396026, 16867132160, 16923154402, 16978462695, 17033056965, 17086937119, 17140103050, 17192554629, 17244291712,
  17295314132, 17345621703, 17395214219, 17444091450, 17492253144, 17539699026, 17586428796, 17632442128, 17677738670, 17722318043,
  17766179838, 17809323617, 17851748913, 17893455225, 17934442020, 17974708728, 18014254743, 18053079420, 18091182074, 18128561979,
  18165218364, 18201150411, 18236357255, 18270837979, 18304591613, 18337617127, 18369913433, 18401479377, 18432313736, 18462415214,
  18491782437, 18520413946, 18548308189, 18575463515, 18601878164, 18627550253, 18652477766, 18676658533, 18700090210, 18722770243,
  18744700754, 18765883911, 18786321762, 18806016194, 18824969139, 18843182493, 18860658835, 18877399384, 18893405965, 18908680368,
  18923224346, 18937039612, 18950127845, 18962490684, 18974129732, 18985046509, 18995242542, 19004719322, 19013478302, 19021520896,
  19028848481, 19035462347, 19041363796, 19046554090, 19051034454, 19054806073, 19057870044, 19060227475, 19061879435, 19062826954,
  19063071022, 19062612590, 19061452568, 19059591827, 19057031144, 19053771308, 19049813067, 19045157129, 19039804160, 19033754784,
  19027010258, 19019572355, 19011441439, 19002617946, 18993102153, 18982894292, 18971994668, 18960403422, 18948120649, 18935147129,
  18921482858, 18907127784, 18892081807, 18876344779, 18859916502, 18842796728, 18824985291, 18806481840, 18787285971, 18767397229,
  18746815241, 18725539441, 18703569208, 18680904006, 18657543098, 18633486130, 18608732390, 18583280955, 18557130840, 18530280995,
  18502730306, 18474477752, 18445522084, 18415861981, 18385496053, 18354422837, 18322640967, 18290148827, 18256944721, 18223026873,
  18188393689, 18153043361, 18116973593, 18080182418, 18042667683, 18004426963, 17965458051, 17925758296, 17885325338, 17844156264,
  17802248345, 17759598654, 17716204124, 17672061591, 17627167727, 17581519035, 17535111899, 17487942548, 17440007054, 17391301334,
  17341821090, 17291562024, 17240519447, 17188688461, 17136063948, 17082640553, 17028412669, 16973374427, 16917519667, 16860841927,
  16803334416, 16744990076, 16685801351, 16625760266, 16564858394, 16503086806, 16440436021, 16376895951, 16312455828, 16247104154,
  16180828511, 16113615492, 16045450547, 15976317780, 15906199704, 15835076878, 15762927458, 15689726533, 15615444406, 15540686631,
  15465461129, 15389754523, 15313547828, 15236848985, 15159655113, 15082056908, 15003880069, 14925204883, 14846028337, 14766347379,
  14686158913, 14605459802, 14524246863, 14442516871, 14360260650, 14277480788, 14194173916, 14110336618, 14025965426, 13941056821,
  13855601040, 13769600656, 13683051988, 13595951310, 13508294813, 13420072176, 13331285958, 13241932195, 13152006832, 13061505760,
  12970424803, 12878759719, 12786506191, 12693652906, 12600202336, 12506149943, 12411491108, 12316221131, 12220335231, 12123916314,
  12027032758, 11929503225, 11831337326, 11732514784, 11633030097, 11532893053, 11432082564, 11330592837, 11228512988, 11125741825,
  11022273167, 10918100738, 10813218100, 10707618698, 10601295855, 10494259868, 10386486574, 10277968852, 10168699386, 10058688731,
  9947911206, 9836359022, 9724042887, 9610935863, 9497087143, 9382449868, 9266995782, 9150715880, 9033600884, 8915641298,
  8796848232, 8677190775, 8556658645, 8435241302, 8312927865, 8189729646, 8065612631, 7940564963, 7814574454, 7687662846,
  7559800989, 7430923500, 7301070927, 7170216798, 7038323998, 6905418385, 6771439801, 6636423669, 6500295594, 6363076776,
  6224738425, 6085259717, 5944624742, 5802809227, 5659787695, 5515541248, 5370046252, 5223278208, 5075213391, 4925819490,
  4775092469, 4622976997, 4469441245, 4314451655, 4157972493, 3999965564, 3840391088, 3679205510, 3516363405, 3351815434,
  3185520151, 3017405692, 2847410259, 2675466823, 2501501862, 2325434687, 2147176873, 1966629858, 1783688082, 1598220450,
  1410085997, 1219122621, 1025140736, 827917821, 627182216, 422602143, 213757135, 0]

private def c172_m0 : List Nat :=
[0, 136738897, 272886398, 408442625, 543407702, 677781753, 811564902, 944757274, 1077358994, 1209370187,
  1340790978, 1471621492, 1601861853, 1731512185, 1860572611, 1989043254, 2116924236, 2244215677, 2370917697, 2497030415,
  2622553947, 2747488410, 2871833916, 2995590578, 3118758506, 3241337808, 3363328590, 3484730959, 3605545024, 3725770890,
  3845408662, 3964458439, 4082920317, 4200794389, 4318080744, 4434779466, 4550890639, 4666414342, 4781350650, 4895699632,
  5009461352, 5122635870, 5235223241, 5347223513, 5458636731, 5569462931, 5679702146, 5789354402, 5898419718, 6006898108,
  6114789578, 6222094129, 6328811755, 6434942444, 6540486177, 6645442925, 6749812654, 6853595319, 6956790868, 7059399241,
  7161420368, 7262854170, 7363700558, 7463959435, 7563630693, 7662714214, 7761209870, 7859117522, 7956437020, 8053168203,
  8149310898, 8244864920, 8339830070, 8434206138, 8527992900, 8621190118, 8713797541, 8805814904, 8897241925, 8988078309,
  9078323743, 9167977900, 9257040434, 9345510983, 9433389166, 9520674584, 9607366818, 9693465429, 9778969959, 9863879928,
  9948194834, 10031914150, 10115037327, 10197563789, 10279492935, 10360824137, 10441556737, 10521690047, 10601223350, 10680155895,
  10758486896, 10836215530, 10913340937, 10989862216, 11065778421, 11141088561, 11215791597, 11289886435, 11363371925, 11436246855,
  11508509946, 11580159843, 11651195110, 11721614218, 11791415530, 11860597281, 11929160839, 11997107553, 12064438755, 12131155758,
  12197260217, 12262753935, 12327638155, 12391914102, 12455582960, 12518645919, 12581104152, 12642958814, 12704211042, 12764861929,
  12824912578, 12884364072, 12943217478, 13001473843, 13059134172, 13116199425, 13172670597, 13228548718, 13283834694, 13338529384,
  13392633739, 13446148665, 13499075077, 13551414010, 13603166286, 13654332680, 13704913978, 13754911003, 13804324504, 13853155211,
  13901403835, 13949071068, 13996157584, 14042664068, 14088591186, 14133939555, 14178709774, 14222902452, 14266518179, 14309557588,
  14352021231, 14393909546, 14435223015, 14475962100, 14516127787, 14555720044, 14594739305, 14633185985, 14671060478, 14708363158,
  14745094378, 14781254471, 14816843750, 14851862471, 14886310905, 14920189302, 14953497889, 14986236873, 15018406439, 15050006714,
  15081037839, 15111499933, 15141393093, 15170717392, 15199472844, 15227659477, 15255277296, 15282326283, 15308806394, 15334717564,
  15360059701, 15384832690, 15409036350, 15432670516, 15455734998, 15478229579, 15500154016, 15521508041, 15542291868, 15562506108,
  15582150314, 15601224098, 15619726955, 15637658352, 15655017816, 15671804753, 15688018540, 15703659075, 15718725668, 15733217598,
  15747134112, 15760474422, 15773237707, 15785423113, 15797029850, 15808056993, 15818503579, 15828368610, 15837651154, 15846350135,
  15854464439, 15861993019, 15868934679, 15875288515, 15881053356, 15886227873, 15890810693, 15894800397, 15898195519, 15900994666,
  15903196272, 15904798722, 15905800348, 15906199429, 15905994319, 15905183184, 15903764132, 15901735211, 15899094606, 15895840344,
  15891970082, 15887481727, 15882373044, 15876641595, 15870285107, 15863300969, 15855686793, 15847439770, 15838557231, 15829036356,
  15818874220, 15808067821, 15796614035, 15784509606, 15771751187, 15758335315, 15744258402, 15729516743, 15714106468, 15698023704,
  15681264280, 15663823862, 15645697948, 15626881852, 15607370693, 15587159387, 15566242627, 15544614870, 15522270319, 15499202969,
  15475406431, 15450873993, 15425598591, 15399572773, 15372788661, 15345237907, 15316911636, 15287800409, 15257894076, 15227181724,
  15195651557, 15163290738, 15130085203, 15096019378, 15061075831, 15025234743, 14988472274, 14951325440, 14913792536, 14875871831,
  14837561585, 14798921637, 14759979233, 14720639952, 14680901991, 14640759261, 14600214187, 14559264910, 14517909550, 14476146206,
  14433968571, 14391379096, 14348375820, 14304956762, 14261119920, 14216858748, 14172166617, 14127050569, 14081517731, 14035547492,
  13989132993, 13942290781, 13895013965, 13847305084, 13799185828, 13750620421, 13701601718, 13652132212, 13602219330, 13551850867,
  13501024394, 13449737441, 13397987531, 13345772144, 13293093835, 13239950055, 13186333050, 13132240164, 13077673984, 13022631823,
  12967121600, 12911129934, 12854637837, 12797653249, 12740173285, 12682288639, 12623825007, 12564862672, 12505398620, 12445429794,
  12384953096, 12323965386, 12262463478, 12200444142, 12137898201, 12074828238, 12011230882, 11947102712, 11882440258, 11817239996,
  11751492161, 11685199321, 11618357791, 11550963842, 11483013661, 11414496923, 11345416183, 11275767472, 11205546731, 11134749847,
  11063372640, 10991410862, 10918860193, 10845709314, 10771960693, 10697609787, 10622651972, 10547082543, 10470896713, 10394177384,
  10316992927, 10239161999, 10160694206, 10081569264, 10001781666, 9921341193, 9840226751, 9758432540, 9676047670, 9592970941,
  9509196167, 9424717063, 9339527185, 9253619970, 9166988733, 9079643763, 8991560890, 8902732984, 8813152720, 8722830643,
  8631741065, 8539876186, 8447246705, 8353825674, 8259662275, 8164709639, 8068939499, 7972342839, 7874910369, 7776632580,
  7677520570, 7577543415, 7476690820, 7374952230, 7272316751, 7168795679, 7064354984, 6958982794, 6852666904, 6745429038,
  6637240027, 6528034470, 6417852895, 6306668808, 6194445073, 6081207527, 5966895986, 5851545849, 5735082694, 5617527695,
  5498852031, 5379034849, 5258060207, 5135903797, 5012540105, 4887950197, 4762110397, 4634996162, 4506583721, 4376840715,
  4245763054, 4113295350, 3979405713, 3844060519, 3707223962, 3568857770, 3428922078, 3287373238, 3144165722, 2999250078,
  2852584734, 2704097686, 2553726978, 2401405402, 2247059232, 2090607542, 1931961631, 1771022613, 1607684536, 1441815828,
  1273274928, 1101898965, 927497331, 749846072, 568671379, 383637893, 194317985, 0]

private def c172_out : List Nat :=
[0, 136737143, 272882900, 408437394, 543400748, 677773086, 811554532, 944745212, 1077345250, 1209354771,
  1340773901, 1471602764, 1601841484, 1731490186, 1860548993, 1989018027, 2116897410, 2244187263, 2370887706, 2496998857,
  2622520833, 2747453750, 2871797722, 2995552860, 3118719275, 3241297075, 3363286366, 3484687254, 3605499848, 3725724255,
  3845360578, 3964408917, 4082869368, 4200742024, 4318026973, 4434724301, 4550834090, 4666356420, 4781291366, 4895638997,
  5009399377, 5122572566, 5235158619, 5347157584, 5458569505, 5569394420, 5679632361, 5789283354, 5898347418, 6006824567,
  6114714807, 6222018139, 6328734557, 6434864049, 6540406595, 6645362168, 6749730732, 6853512244, 6956706651, 7059313893,
  7161333900, 7262766593, 7363611883, 7463869673, 7563539855, 7662622311, 7761116913, 7859023522, 7956341989, 8053072151,
  8149213836, 8244766859, 8339731021, 8434106112, 8527891908, 8621088171, 8713694651, 8805711081, 8897137180, 8987972653,
  9078217187, 9167870455, 9256932111, 9345401793, 9433279120, 9520563692, 9607255091, 9693352879, 9778856597, 9863765765,
  9948079880, 10031798416, 10114920824, 10197446528, 10279374927, 10360705392, 10441437266, 10521569862, 10601102461, 10680034313,
  10758364631, 10836092594, 10913217340, 10989737969, 11065653535, 11140963047, 11215665465, 11289759696, 11363244590, 11436118935,
  11508381451, 11580030784, 11651065497, 11721484061, 11791284840, 11860466069, 11929029115, 11996975328, 12064306039, 12131022562,
  12197126551, 12262619809, 12327503579, 12391779087, 12455447516, 12518510056, 12580967879, 12642822141, 12704073979, 12764724486,
  12824774764, 12884225897, 12943078951, 13001334975, 13058994972, 13116059902, 13172530760, 13228408577, 13283694258, 13338388663,
  13392492742, 13446007401, 13498933554, 13551272238, 13603024274, 13654190437, 13704771512, 13754768324, 13804181620, 13853012131,
  13901260567, 13948927621, 13996013967, 14042520289, 14088447254, 14133795478, 14178565560, 14222758109, 14266373716, 14309413013,
  14351876552, 14393764772, 14435078153, 14475817158, 14515982773, 14555574966, 14594594171, 14633040803, 14670915255, 14708217902,
  14744949097, 14781109173, 14816698442, 14851717161, 14886165601, 14920044011, 14953352619, 14986091631, 15018261232, 15049861549,
  15080892724, 15111354875, 15141248099, 15170572469, 15199327999, 15227514717, 15255132628, 15282181714, 15308661931, 15334573213,
  15359915470, 15384688585, 15408892378, 15432526684, 15455591312, 15478086046, 15500010643, 15521364834, 15542148834, 15562363253,
  15582007645, 15601081621, 15619584677, 15637516279, 15654875954, 15671663108, 15687877119, 15703517884, 15718584714, 15733076887,
  15746993649, 15760334213, 15773097759, 15785283432, 15796890442, 15807917863, 15818364733, 15828230054, 15837512894, 15846212177,
  15854326788, 15861855681, 15868797660, 15875151820, 15880916991, 15886091844, 15890675006, 15894665057, 15898060531, 15900860035,
  15903062004, 15904664822, 15905666822, 15906066282, 15905861556, 15905050811, 15903632154, 15901603633, 15898963433, 15895709581,
  15891839734, 15887351799, 15882243542, 15876512524, 15870156471, 15863172774, 15855559043, 15847312470, 15838430387, 15828909972,
  15818748301, 15807942372, 15796489060, 15784385110, 15771627175, 15758211791, 15744135371, 15729394210, 15713984438, 15697902181,
  15681143268, 15663703366, 15645577972, 15626762401, 15607251771, 15587040999, 15566124777, 15544497563, 15522153559, 15499086760,
  15475290777, 15450758899, 15425484061, 15399458812, 15372675273, 15345125096, 15316799406, 15287688764, 15257783020, 15227071262,
  15195541692, 15163181474, 15129976544, 15095911329, 15060968395, 15025127924, 14988366076, 14951219863, 14913687580, 14875767496,
  14837457871, 14798818544, 14759876761, 14720538101, 14680800761, 14640658652, 14600114199, 14559165543, 14517810804, 14476048081,
  14433871067, 14391282213, 14348279558, 14304861121, 14261024900, 14216764349, 14172072839, 14126957412, 14081425195, 14035455577,
  13989041699, 13942200109, 13894923914, 13847215654, 13799097019, 13750532233, 13701514151, 13652045266, 13602133005, 13551765164,
  13500939312, 13449652980, 13397903691, 13345688925, 13293011237, 13239868078, 13186251694, 13132159429, 13077593871, 13022552331,
  12967042729, 12911051684, 12854560208, 12797576241, 12740096898, 12682212873, 12623749862, 12564788148, 12505324717, 12445356512,
  12384880436, 12323893347, 12262392060, 12200373345, 12137828025, 12074758683, 12011161948, 11947034399, 11882372566, 11817172925,
  11751425711, 11685133492, 11618292583, 11550899255, 11482949696, 11414433579, 11345353460, 11275705370, 11205485250, 11134688987,
  11063312401, 10991351244, 10918801196, 10845650938, 10771902938, 10697552653, 10622595459, 10547026651, 10470841442, 10394122734,
  10316938898, 10239108591, 10160641419, 10081517098, 10001730121, 9921290269, 9840176448, 9758382858, 9675998609, 9592922501,
  9509148348, 9424669865, 9339480608, 9253574014, 9166943398, 9079599049, 8991516797, 8902689512, 8813109869, 8722788414,
  8631699457, 8539835199, 8447206339, 8353785929, 8259623151, 8164671136, 8068901617, 7972305578, 7874873729, 7776596561,
  7677485172, 7577508638, 7476656664, 7374918695, 7272283837, 7168763386, 7064323312, 6958951743, 6852636474, 6745399229,
  6637210839, 6528005903, 6417824949, 6306641483, 6194418370, 6081181445, 5966870525, 5851521009, 5735058475, 5617504097,
  5498829054, 5379012493, 5258038472, 5135882683, 5012519612, 4887930325, 4762091146, 4634977532, 4506565712, 4376823327,
  4245746287, 4113279204, 3979390188, 3844045615, 3707209679, 3568844108, 3428909037, 3287360818, 3144153923, 2999238900,
  2852574177, 2704087750, 2553717663, 2401396708, 2247051159, 2090600090, 1931954800, 1771016403, 1607678947, 1441810860,
  1273270581, 1101895239, 927494226, 749843588, 568669516, 383636651, 194317364, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 457 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 327 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 85686315 86350550 1000000 tailC_130_1024 327 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 199594701691 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    199594701691 * 664235 ^ 60 ≤ 5 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 5 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 457, (runPrimalTours 457 130 1024 60 (gsInitList180 457)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 457) (b := 130) (epsP := 1024) (s_sub_b := 327) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 85686315) (bp := 86350550) (p := 664235) (q := 1000000)
    (D := 1000000000) (A := 199594701691) (B := 5) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 457 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 285) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 457 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 285) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 457 172 44000 23 u130 = c172_out := by
  have ha0 : runPrimalTours 457 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 457 172 44000 23 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 457 172 44000 t u130) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 457 172 44000 14 9 u130).trans
        ((congrArg (runPrimalTours 457 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 457 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 457 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 136737141 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 457 W14_D_FIN W14_EPS_172 (runCone 457 w14OuterCone c172_out) = 136737141 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 136737141 D24 (588555 * 588555) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 457 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 457 457 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 457 457 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 457, (gsSchedUQ24_180 457 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 457 w14OuterStages = (runPrimalTours 457 172 W14_EPS_172 23 (runPrimalTours 457 130 W14_EPS_PRE 60 (gsInitList180 457))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 457 w14OuterStages = (runPrimalTours 457 172 44000 23 (runPrimalTours 457 130 1024 60 (gsInitList180 457))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 457 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 457) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 457) (le_refl 457)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 457) (le_refl 457)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 136737141 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 457 W14_D_FIN W14_EPS_172
            (runCone 457 w14OuterCone (gsSchedUQ24_180 457 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 457 W14_D_FIN W14_EPS_172 (runCone 457 w14OuterCone c172_out) := hmono_n
      _ = 136737141 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((136737141 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((588555 * 588555 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
