import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 471` Hermite Multiplier (`gamma = 664954 / 10000 = 66.495400`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x25` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `140832399` (`gamma_exact = 66.495386 <= 66.495400`).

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
def W14_GAMMA_NUM : Nat := 664954
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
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
[0, 1187167360, 2369282944, 3546346752, 4718358784, 5885319040, 7047227520, 8204084224, 9355889152, 10502642304,
  11644343680, 12780993280, 13912591104, 15039137152, 16160631424, 17277073920, 18388464640, 19494803584, 20596090752, 21692326144,
  22783509760, 23869641600, 24950721664, 26026749952, 27097726464, 28163651200, 29224524160, 30280345344, 31331114752, 32376832384,
  33417498240, 34453112320, 35483674624, 36509185152, 37529643904, 38545050880, 39555406080, 40560709504, 41560961152, 42556161024,
  43546309120, 44531405440, 45511449984, 46486442752, 47456383744, 48421272960, 49381110400, 50335896064, 51285629952, 52230312064,
  53169942400, 54104520960, 55034047744, 55958522752, 56877945984, 57792317440, 58701637120, 59605905024, 60505121152, 61399285504,
  62288398080, 63172458880, 64051467904, 64925425152, 65794330624, 66658184320, 67516986240, 68370736384, 69219434752, 70063081344,
  70901676160, 71735219200, 72563710464, 73387149952, 74205537664, 75018873600, 75827157760, 76630390144, 77428570752, 78221699584,
  79009776640, 79792801920, 80570775424, 81343697152, 82111567104, 82874385280, 83632151680, 84384866304, 85132529152, 85875140224,
  86612699520, 87345207040, 88072662784, 88795066752, 89512418944, 90224719360, 90931968000, 91634164864, 92331309952, 93023403264,
  93710444800, 94392434560, 95069372544, 95741258752, 96408093184, 97069875840, 97726606720, 98378285824, 99024913152, 99666488704,
  100303012480, 100934484480, 101560904704, 102182273152, 102798589824, 103409854720, 104016067840, 104617229184, 105213338752, 105804396544,
  106390402560, 106971356800, 107547259264, 108118109952, 108683908864, 109244656000, 109800351360, 110350994944, 110896586752, 111437126784,
  111972615040, 112503051520, 113028436224, 113548769152, 114064050304, 114574279680, 115079457280, 115579583104, 116074657152, 116564679424,
  117049649920, 117529568640, 118004435584, 118474250752, 118939014144, 119398725760, 119853385600, 120302993664, 120747549952, 121187054464,
  121621507200, 122050908160, 122475257344, 122894554752, 123308800384, 123717994240, 124122136320, 124521226624, 124915265152, 125304251904,
  125688186880, 126067070080, 126440901504, 126809681152, 127173409024, 127532085120, 127885709440, 128234281984, 128577802752, 128916271744,
  129249688960, 129578054400, 129901368064, 130219629952, 130532840064, 130840998400, 131144104960, 131442159744, 131735162752, 132023113984,
  132306013440, 132583861120, 132856657024, 133124401152, 133387093504, 133644734080, 133897322880, 134144859904, 134387345152, 134624778624,
  134857160320, 135084490240, 135306768384, 135523994752, 135736169344, 135943292160, 136145363200, 136342382464, 136534349952, 136721265664,
  136903129600, 137079941760, 137251702144, 137418410752, 137580067584, 137736672640, 137888225920, 138034727424, 138176177152, 138312575104,
  138443921280, 138570215680, 138691458304, 138807649152, 138918788224, 139024875520, 139125911040, 139221894784, 139312826752, 139398706944,
  139479535360, 139555312000, 139626036864, 139691709952, 139752331264, 139807900800, 139858418560, 139903884544, 139944298752, 139979661184,
  140009971840, 140035230720, 140055437824, 140070593152, 140080696704, 140085748480, 140085748480, 140080696704, 140070593152, 140055437824,
  140035230720, 140009971840, 139979661184, 139944298752, 139903884544, 139858418560, 139807900800, 139752331264, 139691709952, 139626036864,
  139555312000, 139479535360, 139398706944, 139312826752, 139221894784, 139125911040, 139024875520, 138918788224, 138807649152, 138691458304,
  138570215680, 138443921280, 138312575104, 138176177152, 138034727424, 137888225920, 137736672640, 137580067584, 137418410752, 137251702144,
  137079941760, 136903129600, 136721265664, 136534349952, 136342382464, 136145363200, 135943292160, 135736169344, 135523994752, 135306768384,
  135084490240, 134857160320, 134624778624, 134387345152, 134144859904, 133897322880, 133644734080, 133387093504, 133124401152, 132856657024,
  132583861120, 132306013440, 132023113984, 131735162752, 131442159744, 131144104960, 130840998400, 130532840064, 130219629952, 129901368064,
  129578054400, 129249688960, 128916271744, 128577802752, 128234281984, 127885709440, 127532085120, 127173409024, 126809681152, 126440901504,
  126067070080, 125688186880, 125304251904, 124915265152, 124521226624, 124122136320, 123717994240, 123308800384, 122894554752, 122475257344,
  122050908160, 121621507200, 121187054464, 120747549952, 120302993664, 119853385600, 119398725760, 118939014144, 118474250752, 118004435584,
  117529568640, 117049649920, 116564679424, 116074657152, 115579583104, 115079457280, 114574279680, 114064050304, 113548769152, 113028436224,
  112503051520, 111972615040, 111437126784, 110896586752, 110350994944, 109800351360, 109244656000, 108683908864, 108118109952, 107547259264,
  106971356800, 106390402560, 105804396544, 105213338752, 104617229184, 104016067840, 103409854720, 102798589824, 102182273152, 101560904704,
  100934484480, 100303012480, 99666488704, 99024913152, 98378285824, 97726606720, 97069875840, 96408093184, 95741258752, 95069372544,
  94392434560, 93710444800, 93023403264, 92331309952, 91634164864, 90931968000, 90224719360, 89512418944, 88795066752, 88072662784,
  87345207040, 86612699520, 85875140224, 85132529152, 84384866304, 83632151680, 82874385280, 82111567104, 81343697152, 80570775424,
  79792801920, 79009776640, 78221699584, 77428570752, 76630390144, 75827157760, 75018873600, 74205537664, 73387149952, 72563710464,
  71735219200, 70901676160, 70063081344, 69219434752, 68370736384, 67516986240, 66658184320, 65794330624, 64925425152, 64051467904,
  63172458880, 62288398080, 61399285504, 60505121152, 59605905024, 58701637120, 57792317440, 56877945984, 55958522752, 55034047744,
  54104520960, 53169942400, 52230312064, 51285629952, 50335896064, 49381110400, 48421272960, 47456383744, 46486442752, 45511449984,
  44531405440, 43546309120, 42556161024, 41560961152, 40560709504, 39555406080, 38545050880, 37529643904, 36509185152, 35483674624,
  34453112320, 33417498240, 32376832384, 31331114752, 30280345344, 29224524160, 28163651200, 27097726464, 26026749952, 24950721664,
  23869641600, 22783509760, 21692326144, 20596090752, 19494803584, 18388464640, 17277073920, 16160631424, 15039137152, 13912591104,
  12780993280, 11644343680, 10502642304, 9355889152, 8204084224, 7047227520, 5885319040, 4718358784, 3546346752, 2369282944,
  1187167360, 0]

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
[0, 170288503, 339857098, 508705799, 676834621, 844243580, 1010932693, 1176901979, 1342151459, 1506681155,
  1670491090, 1833581289, 1995951777, 2157602582, 2318533732, 2478745256, 2638237185, 2797009550, 2955062384, 3112395721,
  3269009595, 3424904041, 3580079095, 3734534794, 3888271176, 4041288279, 4193586141, 4345164802, 4496024301, 4646164677,
  4795585971, 4944288222, 5092271470, 5239535755, 5386081116, 5531907593, 5677015225, 5821404050, 5965074106, 6108025431,
  6250258060, 6391772028, 6532567370, 6672644119, 6812002306, 6950641961, 7088563113, 7225765787, 7362250009, 7498015801,
  7633063183, 7767392173, 7901002786, 8033895034, 8166068926, 8297524468, 8428261663, 8558280510, 8687581003, 8816163134,
  8944026890, 9071172253, 9197599200, 9323307703, 9448297729, 9572569240, 9696122191, 9818956530, 9941072200, 10062469136,
  10183147266, 10303106510, 10422346779, 10540867977, 10658669997, 10775752723, 10892116029, 11007759778, 11122683821, 11236887997,
  11350372131, 11463136034, 11575179502, 11686502315, 11797104234, 11906985040, 12016144530, 12124582520, 12232298841, 12339293341,
  12445565883, 12551116351, 12655944640, 12760050659, 12863434332, 12966095597, 13068034405, 13169250721, 13269744523, 13369515801,
  13468564557, 13566890804, 13664494568, 13761375884, 13857534800, 13952971372, 14047685666, 14141677759, 14234947735, 14327495688,
  14419321720, 14510425941, 14600808468, 14690469426, 14779408947, 14867627170, 14955124239, 15041900304, 15127955521, 15213290052,
  15297904062, 15381797721, 15464971203, 15547424686, 15629158352, 15710172390, 15790467003, 15870042394, 15948898767, 16027036328,
  16104455283, 16181155838, 16257138200, 16332402573, 16406949167, 16480778190, 16553889848, 16626284344, 16697961880, 16768922652,
  16839166856, 16908694683, 16977506320, 17045601950, 17112981751, 17179645897, 17245594556, 17310827890, 17375346056, 17439149203,
  17502237477, 17564611017, 17626269954, 17687214411, 17747444501, 17806960328, 17865761988, 17923849566, 17981223136, 18037882760,
  18093828490, 18149060367, 18203578418, 18257382657, 18310473084, 18362849688, 18414512444, 18465461308, 18515696223, 18565217115,
  18614023891, 18662116444, 18709494645, 18756158350, 18802107392, 18847341585, 18891860723, 18935664576, 18978752892, 19021125396,
  19062781788, 19103721742, 19143944906, 19183450901, 19222239318, 19260309719, 19297661637, 19334294571, 19370207988, 19405401318,
  19439873955, 19473625254, 19506654530, 19538961057, 19570544064, 19601402733, 19631536199, 19660943545, 19689623801, 19717575937,
  19744798865, 19771291431, 19797052412, 19822080512, 19846374357, 19869932488, 19892753353, 19914835301, 19936176572, 19956775283,
  19976629418, 19995736807, 20014095107, 20031701762, 20048558895, 20064668674, 20080033147, 20094654201, 20108533768, 20121673744,
  20134076708, 20145743879, 20156677082, 20166878107, 20176348707, 20185090595, 20193105450, 20200394911, 20206960581, 20212803980,
  20217926635, 20222330037, 20226015639, 20228984855, 20231239062, 20232779550, 20233607621, 20233724537, 20233131523, 20231829764,
  20229820357, 20227104410, 20223682992, 20219557133, 20214727823, 20209196013, 20202962613, 20196028494, 20188394433, 20180061219,
  20171029600, 20161300284, 20150873937, 20139751183, 20127933279, 20115421998, 20102217704, 20088320833, 20073731662, 20058450423,
  20042477421, 20025812797, 20008456646, 19990409748, 19971672099, 19952243647, 19932124292, 19911313886, 19889812231, 19867619079,
  19844734264, 19821157435, 19796888188, 19771926068, 19746270702, 19719921524, 19692877913, 19665139333, 19636705047, 19607574701,
  19577747583, 19547222770, 19515999277, 19484076054, 19451451987, 19418126055, 19384097009, 19349363528, 19313924222, 19277777628,
  19240922380, 19203356862, 19165079378, 19126088152, 19086381590, 19045957884, 19004814738, 18962950186, 18920362073, 18877047975,
  18833005685, 18788232552, 18742726216, 18696483764, 18649502467, 18601779398, 18553311490, 18504095579, 18454128337, 18403406267,
  18351925753, 18299683024, 18246674152, 18192895054, 18138341432, 18083008988, 18026893033, 17969988669, 17912290778, 17853794005,
  17794492743, 17734381123, 17673452985, 17611701867, 17549120978, 17485703260, 17421441157, 17356326694, 17290351444, 17223506478,
  17155782315, 17087168867, 17017655366, 16947230314, 16875881293, 16803594896, 16730356573, 16656150428, 16580958974, 16504762770,
  16427539972, 16349265669, 16269910164, 16190079011, 16109780132, 16029000148, 15947720075, 15865947854, 15783680604, 15701009021,
  15617758804, 15534010240, 15449760316, 15365005980, 15279744136, 15193971647, 15107685330, 15020881960, 14933552361, 14845699121,
  14757318871, 14668408195, 14578963625, 14488981642, 14398452483, 14307378721, 14215756675, 14123582619, 14030852744, 13937556729,
  13843697133, 13749269992, 13654271251, 13558696801, 13462542466, 13365804004, 13268477098, 13170550435, 13072026487, 12972900716,
  12873168503, 12772825148, 12671865870, 12570373575, 12468416641, 12365813730, 12262574454, 12158678534, 12054120469, 11948910047,
  11843026180, 11736463075, 11629309848, 11521465307, 11412923271, 11303677464, 11193721448, 11083048668, 10971652447, 10859543082,
  10746696410, 10633105310, 10518762466, 10403678433, 10287827530, 10171201968, 10053812455, 9935632053, 9816709955, 9696999302,
  9576471838, 9455118558, 9332930184, 9209897220, 9086030776, 8961299941, 8835694433, 8709203712, 8581816897, 8453545300,
  8324354907, 8194233861, 8063169974, 7931184988, 7798249753, 7664298886, 7529372935, 7393445428, 7256479250, 7118500260,
  6979448298, 6839358788, 6698157335, 6555865139, 6412453410, 6267901324, 6122192971, 5975304078, 5827209168, 5677889343,
  5527320969, 5375479547, 5222341352, 5067874073, 4912073674, 4754884824, 4596275694, 4436212726, 4274660186, 4111579879,
  3946932025, 3780673069, 3612757586, 3443136237, 3271767576, 3098579739, 2923510928, 2746494114, 2567455775, 2386315222,
  2202984030, 2017363637, 1829348483, 1638807473, 1445599642, 1249562888, 1050507625, 848211332, 642402349, 432748898,
  218830512, 0]

private def eVec130 : List Nat :=
[0, 10152151, 20263320, 30333188, 40361439, 50347763, 60291850, 70193397, 80052100, 89867663,
  99639789, 109368189, 119052572, 128692654, 138288154, 147838794, 157344297, 166804393, 176218814, 185587293,
  194909570, 204185385, 213414483, 222596612, 231731524, 240818973, 249858716, 258850515, 267794133, 276689337,
  285535899, 294333591, 303082191, 311781478, 320431236, 329031251, 337581313, 346081213, 354530747, 362929714,
  371277916, 379575157, 387821246, 396015993, 404159212, 412250721, 420290338, 428277887, 436213195, 444096088,
  451926401, 459703967, 467428623, 475100211, 482718574, 490283558, 497795013, 505252790, 512656744, 520006733,
  527302617, 534544260, 541731528, 548864289, 555942415, 562965781, 569934262, 576847740, 583706096, 590509215,
  597256985, 603949296, 610586042, 617167117, 623692420, 630161851, 636575314, 642932714, 649233960, 655478963,
  661667635, 667799893, 673875655, 679894841, 685857374, 691763183, 697612199, 703404359, 709139604, 714817878,
  720439131, 726003317, 731510393, 736960320, 742353064, 747688595, 752966886, 758187914, 763351660, 768458109,
  773507248, 778499069, 783433568, 788310743, 793130597, 797893135, 802598365, 807246300, 811836956, 816370350,
  820846503, 825265442, 829627192, 833931786, 838179255, 842369637, 846502971, 850579298, 854598664, 858561115,
  862466701, 866315476, 870107494, 873842813, 877521493, 881143597, 884709190, 888218338, 891671111, 895067582,
  898407825, 901691915, 904919931, 908091955, 911208067, 914268354, 917272901, 920221798, 923115134, 925953003,
  928735499, 931462718, 934134758, 936751719, 939313702, 941820811, 944273149, 946670825, 949013945, 951302619,
  953536959, 955717078, 957843089, 959915108, 961933253, 963897641, 965808392, 967665628, 969469471, 971220045,
  972917475, 974561887, 976153408, 977692168, 979178295, 980611921, 981993178, 983322198, 984599117, 985824068,
  986997189, 988118616, 989188488, 990206942, 991174121, 992090163, 992955211, 993769408, 994532896, 995245821,
  995908326, 996520557, 997082662, 997594787, 998057080, 998469689, 998832765, 999146456, 999410913, 999626287,
  999792731, 999910395, 999979434, 1000000000, 999972247, 999896330, 999772403, 999600622, 999381142, 999114120,
  998799712, 998438076, 998029368, 997573747, 997071371, 996522397, 995926986, 995285296, 994597486, 993863716,
  993084147, 992258938, 991388250, 990472244, 989511268, 988505668, 987455788, 986361967, 985224545, 984043856,
  982820233, 981554007, 980245506, 978895053, 977502973, 976069585, 974595207, 973080155, 971524741, 969929276,
  968294067, 966619422, 964905642, 963153029, 961361882, 959532497, 957665168, 955760187, 953817844, 951838426,
  949822219, 947769505, 945680565, 943555678, 941395120, 939199166, 936968088, 934702156, 932401638, 930066801,
  927697908, 925295222, 922859001, 920389505, 917886989, 915351707, 912783912, 910183853, 907551778, 904887934,
  902192565, 899465914, 896708221, 893919726, 891100664, 888251271, 885371781, 882462425, 879523433, 876555032,
  873557449, 870530909, 867475633, 864391844, 861279760, 858139600, 854971579, 851775911, 848552809, 845302484,
  842025146, 838721002, 835390259, 832033121, 828649791, 825240471, 821805361, 818344658, 814858560, 811347263,
  807810959, 804249842, 800664102, 797053929, 793419510, 789761033, 786078681, 782372640, 778643090, 774890214,
  771114190, 767315196, 763493409, 759649005, 755782157, 751893038, 747981820, 744048672, 740093762, 736117260,
  732119330, 728100137, 724059845, 719998616, 715916612, 711813992, 707690914, 703547536, 699384015, 695200505,
  690997159, 686774131, 682531572, 678269633, 673988461, 669688205, 665369013, 661031029, 656674398, 652299264,
  647905769, 643494053, 639064259, 634616523, 630150985, 625667782, 621167048, 616648920, 612113530, 607561013,
  602991498, 598405118, 593802002, 589198886, 584595770, 579992654, 575389538, 570786422, 566183306, 561580190,
  556977074, 552373958, 547770842, 543167726, 538564610, 533961494, 529358378, 524755262, 520152146, 515549030,
  510945914, 506342798, 501739682, 497136566, 492533450, 487930334, 483327218, 478724102, 474120986, 469517870,
  464914754, 460311638, 455708522, 451105406, 446502290, 441899174, 437296058, 432692942, 428089826, 423486710,
  418883594, 414280478, 409677362, 405074246, 400471130, 395868014, 391264898, 386661782, 382058666, 377455550,
  372852434, 368249318, 363646202, 359043086, 354439970, 349836854, 345233738, 340630622, 336027506, 331424390,
  326821274, 322218158, 317615042, 313011926, 308408810, 303805694, 299202578, 294599462, 289996346, 285393230,
  280790114, 276186998, 271583882, 266980766, 262377650, 257774534, 253171418, 248568302, 243965186, 239362070,
  234758954, 230155838, 225552722, 220949606, 216346490, 211743374, 207140258, 202537142, 197934026, 193330910,
  188727794, 184124678, 179521562, 174918446, 170315329, 165712212, 161109095, 156505978, 151902861, 147299744,
  142696627, 138093510, 133490393, 128887276, 124284159, 119681042, 115077925, 110474808, 105871691, 101268574,
  96665457, 92062340, 87459223, 82856106, 78252989, 73649872, 69046755, 64443638, 59840521, 55237404,
  50634287, 46031170, 41428053, 36824936, 32221819, 27618702, 23015585, 18412468, 13809351, 9206234,
  4603117, 0]

private def u130 : List Nat :=
[0, 170288504, 339857099, 508705800, 676834622, 844243582, 1010932695, 1176901981, 1342151461, 1506681157,
  1670491093, 1833581292, 1995951780, 2157602585, 2318533735, 2478745260, 2638237189, 2797009554, 2955062388, 3112395725,
  3269009600, 3424904046, 3580079100, 3734534799, 3888271181, 4041288285, 4193586147, 4345164808, 4496024307, 4646164683,
  4795585977, 4944288229, 5092271477, 5239535762, 5386081123, 5531907600, 5677015233, 5821404058, 5965074114, 6108025439,
  6250258068, 6391772036, 6532567379, 6672644128, 6812002315, 6950641970, 7088563122, 7225765796, 7362250019, 7498015811,
  7633063193, 7767392183, 7901002796, 8033895044, 8166068937, 8297524479, 8428261674, 8558280521, 8687581014, 8816163145,
  8944026902, 9071172265, 9197599212, 9323307715, 9448297741, 9572569252, 9696122203, 9818956543, 9941072213, 10062469149,
  10183147279, 10303106523, 10422346792, 10540867990, 10658670011, 10775752737, 10892116043, 11007759792, 11122683835, 11236888011,
  11350372145, 11463136049, 11575179517, 11686502330, 11797104249, 11906985055, 12016144545, 12124582535, 12232298856, 12339293357,
  12445565899, 12551116367, 12655944656, 12760050675, 12863434348, 12966095613, 13068034421, 13169250737, 13269744540, 13369515818,
  13468564574, 13566890821, 13664494585, 13761375901, 13857534817, 13952971389, 14047685683, 14141677776, 14234947753, 14327495706,
  14419321738, 14510425959, 14600808486, 14690469444, 14779408965, 14867627188, 14955124257, 15041900322, 15127955539, 15213290071,
  15297904081, 15381797740, 15464971222, 15547424705, 15629158371, 15710172409, 15790467022, 15870042413, 15948898786, 16027036347,
  16104455302, 16181155857, 16257138220, 16332402593, 16406949187, 16480778210, 16553889868, 16626284364, 16697961900, 16768922672,
  16839166876, 16908694703, 16977506340, 17045601970, 17112981771, 17179645917, 17245594576, 17310827910, 17375346076, 17439149223,
  17502237498, 17564611038, 17626269975, 17687214432, 17747444522, 17806960349, 17865762009, 17923849587, 17981223157, 18037882781,
  18093828511, 18149060388, 18203578439, 18257382678, 18310473105, 18362849709, 18414512465, 18465461329, 18515696244, 18565217136,
  18614023912, 18662116465, 18709494666, 18756158371, 18802107413, 18847341606, 18891860744, 18935664597, 18978752913, 19021125417,
  19062781809, 19103721763, 19143944927, 19183450922, 19222239339, 19260309740, 19297661658, 19334294592, 19370208009, 19405401339,
  19439873976, 19473625275, 19506654551, 19538961078, 19570544085, 19601402754, 19631536220, 19660943566, 19689623822, 19717575958,
  19744798886, 19771291452, 19797052433, 19822080533, 19846374378, 19869932509, 19892753374, 19914835322, 19936176593, 19956775304,
  19976629439, 19995736828, 20014095128, 20031701783, 20048558916, 20064668695, 20080033168, 20094654222, 20108533789, 20121673765,
  20134076729, 20145743900, 20156677103, 20166878128, 20176348728, 20185090616, 20193105471, 20200394932, 20206960602, 20212804001,
  20217926656, 20222330058, 20226015660, 20228984876, 20231239083, 20232779571, 20233607642, 20233724558, 20233131544, 20231829784,
  20229820377, 20227104430, 20223683012, 20219557153, 20214727843, 20209196033, 20202962633, 20196028514, 20188394453, 20180061239,
  20171029620, 20161300304, 20150873957, 20139751203, 20127933299, 20115422018, 20102217724, 20088320853, 20073731682, 20058450443,
  20042477440, 20025812816, 20008456665, 19990409767, 19971672118, 19952243666, 19932124311, 19911313905, 19889812250, 19867619098,
  19844734283, 19821157454, 19796888207, 19771926087, 19746270721, 19719921543, 19692877931, 19665139351, 19636705065, 19607574719,
  19577747601, 19547222788, 19515999295, 19484076072, 19451452005, 19418126073, 19384097027, 19349363546, 19313924240, 19277777646,
  19240922397, 19203356879, 19165079395, 19126088169, 19086381607, 19045957901, 19004814755, 18962950203, 18920362090, 18877047992,
  18833005702, 18788232569, 18742726233, 18696483780, 18649502483, 18601779414, 18553311506, 18504095595, 18454128353, 18403406283,
  18351925769, 18299683040, 18246674168, 18192895070, 18138341448, 18083009003, 18026893048, 17969988684, 17912290793, 17853794020,
  17794492758, 17734381138, 17673453000, 17611701882, 17549120993, 17485703275, 17421441171, 17356326708, 17290351458, 17223506492,
  17155782329, 17087168881, 17017655380, 16947230328, 16875881307, 16803594910, 16730356587, 16656150441, 16580958987, 16504762783,
  16427539985, 16349265682, 16269910177, 16190079024, 16109780145, 16029000161, 15947720088, 15865947866, 15783680616, 15701009033,
  15617758816, 15534010252, 15449760328, 15365005992, 15279744148, 15193971659, 15107685342, 15020881972, 14933552372, 14845699132,
  14757318882, 14668408206, 14578963636, 14488981653, 14398452494, 14307378732, 14215756686, 14123582630, 14030852754, 13937556739,
  13843697143, 13749270002, 13654271261, 13558696811, 13462542476, 13365804014, 13268477108, 13170550445, 13072026496, 12972900725,
  12873168512, 12772825157, 12671865879, 12570373584, 12468416650, 12365813739, 12262574463, 12158678543, 12054120478, 11948910055,
  11843026188, 11736463083, 11629309856, 11521465315, 11412923279, 11303677472, 11193721456, 11083048676, 10971652455, 10859543089,
  10746696417, 10633105317, 10518762473, 10403678440, 10287827537, 10171201975, 10053812462, 9935632060, 9816709962, 9696999308,
  9576471844, 9455118564, 9332930190, 9209897226, 9086030782, 8961299947, 8835694439, 8709203718, 8581816903, 8453545306,
  8324354912, 8194233866, 8063169979, 7931184993, 7798249758, 7664298891, 7529372940, 7393445433, 7256479255, 7118500265,
  6979448302, 6839358792, 6698157339, 6555865143, 6412453414, 6267901328, 6122192975, 5975304082, 5827209172, 5677889347,
  5527320972, 5375479550, 5222341355, 5067874076, 4912073677, 4754884827, 4596275697, 4436212729, 4274660189, 4111579882,
  3946932028, 3780673071, 3612757588, 3443136239, 3271767578, 3098579741, 2923510930, 2746494116, 2567455777, 2386315224,
  2202984032, 2017363638, 1829348484, 1638807474, 1445599643, 1249562889, 1050507626, 848211333, 642402350, 432748899,
  218830513, 0]

private def c172_m0 : List Nat :=
[0, 140835691, 281078402, 420728233, 559785286, 698249665, 836121476, 973400831, 1110087840, 1246182616,
  1381685272, 1516595925, 1650914691, 1784641690, 1917777041, 2050320865, 2182273284, 2313634421, 2444404399, 2574583342,
  2704171375, 2833168623, 2961575210, 3089391261, 3216616902, 3343252257, 3469297450, 3594752605, 3719617846, 3843893295,
  3967579074, 4090675304, 4213182104, 4335099593, 4456427888, 4577167104, 4697317355, 4816878754, 4935851410, 5054235431,
  5172030923, 5289237993, 5405856750, 5521887300, 5637329747, 5752184190, 5866450725, 5980129445, 6093220439, 6205723792,
  6317639587, 6428967903, 6539708815, 6649862392, 6759428699, 6868407796, 6976799736, 7084604569, 7191822339, 7298453083,
  7404496833, 7509953615, 7614823448, 7719106346, 7822802316, 7925911358, 8028433466, 8130368628, 8231716825, 8332478029,
  8432652205, 8532239308, 8631239287, 8729652081, 8827477620, 8924715825, 9021366608, 9117429871, 9212905507, 9307793397,
  9402093413, 9495805416, 9588929257, 9681464774, 9773411794, 9864770132, 9955539590, 10045719957, 10135311010, 10224312511,
  10312724208, 10400545836, 10487777114, 10574417746, 10660467420, 10745925808, 10830792565, 10915067328, 10998749716, 11081839331,
  11164335753, 11246238544, 11327547246, 11408261379, 11488380439, 11567903902, 11646831217, 11725161809, 11802895076, 11880030390,
  11956567094, 12032504500, 12107841891, 12182578515, 12256713587, 12330246284, 12403175746, 12475501071, 12547221314, 12618335484,
  12688842541, 12758741392, 12828030887, 12896709814, 12964776893, 13032230771, 13099070011, 13165293083, 13230898351, 13295884050,
  13360251548, 13424002194, 13487137320, 13549658239, 13611566606, 13672864224, 13733552336, 13793632168, 13853104903, 13911971732,
  13970233827, 14027892343, 14084948417, 14141403144, 14197257625, 14252512944, 14307170167, 14361230342, 14414694474, 14467563522,
  14519838482, 14571520384, 14622610134, 14673108591, 14723016706, 14772335385, 14821065543, 14869208215, 14916764223, 14963734343,
  15010119360, 15055920098, 15101137305, 15145771711, 15189824027, 15233294945, 15276185140, 15318495297, 15360226081, 15401378110,
  15441951982, 15481948306, 15521367674, 15560210718, 15598477990, 15636169927, 15673287012, 15709829706, 15745798997, 15781194851,
  15816017704, 15850267969, 15883946041, 15917052294, 15949587082, 15981550737, 16012943572, 16043765844, 16074017823, 16103699759,
  16132811880, 16161354392, 16189327480, 16216731271, 16243565907, 16269831507, 16295528167, 16320655961, 16345214902, 16369205019,
  16392626316, 16415478775, 16437762354, 16459476986, 16480622580, 16501199021, 16521206128, 16540643736, 16559511654, 16577809666,
  16595537529, 16612694975, 16629282218, 16645299869, 16660747481, 16675624666, 16689930919, 16703665708, 16716828558, 16729418877,
  16741436041, 16752879948, 16763749909, 16774045203, 16783765075, 16792908739, 16801475374, 16809464125, 16816874203, 16823704681,
  16829954598, 16835622956, 16840708822, 16845211121, 16849128738, 16852460627, 16855205592, 16857362728, 16858930865, 16859908674,
  16860294782, 16860087770, 16859286171, 16857888593, 16855893470, 16853299187, 16850104076, 16846306415, 16841904559, 16836896675,
  16831280870, 16825055191, 16818217825, 16810766797, 16802699766, 16794014638, 16784709178, 16774780948, 16764227675, 16753046749,
  16741235780, 16728791961, 16715712623, 16701994945, 16687636002, 16672632792, 16656982191, 16640680944, 16623725704, 16606113006,
  16587839264, 16568900773, 16549293662, 16529014059, 16508057792, 16486420528, 16464097764, 16441084814, 16417376798, 16392968632,
  16367855008, 16342030384, 16315488963, 16288224740, 16260231325, 16231502007, 16202029721, 16171807017, 16140826016, 16109078369,
  16076555202, 16043247076, 16009143841, 15974234584, 15938507509, 15901949779, 15864547330, 15826284588, 15787144120, 15747106108,
  15706146712, 15664802951, 15623073121, 15580955490, 15538448318, 15495611444, 15452472114, 15408935906, 15365001018, 15320661362,
  15275919362, 15230773159, 15185220872, 15139260602, 15092886040, 15046099638, 14998899436, 14951283451, 14903249682, 14854791584,
  14805902526, 14756589552, 14706859788, 14656692623, 14606081198, 14555042060, 14503568318, 14451662510, 14399346327, 14346583993,
  14293368364, 14239701932, 14185592124, 14131026735, 14076003335, 14020519456, 13964572620, 13908160307, 13851285071, 13793944364,
  13736130432, 13677840619, 13619077513, 13559838425, 13500131276, 13439942683, 13379253660, 13318072145, 13256395255, 13194313682,
  13131653123, 13068493862, 13004832883, 12940667131, 12875993507, 12810808870, 12745110035, 12678893773, 12612150905, 12544884016,
  12477089733, 12408764637, 12339905256, 12270508068, 12200563306, 12130073539, 12059035082, 11987444206, 11915297099, 11842583434,
  11769305767, 11695460130, 11621042462, 11546048651, 11470474518, 11394315814, 11317568219, 11240220413, 11162274866, 11083727034,
  11004572293, 10924805938, 10844423182, 10763506926, 10682125543, 10600097688, 10517432969, 10434111100, 10350126575, 10265489175,
  10180177806, 10094186668, 10007604871, 9920331216, 9832359515, 9743683485, 9654296681, 9564192540, 9473364376, 9381822480,
  9289542680, 9196517847, 9102740656, 9008221653, 8912935149, 8816873344, 8720046936, 8622428978, 8524068653, 8424919090,
  8324952024, 8224158437, 8122529040, 8020054325, 7916745389, 7812571308, 7707521787, 7601586271, 7494753865, 7387035866,
  7278398244, 7168829127, 7058316310, 6946881517, 6834495579, 6721093095, 6606714593, 6491333580, 6374912919, 6257478447,
  6138969979, 6019422915, 5898762834, 5777010908, 5654138318, 5530124209, 5404952640, 5278599303, 5151038685, 5022251850,
  4892215123, 4760903961, 4628294594, 4494354661, 4359080073, 4222415442, 4084328879, 3944786758, 3803753275, 3661190156,
  3517057537, 3371311770, 3223907327, 3074794756, 2923932486, 2771248512, 2616680877, 2460162375, 2301619279, 2140970663,
  1978127826, 1812991881, 1645456877, 1475391243, 1302653416, 1127080526, 948481965, 766633779, 581262160, 392031747,
  198514912, 0]

private def c172_out : List Nat :=
[0, 140832401, 281071840, 420718417, 559772234, 698233395, 836102007, 973378180, 1110062026, 1246153657,
  1381653187, 1516560732, 1650876409, 1784600337, 1917732636, 2050273427, 2182222832, 2313580973, 2444347974, 2574523959,
  2704109053, 2833103380, 2961507066, 3089320235, 3216543013, 3343175524, 3469217892, 3594670242, 3719532696, 3843805378,
  3967488409, 4090581910, 4213086001, 4335000800, 4456326424, 4577062989, 4697210609, 4816769395, 4935739458, 5054120906,
  5171913844, 5289118380, 5405734622, 5521762677, 5637202648, 5752054635, 5866318734, 5979995038, 6093083635, 6205584611,
  6317498048, 6428824026, 6539562620, 6649713899, 6759277927, 6868254764, 6976644465, 7084447078, 7191662647, 7298291210,
  7404332799, 7509787440, 7614655152, 7718935949, 7822629837, 7925736817, 8028256883, 8130190023, 8231536217, 8332295438,
  8432467650, 8532052810, 8631050865, 8729461755, 8827285409, 8924521750, 9021170688, 9117232126, 9212705956, 9307592060,
  9401890310, 9495600567, 9588722682, 9681256492, 9773201825, 9864558496, 9955326306, 10045505045, 10135094489, 10224094401,
  10312504529, 10400324607, 10487554354, 10574193475, 10660241657, 10745698573, 10830563877, 10914837207, 10998518182, 11081606402,
  11164101450, 11246002886, 11327310252, 11408023068, 11488140831, 11567663016, 11646589072, 11724918424, 11802650471, 11879784584,
  11956320106, 12032256350, 12107592597, 12182328097, 12256462064, 12329993675, 12402922070, 12475246347, 12546965561, 12618078721,
  12688584787, 12758482666, 12827771208, 12896449201, 12964515365, 13031968346, 13098806708, 13165028921, 13230633348, 13295618225,
  13359984919, 13423734780, 13486869139, 13549389310, 13611296947, 13672593853, 13733281271, 13793360427, 13852832504, 13911698692,
  13969960164, 14027618074, 14084673560, 14141127716, 14196981643, 14252236425, 14306893128, 14360952800, 14414416446, 14467285025,
  14519559532, 14571240998, 14622330327, 14672828380, 14722736107, 14772054414, 14820784216, 14868926548, 14916482232, 14963452043,
  15009836767, 15055637227, 15100854172, 15145488331, 15189540415, 15233011117, 15275901111, 15318211082, 15359941695, 15401093568,
  15441667298, 15481663495, 15521082750, 15559925696, 15598192884, 15635884752, 15673001782, 15709544435, 15745513699, 15780909541,
  15815732395, 15849982675, 15883660776, 15916767072, 15949301916, 15981265640, 16012658558, 16043480926, 16073733014, 16103415072,
  16132527328, 16161069988, 16189043238, 16216447204, 16243282027, 16269547826, 16295244698, 16320372717, 16344931896, 16368922263,
  16392343823, 16415196557, 16437480423, 16459195354, 16480341259, 16500918023, 16520925465, 16540363420, 16559231697, 16577530079,
  16595258325, 16612416165, 16629003813, 16645021881, 16660469922, 16675347546, 16689654250, 16703389500, 16716552823, 16729143626,
  16741161285, 16752605698, 16763476176, 16773771997, 16783492408, 16792636621, 16801203815, 16809193136, 16816603794, 16823434864,
  16829685383, 16835354353, 16840440841, 16844943772, 16848862032, 16852194574, 16854940201, 16857098010, 16858666829, 16859645330,
  16860032140, 16859825840, 16859024963, 16857628116, 16855633734, 16853040201, 16849845849, 16846048957, 16841647880, 16836640783,
  16831025775, 16824800903, 16817964352, 16810514149, 16802447951, 16793763665, 16784459056, 16774531686, 16763979282, 16752799234,
  16740989152, 16728546228, 16715467793, 16701751027, 16687393005, 16672390725, 16656741062, 16640440761, 16623486475, 16605874740,
  16587601969, 16568664457, 16549058333, 16528779725, 16507824461, 16486188208, 16463866463, 16440854540, 16417147559, 16392740436,
  16367627863, 16341804298, 16315263943, 16288000793, 16260008459, 16231280229, 16201809039, 16171587438, 16140607548, 16108861020,
  16076338979, 16043031986, 16008929891, 15974021781, 15938295860, 15901739291, 15864338010, 15826076443, 15786937158, 15746900336,
  15705942136, 15664599572, 15622870938, 15580754503, 15538248527, 15495412849, 15452274715, 15408739704, 15364806013, 15320467553,
  15275726749, 15230581742, 15185030652, 15139071578, 15092698213, 15045913008, 14998714002, 14951099214, 14903066642, 14854609740,
  14805721879, 14756410101, 14706681533, 14656515564, 14605905335, 14554867393, 14503394847, 14451490236, 14399175249, 14346414111,
  14293199678, 14239534442, 14185425830, 14130861637, 14075839433, 14020356750, 13964411110, 13907999993, 13851125954, 13793786443,
  13735973707, 13677685090, 13618923180, 13559685289, 13499979336, 13439791940, 13379104113, 13317923795, 13256248101, 13194167725,
  13131508363, 13068350298, 13004690515, 12940525959, 12875853531, 12810670090, 12744972451, 12678757385, 12612015713, 12544750020,
  12476956934, 12408633034, 12339774850, 12270378858, 12200435292, 12129946722, 12058909462, 11987319783, 11915173872, 11842461404,
  11769184934, 11695340493, 11620924022, 11545931408, 11470358471, 11394200963, 11317454564, 11240107955, 11162163604, 11083616968,
  11004463423, 10924698264, 10844316704, 10763401644, 10682021457, 10599994799, 10517331276, 10434010603, 10350027275, 10265391072,
  10180080899, 10094090957, 10007510357, 9920237898, 9832267393, 9743592559, 9654206951, 9564104006, 9473277039, 9381736339,
  9289457736, 9196434100, 9102658105, 9008140298, 8912854990, 8816794381, 8719969170, 8622352409, 8523993280, 8424844914,
  8324879044, 8224086654, 8122458454, 8019984935, 7916677195, 7812504310, 7707455985, 7601521665, 7494690456, 7386973654,
  7278337229, 7168769309, 7058257688, 6946824091, 6834439350, 6721038062, 6606660756, 6491280939, 6374861474, 6257428198,
  6138920927, 6019375060, 5898716175, 5776965446, 5654094052, 5530081140, 5404910767, 5278558627, 5150999205, 5022213566,
  4892178036, 4760868071, 4628259900, 4494321164, 4359047772, 4222384338, 4084298971, 3944758047, 3803725760, 3661163838,
  3517032415, 3371287844, 3223884597, 3074773223, 2923912149, 2771229371, 2616662933, 2460145627, 2301603727, 2140956307,
  1978114666, 1812979917, 1645446110, 1475381672, 1302645041, 1127073348, 948475983, 766628994, 581258571, 392029354,
  198513715, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 471 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 341 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 87816879 88497630 1000000 tailC_130_1024 341 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 210365464967 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    210365464967 * 680751 ^ 60 ≤ 21 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 21 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 471, (runPrimalTours 471 130 1024 60 (gsInitList180 471)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 471) (b := 130) (epsP := 1024) (s_sub_b := 341) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 87816879) (bp := 88497630) (p := 680751) (q := 1000000)
    (D := 1000000000) (A := 210365464967) (B := 21) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 471 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 299) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 471 172 44000 11 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 299) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 471 172 44000 25 u130 = c172_out := by
  have ha0 : runPrimalTours 471 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 471 172 44000 25 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 471 172 44000 t u130) (show (25 : Nat) = 14 + 11 from rfl)).trans
      ((runPrimalTours_add 471 172 44000 14 11 u130).trans
        ((congrArg (runPrimalTours 471 172 44000 11) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 471 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 471 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 140832399 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 471 W14_D_FIN W14_EPS_172 (runCone 471 w14OuterCone c172_out) = 140832399 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 140832399 D24 (664954 * 664954) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 471 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 471 471 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 471 471 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 471, (gsSchedUQ24_180 471 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 471 w14OuterStages = (runPrimalTours 471 172 W14_EPS_172 25 (runPrimalTours 471 130 W14_EPS_PRE 60 (gsInitList180 471))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 471 w14OuterStages = (runPrimalTours 471 172 44000 25 (runPrimalTours 471 130 1024 60 (gsInitList180 471))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 25 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 471 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 471) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 471) (le_refl 471)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 471) (le_refl 471)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 140832399 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 471 W14_D_FIN W14_EPS_172
            (runCone 471 w14OuterCone (gsSchedUQ24_180 471 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 471 W14_D_FIN W14_EPS_172 (runCone 471 w14OuterCone c172_out) := hmono_n
      _ = 140832399 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((140832399 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((664954 * 664954 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
