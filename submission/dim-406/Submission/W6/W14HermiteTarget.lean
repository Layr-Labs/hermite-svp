import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 406` Hermite Multiplier (`gamma = 379824 / 10000 = 37.982400`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x18` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `122041584` (`gamma_exact = 37.982390 <= 37.982400`).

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
def W14_GAMMA_NUM : Nat := 379824
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 18 W14_EPS_172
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
[0, 1022984640, 2040917504, 3053798592, 4061627904, 5064405440, 6062131200, 7054805184, 8042427392, 9024997824,
  10002516480, 10974983360, 11942398464, 12904761792, 13862073344, 14814333120, 15761541120, 16703697344, 17640801792, 18572854464,
  19499855360, 20421804480, 21338701824, 22250547392, 23157341184, 24059083200, 24955773440, 25847411904, 26733998592, 27615533504,
  28492016640, 29363448000, 30229827584, 31091155392, 31947431424, 32798655680, 33644828160, 34485948864, 35322017792, 36153034944,
  36979000320, 37799913920, 38615775744, 39426585792, 40232344064, 41033050560, 41828705280, 42619308224, 43404859392, 44185358784,
  44960806400, 45731202240, 46496546304, 47256838592, 48012079104, 48762267840, 49507404800, 50247489984, 50982523392, 51712505024,
  52437434880, 53157312960, 53872139264, 54581913792, 55286636544, 55986307520, 56680926720, 57370494144, 58055009792, 58734473664,
  59408885760, 60078246080, 60742554624, 61401811392, 62056016384, 62705169600, 63349271040, 63988320704, 64622318592, 65251264704,
  65875159040, 66494001600, 67107792384, 67716531392, 68320218624, 68918854080, 69512437760, 70100969664, 70684449792, 71262878144,
  71836254720, 72404579520, 72967852544, 73526073792, 74079243264, 74627360960, 75170426880, 75708441024, 76241403392, 76769313984,
  77292172800, 77809979840, 78322735104, 78830438592, 79333090304, 79830690240, 80323238400, 80810734784, 81293179392, 81770572224,
  82242913280, 82710202560, 83172440064, 83629625792, 84081759744, 84528841920, 84970872320, 85407850944, 85839777792, 86266652864,
  86688476160, 87105247680, 87516967424, 87923635392, 88325251584, 88721816000, 89113328640, 89499789504, 89881198592, 90257555904,
  90628861440, 90995115200, 91356317184, 91712467392, 92063565824, 92409612480, 92750607360, 93086550464, 93417441792, 93743281344,
  94064069120, 94379805120, 94690489344, 94996121792, 95296702464, 95592231360, 95882708480, 96168133824, 96448507392, 96723829184,
  96994099200, 97259317440, 97519483904, 97774598592, 98024661504, 98269672640, 98509632000, 98744539584, 98974395392, 99199199424,
  99418951680, 99633652160, 99843300864, 100047897792, 100247442944, 100441936320, 100631377920, 100815767744, 100995105792, 101169392064,
  101338626560, 101502809280, 101661940224, 101816019392, 101965046784, 102109022400, 102247946240, 102381818304, 102510638592, 102634407104,
  102753123840, 102866788800, 102975401984, 103078963392, 103177473024, 103270930880, 103359336960, 103442691264, 103520993792, 103594244544,
  103662443520, 103725590720, 103783686144, 103836729792, 103884721664, 103927661760, 103965550080, 103998386624, 104026171392, 104048904384,
  104066585600, 104079215040, 104086792704, 104089318592, 104086792704, 104079215040, 104066585600, 104048904384, 104026171392, 103998386624,
  103965550080, 103927661760, 103884721664, 103836729792, 103783686144, 103725590720, 103662443520, 103594244544, 103520993792, 103442691264,
  103359336960, 103270930880, 103177473024, 103078963392, 102975401984, 102866788800, 102753123840, 102634407104, 102510638592, 102381818304,
  102247946240, 102109022400, 101965046784, 101816019392, 101661940224, 101502809280, 101338626560, 101169392064, 100995105792, 100815767744,
  100631377920, 100441936320, 100247442944, 100047897792, 99843300864, 99633652160, 99418951680, 99199199424, 98974395392, 98744539584,
  98509632000, 98269672640, 98024661504, 97774598592, 97519483904, 97259317440, 96994099200, 96723829184, 96448507392, 96168133824,
  95882708480, 95592231360, 95296702464, 94996121792, 94690489344, 94379805120, 94064069120, 93743281344, 93417441792, 93086550464,
  92750607360, 92409612480, 92063565824, 91712467392, 91356317184, 90995115200, 90628861440, 90257555904, 89881198592, 89499789504,
  89113328640, 88721816000, 88325251584, 87923635392, 87516967424, 87105247680, 86688476160, 86266652864, 85839777792, 85407850944,
  84970872320, 84528841920, 84081759744, 83629625792, 83172440064, 82710202560, 82242913280, 81770572224, 81293179392, 80810734784,
  80323238400, 79830690240, 79333090304, 78830438592, 78322735104, 77809979840, 77292172800, 76769313984, 76241403392, 75708441024,
  75170426880, 74627360960, 74079243264, 73526073792, 72967852544, 72404579520, 71836254720, 71262878144, 70684449792, 70100969664,
  69512437760, 68918854080, 68320218624, 67716531392, 67107792384, 66494001600, 65875159040, 65251264704, 64622318592, 63988320704,
  63349271040, 62705169600, 62056016384, 61401811392, 60742554624, 60078246080, 59408885760, 58734473664, 58055009792, 57370494144,
  56680926720, 55986307520, 55286636544, 54581913792, 53872139264, 53157312960, 52437434880, 51712505024, 50982523392, 50247489984,
  49507404800, 48762267840, 48012079104, 47256838592, 46496546304, 45731202240, 44960806400, 44185358784, 43404859392, 42619308224,
  41828705280, 41033050560, 40232344064, 39426585792, 38615775744, 37799913920, 36979000320, 36153034944, 35322017792, 34485948864,
  33644828160, 32798655680, 31947431424, 31091155392, 30229827584, 29363448000, 28492016640, 27615533504, 26733998592, 25847411904,
  24955773440, 24059083200, 23157341184, 22250547392, 21338701824, 20421804480, 19499855360, 18572854464, 17640801792, 16703697344,
  15761541120, 14814333120, 13862073344, 12904761792, 11942398464, 10974983360, 10002516480, 9024997824, 8042427392, 7054805184,
  6062131200, 5064405440, 4061627904, 3053798592, 2040917504, 1022984640, 0]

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
[0, 147130707, 293542803, 439236230, 584210923, 728466810, 872003810, 1014821836, 1156920791, 1298300568,
  1438961051, 1578902114, 1718123620, 1856625420, 1994407352, 2131469242, 2267810902, 2403432127, 2538332697, 2672512373,
  2805970935, 2938708182, 3070723929, 3202018007, 3332590264, 3462440563, 3591568788, 3719974834, 3847658610, 3974620040,
  4100859062, 4226375627, 4351169700, 4475241259, 4598590294, 4721216807, 4843120811, 4964302332, 5084761405, 5204498077,
  5323512406, 5441804457, 5559374306, 5676222039, 5792347749, 5907751538, 6022433516, 6136393800, 6249632515, 6362149793,
  6473945772, 6585020597, 6695374419, 6805007393, 6913919680, 7022111446, 7129582861, 7236334100, 7342365340, 7447676763,
  7552268558, 7656140928, 7759294075, 7861728205, 7963443523, 8064440235, 8164718547, 8264278666, 8363120796, 8461245147,
  8558651927, 8655341342, 8751313595, 8846568887, 8941107416, 9034929377, 9128034961, 9220424355, 9312097742, 9403055300,
  9493297203, 9582823619, 9671634710, 9759730632, 9847111535, 9933777565, 10019728862, 10104965556, 10189487770, 10273295617,
  10356389201, 10438768618, 10520433952, 10601385278, 10681622659, 10761146146, 10839955779, 10918051586, 10995433581, 11072101765,
  11148056126, 11223296639, 11297823260, 11371635932, 11444734580, 11517119113, 11588789423, 11659745381, 11729986843, 11799513642,
  11868325592, 11936422486, 12003804095, 12070470168, 12136420429, 12201654578, 12266172289, 12329973210, 12393056961, 12455423135,
  12517071293, 12578000968, 12638211659, 12697702832, 12756473918, 12814524311, 12871853367, 12928460400, 12984344684, 13039505448,
  13093941874, 13147653097, 13200638200, 13252896212, 13304426105, 13355226790, 13405297112, 13454635850, 13503241707, 13551113309,
  13598249197, 13644647819, 13690307524, 13735226551, 13779403019, 13822834911, 13865520057, 13907456113, 13948640525, 13989075415,
  14028762951, 14067705181, 14105903992, 14143361316, 14180079049, 14216059770, 14251304697, 14285815657, 14319594439, 14352642795,
  14384962440, 14416555052, 14447422270, 14477565697, 14506986853, 14535687265, 14563668424, 14590931782, 14617478755, 14643310718,
  14668428963, 14692834791, 14716529464, 14739514207, 14761790204, 14783358553, 14804220362, 14824376701, 14843828599, 14862577046,
  14880622993, 14897967350, 14914610988, 14930554683, 14945799225, 14960345363, 14974193804, 14987345214, 14999800217, 15011560070,
  15022626545, 15033000008, 15042680894, 15051669480, 15059965997, 15067570751, 15074483883, 15080705489, 15086236348, 15091076456,
  15095225761, 15098684163, 15101451514, 15103527616, 15104912221, 15105605163, 15105606091, 15104914601, 15103530237, 15101452628,
  15098681207, 15095215352, 15091054529, 15086197999, 15080645409, 15074396048, 15067448992, 15059803255, 15051457788, 15042411477,
  15032663302, 15022212012, 15011056288, 14999194739, 14986625901, 14973348410, 14959360648, 14944660921, 14929247452, 14913118646,
  14896272697, 14878707308, 14860420513, 14841410157, 14821673816, 14801209283, 14780013907, 14758085328, 14735420632, 14712017092,
  14687871780, 14662981629, 14637343475, 14610953990, 14583809677, 14555906919, 14527241947, 14497810831, 14467609490, 14436633624,
  14404878937, 14372340739, 14339014132, 14304893997, 14269974981, 14234251476, 14197717612, 14160367230, 14122193869, 14083190737,
  14043350776, 14002666429, 13961129723, 13918732230, 13875465021, 13831318615, 13786282924, 13740347180, 13693499884, 13645728619,
  13597019979, 13547359413, 13496731025, 13445117328, 13392498880, 13338853838, 13284157292, 13228379544, 13172126148, 13115405026,
  13058202799, 13000500482, 12942306018, 12883616525, 12824522699, 12764850239, 12704679431, 12644007264, 12582830685, 12521146598,
  12458951865, 12396243305, 12333017691, 12269265849, 12204990366, 12140187873, 12074854954, 12008988141, 11942583914, 11875632512,
  11808136507, 11740092217, 11671495917, 11602343799, 11532625541, 11462343702, 11391494318, 11320073333, 11248076639, 11175500061,
  11102339356, 11028590207, 10954241300, 10879295109, 10803747095, 10727592639, 10650827041, 10573445520, 10495530982, 10417151805,
  10338126650, 10258465130, 10178146966, 10097166658, 10015533993, 9933227883, 9850242534, 9766667064, 9682400279, 9597436000,
  9511767950, 9425389691, 9338294668, 9250476203, 9161944594, 9072675679, 8982662336, 8891897249, 8800390972, 8708117826,
  8615070021, 8521258265, 8426655619, 8331311277, 8235178380, 8138228673, 8040453150, 7941842533, 7842387326, 7742098639,
  7640945561, 7538917810, 7436004846, 7332195788, 7227501948, 7121889311, 7015346022, 6907859892, 6799452663, 6690095185,
  6579722075, 6468373881, 6356024131, 6242635710, 6128234477, 6012760272, 5896248519, 5778624822, 5659910383, 5540076410,
  5419102081, 5296971485, 5173660349, 5049143196, 4923401128, 4796410511, 4668146846, 4538586408, 4407696886, 4275474244,
  4141863151, 4006831778, 3870346566, 3732371782, 3592869231, 3451799134, 3309117935, 3164780209, 3018736617, 2870945713,
  2721335633, 2569844578, 2416405521, 2260944939, 2103382143, 1943628707, 1781586071, 1617148673, 1450185419, 1280555345,
  1108096347, 932618841, 753900305, 571669079, 385593384, 195252755, 0]

private def eVec130 : List Nat :=
[0, 12550416, 25032048, 37444432, 49787110, 62059634, 74261556, 86392439, 98451850, 110439362,
  122354554, 134197010, 145966322, 157662086, 169283905, 180831386, 192304144, 203701799, 215023975, 226270304,
  237440426, 248533994, 259550668, 270490119, 281352028, 292136083, 302841986, 313469443, 324018172, 334487901,
  344878365, 355189307, 365420481, 375571648, 385642577, 395633048, 405542845, 415371763, 425119604, 434786179,
  444371304, 453874806, 463296516, 472636276, 481893933, 491069341, 500162362, 509172866, 518100727, 526945828,
  535708059, 544387316, 552983499, 561496519, 569926290, 578272734, 586535778, 594715355, 602811405, 610823873,
  618752710, 626597873, 634359324, 642037031, 649630968, 657141112, 664567449, 671909968, 679168662, 686343531,
  693434580, 700441817, 707365257, 714204919, 720960825, 727633005, 734221490, 740726318, 747147530, 753485172,
  759739293, 765909949, 771997196, 778001098, 783921722, 789759136, 795513415, 801184637, 806772883, 812278239,
  817700793, 823040639, 828297870, 833472588, 838564894, 843574895, 848502699, 853348419, 858112170, 862794071,
  867394244, 871912813, 876349905, 880705651, 884980184, 889173641, 893286159, 897317880, 901268947, 905139509,
  908929712, 912639709, 916269655, 919819704, 923290016, 926680751, 929992073, 933224148, 936377141, 939451224,
  942446568, 945363346, 948201735, 950961912, 953644056, 956248348, 958774973, 961224115, 963595961, 965890700,
  968108521, 970249616, 972314179, 974302405, 976214490, 978050632, 979811031, 981495887, 983105403, 984639783,
  986099230, 987483953, 988794157, 990030053, 991191849, 992279757, 993293989, 994234758, 995102280, 995897116,
  996619827, 997270967, 997851087, 998360733, 998800447, 999170767, 999472228, 999705357, 999870682, 999968724,
  1000000000, 999965024, 999864306, 999698350, 999467660, 999172733, 998814064, 998392141, 997907453, 997360482,
  996751706, 996081603, 995350642, 994559292, 993708019, 992797282, 991827539, 990799245, 989712849, 988568798,
  987367536, 986109503, 984795136, 983424868, 981999129, 980518346, 978982942, 977393337, 975749948, 974053190,
  972303472, 970501202, 968646783, 966740619, 964783105, 962774638, 960715609, 958606408, 956447419, 954239027,
  951981611, 949675548, 947321212, 944918975, 942469206, 939972269, 937428529, 934838343, 932202071, 929520067,
  926792682, 924020265, 921203163, 918341720, 915436276, 912487170, 909494738, 906459314, 903381227, 900260806,
  897098378, 893894264, 890648786, 887362261, 884035006, 880667334, 877259555, 873811979, 870324910, 866798655,
  863233512, 859629782, 855987762, 852307746, 848590026, 844834893, 841042634, 837213534, 833347878, 829445946,
  825508017, 821534369, 817525275, 813481010, 809401842, 805288042, 801139874, 796957604, 792741494, 788491804,
  784208792, 779892716, 775543828, 771162382, 766748627, 762302813, 757825187, 753315992, 748775472, 744203867,
  739601417, 734968359, 730304928, 725611359, 720887882, 716134729, 711352126, 706540302, 701699480, 696829883,
  691931734, 687005251, 682050652, 677068155, 672057973, 667020319, 661955405, 656863441, 651771477, 646679513,
  641587549, 636495585, 631403621, 626311657, 621219693, 616127729, 611035765, 605943801, 600851837, 595759873,
  590667909, 585575945, 580483981, 575392017, 570300053, 565208089, 560116125, 555024161, 549932197, 544840233,
  539748269, 534656305, 529564341, 524472377, 519380413, 514288449, 509196485, 504104521, 499012557, 493920593,
  488828629, 483736665, 478644701, 473552737, 468460773, 463368809, 458276845, 453184881, 448092917, 443000953,
  437908989, 432817025, 427725060, 422633095, 417541130, 412449165, 407357200, 402265235, 397173270, 392081305,
  386989340, 381897375, 376805410, 371713445, 366621480, 361529515, 356437550, 351345585, 346253620, 341161655,
  336069690, 330977725, 325885760, 320793795, 315701830, 310609865, 305517900, 300425935, 295333970, 290242005,
  285150040, 280058075, 274966110, 269874145, 264782180, 259690215, 254598250, 249506285, 244414320, 239322355,
  234230390, 229138425, 224046460, 218954495, 213862530, 208770565, 203678600, 198586635, 193494670, 188402705,
  183310740, 178218775, 173126810, 168034845, 162942880, 157850915, 152758950, 147666985, 142575020, 137483055,
  132391090, 127299125, 122207160, 117115195, 112023230, 106931265, 101839300, 96747335, 91655370, 86563405,
  81471440, 76379475, 71287510, 66195545, 61103580, 56011615, 50919650, 45827685, 40735720, 35643755,
  30551790, 25459825, 20367860, 15275895, 10183930, 5091965, 0]

private def u130 : List Nat :=
[0, 147130708, 293542804, 439236231, 584210924, 728466811, 872003811, 1014821837, 1156920792, 1298300569,
  1438961052, 1578902115, 1718123621, 1856625421, 1994407353, 2131469243, 2267810903, 2403432128, 2538332698, 2672512374,
  2805970936, 2938708183, 3070723930, 3202018008, 3332590265, 3462440564, 3591568789, 3719974835, 3847658611, 3974620041,
  4100859063, 4226375628, 4351169701, 4475241260, 4598590295, 4721216808, 4843120812, 4964302333, 5084761406, 5204498078,
  5323512407, 5441804458, 5559374307, 5676222040, 5792347750, 5907751539, 6022433517, 6136393801, 6249632516, 6362149794,
  6473945773, 6585020598, 6695374420, 6805007394, 6913919681, 7022111447, 7129582862, 7236334101, 7342365341, 7447676764,
  7552268559, 7656140929, 7759294076, 7861728206, 7963443524, 8064440236, 8164718548, 8264278667, 8363120797, 8461245148,
  8558651928, 8655341343, 8751313596, 8846568888, 8941107417, 9034929378, 9128034962, 9220424356, 9312097743, 9403055301,
  9493297204, 9582823620, 9671634711, 9759730633, 9847111536, 9933777566, 10019728863, 10104965557, 10189487771, 10273295618,
  10356389202, 10438768619, 10520433953, 10601385279, 10681622660, 10761146147, 10839955780, 10918051587, 10995433582, 11072101766,
  11148056127, 11223296640, 11297823261, 11371635933, 11444734581, 11517119114, 11588789424, 11659745382, 11729986844, 11799513643,
  11868325593, 11936422487, 12003804096, 12070470169, 12136420430, 12201654579, 12266172290, 12329973211, 12393056962, 12455423136,
  12517071294, 12578000969, 12638211660, 12697702833, 12756473919, 12814524312, 12871853368, 12928460401, 12984344685, 13039505449,
  13093941875, 13147653098, 13200638201, 13252896213, 13304426106, 13355226791, 13405297113, 13454635851, 13503241708, 13551113310,
  13598249198, 13644647820, 13690307525, 13735226552, 13779403020, 13822834912, 13865520058, 13907456114, 13948640526, 13989075416,
  14028762952, 14067705182, 14105903993, 14143361317, 14180079050, 14216059771, 14251304698, 14285815658, 14319594440, 14352642796,
  14384962441, 14416555053, 14447422271, 14477565698, 14506986854, 14535687266, 14563668425, 14590931783, 14617478756, 14643310719,
  14668428964, 14692834792, 14716529465, 14739514208, 14761790205, 14783358554, 14804220363, 14824376702, 14843828600, 14862577047,
  14880622994, 14897967351, 14914610989, 14930554684, 14945799226, 14960345364, 14974193805, 14987345215, 14999800218, 15011560071,
  15022626546, 15033000009, 15042680895, 15051669481, 15059965998, 15067570752, 15074483884, 15080705490, 15086236349, 15091076457,
  15095225762, 15098684164, 15101451515, 15103527617, 15104912222, 15105605164, 15105606092, 15104914602, 15103530238, 15101452629,
  15098681208, 15095215353, 15091054530, 15086198000, 15080645410, 15074396049, 15067448993, 15059803256, 15051457789, 15042411478,
  15032663303, 15022212013, 15011056289, 14999194740, 14986625902, 14973348411, 14959360649, 14944660922, 14929247453, 14913118647,
  14896272698, 14878707309, 14860420514, 14841410158, 14821673817, 14801209284, 14780013908, 14758085329, 14735420633, 14712017093,
  14687871781, 14662981630, 14637343476, 14610953991, 14583809678, 14555906920, 14527241948, 14497810832, 14467609491, 14436633625,
  14404878938, 14372340740, 14339014133, 14304893998, 14269974982, 14234251477, 14197717613, 14160367231, 14122193870, 14083190738,
  14043350777, 14002666430, 13961129724, 13918732231, 13875465022, 13831318616, 13786282925, 13740347181, 13693499885, 13645728620,
  13597019980, 13547359414, 13496731026, 13445117329, 13392498881, 13338853839, 13284157293, 13228379545, 13172126149, 13115405027,
  13058202800, 13000500483, 12942306019, 12883616526, 12824522700, 12764850240, 12704679432, 12644007265, 12582830686, 12521146599,
  12458951866, 12396243306, 12333017692, 12269265850, 12204990367, 12140187874, 12074854955, 12008988142, 11942583915, 11875632513,
  11808136508, 11740092218, 11671495918, 11602343800, 11532625542, 11462343703, 11391494319, 11320073334, 11248076640, 11175500062,
  11102339357, 11028590208, 10954241301, 10879295110, 10803747096, 10727592640, 10650827042, 10573445521, 10495530983, 10417151806,
  10338126651, 10258465131, 10178146967, 10097166659, 10015533994, 9933227884, 9850242535, 9766667065, 9682400280, 9597436001,
  9511767951, 9425389692, 9338294669, 9250476204, 9161944595, 9072675680, 8982662337, 8891897250, 8800390973, 8708117827,
  8615070022, 8521258266, 8426655620, 8331311278, 8235178381, 8138228674, 8040453151, 7941842534, 7842387327, 7742098640,
  7640945562, 7538917811, 7436004847, 7332195789, 7227501949, 7121889312, 7015346023, 6907859893, 6799452664, 6690095186,
  6579722076, 6468373882, 6356024132, 6242635711, 6128234478, 6012760273, 5896248520, 5778624823, 5659910384, 5540076411,
  5419102082, 5296971486, 5173660350, 5049143197, 4923401129, 4796410512, 4668146847, 4538586409, 4407696887, 4275474245,
  4141863152, 4006831779, 3870346567, 3732371783, 3592869232, 3451799135, 3309117936, 3164780210, 3018736618, 2870945714,
  2721335634, 2569844579, 2416405522, 2260944940, 2103382144, 1943628708, 1781586072, 1617148674, 1450185420, 1280555346,
  1108096348, 932618842, 753900306, 571669080, 385593385, 195252756, 0]

private def c172_m0 : List Nat :=
[0, 122041683, 243496439, 364364249, 484645085, 604338911, 723445684, 841965352, 959897853, 1077243119,
  1194001070, 1310171618, 1425754665, 1540750103, 1655157815, 1768977672, 1882209535, 1994853255, 2106908670, 2218375607,
  2329253881, 2439543293, 2549243634, 2658354679, 2766876191, 2874807918, 2982149594, 3088900939, 3195061657, 3300631436,
  3405609947, 3509996846, 3613791770, 3716994338, 3819604151, 3921620790, 4023043817, 4123872773, 4224107178, 4323746530,
  4422790303, 4521237946, 4619088885, 4716342518, 4812998216, 4909055323, 5004513150, 5099370980, 5193628062, 5287283610,
  5380336802, 5472786776, 5564632632, 5655873424, 5746508162, 5836535805, 5925955260, 6014765377, 6102964944, 6190552682,
  6277527236, 6363887170, 6449630954, 6534756952, 6619263399, 6703151663, 6786423093, 6869079020, 6951120758, 7032549962,
  7113368434, 7193577417, 7273178137, 7352171777, 7430559528, 7508342562, 7585522034, 7662099081, 7738074796, 7813450282,
  7888226622, 7962404883, 8035986112, 8108971314, 8181361448, 8253157510, 8324360530, 8394971413, 8464991019, 8534420299,
  8603260158, 8671511511, 8739175394, 8806252628, 8872743988, 8938650260, 9003972268, 9068710760, 9132866466, 9196440096,
  9259432344, 9321843883, 9383675398, 9444927555, 9505600971, 9565696244, 9625213983, 9684154779, 9742519265, 9800307993,
  9857521401, 9914159970, 9970224162, 10025714964, 10080632343, 10134976733, 10188748549, 10241948185, 10294576016, 10346632394,
  10398117652, 10449032103, 10499376003, 10549149623, 10598353213, 10646987000, 10695051191, 10742545971, 10789471466, 10835827818,
  10881615146, 10926833546, 10971483092, 11015563798, 11059075691, 11102018777, 11144393037, 11186198428, 11227434884, 11268102313,
  11308200600, 11347729565, 11386689042, 11425078841, 11462898745, 11500148512, 11536827873, 11572937042, 11608476630, 11643446190,
  11677845333, 11711673556, 11744930325, 11777615166, 11809727486, 11841266662, 11872232592, 11902624586, 11932441923, 11961683848,
  11990349575, 12018438283, 12045949118, 12072881290, 12099233873, 12125005904, 12150196386, 12174804386, 12198828829, 12222268599,
  12245122651, 12267389788, 12289069106, 12310159435, 12330659445, 12350567764, 12369882972, 12388603602, 12406728262, 12424255386,
  12441183359, 12457510513, 12473235127, 12488355555, 12502869963, 12516776459, 12530073091, 12542758044, 12554829344, 12566284649,
  12577121866, 12587338760, 12596932892, 12605901990, 12614243443, 12621954862, 12629033438, 12635476504, 12641281238, 12646444715,
  12650963934, 12654835770, 12658056967, 12660624179, 12662533942, 12663782668, 12664366653, 12664282026, 12663524915, 12662091147,
  12659976390, 12657176141, 12653685714, 12649500228, 12644614600, 12639023521, 12632721450, 12625702589, 12617960932, 12609490091,
  12600283354, 12590333657, 12579633549, 12568175151, 12555950114, 12542949564, 12529164062, 12514583458, 12499196839, 12482992408,
  12465957329, 12448077538, 12429337461, 12409719665, 12389204331, 12367767620, 12345946544, 12323739399, 12301144453, 12278159966,
  12254845777, 12231229131, 12207215608, 12182803405, 12157986433, 12132767118, 12107143600, 12081113998, 12054676412, 12027824535,
  12000560818, 11972883301, 11944790001, 11916278917, 11887343504, 11857977131, 11828186842, 11797979763, 11767335282, 11736246541,
  11704730088, 11672779030, 11640395907, 11607602409, 11574362760, 11540669816, 11506526068, 11471938945, 11436896241, 11401395526,
  11365434331, 11329010179, 11292120551, 11254768000, 11216949978, 11178658731, 11139891603, 11100651182, 11060934779, 11020750315,
  10980084407, 10938918068, 10897259238, 10855105033, 10812546145, 10769408271, 10725771694, 10681633400, 10636990332, 10591839393,
  10546177441, 10500001291, 10453307713, 10406087530, 10358343325, 10310071727, 10261269315, 10211932619, 10162058115, 10111636038,
  10060668956, 10009153184, 9957084993, 9904460571, 9851269591, 9797514609, 9743191656, 9688296673, 9632825547, 9576774098,
  9520138079, 9462913169, 9405088048, 9346665185, 9287640037, 9228007980, 9167764309, 9106904238, 9045510667, 8983651969,
  8921146799, 8858004764, 8794205580, 8729743740, 8664629025, 8598840341, 8532371888, 8465312776, 8397561806, 8329112790,
  8259959445, 8190095326, 8119513869, 8048208390, 7976189178, 7903432063, 7829929915, 7755675409, 7680679091, 7604915271,
  7528376150, 7451072427, 7372977154, 7294139513, 7214512635, 7134068253, 7052797351, 6970690639, 6887738609, 6803952358,
  6719300961, 6633774124, 6547361293, 6460051572, 6371856258, 6282741321, 6192694889, 6101704757, 6009792649, 5916929396,
  5823049597, 5728193780, 5632335451, 5535437475, 5437525687, 5338539904, 5238515525, 5137378128, 5035148887, 4931798981,
  4827307557, 4721658673, 4614828021, 4506790088, 4397525938, 4287011896, 4175223419, 4062136737, 3947719489, 3831967586,
  3714825640, 3596261761, 3476242325, 3354731526, 3231691092, 3107081158, 2980858076, 2852976318, 2723386432, 2592046846,
  2458885557, 2323840607, 2186844789, 2047824377, 1906698445, 1763378292, 1617765032, 1469752713, 1319209763, 1165994621,
  1009944416, 850868540, 688543039, 522694105, 352986377, 178992227, 0]

private def c172_out : List Nat :=
[0, 122041586, 243496246, 364363961, 484644703, 604338436, 723445116, 841964691, 959897101, 1077242276,
  1194000137, 1310170595, 1425753553, 1540748903, 1655156528, 1768976298, 1882208075, 1994851710, 2106907041, 2218373894,
  2329252085, 2439541415, 2549241674, 2658352638, 2766874070, 2874805718, 2982147316, 3088898583, 3195059224, 3300628926,
  3405607362, 3509994186, 3613789036, 3716991531, 3819601271, 3921617839, 4023040795, 4123869681, 4224104017, 4323743300,
  4422787005, 4521234581, 4619085453, 4716339020, 4812994653, 4909051695, 5004509459, 5099367226, 5193624246, 5287279732,
  5380332863, 5472782778, 5564628575, 5655869309, 5746503989, 5836531575, 5925950974, 6014761036, 6102960549, 6190548233,
  6277522734, 6363882615, 6449626347, 6534752294, 6619258691, 6703146905, 6786418286, 6869074165, 6951115856, 7032545013,
  7113363439, 7193572377, 7273173053, 7352166650, 7430554358, 7508337349, 7585516779, 7662093785, 7738069460, 7813444906,
  7888221207, 7962399429, 8035980621, 8108965786, 8181355884, 8253151910, 8324354895, 8394965744, 8464985317, 8534414564,
  8603254391, 8671505712, 8739169564, 8806246768, 8872738099, 8938644342, 9003966322, 9068704786, 9132860465, 9196434069,
  9259426291, 9321837804, 9383669294, 9444921427, 9505594819, 9565690069, 9625207786, 9684148561, 9742513026, 9800301733,
  9857515121, 9914153670, 9970217843, 10025708626, 10080625987, 10134970360, 10188742160, 10241941780, 10294569595, 10346625958,
  10398111202, 10449025639, 10499369526, 10549143134, 10598346711, 10646980486, 10695044666, 10742539435, 10789464920, 10835821263,
  10881608582, 10926826974, 10971476512, 11015557210, 11059069096, 11102012175, 11144386428, 11186191813, 11227428263, 11268095687,
  11308193970, 11347722931, 11386682405, 11425072201, 11462892103, 11500141868, 11536821227, 11572930395, 11608469982, 11643439542,
  11677838686, 11711666909, 11744923679, 11777608522, 11809720844, 11841260022, 11872225955, 11902617952, 11932435293, 11961677223,
  11990342955, 12018431669, 12045942510, 12072874688, 12099227277, 12124999315, 12150189804, 12174797811, 12198822262, 12222262041,
  12245116102, 12267383248, 12289062576, 12310152915, 12330652936, 12350561265, 12369876484, 12388597126, 12406721798, 12424248935,
  12441176921, 12457504088, 12473228715, 12488349157, 12502863579, 12516770090, 12530066737, 12542751705, 12554823021, 12566278342,
  12577115575, 12587332485, 12596926635, 12605895750, 12614237221, 12621948658, 12629027253, 12635470337, 12641275090, 12646438587,
  12650957826, 12654829682, 12658050900, 12660618133, 12662527917, 12663776665, 12664360672, 12664276067, 12663518978, 12662085233,
  12659970499, 12657170273, 12653679869, 12649494407, 12644608803, 12639017749, 12632715703, 12625696867, 12617955236, 12609484421,
  12600277710, 12590328039, 12579627957, 12568169586, 12555944577, 12542944055, 12529158581, 12514578005, 12499191414, 12482987012,
  12465951962, 12448072200, 12429332152, 12409714386, 12389199083, 12367762402, 12345941357, 12323734242, 12301139326, 12278154869,
  12254840710, 12231224095, 12207210603, 12182798431, 12157981490, 12132762205, 12107138717, 12081109146, 12054671591, 12027819745,
  12000556059, 11972878572, 11944785303, 11916274250, 11887338867, 11857972525, 11828182266, 11797975217, 11767330767, 11736242057,
  11704725634, 11672774607, 11640391515, 11607598047, 11574358428, 11540665514, 11506521797, 11471934704, 11436892030, 11401391345,
  11365430181, 11329006060, 11292116462, 11254763942, 11216945950, 11178654733, 11139887635, 11100647244, 11060930871, 11020746437,
  10980080559, 10938914251, 10897255451, 10855101276, 10812542419, 10769404576, 10725768030, 10681629766, 10636986729, 10591835820,
  10546173898, 10499997778, 10453304231, 10406084078, 10358339904, 10310068337, 10261265956, 10211929291, 10162054818, 10111632771,
  10060665720, 10009149979, 9957081819, 9904457427, 9851266478, 9797511527, 9743188605, 9688293652, 9632822556, 9576771138,
  9520135149, 9462910269, 9405085179, 9346662347, 9287637230, 9228005204, 9167761564, 9106901523, 9045507982, 8983649314,
  8921144175, 8858002171, 8794203017, 8729741207, 8664626523, 8598837869, 8532369446, 8465310364, 8397559424, 8329110438,
  8259957123, 8190093034, 8119511608, 8048206160, 7976186979, 7903429895, 7829927777, 7755673301, 7680677013, 7604913224,
  7528374134, 7451070442, 7372975200, 7294137590, 7214510743, 7134066392, 7052795520, 6970688838, 6887736838, 6803950617,
  6719299251, 6633772445, 6547359644, 6460049954, 6371854671, 6282739765, 6192693364, 6101703262, 6009791184, 5916927961,
  5823048192, 5728192405, 5632334107, 5535436161, 5437524404, 5338538652, 5238514304, 5137376938, 5035147728, 4931797853,
  4827306460, 4721657606, 4614826984, 4506789081, 4397524961, 4287010949, 4175222503, 4062135851, 3947718633, 3831966760,
  3714824845, 3596260997, 3476241592, 3354730824, 3231690421, 3107080517, 2980857465, 2852975737, 2723385882, 2592046327,
  2458885068, 2323840149, 2186844362, 2047823981, 1906698080, 1763377958, 1617764728, 1469752440, 1319209521, 1165994409,
  1009944235, 850868389, 688542919, 522694015, 352986317, 178992197, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 406 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 276 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 76547439 77140830 1000000 tailC_130_1024 276 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 162556475742 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    162556475742 * 593391 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 406, (runPrimalTours 406 130 1024 60 (gsInitList180 406)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 406) (b := 130) (epsP := 1024) (s_sub_b := 276) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 76547439) (bp := 77140830) (p := 593391) (q := 1000000)
    (D := 1000000000) (A := 162556475742) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 406 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 234) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 406 172 44000 4 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 234) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 406 172 44000 18 u130 = c172_out := by
  have ha0 : runPrimalTours 406 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 406 172 44000 18 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 406 172 44000 t u130) (show (18 : Nat) = 14 + 4 from rfl)).trans
      ((runPrimalTours_add 406 172 44000 14 4 u130).trans
        ((congrArg (runPrimalTours 406 172 44000 4) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 406 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 406 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 122041584 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 406 W14_D_FIN W14_EPS_172 (runCone 406 w14OuterCone c172_out) = 122041584 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 122041584 D24 (379824 * 379824) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 406 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 406 406 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 406 406 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 406, (gsSchedUQ24_180 406 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 406 w14OuterStages = (runPrimalTours 406 172 W14_EPS_172 18 (runPrimalTours 406 130 W14_EPS_PRE 60 (gsInitList180 406))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 406 w14OuterStages = (runPrimalTours 406 172 44000 18 (runPrimalTours 406 130 1024 60 (gsInitList180 406))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 18 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 406 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 406) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 406) (le_refl 406)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 406) (le_refl 406)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 122041584 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 406 W14_D_FIN W14_EPS_172
            (runCone 406 w14OuterCone (gsSchedUQ24_180 406 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 406 W14_D_FIN W14_EPS_172 (runCone 406 w14OuterCone c172_out) := hmono_n
      _ = 122041584 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((122041584 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((379824 * 379824 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
