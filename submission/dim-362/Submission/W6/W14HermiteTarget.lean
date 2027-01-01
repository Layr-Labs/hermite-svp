import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 362` Hermite Multiplier (`gamma = 26022517 / 1000000 = 26.022517`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x14` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `109352606` (`gamma_exact = 26.022502 <= 26.022517`).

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
def W14_GAMMA_NUM : Nat := 26022517
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 14 W14_EPS_172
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
[0, 911845568, 1818639360, 2720381376, 3617071616, 4508710080, 5395296768, 6276831680, 7153314816, 8024746176,
  8891125760, 9752453568, 10608729600, 11459953856, 12306126336, 13147247040, 13983315968, 14814333120, 15640298496, 16461212096,
  17277073920, 18087883968, 18893642240, 19694348736, 20490003456, 21280606400, 22066157568, 22846656960, 23622104576, 24392500416,
  25157844480, 25918136768, 26673377280, 27423566016, 28168702976, 28908788160, 29643821568, 30373803200, 31098733056, 31818611136,
  32533437440, 33243211968, 33947934720, 34647605696, 35342224896, 36031792320, 36716307968, 37395771840, 38070183936, 38739544256,
  39403852800, 40063109568, 40717314560, 41366467776, 42010569216, 42649618880, 43283616768, 43912562880, 44536457216, 45155299776,
  45769090560, 46377829568, 46981516800, 47580152256, 48173735936, 48762267840, 49345747968, 49924176320, 50497552896, 51065877696,
  51629150720, 52187371968, 52740541440, 53288659136, 53831725056, 54369739200, 54902701568, 55430612160, 55953470976, 56471278016,
  56984033280, 57491736768, 57994388480, 58491988416, 58984536576, 59472032960, 59954477568, 60431870400, 60904211456, 61371500736,
  61833738240, 62290923968, 62743057920, 63190140096, 63632170496, 64069149120, 64501075968, 64927951040, 65349774336, 65766545856,
  66178265600, 66584933568, 66986549760, 67383114176, 67774626816, 68161087680, 68542496768, 68918854080, 69290159616, 69656413376,
  70017615360, 70373765568, 70724864000, 71070910656, 71411905536, 71747848640, 72078739968, 72404579520, 72725367296, 73041103296,
  73351787520, 73657419968, 73958000640, 74253529536, 74544006656, 74829432000, 75109805568, 75385127360, 75655397376, 75920615616,
  76180782080, 76435896768, 76685959680, 76930970816, 77170930176, 77405837760, 77635693568, 77860497600, 78080249856, 78294950336,
  78504599040, 78709195968, 78908741120, 79103234496, 79292676096, 79477065920, 79656403968, 79830690240, 79999924736, 80164107456,
  80323238400, 80477317568, 80626344960, 80770320576, 80909244416, 81043116480, 81171936768, 81295705280, 81414422016, 81528086976,
  81636700160, 81740261568, 81838771200, 81932229056, 82020635136, 82103989440, 82182291968, 82255542720, 82323741696, 82386888896,
  82444984320, 82498027968, 82546019840, 82588959936, 82626848256, 82659684800, 82687469568, 82710202560, 82727883776, 82740513216,
  82748090880, 82750616768, 82748090880, 82740513216, 82727883776, 82710202560, 82687469568, 82659684800, 82626848256, 82588959936,
  82546019840, 82498027968, 82444984320, 82386888896, 82323741696, 82255542720, 82182291968, 82103989440, 82020635136, 81932229056,
  81838771200, 81740261568, 81636700160, 81528086976, 81414422016, 81295705280, 81171936768, 81043116480, 80909244416, 80770320576,
  80626344960, 80477317568, 80323238400, 80164107456, 79999924736, 79830690240, 79656403968, 79477065920, 79292676096, 79103234496,
  78908741120, 78709195968, 78504599040, 78294950336, 78080249856, 77860497600, 77635693568, 77405837760, 77170930176, 76930970816,
  76685959680, 76435896768, 76180782080, 75920615616, 75655397376, 75385127360, 75109805568, 74829432000, 74544006656, 74253529536,
  73958000640, 73657419968, 73351787520, 73041103296, 72725367296, 72404579520, 72078739968, 71747848640, 71411905536, 71070910656,
  70724864000, 70373765568, 70017615360, 69656413376, 69290159616, 68918854080, 68542496768, 68161087680, 67774626816, 67383114176,
  66986549760, 66584933568, 66178265600, 65766545856, 65349774336, 64927951040, 64501075968, 64069149120, 63632170496, 63190140096,
  62743057920, 62290923968, 61833738240, 61371500736, 60904211456, 60431870400, 59954477568, 59472032960, 58984536576, 58491988416,
  57994388480, 57491736768, 56984033280, 56471278016, 55953470976, 55430612160, 54902701568, 54369739200, 53831725056, 53288659136,
  52740541440, 52187371968, 51629150720, 51065877696, 50497552896, 49924176320, 49345747968, 48762267840, 48173735936, 47580152256,
  46981516800, 46377829568, 45769090560, 45155299776, 44536457216, 43912562880, 43283616768, 42649618880, 42010569216, 41366467776,
  40717314560, 40063109568, 39403852800, 38739544256, 38070183936, 37395771840, 36716307968, 36031792320, 35342224896, 34647605696,
  33947934720, 33243211968, 32533437440, 31818611136, 31098733056, 30373803200, 29643821568, 28908788160, 28168702976, 27423566016,
  26673377280, 25918136768, 25157844480, 24392500416, 23622104576, 22846656960, 22066157568, 21280606400, 20490003456, 19694348736,
  18893642240, 18087883968, 17277073920, 16461212096, 15640298496, 14814333120, 13983315968, 13147247040, 12306126336, 11459953856,
  10608729600, 9752453568, 8891125760, 8024746176, 7153314816, 6276831680, 5395296768, 4508710080, 3617071616, 2720381376,
  1818639360, 911845568, 0]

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
[0, 131404749, 262087687, 392048932, 521288608, 649806847, 777603787, 904679573, 1031034355, 1156668290,
  1281581538, 1405774265, 1529246641, 1651998840, 1774031041, 1895343424, 2015936180, 2135809510, 2254963618, 2373398709,
  2491114988, 2608112661, 2724391934, 2839953013, 2954796104, 3068921416, 3182329157, 3295019532, 3406992746, 3518248999,
  3628788489, 3738611410, 3847717954, 3956108309, 4063782657, 4170741176, 4276984040, 4382511417, 4487323468, 4591420351,
  4694802215, 4797469206, 4899421463, 5000659118, 5101182292, 5200991099, 5300085644, 5398466021, 5496132316, 5593084603,
  5689322945, 5784847393, 5879657987, 5973754755, 6067137711, 6159806856, 6251762178, 6343003651, 6433531233, 6523344865,
  6612444474, 6700829968, 6788501238, 6875458157, 6961700579, 7047228339, 7132041250, 7216139105, 7299521675, 7382188708,
  7464139929, 7545375038, 7625893710, 7705695592, 7784780304, 7863147438, 7940796557, 8017727192, 8093938844, 8169430978,
  8244203025, 8318254379, 8391584395, 8464192389, 8536077633, 8607239357, 8677676743, 8747388927, 8816374991, 8884633964,
  8952164818, 9018966463, 9085037746, 9150377444, 9214984262, 9278856825, 9341993673, 9404393256, 9466053922, 9526973910,
  9587151339, 9646584191, 9705270298, 9763207315, 9820392687, 9876828538, 9932517035, 9987460226, 10041659997, 10095118281,
  10147836975, 10199818657, 10251064545, 10301576466, 10351356209, 10400405526, 10448726132, 10496319704, 10543187882, 10589332269,
  10634754385, 10679455758, 10723437878, 10766702197, 10809250130, 10851083054, 10892202260, 10932609048, 10972304682, 11011290385,
  11049567343, 11087136653, 11123999423, 11160156722, 11195609580, 11230358988, 11264405895, 11297751213, 11330395812, 11362340468,
  11393585971, 11424133070, 11453982472, 11483134843, 11511590806, 11539351619, 11566419055, 11592793478, 11618475325, 11643464871,
  11667762349, 11691368064, 11714282157, 11736504723, 11758036542, 11778877610, 11799027875, 11818487238, 11837255549, 11855332611,
  11872718177, 11889412080, 11905413968, 11920723439, 11935340036, 11949263387, 11962492927, 11975028033, 11986868170, 11998012601,
  12008460972, 12018212571, 12027266475, 12035621699, 12043277193, 12050231843, 12056484628, 12062034299, 12066879536, 12071018948,
  12074451071, 12077174540, 12079187739, 12080488972, 12081076464, 12080948619, 12080103630, 12078539202, 12076253368, 12073243972,
  12069508591, 12065045019, 12059850603, 12053922984, 12047259249, 12039856670, 12031712318, 12022823128, 12013185934, 12002797410,
  11991654057, 11979752260, 11967088249, 11953658094, 11939457713, 11924482808, 11908729082, 11892191845, 11874866199, 11856747025,
  11837828969, 11818106424, 11797573521, 11776224100, 11754051699, 11731049527, 11707210526, 11682527140, 11656991395, 11630594862,
  11603328613, 11575183167, 11546148437, 11516213653, 11485367318, 11453597014, 11420889335, 11387229730, 11352602302, 11316989565,
  11280372078, 11242727997, 11204032411, 11164255624, 11124003188, 11083283027, 11042081760, 11000380404, 10958186900, 10915498367,
  10872405501, 10828734002, 10784564155, 10739892949, 10694717330, 10649034204, 10602840432, 10556132833, 10508908180, 10461157298,
  10412882775, 10364081243, 10314749284, 10264883431, 10214480165, 10163529723, 10112034678, 10059991349, 10007396010, 9954244853,
  9900527556, 9846246678, 9791398255, 9735978231, 9679982498, 9623406881, 9566247136, 9508498948, 9450151002, 9391205771,
  9331658717, 9271505221, 9210740584, 9149360023, 9087446445, 9025068229, 8962044035, 8898383476, 8834066273, 8769086926,
  8703455222, 8637150073, 8570165685, 8502591175, 8434325351, 8365362032, 8295694942, 8225317644, 8154223582, 8082406078,
  8009875430, 7936607476, 7862595094, 7787830967, 7712325651, 7636053466, 7559006621, 7481195825, 7402594140, 7323250759,
  7243118823, 7162170076, 7080395513, 6997785857, 6914331611, 6830043884, 6744891766, 6658864976, 6571952972, 6484144875,
  6395451995, 6305840319, 6215297991, 6123812822, 6031406554, 5938050036, 5843677886, 5748330653, 5651981863, 5554594402,
  5456194129, 5356720884, 5256210092, 5154587356, 5051873878, 4948040866, 4843067497, 4736937862, 4629627687, 4521111494,
  4411370387, 4300380731, 4188118026, 4074558548, 3959669987, 3843448305, 3725838172, 3606807759, 3486323508, 3364349685,
  3240848095, 3115778958, 2989098720, 2860761954, 2730719323, 2598929379, 2465320260, 2329830166, 2192392069, 2052932448,
  1911370613, 1767618138, 1621576462, 1473140025, 1322177732, 1168548619, 1012090582, 852614037, 689896462, 523666197,
  353591463, 179251794, 0]

private def eVec130 : List Nat :=
[0, 14861241, 29618293, 44270659, 58817858, 73259418, 87594886, 101823819, 115945787, 129960374,
  143867176, 157665803, 171355875, 184937026, 198408902, 211771160, 225023469, 238165510, 251196976, 264117569,
  276927005, 289625009, 302211318, 314685677, 327047845, 339297590, 351434690, 363458932, 375370115, 387168046,
  398852544, 410423435, 421880555, 433223750, 444452875, 455567793, 466568377, 477454509, 488226077, 498882981,
  509425126, 519852429, 530164811, 540362204, 550444547, 560411785, 570263874, 580000775, 589622457, 599128897,
  608520077, 617795990, 626956631, 636002007, 644932127, 653747011, 662446682, 671031171, 679500515, 687854758,
  696093950, 704218145, 712227406, 720121801, 727901401, 735566287, 743116543, 750552258, 757873528, 765080453,
  772173140, 779151700, 786016248, 792766905, 799403798, 805927057, 812336818, 818633221, 824816410, 830886535,
  836843749, 842688209, 848420079, 854039524, 859546714, 864941825, 870225034, 875396524, 880456481, 885405095,
  890242559, 894969070, 899584829, 904090040, 908484912, 912769653, 916944480, 921009609, 924965260, 928811658,
  932549029, 936177603, 939697613, 943109294, 946412883, 949609214, 952699110, 955683390, 958562868, 961338348,
  964010632, 966580512, 969048777, 971416209, 973683582, 975851667, 977921227, 979893020, 981767798, 983546308,
  985229291, 986817480, 988311605, 989712389, 991020551, 992236804, 993361853, 994396401, 995341144, 996196773,
  996963973, 997643424, 998235801, 998741775, 999162009, 999497164, 999747894, 999914847, 999998670, 1000000000,
  999919473, 999757719, 999515361, 999193021, 998791313, 998310848, 997752232, 997116066, 996402947, 995613465,
  994748210, 993807763, 992792704, 991703605, 990541037, 989305565, 987997749, 986618147, 985167309, 983645785,
  982054118, 980392847, 978662508, 976863632, 974996747, 973062375, 971061036, 968993244, 966859512, 964660346,
  962396249, 960067722, 957675259, 955219352, 952700491, 950119157, 947475833, 944770996, 942005117, 939178668,
  936292113, 933345916, 930340534, 927276424, 924154036, 920973820, 917736220, 914441677, 911090630, 907683514,
  904220758, 900702792, 897130041, 893502925, 889821862, 886087269, 882299556, 878459132, 874566403, 870621770,
  866625634, 862578391, 858480432, 854332150, 850133930, 845886157, 841589213, 837243474, 832849317, 828407115,
  823917236, 819380047, 814795913, 810165194, 805488249, 800765434, 795997100, 791183599, 786325278, 781422482,
  776475552, 771484828, 766450648, 761373345, 756253251, 751090695, 745886004, 740639502, 735351510, 730022349,
  724652334, 719241779, 713790997, 708300298, 702809599, 697318900, 691828200, 686337500, 680846800, 675356100,
  669865400, 664374700, 658884000, 653393300, 647902600, 642411900, 636921200, 631430500, 625939800, 620449100,
  614958400, 609467700, 603977000, 598486300, 592995600, 587504900, 582014200, 576523500, 571032800, 565542100,
  560051400, 554560700, 549070000, 543579300, 538088600, 532597900, 527107200, 521616500, 516125800, 510635100,
  505144400, 499653700, 494163000, 488672300, 483181600, 477690900, 472200200, 466709500, 461218800, 455728100,
  450237400, 444746700, 439256000, 433765300, 428274600, 422783900, 417293200, 411802500, 406311800, 400821100,
  395330400, 389839700, 384349000, 378858300, 373367600, 367876900, 362386200, 356895500, 351404800, 345914100,
  340423400, 334932700, 329442000, 323951300, 318460600, 312969900, 307479200, 301988500, 296497800, 291007100,
  285516400, 280025700, 274535000, 269044300, 263553600, 258062900, 252572200, 247081500, 241590800, 236100100,
  230609400, 225118700, 219628000, 214137300, 208646600, 203155900, 197665200, 192174500, 186683800, 181193100,
  175702400, 170211700, 164721000, 159230300, 153739600, 148248900, 142758200, 137267500, 131776800, 126286100,
  120795400, 115304700, 109814000, 104323300, 98832600, 93341900, 87851200, 82360500, 76869800, 71379100,
  65888400, 60397700, 54907000, 49416300, 43925600, 38434900, 32944200, 27453500, 21962800, 16472100,
  10981400, 5490700, 0]

private def u130 : List Nat :=
[0, 131404750, 262087688, 392048933, 521288609, 649806848, 777603788, 904679574, 1031034356, 1156668291,
  1281581539, 1405774266, 1529246642, 1651998841, 1774031042, 1895343425, 2015936181, 2135809511, 2254963619, 2373398710,
  2491114989, 2608112662, 2724391935, 2839953014, 2954796105, 3068921417, 3182329158, 3295019533, 3406992747, 3518249000,
  3628788490, 3738611411, 3847717955, 3956108310, 4063782658, 4170741177, 4276984041, 4382511418, 4487323469, 4591420352,
  4694802216, 4797469207, 4899421464, 5000659119, 5101182293, 5200991100, 5300085645, 5398466022, 5496132317, 5593084604,
  5689322946, 5784847394, 5879657988, 5973754756, 6067137712, 6159806857, 6251762179, 6343003652, 6433531234, 6523344866,
  6612444475, 6700829969, 6788501239, 6875458158, 6961700580, 7047228340, 7132041251, 7216139106, 7299521676, 7382188709,
  7464139930, 7545375039, 7625893711, 7705695593, 7784780305, 7863147439, 7940796558, 8017727193, 8093938845, 8169430979,
  8244203026, 8318254380, 8391584396, 8464192390, 8536077634, 8607239358, 8677676744, 8747388928, 8816374992, 8884633965,
  8952164819, 9018966464, 9085037747, 9150377445, 9214984263, 9278856826, 9341993674, 9404393257, 9466053923, 9526973911,
  9587151340, 9646584192, 9705270299, 9763207316, 9820392688, 9876828539, 9932517036, 9987460227, 10041659998, 10095118282,
  10147836976, 10199818658, 10251064546, 10301576467, 10351356210, 10400405527, 10448726133, 10496319705, 10543187883, 10589332270,
  10634754386, 10679455759, 10723437879, 10766702198, 10809250131, 10851083055, 10892202261, 10932609049, 10972304683, 11011290386,
  11049567344, 11087136654, 11123999424, 11160156723, 11195609581, 11230358989, 11264405896, 11297751214, 11330395813, 11362340469,
  11393585972, 11424133071, 11453982473, 11483134844, 11511590807, 11539351620, 11566419056, 11592793479, 11618475326, 11643464872,
  11667762350, 11691368065, 11714282158, 11736504724, 11758036543, 11778877611, 11799027876, 11818487239, 11837255550, 11855332612,
  11872718178, 11889412081, 11905413969, 11920723440, 11935340037, 11949263388, 11962492928, 11975028034, 11986868171, 11998012602,
  12008460973, 12018212572, 12027266476, 12035621700, 12043277194, 12050231844, 12056484629, 12062034300, 12066879537, 12071018949,
  12074451072, 12077174541, 12079187740, 12080488973, 12081076465, 12080948620, 12080103631, 12078539203, 12076253369, 12073243973,
  12069508592, 12065045020, 12059850604, 12053922985, 12047259250, 12039856671, 12031712319, 12022823129, 12013185935, 12002797411,
  11991654058, 11979752261, 11967088250, 11953658095, 11939457714, 11924482809, 11908729083, 11892191846, 11874866200, 11856747026,
  11837828970, 11818106425, 11797573522, 11776224101, 11754051700, 11731049528, 11707210527, 11682527141, 11656991396, 11630594863,
  11603328614, 11575183168, 11546148438, 11516213654, 11485367319, 11453597015, 11420889336, 11387229731, 11352602303, 11316989566,
  11280372079, 11242727998, 11204032412, 11164255625, 11124003189, 11083283028, 11042081761, 11000380405, 10958186901, 10915498368,
  10872405502, 10828734003, 10784564156, 10739892950, 10694717331, 10649034205, 10602840433, 10556132834, 10508908181, 10461157299,
  10412882776, 10364081244, 10314749285, 10264883432, 10214480166, 10163529724, 10112034679, 10059991350, 10007396011, 9954244854,
  9900527557, 9846246679, 9791398256, 9735978232, 9679982499, 9623406882, 9566247137, 9508498949, 9450151003, 9391205772,
  9331658718, 9271505222, 9210740585, 9149360024, 9087446446, 9025068230, 8962044036, 8898383477, 8834066274, 8769086927,
  8703455223, 8637150074, 8570165686, 8502591176, 8434325352, 8365362033, 8295694943, 8225317645, 8154223583, 8082406079,
  8009875431, 7936607477, 7862595095, 7787830968, 7712325652, 7636053467, 7559006622, 7481195826, 7402594141, 7323250760,
  7243118824, 7162170077, 7080395514, 6997785858, 6914331612, 6830043885, 6744891767, 6658864977, 6571952973, 6484144876,
  6395451996, 6305840320, 6215297992, 6123812823, 6031406555, 5938050037, 5843677887, 5748330654, 5651981864, 5554594403,
  5456194130, 5356720885, 5256210093, 5154587357, 5051873879, 4948040867, 4843067498, 4736937863, 4629627688, 4521111495,
  4411370388, 4300380732, 4188118027, 4074558549, 3959669988, 3843448306, 3725838173, 3606807760, 3486323509, 3364349686,
  3240848096, 3115778959, 2989098721, 2860761955, 2730719324, 2598929380, 2465320261, 2329830167, 2192392070, 2052932449,
  1911370614, 1767618139, 1621576463, 1473140026, 1322177733, 1168548620, 1012090583, 852614038, 689896463, 523666198,
  353591464, 179251795, 0]

private def c172_out : List Nat :=
[0, 109352609, 218105939, 326259273, 433811859, 540762912, 647111609, 752857090, 857998453, 962534753,
  1066464999, 1169788151, 1272503116, 1374608744, 1476103823, 1576987073, 1677257140, 1776912588, 1875951887, 1974373400,
  2072175363, 2169359143, 2265926090, 2361877535, 2457214792, 2551939515, 2646053507, 2739558011, 2832454253, 2924743416,
  3016426690, 3107505248, 3197980244, 3287852816, 3377124057, 3465795069, 3553866936, 3641340724, 3728217482, 3814498213,
  3900183877, 3985275469, 4069774020, 4153680435, 4236995573, 4319720386, 4401855779, 4483402666, 4564362084, 4644734853,
  4724521750, 4803723559, 4882341105, 4960375135, 5037826379, 5114695549, 5190983337, 5266690416, 5341817472, 5416365170,
  5490334128, 5563724944, 5636538227, 5708774567, 5780434598, 5851518871, 5922027824, 5991961939, 6061321678, 6130108027,
  6198320954, 6265960893, 6333028258, 6399523444, 6465446825, 6530798754, 6595579564, 6659789567, 6723429020, 6786498193,
  6848997336, 6910926677, 6972286422, 7033076757, 7093297808, 7152949716, 7212032600, 7270546557, 7328491661, 7385867925,
  7442675377, 7498914022, 7554583841, 7609684792, 7664216808, 7718179798, 7771573647, 7824398174, 7876653213, 7928338575,
  7979454042, 8029999372, 8079974296, 8129379029, 8178214182, 8226479307, 8274174016, 8321297805, 8367850140, 8413830548,
  8459238436, 8504073180, 8548334678, 8592022241, 8635135147, 8677672642, 8719633939, 8761018218, 8801824624, 8842052367,
  8881700521, 8920768125, 8959254179, 8997157752, 9034477768, 9071213112, 9107362738, 9142925450, 9177900343, 9212286247,
  9246081833, 9279285728, 9311896512, 9343912719, 9375332956, 9406155658, 9436379209, 9466001942, 9495022135, 9523438142,
  9551248130, 9578450206, 9605042418, 9631022951, 9656389832, 9681140718, 9705273516, 9728785992, 9751675707, 9773940387,
  9795577423, 9816584425, 9836958585, 9856697235, 9875797553, 9894256615, 9912071419, 9929238840, 9945755623, 9961618421,
  9976823770, 9991368083, 10005247655, 10018458615, 10030997091, 10042858911, 10054039742, 10064535081, 10074340243, 10083450346,
  10091860307, 10099564818, 10106558337, 10112835066, 10118389000, 10123213750, 10127302604, 10130648499, 10133243982, 10135081176,
  10136151732, 10136446775, 10135956866, 10134671855, 10132580829, 10129671992, 10125932507, 10121348310, 10115903828, 10109581627,
  10102361889, 10094220773, 10085695293, 10076783743, 10067484392, 10057795500, 10047776906, 10037455856, 10026737929, 10015621322,
  10004099946, 9992176226, 9979848303, 9967114297, 9953972307, 9940416026, 9926447905, 9912065983, 9897268279, 9882052791,
  9866412973, 9850342196, 9833847502, 9816936018, 9799587133, 9781793988, 9763573130, 9744917668, 9725830141, 9706332238,
  9686388184, 9665990835, 9645142683, 9623851155, 9602104046, 9579898926, 9557233327, 9534104771, 9510510738, 9486453783,
  9461931356, 9436935704, 9411464171, 9385519345, 9359098538, 9332209669, 9304839357, 9276968614, 9248605380, 9219746770,
  9190483478, 9160641200, 9130300219, 9099457520, 9068110048, 9036254704, 9003888347, 8971007792, 8937609810, 8903685222,
  8869236613, 8834260611, 8798753795, 8762712695, 8726133787, 8689007305, 8651335819, 8613115643, 8574343048, 8535014221,
  8495118837, 8454659451, 8413632094, 8372032707, 8329857177, 8287101324, 8243760900, 8199831585, 8155302060, 8110174793,
  8064445241, 8018108780, 7971160705, 7923596229, 7875498253, 7826935150, 7777725576, 7727879137, 7677375548, 7626209304,
  7574390185, 7521897096, 7468724238, 7414960722, 7360505347, 7305351926, 7249494176, 7192925652, 7135639791, 7077629908,
  7018906292, 6959444773, 6899238221, 6838279310, 6776578587, 6714110363, 6650866838, 6586858711, 6522059034, 6456516989,
  6390185707, 6323036921, 6255061615, 6186250499, 6116594064, 6046103408, 5974747607, 5902516366, 5829399130, 5755385005,
  5680485287, 5604665946, 5527915110, 5450220573, 5371604060, 5292036403, 5211452199, 5129891977, 5047329244, 4963726863,
  4879110671, 4793420484, 4706691701, 4618849900, 4529916255, 4439861945, 4348666117, 4256312828, 4162777772, 4068035434,
  3972066879, 3874848433, 3776355552, 3676564465, 3575442812, 3472986504, 3369140154, 3263871871, 3157148031, 3048932828,
  2939187990, 2827873651, 2714946164, 2600360001, 2484065711, 2366021721, 2246156027, 2124406673, 2000706451, 1874981635,
  1747151299, 1617126742, 1484809077, 1350092354, 1212845000, 1072925453, 930170844, 784390563, 635360658, 482807319,
  326395186, 165696631, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 362 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 232 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 66572127 67088190 1000000 tailC_130_1024 232 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 133424476661 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    133424476661 * 516063 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 362, (runPrimalTours 362 130 1024 40 (gsInitList180 362)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 362) (b := 130) (epsP := 1024) (s_sub_b := 232) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 66572127) (bp := 67088190) (p := 516063) (q := 1000000)
    (D := 1000000000) (A := 133424476661) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 362 172 44000 14 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 190) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 362 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 362 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 109352606 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 362 W14_D_FIN W14_EPS_172 (runCone 362 w14OuterCone c172_out) = 109352606 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 109352606 D24 (26022517 * 26022517) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 362 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 362 362 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 362 362 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 362, (gsSchedUQ24_180 362 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 362 w14OuterStages = (runPrimalTours 362 172 W14_EPS_172 14 (runPrimalTours 362 130 W14_EPS_PRE 40 (gsInitList180 362))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 362 w14OuterStages = (runPrimalTours 362 172 44000 14 (runPrimalTours 362 130 1024 40 (gsInitList180 362))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 14 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 362 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 362) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 362) (le_refl 362)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 362) (le_refl 362)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 109352606 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 362 W14_D_FIN W14_EPS_172
            (runCone 362 w14OuterCone (gsSchedUQ24_180 362 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 362 W14_D_FIN W14_EPS_172 (runCone 362 w14OuterCone c172_out) := hmono_n
      _ = 109352606 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((109352606 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((26022517 * 26022517 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
