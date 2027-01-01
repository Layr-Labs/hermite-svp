import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 479` Hermite Multiplier (`gamma = 713200 / 10000 = 71.320000`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x26` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `143182649` (`gamma_exact = 71.319905 <= 71.320000`).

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
def W14_GAMMA_NUM : Nat := 713200
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 26 W14_EPS_172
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
[0, 1207374464, 2409697152, 3606968064, 4799187200, 5986354560, 7168470144, 8345533952, 9517545984, 10684506240,
  11846414720, 13003271424, 14155076352, 15301829504, 16443530880, 17580180480, 18711778304, 19838324352, 20959818624, 22076261120,
  23187651840, 24293990784, 25395277952, 26491513344, 27582696960, 28668828800, 29749908864, 30825937152, 31896913664, 32962838400,
  34023711360, 35079532544, 36130301952, 37176019584, 38216685440, 39252299520, 40282861824, 41308372352, 42328831104, 43344238080,
  44354593280, 45359896704, 46360148352, 47355348224, 48345496320, 49330592640, 50310637184, 51285629952, 52255570944, 53220460160,
  54180297600, 55135083264, 56084817152, 57029499264, 57969129600, 58903708160, 59833234944, 60757709952, 61677133184, 62591504640,
  63500824320, 64405092224, 65304308352, 66198472704, 67087585280, 67971646080, 68850655104, 69724612352, 70593517824, 71457371520,
  72316173440, 73169923584, 74018621952, 74862268544, 75700863360, 76534406400, 77362897664, 78186337152, 79004724864, 79818060800,
  80626344960, 81429577344, 82227757952, 83020886784, 83808963840, 84591989120, 85369962624, 86142884352, 86910754304, 87673572480,
  88431338880, 89184053504, 89931716352, 90674327424, 91411886720, 92144394240, 92871849984, 93594253952, 94311606144, 95023906560,
  95731155200, 96433352064, 97130497152, 97822590464, 98509632000, 99191621760, 99868559744, 100540445952, 101207280384, 101869063040,
  102525793920, 103177473024, 103824100352, 104465675904, 105102199680, 105733671680, 106360091904, 106981460352, 107597777024, 108209041920,
  108815255040, 109416416384, 110012525952, 110603583744, 111189589760, 111770544000, 112346446464, 112917297152, 113483096064, 114043843200,
  114599538560, 115150182144, 115695773952, 116236313984, 116771802240, 117302238720, 117827623424, 118347956352, 118863237504, 119373466880,
  119878644480, 120378770304, 120873844352, 121363866624, 121848837120, 122328755840, 122803622784, 123273437952, 123738201344, 124197912960,
  124652572800, 125102180864, 125546737152, 125986241664, 126420694400, 126850095360, 127274444544, 127693741952, 128107987584, 128517181440,
  128921323520, 129320413824, 129714452352, 130103439104, 130487374080, 130866257280, 131240088704, 131608868352, 131972596224, 132331272320,
  132684896640, 133033469184, 133376989952, 133715458944, 134048876160, 134377241600, 134700555264, 135018817152, 135332027264, 135640185600,
  135943292160, 136241346944, 136534349952, 136822301184, 137105200640, 137383048320, 137655844224, 137923588352, 138186280704, 138443921280,
  138696510080, 138944047104, 139186532352, 139423965824, 139656347520, 139883677440, 140105955584, 140323181952, 140535356544, 140742479360,
  140944550400, 141141569664, 141333537152, 141520452864, 141702316800, 141879128960, 142050889344, 142217597952, 142379254784, 142535859840,
  142687413120, 142833914624, 142975364352, 143111762304, 143243108480, 143369402880, 143490645504, 143606836352, 143717975424, 143824062720,
  143925098240, 144021081984, 144112013952, 144197894144, 144278722560, 144354499200, 144425224064, 144490897152, 144551518464, 144607088000,
  144657605760, 144703071744, 144743485952, 144778848384, 144809159040, 144834417920, 144854625024, 144869780352, 144879883904, 144884935680,
  144884935680, 144879883904, 144869780352, 144854625024, 144834417920, 144809159040, 144778848384, 144743485952, 144703071744, 144657605760,
  144607088000, 144551518464, 144490897152, 144425224064, 144354499200, 144278722560, 144197894144, 144112013952, 144021081984, 143925098240,
  143824062720, 143717975424, 143606836352, 143490645504, 143369402880, 143243108480, 143111762304, 142975364352, 142833914624, 142687413120,
  142535859840, 142379254784, 142217597952, 142050889344, 141879128960, 141702316800, 141520452864, 141333537152, 141141569664, 140944550400,
  140742479360, 140535356544, 140323181952, 140105955584, 139883677440, 139656347520, 139423965824, 139186532352, 138944047104, 138696510080,
  138443921280, 138186280704, 137923588352, 137655844224, 137383048320, 137105200640, 136822301184, 136534349952, 136241346944, 135943292160,
  135640185600, 135332027264, 135018817152, 134700555264, 134377241600, 134048876160, 133715458944, 133376989952, 133033469184, 132684896640,
  132331272320, 131972596224, 131608868352, 131240088704, 130866257280, 130487374080, 130103439104, 129714452352, 129320413824, 128921323520,
  128517181440, 128107987584, 127693741952, 127274444544, 126850095360, 126420694400, 125986241664, 125546737152, 125102180864, 124652572800,
  124197912960, 123738201344, 123273437952, 122803622784, 122328755840, 121848837120, 121363866624, 120873844352, 120378770304, 119878644480,
  119373466880, 118863237504, 118347956352, 117827623424, 117302238720, 116771802240, 116236313984, 115695773952, 115150182144, 114599538560,
  114043843200, 113483096064, 112917297152, 112346446464, 111770544000, 111189589760, 110603583744, 110012525952, 109416416384, 108815255040,
  108209041920, 107597777024, 106981460352, 106360091904, 105733671680, 105102199680, 104465675904, 103824100352, 103177473024, 102525793920,
  101869063040, 101207280384, 100540445952, 99868559744, 99191621760, 98509632000, 97822590464, 97130497152, 96433352064, 95731155200,
  95023906560, 94311606144, 93594253952, 92871849984, 92144394240, 91411886720, 90674327424, 89931716352, 89184053504, 88431338880,
  87673572480, 86910754304, 86142884352, 85369962624, 84591989120, 83808963840, 83020886784, 82227757952, 81429577344, 80626344960,
  79818060800, 79004724864, 78186337152, 77362897664, 76534406400, 75700863360, 74862268544, 74018621952, 73169923584, 72316173440,
  71457371520, 70593517824, 69724612352, 68850655104, 67971646080, 67087585280, 66198472704, 65304308352, 64405092224, 63500824320,
  62591504640, 61677133184, 60757709952, 59833234944, 58903708160, 57969129600, 57029499264, 56084817152, 55135083264, 54180297600,
  53220460160, 52255570944, 51285629952, 50310637184, 49330592640, 48345496320, 47355348224, 46360148352, 45359896704, 44354593280,
  43344238080, 42328831104, 41308372352, 40282861824, 39252299520, 38216685440, 37176019584, 36130301952, 35079532544, 34023711360,
  32962838400, 31896913664, 30825937152, 29749908864, 28668828800, 27582696960, 26491513344, 25395277952, 24293990784, 23187651840,
  22076261120, 20959818624, 19838324352, 18711778304, 17580180480, 16443530880, 15301829504, 14155076352, 13003271424, 11846414720,
  10684506240, 9517545984, 8345533952, 7168470144, 5986354560, 4799187200, 3606968064, 2409697152, 1207374464, 0]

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
[0, 173149879, 345579800, 517289764, 688279773, 858549832, 1028099946, 1196930122, 1365040369, 1532430697,
  1699101118, 1865051645, 2030282292, 2194793076, 2358584014, 2521655126, 2684006431, 2845637952, 3006549712, 3166741736,
  3326214049, 3484966679, 3642999654, 3800313003, 3956906757, 4112780947, 4267935606, 4422370768, 4576086467, 4729082738,
  4881359617, 5032917142, 5183755349, 5333874277, 5483273965, 5631954451, 5779915775, 5927157976, 6073681095, 6219485171,
  6364570244, 6508936354, 6652583541, 6795511843, 6937721300, 7079211950, 7219983832, 7360036982, 7499371436, 7637987230,
  7775884397, 7913062971, 8049522983, 8185264463, 8320287440, 8454591940, 8588177987, 8721045604, 8853194811, 8984625626,
  9115338064, 9245332137, 9374607854, 9503165221, 9631004241, 9758124913, 9884527232, 10010211188, 10135176769, 10259423957,
  10382952729, 10505763057, 10627854909, 10749228245, 10869883021, 10989819185, 11109036680, 11227535441, 11345315396, 11462376465,
  11578718559, 11694341582, 11809245427, 11923429979, 12036895111, 12149640685, 12261666553, 12372972554, 12483558513, 12593424241,
  12702569534, 12810994172, 12918697917, 13025680548, 13131941863, 13237481678, 13342299824, 13446396149, 13549770516, 13652422810,
  13754352924, 13855560769, 13956046267, 14055809357, 14154849990, 14253168131, 14350763758, 14447636861, 14543787442, 14639215515,
  14733921104, 14827904246, 14921164987, 15013703384, 15105519503, 15196613421, 15286985222, 15376635000, 15465562857, 15553768903,
  15641253255, 15728016039, 15814057386, 15899377434, 15983976328, 16067854218, 16151011261, 16233447617, 16315163452, 16396158936,
  16476434243, 16555989551, 16634825042, 16712940906, 16790337344, 16867014560, 16942972758, 17018212144, 17092732924, 17166535305,
  17239619492, 17311985690, 17383634109, 17454564957, 17524778440, 17594274761, 17663054122, 17731116720, 17798462749, 17865092401,
  17931005863, 17996203318, 18060684945, 18124450916, 18187501400, 18249836559, 18311456550, 18372361522, 18432551621, 18492026986,
  18550787748, 18608834030, 18666165945, 18722783598, 18778687083, 18833876486, 18888351881, 18942113330, 18995160885, 19047494587,
  19099114463, 19150020527, 19200212780, 19249691210, 19298455791, 19346506480, 19393843220, 19440465937, 19486374539, 19531568917,
  19576048944, 19619814474, 19662865341, 19705201360, 19746822323, 19787728001, 19827918142, 19867392471, 19906150688, 19944192467,
  19981517456, 20018125276, 20054015518, 20089187745, 20123641488, 20157376247, 20190391489, 20222686644, 20254261106, 20285114230,
  20315245332, 20344653684, 20373338516, 20401299010, 20428534301, 20455043473, 20480825554, 20505879515, 20530204268, 20553798659,
  20576661465, 20598791390, 20620187060, 20640847016, 20660769706, 20679953480, 20698396576, 20716097112, 20733053072, 20749262287,
  20764722412, 20779430892, 20793389850, 20806601454, 20819067753, 20830790632, 20841772024, 20852013825, 20861518614, 20870287610,
  20878322638, 20885625489, 20892197914, 20898041628, 20903158308, 20907549594, 20911217089, 20914162313, 20916386794, 20917892021,
  20918679448, 20918750489, 20918106521, 20916748834, 20914678730, 20911897471, 20908406282, 20904206348, 20899298766, 20893684644,
  20887365051, 20880341017, 20872613532, 20864183547, 20855051973, 20845219679, 20834687443, 20823456054, 20811526260, 20798898770,
  20785574248, 20771553319, 20756837240, 20741427784, 20725325315, 20708530269, 20691042923, 20672863509, 20653992332, 20634429533,
  20614175207, 20593230134, 20571594310, 20549267683, 20526250153, 20502541572, 20478141742, 20453050415, 20427267425, 20400792421,
  20373625000, 20345764705, 20317211164, 20287963811, 20258022025, 20227385270, 20196052809, 20164024288, 20131298995, 20097876007,
  20063754339, 20028932941, 19993410699, 19957186592, 19920259371, 19882627715, 19844290234, 19805245465, 19765492042, 19725028349,
  19683852690, 19641963289, 19599358552, 19556036671, 19511995350, 19467232623, 19421746335, 19375534062, 19328593598, 19280922290,
  19232517779, 19183377152, 19133497681, 19082876437, 19031510354, 18979396268, 18926530851, 18872910606, 18818531917, 18763391014,
  18707483967, 18650806694, 18593354897, 18535124278, 18476110149, 18416307610, 18355711544, 18294316596, 18232117159, 18169107364,
  18105281051, 18040631758, 17975152694, 17908836801, 17841676523, 17773663885, 17704790460, 17635047319, 17564424981, 17492913358,
  17420501682, 17347178455, 17272931259, 17197746687, 17121610189, 17044505869, 16966416240, 16887321861, 16807200888, 16726028410,
  16643774730, 16561045402, 16477848348, 16394170189, 16309991941, 16225321545, 16140156120, 16054586362, 15968437970, 15881791231,
  15794643132, 15706990621, 15618830602, 15530159938, 15440975446, 15351273901, 15261046127, 15170294712, 15079016288, 14987207437,
  14894864692, 14801984534, 14708557200, 14614585263, 14520065042, 14424992811, 14329364762, 14233170572, 14136412802, 14039087486,
  13941190570, 13842717945, 13743665436, 13644028799, 13543803718, 13442978880, 13341556757, 13239532811, 13136902423, 13033660893,
  12929803440, 12825412970, 12720557861, 12615056775, 12508919324, 12402125229, 12294668990, 12186560393, 12077778351, 11968317071,
  11858265669, 11747522953, 11636082742, 11523938760, 11411084569, 11297513614, 11183219218, 11068211678, 10952466831, 10835977556,
  10718736537, 10600754329, 10482005251, 10362481514, 10242193826, 10121115249, 9999294976, 9876686148, 9753260509, 9629009054,
  9503922505, 9377991366, 9251226747, 9123597737, 8995094054, 8865705158, 8735420168, 8604250396, 8472161828, 8339142607,
  8205180545, 8070297384, 7934463974, 7797614932, 7659790806, 7520965124, 7381100771, 7240223606, 7098273469, 6955285784,
  6811186156, 6665995786, 6519685882, 6372235621, 6223629093, 6073842025, 5922848940, 5770630941, 5617164393, 5462424796,
  5306388426, 5149022972, 4990324398, 4830237373, 4668730068, 4505768925, 4341318210, 4175339728, 4007793699, 3838636568,
  3667822910, 3495303386, 3321036550, 3144950538, 2966983552, 2787068563, 2605132049, 2421093321, 2234863954, 2046345386,
  1855432057, 1661992872, 1465886866, 1266951937, 1064998499, 859804031, 651096873, 438545247, 221728686, 0]

private def eVec130 : List Nat :=
[0, 9917415, 19796155, 29635912, 39436384, 49197272, 58918277, 68599108, 78239472, 87839083,
  97397655, 106914909, 116390565, 125824348, 135215987, 144565212, 153871758, 163135361, 172355763, 181532705,
  190665936, 199755204, 208800262, 217800865, 226756771, 235667744, 244533546, 253353947, 262128716, 270857628,
  279540458, 288176987, 296766997, 305310275, 313806607, 322255787, 330657608, 339011868, 347318368, 355576910,
  363787300, 371949348, 380062866, 388127668, 396143573, 404110399, 412027972, 419896117, 427714663, 435483442,
  443202288, 450871039, 458489535, 466057619, 473575136, 481041935, 488457867, 495822786, 503136548, 510399012,
  517610041, 524769498, 531877250, 538933169, 545937125, 552888994, 559788653, 566635982, 573430865, 580173186,
  586862833, 593499697, 600083669, 606614646, 613092525, 619517206, 625888592, 632206587, 638471100, 644682041,
  650839320, 656942854, 662992559, 668988354, 674930161, 680817904, 686651509, 692430905, 698156023, 703826795,
  709443157, 715005046, 720512402, 725965170, 731363296, 736706733, 741995437, 747229368, 752408489, 757532768,
  762602176, 767616689, 772576284, 777480945, 782330656, 787125407, 791865190, 796550002, 801179841, 805754710,
  810274615, 814739565, 819149572, 823504651, 827804819, 832050099, 836240514, 840376090, 844456859, 848482851,
  852454103, 856370652, 860232540, 864039808, 867792503, 871490674, 875134370, 878723646, 882258557, 885739160,
  889165517, 892537690, 895855743, 899119745, 902329763, 905485870, 908588138, 911636644, 914631465, 917572681,
  920460372, 923294623, 926075519, 928803147, 931477595, 934098955, 936667319, 939182781, 941645438, 944055386,
  946412725, 948717556, 950969981, 953170104, 955318030, 957413866, 959457721, 961449704, 963389926, 965278499,
  967115539, 968901158, 970635475, 972318606, 973950671, 975531789, 977062081, 978541671, 979970681, 981349237,
  982677463, 983955487, 985183436, 986361439, 987489626, 988568128, 989597076, 990576602, 991506841, 992387926,
  993219992, 994003177, 994737615, 995423446, 996060807, 996649838, 997190678, 997683468, 998128349, 998525463,
  998874953, 999176961, 999431632, 999639110, 999799540, 999913068, 999979839, 1000000000, 999973699, 999901082,
  999782299, 999617497, 999406826, 999150435, 998848473, 998501092, 998108442, 997670674, 997187939, 996660388,
  996088175, 995471451, 994810368, 994105081, 993355741, 992562503, 991725521, 990844947, 989920937, 988953644,
  987943224, 986889830, 985793794, 984655444, 983475104, 982253099, 980989748, 979685370, 978340280, 976954791,
  975529215, 974063859, 972559029, 971015029, 969432161, 967810724, 966151013, 964453324, 962717948, 960945176,
  959135296, 957288592, 955405347, 953485844, 951530361, 949539174, 947512559, 945450788, 943354131, 941222856,
  939057230, 936857518, 934623981, 932356879, 930056472, 927723014, 925356760, 922957963, 920526872, 918063737,
  915568804, 913042316, 910484518, 907895650, 905275950, 902625657, 899945005, 897234227, 894493557, 891723223,
  888923454, 886094476, 883236513, 880349790, 877434527, 874490943, 871519257, 868519684, 865492440, 862437736,
  859355785, 856246795, 853110976, 849948532, 846759670, 843544592, 840303499, 837036593, 833744071, 830426131,
  827082967, 823714775, 820321747, 816904073, 813461944, 809995547, 806505069, 802990696, 799452610, 795890995,
  792306032, 788697900, 785066777, 781412840, 777736265, 774037226, 770315896, 766572446, 762807046, 759019865,
  755211070, 751380829, 747529306, 743656664, 739763066, 735848674, 731913646, 727958143, 723982321, 719986337,
  715970345, 711934501, 707878955, 703803861, 699709368, 695595626, 691462783, 687310985, 683140378, 678951108,
  674743317, 670517148, 666272743, 662010242, 657729783, 653431506, 649115547, 644782042, 640431126, 636062933,
  631677596, 627275248, 622856017, 618420036, 613967432, 609498333, 605012866, 600511157, 595993332, 591459513,
  586909825, 582360137, 577810449, 573260761, 568711073, 564161385, 559611697, 555062009, 550512321, 545962633,
  541412945, 536863257, 532313569, 527763881, 523214193, 518664505, 514114817, 509565129, 505015441, 500465753,
  495916065, 491366377, 486816689, 482267001, 477717313, 473167625, 468617937, 464068249, 459518561, 454968873,
  450419185, 445869497, 441319809, 436770121, 432220433, 427670745, 423121057, 418571369, 414021681, 409471993,
  404922305, 400372617, 395822929, 391273241, 386723553, 382173865, 377624177, 373074489, 368524801, 363975113,
  359425425, 354875737, 350326049, 345776361, 341226673, 336676985, 332127297, 327577608, 323027919, 318478230,
  313928541, 309378852, 304829163, 300279474, 295729785, 291180096, 286630407, 282080718, 277531029, 272981340,
  268431651, 263881962, 259332273, 254782584, 250232895, 245683206, 241133517, 236583828, 232034139, 227484450,
  222934761, 218385072, 213835383, 209285694, 204736005, 200186316, 195636627, 191086938, 186537249, 181987560,
  177437871, 172888182, 168338493, 163788804, 159239115, 154689426, 150139737, 145590048, 141040359, 136490670,
  131940981, 127391292, 122841603, 118291914, 113742225, 109192536, 104642847, 100093158, 95543469, 90993780,
  86444091, 81894402, 77344713, 72795024, 68245335, 63695646, 59145957, 54596268, 50046579, 45496890,
  40947201, 36397512, 31847823, 27298134, 22748445, 18198756, 13649067, 9099378, 4549689, 0]

private def u130 : List Nat :=
[0, 173149880, 345579801, 517289766, 688279775, 858549835, 1028099949, 1196930126, 1365040373, 1532430702,
  1699101123, 1865051650, 2030282298, 2194793082, 2358584021, 2521655133, 2684006439, 2845637960, 3006549720, 3166741745,
  3326214058, 3484966689, 3642999664, 3800313014, 3956906768, 4112780958, 4267935618, 4422370780, 4576086480, 4729082751,
  4881359630, 5032917156, 5183755363, 5333874292, 5483273980, 5631954466, 5779915791, 5927157992, 6073681111, 6219485188,
  6364570261, 6508936372, 6652583559, 6795511861, 6937721319, 7079211969, 7219983851, 7360037002, 7499371456, 7637987251,
  7775884418, 7913062992, 8049523005, 8185264485, 8320287462, 8454591963, 8588178010, 8721045627, 8853194835, 8984625650,
  9115338088, 9245332162, 9374607879, 9503165246, 9631004267, 9758124939, 9884527258, 10010211215, 10135176796, 10259423984,
  10382952756, 10505763085, 10627854937, 10749228273, 10869883050, 10989819214, 11109036709, 11227535471, 11345315426, 11462376495,
  11578718589, 11694341613, 11809245458, 11923430010, 12036895143, 12149640717, 12261666585, 12372972586, 12483558546, 12593424274,
  12702569567, 12810994205, 12918697951, 13025680582, 13131941897, 13237481712, 13342299859, 13446396184, 13549770551, 13652422845,
  13754352960, 13855560805, 13956046303, 14055809393, 14154850026, 14253168168, 14350763795, 14447636898, 14543787479, 14639215553,
  14733921142, 14827904284, 14921165025, 15013703422, 15105519542, 15196613460, 15286985261, 15376635039, 15465562896, 15553768943,
  15641253295, 15728016079, 15814057426, 15899377474, 15983976368, 16067854259, 16151011302, 16233447658, 16315163493, 16396158977,
  16476434284, 16555989593, 16634825084, 16712940948, 16790337386, 16867014602, 16942972800, 17018212186, 17092732967, 17166535348,
  17239619535, 17311985733, 17383634152, 17454565000, 17524778483, 17594274804, 17663054166, 17731116764, 17798462793, 17865092445,
  17931005907, 17996203362, 18060684989, 18124450960, 18187501444, 18249836604, 18311456595, 18372361567, 18432551666, 18492027031,
  18550787793, 18608834075, 18666165990, 18722783643, 18778687128, 18833876531, 18888351926, 18942113376, 18995160931, 19047494633,
  19099114509, 19150020573, 19200212826, 19249691256, 19298455837, 19346506526, 19393843266, 19440465983, 19486374585, 19531568963,
  19576048990, 19619814520, 19662865387, 19705201406, 19746822369, 19787728047, 19827918188, 19867392517, 19906150734, 19944192513,
  19981517502, 20018125322, 20054015564, 20089187791, 20123641534, 20157376293, 20190391535, 20222686690, 20254261152, 20285114276,
  20315245378, 20344653730, 20373338562, 20401299056, 20428534347, 20455043519, 20480825600, 20505879561, 20530204314, 20553798705,
  20576661511, 20598791436, 20620187106, 20640847062, 20660769752, 20679953526, 20698396622, 20716097158, 20733053118, 20749262333,
  20764722458, 20779430938, 20793389896, 20806601500, 20819067799, 20830790678, 20841772070, 20852013871, 20861518660, 20870287655,
  20878322683, 20885625534, 20892197959, 20898041673, 20903158353, 20907549639, 20911217134, 20914162358, 20916386839, 20917892066,
  20918679493, 20918750534, 20918106565, 20916748878, 20914678774, 20911897515, 20908406326, 20904206392, 20899298810, 20893684688,
  20887365095, 20880341061, 20872613575, 20864183590, 20855052016, 20845219722, 20834687486, 20823456097, 20811526303, 20798898813,
  20785574291, 20771553361, 20756837282, 20741427826, 20725325357, 20708530311, 20691042965, 20672863551, 20653992374, 20634429575,
  20614175248, 20593230175, 20571594351, 20549267724, 20526250194, 20502541613, 20478141783, 20453050455, 20427267465, 20400792461,
  20373625040, 20345764745, 20317211204, 20287963851, 20258022064, 20227385309, 20196052848, 20164024327, 20131299034, 20097876046,
  20063754378, 20028932979, 19993410737, 19957186630, 19920259409, 19882627753, 19844290272, 19805245502, 19765492079, 19725028386,
  19683852727, 19641963326, 19599358589, 19556036707, 19511995386, 19467232659, 19421746371, 19375534098, 19328593634, 19280922325,
  19232517814, 19183377187, 19133497716, 19082876472, 19031510389, 18979396302, 18926530885, 18872910640, 18818531951, 18763391048,
  18707484000, 18650806727, 18593354930, 18535124311, 18476110182, 18416307642, 18355711576, 18294316628, 18232117191, 18169107396,
  18105281083, 18040631789, 17975152725, 17908836832, 17841676554, 17773663916, 17704790490, 17635047349, 17564425011, 17492913388,
  17420501712, 17347178484, 17272931288, 17197746716, 17121610218, 17044505898, 16966416268, 16887321889, 16807200916, 16726028438,
  16643774757, 16561045429, 16477848375, 16394170216, 16309991968, 16225321571, 16140156146, 16054586388, 15968437996, 15881791257,
  15794643157, 15706990646, 15618830627, 15530159963, 15440975471, 15351273925, 15261046151, 15170294736, 15079016312, 14987207461,
  14894864715, 14801984557, 14708557223, 14614585286, 14520065064, 14424992833, 14329364784, 14233170594, 14136412824, 14039087507,
  13941190591, 13842717966, 13743665457, 13644028820, 13543803738, 13442978900, 13341556777, 13239532831, 13136902443, 13033660912,
  12929803459, 12825412989, 12720557880, 12615056793, 12508919342, 12402125247, 12294669008, 12186560411, 12077778368, 11968317088,
  11858265686, 11747522970, 11636082759, 11523938776, 11411084585, 11297513630, 11183219234, 11068211694, 10952466846, 10835977571,
  10718736552, 10600754344, 10482005266, 10362481528, 10242193840, 10121115263, 9999294990, 9876686161, 9753260522, 9629009067,
  9503922518, 9377991379, 9251226759, 9123597749, 8995094066, 8865705170, 8735420180, 8604250407, 8472161839, 8339142618,
  8205180556, 8070297395, 7934463984, 7797614942, 7659790816, 7520965134, 7381100780, 7240223615, 7098273478, 6955285793,
  6811186165, 6665995794, 6519685890, 6372235629, 6223629101, 6073842033, 5922848947, 5770630948, 5617164400, 5462424803,
  5306388433, 5149022978, 4990324404, 4830237379, 4668730074, 4505768931, 4341318215, 4175339733, 4007793704, 3838636573,
  3667822914, 3495303390, 3321036554, 3144950542, 2966983556, 2787068566, 2605132052, 2421093324, 2234863957, 2046345389,
  1855432059, 1661992874, 1465886868, 1266951939, 1064998501, 859804032, 651096874, 438545248, 221728687, 0]

private def c172_m0 : List Nat :=
[0, 143187248, 285780816, 427780780, 569187219, 710000215, 850219853, 989846221, 1128879411, 1267319517,
  1405166636, 1542420868, 1679082315, 1815151081, 1950627272, 2085511000, 2219802375, 2353501509, 2486608517, 2619123514,
  2751046618, 2882377947, 3013117621, 3143265761, 3272822489, 3401787928, 3530162201, 3657945432, 3785137745, 3911739266,
  4037750119, 4163170429, 4288000321, 4412239920, 4535889350, 4658948735, 4781418199, 4903297864, 5024587851, 5145288282,
  5265399276, 5384920952, 5503853426, 5622196815, 5739951231, 5857116787, 5973693593, 6089681758, 6205081386, 6319892585,
  6434115464, 6547750129, 6660796683, 6773255226, 6885125854, 6996408660, 7107103733, 7217211157, 7326731016, 7435663389,
  7544008351, 7651765971, 7758936313, 7865519438, 7971515399, 8076924246, 8181746022, 8285980765, 8389628506, 8492689272,
  8595163083, 8697049951, 8798349884, 8899062882, 8999188939, 9098728043, 9197680175, 9296045307, 9393823403, 9491014419,
  9587618304, 9683634996, 9779064427, 9873906517, 9968161177, 10061828310, 10154907809, 10247399555, 10339303420, 10430619265,
  10521346941, 10611486286, 10701037127, 10789999279, 10878372544, 10966156711, 11053351556, 11139956843, 11225972319, 11311397719,
  11396232762, 11480477152, 11564130577, 11647192709, 11729663203, 11811541696, 11892827808, 11973521139, 12053621271, 12133127765,
  12212040163, 12290357984, 12368080726, 12445207864, 12521738847, 12597673100, 12673010022, 12747748984, 12821889329, 12895430370,
  12968371388, 13040711633, 13112450319, 13183586623, 13254119685, 13324048604, 13393372434, 13462090184, 13530200815, 13597703233,
  13664596289, 13730878770, 13796549397, 13861606815, 13926049589, 13989876188, 14053084977, 14115674190, 14177645195, 14238999342,
  14299737962, 14359862370, 14419374219, 14478275313, 14536566894, 14594250189, 14651326381, 14707796660, 14763662199, 14818924153,
  14873583660, 14927641813, 14981099714, 15033958447, 15086219078, 15137882656, 15188950184, 15239422623, 15289300968, 15338586249,
  15387279372, 15435381197, 15482892674, 15529814709, 15576148217, 15621894234, 15667053582, 15711627036, 15755615381, 15799019442,
  15841839966, 15884077684, 15925733307, 15966807527, 16007301018, 16047214466, 16086548536, 16125303846, 16163480993, 16201080588,
  16238103221, 16274549525, 16310420052, 16345715239, 16380435569, 16414581504, 16448154030, 16481153115, 16513579193, 16545432679,
  16576713967, 16607423431, 16637561425, 16667128282, 16696124314, 16724549778, 16752404944, 16779690062, 16806405361, 16832551047,
  16858127304, 16883134260, 16907572056, 16931440811, 16954740622, 16977471562, 16999633645, 17021226900, 17042251331, 17062706920,
  17082593624, 17101911377, 17120660087, 17138839640, 17156449855, 17173490567, 17189961585, 17205862693, 17221193648, 17235954181,
  17250144508, 17263765239, 17276815927, 17289296183, 17301205504, 17312543356, 17323309266, 17333502641, 17343122857, 17352169813,
  17360642819, 17368541153, 17375864062, 17382610759, 17388780423, 17394372199, 17399385298, 17403818795, 17407671727, 17410943095,
  17413631968, 17415737271, 17417257888, 17418192774, 17418540732, 17418300858, 17417471981, 17416052773, 17414041860, 17411437824,
  17408239198, 17404444589, 17400052431, 17395061110, 17389468958, 17383274253, 17376475350, 17369070415, 17361057556, 17352434820,
  17343200393, 17333352302, 17322888204, 17311806006, 17300103473, 17287778167, 17274827815, 17261249806, 17247041752, 17232200844,
  17216724414, 17200609641, 17183853600, 17166453290, 17148405586, 17129707232, 17110354882, 17090345072, 17069674215, 17048338606,
  17026334374, 17003657647, 16980304253, 16956269860, 16931549964, 16906139879, 16880034726, 16853229420, 16825718653, 16797496884,
  16768558315, 16738896940, 16708506371, 16677379896, 16645510451, 16612890585, 16579512420, 16545367607, 16510447271, 16474741973,
  16438241564, 16400935130, 16362810875, 16323855962, 16284056328, 16243396399, 16201858742, 16159423538, 16116066948, 16072325993,
  16028198968, 15983684142, 15938779775, 15893545706, 15848009181, 15802075779, 15755743697, 15709006846, 15661867651, 15614324253,
  15566374772, 15518017307, 15469245551, 15420061955, 15370464559, 15320451380, 15270020417, 15219165124, 15167878872, 15116168704,
  15064041745, 15011477385, 14958468765, 14905032433, 14851161496, 14796858494, 14742145117, 14686985589, 14631372766, 14575309139,
  14518802137, 14461839554, 14404418960, 14346537886, 14288193855, 14229384347, 14170111917, 14110374016, 14050162890, 13989475883,
  13928315583, 13866679301, 13804574957, 13741989170, 13678902952, 13615324243, 13551250159, 13486771392, 13421713639, 13356157183,
  13290099010, 13223536063, 13156465245, 13088883414, 13020787385, 12952173928, 12883033866, 12813369782, 12743178305, 12672456014,
  12601199439, 12529405056, 12457063100, 12384176139, 12310740488, 12236752418, 12162208117, 12087097258, 12011422397, 11935179565,
  11858364703, 11780973698, 11703002370, 11624446472, 11545301682, 11465556682, 11385213940, 11304268913, 11222716977, 11140553427,
  11057773477, 10974460027, 10890681449, 10806256400, 10721194486, 10635475423, 10549093704, 10462059110, 10374350547, 10285962215,
  10196983224, 10107312374, 10016943479, 9925870254, 9834086256, 9741584920, 9648359562, 9554420471, 9459743477, 9364321450,
  9268147065, 9171230868, 9073547169, 8975088169, 8875864567, 8775849415, 8675091895, 8573545138, 8471180877, 8367990096,
  8263963505, 8159091595, 8053385464, 7946814188, 7839367472, 7731034761, 7621805161, 7511689968, 7400655152, 7288688841,
  7175778830, 7061946843, 6947163711, 6831364033, 6714588337, 6596810129, 6477992274, 6358160607, 6237254945, 6115310687,
  5992253411, 5868104291, 5742834506, 5616423203, 5488854440, 5360103909, 5230146097, 5098962068, 4966528147, 4832819791,
  4697813229, 4561476102, 4423804320, 4284742495, 4144258737, 4002319422, 3858888744, 3713928431, 3567398618, 3419255657,
  3269454020, 3117944255, 2964684790, 2809603622, 2652638793, 2493723096, 2332782805, 2169736994, 2004496962, 1836963823,
  1667031625, 1494568796, 1319433775, 1141463691, 960467936, 776222556, 588453742, 396826135, 200912106, 0]

private def c172_out : List Nat :=
[0, 143182650, 285771646, 427767062, 569168977, 709977474, 850192637, 989814555, 1128843320, 1267279025,
  1405121768, 1542371650, 1679028772, 1815093238, 1950565154, 2085444632, 2219731783, 2353426719, 2486529554, 2619040404,
  2750959386, 2882286619, 3013022223, 3143166319, 3272719029, 3401680475, 3530050781, 3657830071, 3785018470, 3911616102,
  4037623093, 4163039567, 4287865649, 4412101465, 4535747138, 4658802793, 4781268552, 4903144539, 5024430875, 5145127681,
  5265235077, 5384753181, 5503682110, 5622021980, 5739772905, 5856934996, 5973508364, 6089493117, 6204889360, 6319697200,
  6433916747, 6547548107, 6660591383, 6773046675, 6884914079, 6996193688, 7106885590, 7216989870, 7326506612, 7435435895,
  7543777794, 7651532378, 7758699711, 7865279853, 7971272859, 8076678777, 8181497651, 8285729519, 8389374413, 8492432359,
  8594903376, 8696787478, 8798084671, 8898794956, 8998918327, 9098454772, 9197404271, 9295766797, 9393542314, 9490730779,
  9587332139, 9683346333, 9778773292, 9873612937, 9967865180, 10061529923, 10154607058, 10247096467, 10338998022, 10430311584,
  10521037004, 10611174119, 10700722757, 10789682733, 10878053848, 10965835892, 11053028641, 11139631858, 11225645291, 11311068674,
  11395901726, 11480144152, 11563795639, 11646855860, 11729324469, 11811201104, 11892485384, 11973176909, 12053275262, 12132780003,
  12211690674, 12290006795, 12367727863, 12444853353, 12521382714, 12597315371, 12672650723, 12747388141, 12821526968, 12895066517,
  12968006069, 13040344874, 13112082146, 13183217062, 13253748762, 13323676344, 13392998863, 13461715328, 13529824699, 13597325883,
  13664217730, 13730499028, 13796168497, 13861224783, 13925666450, 13989491968, 14052699700, 14115287882, 14177257881, 14238611047,
  14299348711, 14359472187, 14418983129, 14477883340, 14536174063, 14593856524, 14650931906, 14707401399, 14763266176, 14818527391,
  14873186182, 14927243643, 14980700875, 15033558962, 15085818970, 15137481947, 15188548898, 15239020782, 15288898594, 15338183365,
  15386875999, 15434977357, 15482488389, 15529410001, 15575743108, 15621488745, 15666647734, 15711220850, 15755208879, 15798612644,
  15841432894, 15883670358, 15925325747, 15966399754, 16006893053, 16046806329, 16086140247, 16124895425, 16163072460, 16200671963,
  16237694523, 16274140774, 16310011267, 16345306440, 16380026775, 16414172734, 16447745303, 16480744450, 16513170609, 16545024194,
  16576305600, 16607015201, 16637153350, 16666720380, 16695716603, 16724142276, 16751997669, 16779283032, 16805998593, 16832144558,
  16857721113, 16882728384, 16907166512, 16931035616, 16954335793, 16977067117, 16999229601, 17020823273, 17041848138, 17062304177,
  17082191348, 17101509584, 17120258794, 17138438863, 17156049610, 17173090870, 17189562452, 17205464140, 17220795691, 17235556836,
  17249747790, 17263369163, 17276420509, 17288901439, 17300811448, 17312150004, 17322916632, 17333110740, 17342731704, 17351779423,
  17360253206, 17368152332, 17375476048, 17382223566, 17388394065, 17393986691, 17399000654, 17403435029, 17407288853, 17410561128,
  17413250921, 17415357157, 17416878722, 17417814569, 17418163501, 17417924615, 17417096740, 17415678547, 17413668662, 17411065667,
  17407868095, 17404074553, 17399683476, 17394693248, 17389102201, 17382908614, 17376110842, 17368707050, 17360695347, 17352073780,
  17342840534, 17332993636, 17322530743, 17311449762, 17299748458, 17287424394, 17274475295, 17260898552, 17246691775, 17231852156,
  17216377026, 17200263565, 17183508848, 17166109873, 17148063515, 17129366519, 17110015538, 17090007108, 17069337642, 17048003435,
  17026000616, 17003325313, 16979973354, 16955940406, 16931221966, 16905813348, 16879709672, 16852905854, 16825396586, 16797176326,
  16768239276, 16738579431, 16708190402, 16677065477, 16645197593, 16612579297, 16579202712, 16545059489, 16510140753, 16474437065,
  16437938275, 16400633471, 16362510855, 16323557591, 16283759615, 16243101354, 16201565374, 16159131857, 16115776962, 16072037703,
  16027912374, 15983399244, 15938496573, 15893264200, 15847729371, 15801797665, 15755467279, 15708732124, 15661594625, 15614052923,
  15566105138, 15517749369, 15468979309, 15419797409, 15370201708, 15320190225, 15269760958, 15218907361, 15167622805, 15115914332,
  15063789069, 15011226405, 14958219481, 14904784844, 14850915603, 14796614297, 14741902616, 14686744783, 14631133655, 14575071724,
  14518566417, 14461605529, 14404186631, 14346307253, 14287964918, 14229157106, 14169886372, 14110150166, 14049940735, 13989255424,
  13928096819, 13866462233, 13804359585, 13741775494, 13678690972, 13615113959, 13551041570, 13486564499, 13421508442, 13355953682,
  13289897204, 13223335953, 13156266830, 13088686694, 13020592361, 12951980600, 12882842234, 12813179846, 12742990065, 12672269470,
  12601014591, 12529221904, 12456881644, 12383996379, 12310562424, 12236576050, 12162033444, 12086924281, 12011251116, 11935009980,
  11858196814, 11780807505, 11702837873, 11624283670, 11545140576, 11465397272, 11385056226, 11304112895, 11222562655, 11140400801,
  11057622546, 10974310792, 10890533910, 10806110557, 10721050339, 10635332972, 10548952949, 10461920051, 10374213184, 10285826548,
  10196849253, 10107180099, 10016812899, 9925741370, 9833959067, 9741459427, 9648235765, 9554298370, 9459623072, 9364202741,
  9268030052, 9171115550, 9073433547, 8974976243, 8875754337, 8775740881, 8674985057, 8573439996, 8471077431, 8367888346,
  8263863451, 8158993237, 8053288802, 7946719222, 7839274202, 7730943187, 7621715283, 7511601786, 7400568666, 7288604051,
  7175695735, 7061865443, 6947084007, 6831286024, 6714512024, 6596735512, 6477919352, 6358089381, 6237185415, 6115242853,
  5992187273, 5868039849, 5742771760, 5616362153, 5488795086, 5360046251, 5230090134, 5098907801, 4966475576, 4832768916,
  4697764050, 4561428619, 4423758533, 4284698404, 4144216342, 4002278723, 3858849741, 3713891124, 3567363007, 3419221742,
  3269421800, 3117913731, 2964655962, 2809576489, 2652613356, 2493699355, 2332760760, 2169716645, 2004478309, 1836946866,
  1667016364, 1494555231, 1319421906, 1141453518, 960459458, 776215774, 588448656, 396822744, 200910410, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 479 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 349 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 88970655 89660350 1000000 tailC_130_1024 349 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 216640253433 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    216640253433 * 689695 ^ 60 ≤ 46 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 46 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 479, (runPrimalTours 479 130 1024 60 (gsInitList180 479)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 479) (b := 130) (epsP := 1024) (s_sub_b := 349) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 88970655) (bp := 89660350) (p := 689695) (q := 1000000)
    (D := 1000000000) (A := 216640253433) (B := 46) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 479 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 307) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 479 172 44000 12 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 307) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 479 172 44000 26 u130 = c172_out := by
  have ha0 : runPrimalTours 479 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 479 172 44000 26 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 479 172 44000 t u130) (show (26 : Nat) = 14 + 12 from rfl)).trans
      ((runPrimalTours_add 479 172 44000 14 12 u130).trans
        ((congrArg (runPrimalTours 479 172 44000 12) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 479 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 479 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 143182649 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 479 W14_D_FIN W14_EPS_172 (runCone 479 w14OuterCone c172_out) = 143182649 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 143182649 D24 (713200 * 713200) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 479 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 479 479 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 479 479 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 479, (gsSchedUQ24_180 479 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 479 w14OuterStages = (runPrimalTours 479 172 W14_EPS_172 26 (runPrimalTours 479 130 W14_EPS_PRE 60 (gsInitList180 479))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 479 w14OuterStages = (runPrimalTours 479 172 44000 26 (runPrimalTours 479 130 1024 60 (gsInitList180 479))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 26 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 479 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 479) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 479) (le_refl 479)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 479) (le_refl 479)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 143182649 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 479 W14_D_FIN W14_EPS_172
            (runCone 479 w14OuterCone (gsSchedUQ24_180 479 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 479 W14_D_FIN W14_EPS_172 (runCone 479 w14OuterCone c172_out) := hmono_n
      _ = 143182649 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((143182649 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((713200 * 713200 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
