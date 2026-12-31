import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 645` Hermite Multiplier (`gamma = 3044609 / 10000 = 304.460900`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 170x10 -> 171x1 -> 172x17` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `191882445` (`gamma_exact = 304.460844 <= 304.460900`).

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
def W14_GAMMA_NUM : Nat := 3044609
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 170 10 W14_EPS_172
  , .primal 171 1 W14_EPS_172
  , .primal 172 17 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨343, 172, W14_EPS_172⟩
  , ⟨172, 172, W14_EPS_172⟩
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
[0, 1626671872, 3248291968, 4864860288, 6476376832, 8082841600, 9684254592, 11280615808, 12871925248, 14458182912,
  16039388800, 17615542912, 19186645248, 20752695808, 22313694592, 23869641600, 25420536832, 26966380288, 28507171968, 30042911872,
  31573600000, 33099236352, 34619820928, 36135353728, 37645834752, 39151264000, 40651641472, 42146967168, 43637241088, 45122463232,
  46602633600, 48077752192, 49547819008, 51012834048, 52472797312, 53927708800, 55377568512, 56822376448, 58262132608, 59696836992,
  61126489600, 62551090432, 63970639488, 65385136768, 66794582272, 68198976000, 69598317952, 70992608128, 72381846528, 73766033152,
  75145168000, 76519251072, 77888282368, 79252261888, 80611189632, 81965065600, 83313889792, 84657662208, 85996382848, 87330051712,
  88658668800, 89982234112, 91300747648, 92614209408, 93922619392, 95225977600, 96524284032, 97817538688, 99105741568, 100388892672,
  101666992000, 102940039552, 104208035328, 105470979328, 106728871552, 107981712000, 109229500672, 110472237568, 111709922688, 112942556032,
  114170137600, 115392667392, 116610145408, 117822571648, 119029946112, 120232268800, 121429539712, 122621758848, 123808926208, 124991041792,
  126168105600, 127340117632, 128507077888, 129668986368, 130825843072, 131977648000, 133124401152, 134266102528, 135402752128, 136534349952,
  137660896000, 138782390272, 139898832768, 141010223488, 142116562432, 143217849600, 144314084992, 145405268608, 146491400448, 147572480512,
  148648508800, 149719485312, 150785410048, 151846283008, 152902104192, 153952873600, 154998591232, 156039257088, 157074871168, 158105433472,
  159130944000, 160151402752, 161166809728, 162177164928, 163182468352, 164182720000, 165177919872, 166168067968, 167153164288, 168133208832,
  169108201600, 170078142592, 171043031808, 172002869248, 172957654912, 173907388800, 174852070912, 175791701248, 176726279808, 177655806592,
  178580281600, 179499704832, 180414076288, 181323395968, 182227663872, 183126880000, 184021044352, 184910156928, 185794217728, 186673226752,
  187547184000, 188416089472, 189279943168, 190138745088, 190992495232, 191841193600, 192684840192, 193523435008, 194356978048, 195185469312,
  196008908800, 196827296512, 197640632448, 198448916608, 199252148992, 200050329600, 200843458432, 201631535488, 202414560768, 203192534272,
  203965456000, 204733325952, 205496144128, 206253910528, 207006625152, 207754288000, 208496899072, 209234458368, 209966965888, 210694421632,
  211416825600, 212134177792, 212846478208, 213553726848, 214255923712, 214953068800, 215645162112, 216332203648, 217014193408, 217691131392,
  218363017600, 219029852032, 219691634688, 220348365568, 221000044672, 221646672000, 222288247552, 222924771328, 223556243328, 224182663552,
  224804032000, 225420348672, 226031613568, 226637826688, 227238988032, 227835097600, 228426155392, 229012161408, 229593115648, 230169018112,
  230739868800, 231305667712, 231866414848, 232422110208, 232972753792, 233518345600, 234058885632, 234594373888, 235124810368, 235650195072,
  236170528000, 236685809152, 237196038528, 237701216128, 238201341952, 238696416000, 239186438272, 239671408768, 240151327488, 240626194432,
  241096009600, 241560772992, 242020484608, 242475144448, 242924752512, 243369308800, 243808813312, 244243266048, 244672667008, 245097016192,
  245516313600, 245930559232, 246339753088, 246743895168, 247142985472, 247537024000, 247926010752, 248309945728, 248688828928, 249062660352,
  249431440000, 249795167872, 250153843968, 250507468288, 250856040832, 251199561600, 251538030592, 251871447808, 252199813248, 252523126912,
  252841388800, 253154598912, 253462757248, 253765863808, 254063918592, 254356921600, 254644872832, 254927772288, 255205619968, 255478415872,
  255746160000, 256008852352, 256266492928, 256519081728, 256766618752, 257009104000, 257246537472, 257478919168, 257706249088, 257928527232,
  258145753600, 258357928192, 258565051008, 258767122048, 258964141312, 259156108800, 259343024512, 259524888448, 259701700608, 259873460992,
  260040169600, 260201826432, 260358431488, 260509984768, 260656486272, 260797936000, 260934333952, 261065680128, 261191974528, 261313217152,
  261429408000, 261540547072, 261646634368, 261747669888, 261843653632, 261934585600, 262020465792, 262101294208, 262177070848, 262247795712,
  262313468800, 262374090112, 262429659648, 262480177408, 262525643392, 262566057600, 262601420032, 262631730688, 262656989568, 262677196672,
  262692352000, 262702455552, 262707507328, 262707507328, 262702455552, 262692352000, 262677196672, 262656989568, 262631730688, 262601420032,
  262566057600, 262525643392, 262480177408, 262429659648, 262374090112, 262313468800, 262247795712, 262177070848, 262101294208, 262020465792,
  261934585600, 261843653632, 261747669888, 261646634368, 261540547072, 261429408000, 261313217152, 261191974528, 261065680128, 260934333952,
  260797936000, 260656486272, 260509984768, 260358431488, 260201826432, 260040169600, 259873460992, 259701700608, 259524888448, 259343024512,
  259156108800, 258964141312, 258767122048, 258565051008, 258357928192, 258145753600, 257928527232, 257706249088, 257478919168, 257246537472,
  257009104000, 256766618752, 256519081728, 256266492928, 256008852352, 255746160000, 255478415872, 255205619968, 254927772288, 254644872832,
  254356921600, 254063918592, 253765863808, 253462757248, 253154598912, 252841388800, 252523126912, 252199813248, 251871447808, 251538030592,
  251199561600, 250856040832, 250507468288, 250153843968, 249795167872, 249431440000, 249062660352, 248688828928, 248309945728, 247926010752,
  247537024000, 247142985472, 246743895168, 246339753088, 245930559232, 245516313600, 245097016192, 244672667008, 244243266048, 243808813312,
  243369308800, 242924752512, 242475144448, 242020484608, 241560772992, 241096009600, 240626194432, 240151327488, 239671408768, 239186438272,
  238696416000, 238201341952, 237701216128, 237196038528, 236685809152, 236170528000, 235650195072, 235124810368, 234594373888, 234058885632,
  233518345600, 232972753792, 232422110208, 231866414848, 231305667712, 230739868800, 230169018112, 229593115648, 229012161408, 228426155392,
  227835097600, 227238988032, 226637826688, 226031613568, 225420348672, 224804032000, 224182663552, 223556243328, 222924771328, 222288247552,
  221646672000, 221000044672, 220348365568, 219691634688, 219029852032, 218363017600, 217691131392, 217014193408, 216332203648, 215645162112,
  214953068800, 214255923712, 213553726848, 212846478208, 212134177792, 211416825600, 210694421632, 209966965888, 209234458368, 208496899072,
  207754288000, 207006625152, 206253910528, 205496144128, 204733325952, 203965456000, 203192534272, 202414560768, 201631535488, 200843458432,
  200050329600, 199252148992, 198448916608, 197640632448, 196827296512, 196008908800, 195185469312, 194356978048, 193523435008, 192684840192,
  191841193600, 190992495232, 190138745088, 189279943168, 188416089472, 187547184000, 186673226752, 185794217728, 184910156928, 184021044352,
  183126880000, 182227663872, 181323395968, 180414076288, 179499704832, 178580281600, 177655806592, 176726279808, 175791701248, 174852070912,
  173907388800, 172957654912, 172002869248, 171043031808, 170078142592, 169108201600, 168133208832, 167153164288, 166168067968, 165177919872,
  164182720000, 163182468352, 162177164928, 161166809728, 160151402752, 159130944000, 158105433472, 157074871168, 156039257088, 154998591232,
  153952873600, 152902104192, 151846283008, 150785410048, 149719485312, 148648508800, 147572480512, 146491400448, 145405268608, 144314084992,
  143217849600, 142116562432, 141010223488, 139898832768, 138782390272, 137660896000, 136534349952, 135402752128, 134266102528, 133124401152,
  131977648000, 130825843072, 129668986368, 128507077888, 127340117632, 126168105600, 124991041792, 123808926208, 122621758848, 121429539712,
  120232268800, 119029946112, 117822571648, 116610145408, 115392667392, 114170137600, 112942556032, 111709922688, 110472237568, 109229500672,
  107981712000, 106728871552, 105470979328, 104208035328, 102940039552, 101666992000, 100388892672, 99105741568, 97817538688, 96524284032,
  95225977600, 93922619392, 92614209408, 91300747648, 89982234112, 88658668800, 87330051712, 85996382848, 84657662208, 83313889792,
  81965065600, 80611189632, 79252261888, 77888282368, 76519251072, 75145168000, 73766033152, 72381846528, 70992608128, 69598317952,
  68198976000, 66794582272, 65385136768, 63970639488, 62551090432, 61126489600, 59696836992, 58262132608, 56822376448, 55377568512,
  53927708800, 52472797312, 51012834048, 49547819008, 48077752192, 46602633600, 45122463232, 43637241088, 42146967168, 40651641472,
  39151264000, 37645834752, 36135353728, 34619820928, 33099236352, 31573600000, 30042911872, 28507171968, 26966380288, 25420536832,
  23869641600, 22313694592, 20752695808, 19186645248, 17615542912, 16039388800, 14458182912, 12871925248, 11280615808, 9684254592,
  8082841600, 6476376832, 4864860288, 3248291968, 1626671872, 0]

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

private def tailC_170_44000 : List Nat :=
[50416069, 50326588, 50236610, 50207726, 50207726, 50115138, 50022038, 49924153, 49829983, 49735283,
  49640045, 49544263, 49443543, 49346630, 49249154, 49151108, 49052487, 48948762, 48839834, 48739360,
  48647499, 48536591, 48420281, 48321958, 48218326, 48118801, 48042584, 47932395, 47816652, 47704974,
  47602348, 47489230, 47375344, 47260670, 47145218, 47028965, 46917005, 46804293, 46685646, 46566144,
  46451052, 46335156, 46229088, 46111653, 45977188, 45852514, 45726917, 45693998, 45489553, 45366797,
  45243136, 45118557, 44993046, 44866589, 44739172, 44610781, 44475498, 44345065, 44213610, 44081117,
  43947570, 43812951, 43671053, 43534189, 43396199, 43257077, 43116779, 42968831, 42826092, 42682142,
  42536933, 42390456, 42242689, 42093610, 41943194, 41784491, 41631265, 41476628, 41320552, 41163010,
  41003976, 40931195, 40931195, 40755197, 40592230, 40412636, 40231083, 40062920, 39877523, 39690069,
  39595536, 39404887, 39212032, 39016950, 38819557, 38619814, 38417681, 38230218, 38023290, 37813796,
  37601635, 37404774, 37187343, 36967077, 36762582, 36536610, 36365127, 36153114, 35918725, 35681036,
  35439910, 35195268, 34967862, 34716188, 34460680, 34201243, 33937710, 33692451, 33420760, 33144574,
  32863765, 32612478, 32340760, 32012315, 31732217, 31434866, 31109647, 30819316, 30479114, 30183911,
  29825491, 29498403, 29154012, 28800440, 28442992, 28073881, 27692302, 27305246, 26908643, 26502229,
  26087431, 25656432, 25238078, 24782779, 24314030, 23831034, 23332631, 22817458, 22285115, 21733163,
  21161145, 20566762, 19959660, 19312054, 18635397, 17926889, 17182787, 16399020, 15571384, 14693857,
  13764184, 12762907, 11686078, 10520455, 9248193, 7848207, 6286825, 4523640, 2499038]

private def tailC_171_44000 : List Nat :=
[50505050, 50416069, 50326588, 50236610, 50207726, 50207726, 50115138, 50022038, 49924153, 49829983,
  49735283, 49640045, 49544263, 49443543, 49346630, 49249154, 49151108, 49052487, 48948762, 48839834,
  48739360, 48647499, 48536591, 48420281, 48321958, 48218326, 48118801, 48042584, 47932395, 47816652,
  47704974, 47602348, 47489230, 47375344, 47260670, 47145218, 47028965, 46917005, 46804293, 46685646,
  46566144, 46451052, 46335156, 46229088, 46111653, 45977188, 45852514, 45726917, 45693998, 45489553,
  45366797, 45243136, 45118557, 44993046, 44866589, 44739172, 44610781, 44475498, 44345065, 44213610,
  44081117, 43947570, 43812951, 43671053, 43534189, 43396199, 43257077, 43116779, 42968831, 42826092,
  42682142, 42536933, 42390456, 42242689, 42093610, 41943194, 41784491, 41631265, 41476628, 41320552,
  41163010, 41003976, 40931195, 40931195, 40755197, 40592230, 40412636, 40231083, 40062920, 39877523,
  39690069, 39595536, 39404887, 39212032, 39016950, 38819557, 38619814, 38417681, 38230218, 38023290,
  37813796, 37601635, 37404774, 37187343, 36967077, 36762582, 36536610, 36365127, 36153114, 35918725,
  35681036, 35439910, 35195268, 34967862, 34716188, 34460680, 34201243, 33937710, 33692451, 33420760,
  33144574, 32863765, 32612478, 32340760, 32012315, 31732217, 31434866, 31109647, 30819316, 30479114,
  30183911, 29825491, 29498403, 29154012, 28800440, 28442992, 28073881, 27692302, 27305246, 26908643,
  26502229, 26087431, 25656432, 25238078, 24782779, 24314030, 23831034, 23332631, 22817458, 22285115,
  21733163, 21161145, 20566762, 19959660, 19312054, 18635397, 17926889, 17182787, 16399020, 15571384,
  14693857, 13764184, 12762907, 11686078, 10520455, 9248193, 7848207, 6286825, 4523640, 2499038]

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
[0, 232565325, 464411180, 695537566, 925944483, 1155631932, 1384599913, 1612848425, 1840377469, 2067187044,
  2293277150, 2518647787, 2743298953, 2967230648, 3190442871, 3412935620, 3634708894, 3855762691, 4076097010, 4295711848,
  4514607204, 4732783075, 4950239459, 5166976354, 5382993757, 5598291666, 5812870077, 6026728988, 6239868396, 6452288298,
  6663988691, 6874969571, 7085230936, 7294772782, 7503595106, 7711697905, 7919081175, 8125744913, 8331689116, 8536913781,
  8741418904, 8945204482, 9148270512, 9350616991, 9552243916, 9753151284, 9953339093, 10152807339, 10351556020, 10549585134,
  10746894679, 10943484652, 11139355051, 11334505875, 11528937122, 11722648790, 11915640879, 12107913387, 12299466313, 12490299657,
  12680413419, 12869807599, 13058482196, 13246437211, 13433672645, 13620188499, 13805984773, 13991061470, 14175418591, 14359056138,
  14541974113, 14724172518, 14905651357, 15086410633, 15266450349, 15445770509, 15624371116, 15802252175, 15979413691, 16155855668,
  16331578111, 16506581026, 16680864418, 16854428293, 17027272657, 17199397516, 17370802876, 17541488745, 17711455129, 17880702036,
  18049229472, 18217037445, 18384125963, 18550495034, 18716144665, 18881074864, 19045285639, 19208776998, 19371548950, 19533601502,
  19694934663, 19855548440, 20015442841, 20174617875, 20333073549, 20490809871, 20647826848, 20804124487, 20959702795, 21114561778,
  21268701443, 21422121796, 21574822842, 21726804586, 21878067032, 22028610184, 22178434046, 22327538619, 22475923906, 22623589907,
  22770536622, 22916764050, 23062272189, 23207061036, 23351130586, 23494480834, 23637111772, 23779023392, 23920215684, 24060688635,
  24200442232, 24339476460, 24477791302, 24615386741, 24752262758, 24888419334, 25023856449, 25158574081, 25292572209, 25425850812,
  25558409867, 25690249352, 25821369244, 25951769521, 26081450160, 26210411139, 26338652436, 26466174030, 26592975900, 26719058025,
  26844420385, 26969062961, 27092985734, 27216188686, 27338671801, 27460435062, 27581478454, 27701801964, 27821405578, 27940289284,
  28058453072, 28175896932, 28292620856, 28408624837, 28523908869, 28638472948, 28752317071, 28865441236, 28977845443, 29089529693,
  29200493988, 29310738333, 29420262733, 29529067195, 29637151728, 29744516342, 29851161048, 29957085860, 30062290793, 30166775863,
  30270541087, 30373586484, 30475912075, 30577517882, 30678403928, 30778570238, 30878016837, 30976743753, 31074751013, 31172038648,
  31268606688, 31364455164, 31459584109, 31553993556, 31647683540, 31740654097, 31832905262, 31924437072, 32015249565, 32105342779,
  32194716752, 32283371524, 32371307134, 32458523621, 32545021025, 32630799387, 32715858746, 32800199142, 32883820614, 32966723202,
  33048906945, 33130371881, 33211118048, 33291145484, 33370454224, 33449044303, 33526915756, 33604068616, 33680502914, 33756218680,
  33831215942, 33905494727, 33979055060, 34051896963, 34124020456, 34195425557, 34266112281, 34336080640, 34405330643, 34473862296,
  34541675602, 34608770559, 34675147163, 34740805405, 34805745272, 34869966746, 34933469804, 34996254418, 35058320555, 35119668177,
  35180297238, 35240207688, 35299399469, 35357872516, 35415626757, 35472662112, 35528978492, 35584575801, 35639453932, 35693612769,
  35747052186, 35799772046, 35851772200, 35903052487, 35953612732, 36003452746, 36052572325, 36100971249, 36148649279, 36195606196,
  36241841797, 36287355898, 36332148330, 36376218941, 36419567594, 36462194173, 36504098573, 36545280703, 36585740487, 36625477863,
  36664492782, 36702785209, 36740355122, 36777202511, 36813327378, 36848729736, 36883409611, 36917367038, 36950602065, 36983114748,
  37014905153, 37045973357, 37076319444, 37105943508, 37134845651, 37163025983, 37190484621, 37217221690, 37243237322, 37268531656,
  37293104836, 37316957012, 37340088340, 37362498982, 37384189103, 37405158873, 37425408466, 37444938060, 37463747837, 37481837986,
  37499208710, 37515860212, 37531792696, 37547006368, 37561501434, 37575278100, 37588336573, 37600677057, 37612299762, 37623204896,
  37633392665, 37642863272, 37651616918, 37659653801, 37666974116, 37673578054, 37679465802, 37684637543, 37689093455, 37692833712,
  37695858482, 37698167927, 37699762204, 37700641462, 37700805847, 37700255498, 37698990546, 37697011114, 37694317315, 37690909253,
  37686787024, 37681950713, 37676400393, 37670136128, 37663157969, 37655465957, 37647060119, 37637940469, 37628107007, 37617559722,
  37606298589, 37594323564, 37581634590, 37568231593, 37554114480, 37539283144, 37523737456, 37507477272, 37490502425, 37472812729,
  37454407978, 37435287942, 37415452369, 37394900984, 37373633487, 37351649552, 37328948827, 37305530933, 37281395461, 37256541973,
  37230970002, 37204679047, 37177668575, 37149938016, 37121486764, 37092314174, 37062419561, 37031802199, 37000461317, 36968396097,
  36935605674, 36902089131, 36867845498, 36832873745, 36797172784, 36760741461, 36723578553, 36685682764, 36647052720, 36607686962,
  36567583938, 36526741997, 36485159379, 36442834201, 36399764447, 36355947947, 36311382358, 36266065124, 36219998368, 36173184258,
  36125624842, 36077322007, 36028277685, 35978493772, 35927972847, 35876716129, 35824725443, 35772002579, 35718549290, 35664367289,
  35609458255, 35553823827, 35497465608, 35440385118, 35382583884, 35324063397, 35264825110, 35204870437, 35144200755, 35082817354,
  35020721536, 34957914563, 34894397660, 34830172012, 34765238716, 34699598880, 34633253573, 34566203825, 34498450626, 34429994927,
  34360837638, 34290979630, 34220421680, 34149164577, 34077209069, 34004555864, 33931205628, 33857158985, 33782417192, 33706982022,
  33630853839, 33554033079, 33476520019, 33398314891, 33319418000, 33239829487, 33159549447, 33078578660, 32996917122, 32914564781,
  32831521537, 32747787242, 32663361698, 32578244657, 32492435953, 32405935235, 32318742099, 32230856090, 32142276835, 32053003768,
  31963036268, 31872373799, 31781015624, 31688961389, 31596210382, 31502761680, 31408614298, 31313767186, 31218219230, 31121969409,
  31025016474, 30927359104, 30828995909, 30729925426, 30630146289, 30529656882, 30428455509, 30326540394, 30223909943, 30120562348,
  30016495313, 29911706872, 29806194870, 29699956883, 29592990704, 29485293682, 29376863457, 29267697116, 29157791930, 29047144972,
  28935753175, 28823613375, 28710722244, 28597076285, 28482671882, 28367505264, 28251572503, 28134869516, 28017392005, 27899135672,
  27780095828, 27660267575, 27539645795, 27418225133, 27295999982, 27172964473, 27049112446, 26924437439, 26798932661, 26672591054,
  26545405062, 26417366710, 26288467571, 26158698716, 26028050664, 25896513327, 25764075937, 25630726996, 25496454086, 25361243800,
  25225081588, 25087951554, 24949836211, 24810716118, 24670569431, 24529371239, 24387091845, 24244336803, 24101114035, 23957410162,
  23813206200, 23668510090, 23523318951, 23377723479, 23231549373, 23084876920, 22937703107, 22790024882, 22641839149, 22493142771,
  22343932565, 22194205306, 22043951818, 21893174689, 21741870550, 21590035985, 21437667526, 21284761654, 21131308606, 20977310955,
  20822765020, 20667667075, 20512013311, 20355793407, 20199009922, 20041658892, 19883736262, 19725237923, 19566159699, 19406497348,
  19246246553, 19085396001, 18923948164, 18761898504, 18599242402, 18435975158, 18272091991, 18107675807, 17942794984, 17777268184,
  17611105019, 17444285210, 17276803256, 17108668945, 16939861189, 16770374195, 16600297079, 16429528649, 16258062724, 16085893028,
  15913013123, 15739416454, 15565096344, 15390063090, 15214292529, 15037777540, 14860510807, 14682502885, 14503728093, 14324178642,
  14143865240, 13962760949, 13780914962, 13598280420, 13414829067, 13230551898, 13045439635, 12859482782, 12672692449, 12485037725,
  12296508328, 12107093718, 11916783014, 11725587528, 11533473246, 11340428311, 11146440535, 10951531660, 10755672536, 10558797780,
  10360947940, 10162096544, 9962206477, 9761303598, 9559327747, 9356314348, 9152189006, 8946972921, 8740637303, 8533161328,
  8324529086, 8114716304, 7903697505, 7691453791, 7477961528, 7263196217, 7047134133, 6829742965, 6611018677, 6390905938,
  6169372919, 5946386062, 5721909633, 5495905437, 5268333694, 5039150849, 4808311477, 4575766239, 4341473689, 4105361963,
  3867369263, 3627428560, 3385466332, 3141401890, 2895146809, 2646602527, 2395663484, 2142198585, 1886066865, 1627106222,
  1365127070, 1099906888, 831174016, 558596676, 281754401, 0]

private def eVec130 : List Nat :=
[0, 6654218, 13294352, 19920267, 26531829, 33128905, 39711364, 46279072, 52831899, 59369714,
  65892387, 72399788, 78891789, 85368263, 91829080, 98274116, 104703243, 111116336, 117513270, 123893922,
  130258167, 136605884, 142936949, 149251241, 155548639, 161829024, 168092276, 174338275, 180566904, 186778046,
  192971583, 199147399, 205305379, 211445409, 217567373, 223671159, 229756655, 235823747, 241872325, 247902279,
  253913497, 259905871, 265879293, 271833654, 277768848, 283684768, 289581308, 295458363, 301315829, 307153603,
  312971581, 318769661, 324547742, 330305722, 336043503, 341760984, 347458067, 353134654, 358790648, 364425952,
  370040471, 375634109, 381206772, 386758367, 392288800, 397797980, 403285815, 408752215, 414197089, 419620348,
  425021904, 430401668, 435759554, 441095476, 446409347, 451701083, 456970600, 462217814, 467442643, 472645004,
  477824817, 482982001, 488116475, 493228162, 498316982, 503382859, 508425714, 513445473, 518442060, 523415399,
  528365418, 533292042, 538195200, 543074820, 547930830, 552763160, 557571742, 562356505, 567117382, 571854305,
  576567209, 581256026, 585920692, 590561142, 595177312, 599769140, 604336563, 608879520, 613397949, 617891790,
  622360985, 626805474, 631225200, 635620104, 639990132, 644335226, 648655331, 652950394, 657220360, 661465176,
  665684791, 669879153, 674048210, 678191913, 682310212, 686403058, 690470404, 694512201, 698528404, 702518966,
  706483843, 710422989, 714336360, 718223915, 722085609, 725921402, 729731252, 733515120, 737272965, 741004749,
  744710434, 748389982, 752043357, 755670523, 759271445, 762846089, 766394420, 769916406, 773412014, 776881214,
  780323974, 783740265, 787130057, 790493322, 793830032, 797140161, 800423681, 803680567, 806910795, 810114341,
  813291181, 816441293, 819564655, 822661245, 825731045, 828774033, 831790191, 834779502, 837741947, 840677510,
  843586175, 846467927, 849322751, 852150634, 854951563, 857725525, 860472508, 863192503, 865885498, 868551485,
  871190454, 873802397, 876387308, 878945179, 881476005, 883979780, 886456501, 888906162, 891328761, 893724296,
  896092764, 898434165, 900748497, 903035763, 905295961, 907529095, 909735165, 911914176, 914066130, 916191032,
  918288886, 920359699, 922403476, 924420224, 926409951, 928372665, 930308374, 932217087, 934098816, 935953569,
  937781359, 939582197, 941356096, 943103068, 944823128, 946516288, 948182565, 949821974, 951434530, 953020250,
  954579151, 956111251, 957616568, 959095121, 960546930, 961972013, 963370392, 964742088, 966087123, 967405517,
  968697295, 969962479, 971201093, 972413161, 973598708, 974757759, 975890340, 976996478, 978076198, 979129529,
  980156498, 981157133, 982131463, 983079517, 984001325, 984896918, 985766325, 986609578, 987426709, 988217749,
  988982731, 989721688, 990434653, 991121660, 991782744, 992417938, 993027279, 993610800, 994168540, 994700534,
  995206819, 995687436, 996142424, 996571823, 996975675, 997354022, 997706908, 998034377, 998336473, 998613242,
  998864732, 999090988, 999292060, 999467996, 999618846, 999744660, 999845489, 999921385, 999972400, 999998587,
  1000000000, 999976694, 999928722, 999856142, 999759009, 999637380, 999491312, 999320864, 999126093, 998907060,
  998663823, 998396442, 998104979, 997789493, 997450048, 997086705, 996699526, 996288574, 995853913, 995395607,
  994913720, 994408317, 993879462, 993327222, 992751661, 992152847, 991530846, 990885724, 990217550, 989526390,
  988812313, 988075387, 987315680, 986533262, 985728200, 984900566, 984050428, 983177857, 982282922, 981365695,
  980426245, 979464645, 978480964, 977475274, 976447648, 975398156, 974326870, 973233864, 972119209, 970982977,
  969825241, 968646075, 967445551, 966223742, 964980722, 963716564, 962431341, 961125128, 959797997, 958450023,
  957081280, 955691841, 954281782, 952851176, 951400097, 949928620, 948436820, 946924771, 945392546, 943840223,
  942267873, 940675574, 939063398, 937431422, 935779719, 934108365, 932417434, 930707002, 928977143, 927227931,
  925459443, 923671753, 921864935, 920039064, 918194216, 916330465, 914447885, 912546552, 910626540, 908687924,
  906730779, 904755178, 902761197, 900748909, 898718391, 896669714, 894602955, 892518187, 890415484, 888294920,
  886156570, 884000507, 881826805, 879635538, 877426779, 875200602, 872957080, 870696287, 868418356, 866123418,
  863811604, 861483044, 859137867, 856776201, 854398172, 852003907, 849593530, 847167165, 844724935, 842266963,
  839793369, 837304273, 834799795, 832280053, 829745164, 827195246, 824630413, 822050781, 819456462, 816847571,
  814224219, 811586518, 808934577, 806268507, 803588415, 800894411, 798186601, 795465091, 792729986, 789981391,
  787219411, 784444147, 781655702, 778854178, 776039674, 773212292, 770372129, 767519285, 764653856, 761775941,
  758885633, 755983030, 753068225, 750141313, 747202386, 744251537, 741288858, 738314440, 735328373, 732330746,
  729321648, 726301169, 723269394, 720226412, 717172309, 714107169, 711031078, 707944120, 704846379, 701737937,
  698618878, 695489282, 692349230, 689198804, 686038083, 682867145, 679686071, 676494937, 673293821, 670082799,
  666861949, 663631346, 660391064, 657141178, 653881762, 650612889, 647334633, 644047065, 640750256, 637444278,
  634129202, 630805097, 627472033, 624130079, 620779303, 617419773, 614051557, 610674721, 607289331, 603895453,
  600493153, 597082496, 593663545, 590236365, 586801018, 583357568, 579906077, 576446606, 572979218, 569503973,
  566020931, 562530153, 559031698, 555525625, 552011992, 548490859, 544962281, 541426318, 537883025, 534332459,
  530774676, 527209731, 523637680, 520058577, 516472476, 512879431, 509279497, 505672724, 502059168, 498438878,
  494811908, 491178308, 487538130, 483891424, 480238241, 476578630, 472912641, 469246652, 465580663, 461914674,
  458248685, 454582696, 450916707, 447250718, 443584729, 439918740, 436252751, 432586762, 428920773, 425254784,
  421588795, 417922806, 414256817, 410590828, 406924839, 403258850, 399592861, 395926872, 392260883, 388594894,
  384928905, 381262916, 377596927, 373930938, 370264949, 366598960, 362932971, 359266982, 355600993, 351935004,
  348269015, 344603026, 340937037, 337271048, 333605059, 329939070, 326273081, 322607092, 318941103, 315275114,
  311609125, 307943136, 304277147, 300611158, 296945169, 293279180, 289613191, 285947202, 282281213, 278615224,
  274949235, 271283246, 267617257, 263951268, 260285279, 256619290, 252953301, 249287312, 245621323, 241955334,
  238289345, 234623356, 230957367, 227291378, 223625389, 219959400, 216293410, 212627420, 208961430, 205295440,
  201629450, 197963460, 194297470, 190631480, 186965490, 183299500, 179633510, 175967520, 172301530, 168635540,
  164969550, 161303560, 157637570, 153971580, 150305590, 146639600, 142973610, 139307620, 135641630, 131975640,
  128309650, 124643660, 120977670, 117311680, 113645690, 109979700, 106313710, 102647720, 98981730, 95315740,
  91649750, 87983760, 84317770, 80651780, 76985790, 73319800, 69653810, 65987820, 62321830, 58655840,
  54989850, 51323860, 47657870, 43991880, 40325890, 36659900, 32993910, 29327920, 25661930, 21995940,
  18329950, 14663960, 10997970, 7331980, 3665990, 0]

private def u130 : List Nat :=
[0, 232565326, 464411181, 695537567, 925944484, 1155631933, 1384599914, 1612848426, 1840377470, 2067187045,
  2293277151, 2518647788, 2743298954, 2967230649, 3190442873, 3412935622, 3634708896, 3855762693, 4076097012, 4295711850,
  4514607206, 4732783077, 4950239461, 5166976356, 5382993759, 5598291668, 5812870079, 6026728990, 6239868398, 6452288301,
  6663988694, 6874969574, 7085230939, 7294772785, 7503595109, 7711697908, 7919081178, 8125744916, 8331689119, 8536913784,
  8741418907, 8945204485, 9148270515, 9350616994, 9552243920, 9753151288, 9953339097, 10152807343, 10351556024, 10549585138,
  10746894683, 10943484656, 11139355055, 11334505879, 11528937126, 11722648794, 11915640883, 12107913391, 12299466317, 12490299662,
  12680413424, 12869807604, 13058482201, 13246437216, 13433672650, 13620188504, 13805984778, 13991061475, 14175418596, 14359056143,
  14541974118, 14724172523, 14905651362, 15086410638, 15266450354, 15445770514, 15624371122, 15802252181, 15979413697, 16155855674,
  16331578117, 16506581032, 16680864424, 16854428299, 17027272663, 17199397522, 17370802882, 17541488751, 17711455135, 17880702042,
  18049229478, 18217037451, 18384125969, 18550495040, 18716144672, 18881074871, 19045285646, 19208777005, 19371548957, 19533601509,
  19694934670, 19855548447, 20015442848, 20174617882, 20333073556, 20490809878, 20647826855, 20804124494, 20959702802, 21114561785,
  21268701450, 21422121803, 21574822849, 21726804593, 21878067040, 22028610192, 22178434054, 22327538627, 22475923914, 22623589915,
  22770536630, 22916764058, 23062272197, 23207061044, 23351130594, 23494480842, 23637111780, 23779023400, 23920215692, 24060688643,
  24200442240, 24339476468, 24477791310, 24615386749, 24752262766, 24888419342, 25023856458, 25158574090, 25292572218, 25425850821,
  25558409876, 25690249361, 25821369253, 25951769530, 26081450169, 26210411148, 26338652445, 26466174039, 26592975909, 26719058034,
  26844420394, 26969062970, 27092985743, 27216188695, 27338671810, 27460435071, 27581478463, 27701801973, 27821405587, 27940289293,
  28058453081, 28175896941, 28292620866, 28408624847, 28523908879, 28638472958, 28752317081, 28865441246, 28977845453, 29089529703,
  29200493998, 29310738343, 29420262743, 29529067205, 29637151738, 29744516352, 29851161058, 29957085870, 30062290803, 30166775873,
  30270541097, 30373586494, 30475912085, 30577517892, 30678403938, 30778570248, 30878016847, 30976743763, 31074751023, 31172038658,
  31268606698, 31364455174, 31459584119, 31553993566, 31647683550, 31740654107, 31832905273, 31924437083, 32015249576, 32105342790,
  32194716763, 32283371535, 32371307145, 32458523632, 32545021036, 32630799398, 32715858757, 32800199153, 32883820625, 32966723213,
  33048906956, 33130371892, 33211118059, 33291145495, 33370454235, 33449044314, 33526915767, 33604068627, 33680502925, 33756218691,
  33831215953, 33905494738, 33979055071, 34051896974, 34124020467, 34195425568, 34266112292, 34336080651, 34405330654, 34473862307,
  34541675613, 34608770570, 34675147174, 34740805416, 34805745283, 34869966757, 34933469815, 34996254429, 35058320566, 35119668188,
  35180297249, 35240207699, 35299399480, 35357872527, 35415626768, 35472662123, 35528978503, 35584575812, 35639453943, 35693612780,
  35747052197, 35799772057, 35851772211, 35903052498, 35953612743, 36003452757, 36052572336, 36100971260, 36148649290, 36195606207,
  36241841808, 36287355909, 36332148341, 36376218952, 36419567605, 36462194184, 36504098584, 36545280714, 36585740498, 36625477874,
  36664492793, 36702785220, 36740355133, 36777202522, 36813327389, 36848729747, 36883409622, 36917367049, 36950602076, 36983114759,
  37014905164, 37045973368, 37076319455, 37105943519, 37134845662, 37163025994, 37190484632, 37217221701, 37243237333, 37268531667,
  37293104847, 37316957023, 37340088351, 37362498993, 37384189114, 37405158884, 37425408477, 37444938071, 37463747848, 37481837997,
  37499208721, 37515860223, 37531792707, 37547006379, 37561501445, 37575278111, 37588336584, 37600677068, 37612299773, 37623204907,
  37633392676, 37642863283, 37651616929, 37659653812, 37666974127, 37673578065, 37679465813, 37684637554, 37689093466, 37692833723,
  37695858493, 37698167938, 37699762215, 37700641473, 37700805858, 37700255509, 37698990557, 37697011125, 37694317326, 37690909264,
  37686787035, 37681950724, 37676400404, 37670136139, 37663157980, 37655465968, 37647060130, 37637940480, 37628107018, 37617559733,
  37606298600, 37594323575, 37581634601, 37568231604, 37554114491, 37539283155, 37523737467, 37507477283, 37490502436, 37472812740,
  37454407989, 37435287953, 37415452380, 37394900995, 37373633498, 37351649563, 37328948838, 37305530944, 37281395472, 37256541984,
  37230970013, 37204679058, 37177668586, 37149938027, 37121486775, 37092314185, 37062419572, 37031802210, 37000461328, 36968396107,
  36935605684, 36902089141, 36867845508, 36832873755, 36797172794, 36760741471, 36723578563, 36685682774, 36647052730, 36607686972,
  36567583948, 36526742007, 36485159389, 36442834211, 36399764457, 36355947957, 36311382368, 36266065134, 36219998378, 36173184268,
  36125624852, 36077322017, 36028277695, 35978493782, 35927972857, 35876716139, 35824725453, 35772002589, 35718549300, 35664367299,
  35609458265, 35553823837, 35497465618, 35440385128, 35382583894, 35324063407, 35264825120, 35204870447, 35144200765, 35082817363,
  35020721545, 34957914572, 34894397669, 34830172021, 34765238725, 34699598889, 34633253582, 34566203834, 34498450635, 34429994936,
  34360837647, 34290979639, 34220421689, 34149164586, 34077209078, 34004555873, 33931205637, 33857158994, 33782417201, 33706982031,
  33630853848, 33554033088, 33476520028, 33398314900, 33319418009, 33239829496, 33159549456, 33078578669, 32996917131, 32914564790,
  32831521546, 32747787250, 32663361706, 32578244665, 32492435961, 32405935243, 32318742107, 32230856098, 32142276843, 32053003776,
  31963036276, 31872373807, 31781015632, 31688961397, 31596210390, 31502761688, 31408614306, 31313767194, 31218219238, 31121969417,
  31025016482, 30927359112, 30828995917, 30729925434, 30630146297, 30529656890, 30428455517, 30326540402, 30223909951, 30120562356,
  30016495320, 29911706879, 29806194877, 29699956890, 29592990711, 29485293689, 29376863464, 29267697123, 29157791937, 29047144979,
  28935753182, 28823613382, 28710722251, 28597076292, 28482671889, 28367505271, 28251572510, 28134869523, 28017392012, 27899135679,
  27780095835, 27660267582, 27539645802, 27418225140, 27295999989, 27172964480, 27049112452, 26924437445, 26798932667, 26672591060,
  26545405068, 26417366716, 26288467577, 26158698722, 26028050670, 25896513333, 25764075943, 25630727002, 25496454092, 25361243806,
  25225081594, 25087951560, 24949836217, 24810716124, 24670569437, 24529371245, 24387091851, 24244336809, 24101114041, 23957410168,
  23813206206, 23668510096, 23523318956, 23377723484, 23231549378, 23084876925, 22937703112, 22790024887, 22641839154, 22493142776,
  22343932570, 22194205311, 22043951823, 21893174694, 21741870555, 21590035990, 21437667531, 21284761659, 21131308611, 20977310960,
  20822765025, 20667667080, 20512013316, 20355793412, 20199009927, 20041658897, 19883736266, 19725237927, 19566159703, 19406497352,
  19246246557, 19085396005, 18923948168, 18761898508, 18599242406, 18435975162, 18272091995, 18107675811, 17942794988, 17777268188,
  17611105023, 17444285214, 17276803260, 17108668949, 16939861193, 16770374199, 16600297083, 16429528653, 16258062728, 16085893032,
  15913013127, 15739416457, 15565096347, 15390063093, 15214292532, 15037777543, 14860510810, 14682502888, 14503728096, 14324178645,
  14143865243, 13962760952, 13780914965, 13598280423, 13414829070, 13230551901, 13045439638, 12859482785, 12672692452, 12485037728,
  12296508331, 12107093721, 11916783017, 11725587531, 11533473249, 11340428314, 11146440537, 10951531662, 10755672538, 10558797782,
  10360947942, 10162096546, 9962206479, 9761303600, 9559327749, 9356314350, 9152189008, 8946972923, 8740637305, 8533161330,
  8324529088, 8114716306, 7903697507, 7691453793, 7477961530, 7263196219, 7047134135, 6829742967, 6611018679, 6390905940,
  6169372921, 5946386063, 5721909634, 5495905438, 5268333695, 5039150850, 4808311478, 4575766240, 4341473690, 4105361964,
  3867369264, 3627428561, 3385466333, 3141401891, 2895146810, 2646602528, 2395663485, 2142198586, 1886066866, 1627106223,
  1365127071, 1099906889, 831174017, 558596677, 281754402, 0]

private def c170_out : List Nat :=
[0, 195015493, 389429648, 583242426, 776453791, 969063706, 1161072134, 1352479041, 1543284392, 1733488153,
  1923090291, 2112090775, 2300489572, 2488286653, 2675481987, 2862075546, 3048067302, 3233457228, 3418245297, 3602431484,
  3786015764, 3968998114, 4151378511, 4333156934, 4514333361, 4694907773, 4874880150, 5054250474, 5233018728, 5411184896,
  5588748962, 5765710911, 5942070730, 6117828407, 6292983929, 6467537285, 6641488465, 6814837460, 6987584262, 7159728863,
  7331271257, 7502211438, 7672549401, 7842285141, 8011418656, 8179949942, 8347878999, 8515205825, 8681930419, 8848052783,
  9013572917, 9178490824, 9342806506, 9506519966, 9669631209, 9832140239, 9994047062, 10155351684, 10316054111, 10476154351,
  10635652411, 10794548299, 10952842024, 11110533595, 11267623022, 11424110315, 11579995484, 11735278539, 11889959492, 12044038353,
  12197515134, 12350389847, 12502662503, 12654333114, 12805401692, 12955868249, 13105732797, 13254995347, 13403655911, 13551714501,
  13699171128, 13846025803, 13992278537, 14137929341, 14282978224, 14427425196, 14571270267, 14714513444, 14857154736, 14999194150,
  15140631693, 15281467370, 15421701186, 15561333146, 15700363252, 15838791506, 15976617909, 16113842460, 16250465158, 16386486000,
  16521904981, 16656722095, 16790937335, 16924550691, 17057562153, 17189971707, 17321779339, 17452985032, 17583588767, 17713590523,
  17842990276, 17971788000, 18099983667, 18227577245, 18354568700, 18480957995, 18606745090, 18731929942, 18856512504, 18980492725,
  19103870552, 19226645927, 19348818789, 19470389071, 19591356703, 19711721610, 19831483713, 19950642927, 20069199162, 20187152322,
  20304502306, 20421249006, 20537392308, 20652932092, 20767868229, 20882200584, 20995929012, 21109053361, 21221573468, 21333489180,
  21444800353, 21555506855, 21665608565, 21775105372, 21883997172, 21992283869, 22099965376, 22207041614, 22313512512, 22419378006,
  22524638039, 22629292563, 22733341535, 22836784921, 22939622693, 23041854830, 23143481316, 23244502144, 23344917311, 23444726821,
  23543930684, 23642528915, 23740521536, 23837908574, 23934690062, 24030866039, 24126436548, 24221401638, 24315761361, 24409515776,
  24502664945, 24595208935, 24687147816, 24778481663, 24869210554, 24959334573, 25048853805, 25137768340, 25226078272, 25313783697,
  25400884715, 25487381429, 25573273945, 25658562371, 25743246818, 25827327402, 25910804239, 25993677447, 26075947146, 26157613458,
  26238676508, 26319136421, 26398993325, 26478247348, 26556898621, 26634947275, 26712393442, 26789237255, 26865478849, 26941118358,
  27016155917, 27090591661, 27164425726, 27237658248, 27310289363, 27382319205, 27453747910, 27524575612, 27594802446, 27664428544,
  27733454039, 27801879063, 27869703746, 27936928216, 28003552601, 28069577027, 28135001618, 28199826496, 28264051781, 28327677594,
  28390704059, 28453131298, 28514959429, 28576188568, 28636818825, 28696850309, 28756283125, 28815117373, 28873353153, 28930990559,
  28988029683, 29044470610, 29100313421, 29155558192, 29210204993, 29264253891, 29317704945, 29370558210, 29422813734, 29474471560,
  29525531725, 29575994258, 29625859183, 29675126517, 29723796272, 29771868452, 29819343054, 29866220068, 29912499475, 29958181247,
  30003265350, 30047751739, 30091640362, 30134931156, 30177624049, 30219718960, 30261215797, 30302114459, 30342414833, 30382116797,
  30421220218, 30459724950, 30497630835, 30534937704, 30571645374, 30607753650, 30643262323, 30678171170, 30712479955, 30746188427,
  30779296319, 30811803350, 30843709221, 30875013618, 30905716210, 30935816647, 30965314561, 30994209565, 31022501254, 31050189200,
  31077272957, 31103752056, 31129626005, 31154894289, 31179556368, 31203611676, 31227059622, 31249899585, 31272130916, 31293752935,
  31314764932, 31335166162, 31354955845, 31374133163, 31392697261, 31410647240, 31427982158, 31444701026, 31460802805, 31476286401,
  31491150663, 31505394376, 31519016257, 31532014946, 31544388999, 31556136877, 31567256932, 31577747386, 31587609660, 31596845159,
  31605455629, 31613442969, 31620808509, 31627553561, 31633679395, 31639187286, 31644078492, 31648354251, 31652015784, 31655064267,
  31657500884, 31659326799, 31660543159, 31661151093, 31661151683, 31660545967, 31659335017, 31657519942, 31655101723, 31652081295,
  31648459683, 31644237868, 31639416839, 31633997707, 31627981365, 31621368660, 31614160448, 31606357624, 31597961006, 31588971393,
  31579389564, 31569216280, 31558452281, 31547098320, 31535155128, 31522623388, 31509503763, 31495796927, 31481503534, 31466624281,
  31451159782, 31435110537, 31418477088, 31401259957, 31383460197, 31365077830, 31346113350, 31326567229, 31306439919, 31285731852,
  31264443438, 31242575066, 31220127104, 31197099864, 31173493670, 31149308826, 31124545614, 31099204292, 31073285098, 31046788210,
  31019713820, 30992062098, 30963833190, 30935027220, 30905644249, 30875684354, 30845147587, 30814033977, 30782343528, 30750076220,
  30717232007, 30683810819, 30649812519, 30615236985, 30580084071, 30544353602, 30508045379, 30471159174, 30433695248, 30395654264,
  30357035814, 30317839548, 30278064999, 30237711671, 30196779129, 30155266815, 30113174140, 30070501045, 30027246873, 29983410937,
  29938992516, 29893990854, 29848405164, 29802234621, 29755478468, 29708135809, 29660205711, 29611687204, 29562579386, 29512881208,
  29462591583, 29411709492, 29360233764, 29308163524, 29255497627, 29202234767, 29148373595, 29093912713, 29038850677, 28983186115,
  28926917483, 28870043185, 28812561571, 28754470938, 28695769659, 28636455917, 28576527835, 28515983476, 28454821041, 28393038571,
  28330633734, 28267604449, 28203948493, 28139663436, 28074747015, 28009196627, 27943009891, 27876184004, 27808716302, 27740603969,
  27671844082, 27602433641, 27532369522, 27461648468, 27390267131, 27318222042, 27245509609, 27172126121, 27098067698, 27023330460,
  26947910223, 26871802641, 26795003194, 26717507180, 26639309698, 26560405642, 26480789679, 26400456241, 26319399499, 26237613416,
  26155091567, 26071827199, 25987813204, 25903042083, 25817505903, 25731196258, 25644104209, 25556220246, 25467534141, 25378034894,
  25287710611, 25196548348, 25104533918, 25011651608, 24917883824, 24823210561, 24727607745, 24631617128, 24535236970, 24438527110,
  24341514794, 24244105600, 24146297726, 24048085084, 23949470098, 23850450909, 23751025636, 23651192380, 23550944832, 23450285444,
  23349212256, 23247723285, 23145816530, 23043485446, 22940723403, 22837537443, 22733934693, 22629894542, 22525410131, 22420498007,
  22315151279, 22209372485, 22103183316, 21996547996, 21889459381, 21781919963, 21673937169, 21565498794, 21456602408, 21347245543,
  21237425721, 21127140422, 21016392200, 20905178507, 20793491589, 20681328790, 20568692698, 20455580624, 20342000489, 20227938910,
  20113376901, 19998322400, 19882772524, 19766817965, 19650284420, 19533252173, 19415718208, 19297679470, 19179132860, 19060075237,
  18940503416, 18820414168, 18699798314, 18578658439, 18456991171, 18334793089, 18212060722, 18088790548, 17964972800, 17840610047,
  17715698605, 17590234743, 17464214650, 17337627999, 17210477346, 17082758723, 16954468069, 16825601272, 16696154153, 16566122463,
  16435501882, 16304281091, 16172462558, 16040041740, 15907014013, 15773374672, 15639118930, 15504329688, 15369075319, 15233174478,
  15096636773, 14959441918, 14821584407, 14683074021, 14543889666, 14404025542, 14263570759, 14122424118, 13980579431, 13838030415,
  13694770625, 13550793498, 13406092348, 13260677466, 13114524681, 12967626862, 12819976685, 12671584696, 12522425206, 12372490415,
  12221791022, 12070300078, 11918066767, 11765044219, 11611204167, 11456537594, 11301035211, 11144687510, 10987505588, 10829458521,
  10670536014, 10510727512, 10350022120, 10188431135, 10025920528, 9862478425, 9698092622, 9532784843, 9366525919, 9199250449,
  9030998961, 8861744962, 8691451315, 8520143857, 8347762403, 8174342353, 7999809286, 7824184374, 7647438798, 7469551703,
  7290507148, 7110280825, 6928847221, 6746187400, 6562277687, 6377093539, 6190611186, 6002798267, 5813650693, 5623113076,
  5431153527, 5237738420, 5042831951, 4846395846, 4648390241, 4448771488, 4247494059, 4044508503, 3839773247, 3633216287,
  3424775667, 3214384179, 3001968097, 2787446495, 2570730672, 2351721741, 2130313751, 1906375131, 1679764318, 1450318442,
  1217846895, 982125723, 742881118, 499777719, 252387898, 0]

private def c171_out : List Nat :=
[0, 194336682, 388074546, 581213556, 773753677, 965694873, 1157037110, 1347780355, 1537924575, 1727469737,
  1916415811, 2104762766, 2292510572, 2479659200, 2666208623, 2852158813, 3037509743, 3222261388, 3406413724, 3589966726,
  3772920372, 3955274639, 4137029506, 4318184953, 4498740961, 4678697510, 4858054583, 5036812164, 5214970236, 5392528784,
  5569487794, 5745847253, 5921607148, 6096767468, 6271328202, 6445289340, 6618650873, 6791412793, 6963575093, 7135137766,
  7306100806, 7476464209, 7646227970, 7815392086, 7983956555, 8151921374, 8319286543, 8486052061, 8652217929, 8817784147,
  8982750717, 9147117642, 9310884925, 9474052570, 9636620581, 9798588963, 9959957722, 10120726864, 10280896396, 10440466325,
  10599436658, 10757807404, 10915578572, 11072750170, 11229322208, 11385294695, 11540667642, 11695441058, 11849614955, 12003189342,
  12156164231, 12308539633, 12460315558, 12611492018, 12762069023, 12912046585, 13061424714, 13210203422, 13358382718, 13505962614,
  13652943119, 13799324243, 13945105996, 14090288387, 14234871424, 14378855115, 14522239468, 14665024489, 14807210185, 14948796561,
  15089783621, 15230171369, 15369959808, 15509148940, 15647738765, 15785729283, 15923120492, 16059912389, 16196104969, 16331698227,
  16466692155, 16601086745, 16734881985, 16868077864, 17000674367, 17132671478, 17264069178, 17394867447, 17525066262, 17654665599,
  17783665429, 17912065723, 18039866448, 18167067568, 18293669044, 18419670835, 18545072896, 18669875179, 18794077631, 18917680198,
  19040682820, 19163085434, 19284887972, 19406090363, 19526692530, 19646694392, 19766095862, 19884896849, 20003097256, 20120696980,
  20237695912, 20354093936, 20469890930, 20585086764, 20699681301, 20813674396, 20927065894, 21039855632, 21152043455, 21263629217,
  21374612785, 21484994035, 21594772854, 21703949137, 21812522785, 21920493710, 22027861829, 22134627069, 22240789363, 22346348653,
  22451304886, 22555658018, 22659408011, 22762554834, 22865098463, 22967038879, 23068376071, 23169110033, 23269240766, 23368768276,
  23467692574, 23566013679, 23663731613, 23760846407, 23857358095, 23953266716, 24048572315, 24143274940, 24237374646, 24330871490,
  24423765535, 24516056847, 24607745497, 24698831558, 24789315109, 24879196231, 24968475010, 25057151534, 25145225894, 25232698187,
  25319568510, 25405836964, 25491503653, 25576568682, 25661032162, 25744894205, 25828154923, 25910814431, 25992872847, 26074330289,
  26155186878, 26235442737, 26315097988, 26394152757, 26472607170, 26550461353, 26627715434, 26704369542, 26780423806, 26855878356,
  26930733321, 27004988832, 27078645019, 27151702012, 27224159941, 27296018935, 27367279124, 27437940636, 27508003598, 27577468138,
  27646334381, 27714602452, 27782272474, 27849344568, 27915818855, 27981695454, 28046974481, 28111656050, 28175740277, 28239227281,
  28302117177, 28364410078, 28426106093, 28487205328, 28547707886, 28607613866, 28666923363, 28725636470, 28783753277, 28841273869,
  28898198327, 28954526726, 29010259136, 29065395622, 29119936245, 29173881059, 29227230113, 29279983451, 29332141109, 29383703119,
  29434669506, 29485040287, 29534815475, 29583995075, 29632579088, 29680567505, 29727960310, 29774757480, 29820958982, 29866564776,
  29911574813, 29955989035, 29999807375, 30043029756, 30085656092, 30127686288, 30169120236, 30209957820, 30250198913, 30289843377,
  30328891061, 30367341804, 30405195432, 30442451757, 30479110581, 30515171690, 30550634859, 30585499846, 30619766396, 30653434239,
  30686503090, 30718972647, 30750842592, 30782112589, 30812782286, 30842851312, 30872319277, 30901185771, 30929450365, 30957112609,
  30984172032, 31010628139, 31036480412, 31061728309, 31086371262, 31110408677, 31133839932, 31156664376, 31178881328, 31200490075,
  31221489871, 31241879935, 31261659449, 31280827556, 31299383357, 31317325910, 31334654225, 31351367264, 31367463934, 31382943084,
  31397803500, 31412043900, 31425662927, 31438659139, 31451031001, 31462776868, 31473894965, 31484386695, 31494253443, 31503496936,
  31512119050, 31520121098, 31527504374, 31534270130, 31540419625, 31545954098, 31550874772, 31555182849, 31558879490, 31561965862,
  31564443114, 31566312376, 31567574761, 31568231336, 31568283124, 31567731182, 31566576604, 31564820356, 31562463358, 31559506623,
  31555951116, 31551797812, 31547047807, 31541701981, 31535761168, 31529226211, 31522097992, 31514377316, 31506064969, 31497161719,
  31487668313, 31477585481, 31466913963, 31455654479, 31443807700, 31431374277, 31418354874, 31404750134, 31390560742, 31375787302,
  31360430303, 31344490278, 31327967739, 31310863726, 31293178254, 31274911807, 31256064848, 31236637820, 31216631146, 31196045226,
  31174880441, 31153137151, 31130815659, 31107916281, 31084439313, 31060385029, 31035753680, 31010545496, 30984760648, 30958399321,
  30931461677, 30903947857, 30875857976, 30847192091, 30817950272, 30788132565, 30757738993, 30726769554, 30695224222, 30663102946,
  30630405651, 30597132195, 30563282452, 30528856270, 30493853471, 30458273850, 30422117176, 30385383703, 30348074085, 30310187910,
  30271724825, 30232684361, 30193066020, 30152869363, 30112093830, 30070738832, 30028804303, 29986289586, 29943193992, 29899516799,
  29855257252, 29810414561, 29764987903, 29718976518, 29672379511, 29625195950, 29577424864, 29529065352, 29480116367, 29430576821,
  29380445697, 29329721826, 29278404332, 29226492072, 29173983743, 29120877997, 29067173441, 29012868632, 28957962203, 28902452612,
  28846338267, 28789617524, 28732288683, 28674350122, 28615800029, 28556636532, 28496857700, 28436461740, 28375446698, 28313810250,
  28251550322, 28188664698, 28125150957, 28061006843, 27996229762, 27930817342, 27864766790, 27798075452, 27730740522, 27662759088,
  27594128162, 27524844632, 27454905253, 27384306690, 27313045489, 27241118072, 27168520743, 27095249639, 27021300894, 26946670343,
  26871353658, 26795346339, 26718643703, 26641240871, 26563132760, 26484314060, 26404779227, 26324522460, 26243537749, 26161818697,
  26079358584, 25996150334, 25912186483, 25827459136, 25741959926, 25655679958, 25568609768, 25480739177, 25392057240, 25302552122,
  25212210943, 25121019589, 25028962426, 24936021952, 24842178265, 24747407419, 24652250504, 24556705788, 24460771531, 24364507572,
  24267941156, 24170977863, 24073615890, 23975849148, 23877680063, 23779106775, 23680127403, 23580740048, 23480938401, 23380724914,
  23280097627, 23179054557, 23077593703, 22975708520, 22873392377, 22770652318, 22667495469, 22563901218, 22459862707, 22355396484,
  22250495656, 22145162763, 22039419495, 21933230076, 21826587362, 21719493845, 21611956952, 21503964478, 21395513993, 21286603029,
  21177229108, 21067389710, 20957087389, 20846319597, 20735078580, 20623361682, 20511171491, 20398505318, 20285371084, 20171755406,
  20057639298, 19943030698, 19827926723, 19712418065, 19596330421, 19479744075, 19362656011, 19245063173, 19126962464, 19008350742,
  18889224822, 18769581475, 18649411522, 18528717547, 18407496179, 18285743998, 18163457532, 18040633258, 17917261411, 17793344559,
  17668879017, 17543861056, 17418286864, 17292146114, 17165441362, 17038168640, 16910323887, 16781902991, 16652901772, 16523315983,
  16393141303, 16262366412, 16130993779, 15999018861, 15866437035, 15733243595, 15599433754, 15465090413, 15330281945, 15194827005,
  15058735201, 14921986247, 14784574637, 14646510152, 14507771698, 14368353475, 14228344593, 14087643853, 13946245067, 13804141952,
  13661328063, 13517796837, 13373541588, 13228572607, 13082865722, 12936413804, 12789209528, 12641263440, 12492549851, 12343060961,
  12192807468, 12041762425, 11889975015, 11737398367, 11584004216, 11429783544, 11274727062, 11118825262, 10962089241, 10804488074,
  10646011467, 10486648866, 10326389375, 10165244291, 10003179584, 9840183382, 9676243480, 9511381602, 9345568579, 9178739010,
  9010933423, 8842125325, 8672277579, 8501416022, 8329480469, 8156506320, 7982419153, 7807240142, 7630940467, 7453499273,
  7274900619, 7095120197, 6914132494, 6731918574, 6548454762, 6363716515, 6177680063, 5990313045, 5801611372, 5611519656,
  5420006007, 5227036801, 5032576232, 4836586028, 4639026324, 4439853472, 4239021944, 4036482288, 3832192932, 3626081873,
  3418087153, 3208141566, 2996171384, 2782095683, 2565825761, 2347262731, 2126300642, 1902807923, 1676643011, 1447643036,
  1215617390, 980342119, 741543415, 498885917, 251941997, 0]

private def c172_m0 : List Nat :=
[0, 191899165, 383206196, 573921086, 764043829, 953574419, 1142512852, 1330859124, 1518613232, 1705775172,
  1892344942, 2078322541, 2263707968, 2448501222, 2632702304, 2816311216, 2999327959, 3181752535, 3363584948, 3544825201,
  3725473299, 3905529248, 4084993053, 4263864721, 4442144260, 4619831677, 4796926981, 4973430182, 5149341289, 5324660314,
  5499387267, 5673522161, 5847065008, 6020015822, 6192374616, 6364141406, 6535316206, 6705899032, 6875889900, 7045288828,
  7214095832, 7382310931, 7549934143, 7716965488, 7883404984, 8049252652, 8214508513, 8379172587, 8543244896, 8706725462,
  8869614307, 9031911454, 9193616926, 9354730747, 9515252940, 9675183529, 9834522539, 9993269994, 10151425920, 10308990341,
  10465963282, 10622344768, 10778134825, 10933333477, 11087940751, 11241956671, 11395381263, 11548214552, 11700456562, 11852107319,
  12003166847, 12153635171, 12303512314, 12452798300, 12601493153, 12749596895, 12897109549, 13044031136, 13190361678, 13336101196,
  13481249709, 13625807236, 13769773796, 13913149407, 14055934085, 14198127845, 14339730702, 14480742670, 14621163762, 14760993988,
  14900233358, 15038881881, 15176939564, 15314406412, 15451282430, 15587567620, 15723261982, 15858365515, 15992878217, 16126800082,
  16260131103, 16392871270, 16525020572, 16656578995, 16787546523, 16917923137, 17047708815, 17176903532, 17305507261, 17433519972,
  17560941631, 17687772201, 17814011642, 17939659910, 18064716958, 18189182733, 18313057181, 18436340241, 18559031849, 18681131936,
  18802640429, 18923557248, 19043882310, 19163615524, 19282756796, 19401306023, 19519263098, 19636627905, 19753400323, 19869580222,
  19985167463, 20100161901, 20214563379, 20328371750, 20441586876, 20554208627, 20666236881, 20777671527, 20888512465, 20998759603,
  21108412856, 21217472148, 21325937408, 21433808574, 21541085590, 21647768408, 21753856985, 21859351287, 21964251284, 22068556955,
  22172268283, 22275385258, 22377907875, 22479836135, 22581170046, 22681909620, 22782054875, 22881605833, 22980562522, 23078924976,
  23176693233, 23273867337, 23370447335, 23466433279, 23561825226, 23656623237, 23750827376, 23844437711, 23937454313, 24029877259,
  24121706627, 24212942499, 24303584961, 24393634101, 24483090010, 24571952783, 24660222517, 24747899313, 24834983272, 24921474499,
  25007373100, 25092679186, 25177392868, 25261514259, 25345043473, 25427980625, 25510325833, 25592079216, 25673240894, 25753810988,
  25833789620, 25913176913, 25991972991, 26070177977, 26147791996, 26224815173, 26301247634, 26377089503, 26452340905, 26527001965,
  26601072808, 26674553558, 26747444338, 26819745271, 26891456478, 26962578081, 27033110199, 27103052952, 27172406456, 27241170827,
  27309346179, 27376932623, 27443930271, 27510339230, 27576159606, 27641391506, 27706035040, 27770090314, 27833557431, 27896436491,
  27958727590, 28020430822, 28081546275, 28142074034, 28202014183, 28261366801, 28320131962, 28378309736, 28435900189, 28492903379,
  28549319361, 28605148185, 28660389894, 28715044526, 28769112112, 28822592680, 28875486248, 28927792831, 28979512435, 29030645060,
  29081190702, 29131149348, 29180520979, 29229305567, 29277503077, 29325113465, 29372136679, 29418572659, 29464421335, 29509682628,
  29554356450, 29598442704, 29641941282, 29684852066, 29727174928, 29768909729, 29810056320, 29850614540, 29890584215, 29929965160,
  29968757178, 30006960058, 30044573576, 30081597495, 30118031564, 30153875517, 30189129074, 30223791938, 30257863798, 30291344326,
  30324233177, 30356529988, 30388234379, 30419345951, 30449864285, 30479788943, 30509119466, 30537855375, 30565996167, 30593541316,
  30620490273, 30646842463, 30672597284, 30697754108, 30722312278, 30746271106, 30769629875, 30792387834, 30814544197, 30836098142,
  30857048808, 30877395294, 30897136656, 30916271902, 30934799993, 30952719835, 30970030279, 30986730113, 31002818057, 31018292757,
  31033152777, 31047396588, 31061022554, 31074028909, 31086417022, 31098188242, 31109343901, 31119885314, 31129814134, 31139132165,
  31147840651, 31155940817, 31163433847, 31170320931, 31176603243, 31182281937, 31187358151, 31191832979, 31195707524, 31198982869,
  31201660081, 31203740208, 31205224255, 31206113181, 31206407982, 31206109689, 31205219207, 31203737397, 31201665209, 31199003549,
  31195753333, 31191915596, 31187491160, 31182480801, 31176885305, 31170705495, 31163942120, 31156595910, 31148667576, 31140157812,
  31131067291, 31121396698, 31111146700, 31100317914, 31088910939, 31076926384, 31064364840, 31051226940, 31037513236, 31023224166,
  31008360212, 30992921836, 30976910025, 30960324747, 30943166437, 30925435509, 30907132358, 30888257357, 30868810861, 30848793203,
  30828204695, 30807045594, 30785316171, 30763016675, 30740147335, 30716708358, 30692699928, 30668122173, 30642975234, 30617259231,
  30590974260, 30564120395, 30536697650, 30508706053, 30480145609, 30451016300, 30421318084, 30391050894, 30360214639, 30328809204,
  30296834409, 30264290089, 30231176053, 30197492085, 30163237943, 30128413358, 30093018544, 30057054113, 30020519618, 29983414670,
  29945738766, 29907491372, 29868672016, 29829280104, 29789315012, 29748776640, 29707664297, 29665977263, 29623714784, 29580876072,
  29537460308, 29493466637, 29448894269, 29403742279, 29358009705, 29311695549, 29264798878, 29217318618, 29169253653, 29120602938,
  29071365276, 29021539764, 28971125231, 28920120348, 28868523743, 28816333996, 28763549641, 28710169285, 28656191363, 28601614260,
  28546436308, 28490655786, 28434271048, 28377280261, 28319681532, 28261472910, 28202652580, 28143218568, 28083168533, 28022500381,
  27961211878, 27899300585, 27836764230, 27773600202, 27709806112, 27645379153, 27580316655, 27514615799, 27448273659, 27381287234,
  27313653399, 27245368899, 27176430388, 27106834401, 27036577351, 26965655534, 26894065079, 26821802114, 26748862468, 26675241807,
  26600935628, 26525939246, 26450247781, 26373856149, 26296759042, 26218950918, 26140425979, 26061178221, 25981201255, 25900488369,
  25819032499, 25736826194, 25653861576, 25570130296, 25485623479, 25400331687, 25314244770, 25227351815, 25139641026, 25051099566,
  24961713372, 24871466870, 24780342626, 24688320823, 24595377621, 24502050054, 24408336417, 24314234979, 24219744000, 24124923319,
  24029800182, 23934280168, 23838361474, 23742038011, 23645312204, 23548182194, 23450646101, 23352702024, 23254343656, 23155573448,
  23056389439, 22956789648, 22856772073, 22756330168, 22655457304, 22554160523, 22452446952, 22350295980, 22247700748, 22144677803,
  22041220254, 21937330640, 21833030651, 21728284510, 21623085074, 21517434835, 21411341220, 21304792024, 21197784818, 21090317132,
  20982386489, 20873990369, 20765131327, 20655806814, 20546009076, 20435735457, 20324988544, 20213765650, 20102074694, 19989902295,
  19877229465, 19764064144, 19650403447, 19536338068, 19421693703, 19306550635, 19190905850, 19074756291, 18958098860, 18840930417,
  18723247776, 18605047707, 18486321033, 18367070337, 18247292248, 18126983345, 18006140158, 17884759163, 17762830595, 17640357022,
  17517334759, 17393760077, 17269629163, 17144931692, 17019670219, 16893840775, 16767439301, 16640461684, 16512903744, 16384761233,
  16256029831, 16126698219, 15996768865, 15866237226, 15735098678, 15603348516, 15470981953, 15338081891, 15204716701, 15070705040,
  14936056514, 14800750839, 14664782508, 14528161302, 14390866127, 14252891183, 14114325580, 13975068118, 13835112611, 13694452774,
  13553082163, 13410994215, 13268182245, 13124656542, 12980392936, 12835384297, 12689623300, 12543120490, 12395850179, 12247804567,
  12098994353, 11949392589, 11799048457, 11647915088, 11495964215, 11343186822, 11189573619, 11035115097, 10879822354, 10723664466,
  10566631138, 10408711815, 10249895603, 10090193798, 9929572370, 9768019447, 9605522824, 9442104224, 9277734480, 9112348190,
  8945985882, 8778621062, 8610216594, 8440798315, 8270306041, 8098775171, 7926131283, 7752395551, 7577539154, 7401541239,
  7224385864, 7046048721, 6866504296, 6685733655, 6503713122, 6320418154, 6135824980, 5949901241, 5762642847, 5573994410,
  5383924040, 5192398113, 4999380823, 4804833898, 4608717473, 4410987900, 4211599650, 4010503273, 3807657196, 3602989415,
  3396437974, 3187935665, 2977408762, 2764776339, 2549949695, 2332829944, 2113311134, 1891261693, 1666540060, 1438983364,
  1208400997, 974569005, 737213579, 495999360, 250498718, 0]

private def c172_out : List Nat :=
[0, 191886692, 383181285, 573883773, 763994150, 953512411, 1142438551, 1330772566, 1518514453, 1705664210,
  1892221834, 2078187324, 2263560679, 2448341900, 2632530986, 2816127940, 2999132763, 3181545458, 3363366028, 3544594478,
  3725230812, 3905275036, 4084727155, 4263587177, 4441855109, 4619530960, 4796614738, 4973106453, 5149006115, 5324313735,
  5499029324, 5673152895, 5846684461, 6019624035, 6191971631, 6363727264, 6534890949, 6705462702, 6875442540, 7044830479,
  7213626537, 7381830733, 7549443085, 7716463612, 7882892334, 8048729271, 8213974444, 8378627874, 8542689583, 8706159593,
  8869037926, 9031324605, 9193019653, 9354123094, 9514634952, 9674555251, 9833884016, 9992621271, 10150767041, 10308321352,
  10465284228, 10621655695, 10777435778, 10932624503, 11087221895, 11241227979, 11394642781, 11547466326, 11699698639, 11851339745,
  12002389669, 12152848435, 12302716068, 12451992591, 12600678027, 12748772400, 12896275731, 13043188043, 13189509357, 13335239694,
  13480379074, 13624927516, 13768885039, 13912251660, 14055027396, 14197212263, 14338806276, 14479809448, 14620221791, 14760043317,
  14899274036, 15037913956, 15175963085, 15313421428, 15450288990, 15586565772, 15722251776, 15857347000, 15991851442, 16125765096,
  16259087955, 16391820010, 16523961250, 16655511660, 16786471224, 16916839924, 17046617737, 17175804640, 17304400605, 17432405601,
  17559819595, 17686642551, 17812874428, 17938515182, 18063564765, 18188023126, 18311890210, 18435165956, 18557850301, 18679943176,
  18801444506, 18922354214, 19042672215, 19162398419, 19281532731, 19400075049, 19518025265, 19635383265, 19752148926, 19868322119,
  19983902706, 20098890540, 20213285465, 20327087334, 20440296009, 20552911360, 20664933265, 20776361613, 20887196305, 20997437248,
  21107084357, 21216137556, 21324596774, 21432461949, 21539733025, 21646409954, 21752492694, 21857981210, 21962875473, 22067175460,
  22170881156, 22273992550, 22376509637, 22478432419, 22579760903, 22680495101, 22780635031, 22880180716, 22979132183, 23077489465,
  23175252602, 23272421637, 23368996617, 23464977595, 23560364626, 23655157772, 23749357097, 23842962669, 23935974560, 24028392845,
  24120217603, 24211448916, 24302086869, 24392131551, 24481583053, 24570441470, 24658706899, 24746379440, 24833459195, 24919946268,
  25005840765, 25091142798, 25175852478, 25259969917, 25343495229, 25426428530, 25508769937, 25590519569, 25671677546, 25752243989,
  25832219020, 25911602762, 25990395338, 26068596873, 26146207491, 26223227317, 26299656475, 26375495091, 26450743290, 26525401196,
  26599468935, 26672946630, 26745834404, 26818132380, 26889840680, 26960959424, 27031488733, 27101428725, 27170779517, 27239541225,
  27307713962, 27375297841, 27442292971, 27508699461, 27574517417, 27639746945, 27704388155, 27768441153, 27831906042, 27894782922,
  27957071889, 28018773036, 28079886452, 28140412222, 28200350429, 28259701153, 28318464468, 28376640443, 28434229143, 28491230628,
  28547644952, 28603472165, 28658712310, 28713365424, 28767431540, 28820910683, 28873802874, 28926108126, 28977826445, 29028957832,
  29079502281, 29129459781, 29178830311, 29227613845, 29275810346, 29323419771, 29370442067, 29416877175, 29462725024, 29507985536,
  29552658622, 29596744185, 29640242117, 29683152300, 29725474605, 29767208894, 29808355018, 29848912815, 29888882111, 29928262722,
  29967054450, 30005257084, 30042870400, 30079894161, 30116328116, 30152171998, 30187425527, 30222088407, 30256160327, 30289640958,
  30322529955, 30354826955, 30386531578, 30417643424, 30448162076, 30478087094, 30507418020, 30536154374, 30564295653, 30591841332,
  30618790861, 30645143665, 30670899142, 30696056663, 30720615572, 30744575181, 30767934772, 30790693594, 30812850862, 30834405753,
  30855357406, 30875704920, 30895447350, 30914583705, 30933112946, 30951033979, 30968345654, 30985046759, 31001136014, 31016612066,
  31031473478, 31045718720, 31059346156, 31072354022, 31084743685, 31096516494, 31107673781, 31118216860, 31128147385, 31137467159,
  31146177426, 31154279411, 31161774298, 31168663276, 31174947519, 31180628182, 31185706401, 31190183271, 31194059893, 31197337352,
  31200016713, 31202099025, 31203585292, 31204476474, 31204773566, 31204477599, 31203589478, 31202110063, 31200040305, 31197381109,
  31194133390, 31190298184, 31185876313, 31180868552, 31175275686, 31169098539, 31162337860, 31154994379, 31147068806, 31138561835,
  31129474139, 31119806403, 31109559293, 31098733427, 31087329402, 31075347828, 31062789296, 31049654439, 31035943808, 31021657842,
  31006797022, 30991361810, 30975353193, 30958771139, 30941616082, 30923888436, 30905588596, 30886716936, 30867273809, 30847259548,
  30826674465, 30805518818, 30783792877, 30761496891, 30738631089, 30715195677, 30691190840, 30666616705, 30641473414, 30615761085,
  30589479815, 30562629678, 30535210687, 30507222871, 30478666234, 30449540758, 30419846400, 30389583094, 30358750749, 30327349250,
  30295378416, 30262838081, 30229728056, 30196048124, 30161798042, 30126977541, 30091586837, 30055626540, 30019096203, 29981995437,
  29944323739, 29906080575, 29867265471, 29827877835, 29787917043, 29747382993, 29706274996, 29664592331, 29622334243, 29579499946,
  29536088619, 29492099407, 29447531521, 29402384034, 29356655985, 29310346376, 29263454274, 29215978604, 29167918251, 29119272169,
  29070039162, 29020218326, 28969808489, 28918808324, 28867216457, 28815031469, 28762251893, 28708876336, 28654903234, 28600330971,
  28545157879, 28489382237, 28433002399, 28376016531, 28318422741, 28260219077, 28201403725, 28141974711, 28081929692, 28021266575,
  27959983126, 27898076906, 27835545642, 27772386724, 27708597763, 27644175950, 27579118617, 27513422944, 27447086005, 27380104799,
  27312476201, 27244196956, 27175263717, 27105673020, 27035421278, 26964504786, 26892919673, 26820662067, 26747727797, 26674112529,
  26599811760, 26524820805, 26449134783, 26372748610, 26295656979, 26217854347, 26139334917, 26060092684, 25980121259, 25899413929,
  25817963631, 25735762914, 25652803899, 25569078238, 25484577056, 25399290914, 25313209663, 25226322389, 25138617296, 25050081547,
  24960701079, 24870460317, 24779341829, 24687325796, 24594388379, 24501066597, 24407358745, 24313263092, 24218777898, 24123963002,
  24028845650, 23933331421, 23837418512, 23741100834, 23644380812, 23547256587, 23449726279, 23351787987, 23253435404, 23154670981,
  23055492757, 22955898751, 22855886961, 22755450841, 22654583762, 22553292766, 22451584980, 22349439793, 22246850346, 22143833186,
  22040381422, 21936497593, 21832203389, 21727463034, 21622269383, 21516624929, 21410537099, 21303993688, 21196992267, 21089530366,
  20981605508, 20873215173, 20764361916, 20655043188, 20545251235, 20434983401, 20324242273, 20213025164, 20101339993, 19989173379,
  19876506334, 19763346798, 19649691886, 19535632292, 19420993712, 19305856429, 19190217429, 19074073655, 18957422010, 18840259352,
  18722582496, 18604388212, 18485667323, 18366422412, 18246650108, 18126346990, 18005509588, 17884134378, 17762211595, 17639743807,
  17516727329, 17393158432, 17269033303, 17144341617, 17019085929, 16893262270, 16766866581, 16639894749, 16512342594, 16384205868,
  16255480251, 16126154424, 15996230855, 15865705001, 15734572238, 15602827861, 15470467083, 15337572806, 15204213401, 15070207525,
  14935564784, 14800264894, 14664302348, 14527686927, 14390397537, 14252428378, 14113868560, 13974616883, 13834667161, 13694013109,
  13552648283, 13410566120, 13267759935, 13124240017, 12979982196, 12834979342, 12689224130, 12542727106, 12395462580, 12247422753,
  12098618324, 11949022345, 11798683998, 11647556414, 11495611326, 11342839718, 11189232300, 11034779563, 10879492605, 10723340502,
  10566312959, 10408399421, 10249588994, 10089892974, 9929277331, 9767730193, 9605239355, 9441826541, 9277462582, 9112082077,
  8945725554, 8778366519, 8609967837, 8440555343, 8270068854, 8098543769, 7925905666, 7752175719, 7577325107, 7401332977,
  7224183387, 7045852029, 6866313389, 6685548533, 6503533785, 6320244602, 6135657213, 5949739259, 5762486650, 5573843998,
  5383779413, 5192259271, 4999247766, 4804706626, 4608595986, 4410872198, 4211489734, 4010399142, 3807558850, 3602896854,
  3396351198, 3187854674, 2977333556, 2764706918, 2549886059, 2332772093, 2113259068, 1891215412, 1666499564, 1438948653,
  1208372071, 974545864, 737196223, 495987789, 250492933, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 645 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 515 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 105357396 106174120 1000000 tailC_130_1024 515 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 366863376878 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    366863376878 * 816724 ^ 120 ≤ 11 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 11 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 645, (runPrimalTours 645 130 1024 120 (gsInitList180 645)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 645) (b := 130) (epsP := 1024) (s_sub_b := 515) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 105357396) (bp := 106174120) (p := 816724) (q := 1000000)
    (D := 1000000000) (A := 366863376878) (B := 11) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 645 170 44000 10 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 475) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 645 171 44000 1 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 474) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 645 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 473) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 645 172 44000 3 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 473) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 645 172 44000 17 c171_out = c172_out := by
  have ha0 : runPrimalTours 645 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 645 172 44000 17 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 645 172 44000 t c171_out) (show (17 : Nat) = 14 + 3 from rfl)).trans
      ((runPrimalTours_add 645 172 44000 14 3 c171_out).trans
        ((congrArg (runPrimalTours 645 172 44000 3) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 645 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 645 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 191882445 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 645 W14_D_FIN W14_EPS_172 (runCone 645 w14OuterCone c172_out) = 191882445 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 191882445 D24 (3044609 * 3044609) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 645 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 645 645 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 645 645 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 645, (gsSchedUQ24_180 645 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 645 w14OuterStages = (runPrimalTours 645 172 W14_EPS_172 17 (runPrimalTours 645 171 W14_EPS_172 1 (runPrimalTours 645 170 W14_EPS_172 10 (runPrimalTours 645 130 W14_EPS_PRE 120 (gsInitList180 645))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 645 w14OuterStages = (runPrimalTours 645 172 44000 17 (runPrimalTours 645 171 44000 1 (runPrimalTours 645 170 44000 10 (runPrimalTours 645 130 1024 120 (gsInitList180 645))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 645, (runPrimalTours 645 170 44000 10 (runPrimalTours 645 130 1024 120 (gsInitList180 645))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 10 h_stage0_le r hr
  have h2 : ∀ r ≤ 645, (runPrimalTours 645 171 44000 1 (runPrimalTours 645 170 44000 10 (runPrimalTours 645 130 1024 120 (gsInitList180 645)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 17 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 645 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 645) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 645) (le_refl 645)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 645) (le_refl 645)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 191882445 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 645 W14_D_FIN W14_EPS_172
            (runCone 645 w14OuterCone (gsSchedUQ24_180 645 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 645 W14_D_FIN W14_EPS_172 (runCone 645 w14OuterCone c172_out) := hmono_n
      _ = 191882445 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((191882445 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((3044609 * 3044609 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
