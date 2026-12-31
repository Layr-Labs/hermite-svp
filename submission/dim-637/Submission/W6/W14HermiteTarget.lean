import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 637` Hermite Multiplier (`gamma = 2838360 / 10000 = 283.836000`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 170x8 -> 171x3 -> 172x17` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `189528736` (`gamma_exact = 283.835967 <= 283.836000`).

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
def W14_GAMMA_NUM : Nat := 2838360
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 170 8 W14_EPS_172
  , .primal 171 3 W14_EPS_172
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
[0, 1606464768, 3207877760, 4804238976, 6395548416, 7981806080, 9563011968, 11139166080, 12710268416, 14276318976,
  15837317760, 17393264768, 18944160000, 20490003456, 22030795136, 23566535040, 25097223168, 26622859520, 28143444096, 29658976896,
  31169457920, 32674887168, 34175264640, 35670590336, 37160864256, 38646086400, 40126256768, 41601375360, 43071442176, 44536457216,
  45996420480, 47451331968, 48901191680, 50345999616, 51785755776, 53220460160, 54650112768, 56074713600, 57494262656, 58908759936,
  60318205440, 61722599168, 63121941120, 64516231296, 65905469696, 67289656320, 68668791168, 70042874240, 71411905536, 72775885056,
  74134812800, 75488688768, 76837512960, 78181285376, 79520006016, 80853674880, 82182291968, 83505857280, 84824370816, 86137832576,
  87446242560, 88749600768, 90047907200, 91341161856, 92629364736, 93912515840, 95190615168, 96463662720, 97731658496, 98994602496,
  100252494720, 101505335168, 102753123840, 103995860736, 105233545856, 106466179200, 107693760768, 108916290560, 110133768576, 111346194816,
  112553569280, 113755891968, 114953162880, 116145382016, 117332549376, 118514664960, 119691728768, 120863740800, 122030701056, 123192609536,
  124349466240, 125501271168, 126648024320, 127789725696, 128926375296, 130057973120, 131184519168, 132306013440, 133422455936, 134533846656,
  135640185600, 136741472768, 137837708160, 138928891776, 140015023616, 141096103680, 142172131968, 143243108480, 144309033216, 145369906176,
  146425727360, 147476496768, 148522214400, 149562880256, 150598494336, 151629056640, 152654567168, 153675025920, 154690432896, 155700788096,
  156706091520, 157706343168, 158701543040, 159691691136, 160676787456, 161656832000, 162631824768, 163601765760, 164566654976, 165526492416,
  166481278080, 167431011968, 168375694080, 169315324416, 170249902976, 171179429760, 172103904768, 173023328000, 173937699456, 174847019136,
  175751287040, 176650503168, 177544667520, 178433780096, 179317840896, 180196849920, 181070807168, 181939712640, 182803566336, 183662368256,
  184516118400, 185364816768, 186208463360, 187047058176, 187880601216, 188709092480, 189532531968, 190350919680, 191164255616, 191972539776,
  192775772160, 193573952768, 194367081600, 195155158656, 195938183936, 196716157440, 197489079168, 198256949120, 199019767296, 199777533696,
  200530248320, 201277911168, 202020522240, 202758081536, 203490589056, 204218044800, 204940448768, 205657800960, 206370101376, 207077350016,
  207779546880, 208476691968, 209168785280, 209855826816, 210537816576, 211214754560, 211886640768, 212553475200, 213215257856, 213871988736,
  214523667840, 215170295168, 215811870720, 216448394496, 217079866496, 217706286720, 218327655168, 218943971840, 219555236736, 220161449856,
  220762611200, 221358720768, 221949778560, 222535784576, 223116738816, 223692641280, 224263491968, 224829290880, 225390038016, 225945733376,
  226496376960, 227041968768, 227582508800, 228117997056, 228648433536, 229173818240, 229694151168, 230209432320, 230719661696, 231224839296,
  231724965120, 232220039168, 232710061440, 233195031936, 233674950656, 234149817600, 234619632768, 235084396160, 235544107776, 235998767616,
  236448375680, 236892931968, 237332436480, 237766889216, 238196290176, 238620639360, 239039936768, 239454182400, 239863376256, 240267518336,
  240666608640, 241060647168, 241449633920, 241833568896, 242212452096, 242586283520, 242955063168, 243318791040, 243677467136, 244031091456,
  244379664000, 244723184768, 245061653760, 245395070976, 245723436416, 246046750080, 246365011968, 246678222080, 246986380416, 247289486976,
  247587541760, 247880544768, 248168496000, 248451395456, 248729243136, 249002039040, 249269783168, 249532475520, 249790116096, 250042704896,
  250290241920, 250532727168, 250770160640, 251002542336, 251229872256, 251452150400, 251669376768, 251881551360, 252088674176, 252290745216,
  252487764480, 252679731968, 252866647680, 253048511616, 253225323776, 253397084160, 253563792768, 253725449600, 253882054656, 254033607936,
  254180109440, 254321559168, 254457957120, 254589303296, 254715597696, 254836840320, 254953031168, 255064170240, 255170257536, 255271293056,
  255367276800, 255458208768, 255544088960, 255624917376, 255700694016, 255771418880, 255837091968, 255897713280, 255953282816, 256003800576,
  256049266560, 256089680768, 256125043200, 256155353856, 256180612736, 256200819840, 256215975168, 256226078720, 256231130496, 256231130496,
  256226078720, 256215975168, 256200819840, 256180612736, 256155353856, 256125043200, 256089680768, 256049266560, 256003800576, 255953282816,
  255897713280, 255837091968, 255771418880, 255700694016, 255624917376, 255544088960, 255458208768, 255367276800, 255271293056, 255170257536,
  255064170240, 254953031168, 254836840320, 254715597696, 254589303296, 254457957120, 254321559168, 254180109440, 254033607936, 253882054656,
  253725449600, 253563792768, 253397084160, 253225323776, 253048511616, 252866647680, 252679731968, 252487764480, 252290745216, 252088674176,
  251881551360, 251669376768, 251452150400, 251229872256, 251002542336, 250770160640, 250532727168, 250290241920, 250042704896, 249790116096,
  249532475520, 249269783168, 249002039040, 248729243136, 248451395456, 248168496000, 247880544768, 247587541760, 247289486976, 246986380416,
  246678222080, 246365011968, 246046750080, 245723436416, 245395070976, 245061653760, 244723184768, 244379664000, 244031091456, 243677467136,
  243318791040, 242955063168, 242586283520, 242212452096, 241833568896, 241449633920, 241060647168, 240666608640, 240267518336, 239863376256,
  239454182400, 239039936768, 238620639360, 238196290176, 237766889216, 237332436480, 236892931968, 236448375680, 235998767616, 235544107776,
  235084396160, 234619632768, 234149817600, 233674950656, 233195031936, 232710061440, 232220039168, 231724965120, 231224839296, 230719661696,
  230209432320, 229694151168, 229173818240, 228648433536, 228117997056, 227582508800, 227041968768, 226496376960, 225945733376, 225390038016,
  224829290880, 224263491968, 223692641280, 223116738816, 222535784576, 221949778560, 221358720768, 220762611200, 220161449856, 219555236736,
  218943971840, 218327655168, 217706286720, 217079866496, 216448394496, 215811870720, 215170295168, 214523667840, 213871988736, 213215257856,
  212553475200, 211886640768, 211214754560, 210537816576, 209855826816, 209168785280, 208476691968, 207779546880, 207077350016, 206370101376,
  205657800960, 204940448768, 204218044800, 203490589056, 202758081536, 202020522240, 201277911168, 200530248320, 199777533696, 199019767296,
  198256949120, 197489079168, 196716157440, 195938183936, 195155158656, 194367081600, 193573952768, 192775772160, 191972539776, 191164255616,
  190350919680, 189532531968, 188709092480, 187880601216, 187047058176, 186208463360, 185364816768, 184516118400, 183662368256, 182803566336,
  181939712640, 181070807168, 180196849920, 179317840896, 178433780096, 177544667520, 176650503168, 175751287040, 174847019136, 173937699456,
  173023328000, 172103904768, 171179429760, 170249902976, 169315324416, 168375694080, 167431011968, 166481278080, 165526492416, 164566654976,
  163601765760, 162631824768, 161656832000, 160676787456, 159691691136, 158701543040, 157706343168, 156706091520, 155700788096, 154690432896,
  153675025920, 152654567168, 151629056640, 150598494336, 149562880256, 148522214400, 147476496768, 146425727360, 145369906176, 144309033216,
  143243108480, 142172131968, 141096103680, 140015023616, 138928891776, 137837708160, 136741472768, 135640185600, 134533846656, 133422455936,
  132306013440, 131184519168, 130057973120, 128926375296, 127789725696, 126648024320, 125501271168, 124349466240, 123192609536, 122030701056,
  120863740800, 119691728768, 118514664960, 117332549376, 116145382016, 114953162880, 113755891968, 112553569280, 111346194816, 110133768576,
  108916290560, 107693760768, 106466179200, 105233545856, 103995860736, 102753123840, 101505335168, 100252494720, 98994602496, 97731658496,
  96463662720, 95190615168, 93912515840, 92629364736, 91341161856, 90047907200, 88749600768, 87446242560, 86137832576, 84824370816,
  83505857280, 82182291968, 80853674880, 79520006016, 78181285376, 76837512960, 75488688768, 74134812800, 72775885056, 71411905536,
  70042874240, 68668791168, 67289656320, 65905469696, 64516231296, 63121941120, 61722599168, 60318205440, 58908759936, 57494262656,
  56074713600, 54650112768, 53220460160, 51785755776, 50345999616, 48901191680, 47451331968, 45996420480, 44536457216, 43071442176,
  41601375360, 40126256768, 38646086400, 37160864256, 35670590336, 34175264640, 32674887168, 31169457920, 29658976896, 28143444096,
  26622859520, 25097223168, 23566535040, 22030795136, 20490003456, 18944160000, 17393264768, 15837317760, 14276318976, 12710268416,
  11139166080, 9563011968, 7981806080, 6395548416, 4804238976, 3207877760, 1606464768, 0]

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
[0, 229698708, 458677947, 686937716, 914478015, 1141298843, 1367400198, 1592782080, 1817444486, 2041387416,
  2264610867, 2487114838, 2708899326, 2929964330, 3150309847, 3369935875, 3588842411, 3807029452, 4024496996, 4241245040,
  4457273581, 4672582616, 4887172141, 5101042154, 5314192652, 5526623631, 5738335088, 5949327019, 6159599422, 6369152293,
  6577985629, 6786099426, 6993493682, 7200168393, 7406123556, 7611359168, 7815875226, 8019671727, 8222748668, 8425106047,
  8626743861, 8827662108, 9027860785, 9227339891, 9426099423, 9624139379, 9821459758, 10018060559, 10213941780, 10409103421,
  10603545480, 10797267957, 10990270852, 11182554164, 11374117894, 11564962042, 11755086609, 11944491595, 12133177002, 12321142831,
  12508389084, 12694915763, 12880722870, 13065810408, 13250178380, 13433826788, 13616755637, 13798964929, 13980454669, 14161224861,
  14341275509, 14520606619, 14699218195, 14877110242, 15054282766, 15230735773, 15406469269, 15581483260, 15755777753, 15929352755,
  16102208272, 16274344311, 16445760880, 16616457986, 16786435637, 16955693840, 17124232603, 17292051935, 17459151843, 17625532335,
  17791193419, 17956135104, 18120357397, 18283860307, 18446643841, 18608708007, 18770052814, 18930678268, 19090584377, 19249771148,
  19408238588, 19565986704, 19723015502, 19879324988, 20034915167, 20189786044, 20343937623, 20497369908, 20650082902, 20802076608,
  20953351027, 21103906160, 21253742008, 21402858569, 21551255841, 21698933820, 21845892503, 21992131884, 22137651955, 22282452708,
  22426534132, 22569896216, 22712538946, 22854462307, 22995666282, 23136150854, 23275916004, 23414961713, 23553287960, 23690894725,
  23827781986, 23963949721, 24099397908, 24234126525, 24368135549, 24501424958, 24633994730, 24765844842, 24896975272, 25027385999,
  25157077002, 25286048260, 25414299753, 25541831461, 25668643367, 25794735452, 25920107699, 26044760093, 26168692618, 26291905260,
  26414398007, 26536170846, 26657223767, 26777556760, 26897169817, 27016062931, 27134236096, 27251689308, 27368422564, 27484435862,
  27599729202, 27714302584, 27828156012, 27941289489, 28053703021, 28165396615, 28276370280, 28386624026, 28496157865, 28604971810,
  28713065876, 28820440078, 28927094435, 29033028965, 29138243689, 29242738629, 29346513808, 29449569250, 29551904982, 29653521030,
  29754417423, 29854594190, 29954051362, 30052788971, 30150807049, 30248105629, 30344684746, 30440544435, 30535684733, 30630105676,
  30723807302, 30816789649, 30909052755, 31000596660, 31091421402, 31181527022, 31270913559, 31359581053, 31447529544, 31534759072,
  31621269677, 31707061398, 31792134274, 31876488343, 31960123643, 32043040211, 32125238084, 32206717296, 32287477882, 32367519874,
  32446843305, 32525448204, 32603334599, 32680502517, 32756951983, 32832683019, 32907695645, 32981989878, 33055565734, 33128423225,
  33200562360, 33271983146, 33342685584, 33412669674, 33481935411, 33550482786, 33618311785, 33685422391, 33751814581, 33817488328,
  33882443598, 33946680352, 34010198546, 34072998129, 34135079043, 34196441223, 34257084596, 34317009083, 34376214596, 34434701037,
  34492468301, 34549516271, 34605844821, 34661453814, 34716343101, 34770512520, 34823961897, 34876691043, 34928699755, 34979987812,
  35030554975, 35080401024, 35129525758, 35177928992, 35225610557, 35272570301, 35318808087, 35364323799, 35409117332, 35453188595,
  35496537512, 35539164021, 35581068073, 35622249633, 35662708679, 35702445201, 35741459200, 35779750691, 35817319699, 35854166259,
  35890290418, 35925692233, 35960371771, 35994329107, 36027564326, 36060077522, 36091868798, 36122938262, 36153286033, 36182912235,
  36211817000, 36240000466, 36267462778, 36294204087, 36320224548, 36345524322, 36370103575, 36393962477, 36417101202, 36439519929,
  36461218839, 36482198121, 36502457978, 36521998612, 36540820229, 36558923034, 36576307233, 36592973032, 36608920637, 36624150254,
  36638662092, 36652456359, 36665533261, 36677893001, 36689535780, 36700461796, 36710671243, 36720164313, 36728941194, 36737002068,
  36744347113, 36750976503, 36756890406, 36762088984, 36766572393, 36770340783, 36773394300, 36775733083, 36777357264, 36778266965,
  36778462299, 36777943370, 36776710274, 36774763095, 36772101908, 36768726776, 36764637750, 36759834870, 36754318164, 36748087646,
  36741143317, 36733485165, 36725113165, 36716027273, 36706227432, 36695713567, 36684485587, 36672543383, 36659886828, 36646515777,
  36632430063, 36617629500, 36602113881, 36585882977, 36568936537, 36551274285, 36532895920, 36513801118, 36493989526, 36473460764,
  36452214425, 36430250070, 36407567232, 36384165410, 36360044070, 36335202643, 36309640523, 36283357066, 36256351586, 36228623357,
  36200171607, 36170995520, 36141094230, 36110466820, 36079112319, 36047029699, 36014217870, 35980675679, 35946401903, 35911395247,
  35875654336, 35839177710, 35801963819, 35764011011, 35725317525, 35685881480, 35645700859, 35604773492, 35563097035, 35520668933,
  35477491310, 35433566333, 35388896050, 35343482347, 35297327158, 35250432378, 35202800586, 35154433000, 35105331447, 35055497716,
  35004933559, 34953640691, 34901620789, 34848875494, 34795406408, 34741215050, 34686302949, 34630671595, 34574322440, 34517256899,
  34459476349, 34400982081, 34341775396, 34281857556, 34221229785, 34159893269, 34097849105, 34035098401, 33971642227, 33907481612,
  33842617546, 33777050980, 33710782824, 33643813949, 33576145131, 33507777160, 33438710785, 33368946713, 33298485610, 33227328100,
  33155475439, 33082929401, 33009690351, 32935758724, 32861134797, 32785818801, 32709811042, 32633111661, 32555720753, 32477639099,
  32398866694, 32319403486, 32239249375, 32158404213, 32076867802, 31994639894, 31911720323, 31828108737, 31743804734, 31658807857,
  31573117735, 31486733801, 31399655433, 31311882097, 31223413054, 31134247951, 31044386077, 30953826508, 30862568258, 30770610278,
  30677951454, 30584590766, 30490526963, 30395758726, 30300284664, 30204103313, 30107213308, 30009613033, 29911300792, 29812274810,
  29712533491, 29612075029, 29510897127, 29408997819, 29306374950, 29203026095, 29098949049, 28994141159, 28888600066, 28782322857,
  28675306804, 28567548978, 28459046314, 28349795646, 28239793648, 28129036822, 28017521551, 27905244066, 27792200437, 27678386583,
  27563798204, 27448431004, 27332280293, 27215341173, 27097608525, 26979076995, 26859740977, 26739594600, 26618631705, 26496845831,
  26374230186, 26250777712, 26126480852, 26001331633, 25875321626, 25748441903, 25620682984, 25492034780, 25362486522, 25232026713,
  25100642935, 24968321782, 24835048703, 24700807801, 24565581590, 24429350629, 24292093074, 24153784015, 24014393754, 23874527844,
  23734194209, 23593379469, 23452064639, 23310257661, 23167955655, 23025249315, 22881964342, 22738181021, 22593896341, 22449107248,
  22303810648, 22158003402, 22011682329, 21864844202, 21717479847, 21569591850, 21421176844, 21272231411, 21122752085, 20972735345,
  20822171430, 20671062911, 20519406108, 20367197295, 20214432664, 20061101893, 19907207541, 19752745644, 19597712146, 19442102939,
  19285913848, 19129140629, 18971778967, 18813817547, 18655258842, 18496098314, 18336331345, 18175953234, 18014959200, 17853432149,
  17691440459, 17528802791, 17365528758, 17201598081, 17037005260, 16871760082, 16705841459, 16539243597, 16372055614, 16204176316,
  16035599523, 15866318959, 15696328187, 15525620651, 15354189673, 15182045551, 15009164123, 14835538267, 14661160667, 14486041877,
  14310156218, 14133495899, 13956071629, 13777856470, 13598899615, 13419154205, 13238591984, 13057203947, 12874980817, 12691913097,
  12508011897, 12323246305, 12137606041, 11951080563, 11763658992, 11575352638, 11386127488, 11195971686, 11004873043, 10812853301,
  10619883309, 10425897685, 10230936978, 10034974714, 9837973779, 9639960033, 9440873315, 9240749049, 9039512839, 8837185887,
  8633739401, 8429152558, 8223409449, 8016485800, 7808356133, 7599001552, 7388398422, 7176522243, 6963349291, 6748847256,
  6533012100, 6315788493, 6097144606, 5877046881, 5655459584, 5432344520, 5207661910, 4981368198, 4753417959, 4523761854,
  4292358436, 4059135843, 3824032275, 3586980704, 3347907609, 3106732300, 2863366351, 2617711201, 2369661290, 2119085523,
  1865842936, 1609771425, 1350681406, 1088350357, 822506618, 552818410, 278865268, 0]

private def eVec130 : List Nat :=
[0, 6763020, 13511355, 20244868, 26963418, 33666869, 40355082, 47027920, 53685248, 60326930,
  66952832, 73562819, 80156758, 86734516, 93295962, 99840964, 106369391, 112881115, 119376004, 125853932,
  132314770, 138758392, 145184670, 151593479, 157984695, 164358193, 170713849, 177051542, 183371148, 189672546,
  195955616, 202220238, 208466293, 214693662, 220902228, 227091873, 233262482, 239413939, 245546129, 251658938,
  257752253, 263825961, 269879951, 275914111, 281928332, 287922503, 293896516, 299850263, 305783636, 311696529,
  317588836, 323460453, 329311274, 335141196, 340950117, 346737935, 352504548, 358249855, 363973758, 369676157,
  375356954, 381016051, 386653352, 392268761, 397862182, 403433522, 408982687, 414509584, 420014121, 425496206,
  430955750, 436392662, 441806853, 447198235, 452566721, 457912224, 463234658, 468533938, 473809980, 479062700,
  484292015, 489497843, 494680103, 499838715, 504973598, 510084674, 515171864, 520235092, 525274280, 530289352,
  535280234, 540246851, 545189130, 550106997, 555000382, 559869211, 564713416, 569532925, 574327671, 579097585,
  583842599, 588562647, 593257663, 597927582, 602572340, 607191872, 611786115, 616355009, 620898491, 625416500,
  629908977, 634375863, 638817100, 643232629, 647622394, 651986339, 656324408, 660636547, 664922702, 669182819,
  673416847, 677624734, 681806428, 685961880, 690091041, 694193860, 698270292, 702320288, 706343802, 710340789,
  714311203, 718255001, 722172139, 726062575, 729926267, 733763174, 737573256, 741356474, 745112788, 748842162,
  752544557, 756219939, 759868270, 763489518, 767083646, 770650624, 774190418, 777702997, 781188329, 784646386,
  788077138, 791480556, 794856613, 798205282, 801526538, 804820354, 808086707, 811325573, 814536929, 817720752,
  820877022, 824005718, 827106820, 830180309, 833226167, 836244377, 839234921, 842197785, 845132952, 848040408,
  850920141, 853772136, 856596381, 859392866, 862161580, 864902512, 867615655, 870300998, 872958535, 875588259,
  878190163, 880764243, 883310492, 885828908, 888319488, 890782227, 893217125, 895624181, 898003394, 900354764,
  902678293, 904973981, 907241832, 909481848, 911694033, 913878391, 916034928, 918163650, 920264562, 922337672,
  924382988, 926400518, 928390271, 930352257, 932286486, 934192970, 936071719, 937922747, 939746066, 941541689,
  943309632, 945049908, 946762533, 948447523, 950104895, 951734666, 953336854, 954911477, 956458555, 957978106,
  959470151, 960934710, 962371806, 963781460, 965163694, 966518531, 967845996, 969146111, 970418902, 971664394,
  972882613, 974073585, 975237336, 976373894, 977483287, 978565544, 979620692, 980648762, 981649783, 982623785,
  983570800, 984490859, 985383994, 986250237, 987089620, 987902177, 988687943, 989446949, 990179233, 990884828,
  991563770, 992216096, 992841843, 993441050, 994013757, 994560003, 995079831, 995573282, 996040401, 996481230,
  996895817, 997284205, 997646443, 997982577, 998292656, 998576730, 998834848, 999067061, 999273421, 999453979,
  999608790, 999737906, 999841382, 999919274, 999971636, 999998526, 1000000000, 999976116, 999926933, 999852509,
  999752903, 999628177, 999478390, 999303603, 999103880, 998879281, 998629869, 998355708, 998056862, 997733395,
  997385371, 997012856, 996615916, 996194616, 995749023, 995279204, 994785227, 994267158, 993725067, 993159022,
  992569091, 991955344, 991317850, 990656680, 989971904, 989263591, 988531814, 987776643, 986998149, 986196405,
  985371483, 984523454, 983652392, 982758369, 981841458, 980901733, 979939266, 978954133, 977946406, 976916160,
  975863470, 974788409, 973691053, 972571476, 971429753, 970265960, 969080173, 967872465, 966642914, 965391596,
  964118584, 962823957, 961507790, 960170160, 958811142, 957430814, 956029251, 954606530, 953162729, 951697923,
  950212190, 948705607, 947178251, 945630197, 944061525, 942472310, 940862630, 939232563, 937582184, 935911572,
  934220803, 932509955, 930779105, 929028331, 927257709, 925467317, 923657231, 921827530, 919978290, 918109589,
  916221503, 914314109, 912387485, 910441708, 908476854, 906493001, 904490225, 902468603, 900428211, 898369127,
  896291428, 894195188, 892080486, 889947397, 887795997, 885626363, 883438571, 881232697, 879008817, 876767006,
  874507403, 872230144, 869935365, 867623202, 865293787, 862947253, 860583733, 858203356, 855806253, 853392552,
  850962380, 848515865, 846053132, 843574306, 841079511, 838568870, 836042503, 833500534, 830943080, 828370263,
  825782199, 823179005, 820560800, 817927697, 815279812, 812617258, 809940147, 807248593, 804542706, 801822596,
  799088373, 796340146, 793578021, 790802106, 788012508, 785209330, 782392679, 779562656, 776719366, 773862910,
  770993390, 768110906, 765215558, 762307444, 759386663, 756453313, 753507490, 750549289, 747578807, 744596138,
  741601375, 738594611, 735575940, 732545451, 729503237, 726449388, 723383992, 720307139, 717218917, 714119414,
  711008715, 707886908, 704754078, 701610309, 698455686, 695290292, 692114210, 688927522, 685730310, 682522655,
  679304637, 676076335, 672837830, 669589199, 666330520, 663061871, 659783328, 656494968, 653196865, 649889096,
  646571733, 643244852, 639908524, 636562824, 633207823, 629843592, 626470202, 623087725, 619696229, 616295785,
  612886461, 609468325, 606041446, 602605890, 599161724, 595709014, 592247827, 588778226, 585300278, 581814047,
  578319595, 574816986, 571306284, 567787549, 564260845, 560726232, 557183771, 553633523, 550075547, 546509903,
  542936650, 539355846, 535767550, 532171818, 528568709, 524958280, 521340585, 517715682, 514083625, 510444470,
  506798272, 503145084, 499484960, 495817954, 492144118, 488463506, 484776169, 481082158, 477381527, 473680896,
  469980264, 466279632, 462579000, 458878368, 455177736, 451477104, 447776472, 444075840, 440375208, 436674576,
  432973944, 429273312, 425572680, 421872048, 418171416, 414470784, 410770152, 407069520, 403368888, 399668256,
  395967624, 392266992, 388566360, 384865728, 381165096, 377464464, 373763832, 370063200, 366362568, 362661936,
  358961304, 355260672, 351560040, 347859408, 344158776, 340458144, 336757512, 333056880, 329356248, 325655616,
  321954984, 318254352, 314553720, 310853088, 307152456, 303451824, 299751192, 296050560, 292349928, 288649296,
  284948664, 281248032, 277547400, 273846768, 270146136, 266445504, 262744872, 259044240, 255343608, 251642976,
  247942344, 244241712, 240541080, 236840448, 233139816, 229439184, 225738552, 222037920, 218337288, 214636656,
  210936024, 207235392, 203534760, 199834128, 196133496, 192432864, 188732232, 185031600, 181330968, 177630336,
  173929704, 170229072, 166528440, 162827808, 159127176, 155426544, 151725912, 148025280, 144324648, 140624016,
  136923384, 133222752, 129522120, 125821488, 122120856, 118420224, 114719592, 111018960, 107318328, 103617696,
  99917064, 96216432, 92515800, 88815168, 85114536, 81413904, 77713272, 74012640, 70312008, 66611376,
  62910744, 59210112, 55509480, 51808848, 48108216, 44407584, 40706952, 37006320, 33305688, 29605056,
  25904424, 22203792, 18503160, 14802528, 11101896, 7401264, 3700632, 0]

private def u130 : List Nat :=
[0, 229698709, 458677948, 686937717, 914478016, 1141298844, 1367400199, 1592782081, 1817444487, 2041387417,
  2264610868, 2487114839, 2708899327, 2929964331, 3150309848, 3369935876, 3588842412, 3807029453, 4024496997, 4241245041,
  4457273582, 4672582617, 4887172142, 5101042155, 5314192653, 5526623632, 5738335090, 5949327021, 6159599424, 6369152295,
  6577985631, 6786099428, 6993493684, 7200168395, 7406123558, 7611359170, 7815875228, 8019671729, 8222748670, 8425106049,
  8626743863, 8827662110, 9027860787, 9227339893, 9426099425, 9624139381, 9821459760, 10018060561, 10213941782, 10409103423,
  10603545482, 10797267959, 10990270854, 11182554167, 11374117897, 11564962045, 11755086612, 11944491598, 12133177005, 12321142834,
  12508389087, 12694915766, 12880722873, 13065810411, 13250178383, 13433826791, 13616755640, 13798964932, 13980454672, 14161224864,
  14341275512, 14520606622, 14699218198, 14877110245, 15054282769, 15230735776, 15406469272, 15581483263, 15755777756, 15929352758,
  16102208275, 16274344314, 16445760883, 16616457989, 16786435641, 16955693844, 17124232607, 17292051939, 17459151847, 17625532339,
  17791193423, 17956135108, 18120357401, 18283860311, 18446643845, 18608708011, 18770052818, 18930678272, 19090584381, 19249771152,
  19408238592, 19565986708, 19723015506, 19879324992, 20034915171, 20189786048, 20343937627, 20497369912, 20650082906, 20802076612,
  20953351031, 21103906164, 21253742012, 21402858573, 21551255845, 21698933824, 21845892507, 21992131888, 22137651959, 22282452713,
  22426534137, 22569896221, 22712538951, 22854462312, 22995666287, 23136150859, 23275916009, 23414961718, 23553287965, 23690894730,
  23827781991, 23963949726, 24099397913, 24234126530, 24368135554, 24501424963, 24633994735, 24765844847, 24896975277, 25027386004,
  25157077007, 25286048265, 25414299758, 25541831466, 25668643372, 25794735457, 25920107704, 26044760098, 26168692623, 26291905265,
  26414398012, 26536170851, 26657223772, 26777556765, 26897169822, 27016062936, 27134236101, 27251689313, 27368422569, 27484435867,
  27599729207, 27714302589, 27828156017, 27941289494, 28053703026, 28165396621, 28276370286, 28386624032, 28496157871, 28604971816,
  28713065882, 28820440084, 28927094441, 29033028971, 29138243695, 29242738635, 29346513814, 29449569256, 29551904988, 29653521036,
  29754417429, 29854594196, 29954051368, 30052788977, 30150807055, 30248105635, 30344684752, 30440544441, 30535684739, 30630105682,
  30723807308, 30816789655, 30909052761, 31000596666, 31091421408, 31181527028, 31270913565, 31359581059, 31447529550, 31534759078,
  31621269683, 31707061404, 31792134280, 31876488349, 31960123649, 32043040217, 32125238090, 32206717302, 32287477888, 32367519880,
  32446843311, 32525448210, 32603334605, 32680502523, 32756951989, 32832683025, 32907695651, 32981989884, 33055565740, 33128423231,
  33200562366, 33271983152, 33342685590, 33412669680, 33481935417, 33550482792, 33618311791, 33685422397, 33751814587, 33817488334,
  33882443604, 33946680358, 34010198552, 34072998135, 34135079049, 34196441229, 34257084602, 34317009089, 34376214602, 34434701043,
  34492468307, 34549516277, 34605844827, 34661453820, 34716343107, 34770512526, 34823961903, 34876691049, 34928699761, 34979987818,
  35030554981, 35080401030, 35129525764, 35177928998, 35225610563, 35272570307, 35318808093, 35364323805, 35409117338, 35453188601,
  35496537518, 35539164027, 35581068079, 35622249639, 35662708685, 35702445207, 35741459206, 35779750697, 35817319705, 35854166265,
  35890290424, 35925692239, 35960371777, 35994329113, 36027564332, 36060077528, 36091868804, 36122938268, 36153286039, 36182912241,
  36211817006, 36240000472, 36267462784, 36294204093, 36320224554, 36345524328, 36370103581, 36393962483, 36417101208, 36439519935,
  36461218845, 36482198127, 36502457984, 36521998618, 36540820235, 36558923040, 36576307239, 36592973038, 36608920643, 36624150260,
  36638662098, 36652456365, 36665533267, 36677893007, 36689535786, 36700461802, 36710671249, 36720164319, 36728941200, 36737002074,
  36744347119, 36750976509, 36756890412, 36762088990, 36766572399, 36770340789, 36773394306, 36775733089, 36777357270, 36778266971,
  36778462305, 36777943376, 36776710280, 36774763101, 36772101914, 36768726782, 36764637756, 36759834876, 36754318170, 36748087652,
  36741143323, 36733485171, 36725113171, 36716027279, 36706227438, 36695713573, 36684485593, 36672543389, 36659886834, 36646515783,
  36632430069, 36617629506, 36602113887, 36585882983, 36568936543, 36551274291, 36532895926, 36513801124, 36493989532, 36473460770,
  36452214431, 36430250076, 36407567238, 36384165416, 36360044076, 36335202649, 36309640529, 36283357072, 36256351592, 36228623363,
  36200171613, 36170995526, 36141094236, 36110466826, 36079112325, 36047029705, 36014217876, 35980675685, 35946401909, 35911395253,
  35875654342, 35839177716, 35801963825, 35764011017, 35725317531, 35685881486, 35645700865, 35604773498, 35563097041, 35520668939,
  35477491316, 35433566339, 35388896056, 35343482353, 35297327164, 35250432384, 35202800592, 35154433006, 35105331453, 35055497722,
  35004933565, 34953640697, 34901620795, 34848875500, 34795406414, 34741215056, 34686302955, 34630671601, 34574322445, 34517256904,
  34459476354, 34400982086, 34341775401, 34281857561, 34221229790, 34159893274, 34097849110, 34035098406, 33971642232, 33907481617,
  33842617551, 33777050985, 33710782829, 33643813954, 33576145136, 33507777165, 33438710790, 33368946718, 33298485615, 33227328105,
  33155475444, 33082929406, 33009690356, 32935758729, 32861134802, 32785818806, 32709811047, 32633111666, 32555720758, 32477639104,
  32398866699, 32319403491, 32239249380, 32158404218, 32076867807, 31994639899, 31911720328, 31828108742, 31743804739, 31658807862,
  31573117740, 31486733806, 31399655438, 31311882102, 31223413059, 31134247956, 31044386082, 30953826513, 30862568263, 30770610283,
  30677951459, 30584590771, 30490526968, 30395758731, 30300284668, 30204103317, 30107213312, 30009613037, 29911300796, 29812274814,
  29712533495, 29612075033, 29510897131, 29408997823, 29306374954, 29203026099, 29098949053, 28994141163, 28888600070, 28782322861,
  28675306808, 28567548982, 28459046318, 28349795650, 28239793652, 28129036826, 28017521555, 27905244070, 27792200441, 27678386587,
  27563798208, 27448431008, 27332280297, 27215341177, 27097608529, 26979076999, 26859740981, 26739594604, 26618631709, 26496845835,
  26374230190, 26250777716, 26126480856, 26001331637, 25875321630, 25748441907, 25620682988, 25492034784, 25362486526, 25232026717,
  25100642939, 24968321786, 24835048706, 24700807804, 24565581593, 24429350632, 24292093077, 24153784018, 24014393757, 23874527847,
  23734194212, 23593379472, 23452064642, 23310257664, 23167955658, 23025249318, 22881964345, 22738181024, 22593896344, 22449107251,
  22303810651, 22158003405, 22011682332, 21864844205, 21717479850, 21569591853, 21421176847, 21272231414, 21122752088, 20972735348,
  20822171433, 20671062914, 20519406111, 20367197298, 20214432667, 20061101896, 19907207544, 19752745647, 19597712149, 19442102942,
  19285913851, 19129140632, 18971778970, 18813817550, 18655258845, 18496098317, 18336331348, 18175953236, 18014959202, 17853432151,
  17691440461, 17528802793, 17365528760, 17201598083, 17037005262, 16871760084, 16705841461, 16539243599, 16372055616, 16204176318,
  16035599525, 15866318961, 15696328189, 15525620653, 15354189675, 15182045553, 15009164125, 14835538269, 14661160669, 14486041879,
  14310156220, 14133495901, 13956071631, 13777856472, 13598899617, 13419154207, 13238591986, 13057203949, 12874980819, 12691913099,
  12508011899, 12323246307, 12137606043, 11951080565, 11763658994, 11575352640, 11386127490, 11195971688, 11004873045, 10812853303,
  10619883311, 10425897687, 10230936979, 10034974715, 9837973780, 9639960034, 9440873316, 9240749050, 9039512840, 8837185888,
  8633739402, 8429152559, 8223409450, 8016485801, 7808356134, 7599001553, 7388398423, 7176522244, 6963349292, 6748847257,
  6533012101, 6315788494, 6097144607, 5877046882, 5655459585, 5432344521, 5207661911, 4981368199, 4753417960, 4523761855,
  4292358437, 4059135844, 3824032276, 3586980705, 3347907610, 3106732301, 2863366352, 2617711202, 2369661291, 2119085524,
  1865842937, 1609771426, 1350681407, 1088350358, 822506619, 552818411, 278865269, 0]

private def c170_out : List Nat :=
[0, 194004510, 387403585, 580197167, 772385199, 963967624, 1154944387, 1345315434, 1535080711, 1724240167,
  1912793750, 2100741410, 2288083098, 2474818766, 2660948367, 2846471856, 3031389188, 3215700319, 3399405207, 3582503810,
  3764996088, 3946882003, 4128161516, 4308834589, 4488901188, 4668361277, 4847214822, 5025461791, 5203102153, 5380135877,
  5556562933, 5732383293, 5907596929, 6082203816, 6256203927, 6429597239, 6602383728, 6774563372, 6946136149, 7117102039,
  7287461023, 7457213082, 7626358198, 7794896354, 7962827535, 8130151726, 8296868912, 8462979081, 8628482220, 8793378317,
  8957667361, 9121349343, 9284424253, 9446892082, 9608752822, 9770006466, 9930653007, 10090692439, 10250124756, 10408949953,
  10567168025, 10724778968, 10881782777, 11038179450, 11193968983, 11349151373, 11503726617, 11657694713, 11811055659, 11963809452,
  12115956090, 12267495571, 12418427892, 12568753051, 12718471046, 12867581875, 13016085534, 13163982021, 13311271332, 13457953463,
  13604028410, 13749496168, 13894356732, 14038610096, 14182256253, 14325295196, 14467726916, 14609551404, 14750768651, 14891378645,
  15031381374, 15170776824, 15309564981, 15447745828, 15585319348, 15722285522, 15858644330, 15994395749, 16129539755, 16264076322,
  16398005422, 16531327024, 16664041097, 16796147606, 16927646514, 17058537781, 17188821366, 17318497223, 17447565304, 17576025558,
  17703877931, 17831122366, 17957758801, 18083787172, 18209207410, 18334019442, 18458223192, 18581818578, 18704805514, 18827183909,
  18948953667, 19070114686, 19190666860, 19310610075, 19429944211, 19548669143, 19666784737, 19784290852, 19901187339, 20017474040,
  20133150788, 20248217426, 20362673806, 20476519791, 20589755257, 20702380089, 20814394180, 20925797432, 21036589754, 21146771065,
  21256341291, 21365300367, 21473648234, 21581384841, 21688510145, 21795024111, 21900926709, 22006217917, 22110897720, 22214966109,
  22318423082, 22421268643, 22523502802, 22625125575, 22726136983, 22826537055, 22926325825, 23025503333, 23124069624, 23222024747,
  23319368758, 23416101716, 23512223686, 23607734737, 23702634942, 23796924378, 23890603126, 23983671273, 24076128907, 24167976122,
  24259213014, 24349839683, 24439856234, 24529262773, 24618059410, 24706246257, 24793823430, 24880791049, 24967149235, 25052898111,
  25138037801, 25222568433, 25306490137, 25389803043, 25472507285, 25554602997, 25636090314, 25716969374, 25797240315, 25876903277,
  25955958399, 26034405823, 26112245690, 26189478142, 26266103322, 26342121372, 26417532434, 26492336651, 26566534165, 26640125118,
  26713109652, 26785487907, 26857260023, 26928426139, 26998986394, 27068940924, 27138289864, 27207033349, 27275171510, 27342704478,
  27409632382, 27475955351, 27541673517, 27606787011, 27671295960, 27735200488, 27798500715, 27861196759, 27923288733, 27984776746,
  28045660908, 28105941323, 28165618091, 28224691307, 28283161061, 28341027439, 28398290522, 28454950385, 28511007097, 28566460724,
  28621311323, 28675558947, 28729203643, 28782245451, 28834684405, 28886520532, 28937753853, 28988384384, 29038412133, 29087837099,
  29136659274, 29184878641, 29232495176, 29279508845, 29325919607, 29371727409, 29416932191, 29461533882, 29505532403, 29548927662,
  29591719558, 29633907980, 29675492805, 29716473899, 29756851116, 29796624297, 29835793271, 29874357854, 29912317849, 29949673045,
  29986423216, 30022568123, 30058107511, 30093041110, 30127368634, 30161089779, 30194204226, 30226711637, 30258611656, 30289903908,
  30320587999, 30350663514, 30380130018, 30408987054, 30437234142, 30464870779, 30491896437, 30518310562, 30544112574, 30569301866,
  30593877800, 30617839709, 30641186894, 30663918622, 30686034125, 30707532599, 30728413199, 30748675040, 30768317192, 30787338677,
  30805738469, 30823515487, 30840668591, 30857196579, 30873098180, 30888372047, 30903016748, 30917030756, 30930412436, 30943160022,
  30955274962, 30966758686, 30977612967, 30987839729, 30997440329, 31006416105, 31014768352, 31022498370, 31029607442, 31036096832,
  31041967785, 31047221502, 31051859192, 31055882043, 31059291227, 31062087896, 31064273157, 31065848071, 31066813736, 31067171283,
  31066921716, 31066065994, 31064605166, 31062540235, 31059872213, 31056602233, 31052731212, 31048260019, 31043189533, 31037520671,
  31031254273, 31024391160, 31016932133, 31008877974, 31000229446, 30990987322, 30981152356, 30970725251, 30959706692, 30948097373,
  30935897969, 30923109199, 30909731697, 30895765982, 30881212618, 30866072147, 30850345643, 30834033147, 30817135172, 30799652211,
  30781584736, 30762933198, 30743698026, 30723879629, 30703478394, 30682494652, 30660928747, 30638781001, 30616051714, 30592741164,
  30568849607, 30544377239, 30519324271, 30493690891, 30467477263, 30440683529, 30413309768, 30385356075, 30356822520, 30327709149,
  30298015984, 30267743021, 30236890233, 30205457566, 30173444900, 30140852132, 30107679130, 30073925738, 30039591772, 30004677022,
  29969181765, 29933106680, 29896451376, 29859215519, 29821398658, 29783000313, 29744020064, 29704457370, 29664311658, 29623582883,
  29582270405, 29540373552, 29497891618, 29454823863, 29411169514, 29366927763, 29322097866, 29276678943, 29230670076, 29184070309,
  29136878755, 29089094380, 29040716111, 28991742943, 28942173720, 28892007581, 28841243395, 28789879871, 28737915672, 28685349416,
  28632179671, 28578405080, 28524024112, 28469035185, 28413436663, 28357226855, 28300404149, 28242966740, 28184912764, 28126240297,
  28066947554, 28007032589, 27946493082, 27885326966, 27823532029, 27761105855, 27698046193, 27634350452, 27570016265, 27505040840,
  27439421526, 27373155519, 27306239907, 27238671704, 27170447797, 27101564941, 27032019799, 26961808915, 26890928708, 26819375479,
  26747145360, 26674234482, 26600638672, 26526353595, 26451374744, 26375697427, 26299316755, 26222227632, 26144424737, 26065902512,
  25986655140, 25906676595, 25825960461, 25744499997, 25662288106, 25579317299, 25495579654, 25411066775, 25325769733, 25239679029,
  25152784446, 25065074993, 24976538787, 24887162893, 24796933135, 24705833809, 24613847332, 24520953708, 24427128873, 24332916237,
  24238314060, 24143382181, 24048147846, 23952516634, 23856486742, 23760052081, 23663215076, 23565973868, 23468326577, 23370271302,
  23271801736, 23172920330, 23073625123, 22973914134, 22873785361, 22773232258, 22672248196, 22570840217, 22469015448, 22366753278,
  22264046848, 22160912705, 22057343958, 21953343146, 21848931959, 21744074621, 21638763987, 21533002550, 21426797737, 21320137343,
  21213018939, 21105440055, 20997398214, 20888890896, 20779920656, 20670484945, 20560576009, 20450191192, 20339333081, 20227998989,
  20116196835, 20003913238, 19891129210, 19777852691, 19664080796, 19549904219, 19435148656, 19319894390, 19204138407, 19087877650,
  18971109021, 18853829380, 18736035541, 18617724274, 18498886402, 18379524508, 18259635221, 18139215120, 18018260735, 17896768542,
  17774728776, 17652144005, 17529010544, 17405324664, 17281082552, 17156273883, 17030901212, 16904960570, 16778447898, 16651359083,
  16523689945, 16395436236, 16266593636, 16137150826, 16007110274, 15876467437, 15745217691, 15613356331, 15480878570, 15347867310,
  15214390922, 15080268063, 14945508339, 14810091466, 14674011937, 14537279533, 14399873160, 14261787018, 14123110217, 13983741557,
  13843674852, 13702903817, 13561422008, 13419222862, 13276299694, 13132662793, 12988287989, 12843168152, 12697295957, 12550681950,
  12403300441, 12255143631, 12106222219, 11956509257, 11806053927, 11654809360, 11502747289, 11349858698, 11196134297, 11041564577,
  10886160636, 10729891550, 10572747024, 10414716503, 10255789093, 10095976090, 9935243464, 9773579343, 9610971522, 9447441725,
  9282960783, 9117463295, 8950989789, 8783513771, 8614998106, 8445468629, 8274865157, 8103223089, 7930468003, 7756621073,
  7581653478, 7405544365, 7228277792, 7049829451, 6870173828, 6689291989, 6507160258, 6323754092, 6139049720, 5953014783,
  5765645191, 5576885556, 5386703988, 5195066863, 5001938375, 4807280252, 4611052629, 4413211858, 4213712411, 4012504836,
  3809547561, 3604768582, 3398105943, 3189492436, 2978854335, 2766110714, 2551172872, 2333941923, 2114311915, 1892151276,
  1667318445, 1439650551, 1208956986, 975013796, 737547172, 496221755, 250609916, 0]

private def c171_out : List Nat :=
[0, 191608284, 382618420, 573030381, 762844141, 952059674, 1140676954, 1328695958, 1516116662, 1702939044,
  1889163081, 2074788753, 2259816040, 2444244923, 2628075383, 2811307403, 2993940966, 3175976056, 3357412658, 3538250758,
  3718490342, 3898131398, 4077173915, 4255617881, 4433463286, 4610710122, 4787358380, 4963408052, 5138859131, 5313711612,
  5487965489, 5661620758, 5834677415, 6007135457, 6178994882, 6350255688, 6520917875, 6690981442, 6860446390, 7029312720,
  7197580434, 7365249535, 7532320026, 7698791910, 7864665192, 8029939878, 8194615972, 8358693481, 8522172412, 8685052771,
  8847334566, 9009017806, 9170102498, 9330588651, 9490476275, 9649765379, 9808455972, 9966548065, 10124041667, 10280936789,
  10437233441, 10592931634, 10748031379, 10902532685, 11056435564, 11209740026, 11362446081, 11514553740, 11666063013, 11816973910,
  11967286440, 12117000612, 12266116435, 12414633918, 12562553069, 12709873895, 12856596402, 13002720597, 13148246486, 13293174073,
  13437503362, 13581234356, 13724367057, 13866901466, 14008837583, 14150175407, 14290914935, 14431056164, 14570599089, 14709543703,
  14847889998, 14985637964, 15122787590, 15259338863, 15395291768, 15530646288, 15665402405, 15799560097, 15933119340, 16066080109,
  16198442376, 16330206110, 16461371278, 16591937843, 16721905767, 16851275007, 16980045518, 17108217251, 17235790153, 17362764169,
  17489139240, 17614915301, 17740092285, 17864670120, 17988648729, 18112028030, 18234807937, 18356988358, 18478569196, 18599550348,
  18719931705, 18839713152, 18958894566, 19077475818, 19195456771, 19312837280, 19429617191, 19545796340, 19661374574, 19776351748,
  19890727726, 20004502382, 20117675603, 20230247284, 20342217328, 20453585646, 20564352157, 20674516787, 20784079470, 20893040148,
  21001398769, 21109155289, 21216309670, 21322861882, 21428811901, 21534159709, 21638905295, 21743048653, 21846589784, 21949528696,
  22051865400, 22153599914, 22254732262, 22355262472, 22455190580, 22554516626, 22653240654, 22751362714, 22848882860, 22945801151,
  23042117649, 23137832422, 23232945540, 23327457078, 23421367115, 23514675733, 23607383017, 23699489057, 23790993945, 23881897777,
  23972200652, 24061902671, 24151003939, 24239504563, 24327404651, 24414704318, 24501403678, 24587502847, 24673001943, 24757901086,
  24842200397, 24925900000, 25009000019, 25091500581, 25173401813, 25254703843, 25335406800, 25415510814, 25495016016, 25573922537,
  25652230509, 25729940063, 25807051332, 25883564447, 25959479540, 26034796743, 26109516187, 26183638002, 26257162318, 26330089264,
  26402418969, 26474151559, 26545287161, 26615825898, 26685767894, 26755113270, 26823862145, 26892014637, 26959570862, 27026530935,
  27092894976, 27158663102, 27223835426, 27288412058, 27352393105, 27415778670, 27478568852, 27540763747, 27602363449, 27663368049,
  27723777632, 27783592279, 27842812065, 27901437061, 27959467333, 28016902942, 28073743942, 28129990383, 28185642308, 28240699755,
  28295162756, 28349031335, 28402305511, 28454985296, 28507070697, 28558561713, 28609458337, 28659760553, 28709468337, 28758581658,
  28807100475, 28855024740, 28902354395, 28949089374, 28995229600, 29040774987, 29085725440, 29130080852, 29173841107, 29217006079,
  29259575630, 29301549610, 29342927858, 29383710200, 29423896450, 29463486409, 29502479865, 29540876592, 29578676351, 29615878886,
  29652483929, 29688491194, 29723900381, 29758711173, 29792923236, 29826536218, 29859549749, 29891963440, 29923776883, 29954989650,
  29985601293, 30015611341, 30045019302, 30073824660, 30102026874, 30129625378, 30156619580, 30183008860, 30208792569, 30233970029,
  30258540529, 30282503326, 30305857642, 30328602662, 30350737531, 30372261355, 30393173194, 30413472063, 30433156928, 30452226699,
  30470680231, 30488516314, 30505733672, 30522330953, 30538306721, 30553659447, 30568387494, 30582489095, 30595965655, 30608818561,
  30621049183, 30632659231, 30643650566, 30654024485, 30663782268, 30672925150, 30681454375, 30689371167, 30696676733, 30703372262,
  30709458898, 30714937794, 30719810084, 30724076883, 30727739290, 30730798357, 30733255093, 30735110541, 30736365780, 30737021761,
  30737079392, 30736539670, 30735403547, 30733671984, 30731346063, 30728426651, 30724914568, 30720810643, 30716115745, 30710830666,
  30704956178, 30698493035, 30691441973, 30683803707, 30675578964, 30666768452, 30657372829, 30647392734, 30636828817, 30625681709,
  30613952082, 30601640528, 30588747524, 30575273590, 30561219226, 30546585460, 30531372294, 30515580200, 30499209630, 30482261015,
  30464734765, 30446631270, 30427950898, 30408693997, 30388860859, 30368451789, 30347467072, 30325906969, 30303771721, 30281061546,
  30257776604, 30233917069, 30209483093, 30184474804, 30158892308, 30132735650, 30106004889, 30078700062, 30050821180, 30022368230,
  29993341177, 29963739959, 29933564490, 29902814618, 29871490206, 29839591093, 29807117090, 29774067982, 29740443528, 29706243972,
  29671469958, 29636121065, 29600196929, 29563697073, 29526620987, 29488968224, 29450738214, 29411930358, 29372544581, 29332580216,
  29292036566, 29250912898, 29209208449, 29166922419, 29124053976, 29080602351, 29036566640, 28991945902, 28946739158, 28900945497,
  28854563863, 28807593160, 28760032362, 28711880291, 28663136063, 28613798526, 28563866369, 28513338235, 28462212722, 28410488380,
  28358163832, 28305237529, 28251707871, 28197573205, 28142831824, 28087482097, 28031522203, 27974950264, 27917764340, 27859962630,
  27801543172, 27742503635, 27682841937, 27622555854, 27561642957, 27500100983, 27437927331, 27375119620, 27311675050, 27247590960,
  27182864536, 27117492860, 27051472935, 26984801642, 26917475730, 26849491856, 26780846559, 26711536253, 26641557236, 26570905637,
  26499577585, 26427568906, 26354875266, 26281492158, 26207414892, 26132638583, 26057158140, 25980968248, 25904063355, 25826437654,
  25748085127, 25668999372, 25589173661, 25508600913, 25427273657, 25345183992, 25262323545, 25178683414, 25094254128, 25009025503,
  24922986587, 24836125540, 24748429475, 24659884271, 24570474290, 24480182022, 24388987560, 24296866952, 24204360275, 24111465797,
  24018181778, 23924568057, 23830651880, 23736338825, 23641627090, 23546510587, 23450991740, 23355068690, 23258739556, 23162002439,
  23064851030, 22967287781, 22869310732, 22770917900, 22672107284, 22572872339, 22473206434, 22373116613, 22272610002, 22171665989,
  22070277717, 21968461732, 21866211143, 21763528488, 21660435458, 21556896277, 21452903801, 21348460522, 21243573867, 21138231631,
  21032431384, 20926170658, 20819446975, 20712257815, 20604605732, 20496488178, 20387897399, 20278830739, 20169290786, 20059274851,
  19948790855, 19837825415, 19726359545, 19614401183, 19501947446, 19389089026, 19275651620, 19161715512, 19047277686, 18932335086,
  18816884615, 18700923131, 18584447449, 18467454340, 18349934625, 18231890889, 18113319759, 17994217816, 17874581588, 17754407552,
  17633685943, 17512419329, 17390604025, 17268236302, 17145312348, 17021821836, 16897767322, 16773144838, 16647950323, 16522179665,
  16395828684, 16268893133, 16141368691, 16013244038, 15884521644, 15755196964, 15625265376, 15494722174, 15363562571, 15231869468,
  15099711238, 14966906536, 14833464970, 14699366254, 14564604882, 14429190635, 14293102419, 14156334434, 14018975790, 13880925288,
  13742176740, 13602723863, 13462560212, 13321679224, 13180074213, 13037755470, 12894698823, 12750897143, 12606343105, 12461047255,
  12314983904, 12168145252, 12020541997, 11872147192, 11723010020, 11573083610, 11422339697, 11270769263, 11118363019, 10965111457,
  10811025674, 10656074745, 10500248376, 10343536013, 10185926760, 10027431914, 9868017445, 9707671481, 9546381817, 9384170177,
  9221007392, 9056828061, 8891672712, 8725514852, 8558317344, 8390106025, 8220820710, 8050496799, 7879059871, 7706531098,
  7532881661, 7358090705, 7182142289, 7005012105, 6826674640, 6647110958, 6466297384, 6284209375, 6100823161, 5916106381,
  5730054946, 5542613468, 5353750057, 5163431089, 4971620758, 4778280792, 4583371326, 4386848712, 4188667422, 3988778004,
  3787138886, 3583678065, 3378333583, 3171038234, 2961718290, 2750292827, 2536673143, 2320760351, 2102448500, 1881606019,
  1658091345, 1431741608, 1202366200, 969741167, 733592701, 493585441, 249291759, 0]

private def c172_m0 : List Nat :=
[0, 189540896, 378489638, 566846226, 754610658, 941782934, 1128363055, 1314351022, 1499746837, 1684550502,
  1868762021, 2052381398, 2235408637, 2417843743, 2599686723, 2780937583, 2961596331, 3141662975, 3321137524, 3500019987,
  3678310374, 3856008696, 4033114964, 4209629191, 4385551389, 4560881571, 4735619752, 4909765946, 5083320169, 5256282436,
  5428652763, 5600431168, 5771617668, 5942212281, 6112215025, 6281625920, 6450444985, 6618672241, 6786307708, 6953351407,
  7119803360, 7285663588, 7450932114, 7615608961, 7779694152, 7943187710, 8106089660, 8268400025, 8430118830, 8591246099,
  8751781857, 8911726130, 9071078942, 9229840319, 9388010285, 9545588867, 9702576089, 9858971977, 10014776556, 10169989852,
  10324611889, 10478642692, 10632082286, 10784930695, 10937187943, 11088854054, 11239929051, 11390412957, 11540305795, 11689607586,
  11838318352, 11986438113, 12133966889, 12280904699, 12427251562, 12573007496, 12718172517, 12862746640, 13006729881, 13150122253,
  13292923768, 13435134438, 13576754272, 13717783279, 13858221466, 13998068839, 14137325402, 14275991157, 14414066105, 14551550244,
  14688443572, 14824746083, 14960457771, 15095578626, 15230108636, 15364047788, 15497396065, 15630153448, 15762319916, 15893895444,
  16024880004, 16155273567, 16285076098, 16414287561, 16542907916, 16670937118, 16798375120, 16925221871, 17051477315, 17177141392,
  17302214037, 17426695182, 17550584753, 17673882672, 17796588854, 17918703209, 18040225642, 18161156052, 18281494330, 18401240362,
  18520394025, 18638955189, 18756923717, 18874299462, 18991082268, 19107271988, 19222868484, 19337871626, 19452281292, 19566097371,
  19679319763, 19791948375, 19903983124, 20015423932, 20126270729, 20236523452, 20346182046, 20455246463, 20563716661, 20671592604,
  20778874263, 20885561616, 20991654647, 21097153346, 21202057708, 21306367735, 21410083433, 21513204815, 21615731898, 21717664705,
  21819003264, 21919747608, 22019897776, 22119453812, 22218415763, 22316783681, 22414557622, 22511737647, 22608323821, 22704316212,
  22799714891, 22894519934, 22988731420, 23082349430, 23175374051, 23267805370, 23359643479, 23450888472, 23541540447, 23631599504,
  23721065745, 23809939274, 23898220197, 23985908626, 24073004671, 24159508445, 24245420062, 24330739638, 24415467291, 24499603139,
  24583147302, 24666099901, 24748461058, 24830230896, 24911409539, 24991997110, 25071993735, 25151399538, 25230214644, 25308439178,
  25386073265, 25463117030, 25539570598, 25615434092, 25690707636, 25765391353, 25839485364, 25912989790, 25985904752, 26058230367,
  26129966753, 26201114026, 26271672299, 26341641684, 26411022292, 26479814231, 26548017607, 26615632526, 26682659098, 26749097429,
  26814947622, 26880209778, 26944883992, 27008970358, 27072468964, 27135379895, 27197703235, 27259439063, 27320587453, 27381148476,
  27441122196, 27500508672, 27559307959, 27617520106, 27675145157, 27732183150, 27788634116, 27844498082, 27899775067, 27954465085,
  28008568143, 28062084241, 28115013374, 28167355529, 28219110687, 28270278821, 28320859895, 28370853865, 28420260680, 28469080279,
  28517312592, 28564957540, 28612015035, 28658484980, 28704367267, 28749661778, 28794368384, 28838486948, 28882017320, 28924959338,
  28967312829, 29009077608, 29050253477, 29090840226, 29130837630, 29170245453, 29209063443, 29247291335, 29284928847, 29321975684,
  29358431534, 29394296069, 29429568944, 29464249797, 29498338247, 29531833895, 29564736322, 29597045090, 29628759740, 29659879793,
  29690404746, 29720334073, 29749667224, 29778403625, 29806542674, 29834083742, 29861026172, 29887369278, 29913112341, 29938254610,
  29962795300, 29986733588, 30010068614, 30032799476, 30054925230, 30076444884, 30097357399, 30117661682, 30137356582, 30156440888,
  30174913320, 30192772525, 30210017065, 30226645412, 30242655929, 30258046852, 30272819548, 30286975367, 30300515640, 30313441682,
  30325755147, 30337457838, 30348550999, 30359035855, 30368913590, 30378185394, 30386852440, 30394915884, 30402376862, 30409236469,
  30415495806, 30421155958, 30426217991, 30430682953, 30434551849, 30437825639, 30440505318, 30442591917, 30444086340, 30444989448,
  30445302193, 30445025479, 30444160222, 30442707458, 30440668008, 30438042648, 30434832164, 30431037379, 30426659042, 30421697883,
  30416154613, 30410029925, 30403324493, 30396039002, 30388174119, 30379730460, 30370708624, 30361109220, 30350932840, 30340180116,
  30328851600, 30316947730, 30304468988, 30291415836, 30277789261, 30263589231, 30248816180, 30233470523, 30217552654, 30201062948,
  30184001757, 30166369415, 30148166235, 30129392473, 30110048400, 30090134266, 30069650299, 30048596705, 30026973670, 30004781320,
  29982019797, 29958689221, 29934789687, 29910321270, 29885283983, 29859677855, 29833502891, 29806759072, 29779446356, 29751564676,
  29723113941, 29694094037, 29664504782, 29634346012, 29603617536, 29572319138, 29540450576, 29508011580, 29475002366, 29441423544,
  29407274668, 29372555349, 29337265083, 29301403337, 29264969637, 29227963391, 29190383975, 29152231287, 29113504638, 29074203306,
  29034326538, 28993873547, 28952843512, 28911235579, 28869048959, 28826282725, 28782935916, 28739007533, 28694496644, 28649402174,
  28603723008, 28557458101, 28510606255, 28463166567, 28415137867, 28366518825, 28317308069, 28267504179, 28217105689, 28166111206,
  28114519166, 28062327952, 28009535897, 27956141280, 27902142456, 27847537590, 27792324790, 27736502105, 27680067719, 27623019660,
  27565355585, 27507073400, 27448170871, 27388645561, 27328495195, 27267717164, 27206309079, 27144268131, 27081591652, 27018276822,
  26954320715, 26889720330, 26824472542, 26758574096, 26692021646, 26624811727, 26556940753, 26488405018, 26419200652, 26349323783,
  26278770239, 26207535687, 26135615624, 26063005365, 25989700029, 25915694533, 25840983568, 25765561592, 25689422809, 25612561213,
  25534970415, 25456643703, 25377574014, 25297753896, 25217175471, 25135830390, 25053709779, 24970804198, 24887103499, 24802596768,
  24717272209, 24631116985, 24544117032, 24456256777, 24367518787, 24277883243, 24187326306, 24096385004, 24005057632, 23913342459,
  23821237745, 23728803329, 23636066457, 23542932708, 23449400279, 23355463081, 23261123539, 23166379794, 23071229966, 22975672154,
  22879700051, 22783316108, 22686518364, 22589304838, 22491673528, 22393617888, 22295131289, 22196220773, 22096893467, 21997128760,
  21896919793, 21796283113, 21695211829, 21593708480, 21491794756, 21389434880, 21286621709, 21183357735, 21079650385, 20975487454,
  20870866513, 20765785092, 20660240714, 20554230859, 20447758082, 20340819834, 20233408361, 20125521007, 20017160359, 19908323730,
  19799019039, 19689232905, 19578946340, 19468167284, 19356892852, 19245213738, 19132955638, 19020198835, 18906940315, 18793177021,
  18678905855, 18564123677, 18448827301, 18333013497, 18216673088, 18099808657, 17982416833, 17864494195, 17746037273, 17627042543,
  17507500240, 17387412932, 17266776934, 17145588517, 17023843868, 16901532662, 16778657454, 16655214275, 16531199066, 16406607714,
  16281436039, 16155679793, 16029334656, 15902389309, 15774846220, 15646700846, 15517948563, 15388584666, 15258604368, 15128090571,
  14997111646, 14865486250, 14733223989, 14600304579, 14466722513, 14332487572, 14197578662, 14061989983, 13925810645, 13788939448,
  13651370206, 13513096634, 13374112288, 13234410605, 13093984900, 12952845462, 12810968121, 12668345747, 12524971015, 12380854470,
  12235970424, 12090311077, 11943887128, 11796671629, 11648713762, 11499966658, 11350402050, 11200010922, 11048783984, 10896711727,
  10743805249, 10590033626, 10435386563, 10279853505, 10123423558, 9966108018, 9807872855, 9648706197, 9488595839, 9327563504,
  9165580025, 9002580000, 8838603957, 8673625402, 8507607199, 8340575185, 8172469176, 8003324571, 7833066948, 7661717481,
  7489247349, 7315635699, 7140866589, 6964915711, 6787757551, 6609373175, 6429738907, 6248830204, 6066623295, 5883085821,
  5698213692, 5511951520, 5324267415, 5135127753, 4944496728, 4752336068, 4558605908, 4363262600, 4166260615, 3967550503,
  3767090691, 3564809175, 3360643999, 3154527955, 2946387317, 2736141159, 2523700780, 2308967294, 2091834749, 1872171573,
  1649836205, 1424665774, 1196469672, 965023945, 730054784, 491226830, 248112453, 0]

private def c172_out : List Nat :=
[0, 189531761, 378471396, 566818903, 754574281, 941737530, 1128308651, 1314287646, 1499674516, 1684469264,
  1868671894, 2052282409, 2235300815, 2417727117, 2599561321, 2780803434, 2961453463, 3141511417, 3320977305, 3499851136,
  3678132920, 3855822669, 4032920394, 4209426107, 4385339821, 4560661549, 4735391306, 4909529107, 5083074966, 5256028900,
  5428390925, 5600161058, 5771339317, 5941925721, 6111920287, 6281323035, 6450133985, 6618353157, 6785980571, 6953016249,
  7119460213, 7285312484, 7450573086, 7615242041, 7779319372, 7942805103, 8105699257, 8268001859, 8429712934, 8590832506,
  8751360600, 8911297242, 9070642456, 9229396268, 9387558703, 9545129787, 9702109545, 9858498003, 10014295185, 10169501118,
  10324115826, 10478139334, 10631571667, 10784412849, 10936662905, 11088321858, 11239389732, 11389866549, 11539752332, 11689047103,
  11837750884, 11985863695, 12133385556, 12280316487, 12426656506, 12572405630, 12717563877, 12862131262, 13006107799, 13149493503,
  13292288386, 13434492459, 13576105732, 13717128214, 13857559912, 13997400832, 14136650977, 14275310351, 14413378954, 14550856784,
  14687743839, 14824040114, 14959745602, 15094860293, 15229384176, 15363317237, 15496659460, 15629410826, 15761571313, 15893140897,
  16024119550, 16154507242, 16284303940, 16413509607, 16542124202, 16670147682, 16797579999, 16924421102, 17050670935, 17176329438,
  17301396547, 17425872193, 17549756302, 17673048796, 17795749591, 17917858597, 18039375718, 18160300853, 18280633894, 18400374726,
  18519523227, 18638079267, 18756042709, 18873413406, 18990191201, 19106375948, 19221967509, 19336965753, 19451370559, 19565181816,
  19678399424, 19791023290, 19903053331, 20014489469, 20125331634, 20235579763, 20345233801, 20454293700, 20562759417, 20670630918,
  20777908173, 20884591161, 20990679864, 21096174273, 21201074383, 21305380196, 21409091718, 21512208962, 21614731946, 21716660692,
  21817995228, 21918735587, 22018881808, 22118433934, 22217392013, 22315756097, 22413526243, 22510702511, 22607284965, 22703273674,
  22798668709, 22893470146, 22987678063, 23081292543, 23174313671, 23266741535, 23358576227, 23449817841, 23540466474, 23630522227,
  23719985201, 23808855501, 23897133233, 23984818508, 24071911437, 24158412132, 24244320708, 24329637280, 24414361966, 24498494885,
  24582036156, 24664985901, 24747344241, 24829111299, 24910287199, 24990872064, 25070866020, 25150269191, 25229081702, 25307303678,
  25384935244, 25461976525, 25538427645, 25614288729, 25689559899, 25764241278, 25838332988, 25911835150, 25984747884, 26057071308,
  26128805539, 26199950693, 26270506884, 26340474224, 26409852822, 26478642787, 26546844225, 26614457242, 26681481948, 26747918449,
  26813766849, 26879027247, 26943699739, 27007784418, 27071281373, 27134190689, 27196512449, 27258246733, 27319393614, 27379953163,
  27439925444, 27499310517, 27558108436, 27616319250, 27673943003, 27730979732, 27787429470, 27843292242, 27898568068, 27953256962,
  28007358930, 28060873973, 28113802085, 28166143254, 28217897460, 28269064676, 28319644867, 28369637988, 28419043987, 28467862804,
  28516094369, 28563738604, 28610795419, 28657264718, 28703146392, 28748440324, 28793146385, 28837264436, 28880794329, 28923735901,
  28966088979, 29007853378, 29049028900, 29089615335, 29129612459, 29169020034, 29207837809, 29246065518, 29283702881, 29320749601,
  29357205366, 29393069849, 29428342704, 29463023569, 29497112063, 29530607787, 29563510322, 29595819230, 29627534052, 29658654308,
  29689179496, 29719109090, 29748442540, 29777179270, 29805318680, 29832860140, 29859802994, 29886146554, 29911890102, 29937032887,
  29961574124, 29985512990, 30008848624, 30031580125, 30053706548, 30075226903, 30096140149, 30116445193, 30136140885, 30155226012,
  30173699296, 30191559382, 30208804834, 30225434122, 30241445610, 30256837533, 30271611259, 30285768137, 30299309499, 30312236659,
  30324551270, 30336255136, 30347349500, 30357835588, 30367714583, 30376987675, 30385656037, 30393720824, 30401183173, 30408044178,
  30414304941, 30419966545, 30425030057, 30429496525, 30433366953, 30436642301, 30439323565, 30441411775, 30442907835, 30443812606,
  30444127039, 30443852039, 30442988521, 30441537521, 30439499861, 30436876316, 30433667671, 30429874750, 30425498302, 30420539056,
  30414997723, 30408874996, 30402171549, 30394888067, 30387025216, 30378583613, 30369563856, 30359966554, 30349792299, 30339041723,
  30327715378, 30315813702, 30303337176, 30290286263, 30276661949, 30262464202, 30247693456, 30232350126, 30216434606, 30199947270,
  30182888471, 30165258543, 30147057797, 30128286491, 30108944895, 30089033258, 30068551809, 30047500754, 30025880278, 30003690508,
  29980931586, 29957603630, 29933706737, 29909240981, 29884206375, 29858602947, 29832430702, 29805689622, 29778379664, 29750500762,
  29722052824, 29693035736, 29663449316, 29633293400, 29602567797, 29571272290, 29539406637, 29506970569, 29473964301, 29440388443,
  29406242549, 29371526230, 29336238982, 29300380271, 29263949625, 29226946450, 29189370122, 29151220540, 29112497014, 29073198823,
  29033325212, 28992875395, 28951848552, 28910243827, 28868060431, 28825297438, 28781953886, 28738028777, 28693521178, 28648430014,
  28602754171, 28556492602, 28509644111, 28462207793, 28414182478, 28365566838, 28316359499, 28266559041, 28216163999, 28165172979,
  28113584417, 28061396696, 28008608150, 27955217056, 27901221769, 27846620456, 27791411224, 27735592120, 27679161331, 27622116882,
  27564456431, 27506177886, 27447279011, 27387757368, 27327610684, 27266836348, 27205431972, 27143394747, 27080722005, 27017410925,
  26953458581, 26888861973, 26823617975, 26757723333, 26691174700, 26623968611, 26556101479, 26487569600, 26418369103, 26348496116,
  26277946466, 26206715821, 26134799678, 26062193351, 25988891960, 25914890420, 25840183424, 25764765430, 25688630640, 25611773049,
  25534186268, 25455863586, 25376797938, 25296981873, 25216407512, 25135066508, 25052949985, 24970048504, 24886351916, 24801849308,
  24716528883, 24630377804, 24543382008, 24455525921, 24366792109, 24277160755, 24186608018, 24095670916, 24004347745, 23912636773,
  23820536260, 23728106045, 23635373374, 23542243825, 23448715596, 23354782599, 23260447258, 23165707714, 23070562086, 22975008475,
  22879040572, 22782660829, 22685867286, 22588657960, 22491030850, 22392979411, 22294497013, 22195590698, 22096267593, 21996507087,
  21896302321, 21795669842, 21694602759, 21593103610, 21491194086, 21388838411, 21286029441, 21182769668, 21079066519, 20974907789,
  20870291048, 20765213828, 20659673651, 20553667997, 20447199420, 20340265372, 20232858099, 20124974945, 20016618498, 19907786069,
  19798485579, 19688703645, 19578421281, 19467646425, 19356376194, 19244701280, 19132447380, 19019694778, 18906440458, 18792681365,
  18678414400, 18563636422, 18448344246, 18332534643, 18216198434, 18099338204, 17981950581, 17864032144, 17745579422, 17626588893,
  17507050790, 17386967682, 17266335884, 17145151667, 17023411219, 16901104213, 16778233205, 16654794227, 16530783218, 16406196066,
  16281028592, 16155276547, 16028935611, 15901994464, 15774455576, 15646314403, 15517566321, 15388206625, 15258230528, 15127720931,
  14996746207, 14865125011, 14732866951, 14599951741, 14466373875, 14332143134, 14197238424, 14061653945, 13925478807, 13788611811,
  13651046769, 13512777398, 13373797253, 13234099771, 13093678266, 12952543029, 12810669889, 12668051715, 12524681183, 12380568839,
  12235688994, 12090033848, 11943614099, 11796402800, 11648449134, 11499706230, 11350145823, 11199758895, 11048536157, 10896468101,
  10743565824, 10589798402, 10435155540, 10279626683, 10123200936, 9965889596, 9807658633, 9648496175, 9488390017, 9327361883,
  9165382604, 9002386779, 8838414936, 8673440582, 8507426580, 8340398767, 8172296958, 8003156553, 7832903131, 7661557864,
  7489091933, 7315484483, 7140719573, 6964772895, 6787618936, 6609238760, 6429608692, 6248704189, 6066501481, 5882968207,
  5698100278, 5511842306, 5324162402, 5135026940, 4944400116, 4752243656, 4558517696, 4363178588, 4166180804, 3967474893,
  3767019282, 3564741967, 3360580992, 3154469149, 2946332712, 2736090755, 2523654577, 2308925291, 2091796946, 1872137971,
  1649806803, 1424640572, 1196448670, 965007143, 730042183, 491218429, 248108253, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 637 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 507 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 104810952 105623440 1000000 tailC_130_1024 507 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 358749397401 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    358749397401 * 812488 ^ 120 ≤ 6 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 6 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 637, (runPrimalTours 637 130 1024 120 (gsInitList180 637)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 637) (b := 130) (epsP := 1024) (s_sub_b := 507) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 104810952) (bp := 105623440) (p := 812488) (q := 1000000)
    (D := 1000000000) (A := 358749397401) (B := 6) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 637 170 44000 8 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 467) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 637 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 466) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 637 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 465) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 637 172 44000 3 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 465) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 637 172 44000 17 c171_out = c172_out := by
  have ha0 : runPrimalTours 637 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 637 172 44000 17 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 637 172 44000 t c171_out) (show (17 : Nat) = 14 + 3 from rfl)).trans
      ((runPrimalTours_add 637 172 44000 14 3 c171_out).trans
        ((congrArg (runPrimalTours 637 172 44000 3) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 637 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 637 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 189528736 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 637 W14_D_FIN W14_EPS_172 (runCone 637 w14OuterCone c172_out) = 189528736 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 189528736 D24 (2838360 * 2838360) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 637 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 637 637 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 637 637 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 637, (gsSchedUQ24_180 637 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 637 w14OuterStages = (runPrimalTours 637 172 W14_EPS_172 17 (runPrimalTours 637 171 W14_EPS_172 3 (runPrimalTours 637 170 W14_EPS_172 8 (runPrimalTours 637 130 W14_EPS_PRE 120 (gsInitList180 637))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 637 w14OuterStages = (runPrimalTours 637 172 44000 17 (runPrimalTours 637 171 44000 3 (runPrimalTours 637 170 44000 8 (runPrimalTours 637 130 1024 120 (gsInitList180 637))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 637, (runPrimalTours 637 170 44000 8 (runPrimalTours 637 130 1024 120 (gsInitList180 637))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 8 h_stage0_le r hr
  have h2 : ∀ r ≤ 637, (runPrimalTours 637 171 44000 3 (runPrimalTours 637 170 44000 8 (runPrimalTours 637 130 1024 120 (gsInitList180 637)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 17 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 637 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 637) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 637) (le_refl 637)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 637) (le_refl 637)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 189528736 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 637 W14_D_FIN W14_EPS_172
            (runCone 637 w14OuterCone (gsSchedUQ24_180 637 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 637 W14_D_FIN W14_EPS_172 (runCone 637 w14OuterCone c172_out) := hmono_n
      _ = 189528736 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((189528736 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2838360 * 2838360 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
