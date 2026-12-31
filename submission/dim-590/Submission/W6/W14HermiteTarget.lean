import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 590` Hermite Multiplier (`gamma = 1880828 / 10000 = 188.082800`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 169x1 -> 170x7 -> 171x2 -> 172x20` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `175720584` (`gamma_exact = 188.082650 <= 188.082800`).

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
def W14_GAMMA_NUM : Nat := 1880828
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 169 1 W14_EPS_172
  , .primal 170 7 W14_EPS_172
  , .primal 171 2 W14_EPS_172
  , .primal 172 20 W14_EPS_172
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
[0, 1487748032, 2970444288, 4448088768, 5920681472, 7388222400, 8850711552, 10308148928, 11760534528, 13207868352,
  14650150400, 16087380672, 17519559168, 18946685888, 20368760832, 21785784000, 23197755392, 24604675008, 26006542848, 27403358912,
  28795123200, 30181835712, 31563496448, 32940105408, 34311662592, 35678168000, 37039621632, 38396023488, 39747373568, 41093671872,
  42434918400, 43771113152, 45102256128, 46428347328, 47749386752, 49065374400, 50376310272, 51682194368, 52983026688, 54278807232,
  55569536000, 56855212992, 58135838208, 59411411648, 60681933312, 61947403200, 63207821312, 64463187648, 65713502208, 66958764992,
  68198976000, 69434135232, 70664242688, 71889298368, 73109302272, 74324254400, 75534154752, 76739003328, 77938800128, 79133545152,
  80323238400, 81507879872, 82687469568, 83862007488, 85031493632, 86195928000, 87355310592, 88509641408, 89658920448, 90803147712,
  91942323200, 93076446912, 94205518848, 95329539008, 96448507392, 97562424000, 98671288832, 99775101888, 100873863168, 101967572672,
  103056230400, 104139836352, 105218390528, 106291892928, 107360343552, 108423742400, 109482089472, 110535384768, 111583628288, 112626820032,
  113664960000, 114698048192, 115726084608, 116749069248, 117767002112, 118779883200, 119787712512, 120790490048, 121788215808, 122780889792,
  123768512000, 124751082432, 125728601088, 126701067968, 127668483072, 128630846400, 129588157952, 130540417728, 131487625728, 132429781952,
  133366886400, 134298939072, 135225939968, 136147889088, 137064786432, 137976632000, 138883425792, 139785167808, 140681858048, 141573496512,
  142460083200, 143341618112, 144218101248, 145089532608, 145955912192, 146817240000, 147673516032, 148524740288, 149370912768, 150212033472,
  151048102400, 151879119552, 152705084928, 153525998528, 154341860352, 155152670400, 155958428672, 156759135168, 157554789888, 158345392832,
  159130944000, 159911443392, 160686891008, 161457286848, 162222630912, 162982923200, 163738163712, 164488352448, 165233489408, 165973574592,
  166708608000, 167438589632, 168163519488, 168883397568, 169598223872, 170307998400, 171012721152, 171712392128, 172407011328, 173096578752,
  173781094400, 174460558272, 175134970368, 175804330688, 176468639232, 177127896000, 177782100992, 178431254208, 179075355648, 179714405312,
  180348403200, 180977349312, 181601243648, 182220086208, 182833876992, 183442616000, 184046303232, 184644938688, 185238522368, 185827054272,
  186410534400, 186988962752, 187562339328, 188130664128, 188693937152, 189252158400, 189805327872, 190353445568, 190896511488, 191434525632,
  191967488000, 192495398592, 193018257408, 193536064448, 194048819712, 194556523200, 195059174912, 195556774848, 196049323008, 196536819392,
  197019264000, 197496656832, 197968997888, 198436287168, 198898524672, 199355710400, 199807844352, 200254926528, 200696956928, 201133935552,
  201565862400, 201992737472, 202414560768, 202831332288, 203243052032, 203649720000, 204051336192, 204447900608, 204839413248, 205225874112,
  205607283200, 205983640512, 206354946048, 206721199808, 207082401792, 207438552000, 207789650432, 208135697088, 208476691968, 208812635072,
  209143526400, 209469365952, 209790153728, 210105889728, 210416573952, 210722206400, 211022787072, 211318315968, 211608793088, 211894218432,
  212174592000, 212449913792, 212720183808, 212985402048, 213245568512, 213500683200, 213750746112, 213995757248, 214235716608, 214470624192,
  214700480000, 214925284032, 215145036288, 215359736768, 215569385472, 215773982400, 215973527552, 216168020928, 216357462528, 216541852352,
  216721190400, 216895476672, 217064711168, 217228893888, 217388024832, 217542104000, 217691131392, 217835107008, 217974030848, 218107902912,
  218236723200, 218360491712, 218479208448, 218592873408, 218701486592, 218805048000, 218903557632, 218997015488, 219085421568, 219168775872,
  219247078400, 219320329152, 219388528128, 219451675328, 219509770752, 219562814400, 219610806272, 219653746368, 219691634688, 219724471232,
  219752256000, 219774988992, 219792670208, 219805299648, 219812877312, 219815403200, 219812877312, 219805299648, 219792670208, 219774988992,
  219752256000, 219724471232, 219691634688, 219653746368, 219610806272, 219562814400, 219509770752, 219451675328, 219388528128, 219320329152,
  219247078400, 219168775872, 219085421568, 218997015488, 218903557632, 218805048000, 218701486592, 218592873408, 218479208448, 218360491712,
  218236723200, 218107902912, 217974030848, 217835107008, 217691131392, 217542104000, 217388024832, 217228893888, 217064711168, 216895476672,
  216721190400, 216541852352, 216357462528, 216168020928, 215973527552, 215773982400, 215569385472, 215359736768, 215145036288, 214925284032,
  214700480000, 214470624192, 214235716608, 213995757248, 213750746112, 213500683200, 213245568512, 212985402048, 212720183808, 212449913792,
  212174592000, 211894218432, 211608793088, 211318315968, 211022787072, 210722206400, 210416573952, 210105889728, 209790153728, 209469365952,
  209143526400, 208812635072, 208476691968, 208135697088, 207789650432, 207438552000, 207082401792, 206721199808, 206354946048, 205983640512,
  205607283200, 205225874112, 204839413248, 204447900608, 204051336192, 203649720000, 203243052032, 202831332288, 202414560768, 201992737472,
  201565862400, 201133935552, 200696956928, 200254926528, 199807844352, 199355710400, 198898524672, 198436287168, 197968997888, 197496656832,
  197019264000, 196536819392, 196049323008, 195556774848, 195059174912, 194556523200, 194048819712, 193536064448, 193018257408, 192495398592,
  191967488000, 191434525632, 190896511488, 190353445568, 189805327872, 189252158400, 188693937152, 188130664128, 187562339328, 186988962752,
  186410534400, 185827054272, 185238522368, 184644938688, 184046303232, 183442616000, 182833876992, 182220086208, 181601243648, 180977349312,
  180348403200, 179714405312, 179075355648, 178431254208, 177782100992, 177127896000, 176468639232, 175804330688, 175134970368, 174460558272,
  173781094400, 173096578752, 172407011328, 171712392128, 171012721152, 170307998400, 169598223872, 168883397568, 168163519488, 167438589632,
  166708608000, 165973574592, 165233489408, 164488352448, 163738163712, 162982923200, 162222630912, 161457286848, 160686891008, 159911443392,
  159130944000, 158345392832, 157554789888, 156759135168, 155958428672, 155152670400, 154341860352, 153525998528, 152705084928, 151879119552,
  151048102400, 150212033472, 149370912768, 148524740288, 147673516032, 146817240000, 145955912192, 145089532608, 144218101248, 143341618112,
  142460083200, 141573496512, 140681858048, 139785167808, 138883425792, 137976632000, 137064786432, 136147889088, 135225939968, 134298939072,
  133366886400, 132429781952, 131487625728, 130540417728, 129588157952, 128630846400, 127668483072, 126701067968, 125728601088, 124751082432,
  123768512000, 122780889792, 121788215808, 120790490048, 119787712512, 118779883200, 117767002112, 116749069248, 115726084608, 114698048192,
  113664960000, 112626820032, 111583628288, 110535384768, 109482089472, 108423742400, 107360343552, 106291892928, 105218390528, 104139836352,
  103056230400, 101967572672, 100873863168, 99775101888, 98671288832, 97562424000, 96448507392, 95329539008, 94205518848, 93076446912,
  91942323200, 90803147712, 89658920448, 88509641408, 87355310592, 86195928000, 85031493632, 83862007488, 82687469568, 81507879872,
  80323238400, 79133545152, 77938800128, 76739003328, 75534154752, 74324254400, 73109302272, 71889298368, 70664242688, 69434135232,
  68198976000, 66958764992, 65713502208, 64463187648, 63207821312, 61947403200, 60681933312, 59411411648, 58135838208, 56855212992,
  55569536000, 54278807232, 52983026688, 51682194368, 50376310272, 49065374400, 47749386752, 46428347328, 45102256128, 43771113152,
  42434918400, 41093671872, 39747373568, 38396023488, 37039621632, 35678168000, 34311662592, 32940105408, 31563496448, 30181835712,
  28795123200, 27403358912, 26006542848, 24604675008, 23197755392, 21785784000, 20368760832, 18946685888, 17519559168, 16087380672,
  14650150400, 13207868352, 11760534528, 10308148928, 8850711552, 7388222400, 5920681472, 4448088768, 2970444288, 1487748032,
  0]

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

private def tailC_169_44000 : List Nat :=
[50326588, 50236610, 50207726, 50207726, 50115138, 50022038, 49924153, 49829983, 49735283, 49640045,
  49544263, 49443543, 49346630, 49249154, 49151108, 49052487, 48948762, 48839834, 48739360, 48647499,
  48536591, 48420281, 48321958, 48218326, 48118801, 48042584, 47932395, 47816652, 47704974, 47602348,
  47489230, 47375344, 47260670, 47145218, 47028965, 46917005, 46804293, 46685646, 46566144, 46451052,
  46335156, 46229088, 46111653, 45977188, 45852514, 45726917, 45693998, 45489553, 45366797, 45243136,
  45118557, 44993046, 44866589, 44739172, 44610781, 44475498, 44345065, 44213610, 44081117, 43947570,
  43812951, 43671053, 43534189, 43396199, 43257077, 43116779, 42968831, 42826092, 42682142, 42536933,
  42390456, 42242689, 42093610, 41943194, 41784491, 41631265, 41476628, 41320552, 41163010, 41003976,
  40931195, 40931195, 40755197, 40592230, 40412636, 40231083, 40062920, 39877523, 39690069, 39595536,
  39404887, 39212032, 39016950, 38819557, 38619814, 38417681, 38230218, 38023290, 37813796, 37601635,
  37404774, 37187343, 36967077, 36762582, 36536610, 36365127, 36153114, 35918725, 35681036, 35439910,
  35195268, 34967862, 34716188, 34460680, 34201243, 33937710, 33692451, 33420760, 33144574, 32863765,
  32612478, 32340760, 32012315, 31732217, 31434866, 31109647, 30819316, 30479114, 30183911, 29825491,
  29498403, 29154012, 28800440, 28442992, 28073881, 27692302, 27305246, 26908643, 26502229, 26087431,
  25656432, 25238078, 24782779, 24314030, 23831034, 23332631, 22817458, 22285115, 21733163, 21161145,
  20566762, 19959660, 19312054, 18635397, 17926889, 17182787, 16399020, 15571384, 14693857, 13764184,
  12762907, 11686078, 10520455, 9248193, 7848207, 6286825, 4523640, 2499038]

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
[0, 212860985, 425002389, 636424212, 847126453, 1057109111, 1266372187, 1474915680, 1682739592, 1889843922,
  2096228672, 2301893843, 2506839436, 2711065453, 2914571896, 3117358767, 3319426069, 3520773804, 3721401976, 3921310588,
  4120499644, 4318969148, 4516719104, 4713749516, 4910060389, 5105651728, 5300523539, 5494675827, 5688108598, 5880821858,
  6072815613, 6264089870, 6454644635, 6644479915, 6833595718, 7021992051, 7209668921, 7396626335, 7582864302, 7768382829,
  7953181924, 8137261595, 8320621851, 8503262699, 8685184147, 8866386204, 9046868877, 9226632175, 9405676105, 9584000675,
  9761605893, 9938491766, 10114658301, 10290105505, 10464833385, 10638841946, 10812131195, 10984701137, 11156551777, 11327683119,
  11498095168, 11667787926, 11836761396, 12005015579, 12172550476, 12339366087, 12505462411, 12670839446, 12835497189, 12999435635,
  13162654779, 13325154614, 13486935130, 13647996318, 13808338166, 13967960659, 14126863783, 14285047522, 14442511858, 14599256772,
  14755282244, 14910588255, 15065174784, 15219041809, 15372189308, 15524617259, 15676325640, 15827314428, 15977583601, 16127133136,
  16275963011, 16424073205, 16571463696, 16718134462, 16864085483, 17009316739, 17153828211, 17297619880, 17440691728, 17583043739,
  17724675896, 17865588185, 18005780591, 18145253101, 18284005704, 18422038388, 18559351145, 18695943966, 18831816844, 18966969773,
  19101402749, 19235115768, 19368108829, 19500381932, 19631935078, 19762768269, 19892881510, 20022274806, 20150948164, 20278901593,
  20406135103, 20532648706, 20658442415, 20783516244, 20907870210, 21031504330, 21154418624, 21276613112, 21398087815, 21518842757,
  21638877963, 21758193458, 21876789270, 21994665427, 22111821958, 22228258894, 22343976266, 22458974107, 22573252451, 22686811332,
  22799650785, 22911770846, 23023171553, 23133852942, 23243815052, 23353057922, 23461581590, 23569386096, 23676471479, 23782837780,
  23888485038, 23993413293, 24097622585, 24201112954, 24303884439, 24405937078, 24507270911, 24607885975, 24707782307, 24806959943,
  24905418919, 25003159268, 25100181024, 25196484218, 25292068880, 25386935039, 25481082721, 25574511950, 25667222749, 25759215138,
  25850489135, 25941044755, 26030882010, 26120000909, 26208401458, 26296083660, 26383047514, 26469293015, 26554820153, 26639628916,
  26723719286, 26807091240, 26889744750, 26971679784, 27052896302, 27133394260, 27213173606, 27292234283, 27370576226, 27448199363,
  27525103614, 27601288890, 27676755095, 27751502122, 27825529856, 27898838170, 27971426926, 28043295976, 28114445159, 28184874300,
  28254583210, 28323571685, 28391839505, 28459386432, 28526212245, 28592316742, 28657699739, 28722361067, 28786300574, 28849518123,
  28912013599, 28973786896, 29034837923, 29095166604, 29154772876, 29213656692, 29271818016, 29329256825, 29385973110, 29441966873,
  29497238128, 29551786899, 29605613223, 29658717146, 29711098725, 29762758027, 29813695127, 29863910110, 29913403070, 29962174109,
  30010223337, 30057550872, 30104156838, 30150041367, 30195204597, 30239646673, 30283367745, 30326367970, 30368647508, 30410206525,
  30451045191, 30491163680, 30530562170, 30569240843, 30607199889, 30644439509, 30680959907, 30716761287, 30751843856, 30786207818,
  30819853381, 30852780750, 30884990130, 30916481731, 30947255761, 30977312426, 31006651930, 31035274473, 31063180253, 31090369464,
  31116842298, 31142598942, 31167639580, 31191964389, 31215573543, 31238467209, 31260645550, 31282108723, 31302856877, 31322890158,
  31342208705, 31360812649, 31378702113, 31395877210, 31412338045, 31428084712, 31443117297, 31457435874, 31471040506, 31483931244,
  31496108128, 31507571186, 31518320432, 31528355867, 31537677479, 31546285242, 31554179114, 31561359036, 31567824935, 31573576719,
  31578614279, 31582937488, 31586546200, 31589440249, 31591619450, 31593083595, 31593832455, 31593865778, 31593183289, 31591784688,
  31589669649, 31586837820, 31583288822, 31579022246, 31574037655, 31568334580, 31561912522, 31554770946, 31546909283, 31538326927,
  31529023233, 31518997517, 31508249051, 31496777065, 31484580741, 31471659214, 31458011568, 31443636831, 31428533974, 31412701909,
  31396139482, 31378845470, 31360818577, 31342057429, 31322560567, 31302326439, 31281353395, 31259639673, 31237183392, 31213982534,
  31190034931, 31165338238, 31139889900, 31113692040, 31086746826, 31059056307, 31030622368, 31001446942, 30971531925, 30940879896,
  30909492074, 30877370285, 30844516318, 30810931925, 30776618821, 30741578683, 30705813151, 30669323828, 30632112234, 30594179897,
  30555528307, 30516158916, 30476073139, 30435272353, 30393757849, 30351530927, 30308592851, 30264944844, 30220588092, 30175523692,
  30129752752, 30083276341, 30036095489, 29988211186, 29939624383, 29890335991, 29840346879, 29789657825, 29738269618, 29686183006,
  29633398698, 29579917359, 29525739612, 29470866715, 29415300441, 29359041154, 29302089291, 29244445127, 29186108895, 29127080900,
  29067361283, 29006950139, 28945848248, 28884055606, 28821572161, 28758397813, 28694532414, 28629975766, 28564727622, 28498787814,
  28432155992, 28364831753, 28296814640, 28228104281, 28158700111, 28088601507, 28017807934, 27946318655, 27874133316, 27801251205,
  27727671399, 27653392913, 27578414697, 27502735637, 27426354712, 27349270673, 27271482199, 27192987900, 27113786313, 27033876072,
  26953255561, 26871923084, 26789876866, 26707115311, 26623636612, 26539438474, 26454518929, 26368875823, 26282506732, 26195409450,
  26107581324, 26019019995, 25929722550, 25839686261, 25748908199, 25657385298, 25565114394, 25472092159, 25378315096, 25283779589,
  25188481868, 25092418003, 24995583912, 24897975297, 24799587860, 24700416913, 24600457557, 24499704673, 24398152907, 24295796652,
  24192630039, 24088646908, 23983840797, 23878204915, 23771732204, 23664415108, 23556245652, 23447215409, 23337315450, 23226536294,
  23114867853, 23002299359, 22888819314, 22774415300, 22659073910, 22542780595, 22425519457, 22307273010, 22188021813, 22067744022,
  21946414726, 21824004229, 21701118083, 21577764211, 21453929234, 21329594168, 21204766954, 21079444711, 20953718135, 20827412925,
  20700609368, 20573304451, 20445495122, 20317178286, 20188350804, 20059009495, 19929151132, 19798766540, 19667858307, 19536423065,
  19404457396, 19271957833, 19138920857, 19005336705, 18871207950, 18736530911, 18601301862, 18465516995, 18329165987, 18192251399,
  18054769266, 17916715532, 17778086089, 17638876762, 17499083307, 17358701409, 17217719753, 17076140812, 16933960048, 16791172842,
  16647774495, 16503760224, 16359212936, 16214201009, 16068543105, 15922248836, 15775297923, 15627684866, 15479419452, 15330480593,
  15180862495, 15030654275, 14879754741, 14728157712, 14575856912, 14422845904, 14269118131, 14114666917, 13959502559, 13803600894,
  13646954801, 13489556964, 13331417938, 13172512043, 13012831488, 12852386982, 12691151587, 12529174496, 12366408850, 12202826393,
  12038418120, 11873174753, 11707086796, 11540165359, 11372379531, 11203719031, 11034173317, 10863731510, 10692404920, 10520159534,
  10346983496, 10172864617, 9997824638, 9821834410, 9644828550, 9466847607, 9287865107, 9107843936, 8926809953, 8744702998,
  8561558495, 8377302049, 8191954861, 8005488139, 7817881060, 7629117715, 7439173830, 7248023927, 7055649110, 6862025744,
  6667129329, 6470936141, 6273413869, 6074558477, 5874314634, 5672650511, 5469532550, 5264925017, 5058789717, 4851086870,
  4641772922, 4430802446, 4218126105, 4003702451, 3787459622, 3569335818, 3349264011, 3127170680, 2902975135, 2676588950,
  2447913564, 2216843417, 1983247414, 1746984591, 1507892844, 1265782588, 1020431303, 771567327, 518858883, 261885504,
  0]

private def eVec130 : List Nat :=
[0, 7478449, 14937905, 22378194, 29799143, 37200581, 44582337, 51944240, 59286121, 66607814,
  73909150, 81189965, 88450094, 95689372, 102907637, 110104728, 117280484, 124434745, 131567353, 138678151,
  145766982, 152833691, 159878123, 166900125, 173899546, 180876234, 187830039, 194760811, 201668404, 208552670,
  215413464, 222250640, 229064056, 235853568, 242619035, 249360316, 256077273, 262769767, 269437660, 276080817,
  282699103, 289292382, 295860524, 302403395, 308920864, 315412803, 321879083, 328319575, 334734154, 341122694,
  347485071, 353821161, 360130842, 366413994, 372670495, 378900228, 385103075, 391278917, 397427641, 403549130,
  409643272, 415709954, 421749065, 427760493, 433744130, 439699868, 445627599, 451527218, 457398618, 463241697,
  469056351, 474842478, 480599978, 486328750, 492028696, 497699719, 503341722, 508954609, 514538286, 520092660,
  525617638, 531113129, 536579043, 542015291, 547421786, 552798441, 558145169, 563461887, 568748512, 574004960,
  579231151, 584427004, 589592442, 594727386, 599831759, 604905487, 609948494, 614960709, 619942057, 624892470,
  629811876, 634700207, 639557397, 644383377, 649178084, 653941453, 658673422, 663373928, 668042910, 672680310,
  677286069, 681860129, 686402435, 690912932, 695391565, 699838283, 704253032, 708635764, 712986428, 717304976,
  721591362, 725845539, 730067462, 734257088, 738414374, 742539278, 746631759, 750691780, 754719300, 758714283,
  762676693, 766606495, 770503655, 774368139, 778199917, 781998958, 785765231, 789498708, 793199362, 796867165,
  800502094, 804104122, 807673227, 811209387, 814712580, 818182785, 821619984, 825024158, 828395290, 831733363,
  835038363, 838310274, 841549085, 844754782, 847927354, 851066790, 854173082, 857246221, 860286199, 863293010,
  866266649, 869207110, 872114390, 874988485, 877829396, 880637119, 883411656, 886153007, 888861173, 891536158,
  894177966, 896786599, 899362065, 901904368, 904413517, 906889518, 909332381, 911742116, 914118731, 916462240,
  918772654, 921049986, 923294249, 925505459, 927683630, 929828779, 931940923, 934020079, 936066266, 938079503,
  940059810, 942007208, 943921718, 945803364, 947652167, 949468152, 951251344, 953001766, 954719446, 956404411,
  958056686, 959676301, 961263285, 962817666, 964339476, 965828747, 967285512, 968709808, 970101671, 971461138,
  972788250, 974083046, 975345568, 976575860, 977773966, 978939932, 980073805, 981175632, 982245463, 983283347,
  984289338, 985263486, 986205847, 987116473, 987995422, 988842749, 989658513, 990442772, 991195586, 991917016,
  992607123, 993265969, 993893619, 994490135, 995055584, 995590032, 996093544, 996566189, 997008034, 997419150,
  997799606, 998149472, 998468821, 998757723, 999016252, 999244481, 999442485, 999610338, 999748115, 999855893,
  999933748, 999981758, 1000000000, 999988553, 999947495, 999876906, 999776867, 999647457, 999488758, 999300851,
  999083819, 998837743, 998562707, 998258793, 997926087, 997564672, 997174632, 996756053, 996309021, 995833620,
  995329937, 994798059, 994238072, 993650064, 993034122, 992390333, 991718787, 991019571, 990292775, 989538486,
  988756795, 987947791, 987111563, 986248201, 985357796, 984440439, 983496219, 982525227, 981527555, 980503294,
  979452535, 978375369, 977271889, 976142185, 974986351, 973804478, 972596659, 971362986, 970103551, 968818447,
  967507766, 966171603, 964810048, 963423196, 962011139, 960573971, 959111784, 957624672, 956112728, 954576045,
  953014717, 951428837, 949818499, 948183795, 946524819, 944841665, 943134426, 941403196, 939648067, 937869133,
  936066488, 934240225, 932390437, 930517217, 928620659, 926700855, 924757900, 922791885, 920802905, 918791051,
  916756417, 914699095, 912619178, 910516841, 908392254, 906245591, 904077020, 901886709, 899674827, 897441539,
  895187010, 892911403, 890614880, 888297602, 885959730, 883601420, 881222831, 878824118, 876405437, 873966940,
  871508781, 869031110, 866534078, 864017833, 861482524, 858928297, 856355297, 853763669, 851153556, 848525101,
  845878444, 843213726, 840531085, 837830660, 835112586, 832377001, 829624038, 826853831, 824066513, 821262216,
  818441070, 815603204, 812748748, 809877829, 806990573, 804087107, 801167555, 798232040, 795280686, 792313614,
  789330946, 786332801, 783319298, 780290555, 777246690, 774187819, 771114057, 768025520, 764922319, 761804570,
  758672382, 755525868, 752365138, 749190300, 746001464, 742798737, 739582226, 736352037, 733108275, 729851044,
  726580449, 723296592, 719999575, 716689500, 713366466, 710030573, 706681921, 703320607, 699946730, 696560384,
  693161667, 689750674, 686327499, 682892235, 679444976, 675985814, 672514841, 669032147, 665537823, 662031957,
  658514640, 654985958, 651446000, 647894852, 644332600, 640759329, 637175125, 633580071, 629974251, 626357748,
  622730643, 619093019, 615444957, 611786535, 608117836, 604438936, 600749916, 597050852, 593341822, 589622903,
  585894170, 582155700, 578407566, 574649844, 570882608, 567105929, 563319882, 559524537, 555719968, 551906243,
  548083435, 544251612, 540410845, 536561202, 532702751, 528835559, 524959696, 521075226, 517182216, 513280732,
  509370839, 505452602, 501534365, 497616128, 493697891, 489779654, 485861417, 481943180, 478024943, 474106706,
  470188469, 466270232, 462351995, 458433758, 454515521, 450597284, 446679047, 442760810, 438842573, 434924336,
  431006099, 427087862, 423169625, 419251388, 415333151, 411414914, 407496677, 403578440, 399660203, 395741966,
  391823729, 387905492, 383987255, 380069018, 376150781, 372232544, 368314307, 364396070, 360477833, 356559596,
  352641359, 348723122, 344804885, 340886648, 336968411, 333050174, 329131937, 325213700, 321295463, 317377226,
  313458989, 309540752, 305622515, 301704278, 297786041, 293867804, 289949567, 286031330, 282113093, 278194856,
  274276619, 270358382, 266440145, 262521908, 258603671, 254685434, 250767197, 246848960, 242930723, 239012486,
  235094249, 231176012, 227257775, 223339538, 219421301, 215503064, 211584827, 207666590, 203748353, 199830116,
  195911879, 191993642, 188075405, 184157168, 180238931, 176320694, 172402457, 168484220, 164565983, 160647746,
  156729509, 152811272, 148893035, 144974798, 141056561, 137138324, 133220087, 129301850, 125383613, 121465376,
  117547139, 113628902, 109710664, 105792426, 101874188, 97955950, 94037712, 90119474, 86201236, 82282998,
  78364760, 74446522, 70528284, 66610046, 62691808, 58773570, 54855332, 50937094, 47018856, 43100618,
  39182380, 35264142, 31345904, 27427666, 23509428, 19591190, 15672952, 11754714, 7836476, 3918238,
  0]

private def u130 : List Nat :=
[0, 212860986, 425002390, 636424213, 847126454, 1057109112, 1266372188, 1474915681, 1682739593, 1889843923,
  2096228673, 2301893844, 2506839437, 2711065454, 2914571898, 3117358769, 3319426071, 3520773806, 3721401978, 3921310590,
  4120499646, 4318969150, 4516719106, 4713749518, 4910060391, 5105651730, 5300523541, 5494675829, 5688108601, 5880821861,
  6072815616, 6264089873, 6454644638, 6644479918, 6833595721, 7021992054, 7209668924, 7396626338, 7582864305, 7768382832,
  7953181927, 8137261598, 8320621854, 8503262703, 8685184151, 8866386208, 9046868881, 9226632179, 9405676109, 9584000679,
  9761605897, 9938491770, 10114658305, 10290105509, 10464833389, 10638841950, 10812131199, 10984701141, 11156551781, 11327683124,
  11498095173, 11667787931, 11836761401, 12005015584, 12172550481, 12339366092, 12505462416, 12670839451, 12835497194, 12999435640,
  13162654784, 13325154619, 13486935135, 13647996323, 13808338171, 13967960664, 14126863789, 14285047528, 14442511864, 14599256778,
  14755282250, 14910588261, 15065174790, 15219041815, 15372189314, 15524617265, 15676325646, 15827314434, 15977583607, 16127133142,
  16275963017, 16424073211, 16571463702, 16718134468, 16864085489, 17009316746, 17153828218, 17297619887, 17440691735, 17583043746,
  17724675903, 17865588192, 18005780598, 18145253108, 18284005711, 18422038395, 18559351152, 18695943973, 18831816851, 18966969780,
  19101402756, 19235115775, 19368108836, 19500381939, 19631935085, 19762768276, 19892881518, 20022274814, 20150948172, 20278901601,
  20406135111, 20532648714, 20658442423, 20783516252, 20907870218, 21031504338, 21154418632, 21276613120, 21398087823, 21518842765,
  21638877971, 21758193466, 21876789278, 21994665435, 22111821966, 22228258902, 22343976274, 22458974115, 22573252459, 22686811340,
  22799650794, 22911770855, 23023171562, 23133852951, 23243815061, 23353057931, 23461581599, 23569386105, 23676471488, 23782837789,
  23888485047, 23993413302, 24097622594, 24201112963, 24303884448, 24405937087, 24507270920, 24607885984, 24707782316, 24806959952,
  24905418928, 25003159277, 25100181033, 25196484227, 25292068889, 25386935048, 25481082730, 25574511959, 25667222758, 25759215147,
  25850489144, 25941044764, 26030882019, 26120000919, 26208401468, 26296083670, 26383047524, 26469293025, 26554820163, 26639628926,
  26723719296, 26807091250, 26889744760, 26971679794, 27052896312, 27133394270, 27213173616, 27292234293, 27370576236, 27448199373,
  27525103624, 27601288900, 27676755105, 27751502132, 27825529866, 27898838180, 27971426936, 28043295986, 28114445169, 28184874310,
  28254583220, 28323571695, 28391839515, 28459386442, 28526212255, 28592316752, 28657699749, 28722361077, 28786300584, 28849518133,
  28912013609, 28973786906, 29034837933, 29095166614, 29154772886, 29213656702, 29271818026, 29329256835, 29385973120, 29441966883,
  29497238138, 29551786909, 29605613233, 29658717156, 29711098735, 29762758037, 29813695137, 29863910120, 29913403080, 29962174119,
  30010223347, 30057550882, 30104156848, 30150041377, 30195204607, 30239646683, 30283367755, 30326367980, 30368647518, 30410206535,
  30451045201, 30491163690, 30530562180, 30569240853, 30607199899, 30644439519, 30680959917, 30716761297, 30751843866, 30786207828,
  30819853391, 30852780760, 30884990140, 30916481741, 30947255771, 30977312436, 31006651940, 31035274483, 31063180263, 31090369474,
  31116842308, 31142598952, 31167639590, 31191964399, 31215573553, 31238467219, 31260645560, 31282108733, 31302856887, 31322890168,
  31342208715, 31360812659, 31378702123, 31395877220, 31412338055, 31428084722, 31443117307, 31457435884, 31471040516, 31483931254,
  31496108138, 31507571196, 31518320442, 31528355877, 31537677489, 31546285252, 31554179124, 31561359046, 31567824945, 31573576729,
  31578614289, 31582937498, 31586546210, 31589440259, 31591619460, 31593083605, 31593832465, 31593865788, 31593183299, 31591784698,
  31589669659, 31586837830, 31583288832, 31579022256, 31574037665, 31568334590, 31561912532, 31554770956, 31546909293, 31538326937,
  31529023243, 31518997527, 31508249061, 31496777075, 31484580751, 31471659224, 31458011578, 31443636841, 31428533984, 31412701919,
  31396139492, 31378845480, 31360818587, 31342057439, 31322560577, 31302326449, 31281353405, 31259639683, 31237183402, 31213982544,
  31190034941, 31165338248, 31139889910, 31113692050, 31086746836, 31059056317, 31030622378, 31001446952, 30971531934, 30940879905,
  30909492083, 30877370294, 30844516327, 30810931934, 30776618830, 30741578692, 30705813160, 30669323837, 30632112243, 30594179906,
  30555528316, 30516158925, 30476073148, 30435272362, 30393757858, 30351530936, 30308592860, 30264944853, 30220588101, 30175523701,
  30129752761, 30083276350, 30036095498, 29988211195, 29939624392, 29890336000, 29840346888, 29789657834, 29738269627, 29686183015,
  29633398707, 29579917368, 29525739621, 29470866724, 29415300450, 29359041163, 29302089300, 29244445135, 29186108903, 29127080908,
  29067361291, 29006950147, 28945848256, 28884055614, 28821572169, 28758397821, 28694532422, 28629975774, 28564727630, 28498787822,
  28432156000, 28364831761, 28296814648, 28228104289, 28158700119, 28088601515, 28017807942, 27946318663, 27874133324, 27801251213,
  27727671407, 27653392921, 27578414705, 27502735645, 27426354720, 27349270681, 27271482207, 27192987908, 27113786320, 27033876079,
  26953255568, 26871923091, 26789876873, 26707115318, 26623636619, 26539438481, 26454518936, 26368875830, 26282506739, 26195409457,
  26107581331, 26019020002, 25929722557, 25839686268, 25748908206, 25657385305, 25565114401, 25472092166, 25378315103, 25283779596,
  25188481875, 25092418010, 24995583919, 24897975304, 24799587867, 24700416920, 24600457564, 24499704679, 24398152913, 24295796658,
  24192630045, 24088646914, 23983840803, 23878204921, 23771732210, 23664415114, 23556245658, 23447215415, 23337315456, 23226536300,
  23114867859, 23002299365, 22888819320, 22774415306, 22659073916, 22542780601, 22425519463, 22307273016, 22188021819, 22067744028,
  21946414732, 21824004235, 21701118089, 21577764216, 21453929239, 21329594173, 21204766959, 21079444716, 20953718140, 20827412930,
  20700609373, 20573304456, 20445495127, 20317178291, 20188350809, 20059009500, 19929151137, 19798766545, 19667858312, 19536423070,
  19404457401, 19271957838, 19138920862, 19005336710, 18871207955, 18736530916, 18601301867, 18465517000, 18329165991, 18192251403,
  18054769270, 17916715536, 17778086093, 17638876766, 17499083311, 17358701413, 17217719757, 17076140816, 16933960052, 16791172846,
  16647774499, 16503760228, 16359212940, 16214201013, 16068543109, 15922248840, 15775297927, 15627684870, 15479419456, 15330480597,
  15180862499, 15030654279, 14879754745, 14728157716, 14575856915, 14422845907, 14269118134, 14114666920, 13959502562, 13803600897,
  13646954804, 13489556967, 13331417941, 13172512046, 13012831491, 12852386985, 12691151590, 12529174499, 12366408853, 12202826396,
  12038418123, 11873174756, 11707086799, 11540165362, 11372379534, 11203719034, 11034173320, 10863731513, 10692404923, 10520159536,
  10346983498, 10172864619, 9997824640, 9821834412, 9644828552, 9466847609, 9287865109, 9107843938, 8926809955, 8744703000,
  8561558497, 8377302051, 8191954863, 8005488141, 7817881062, 7629117717, 7439173832, 7248023929, 7055649112, 6862025746,
  6667129331, 6470936143, 6273413871, 6074558479, 5874314636, 5672650512, 5469532551, 5264925018, 5058789718, 4851086871,
  4641772923, 4430802447, 4218126106, 4003702452, 3787459623, 3569335819, 3349264012, 3127170681, 2902975136, 2676588951,
  2447913565, 2216843418, 1983247415, 1746984592, 1507892845, 1265782589, 1020431304, 771567328, 518858884, 261885505,
  0]

private def c169_out : List Nat :=
[0, 202747980, 404836351, 606264764, 807032875, 1007140339, 1206586816, 1405371966, 1603495451, 1800956936,
  1997756088, 2193892575, 2389366067, 2584176236, 2778322757, 2971805304, 3164623555, 3356777189, 3548265887, 3739089330,
  3929247202, 4118739188, 4307564974, 4495724248, 4683216700, 4870042019, 5056199897, 5241690026, 5426512099, 5610665811,
  5794150857, 5976966933, 6159113736, 6340590963, 6521398312, 6701535481, 6881002169, 7059798075, 7237922898, 7415376340,
  7592158102, 7768267886, 7943705396, 8118470337, 8292562414, 8465981335, 8638726808, 8810798544, 8982196254, 9152919651,
  9322968449, 9492342366, 9661041119, 9829064428, 9996412015, 10163083604, 10329078921, 10494397694, 10659039652, 10823004527,
  10986292054, 11148901968, 11310834008, 11472087915, 11632663432, 11792560304, 11951778279, 12110317107, 12268176540, 12425356332,
  12581856241, 12737676027, 12892815451, 13047274278, 13201052274, 13354149209, 13506564855, 13658298986, 13809351379, 13959721813,
  14109410070, 14258415935, 14406739195, 14554379639, 14701337059, 14847611249, 14993202006, 15138109130, 15282332422, 15425871685,
  15568726727, 15710897355, 15852383381, 15993184618, 16133300881, 16272731987, 16411477756, 16549538010, 16686912572, 16823601268,
  16959603925, 17094920373, 17229550443, 17363493968, 17496750782, 17629320722, 17761203626, 17892399333, 18022907685, 18152728523,
  18281861691, 18410307034, 18538064398, 18665133630, 18791514578, 18917207091, 19042211019, 19166526212, 19290152522, 19413089800,
  19535337898, 19656896669, 19777765965, 19897945639, 20017435544, 20136235533, 20254345458, 20371765172, 20488494526, 20604533370,
  20719881556, 20834538932, 20948505347, 21061780648, 21174364681, 21286257291, 21397458320, 21507967608, 21617784995, 21726910317,
  21835343408, 21943084100, 22050132222, 22156487599, 22262150054, 22367119406, 22471395470, 22574978057, 22677866974, 22780062023,
  22881563002, 22982369702, 23082481911, 23181899408, 23280621968, 23378649358, 23475981338, 23572617661, 23668558070, 23763802301,
  23858350079, 23952201120, 24045355128, 24137811794, 24229570797, 24320631831, 24410994603, 24500658835, 24589624261, 24677890629,
  24765457699, 24852325247, 24938493059, 25023960933, 25108728678, 25192796114, 25276163074, 25358829400, 25440794946, 25522059575,
  25602623162, 25682485589, 25761646750, 25840106547, 25917864891, 25994921701, 26071276906, 26146930441, 26221882251, 26296132287,
  26369680508, 26442526879, 26514671372, 26586113966, 26656854646, 26726893403, 26796230234, 26864865141, 26932798130, 27000029214,
  27066558408, 27132385734, 27197511216, 27261934882, 27325656765, 27388676904, 27450995348, 27512612148, 27573527359, 27633741035,
  27693253232, 27752064008, 27810173421, 27867581529, 27924288394, 27980294078, 28035598643, 28090202150, 28144104657, 28197306223,
  28249806903, 28301606751, 28352705820, 28403104160, 28452801816, 28501798833, 28550095252, 28597691108, 28644586435, 28690781262,
  28736275614, 28781069514, 28825162978, 28868556016, 28911248632, 28953240824, 28994532583, 29035123894, 29075014733, 29114205068,
  29152694859, 29190484058, 29227572608, 29263960442, 29299647483, 29334633644, 29368918830, 29402502931, 29435385827, 29467567386,
  29499047462, 29529825897, 29559902518, 29589277139, 29617949558, 29645919559, 29673186909, 29699751358, 29725612639, 29750770467,
  29775224539, 29798974530, 29822020097, 29844360874, 29865996475, 29886926489, 29907150482, 29926667996, 29945478546, 29963581620,
  29980976678, 29997663148, 30013640428, 30028907883, 30043464844, 30057310605, 30070444422, 30082865512, 30094573048, 30105566159,
  30115843927, 30125405382, 30134249500, 30142375200, 30149781340, 30156466709, 30162430027, 30167669933, 30172184980, 30175973628,
  30179034229, 30181365017, 30182964089, 30183829377, 30183962408, 30183364747, 30182037871, 30179983136, 30177201936, 30173695642,
  30169466151, 30164514318, 30158841469, 30152448904, 30145337896, 30137509694, 30128965520, 30119706570, 30109734014, 30099048961,
  30087652528, 30075545806, 30062729860, 30049205726, 30034974416, 30020036876, 30004394063, 29988046905, 29970996304, 29953243133,
  29934788200, 29915632322, 29895776289, 29875220861, 29853966770, 29832014719, 29809365382, 29786019403, 29761977355, 29737239822,
  29711807359, 29685680489, 29658859705, 29631345468, 29603138728, 29574240833, 29544652050, 29514372702, 29483402990, 29451743081,
  29419393198, 29386353440, 29352623869, 29318205075, 29283097046, 29247299733, 29210813050, 29173636874, 29135771044, 29097215360,
  29057969683, 29018033734, 28977407193, 28936089697, 28894080950, 28851380504, 28807987868, 28763902617, 28719124170, 28673652240,
  28627486264, 28580625516, 28533069221, 28484816552, 28435866633, 28386218658, 28335871642, 28284824546, 28233076275, 28180625676,
  28127471668, 28073612978, 28019048268, 27963776137, 27907795320, 27851104388, 27793701534, 27735585200, 27676753681, 27617205064,
  27556937599, 27495949190, 27434237964, 27371801618, 27308637989, 27244744756, 27180119488, 27114759675, 27048662679, 26981825725,
  26914245943, 26845920341, 26776845799, 26707019076, 26636436758, 26565095428, 26492991361, 26420120666, 26346479277, 26272062941,
  26196867203, 26120887399, 26044118636, 25966555780, 25888193436, 25809025995, 25729047457, 25648251491, 25566631408, 25484180122,
  25400890113, 25316753381, 25231761391, 25145905033, 25059174476, 24971559113, 24883047440, 24793626899, 24703283691, 24612002490,
  24519766099, 24426554933, 24332345693, 24237746912, 24142818429, 24047587490, 23951959674, 23855933178, 23759501913, 23662668304,
  23565430492, 23467786597, 23369734718, 23271268548, 23172390538, 23073098728, 22973391135, 22873265758, 22772716051, 22671735385,
  22570330803, 22468509430, 22366250656, 22263547622, 22160416876, 22056851525, 21952854109, 21848446318, 21743592376, 21638285139,
  21532527098, 21426325682, 21319668685, 21212553677, 21104978189, 20996939744, 20888435823, 20779468979, 20670036664, 20560131124,
  20449749703, 20338894989, 20227564293, 20115765535, 20003485334, 19890704702, 19777431579, 19663663081, 19549489900, 19434737733,
  19319486863, 19203734276, 19087476915, 18970711683, 18853435438, 18735644995, 18617337124, 18498502648, 18379144150, 18259258259,
  18138841554, 18017890565, 17896401768, 17774365398, 17651784023, 17528653958, 17404971474, 17280732759, 17155927486, 17030558211,
  16904620965, 16778111689, 16651026270, 16523360528, 16395110216, 16266271012, 16136831598, 16006794442, 15876155001, 15744908651,
  15613050687, 15480576323, 15347568459, 15214095467, 15079976004, 14945219676, 14809806199, 14673730066, 14537001058, 14399598081,
  14261515335, 14122841930, 13983476666, 13843413357, 13702645718, 13561167306, 13418971556, 13276051784, 13132418279, 12988046871,
  12842930430, 12697061631, 12550451020, 12403072907, 12254919493, 12106001477, 11956291911, 11805839977, 11654598806, 11502540131,
  11349654936, 11195933931, 11041367607, 10885967062, 10729701372, 10572560242, 10414533117, 10255609103, 10095799496, 9935070266,
  9773409541, 9610805116, 9447278715, 9282801169, 9117307077, 8950836967, 8783364345, 8614852076, 8445325995, 8274725919,
  8103087247, 7930335557, 7756492023, 7581527824, 7405422107, 7228158930, 7049713985, 6870061759, 6689183316, 6507054981,
  6323652211, 6138951235, 5952919694, 5765553498, 5576797259, 5386619087, 5194985358, 5001860266, 4807205539, 4610981312,
  4413143937, 4213647886, 4012443707, 3809489828, 3604714246, 3398055003, 3189444892, 2978810187, 2766069962, 2551135516,
  2333907963, 2114281351, 1892124108, 1667294673, 1439630175, 1208940006, 975000212, 737536984, 496214963, 250606520,
  0]

private def c170_out : List Nat :=
[0, 178906390, 357210281, 534911661, 712010522, 888506854, 1064400648, 1239691897, 1414380593, 1588466730,
  1761950301, 1934831300, 2107109722, 2278785562, 2449858816, 2620329479, 2790197547, 2959463016, 3128125882, 3296186142,
  3463643793, 3630498831, 3796751254, 3962401058, 4127448240, 4291892796, 4455734724, 4618974019, 4781610678, 4943644696,
  5105076069, 5265904792, 5426130860, 5585754266, 5744775004, 5903193067, 6061008448, 6218221137, 6374831126, 6530838404,
  6686242960, 6841044781, 6995243855, 7148840166, 7301833699, 7454224437, 7606012362, 7757197453, 7907779689, 8057759046,
  8207135500, 8355909023, 8504079587, 8651647161, 8798611713, 8944973206, 9090731604, 9235886866, 9380438949, 9524387808,
  9667733395, 9810475659, 9952614545, 10094149996, 10235081951, 10375410345, 10515135110, 10654256174, 10792773460, 10930686888,
  11067996372, 11204701823, 11340803146, 11476300241, 11611193002, 11745481319, 11879165074, 12012244143, 12144718396, 12276587696,
  12407851897, 12538510846, 12668564381, 12798012331, 12926854534, 13055090837, 13182721099, 13309745191, 13436162993, 13561974393,
  13687179288, 13811777583, 13935769190, 14059154031, 14181932034, 14304103136, 14425667280, 14546624418, 14666974508, 14786717515,
  14905853412, 15024382176, 15142303793, 15259618255, 15376325560, 15492425711, 15607918718, 15722804596, 15837083367, 15950755058,
  16063819703, 16176277340, 16288128012, 16399371767, 16510008658, 16620038743, 16729462083, 16838278744, 16946488797, 17054092316,
  17161089379, 17267480068, 17373264469, 17478442671, 17583014767, 17686980853, 17790341029, 17893095396, 17995244059, 18096787126,
  18197724709, 18298056921, 18397783878, 18496905696, 18595422494, 18693334394, 18790641519, 18887343994, 18983441945, 19078935500,
  19173824787, 19268109936, 19361791079, 19454868347, 19547341873, 19639211789, 19730478230, 19821141329, 19911201220, 20000658037,
  20089511914, 20177762984, 20265411380, 20352457236, 20438900683, 20524741852, 20609980874, 20694617877, 20778652990, 20862086339,
  20944918049, 21027148243, 21108777043, 21189804568, 21270230939, 21350056279, 21429280709, 21507904347, 21585927308, 21663349704,
  21740171642, 21816393227, 21892014559, 21967035737, 22041456857, 22115278009, 22188499280, 22261120750, 22333142496, 22404564588,
  22475387093, 22545610071, 22615233577, 22684257660, 22752682364, 22820507725, 22887733774, 22954360536, 23020388028, 23085816262,
  23150645244, 23214874973, 23278505438, 23341536622, 23403968498, 23465801032, 23527034182, 23587667895, 23647702111, 23707136759,
  23765971759, 23824207021, 23881842445, 23938877919, 23995313323, 24051148525, 24106383381, 24161017735, 24215051419, 24268484252,
  24321316040, 24373546576, 24425175641, 24476202999, 24526628400, 24576451580, 24625672259, 24674290142, 24722304915, 24769716249,
  24816523797, 24862727193, 24908326053, 24953319972, 24997708526, 25041491271, 25084667739, 25127237442, 25169199866, 25210554474,
  25251300703, 25291437962, 25330965635, 25369883074, 25408189603, 25445884513, 25482967062, 25519436472, 25555291929, 25590532579,
  25625157527, 25659165833, 25692556511, 25725328524, 25757480782, 25789012135, 25819921372, 25850207212, 25879868299, 25908903191,
  25937310352, 25965088137, 25992234770, 26018751683, 26044640288, 26069902342, 26094539751, 26118553855, 26141945975, 26164717389,
  26186869382, 26208403220, 26229320150, 26249621401, 26269308157, 26288381611, 26306842936, 26324693287, 26341933801, 26358565569,
  26374589637, 26390007085, 26404819031, 26419026463, 26432630324, 26445631648, 26458031423, 26469830647, 26481030437, 26491631696,
  26501635278, 26511042047, 26519852905, 26528068678, 26535690172, 26542718174, 26549153452, 26554996755, 26560248842, 26564910452,
  26568982275, 26572464981, 26575359252, 26577665749, 26579385176, 26580518154, 26581065190, 26581026833, 26580403613, 26579196589,
  26577405790, 26575031716, 26572074847, 26568535643, 26564414541, 26559711958, 26554428289, 26548563910, 26542119138, 26535094305,
  26527489721, 26519305674, 26510542430, 26501200232, 26491279264, 26480779726, 26469701793, 26458045617, 26445811329, 26432998996,
  26419608701, 26405640502, 26391094435, 26375970509, 26360268710, 26343988998, 26327131309, 26309695512, 26291681492, 26273089107,
  26253918189, 26234168543, 26213839948, 26192932672, 26171447382, 26149383676, 26126741209, 26103519521, 26079718121, 26055336578,
  26030374341, 26004830827, 25978705980, 25951999151, 25924709656, 25896836780, 25868379774, 25839337854, 25809710202, 25779496065,
  25748694552, 25717304736, 25685325651, 25652756401, 25619595942, 25585843191, 25551497135, 25516556608, 25481020739, 25444888389,
  25408158257, 25370828997, 25332899217, 25294367477, 25255232411, 25215492479, 25175146089, 25134191597, 25092627304, 25050451588,
  25007662636, 24964258576, 24920237475, 24875597539, 24830336813, 24784452970, 24737943933, 24690807483, 24643041196, 24594642812,
  24545609732, 24495939580, 24445629557, 24394677003, 24343079107, 24290832949, 24237935535, 24184383743, 24130174322, 24075303926,
  24019769092, 23963566231, 23906691636, 23849141432, 23790911742, 23731998386, 23672397022, 23612103134, 23551112024, 23489418795,
  23427018344, 23363905343, 23300074226, 23235519170, 23170234141, 23104212717, 23037448149, 22969933333, 22901660773, 22832622540,
  22762810232, 22692214913, 22620827077, 22548636499, 22475632183, 22401802239, 22327133725, 22251612459, 22175222731, 22097946950,
  22019765115, 21940653154, 21861153392, 21781264089, 21701045084, 21620523623, 21539605285, 21458288267, 21376566480, 21294442349,
  21211914015, 21128979598, 21045637197, 20961880505, 20877711973, 20793129640, 20708131525, 20622715626, 20536875397, 20450604209,
  20363909105, 20276797210, 20189247914, 20101254358, 20012833090, 19923977217, 19834689279, 19744990966, 19654846502, 19564248743,
  19473200180, 19381708241, 19289760722, 19197355192, 19104489182, 19011160215, 18917365771, 18823108405, 18728385568, 18633189506,
  18537517563, 18441372327, 18344751109, 18247661829, 18150091106, 18052019952, 17953456307, 17854397287, 17754933584, 17654890895,
  17554349503, 17453306394, 17351758511, 17249702757, 17147135990, 17044055025, 16940456632, 16836331634, 16731682614, 16626506201,
  16520798974, 16414557463, 16307778144, 16200451252, 16092579355, 15984158768, 15875185762, 15765656525, 15655560730, 15544900933,
  15433673165, 15321873367, 15209497426, 15096541162, 14983000328, 14868870602, 14754140666, 14638812988, 14522883025, 14406346153,
  14289197667, 14171432781, 14053134395, 13934370881, 13814960896, 13694914046, 13574210047, 13452843392, 13330823862, 13208130363,
  13084757095, 12960793168, 12836137382, 12710783551, 12584725390, 12457956456, 12330470184, 12202259890, 12073335863, 11943673933,
  11813266970, 11682107649, 11550206516, 11417537881, 11284093945, 11149885407, 11014885319, 10879142863, 10742611170, 10605261973,
  10467086256, 10328074729, 10188217883, 10047526816, 9905970604, 9763538952, 9620221305, 9476006769, 9330906640, 9184886888,
  9037935641, 8890040694, 8741223771, 8591455703, 8440671089, 8288910457, 8136147313, 7982344522, 7827527919, 7671637321,
  7514708127, 7356665915, 7197531859, 7037277138, 6875880899, 6713327200, 6549591733, 6384648985, 6218480020, 6051061163,
  5882367871, 5712376373, 5541054310, 5368397592, 5194350831, 5018882137, 4841957886, 4663542272, 4483597023, 4302082274,
  4118954377, 3934167804, 3747673103, 3559428702, 3369362598, 3177412833, 2983512200, 2787586973, 2589556226, 2389331258,
  2186813183, 1981896049, 1774448284, 1564328327, 1351373307, 1135392616, 916162300, 693408550, 466796007, 235897042,
  0]

private def c171_out : List Nat :=
[0, 177553582, 354509650, 530868208, 706629259, 881792807, 1056358856, 1230327411, 1403698478, 1576472061,
  1748648167, 1920226801, 2091207970, 2261591680, 2431377937, 2600566748, 2769158119, 2937152058, 3104548571, 3271347664,
  3437549344, 3603153617, 3768160490, 3932569969, 4096382059, 4259596766, 4422214094, 4584234049, 4745656634, 4906481853,
  5066709709, 5226340204, 5385373340, 5543809118, 5701647538, 5858888600, 6015532301, 6171578639, 6327027610, 6481879209,
  6636133429, 6789790264, 6942849704, 7095311739, 7247176358, 7398443547, 7549113291, 7699185573, 7848660374, 7997537674,
  8145817450, 8293499677, 8440584328, 8587071373, 8732960781, 8878252517, 9022946544, 9167042822, 9310541308, 9453441956,
  9595744717, 9737449538, 9878556363, 10019065133, 10158975784, 10298288249, 10437002456, 10575118329, 10712635787, 10849554745,
  10985875113, 11121596795, 11256719689, 11391243689, 11525168682, 11658494549, 11791221163, 11923348390, 12054876090, 12185804113,
  12316132301, 12445860487, 12574988513, 12703516229, 12831443497, 12958770191, 13085496193, 13211621393, 13337145689, 13462068988,
  13586391204, 13710112259, 13833232082, 13955750609, 14077667784, 14198983558, 14319697889, 14439810741, 14559322085, 14678231898,
  14796540164, 14914246873, 15031352021, 15147855608, 15263757642, 15379058135, 15493757106, 15607854580, 15721350586, 15834245159,
  15946538337, 16058230165, 16169320692, 16279809970, 16389698057, 16498985014, 16607670906, 16715755802, 16823239775, 16930122901,
  17036405260, 17142086935, 17247168013, 17351648584, 17455528741, 17558808580, 17661488198, 17763567696, 17865047180, 17965926755,
  18066206529, 18165886612, 18264967115, 18363448152, 18461329838, 18558612290, 18655295626, 18751379966, 18846865430, 18941752139,
  19036040217, 19129729786, 19222820970, 19315313894, 19407208682, 19498505459, 19589204349, 19679305478, 19768808970, 19857714949,
  19946023539, 20033734863, 20120849044, 20207366203, 20293286461, 20378609937, 20463336749, 20547467014, 20631000846, 20713938359,
  20796279665, 20878024873, 20959174093, 21039727439, 21119685021, 21199046947, 21277813321, 21355984244, 21433559814, 21510540125,
  21586925267, 21662715329, 21737910395, 21812510546, 21886515857, 21959926399, 22032742238, 22104963434, 22176590042, 22247622113,
  22318059691, 22387902815, 22457151518, 22525805826, 22593865760, 22661331333, 22728202553, 22794479422, 22860161936, 22925250082,
  22989743840, 23053643182, 23116948072, 23179658466, 23241774311, 23303295545, 23364222097, 23424553887, 23484290825, 23543432812,
  23601979738, 23659931482, 23717287914, 23774048892, 23830214263, 23885783863, 23940757514, 23995135026, 24048916196, 24102100809,
  24154688636, 24206679434, 24258072944, 24308868894, 24359066996, 24408666946, 24457668423, 24506071091, 24553874594, 24601078559,
  24647682595, 24693686290, 24739089214, 24783890915, 24828090920, 24871688733, 24914683836, 24957075685, 24998863711, 25040047320,
  25080625889, 25120598766, 25159965271, 25198724690, 25236876278, 25274419254, 25311352800, 25347676060, 25383388136, 25418488087,
  25452974925, 25486847613, 25520105060, 25552746118, 25584769576, 25616174154, 25646958499, 25677121173, 25706660644, 25735575274,
  25763863292, 25791526106, 25818565104, 25844981656, 25870777473, 25895954418, 25920513788, 25944456863, 25967784881, 25990499085,
  26012600701, 26034090937, 26054970982, 26075241982, 26094905090, 26113961441, 26132412152, 26150258322, 26167501004, 26184141207,
  26200179976, 26215618390, 26230457402, 26244697920, 26258340942, 26271387421, 26283838319, 26295694719, 26306957488, 26317627447,
  26327705426, 26337192295, 26346088846, 26354395852, 26362114069, 26369244232, 26375787059, 26381743276, 26387113592, 26391898667,
  26396099139, 26399715660, 26402748861, 26405199416, 26407067917, 26408354841, 26409060709, 26409186022, 26408731809, 26407698073,
  26406085286, 26403893901, 26401124349, 26397777042, 26393852369, 26389350701, 26384272385, 26378617714, 26372386995, 26365580511,
  26358198526, 26350241281, 26341708995, 26332601828, 26322919955, 26312663528, 26301832677, 26290427508, 26278448066, 26265894412,
  26252766582, 26239064588, 26224788419, 26209938039, 26194513388, 26178514379, 26161940862, 26144792701, 26127069734, 26108771774,
  26089898606, 26070449990, 26050426170, 26029827791, 26008654432, 25986905731, 25964581209, 25941680359, 25918202733, 25894147763,
  25869514850, 25844303919, 25818514305, 25792145310, 25765196203, 25737666220, 25709554563, 25680860399, 25651582961, 25621721345,
  25591274610, 25560241778, 25528621938, 25496414035, 25463616974, 25430229729, 25396251123, 25361680272, 25326516025, 25290757070,
  25254402052, 25217449570, 25179898173, 25141746486, 25102992960, 25063635994, 25023673937, 24983105082, 24941927798, 24900140266,
  24857740607, 24814726882, 24771097291, 24726849872, 24681982294, 24636492476, 24590378195, 24543637022, 24496266694, 24448264610,
  24399628391, 24350355237, 24300442487, 24249887328, 24198686841, 24146838031, 24094337779, 24041182834, 23987369854, 23932895378,
  23877755821, 23821947481, 23765466487, 23708308969, 23650470753, 23591947506, 23532734721, 23472827709, 23412221584, 23350911257,
  23288891412, 23226156498, 23162700708, 23098518026, 23033602049, 22967946050, 22901542948, 22834385272, 22766465122, 22697774126,
  22628303381, 22558043417, 22486984051, 22415114331, 22342422416, 22268895420, 22194519224, 22119278188, 22043154805, 21966129167,
  21888177322, 21809839407, 21731113691, 21651998434, 21572553475, 21492806060, 21412661768, 21332118796, 21251171055, 21169820970,
  21088066682, 21005906311, 20923337956, 20840355310, 20756960824, 20673152537, 20588928468, 20504286615, 20419220432, 20333723290,
  20247802231, 20161464382, 20074689132, 19987469622, 19899822399, 19811740572, 19723226680, 19634302413, 19544931994, 19455108280,
  19364833763, 19274115870, 19182942396, 19091310912, 18999218948, 18906664027, 18813643629, 18720160309, 18626211517, 18531789500,
  18436891603, 18341520412, 18245673240, 18149358006, 18052561329, 17955264221, 17857474622, 17759189647, 17660499990, 17561231347,
  17461464001, 17361194937, 17260421100, 17159139391, 17057346669, 16955039750, 16852215403, 16748864451, 16644989477, 16540587110,
  16435653929, 16330186464, 16224181191, 16117628345, 16010530494, 15902883953, 15794684993, 15685929801, 15576608052, 15466722301,
  15356268579, 15245242827, 15133640932, 15021458714, 14908691925, 14795336245, 14681380355, 14566826723, 14451670806, 14335907980,
  14219533540, 14102542699, 13985018359, 13867028891, 13748392952, 13629120148, 13509190195, 13388597586, 13267352102, 13145432649,
  13022833427, 12899643546, 12775761806, 12651182020, 12525897905, 12399903016, 12273190790, 12145754542, 12017604561, 11888716677,
  11759083760, 11628698485, 11497571397, 11365676808, 11233006918, 11099572426, 10965346384, 10830377974, 10694620327, 10558045176,
  10420643505, 10282406024, 10143323224, 10003406203, 9862624037, 9720966431, 9578422830, 9434982340, 9290656257, 9145410551,
  8999233350, 8852112448, 8704069570, 8555075548, 8405064979, 8254078393, 8102089295, 7949060549, 7795017992, 7639901440,
  7483746292, 7326478126, 7168118116, 7008637441, 6848015248, 6686235595, 6523274174, 6359105471, 6193710552, 6027065741,
  5859146495, 5689929043, 5519381026, 5347498354, 5174225639, 4999530991, 4823380786, 4645739218, 4466568015, 4285827312,
  4103473461, 3919460933, 3733740278, 3546269923, 3356977864, 3165802145, 2972675558, 2777524377, 2580267676, 2380816754,
  2179072725, 1974929637, 1768255918, 1558910007, 1346729033, 1131522388, 913066118, 691086414, 465247916, 235122996,
  0]

private def c172_m0 : List Nat :=
[0, 175725695, 350859886, 525402597, 699353854, 872713682, 1045482106, 1217659151, 1389244843, 1560239207,
  1730642269, 1900454054, 2069674587, 2238303894, 2406341999, 2573788926, 2740644701, 2906909347, 3072582888, 3237665347,
  3402156748, 3566057113, 3729366463, 3892084820, 4054212205, 4215748638, 4376694137, 4537048722, 4696812410, 4855985217,
  5014567160, 5172558253, 5329958510, 5486767943, 5642986563, 5798614380, 5953651403, 6108097639, 6261953094, 6415217772,
  6567891675, 6719974803, 6871467156, 7022368731, 7172679522, 7322399523, 7471528724, 7620067114, 7768014678, 7915371401,
  8062137263, 8208312243, 8353896316, 8498889455, 8643291630, 8787102807, 8930322949, 9072952016, 9214989964, 9356436745,
  9497292308, 9637556597, 9777229553, 9916311111, 10054801202, 10192699753, 10330006684, 10466721912, 10602845347, 10738376894,
  10873316451, 11007663909, 11141419154, 11274582064, 11407152509, 11539130351, 11670515444, 11801307632, 11931506767, 12061112711,
  12190125335, 12318544516, 12446370144, 12573602118, 12700240347, 12826284745, 12951735236, 13076591750, 13200854224, 13324522602,
  13447596836, 13570076884, 13691962711, 13813254288, 13933951593, 14054054609, 14173563326, 14292477740, 14410797851, 14528523667,
  14645655200, 14762192468, 14878135493, 14993484303, 15108238932, 15222399418, 15335965805, 15448938140, 15561316475, 15673100867,
  15784291376, 15894888066, 16004891006, 16114300268, 16223115926, 16331338060, 16438966752, 16546002087, 16652444153, 16758293042,
  16863548848, 16968211668, 17072281603, 17175758754, 17278643226, 17380935125, 17482634562, 17583741648, 17684256495, 17784179218,
  17883509932, 17982248755, 18080395806, 18177951204, 18274915070, 18371287527, 18467068697, 18562258703, 18656857670, 18750865722,
  18844282984, 18937109581, 19029345638, 19120991280, 19212046631, 19302511817, 19392386961, 19481672186, 19570367615, 19658473370,
  19745989572, 19832916340, 19919253793, 20005002049, 20090161222, 20174731427, 20258712775, 20342105377, 20424909341, 20507124772,
  20588751777, 20669790466, 20750240945, 20830103317, 20909377682, 20988064136, 21066162772, 21143673679, 21220596941, 21296932643,
  21372680863, 21447841676, 21522415151, 21596401353, 21669800341, 21742612170, 21814836889, 21886474542, 21957525166, 22027988793,
  22097865450, 22167155156, 22235857924, 22303973762, 22371502669, 22438444640, 22504799663, 22570567718, 22635748778, 22700342807,
  22764349761, 22827769589, 22890602229, 22952847612, 23014505660, 23075576283, 23136059384, 23195954856, 23255262580, 23313982428,
  23372114262, 23429657932, 23486613276, 23542980121, 23598758282, 23653947561, 23708547748, 23762558618, 23815979935, 23868811447,
  23921052888, 23972703977, 24023764419, 24074233901, 24124112096, 24173398658, 24222093225, 24270195416, 24317704832, 24364621054,
  24410943644, 24456672143, 24501806071, 24546344926, 24590288182, 24633635289, 24676385672, 24718538729, 24760093832, 24801050323,
  24841407516, 24881164692, 24920321100, 24958875955, 24996828434, 25034177677, 25070922782, 25107062804, 25142596752, 25177523587,
  25211842215, 25245551486, 25278650188, 25311137042, 25343010693, 25374269705, 25404912549, 25434937588, 25464343057, 25493130324,
  25521300739, 25548855633, 25575796320, 25602124454, 25627841838, 25652949716, 25677449313, 25701341812, 25724628404, 25747310262,
  25769388540, 25790864376, 25811738864, 25832013105, 25851688183, 25870765165, 25889245099, 25907128989, 25924417795, 25941112512,
  25957214170, 25972723675, 25987641887, 26001969756, 26015708189, 26028858100, 26041420525, 26053396285, 26064786156, 26075590923,
  26085811411, 26095448367, 26104502522, 26112974586, 26120865252, 26128175194, 26134905097, 26141055627, 26146627402, 26151621019,
  26156037088, 26159876199, 26163138986, 26165826000, 26167937680, 26169474507, 26170436943, 26170825974, 26170641569, 26169884161,
  26168554166, 26166651977, 26164177968, 26161132493, 26157515885, 26153328457, 26148570465, 26143242180, 26137343851, 26130875706,
  26123837952, 26116230774, 26108054299, 26099308668, 26089994000, 26080110391, 26069657916, 26058636588, 26047046435, 26034887462,
  26022159651, 26008862959, 25994997319, 25980562641, 25965558809, 25949985643, 25933842977, 25917130621, 25899848359, 25881995948,
  25863573119, 25844580087, 25825017462, 25804884798, 25784181706, 25762907682, 25741062193, 25718644765, 25695654806, 25672091691,
  25647955319, 25623245001, 25597960014, 25572099606, 25545662989, 25518649342, 25491057811, 25462887607, 25434137803, 25404807438,
  25374895512, 25344401094, 25313323109, 25281660442, 25249412046, 25216576725, 25183153576, 25149141427, 25114538950, 25079344771,
  25043557472, 25007175586, 24970197720, 24932622309, 24894447737, 24855672337, 24816294387, 24776312242, 24735724068, 24694527972,
  24652722003, 24610304346, 24567273027, 24523625704, 24479360284, 24434474532, 24388966010, 24342832444, 24296071225, 24248679963,
  24200655850, 24151996217, 24102698244, 24052759006, 24002175501, 23950944605, 23899063062, 23846527526, 23793334532, 23739480493,
  23684961705, 23629774297, 23573914396, 23517377831, 23460160269, 23402257206, 23343663957, 23284375642, 23224387177, 23163693254,
  23102288330, 23040166609, 22977322085, 22913748369, 22849438750, 22784386163, 22718583157, 22652021854, 22584693905, 22516590436,
  22447702007, 22378018469, 22307528909, 22236221530, 22164083496, 22091100743, 22017257697, 21942536924, 21866918607, 21790378906,
  21713454840, 21636144705, 21558446769, 21480359292, 21401942113, 21323222477, 21244105964, 21164590771, 21084670809, 21004348504,
  20923621996, 20842489404, 20760948828, 20678993961, 20596627254, 20513846747, 20430650457, 20347036383, 20262997980, 20178528617,
  20093635338, 20008325269, 19922577798, 19836386067, 19749766624, 19662712576, 19575226463, 19487329975, 19398987336, 19310191402,
  19220944664, 19131254551, 19041108857, 18950505152, 18859440967, 18767913825, 18675921207, 18583465666, 18490544654, 18397150417,
  18303280299, 18208936888, 18114117495, 18018830041, 17923061143, 17826791814, 17730029994, 17632772799, 17535110921, 17436870057,
  17338130490, 17238889206, 17139143148, 17038889219, 16938124277, 16836845137, 16735048569, 16632725396, 16529878201, 16426503613,
  16322598211, 16218158525, 16113181031, 16007655964, 15901585892, 15794967130, 15687795949, 15580068537, 15471774567, 15362916595,
  15253490652, 15143492679, 15032918563, 14921764124, 14810025115, 14697697215, 14584769104, 14471243251, 14357115113, 14242380066,
  14127033405, 14011070344, 13894573783, 13777612095, 13660003935, 13541758910, 13422856736, 13303291906, 13183074201, 13062182527,
  12940611084, 12818448982, 12695595022, 12572043016, 12447786681, 12322819572, 12197135126, 12070726657, 11943604456, 11815744351,
  11687139213, 11557781717, 11427682409, 11296815599, 11165173488, 11032766775, 10899568512, 10765627881, 10630898013, 10495350642,
  10358976750, 10221767048, 10083712028, 9944822787, 9805068400, 9664438573, 9522922752, 9380510041, 9237211737, 9092993810,
  8947844388, 8801751266, 8654736168, 8506769925, 8357787136, 8207828329, 8056867010, 7904866044, 7751851266, 7597762493,
  7442635124, 7286394737, 7129062506, 6970609610, 6811015196, 6650263322, 6488329680, 6325188757, 6160821617, 5995204585,
  5828313118, 5660123446, 5490603208, 5319748315, 5147503379, 4973836510, 4798714084, 4622100295, 4443956871, 4264243947,
  4082917875, 3899933127, 3715240251, 3528797675, 3340533396, 3150385456, 2958286648, 2764163246, 2567934324, 2369511181,
  2168794931, 1965679622, 1760033683, 1551715551, 1340562356, 1126383490, 908954999, 688003075, 463192357, 234095217,
  0]

private def c172_out : List Nat :=
[0, 175720869, 350850250, 525388168, 699334648, 872689716, 1045453397, 1217625716, 1389206699, 1560196372,
  1730594759, 1900401887, 2069617780, 2238242464, 2406275963, 2573718303, 2740569507, 2906829600, 3072498606, 3237576549,
  3402063451, 3565959335, 3729264222, 3891978135, 4054101094, 4215633119, 4376574229, 4536924443, 4696683778, 4855852252,
  5014429880, 5172416676, 5329812655, 5486617829, 5642832209, 5798455806, 5953488628, 6107930682, 6261781974, 6415042508,
  6567712286, 6719791309, 6871279576, 7022177085, 7172483830, 7322199804, 7471324998, 7619859400, 7767802997, 7915155772,
  8061917706, 8208088778, 8353668963, 8498658234, 8643056561, 8786863910, 8930080245, 9072705525, 9214739706, 9356182741,
  9497034579, 9637295163, 9776964434, 9916042328, 10054528776, 10192423704, 10329727034, 10466438681, 10602558556, 10738086564,
  10873022602, 11007366563, 11141118332, 11274277787, 11406844798, 11538819227, 11670200928, 11800989745, 11931185531, 12060788147,
  12189797464, 12318213360, 12446035724, 12573264456, 12699899463, 12825940661, 12951387973, 13076241330, 13200500668, 13324165932,
  13447237074, 13569714052, 13691596830, 13812885380, 13933579679, 14053679711, 14173185466, 14292096939, 14410414131, 14528137050,
  14645265708, 14761800122, 14877740315, 14993086315, 15107838156, 15221995876, 15335559518, 15448529130, 15560904764, 15672686477,
  15783874329, 15894468384, 16004468711, 16113875381, 16222688470, 16330908056, 16438534222, 16545567053, 16652006637, 16757853066,
  16863106433, 16967766837, 17071834377, 17175309155, 17278191276, 17380480846, 17482177976, 17583282776, 17683795360, 17783715841,
  17883044335, 17981780960, 18079925834, 18177479077, 18274440810, 18370811155, 18466590235, 18561778173, 18656375094, 18750381121,
  18843796380, 18936620996, 19028855093, 19120498797, 19211552232, 19302015523, 19391888794, 19481172168, 19569865767, 19657969714,
  19745484129, 19832409132, 19918744842, 20004491375, 20089648847, 20174217372, 20258197062, 20341588027, 20424390375, 20506604212,
  20588229644, 20669266781, 20749715729, 20829576592, 20908849469, 20987534456, 21065631646, 21143141128, 21220062987, 21296397306,
  21372144164, 21447303636, 21521875791, 21595860694, 21669258404, 21742068976, 21814292459, 21885928896, 21956978325, 22027440778,
  22097316281, 22166604854, 22235306510, 22303421256, 22370949092, 22437890012, 22504244005, 22570011051, 22635191122, 22699784182,
  22763790188, 22827209088, 22890040821, 22952285317, 23013942497, 23075012273, 23135494547, 23195389212, 23254696150, 23313415231,
  23371546318, 23429089261, 23486043898, 23542410056, 23598187550, 23653376182, 23707975741, 23761986004, 23815406733, 23868237676,
  23920478568, 23972129128, 24023189060, 24073658052, 24123535776, 24172821886, 24221516020, 24269617798, 24317126820, 24364042667,
  24410364901, 24456093064, 24501226675, 24545765232, 24589708209, 24633055056, 24675805198, 24717958033, 24759512933, 24800469240,
  24840826267, 24880583296, 24919739576, 24958294321, 24996246709, 25033595879, 25070340930, 25106480916, 25142014847, 25176941683,
  25211260330, 25244969639, 25278068397, 25310555325, 25342429068, 25373688190, 25404331162, 25434356347, 25463761981, 25492549430,
  25520720045, 25548275157, 25575216079, 25601544466, 25627262120, 25652370285, 25676870186, 25700763007, 25724049937, 25746732150,
  25768810800, 25790287024, 25811161916, 25831436578, 25851112094, 25870189530, 25888669934, 25906554310, 25923843618, 25940538853,
  25956641045, 25972151100, 25987069877, 26001398327, 26015137356, 26028287878, 26040850929, 26052827331, 26064217859, 26075023298,
  26085244472, 26094882130, 26103937001, 26112409796, 26120301208, 26127611910, 26134342588, 26140493907, 26146066484, 26151060918,
  26155477818, 26159317774, 26162581420, 26165269307, 26167381873, 26168919600, 26169882949, 26170272907, 26170089442, 26169332988,
  26168003960, 26166102751, 26163629736, 26160585268, 26156969680, 26152783284, 26148026337, 26142699109, 26136801850, 26130334788,
  26123298130, 26115692060, 26107516705, 26098772206, 26089458683, 26079576231, 26069124925, 26058104778, 26046515818, 26034358050,
  26021631455, 26008335991, 25994471591, 25980038165, 25965035596, 25949463704, 25933322324, 25916611266, 25899330312, 25881479221,
  25863057723, 25844066033, 25824504761, 25804373461, 25783671744, 25762399106, 25740555013, 25718138992, 25695150450, 25671588763,
  25647453830, 25622744961, 25597461434, 25571602495, 25545167358, 25518155202, 25490565172, 25462396478, 25433648194, 25404319359,
  25374408974, 25343916107, 25312839682, 25281178584, 25248931768, 25216098036, 25182676485, 25148665944, 25114065084, 25078872532,
  25043086869, 25006706628, 24969730417, 24932156670, 24893983771, 24855210053, 24815833794, 24775853349, 24735266884, 24694072506,
  24652268264, 24609852342, 24566822767, 24523177197, 24478913538, 24434029556, 24388522812, 24342391033, 24295631609, 24248242151,
  24200219850, 24151562038, 24102265894, 24052328493, 24001746833, 23950517790, 23898638108, 23846104441, 23792913324, 23739061170,
  23684544275, 23629358767, 23573500775, 23516966126, 23459750487, 23401849355, 23343258045, 23283971677, 23223985166, 23163293204,
  23101890249, 23039770504, 22976927963, 22913356238, 22849048616, 22783998034, 22718197040, 22651637756, 22584311833, 22516210397,
  22447324008, 22377642517, 22307155011, 22235849693, 22163713726, 22090733047, 22016892082, 21942173397, 21866557175, 21790019575,
  21713097610, 21635789576, 21558093741, 21480008365, 21401593287, 21322875753, 21243761341, 21164248249, 21084330389, 21004010185,
  20923285778, 20842155287, 20760616813, 20678664048, 20596299443, 20513521037, 20430326848, 20346714875, 20262678573, 20178211312,
  20093320134, 20008012166, 19922266797, 19836077168, 19749459826, 19662407880, 19574923869, 19487029482, 19398688944, 19309895111,
  19220650475, 19130962463, 19040818870, 18950217266, 18859155183, 18767630143, 18675639626, 18583186187, 18490267276, 18396875140,
  18303007123, 18208665813, 18113848521, 18018563168, 17922796371, 17826529144, 17729769425, 17632514331, 17534854554, 17436615791,
  17337878326, 17238639143, 17138895187, 17038643359, 16937880518, 16836603479, 16734809013, 16632487941, 16529642848, 16426270362,
  16322367062, 16217929477, 16112954085, 16007431119, 15901363149, 15794746489, 15687577409, 15579852098, 15471560230, 15362704359,
  15253280518, 15143284646, 15032712631, 14921560294, 14809823386, 14697497587, 14584571578, 14471047827, 14356921791, 14242188846,
  14126844287, 14010883327, 13894388867, 13777429280, 13659823221, 13541580298, 13422680225, 13303117496, 13182901892, 13062012319,
  12940442977, 12818282976, 12695431117, 12571881212, 12447626978, 12322661970, 12196979625, 12070573258, 11943453158, 11815595155,
  11686992118, 11557636723, 11427539516, 11296674808, 11165034799, 11032630188, 10899434026, 10765495497, 10630767731, 10495222461,
  10358850670, 10221643069, 10083590150, 9944703010, 9804950725, 9664323000, 9522809280, 9380398670, 9237102467, 9092886642,
  8947739322, 8801648301, 8654635304, 8506671162, 8357690474, 8207733768, 8056774551, 7904775686, 7751763010, 7597676339,
  7442551071, 7286312786, 7128982657, 6970531863, 6810939550, 6650189777, 6488258236, 6325119414, 6160754375, 5995139444,
  5828250079, 5660062508, 5490544371, 5319691579, 5147448744, 4973783977, 4798663652, 4622051965, 4443910642, 4264199819,
  4082875848, 3899893201, 3715202427, 3528761953, 3340499775, 3150353937, 2958257231, 2764135931, 2567909111, 2369488070,
  2168773921, 1965660713, 1760016875, 1551700844, 1340549750, 1126372985, 908946595, 687996772, 463188155, 234093116,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 590 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 460 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 101202048 101986560 1000000 tailC_130_1024 460 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 312860660328 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    312860660328 * 784512 ^ 100 ≤ 10 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 10 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 590, (runPrimalTours 590 130 1024 100 (gsInitList180 590)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 590) (b := 130) (epsP := 1024) (s_sub_b := 460) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 101202048) (bp := 101986560) (p := 784512) (q := 1000000)
    (D := 1000000000) (A := 312860660328) (B := 10) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 590 169 44000 1 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 421) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 590 170 44000 7 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 420) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 590 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 419) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 590 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 418) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 590 172 44000 6 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 418) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 590 172 44000 20 c171_out = c172_out := by
  have ha0 : runPrimalTours 590 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 590 172 44000 20 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 590 172 44000 t c171_out) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 590 172 44000 14 6 c171_out).trans
        ((congrArg (runPrimalTours 590 172 44000 6) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 590 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 590 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 175720584 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 590 W14_D_FIN W14_EPS_172 (runCone 590 w14OuterCone c172_out) = 175720584 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 175720584 D24 (1880828 * 1880828) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 590 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 590 590 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 590 590 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 590, (gsSchedUQ24_180 590 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 590 w14OuterStages = (runPrimalTours 590 172 W14_EPS_172 20 (runPrimalTours 590 171 W14_EPS_172 2 (runPrimalTours 590 170 W14_EPS_172 7 (runPrimalTours 590 169 W14_EPS_172 1 (runPrimalTours 590 130 W14_EPS_PRE 100 (gsInitList180 590)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 590 w14OuterStages = (runPrimalTours 590 172 44000 20 (runPrimalTours 590 171 44000 2 (runPrimalTours 590 170 44000 7 (runPrimalTours 590 169 44000 1 (runPrimalTours 590 130 1024 100 (gsInitList180 590)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 590, (runPrimalTours 590 169 44000 1 (runPrimalTours 590 130 1024 100 (gsInitList180 590))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h_stage0_le r hr
  have h2 : ∀ r ≤ 590, (runPrimalTours 590 170 44000 7 (runPrimalTours 590 169 44000 1 (runPrimalTours 590 130 1024 100 (gsInitList180 590)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h1 r hr
  have h3 : ∀ r ≤ 590, (runPrimalTours 590 171 44000 2 (runPrimalTours 590 170 44000 7 (runPrimalTours 590 169 44000 1 (runPrimalTours 590 130 1024 100 (gsInitList180 590))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 590 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 590) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 590) (le_refl 590)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 590) (le_refl 590)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 175720584 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 590 W14_D_FIN W14_EPS_172
            (runCone 590 w14OuterCone (gsSchedUQ24_180 590 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 590 W14_D_FIN W14_EPS_172 (runCone 590 w14OuterCone c172_out) := hmono_n
      _ = 175720584 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((175720584 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1880828 * 1880828 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
