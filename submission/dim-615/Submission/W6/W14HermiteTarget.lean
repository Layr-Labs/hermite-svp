import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 615` Hermite Multiplier (`gamma = 2340687 / 10000 = 234.068700`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 169x4 -> 170x3 -> 171x4 -> 172x18` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `183059429` (`gamma_exact = 234.064360 <= 234.068700`).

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
def W14_GAMMA_NUM : Nat := 2340687
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 169 4 W14_EPS_172
  , .primal 170 3 W14_EPS_172
  , .primal 171 4 W14_EPS_172
  , .primal 172 18 W14_EPS_172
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
[0, 1550895232, 3096738688, 4637530368, 6173270272, 7703958400, 9229594752, 10750179328, 12265712128, 13776193152,
  15281622400, 16781999872, 18277325568, 19767599488, 21252821632, 22732992000, 24208110592, 25678177408, 27143192448, 28603155712,
  30058067200, 31507926912, 32952734848, 34392491008, 35827195392, 37256848000, 38681448832, 40100997888, 41515495168, 42924940672,
  44329334400, 45728676352, 47122966528, 48512204928, 49896391552, 51275526400, 52649609472, 54018640768, 55382620288, 56741548032,
  58095424000, 59444248192, 60788020608, 62126741248, 63460410112, 64789027200, 66112592512, 67431106048, 68744567808, 70052977792,
  71356336000, 72654642432, 73947897088, 75236099968, 76519251072, 77797350400, 79070397952, 80338393728, 81601337728, 82859229952,
  84112070400, 85359859072, 86602595968, 87840281088, 89072914432, 90300496000, 91523025792, 92740503808, 93952930048, 95160304512,
  96362627200, 97559898112, 98752117248, 99939284608, 101121400192, 102298464000, 103470476032, 104637436288, 105799344768, 106956201472,
  108108006400, 109254759552, 110396460928, 111533110528, 112664708352, 113791254400, 114912748672, 116029191168, 117140581888, 118246920832,
  119348208000, 120444443392, 121535627008, 122621758848, 123702838912, 124778867200, 125849843712, 126915768448, 127976641408, 129032462592,
  130083232000, 131128949632, 132169615488, 133205229568, 134235791872, 135261302400, 136281761152, 137297168128, 138307523328, 139312826752,
  140313078400, 141308278272, 142298426368, 143283522688, 144263567232, 145238560000, 146208500992, 147173390208, 148133227648, 149088013312,
  150037747200, 150982429312, 151922059648, 152856638208, 153786164992, 154710640000, 155630063232, 156544434688, 157453754368, 158358022272,
  159257238400, 160151402752, 161040515328, 161924576128, 162803585152, 163677542400, 164546447872, 165410301568, 166269103488, 167122853632,
  167971552000, 168815198592, 169653793408, 170487336448, 171315827712, 172139267200, 172957654912, 173770990848, 174579275008, 175382507392,
  176180688000, 176973816832, 177761893888, 178544919168, 179322892672, 180095814400, 180863684352, 181626502528, 182384268928, 183136983552,
  183884646400, 184627257472, 185364816768, 186097324288, 186824780032, 187547184000, 188264536192, 188976836608, 189684085248, 190386282112,
  191083427200, 191775520512, 192462562048, 193144551808, 193821489792, 194493376000, 195160210432, 195821993088, 196478723968, 197130403072,
  197777030400, 198418605952, 199055129728, 199686601728, 200313021952, 200934390400, 201550707072, 202161971968, 202768185088, 203369346432,
  203965456000, 204556513792, 205142519808, 205723474048, 206299376512, 206870227200, 207436026112, 207996773248, 208552468608, 209103112192,
  209648704000, 210189244032, 210724732288, 211255168768, 211780553472, 212300886400, 212816167552, 213326396928, 213831574528, 214331700352,
  214826774400, 215316796672, 215801767168, 216281685888, 216756552832, 217226368000, 217691131392, 218150843008, 218605502848, 219055110912,
  219499667200, 219939171712, 220373624448, 220803025408, 221227374592, 221646672000, 222060917632, 222470111488, 222874253568, 223273343872,
  223667382400, 224056369152, 224440304128, 224819187328, 225193018752, 225561798400, 225925526272, 226284202368, 226637826688, 226986399232,
  227329920000, 227668388992, 228001806208, 228330171648, 228653485312, 228971747200, 229284957312, 229593115648, 229896222208, 230194276992,
  230487280000, 230775231232, 231058130688, 231335978368, 231608774272, 231876518400, 232139210752, 232396851328, 232649440128, 232896977152,
  233139462400, 233376895872, 233609277568, 233836607488, 234058885632, 234276112000, 234488286592, 234695409408, 234897480448, 235094499712,
  235286467200, 235473382912, 235655246848, 235832059008, 236003819392, 236170528000, 236332184832, 236488789888, 236640343168, 236786844672,
  236928294400, 237064692352, 237196038528, 237322332928, 237443575552, 237559766400, 237670905472, 237776992768, 237878028288, 237974012032,
  238064944000, 238150824192, 238231652608, 238307429248, 238378154112, 238443827200, 238504448512, 238560018048, 238610535808, 238656001792,
  238696416000, 238731778432, 238762089088, 238787347968, 238807555072, 238822710400, 238832813952, 238837865728, 238837865728, 238832813952,
  238822710400, 238807555072, 238787347968, 238762089088, 238731778432, 238696416000, 238656001792, 238610535808, 238560018048, 238504448512,
  238443827200, 238378154112, 238307429248, 238231652608, 238150824192, 238064944000, 237974012032, 237878028288, 237776992768, 237670905472,
  237559766400, 237443575552, 237322332928, 237196038528, 237064692352, 236928294400, 236786844672, 236640343168, 236488789888, 236332184832,
  236170528000, 236003819392, 235832059008, 235655246848, 235473382912, 235286467200, 235094499712, 234897480448, 234695409408, 234488286592,
  234276112000, 234058885632, 233836607488, 233609277568, 233376895872, 233139462400, 232896977152, 232649440128, 232396851328, 232139210752,
  231876518400, 231608774272, 231335978368, 231058130688, 230775231232, 230487280000, 230194276992, 229896222208, 229593115648, 229284957312,
  228971747200, 228653485312, 228330171648, 228001806208, 227668388992, 227329920000, 226986399232, 226637826688, 226284202368, 225925526272,
  225561798400, 225193018752, 224819187328, 224440304128, 224056369152, 223667382400, 223273343872, 222874253568, 222470111488, 222060917632,
  221646672000, 221227374592, 220803025408, 220373624448, 219939171712, 219499667200, 219055110912, 218605502848, 218150843008, 217691131392,
  217226368000, 216756552832, 216281685888, 215801767168, 215316796672, 214826774400, 214331700352, 213831574528, 213326396928, 212816167552,
  212300886400, 211780553472, 211255168768, 210724732288, 210189244032, 209648704000, 209103112192, 208552468608, 207996773248, 207436026112,
  206870227200, 206299376512, 205723474048, 205142519808, 204556513792, 203965456000, 203369346432, 202768185088, 202161971968, 201550707072,
  200934390400, 200313021952, 199686601728, 199055129728, 198418605952, 197777030400, 197130403072, 196478723968, 195821993088, 195160210432,
  194493376000, 193821489792, 193144551808, 192462562048, 191775520512, 191083427200, 190386282112, 189684085248, 188976836608, 188264536192,
  187547184000, 186824780032, 186097324288, 185364816768, 184627257472, 183884646400, 183136983552, 182384268928, 181626502528, 180863684352,
  180095814400, 179322892672, 178544919168, 177761893888, 176973816832, 176180688000, 175382507392, 174579275008, 173770990848, 172957654912,
  172139267200, 171315827712, 170487336448, 169653793408, 168815198592, 167971552000, 167122853632, 166269103488, 165410301568, 164546447872,
  163677542400, 162803585152, 161924576128, 161040515328, 160151402752, 159257238400, 158358022272, 157453754368, 156544434688, 155630063232,
  154710640000, 153786164992, 152856638208, 151922059648, 150982429312, 150037747200, 149088013312, 148133227648, 147173390208, 146208500992,
  145238560000, 144263567232, 143283522688, 142298426368, 141308278272, 140313078400, 139312826752, 138307523328, 137297168128, 136281761152,
  135261302400, 134235791872, 133205229568, 132169615488, 131128949632, 130083232000, 129032462592, 127976641408, 126915768448, 125849843712,
  124778867200, 123702838912, 122621758848, 121535627008, 120444443392, 119348208000, 118246920832, 117140581888, 116029191168, 114912748672,
  113791254400, 112664708352, 111533110528, 110396460928, 109254759552, 108108006400, 106956201472, 105799344768, 104637436288, 103470476032,
  102298464000, 101121400192, 99939284608, 98752117248, 97559898112, 96362627200, 95160304512, 93952930048, 92740503808, 91523025792,
  90300496000, 89072914432, 87840281088, 86602595968, 85359859072, 84112070400, 82859229952, 81601337728, 80338393728, 79070397952,
  77797350400, 76519251072, 75236099968, 73947897088, 72654642432, 71356336000, 70052977792, 68744567808, 67431106048, 66112592512,
  64789027200, 63460410112, 62126741248, 60788020608, 59444248192, 58095424000, 56741548032, 55382620288, 54018640768, 52649609472,
  51275526400, 49896391552, 48512204928, 47122966528, 45728676352, 44329334400, 42924940672, 41515495168, 40100997888, 38681448832,
  37256848000, 35827195392, 34392491008, 32952734848, 31507926912, 30058067200, 28603155712, 27143192448, 25678177408, 24208110592,
  22732992000, 21252821632, 19767599488, 18277325568, 16781999872, 15281622400, 13776193152, 12265712128, 10750179328, 9229594752,
  7703958400, 6173270272, 4637530368, 3096738688, 1550895232, 0]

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
[0, 221816634, 442913753, 663291353, 882949431, 1101887984, 1320107008, 1537606500, 1754386457, 1970446876,
  2185787753, 2400409085, 2614310869, 2827493102, 3039955781, 3251698903, 3462722466, 3673026466, 3882610901, 4091475769,
  4299621068, 4507046795, 4713752948, 4919739526, 5125006527, 5329553949, 5533381792, 5736490054, 5938878734, 6140547832,
  6341497348, 6541727281, 6741237632, 6940028401, 7138099589, 7335451197, 7532083225, 7727995676, 7923188551, 8117661851,
  8311415580, 8504449739, 8696764332, 8888359362, 9079234832, 9269390746, 9458827107, 9647543920, 9835541190, 10022818921,
  10209377118, 10395215787, 10580334933, 10764734562, 10948414680, 11131375293, 11313616407, 11495138030, 11675940168, 11856022829,
  12035386019, 12214029746, 12391954018, 12569158842, 12745644227, 12921410180, 13096456709, 13270783822, 13444391528, 13617279834,
  13789448748, 13960898279, 14131628434, 14301639222, 14470930650, 14639502725, 14807355455, 14974488848, 15140902910, 15306597647,
  15471573066, 15635829173, 15799365973, 15962183471, 16124281671, 16285660577, 16446320193, 16606260520, 16765481561, 16923983316,
  17081765785, 17238828967, 17395172860, 17550797461, 17705702765, 17859888767, 18013355459, 18166102833, 18318130879, 18469439584,
  18620028935, 18769898917, 18919049513, 19067480706, 19215192477, 19362184807, 19508457676, 19654011062, 19798844944, 19942959301,
  20086354110, 20229029348, 20370984994, 20512221025, 20652737418, 20792534151, 20931611202, 21069968550, 21207606174, 21344524053,
  21480722167, 21616200497, 21750959024, 21884997730, 22018316599, 22150915614, 22282794760, 22413954024, 22544393392, 22674112852,
  22803112394, 22931392008, 23058951686, 23185791421, 23311911207, 23437311040, 23561990917, 23685950836, 23809190797, 23931710801,
  24053510850, 24174590949, 24294951103, 24414591319, 24533511606, 24651711974, 24769192434, 24885953000, 25001993687, 25117314511,
  25231915489, 25345796640, 25458957985, 25571399546, 25683121346, 25794123410, 25904405763, 26013968433, 26122811447, 26230934836,
  26338338629, 26445022859, 26550987558, 26656232759, 26760758497, 26864564808, 26967651727, 27070019291, 27171667538, 27272596506,
  27372806233, 27472296759, 27571068123, 27669120364, 27766453522, 27863067638, 27958962751, 28054138901, 28148596127, 28242334469,
  28335353966, 28427654656, 28519236577, 28610099766, 28700244260, 28789670093, 28878377300, 28966365914, 29053635966, 29140187486,
  29226020502, 29311135041, 29395531128, 29479208785, 29562168032, 29644408887, 29725931365, 29806735478, 29886821235, 29966188642,
  30044837702, 30122768413, 30199980771, 30276474767, 30352250388, 30427307616, 30501646428, 30575266796, 30648168687, 30720352063,
  30791816878, 30862563082, 30932590617, 31001899418, 31070489413, 31138360522, 31205512656, 31271945719, 31337659604, 31402654195,
  31466929366, 31530484980, 31593320888, 31655436929, 31716832927, 31777508695, 31837464028, 31896698706, 31955212490, 32013005161,
  32070076516, 32126426371, 32182054557, 32236960922, 32291145329, 32344607662, 32397347816, 32449365700, 32500661238, 32551234368,
  32601085041, 32650213222, 32698618889, 32746302032, 32793262653, 32839500765, 32885016394, 32929809575, 32973880356, 33017228793,
  33059854952, 33101758909, 33142940750, 33183400568, 33223138465, 33262154551, 33300448943, 33338021766, 33374873152, 33411003240,
  33446412174, 33481100104, 33515067186, 33548313582, 33580839457, 33612644981, 33643730328, 33674095676, 33703741207, 33732667110,
  33760873588, 33788360844, 33815129082, 33841178508, 33866509328, 33891121748, 33915015975, 33938192213, 33960650672, 33982391560,
  34003415083, 34023721444, 34043310844, 34062183481, 34080339550, 34097779242, 34114502744, 34130510239, 34145801905, 34160377916,
  34174238440, 34187383639, 34199813669, 34211528681, 34222528820, 34232814225, 34242385027, 34251241349, 34259383304, 34266810996,
  34273524521, 34279523964, 34284809398, 34289380887, 34293238482, 34296382224, 34298812140, 34300528244, 34301530536, 34301819005,
  34301393626, 34300254355, 34298401135, 34295833892, 34292552533, 34288556951, 34283847017, 34278422587, 34272283494, 34265429552,
  34257860555, 34249576273, 34240576454, 34230860823, 34220429080, 34209280899, 34197415928, 34184833788, 34171534070, 34157516336,
  34142780119, 34127324918, 34111150200, 34094255395, 34076639897, 34058303061, 34039244202, 34019462594, 33998957466, 33977728000,
  33955773331, 33933092542, 33909684663, 33885548664, 33860683457, 33835087888, 33808760734, 33781700699, 33753906409, 33725376405,
  33696109135, 33666102948, 33635356084, 33603866660, 33571632660, 33538651914, 33504922078, 33470440598, 33435209596, 33399231240,
  33362507578, 33325040497, 33286831929, 33247883770, 33208198599, 33167777635, 33126622703, 33084735593, 33042118058, 32998771811,
  32954698531, 32909899857, 32864377392, 32818132656, 32771167176, 32723482443, 32675079910, 32625960991, 32576127063, 32525579416,
  32474319352, 32422348133, 32369666984, 32316277090, 32262179548, 32207375466, 32151865913, 32095651919, 32038734474, 31981114529,
  31922792994, 31863770740, 31804048544, 31743627195, 31682507441, 31620689990, 31558175508, 31494964619, 31431058580, 31366459164,
  31301166735, 31235181729, 31168504423, 31101135049, 31033073912, 30964321153, 30894876867, 30824741834, 30753916050, 30682399463,
  30610191973, 30537293432, 30463703642, 30389422355, 30314449405, 30238784441, 30162427059, 30085376804, 30007633303, 29929195990,
  29850064244, 29770237529, 29689715108, 29608496627, 29526581374, 29443968426, 29360656798, 29276645440, 29191933238, 29106519171,
  29020401990, 28933580374, 28846052933, 28757818204, 28668874821, 28579221168, 28488855549, 28397776188, 28305981491, 28213469650,
  28120238369, 28026285682, 27931609434, 27836207201, 27740076776, 27643215508, 27545621037, 27447290450, 27348221018, 27248409814,
  27147853771, 27046549725, 26944494348, 26841684143, 26738115494, 26633784630, 26528687623, 26422820390, 26316178633, 26208758054,
  26100553964, 25991561465, 25881775439, 25771190531, 25659801134, 25547601379, 25434585106, 25320745853, 25206076829, 25090570976,
  24974220738, 24857018140, 24738954755, 24620021654, 24500209356, 24379507773, 24257906137, 24135392950, 24011955794, 23887581262,
  23762254804, 23635960524, 23508680935, 23380396596, 23251085663, 23120723225, 22989279585, 22857360297, 22724973283, 22592105164,
  22458736956, 22324876600, 22190521215, 22055761497, 21920423145, 21784586446, 21648248387, 21511405916, 21374055937, 21236195313,
  21097820861, 20958929356, 20819511622, 20679570247, 20539101862, 20398103051, 20256570346, 20114500228, 19971882934, 19828721037,
  19685010855, 19540748664, 19395930654, 19250546504, 19104598773, 18958083497, 18810996621, 18663334036, 18515091566, 18366264969,
  18216849928, 18066835129, 17916223046, 17765009140, 17613188792, 17460757302, 17307709889, 17154129459, 17000084390, 16845393344,
  16690065933, 16534081878, 16377435678, 16220137121, 16062165119, 15903513879, 15744272517, 15584339841, 15423709670, 15262375728,
  15100331577, 14937570662, 14774086305, 14609888805, 14444953998, 14279274763, 14112843784, 13945671616, 13777732578, 13609018881,
  13439541233, 13269272696, 13098262463, 12926463674, 12753848075, 12580406660, 12406130151, 12231009052, 12055054473, 11878235503,
  11700541860, 11521963004, 11342488054, 11162128322, 10980849794, 10798640613, 10615488591, 10431415470, 10246392100, 10060353098,
  9873339012, 9685323370, 9496269057, 9306201932, 9115061835, 8922884190, 8729594602, 8535214271, 8339714407, 8143074186,
  7945277698, 7746300670, 7546117625, 7344709665, 7142053156, 6938123599, 6732897269, 6526341855, 6318453321, 6109176336,
  5898479071, 5686327968, 5472687292, 5257518850, 5040782861, 4822435770, 4602432152, 4380722668, 4157265872, 3931989900,
  3704832954, 3475728005, 3244601531, 3011372843, 2775953515, 2538244987, 2298141698, 2055512553, 1810216587, 1562091698,
  1310948300, 1056563872, 798666754, 536925168, 270918647, 0]

private def eVec130 : List Nat :=
[0, 7080728, 14144938, 21192474, 28223183, 35236912, 42233509, 49212822, 56174702, 63118999,
  70045564, 76954248, 83844905, 90717389, 97571554, 104407255, 111224349, 118022692, 124802144, 131562561,
  138303805, 145025736, 151728214, 158411102, 165074263, 171717562, 178340862, 184944029, 191526931, 198089434,
  204631406, 211152717, 217653236, 224132835, 230591385, 237028759, 243444831, 249839474, 256212563, 262563976,
  268893589, 275201280, 281486928, 287750412, 293991613, 300210413, 306406693, 312580338, 318731230, 324859256,
  330964301, 337046252, 343104996, 349140423, 355152421, 361140881, 367105695, 373046754, 378963952, 384857183,
  390726341, 396571322, 402392023, 408188342, 413960177, 419707427, 425429992, 431127775, 436800676, 442448599,
  448071448, 453669127, 459241542, 464788600, 470310207, 475806274, 481276707, 486721419, 492140319, 497533320,
  502900335, 508241277, 513556060, 518844601, 524106816, 529342621, 534551936, 539734678, 544890769, 550020128,
  555122679, 560198342, 565247042, 570268702, 575263249, 580230608, 585170706, 590083471, 594968832, 599826718,
  604657060, 609459790, 614234838, 618982139, 623701626, 628393235, 633056901, 637692561, 642300153, 646879614,
  651430885, 655953906, 660448618, 664914964, 669352886, 673762329, 678143237, 682495557, 686819235, 691114220,
  695380459, 699617902, 703826501, 708006206, 712156970, 716278746, 720371489, 724435154, 728469697, 732475075,
  736451246, 740398170, 744315805, 748204113, 752063056, 755892597, 759692698, 763463325, 767204443, 770916018,
  774598018, 778250411, 781873166, 785466253, 789029644, 792563309, 796067222, 799541356, 802985687, 806400189,
  809784839, 813139615, 816464494, 819759455, 823024479, 826259546, 829464639, 832639739, 835784830, 838899897,
  841984925, 845039899, 848064807, 851059637, 854024376, 856959016, 859863545, 862737956, 865582239, 868396389,
  871180398, 873934262, 876657975, 879351533, 882014934, 884648176, 887251256, 889824174, 892366931, 894879527,
  897361964, 899814244, 902236371, 904628348, 906990182, 909321876, 911623438, 913894874, 916136193, 918347403,
  920528513, 922679533, 924800474, 926891348, 928952166, 930982942, 932983689, 934954422, 936895156, 938805906,
  940686688, 942537521, 944358421, 946149408, 947910499, 949641716, 951343078, 953014607, 954656323, 956268251,
  957850412, 959402831, 960925531, 962418537, 963881876, 965315573, 966719655, 968094149, 969439083, 970754486,
  972040387, 973296815, 974523801, 975721376, 976889571, 978028418, 979137950, 980218199, 981269199, 982290986,
  983283594, 984247062, 985181428, 986086731, 986963012, 987810312, 988628675, 989418143, 990178763, 990910580,
  991613640, 992287992, 992933685, 993550768, 994139292, 994699309, 995230870, 995734031, 996208844, 996655365,
  997073651, 997463757, 997825741, 998159661, 998465578, 998743550, 998993638, 999215904, 999410409, 999577216,
  999716389, 999827991, 999912088, 999968744, 999998026, 1000000000, 999974734, 999922294, 999842750, 999736170,
  999602624, 999442182, 999254914, 999040891, 998800184, 998532866, 998239009, 997918686, 997571970, 997198935,
  996799656, 996374206, 995922660, 995445095, 994941587, 994412210, 993857042, 993276159, 992669640, 992037561,
  991380000, 990697036, 989988747, 989255211, 988496509, 987712719, 986903921, 986070194, 985211620, 984328278,
  983420249, 982487614, 981530453, 980548849, 979542883, 978512636, 977458190, 976379627, 975277029, 974150480,
  973000060, 971825854, 970627943, 969406411, 968161341, 966892815, 965600918, 964285733, 962947342, 961585831,
  960201282, 958793778, 957363405, 955910246, 954434385, 952935906, 951414893, 949871429, 948305601, 946717490,
  945107183, 943474762, 941820312, 940143918, 938445664, 936725634, 934983912, 933220583, 931435730, 929629439,
  927801793, 925952877, 924082774, 922191569, 920279346, 918346189, 916392182, 914417408, 912421953, 910405899,
  908369330, 906312330, 904234983, 902137372, 900019581, 897881692, 895723790, 893545957, 891348347, 889131112,
  886894402, 884638368, 882363159, 880068921, 877755801, 875423945, 873073496, 870704598, 868317392, 865912019,
  863488620, 861047332, 858588293, 856111640, 853617509, 851106033, 848577347, 846031582, 843468870, 840889342,
  838293126, 835680351, 833051145, 830405633, 827743942, 825066195, 822372517, 819663029, 816937853, 814197111,
  811440922, 808669404, 805882675, 803080854, 800264054, 797432393, 794585984, 791724940, 788849375, 785959399,
  783055125, 780136661, 777204116, 774257600, 771297220, 768323082, 765335292, 762333955, 759319176, 756291057,
  753249702, 750195212, 747127688, 744047231, 740953940, 737847913, 734729249, 731598045, 728454397, 725298402,
  722130153, 718949746, 715757273, 712552828, 709336503, 706108389, 702868577, 699617156, 696354217, 693079847,
  689794135, 686497168, 683189032, 679869814, 676539598, 673198469, 669846512, 666483809, 663110443, 659726496,
  656332050, 652927185, 649511981, 646086519, 642650876, 639205131, 635749363, 632283647, 628808061, 625322680,
  621827580, 618322835, 614808521, 611284709, 607751474, 604208888, 600657023, 597095950, 593525740, 589946463,
  586358189, 582760988, 579154927, 575540076, 571916501, 568284270, 564643450, 560994105, 557336303, 553670108,
  549995585, 546312798, 542621809, 538922683, 535215482, 531500269, 527777103, 524046048, 520307164, 516560510,
  512806146, 509044133, 505274528, 501497391, 497712778, 493920748, 490121358, 486321968, 482522578, 478723188,
  474923798, 471124408, 467325018, 463525628, 459726238, 455926848, 452127458, 448328068, 444528678, 440729288,
  436929898, 433130508, 429331118, 425531728, 421732338, 417932948, 414133558, 410334168, 406534778, 402735388,
  398935998, 395136608, 391337218, 387537828, 383738438, 379939048, 376139658, 372340268, 368540878, 364741488,
  360942098, 357142708, 353343318, 349543928, 345744538, 341945148, 338145758, 334346368, 330546978, 326747588,
  322948198, 319148808, 315349418, 311550028, 307750638, 303951248, 300151858, 296352468, 292553078, 288753688,
  284954298, 281154908, 277355518, 273556128, 269756738, 265957348, 262157958, 258358568, 254559178, 250759788,
  246960398, 243161008, 239361618, 235562228, 231762838, 227963448, 224164058, 220364668, 216565278, 212765888,
  208966498, 205167108, 201367718, 197568328, 193768938, 189969548, 186170158, 182370768, 178571377, 174771986,
  170972595, 167173204, 163373813, 159574422, 155775031, 151975640, 148176249, 144376858, 140577467, 136778076,
  132978685, 129179294, 125379903, 121580512, 117781121, 113981730, 110182339, 106382948, 102583557, 98784166,
  94984775, 91185384, 87385993, 83586602, 79787211, 75987820, 72188429, 68389038, 64589647, 60790256,
  56990865, 53191474, 49392083, 45592692, 41793301, 37993910, 34194519, 30395128, 26595737, 22796346,
  18996955, 15197564, 11398173, 7598782, 3799391, 0]

private def u130 : List Nat :=
[0, 221816635, 442913754, 663291354, 882949432, 1101887985, 1320107009, 1537606501, 1754386458, 1970446877,
  2185787754, 2400409086, 2614310870, 2827493103, 3039955782, 3251698904, 3462722467, 3673026467, 3882610902, 4091475770,
  4299621069, 4507046796, 4713752949, 4919739527, 5125006528, 5329553950, 5533381793, 5736490055, 5938878735, 6140547833,
  6341497349, 6541727282, 6741237633, 6940028402, 7138099590, 7335451198, 7532083226, 7727995677, 7923188552, 8117661852,
  8311415581, 8504449740, 8696764333, 8888359363, 9079234833, 9269390747, 9458827108, 9647543921, 9835541191, 10022818922,
  10209377119, 10395215788, 10580334934, 10764734563, 10948414681, 11131375294, 11313616408, 11495138031, 11675940169, 11856022830,
  12035386020, 12214029747, 12391954019, 12569158843, 12745644228, 12921410181, 13096456710, 13270783823, 13444391529, 13617279835,
  13789448749, 13960898280, 14131628435, 14301639223, 14470930651, 14639502726, 14807355456, 14974488849, 15140902911, 15306597648,
  15471573067, 15635829174, 15799365974, 15962183472, 16124281672, 16285660578, 16446320194, 16606260521, 16765481562, 16923983317,
  17081765786, 17238828968, 17395172861, 17550797462, 17705702766, 17859888768, 18013355460, 18166102834, 18318130880, 18469439585,
  18620028936, 18769898918, 18919049514, 19067480707, 19215192478, 19362184808, 19508457677, 19654011063, 19798844945, 19942959302,
  20086354111, 20229029349, 20370984995, 20512221026, 20652737419, 20792534152, 20931611203, 21069968551, 21207606175, 21344524054,
  21480722168, 21616200498, 21750959025, 21884997731, 22018316600, 22150915615, 22282794761, 22413954025, 22544393393, 22674112853,
  22803112395, 22931392009, 23058951687, 23185791422, 23311911208, 23437311041, 23561990918, 23685950837, 23809190798, 23931710802,
  24053510851, 24174590950, 24294951104, 24414591320, 24533511607, 24651711975, 24769192435, 24885953001, 25001993688, 25117314512,
  25231915490, 25345796641, 25458957986, 25571399547, 25683121347, 25794123411, 25904405764, 26013968434, 26122811448, 26230934837,
  26338338630, 26445022860, 26550987559, 26656232760, 26760758498, 26864564809, 26967651728, 27070019292, 27171667539, 27272596507,
  27372806234, 27472296760, 27571068124, 27669120365, 27766453523, 27863067639, 27958962752, 28054138902, 28148596128, 28242334470,
  28335353967, 28427654657, 28519236578, 28610099767, 28700244261, 28789670094, 28878377301, 28966365915, 29053635967, 29140187487,
  29226020503, 29311135042, 29395531129, 29479208786, 29562168033, 29644408888, 29725931366, 29806735479, 29886821236, 29966188643,
  30044837703, 30122768414, 30199980772, 30276474768, 30352250389, 30427307617, 30501646429, 30575266797, 30648168688, 30720352064,
  30791816879, 30862563083, 30932590618, 31001899419, 31070489414, 31138360523, 31205512657, 31271945720, 31337659605, 31402654196,
  31466929367, 31530484981, 31593320889, 31655436930, 31716832928, 31777508696, 31837464029, 31896698707, 31955212491, 32013005162,
  32070076517, 32126426372, 32182054558, 32236960923, 32291145330, 32344607663, 32397347817, 32449365701, 32500661239, 32551234369,
  32601085042, 32650213223, 32698618890, 32746302033, 32793262654, 32839500766, 32885016395, 32929809576, 32973880357, 33017228794,
  33059854953, 33101758910, 33142940751, 33183400569, 33223138466, 33262154552, 33300448944, 33338021767, 33374873153, 33411003241,
  33446412175, 33481100105, 33515067187, 33548313583, 33580839458, 33612644982, 33643730329, 33674095677, 33703741208, 33732667111,
  33760873589, 33788360845, 33815129083, 33841178509, 33866509329, 33891121749, 33915015976, 33938192214, 33960650673, 33982391561,
  34003415084, 34023721445, 34043310845, 34062183482, 34080339551, 34097779243, 34114502745, 34130510240, 34145801906, 34160377917,
  34174238441, 34187383640, 34199813670, 34211528682, 34222528821, 34232814226, 34242385028, 34251241350, 34259383305, 34266810997,
  34273524522, 34279523965, 34284809399, 34289380888, 34293238483, 34296382225, 34298812141, 34300528245, 34301530537, 34301819006,
  34301393627, 34300254356, 34298401136, 34295833893, 34292552534, 34288556952, 34283847018, 34278422588, 34272283495, 34265429553,
  34257860556, 34249576274, 34240576455, 34230860824, 34220429081, 34209280900, 34197415929, 34184833789, 34171534071, 34157516337,
  34142780120, 34127324919, 34111150201, 34094255396, 34076639898, 34058303062, 34039244203, 34019462595, 33998957467, 33977728001,
  33955773332, 33933092543, 33909684664, 33885548665, 33860683458, 33835087889, 33808760735, 33781700700, 33753906410, 33725376406,
  33696109136, 33666102949, 33635356085, 33603866661, 33571632661, 33538651915, 33504922079, 33470440599, 33435209597, 33399231241,
  33362507579, 33325040498, 33286831930, 33247883771, 33208198600, 33167777636, 33126622704, 33084735594, 33042118059, 32998771812,
  32954698532, 32909899858, 32864377393, 32818132657, 32771167177, 32723482444, 32675079911, 32625960992, 32576127064, 32525579417,
  32474319353, 32422348134, 32369666985, 32316277091, 32262179549, 32207375467, 32151865914, 32095651920, 32038734475, 31981114530,
  31922792995, 31863770741, 31804048545, 31743627196, 31682507442, 31620689991, 31558175509, 31494964620, 31431058581, 31366459165,
  31301166736, 31235181730, 31168504424, 31101135050, 31033073913, 30964321154, 30894876868, 30824741835, 30753916051, 30682399464,
  30610191974, 30537293433, 30463703643, 30389422356, 30314449406, 30238784442, 30162427060, 30085376805, 30007633304, 29929195991,
  29850064245, 29770237530, 29689715109, 29608496628, 29526581375, 29443968427, 29360656799, 29276645441, 29191933239, 29106519172,
  29020401991, 28933580375, 28846052934, 28757818205, 28668874822, 28579221169, 28488855550, 28397776189, 28305981492, 28213469651,
  28120238370, 28026285683, 27931609435, 27836207202, 27740076777, 27643215509, 27545621038, 27447290451, 27348221019, 27248409815,
  27147853772, 27046549726, 26944494349, 26841684144, 26738115495, 26633784631, 26528687624, 26422820391, 26316178634, 26208758055,
  26100553965, 25991561466, 25881775440, 25771190532, 25659801135, 25547601380, 25434585107, 25320745854, 25206076830, 25090570977,
  24974220739, 24857018141, 24738954756, 24620021655, 24500209357, 24379507774, 24257906138, 24135392951, 24011955795, 23887581263,
  23762254805, 23635960525, 23508680936, 23380396597, 23251085664, 23120723226, 22989279586, 22857360298, 22724973284, 22592105165,
  22458736957, 22324876601, 22190521216, 22055761498, 21920423146, 21784586447, 21648248388, 21511405917, 21374055938, 21236195314,
  21097820862, 20958929357, 20819511623, 20679570248, 20539101863, 20398103052, 20256570347, 20114500229, 19971882935, 19828721038,
  19685010856, 19540748665, 19395930655, 19250546505, 19104598774, 18958083498, 18810996622, 18663334037, 18515091567, 18366264970,
  18216849929, 18066835130, 17916223047, 17765009141, 17613188793, 17460757303, 17307709890, 17154129460, 17000084391, 16845393345,
  16690065934, 16534081879, 16377435679, 16220137122, 16062165120, 15903513880, 15744272518, 15584339842, 15423709671, 15262375729,
  15100331578, 14937570663, 14774086306, 14609888806, 14444953999, 14279274764, 14112843785, 13945671617, 13777732579, 13609018882,
  13439541234, 13269272697, 13098262464, 12926463675, 12753848076, 12580406661, 12406130152, 12231009053, 12055054474, 11878235504,
  11700541861, 11521963005, 11342488055, 11162128323, 10980849795, 10798640614, 10615488592, 10431415471, 10246392101, 10060353099,
  9873339013, 9685323371, 9496269058, 9306201933, 9115061836, 8922884191, 8729594603, 8535214272, 8339714408, 8143074187,
  7945277699, 7746300671, 7546117626, 7344709666, 7142053157, 6938123600, 6732897270, 6526341856, 6318453322, 6109176337,
  5898479072, 5686327969, 5472687293, 5257518851, 5040782862, 4822435771, 4602432153, 4380722669, 4157265873, 3931989901,
  3704832955, 3475728006, 3244601532, 3011372844, 2775953516, 2538244988, 2298141699, 2055512554, 1810216588, 1562091699,
  1310948301, 1056563873, 798666755, 536925169, 270918648, 0]

private def c169_out : List Nat :=
[0, 195998612, 391366867, 586104561, 780211491, 973687458, 1166532265, 1358745715, 1550327615, 1741277773,
  1931596000, 2121282108, 2310335913, 2498757231, 2686545881, 2873701684, 3060224463, 3246114043, 3431370251, 3615992916,
  3799981869, 3983336944, 4166057976, 4348144801, 4529597259, 4710415191, 4890598440, 5070146851, 5249060271, 5427338548,
  5604981534, 5781989081, 5958361043, 6134097276, 6309197638, 6483661989, 6657490191, 6830682106, 7003237599, 7175156537,
  7346438787, 7517084219, 7687092704, 7856464115, 8025198325, 8193295209, 8360754644, 8527576509, 8693760682, 8859307044,
  9024215476, 9188485861, 9352118083, 9515112028, 9677467581, 9839184628, 10000263058, 10160702759, 10320503621, 10479665534,
  10638188388, 10796072075, 10953316487, 11109921517, 11265887057, 11421213000, 11575899240, 11729945671, 11883352186, 12036118679,
  12188245045, 12339731177, 12490576968, 12640782312, 12790347103, 12939271232, 13087554592, 13235197075, 13382198572, 13528558972,
  13674278165, 13819356039, 13963792481, 14107587377, 14250740612, 14393252068, 14535121628, 14676349171, 14816934575, 14956877717,
  15096178470, 15234836706, 15372852294, 15510225101, 15646954991, 15783041825, 15918485461, 16053285754, 16187442554, 16320955709,
  16453825062, 16586050452, 16717631713, 16848568676, 16978861164, 17108508997, 17237511988, 17365869944, 17493582665, 17620649944,
  17747071566, 17872847307, 17997976955, 18122460312, 18246297194, 18369487428, 18492030851, 18613927312, 18735176668, 18855778788,
  18975733551, 19095040845, 19213700568, 19331712628, 19449076940, 19565793431, 19681862035, 19797282695, 19912055363, 20026179998,
  20139656570, 20252485054, 20364665434, 20476197701, 20587081855, 20697317902, 20806905857, 20915845742, 21024137585, 21131781422,
  21238777294, 21345125249, 21450825341, 21555877630, 21660282181, 21764039066, 21867148362, 21969610152, 22071424523, 22172591567,
  22273111382, 22372984070, 22472209739, 22570788501, 22668720471, 22766005770, 22862644521, 22958636854, 23053982902, 23148682799,
  23242736684, 23336144699, 23428906989, 23521023702, 23612494989, 23703321003, 23793501901, 23883037841, 23971928983, 24060175490,
  24147777527, 24234735261, 24321048859, 24406718490, 24491744325, 24576126537, 24659865298, 24742960781, 24825413161, 24907222613,
  24988389312, 25068913433, 25148795152, 25228034645, 25306632087, 25384587653, 25461901518, 25538573855, 25614604836, 25689994634,
  25764743419, 25838851363, 25912318643, 25985145433, 26057331906, 26128878231, 26199784574, 26270051101, 26339677972, 26408665346,
  26477013380, 26544722229, 26611792043, 26678222968, 26744015146, 26809168714, 26873683806, 26937560550, 27000799070, 27063399484,
  27125361906, 27186686443, 27247373198, 27307422267, 27366833741, 27425607705, 27483744237, 27541243412, 27598105295, 27654329945,
  27709917413, 27764867743, 27819180970, 27872857122, 27925896217, 27978298265, 28030063267, 28081191215, 28131682091, 28181535867,
  28230752504, 28279331954, 28327274159, 28374579048, 28421246540, 28467276540, 28512668941, 28557423625, 28601540460, 28645019300,
  28687859985, 28730062342, 28771626181, 28812551299, 28852837475, 28892484474, 28931492041, 28969859906, 29007587780, 29044675355,
  29081122303, 29116928277, 29152092909, 29186615809, 29220496565, 29253734740, 29286329875, 29318281482, 29349589049, 29380252036,
  29410269872, 29439641957, 29468367659, 29496446312, 29523877215, 29550659630, 29576792779, 29602275842, 29627107955, 29651288206,
  29674815634, 29697689222, 29719907896, 29741470517, 29762375876, 29782622689, 29802209587, 29821135104, 29839397664, 29856995559,
  29873930417, 29890204211, 29905819062, 29920776521, 29935078119, 29948725342, 29961719681, 29974062608, 29985755574, 29996800011,
  30007197305, 30016948848, 30026056013, 30034520152, 30042342598, 30049524638, 30056067510, 30061972489, 30067240883, 30071873870,
  30075872581, 30079238239, 30081972018, 30084075100, 30085548789, 30086394169, 30086612276, 30086204154, 30085170884, 30083513471,
  30081232897, 30078330125, 30074806097, 30070661735, 30065897970, 30060515714, 30054515825, 30047899143, 30040666516, 30032818773,
  30024356784, 30015281335, 30005593095, 29995292775, 29984381066, 29972859191, 29960727335, 29947986156, 29934636291, 29920678354,
  29906112939, 29890940616, 29875161934, 29858777419, 29841787540, 29824192778, 29805993592, 29787190417, 29767783666, 29747773728,
  29727160932, 29705945621, 29684128112, 29661708701, 29638687658, 29615065190, 29590841518, 29566016840, 29540591326, 29514565123,
  29487938351, 29460711105, 29432883454, 29404455399, 29375426955, 29345798111, 29315568829, 29284739043, 29253308658, 29221278072,
  29188648084, 29155418415, 29121588845, 29087159036, 29052128618, 29016497282, 28980264595, 28943430094, 28905993845, 28867955314,
  28829313935, 28790069107, 28750220196, 28709766531, 28668707406, 28627042181, 28584770076, 28541890273, 28498401917, 28454304218,
  28409596241, 28364277010, 28318345617, 28271801001, 28224642397, 28176868769, 28128478918, 28079471601, 28029845525, 27979599349,
  27928731807, 27877241456, 27825126801, 27772386294, 27719018331, 27665021384, 27610393734, 27555133601, 27499239143, 27442708659,
  27385540283, 27327731775, 27269281148, 27210186269, 27150444799, 27090054564, 27029013049, 26967317962, 26904966584, 26841956338,
  26778284491, 26713948203, 26648944558, 26583270511, 26516922886, 26449898412, 26382193699, 26313805231, 26244729372, 26174962316,
  26104500256, 26033339079, 25961474508, 25888902093, 25815617197, 25741614985, 25666890415, 25591438215, 25515252877, 25438328631,
  25360659496, 25282239101, 25203060745, 25123117369, 25042401521, 24960905312, 24878620376, 24795537812, 24711648144, 24626941173,
  24541405924, 24455030522, 24367802035, 24279706283, 24190727548, 24100848223, 24010048272, 23918303569, 23826169325, 23733705379,
  23640938977, 23547775697, 23454213737, 23360247009, 23265877937, 23171104662, 23075925303, 22980337961, 22884336328, 22787922854,
  22691095580, 22593852523, 22496191682, 22398106512, 22299590383, 22200650337, 22101293501, 22001499264, 21901260767, 21800594557,
  21699493743, 21597960864, 21496017609, 21393628203, 21290785502, 21187491998, 21083755118, 20979562657, 20874912185, 20769801234,
  20664227326, 20558187941, 20451685634, 20344717855, 20237276851, 20129359966, 20020969788, 19912103628, 19802769407, 19692953742,
  19582637647, 19471829060, 19360525098, 19248816453, 19136528822, 19023742489, 18910454438, 18796661614, 18682360918, 18567549209,
  18452223302, 18336379968, 18220010028, 18103116067, 17985694713, 17867742545, 17749256092, 17630231832, 17510659998, 17390543159,
  17269877631, 17148659683, 17026885504, 16904544767, 16781640028, 16658167319, 16534122579, 16409501696, 16284300491, 16158514715,
  16032140048, 15905165171, 15777592552, 15649417648, 15520635835, 15391242408, 15261232580, 15130689252, 14999680797, 14868025870,
  14735734079, 14602785138, 14469173541, 14334909069, 14199970628, 14064352418, 13928143549, 13791242822, 13653644049, 13515340947,
  13376327071, 13236595858, 13096140622, 12954971654, 12813064783, 12670412878, 12527008615, 12382862540, 12237948964, 12092260087,
  11945806608, 11798561578, 11650574181, 11501797547, 11352203409, 11201782750, 11050526281, 10898424494, 10745488486, 10591687333,
  10437010740, 10281448152, 10124988674, 9967643603, 9809378910, 9650182722, 9490042833, 9328980968, 9166967958, 9003938402,
  8839932828, 8674924743, 8508877010, 8341815466, 8173679927, 8004505791, 7834218638, 7662839641, 7490339979, 7316698798,
  7141900157, 6965919748, 6788732058, 6610318151, 6430654352, 6249716119, 6067479680, 5883912675, 5699011015, 5512719312,
  5325005677, 5135836484, 4945175929, 4752985738, 4559226047, 4363853208, 4166821693, 3968082051, 3767592709, 3565281663,
  3361086957, 3154941383, 2946771215, 2736495527, 2524025618, 2309262601, 2092100525, 1872407819, 1650042920, 1424842958,
  1196617325, 965142067, 730143376, 491285891, 248141984, 0]

private def c170_out : List Nat :=
[0, 188271714, 375935133, 562990196, 749436844, 935275019, 1120504664, 1305125723, 1489138142, 1672541868,
  1855336848, 2037523032, 2219100370, 2400068813, 2580428313, 2760178825, 2939320302, 3117852701, 3295775979, 3473090093,
  3649795003, 3825890669, 4001377052, 4176254114, 4350521818, 4524180128, 4697229010, 4869668429, 5041498353, 5212718749,
  5383329587, 5553330836, 5722722466, 5891504448, 6059676755, 6227239359, 6394192233, 6560535352, 6726268690, 6891392222,
  7055905924, 7219809772, 7383103743, 7545787814, 7707861962, 7869326165, 8030180401, 8190424649, 8350058888, 8509083096,
  8667497252, 8825301335, 8982495324, 9139079198, 9295052936, 9450416517, 9605169919, 9759313121, 9912846101, 10065768836,
  10218081304, 10369783481, 10520875344, 10671356868, 10821228028, 10970488799, 11119139153, 11267179063, 11414608501, 11561427437,
  11707635841, 11853233681, 11998220923, 12142597533, 12286363475, 12429518711, 12572063203, 12713996909, 12855319786, 12996031790,
  13136132874, 13275622989, 13414502084, 13552770105, 13690426997, 13827472700, 13963907153, 14099730291, 14234942046, 14369542348,
  14503531123, 14636908293, 14769673776, 14901827487, 15033369337, 15164299232, 15294617073, 15424322758, 15553416178, 15681897220,
  15809765765, 15937021689, 16063664860, 16189695141, 16315112387, 16439916447, 16564107160, 16687684358, 16810647863, 16932997508,
  17054733134, 17175854595, 17296361757, 17416254495, 17535532693, 17654196244, 17772245049, 17889679018, 18006498069, 18122702129,
  18238291131, 18353265017, 18467623736, 18581367246, 18694495511, 18807008502, 18918906197, 19030188581, 19140855646, 19250907390,
  19360343817, 19469164938, 19577370769, 19684961334, 19791936662, 19898296788, 20004041752, 20109171600, 20213686383, 20317586157,
  20420870983, 20523540926, 20625596056, 20727036447, 20827862177, 20928073330, 21027669992, 21126652253, 21225020208, 21322773955,
  21419913595, 21516439234, 21612350980, 21707648944, 21802333239, 21896403985, 21989861302, 22082705311, 22174936137, 22266553907,
  22357558749, 22447950794, 22537730175, 22626897027, 22715451485, 22803393686, 22890723770, 22977441876, 23063548145, 23149042719,
  23233925740, 23318197351, 23401857696, 23484906918, 23567345162, 23649172571, 23730389290, 23810995461, 23890991229, 23970376735,
  24049152123, 24127317533, 24204873106, 24281818981, 24358155296, 24433882187, 24508999789, 24583508236, 24657407659, 24730698191,
  24803379968, 24875453123, 24946917786, 25017774085, 25088022144, 25157662084, 25226694022, 25295118072, 25362934346, 25430142953,
  25496743997, 25562737577, 25628123789, 25692902722, 25757074460, 25820639084, 25883596669, 25945947283, 26007690989, 26068827846,
  26129357904, 26189281209, 26248597800, 26307307709, 26365410963, 26422907582, 26479797580, 26536080961, 26591757723, 26646827855,
  26701291338, 26755148145, 26808398239, 26861041574, 26913078095, 26964507738, 27015330429, 27065546083, 27115154605, 27164155889,
  27212549820, 27260336269, 27307515097, 27354086152, 27400049268, 27445404269, 27490150964, 27534289149, 27577818604, 27620739097,
  27663050380, 27704752190, 27745844247, 27786326255, 27826197902, 27865458856, 27904108769, 27942147273, 27979573980, 28016388483,
  28052590354, 28088179144, 28123154380, 28157515566, 28191262182, 28224393682, 28256909492, 28288809013, 28320091615, 28350756638,
  28380803390, 28410231147, 28439039149, 28467226598, 28494792658, 28521736451, 28548057055, 28573753501, 28598824769, 28623269787,
  28647087423, 28670276483, 28692835703, 28714763744, 28736059183, 28756720501, 28776746071, 28796134134, 28814886159, 28833003596,
  28850488238, 28867342029, 28883566344, 28899162542, 28914131936, 28928475847, 28942195576, 28955292406, 28967767602, 28979622383,
  28990857976, 29001475589, 29011476411, 29020861614, 29029632322, 29037789615, 29045334608, 29052268450, 29058592164, 29064306726,
  29069413203, 29073912615, 29077805992, 29081094484, 29083779026, 29085860503, 29087339811, 29088217885, 29088495581, 29088173736,
  29087253169, 29085734678, 29083619042, 29080907051, 29077599475, 29073697034, 29069200427, 29064110365, 29058427540, 29052152685,
  29045286450, 29037829371, 29029782026, 29021144973, 29011919301, 29002105066, 28991702797, 28980713001, 28969136166, 28956972757,
  28944223218, 28930887973, 28916967423, 28902461914, 28887371804, 28871697429, 28855439104, 28838597122, 28821171751, 28803163203,
  28784571702, 28765397450, 28745640625, 28725301382, 28704379814, 28682876029, 28660790111, 28638122119, 28614872088, 28591040029,
  28566625926, 28541629739, 28516051361, 28489890701, 28463147642, 28435822039, 28407913721, 28379422490, 28350348636, 28320692851,
  28290454755, 28259634028, 28228230230, 28196242894, 28163671612, 28130515854, 28096775060, 28062449197, 28027537636, 27992039717,
  27955954746, 27919281995, 27882020701, 27844170068, 27805729364, 27766697720, 27727074229, 27686857947, 27646047997, 27604643357,
  27562642965, 27520045827, 27476850797, 27433057025, 27388663391, 27343668615, 27298071371, 27251870286, 27205063939, 27157650984,
  27109629901, 27060999116, 27011757005, 26961901887, 26911432160, 26860346029, 26808641640, 26756317079, 26703370571, 26649800180,
  26595603595, 26540778759, 26485323471, 26429235323, 26372512074, 26315151143, 26257150171, 26198506376, 26139217117, 26079279599,
  26018690920, 25957448101, 25895548039, 25832987499, 25769763153, 25705871553, 25641309127, 25576072185, 25510156868, 25443559316,
  25376275364, 25308300687, 25239630785, 25170260975, 25100186376, 25029401902, 24957902239, 24885681837, 24812734889, 24739055375,
  24664636889, 24589472698, 24513555712, 24436878450, 24359432999, 24281210971, 24202203445, 24122400929, 24041793214, 23960369317,
  23878117362, 23795024423, 23711076331, 23626257390, 23540550024, 23453934244, 23366385994, 23278449943, 23190124351, 23101469057,
  23012511307, 22923156680, 22833403373, 22743245297, 22652684877, 22561720254, 22470349548, 22378570858, 22286377877, 22193773056,
  22100754434, 22007320030, 21913467842, 21819191324, 21724483847, 21629352454, 21533804270, 21437818685, 21341388840, 21244531283,
  21147239121, 21049514894, 20951380292, 20852799539, 20753765491, 20654280639, 20554352412, 20453968604, 20353126785, 20251824486,
  20150059230, 20047828497, 19945134842, 19841975716, 19738343365, 19634235133, 19529653608, 19424596101, 19319070532, 19213063520,
  19106556077, 18999556143, 18892060834, 18784160842, 18675681864, 18566704183, 18457224785, 18347240613, 18236748570, 18125745514,
  18014228260, 17902193578, 17789632291, 17676546982, 17562934280, 17448790764, 17334112964, 17218897356, 17103134175, 16986825989,
  16869969113, 16752559818, 16634594292, 16516062208, 16396966122, 16277302065, 16157065978, 16036253748, 15914861195, 15792884072,
  15670318057, 15547151832, 15423387865, 15299021613, 15174048452, 15048463677, 14922262502, 14795527827, 14668328024, 14540481750,
  14411998611, 14282858323, 14153055379, 14022599560, 13891469772, 13759660215, 13627259999, 13494167924, 13360377804, 13225883354,
  13090678131, 12954755570, 12818108987, 12680748671, 12542650452, 12403807200, 12264211590, 12123874168, 11982769244, 11840889019,
  11698244192, 11554807815, 11410629070, 11265661088, 11119875602, 10973263596, 10825815780, 10677522645, 10528395289, 10378402788,
  10227534847, 10075780911, 9923130086, 9769593668, 9615137627, 9459750091, 9303418855, 9146165643, 8987961286, 8828740383,
  8668543462, 8507344029, 8345104949, 8181852057, 8017525170, 7852159687, 7685681186, 7518110841, 7349419831, 7179587303,
  7008597315, 6836425559, 6663046522, 6488441268, 6312586122, 6135456541, 5957028754, 5777270402, 5596177395, 5413694345,
  5229789362, 5044428822, 4857576919, 4669195381, 4479244343, 4287680157, 4094457295, 3899526305, 3702845615, 3504343222,
  3303957168, 3101620246, 2897258730, 2690791694, 2482130437, 2271176073, 2057822650, 1841938596, 1623382350, 1401991041,
  1177574061, 949907456, 718717417, 483668585, 244333331, 0]

private def c171_out : List Nat :=
[0, 184794193, 368990851, 552589966, 735591532, 917995544, 1099801997, 1281010886, 1461622209, 1641635964,
  1821052148, 1999870761, 2178091803, 2355715274, 2532741176, 2709169510, 2885000279, 3060233487, 3234869137, 3408907234,
  3582347783, 3755190790, 3927436261, 4099084204, 4270134626, 4440587535, 4610442939, 4779700848, 4948361271, 5116424218,
  5283889700, 5450757727, 5617028310, 5782701461, 5947777191, 6112255512, 6276136436, 6439419975, 6602106141, 6764194947,
  6925686405, 7086580527, 7246877326, 7406576814, 7565679003, 7724183905, 7882091532, 8039401896, 8196115008, 8352230879,
  8507749519, 8662670938, 8816995146, 8970722152, 9123851965, 9276384592, 9428320040, 9579658316, 9730399425, 9880543371,
  10030090159, 10179039790, 10327392266, 10475147588, 10622305754, 10768866762, 10914830609, 11060197289, 11204966796, 11349139122,
  11492714256, 11635692187, 11778072902, 11919856384, 12061042616, 12201631578, 12341623249, 12481017603, 12619814614, 12758014252,
  12895616485, 13032621278, 13169028593, 13304838390, 13440050623, 13574665245, 13708682205, 13842101449, 13974922917, 14107146547,
  14238772273, 14369800023, 14500229721, 14630061287, 14759294635, 14887929675, 15015966310, 15143404438, 15270243951, 15396484735,
  15522126668, 15647169622, 15771613460, 15895458038, 16018703203, 16141348792, 16263394652, 16384840639, 16505686618, 16625932464,
  16745578064, 16864623313, 16983068115, 17100912381, 17218156030, 17334798989, 17450841193, 17566282583, 17681123107, 17795362721,
  17909001388, 18022039078, 18134475766, 18246311435, 18357546073, 18468179675, 18578212242, 18687643780, 18796474301, 18904703823,
  19012332368, 19119359966, 19225786651, 19331612463, 19436837446, 19541461649, 19645485125, 19748907933, 19851730135, 19953951797,
  20055572989, 20156593786, 20257014265, 20356834508, 20456054599, 20554674627, 20652694684, 20750114864, 20846935265, 20943155989,
  21038777138, 21133798818, 21228221137, 21322044209, 21415268146, 21507893064, 21599919079, 21691346310, 21782174877, 21872404902,
  21962036509, 22051069823, 22139504969, 22227342075, 22314581268, 22401222677, 22487266431, 22572712660, 22657561494, 22741813064,
  22825467500, 22908524932, 22990985491, 23072849306, 23154116507, 23234787223, 23314861583, 23394339713, 23473221741, 23551507791,
  23629197988, 23706292455, 23782791312, 23858694680, 23934002675, 24008715414, 24082833010, 24156355578, 24229283236, 24301616097,
  24373354274, 24444497875, 24515047004, 24585001763, 24654362249, 24723128556, 24791300777, 24858878999, 24925863306, 24992253777,
  25058050485, 25123253499, 25187862883, 25251878695, 25315300988, 25378129810, 25440365202, 25502007199, 25563055831, 25623511120,
  25683373084, 25742641731, 25801317066, 25859399087, 25916887784, 25973783139, 26030085126, 26085793711, 26140908852, 26195430498,
  26249358589, 26302693056, 26355433820, 26407580794, 26459133879, 26510092967, 26560457939, 26610228666, 26659405009, 26707986815,
  26755973920, 26803366149, 26850163313, 26896365211, 26941971628, 26986982336, 27031397093, 27075215641, 27118437709, 27161063010,
  27203091241, 27244522082, 27285355197, 27325590231, 27365226812, 27404264549, 27442703031, 27480541828, 27517780489, 27554418541,
  27590455489, 27625890814, 27660723974, 27694954400, 27728581497, 27761604643, 27794023186, 27825836446, 27857043709, 27887644230,
  27917637228, 27947021885, 27975797345, 28003962710, 28031517039, 28058459344, 28084788587, 28110503677, 28135603466, 28160086742,
  28183952226, 28207198563, 28229824315, 28251827950, 28273207828, 28293962180, 28314092406, 28333599888, 28352485989, 28370752416,
  28388401023, 28405433103, 28421849929, 28437652733, 28452842752, 28467421206, 28481389297, 28494748208, 28507499079, 28519643057,
  28531181271, 28542114833, 28552444835, 28562172326, 28571298308, 28579823820, 28587749937, 28595077605, 28601807727, 28607941295,
  28613479257, 28618422569, 28622772308, 28626529337, 28629694471, 28632268535, 28634252393, 28635646832, 28636452621, 28636670509,
  28636301227, 28635345486, 28633804009, 28631677499, 28628966610, 28625671976, 28621794244, 28617334040, 28612292033, 28606668809,
  28600464842, 28593680647, 28586316721, 28578374087, 28569852743, 28560753158, 28551075779, 28540821033, 28529989326, 28518581044,
  28506596552, 28494036194, 28480900257, 28467189044, 28452902834, 28438041885, 28422606434, 28406596696, 28390012827, 28372854997,
  28355123354, 28336818024, 28317939108, 28298486647, 28278460697, 28257861291, 28236688437, 28214942119, 28192622297, 28169728906,
  28146261856, 28122220993, 28097606176, 28072417240, 28046653993, 28020316216, 27993403665, 27965916582, 27937855606, 27909220313,
  27880010336, 27850225194, 27819864375, 27788927428, 27757413780, 27725322829, 27692654496, 27659408112, 27625582976, 27591178353,
  27556193475, 27520627540, 27484479713, 27447749222, 27410435160, 27372536583, 27334052508, 27294982022, 27255324066, 27215077541,
  27174241418, 27132814516, 27090795949, 27048184561, 27004979038, 26961178021, 26916780105, 26871783837, 26826187838, 26779990555,
  26733190386, 26685785674, 26637774710, 26589155861, 26539927303, 26490087155, 26439633475, 26388564458, 26336878141, 26284572189,
  26231644519, 26178092903, 26123914910, 26069108275, 26013670393, 25957598882, 25900890938, 25843543898, 25785554947, 25726921162,
  25667639546, 25607706976, 25547120198, 25485875868, 25423970522, 25361400572, 25298162314, 25234251874, 25169665378, 25104398651,
  25038447356, 24971806983, 24904472841, 24836440042, 24767703494, 24698257878, 24628097641, 24557216972, 24485609853, 24413269879,
  24340190320, 24266364092, 24191783723, 24116441309, 24040328475, 23963436316, 23885755361, 23807275423, 23727985548, 23647873893,
  23566927569, 23485132454, 23402472907, 23318931417, 23234488075, 23149118926, 23063363708, 22977220689, 22890688129, 22803825867,
  22716661149, 22629099553, 22541139277, 22452774232, 22364006844, 22274835253, 22185257578, 22095271920, 22004871970, 21914060180,
  21822834590, 21731193217, 21639134060, 21546650574, 21453736128, 21360397766, 21266642614, 21172450060, 21077813246, 20982748720,
  20887249590, 20791318394, 20694976823, 20598189101, 20500948084, 20403256264, 20305121068, 20206530291, 20107481503, 20007972236,
  19908000012, 19807562311, 19706661687, 19605295592, 19503456272, 19401141071, 19298352577, 19195088101, 19091355564, 18987141583,
  18882427172, 18777220269, 18671517991, 18565411030, 18458725083, 18351540434, 18243854067, 18135662926, 18026963914, 17917753889,
  17808029666, 17697788016, 17587019760, 17475727482, 17363907811, 17251557327, 17138672558, 17025249981, 16911279831, 16796764676,
  16681700831, 16566084567, 16449912072, 16333173019, 16215869964, 16097998939, 15979555883, 15860536684, 15740937162, 15620753070,
  15499980087, 15378606893, 15256635958, 15134062737, 15010882608, 14887090865, 14762682721, 14637741077, 14512334306, 14386281063,
  14259590956, 14132243699, 14004233786, 13875570998, 13746234241, 13616217715, 13485610530, 13354311487, 13222314398, 13089612980,
  12956200788, 12822071259, 12687217707, 12551650423, 12415345235, 12278295014, 12140492435, 12001948044, 11862636152, 11722548959,
  11581697163, 11440053817, 11297668104, 11154493153, 11010500699, 10865681724, 10720026939, 10573526836, 10426192512, 10277993042,
  10128918132, 9978957228, 9828099434, 9676356047, 9523693037, 9370098532, 9215560327, 9060100146, 8903688820, 8746260948,
  8587857058, 8428450657, 8268004608, 8106544748, 7944010892, 7780438440, 7615752970, 7449975656, 7283077678, 7115038181,
  6945841224, 6775462499, 6603876493, 6431064270, 6257002155, 6081665605, 5905030850, 5727065529, 5547765553, 5367075534,
  5184963582, 5001396073, 4816337201, 4629748694, 4441590687, 4251819532, 4060389701, 3867251742, 3672364083, 3475654721,
  3277061698, 3076517808, 2873949323, 2669275319, 2462407094, 2253245761, 2041685369, 1827594347, 1610831132, 1391232854,
  1168608905, 942735331, 713338324, 480082523, 242540300, 0]

private def c172_m0 : List Nat :=
[0, 183066832, 365541655, 547424482, 728715328, 909414207, 1089521135, 1269036127, 1447959200, 1626290371,
  1804029657, 1981177077, 2157732649, 2333696392, 2509068326, 2683848471, 2858036847, 3031633476, 3204638380, 3377051580,
  3548873099, 3720102960, 3890741186, 4060787800, 4230242826, 4399106289, 4567378213, 4735058622, 4902147542, 5068644997,
  5234551013, 5399865614, 5564588827, 5728720676, 5892261187, 6055210386, 6217568297, 6379334946, 6540510358, 6701094558,
  6861087570, 7020489419, 7179300129, 7337519724, 7495148227, 7652185661, 7808632048, 7964487410, 8119751769, 8274425145,
  8428507558, 8581999027, 8734899571, 8887209208, 9038927954, 9190055825, 9340592835, 9490538998, 9639894327, 9788658833,
  9936832525, 10084415413, 10231407503, 10377808801, 10523619311, 10668839036, 10813467976, 10957506130, 11100953495, 11243810066,
  11386075836, 11527750795, 11668834932, 11809328233, 11949230682, 12088542260, 12227262945, 12365392712, 12502931534, 12639879381,
  12776236220, 12912002013, 13047176720, 13181760298, 13315752698, 13449153869, 13581963756, 13714182299, 13845809433, 13976845090,
  14107289196, 14237141672, 14366402434, 14495071392, 14623148451, 14750633509, 14877526458, 15003827183, 15129535562, 15254651466,
  15379174756, 15503105286, 15626442900, 15749187451, 15871338800, 15992896818, 16113861383, 16234232383, 16354009719, 16473193299,
  16591783038, 16709778859, 16827180692, 16943988474, 17060202150, 17175821671, 17290846996, 17405278089, 17519114921, 17632357470,
  17745005720, 17857059660, 17968519286, 18079384599, 18189655606, 18299332320, 18408414758, 18516902942, 18624796901, 18732096668,
  18838802281, 18944913784, 19050431225, 19155354656, 19259684133, 19363419717, 19466561472, 19569109466, 19671063771, 19772424462,
  19873191618, 19973365321, 20072945657, 20171932714, 20270326583, 20368127359, 20465335139, 20561950023, 20657972113, 20753401513,
  20848238330, 20942482675, 21036134658, 21129194392, 21221661992, 21313537573, 21404821252, 21495513148, 21585613381, 21675122073,
  21764039345, 21852365320, 21940100121, 22027243872, 22113796698, 22199758724, 22285130075, 22369910876, 22454101252, 22537701327,
  22620711227, 22703131075, 22784960994, 22866201107, 22946851536, 23026912402, 23106383824, 23185265921, 23263558811, 23341262609,
  23418377428, 23494903381, 23570840578, 23646189126, 23720949132, 23795120703, 23868703948, 23941698973, 24014105881, 24085924772,
  24157155743, 24227798886, 24297854290, 24367322040, 24436202220, 24504494908, 24572200179, 24639318103, 24705848745, 24771792164,
  24837148414, 24901917545, 24966099600, 25029694617, 25092702628, 25155123659, 25216957729, 25278204852, 25338865035, 25398938278,
  25458424576, 25517323917, 25575636281, 25633361640, 25690499959, 25747051194, 25803015293, 25858392196, 25913181833, 25967384125,
  26020998984, 26074026312, 26126466001, 26178317934, 26229581982, 26280258006, 26330345857, 26379845374, 26428756383, 26477078699,
  26524812124, 26571956448, 26618511447, 26664476884, 26709852507, 26754638050, 26798833233, 26842437759, 26885451317, 26927873579,
  26969704200, 27010942817, 27051589049, 27091642498, 27131102745, 27169969351, 27208241858, 27245919785, 27283002631, 27319489869,
  27355380950, 27390675298, 27425372312, 27459471364, 27492971796, 27525872921, 27558174021, 27589874345, 27620973107, 27651469486,
  27681362620, 27710651608, 27739335505, 27767413320, 27794884014, 27821746493, 27847999607, 27873642144, 27898672824, 27923090294,
  27946893117, 27970079764, 27992648598, 28014597855, 28035928902, 28056643088, 28076741746, 28096226189, 28115098072, 28133359197,
  28151010808, 28168054131, 28184490349, 28200320652, 28215546213, 28230168188, 28244187713, 28257605882, 28270423797, 28282642543,
  28294263185, 28305286772, 28315714308, 28325546753, 28334785102, 28343430386, 28351483510, 28358945333, 28365816807, 28372098838,
  28377792340, 28382898349, 28387417687, 28391351129, 28394699461, 28397463507, 28399644015, 28401241715, 28402257318, 28402691517,
  28402544985, 28401818408, 28400512452, 28398627734, 28396164852, 28393124416, 28389507016, 28385313286, 28380543777, 28375198927,
  28369279218, 28362785112, 28355717596, 28348076638, 28339862672, 28331076112, 28321717353, 28311786768, 28301284712, 28290211517,
  28278567495, 28266352904, 28253568014, 28240213075, 28226288315, 28211793940, 28196730135, 28181097028, 28164894760, 28148123449,
  28130783193, 28112874065, 28094396079, 28075349263, 28055733621, 28035549136, 28014795765, 27993473441, 27971582074, 27949121548,
  27926091682, 27902492312, 27878323247, 27853584270, 27828275140, 27802395587, 27775945826, 27748926468, 27721337066, 27693177231,
  27664446459, 27635144217, 27605270032, 27574823310, 27543803429, 27512210286, 27480043192, 27447301425, 27413984232, 27380090825,
  27345620384, 27310572055, 27274945048, 27238738437, 27201951260, 27164582518, 27126631280, 27088096470, 27048976974, 27009271745,
  26968979587, 26928099596, 26886630601, 26844571274, 26801920242, 26758676085, 26714837337, 26670402605, 26625370324, 26579738878,
  26533506600, 26486671768, 26439232737, 26391187673, 26342534684, 26293271817, 26243397258, 26192909034, 26141804802, 26090082469,
  26037739800, 25984774358, 25931183868, 25876965721, 25822117527, 25766636479, 25710519908, 25653764993, 25596368809, 25538328355,
  25479640506, 25420302006, 25360309510, 25299659553, 25238348547, 25176372789, 25113728407, 25050411529, 24986417984, 24921743438,
  24856383388, 24790333149, 24723587841, 24656142379, 24587991455, 24519129528, 24449550800, 24379249266, 24308218537, 24236451901,
  24163942295, 24090682267, 24016663938, 23941878960, 23866318459, 23789972995, 23712832419, 23634885818, 23556121395, 23476526314,
  23396086511, 23314786412, 23232608584, 23149533208, 23065536445, 22981155317, 22896388120, 22811233122, 22725688583, 22639814342,
  22553637645, 22467064070, 22380091815, 22292714792, 22204935425, 22116751855, 22028162201, 21939164564, 21849752636, 21759928868,
  21669691299, 21579037948, 21487966812, 21396471347, 21304544923, 21212194582, 21119427451, 21026222919, 20932574127, 20838497622,
  20743986513, 20649043339, 20553689789, 20457890088, 20361637092, 20264933293, 20167786118, 20070183362, 19972122595, 19873601349,
  19774617146, 19675167466, 19575254864, 19474876790, 19374025491, 19272698311, 19170897838, 19068621383, 18965876867, 18862650907,
  18758924517, 18654705635, 18549991378, 18444872438, 18339174512, 18232977884, 18126279538, 18019076419, 17911365428, 17803143424,
  17694407222, 17585153593, 17475373358, 17365069102, 17254237453, 17142874990, 17030978242, 16918543687, 16805561558, 16692034425,
  16577958602, 16463330359, 16348145885, 16232394854, 16116079820, 15999196816, 15881741781, 15763710603, 15645099103, 15525903032,
  15406118070, 15285732898, 15164749984, 15043164785, 14920972677, 14798168955, 14674748832, 14550795209, 14426376459, 14301311237,
  14175609151, 14049249915, 13922228023, 13794553256, 13666204520, 13537176015, 13407556851, 13277245829, 13146236761, 13014523364,
  12882099193, 12748957685, 12615092155, 12480512892, 12345195726, 12209133526, 12072318968, 11934762598, 11796438727, 11657339555,
  11517475781, 11376820456, 11235422764, 11093235835, 10950231402, 10806400448, 10661733684, 10516221602, 10369875299, 10222663851,
  10074576963, 9925604080, 9775734308, 9624978942, 9473303954, 9320697471, 9167147287, 9012675127, 8857251822, 8700811971,
  8543396102, 8384977722, 8225519694, 8065047855, 7903502021, 7740917591, 7577220143, 7412430851, 7246520894, 7079469418,
  6911260482, 6741869778, 6571271793, 6399447591, 6226373497, 6052024969, 5876378235, 5699400935, 5521088980, 5341386982,
  5160263052, 4977683564, 4793612714, 4608012228, 4420842242, 4232059108, 4041617298, 3849467361, 3655567724, 3459846383,
  3262241382, 3062685513, 2861105050, 2657419067, 2451538863, 2243365551, 2032793180, 1819690179, 1603914985, 1385304728,
  1163668800, 938783247, 710374261, 478106481, 241552279, 0]

private def c172_out : List Nat :=
[0, 183060556, 365529122, 547405713, 728690342, 909383024, 1089483775, 1268992611, 1447909548, 1626234603,
  1803967794, 1981109139, 2157658657, 2333616367, 2508982289, 2683756443, 2857938850, 3031529531, 3204528507, 3376935801,
  3548751436, 3719975434, 3890607819, 4060648614, 4230097843, 4398955531, 4567221702, 4734896380, 4901979591, 5068471360,
  5234371712, 5399680673, 5564398267, 5728524521, 5892059460, 6055003109, 6217355494, 6379116640, 6540286572, 6700865315,
  6860852893, 7020249332, 7179054655, 7337268886, 7494892049, 7651924166, 7808365261, 7964215355, 8119474469, 8274142624,
  8428219841, 8581706138, 8734601534, 8886906047, 9038619694, 9189742490, 9340274450, 9490215588, 9639565916, 9788325445,
  9936494186, 10084072147, 10231059335, 10377455756, 10523261414, 10668476312, 10813100450, 10957133827, 11100576441, 11243428286,
  11385689355, 11527359639, 11668439126, 11808927803, 11948825653, 12088132658, 12226848795, 12364974041, 12502508368, 12639451745,
  12775804140, 12911565515, 13046735830, 13181315041, 13315303101, 13448699958, 13581505557, 13713719838, 13845342737, 13976374185,
  14106814108, 14236662427, 14365919058, 14494583912, 14622656893, 14750137900, 14877026825, 15003323553, 15129027961, 15254139920,
  15378659292, 15502585931, 15625919681, 15748660394, 15870807932, 15992362166, 16113322974, 16233690244, 16353463877, 16472643780,
  16591229869, 16709222067, 16826620304, 16943424518, 17059634653, 17175250660, 17290272497, 17404700129, 17518533528, 17631772671,
  17744417542, 17856468130, 17967924431, 18078786446, 18189054183, 18298727653, 18407806875, 18516291871, 18624182668, 18731479300,
  18838181806, 18944290229, 19049804617, 19154725022, 19259051500, 19362784112, 19465922922, 19568467998, 19670419412, 19771777240,
  19872541560, 19972712454, 20072290008, 20171274310, 20269665452, 20367463527, 20464668633, 20561280871, 20657300342, 20752727150,
  20847561402, 20941803209, 21035452681, 21128509931, 21220975073, 21312848223, 21404129499, 21494819019, 21584916903, 21674423272,
  21763338248, 21851661953, 21939394511, 22026536046, 22113086683, 22199046547, 22284415762, 22369194454, 22453382747, 22536980766,
  22619988636, 22702406481, 22784234424, 22865472587, 22946121092, 23026180061, 23105649613, 23184529866, 23262820938, 23340522944,
  23417635997, 23494160210, 23570095693, 23645442554, 23720200899, 23794370835, 23867952471, 23940945913, 24013351264, 24085168624,
  24156398090, 24227039754, 24297093705, 24366560027, 24435438804, 24503730116, 24571434037, 24638550636, 24705079978, 24771022122,
  24836377123, 24901145030, 24965325887, 25028919731, 25091926594, 25154346502, 25216179475, 25277425527, 25338084664, 25398156886,
  25457642187, 25516540556, 25574851973, 25632576411, 25689713833, 25746264196, 25802227448, 25857603528, 25912392367, 25966593886,
  26020207996, 26073234599, 26125673588, 26177524845, 26228788241, 26279463638, 26329550887, 26379049825, 26427960280, 26476282066,
  26524014985, 26571158827, 26617713368, 26663678370, 26709053582, 26753838738, 26798033558, 26841637745, 26884650987, 26927072957,
  26968903309, 27010141681, 27050787692, 27090840942, 27130301013, 27169167467, 27207439845, 27245117667, 27282200430, 27318687609,
  27354578653, 27389872988, 27424570012, 27458669096, 27492169583, 27525070786, 27557371986, 27589072433, 27620171341, 27650667887,
  27680561211, 27709850412, 27738534544, 27766612616, 27794083589, 27820946369, 27847199806, 27872842688, 27897873736, 27922291595,
  27946094829, 27969281909, 27991851198, 28013800931, 28035132476, 28055847182, 28075946381, 28095431386, 28114303852, 28132565581,
  28150217817, 28167261785, 28183698669, 28199529659, 28214755927, 28229378629, 28243398901, 28256817837, 28269636539, 28281856091,
  28293477559, 28304501992, 28314930393, 28324763722, 28334002974, 28342649180, 28350703245, 28358166029, 28365038483, 28371321512,
  28377016030, 28382123074, 28386643465, 28390577979, 28393927401, 28396692554, 28398874187, 28400473030, 28401489794, 28401925171,
  28401779835, 28401054471, 28399749746, 28397866276, 28395404659, 28392365505, 28388749404, 28384556989, 28379788812, 28374445311,
  28368526968, 28362034244, 28354968126, 28347328582, 28339116046, 28330330932, 28320973635, 28311044528, 28300543965, 28289472279,
  28277829782, 28265616731, 28252833397, 28239480029, 28225556855, 28211064081, 28196001893, 28180370417, 28164169795, 28147400145,
  28130061564, 28112154126, 28093677844, 28074632746, 28055018838, 28034836100, 28014084490, 27992763942, 27970874364, 27948415642,
  27925387594, 27901790055, 27877622835, 27852885717, 27827578459, 27801700791, 27775252929, 27748235483, 27720648006, 27692490109,
  27663761289, 27634461012, 27604588804, 27574144073, 27543126195, 27511535068, 27479370002, 27446630276, 27413315136, 27379423795,
  27344955432, 27309909193, 27274284288, 27238079791, 27201294741, 27163928138, 27125979051, 27087446404, 27048329082, 27008626039,
  26968336078, 26927458296, 26885991522, 26843934427, 26801285638, 26758043735, 26714207253, 26669774798, 26624744805, 26579115658,
  26532885690, 26486053179, 26438616480, 26390573758, 26341923122, 26292662619, 26242790435, 26192304596, 26141202759, 26089482832,
  26037142579, 25984179563, 25930591510, 25876375810, 25821530073, 25766051492, 25709937398, 25653184970, 25595791283, 25537753335,
  25479068002, 25419732028, 25359742067, 25299094655, 25237786204, 25175813010, 25113171202, 25049856907, 24985865954, 24921194009,
  24855836570, 24789788951, 24723046271, 24655603447, 24587455170, 24518595899, 24449019836, 24378720976, 24307692929, 24235928984,
  24163422077, 24090164757, 24016149145, 23941366893, 23865809126, 23789466404, 23712328579, 23634384737, 23555623081, 23476030775,
  23395593755, 23314296448, 23232121420, 23149048853, 23065054906, 22980676594, 22895912213, 22810760031, 22725218308, 22639346883,
  22553173002, 22466602244, 22379632805, 22292258598, 22204482047, 22116301293, 22027714455, 21938719634, 21849310522, 21759489570,
  21669254817, 21578604282, 21487535962, 21396043313, 21304119705, 21211772180, 21119007865, 21025806149, 20932160173, 20838086484,
  20743578191, 20648637833, 20553287099, 20457490214, 20361240034, 20264539051, 20167394692, 20069794752, 19971736801, 19873218371,
  19774236984, 19674790120, 19574880334, 19474505076, 19373656593, 19272332229, 19170534572, 19068260933, 18965519233, 18862296089,
  18758572515, 18654356449, 18549645008, 18444528884, 18338833775, 18232639963, 18125944433, 18018744130, 17911035955, 17802816767,
  17694083381, 17584832568, 17475055149, 17364753709, 17253924876, 17142565229, 17030671297, 16918239558, 16805260245, 16691735928,
  16577662921, 16463037494, 16347855836, 16232107621, 16115795403, 15998915215, 15881462996, 15763434634, 15644825950, 15525632695,
  15405850549, 15285468193, 15164488095, 15042905712, 14920716420, 14797915514, 14674498207, 14550547400, 14426131466, 14301069060,
  14175369790, 14049013370, 13921994294, 13794322343, 13665976423, 13536950734, 13407334386, 13277026180, 13146019928, 13014309347,
  12881887992, 12748749300, 12614886586, 12480310139, 12344995789, 12208936405, 12072124663, 11934571109, 11796250054, 11657153698,
  11517292740, 11376640231, 11235245355, 11093061242, 10950059625, 10806231487, 10661567539, 10516058273, 10369714786, 10222506154,
  10074422082, 9925452015, 9775585059, 9624832509, 9473160337, 9320556670, 9167009302, 9012539958, 8857119469, 8700682434,
  8543269381, 8384853817, 8225398605, 8064929582, 7903386564, 7740804950, 7577110318, 7412323842, 7246416701, 7079368041,
  6911161921, 6741774033, 6571178864, 6399357478, 6226286200, 6051940488, 5876296570, 5699322086, 5521012947, 5341313765,
  5160192651, 4977615979, 4793547945, 4607950275, 4420783105, 4232002787, 4041563793, 3849416672, 3655519851, 3459801326,
  3262199141, 3062646088, 2861068441, 2657385274, 2451507886, 2243337390, 2032767835, 1819667650, 1603895272, 1385287831,
  1163654719, 938771983, 710365813, 478100849, 241549463, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 615 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 485 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 103211094 104011180 1000000 tailC_130_1024 485 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 336889934466 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    336889934466 * 800086 ^ 120 ≤ 1 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 615, (runPrimalTours 615 130 1024 120 (gsInitList180 615)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 615) (b := 130) (epsP := 1024) (s_sub_b := 485) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 103211094) (bp := 104011180) (p := 800086) (q := 1000000)
    (D := 1000000000) (A := 336889934466) (B := 1) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 615 169 44000 4 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 446) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 615 170 44000 3 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 445) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 615 171 44000 4 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 444) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 615 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 443) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 615 172 44000 4 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 443) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 615 172 44000 18 c171_out = c172_out := by
  have ha0 : runPrimalTours 615 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 615 172 44000 18 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 615 172 44000 t c171_out) (show (18 : Nat) = 14 + 4 from rfl)).trans
      ((runPrimalTours_add 615 172 44000 14 4 c171_out).trans
        ((congrArg (runPrimalTours 615 172 44000 4) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 615 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 615 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 183059429 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 615 W14_D_FIN W14_EPS_172 (runCone 615 w14OuterCone c172_out) = 183059429 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 183059429 D24 (2340687 * 2340687) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 615 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 615 615 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 615 615 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 615, (gsSchedUQ24_180 615 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 615 w14OuterStages = (runPrimalTours 615 172 W14_EPS_172 18 (runPrimalTours 615 171 W14_EPS_172 4 (runPrimalTours 615 170 W14_EPS_172 3 (runPrimalTours 615 169 W14_EPS_172 4 (runPrimalTours 615 130 W14_EPS_PRE 120 (gsInitList180 615)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 615 w14OuterStages = (runPrimalTours 615 172 44000 18 (runPrimalTours 615 171 44000 4 (runPrimalTours 615 170 44000 3 (runPrimalTours 615 169 44000 4 (runPrimalTours 615 130 1024 120 (gsInitList180 615)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 615, (runPrimalTours 615 169 44000 4 (runPrimalTours 615 130 1024 120 (gsInitList180 615))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h_stage0_le r hr
  have h2 : ∀ r ≤ 615, (runPrimalTours 615 170 44000 3 (runPrimalTours 615 169 44000 4 (runPrimalTours 615 130 1024 120 (gsInitList180 615)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  have h3 : ∀ r ≤ 615, (runPrimalTours 615 171 44000 4 (runPrimalTours 615 170 44000 3 (runPrimalTours 615 169 44000 4 (runPrimalTours 615 130 1024 120 (gsInitList180 615))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 18 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 615 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 615) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 615) (le_refl 615)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 615) (le_refl 615)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 183059429 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 615 W14_D_FIN W14_EPS_172
            (runCone 615 w14OuterCone (gsSchedUQ24_180 615 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 615 W14_D_FIN W14_EPS_172 (runCone 615 w14OuterCone c172_out) := hmono_n
      _ = 183059429 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((183059429 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2340687 * 2340687 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
