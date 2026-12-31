import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 596` Hermite Multiplier (`gamma = 1982095 / 10000 = 198.209500`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 170x7 -> 171x2 -> 172x20` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `177480227` (`gamma_exact = 198.209181 <= 198.209500`).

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
def W14_GAMMA_NUM : Nat := 1982095
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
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
[0, 1502903360, 3000754944, 4493554752, 5981302784, 7463999040, 8941643520, 10414236224, 11881777152, 13344266304,
  14801703680, 16254089280, 17701423104, 19143705152, 20580935424, 22013113920, 23440240640, 24862315584, 26279338752, 27691310144,
  29098229760, 30500097600, 31896913664, 33288677952, 34675390464, 36057051200, 37433660160, 38805217344, 40171722752, 41533176384,
  42889578240, 44240928320, 45587226624, 46928473152, 48264667904, 49595810880, 50921902080, 52242941504, 53558929152, 54869865024,
  56175749120, 57476581440, 58772361984, 60063090752, 61348767744, 62629392960, 63904966400, 65175488064, 66440957952, 67701376064,
  68956742400, 70207056960, 71452319744, 72692530752, 73927689984, 75157797440, 76382853120, 77602857024, 78817809152, 80027709504,
  81232558080, 82432354880, 83627099904, 84816793152, 86001434624, 87181024320, 88355562240, 89525048384, 90689482752, 91848865344,
  93003196160, 94152475200, 95296702464, 96435877952, 97570001664, 98699073600, 99823093760, 100942062144, 102055978752, 103164843584,
  104268656640, 105367417920, 106461127424, 107549785152, 108633391104, 109711945280, 110785447680, 111853898304, 112917297152, 113975644224,
  115028939520, 116077183040, 117120374784, 118158514752, 119191602944, 120219639360, 121242624000, 122260556864, 123273437952, 124281267264,
  125284044800, 126281770560, 127274444544, 128262066752, 129244637184, 130222155840, 131194622720, 132162037824, 133124401152, 134081712704,
  135033972480, 135981180480, 136923336704, 137860441152, 138792493824, 139719494720, 140641443840, 141558341184, 142470186752, 143376980544,
  144278722560, 145175412800, 146067051264, 146953637952, 147835172864, 148711656000, 149583087360, 150449466944, 151310794752, 152167070784,
  153018295040, 153864467520, 154705588224, 155541657152, 156372674304, 157198639680, 158019553280, 158835415104, 159646225152, 160451983424,
  161252689920, 162048344640, 162838947584, 163624498752, 164404998144, 165180445760, 165950841600, 166716185664, 167476477952, 168231718464,
  168981907200, 169727044160, 170467129344, 171202162752, 171932144384, 172657074240, 173376952320, 174091778624, 174801553152, 175506275904,
  176205946880, 176900566080, 177590133504, 178274649152, 178954113024, 179628525120, 180297885440, 180962193984, 181621450752, 182275655744,
  182924808960, 183568910400, 184207960064, 184841957952, 185470904064, 186094798400, 186713640960, 187327431744, 187936170752, 188539857984,
  189138493440, 189732077120, 190320609024, 190904089152, 191482517504, 192055894080, 192624218880, 193187491904, 193745713152, 194298882624,
  194847000320, 195390066240, 195928080384, 196461042752, 196988953344, 197511812160, 198029619200, 198542374464, 199050077952, 199552729664,
  200050329600, 200542877760, 201030374144, 201512818752, 201990211584, 202462552640, 202929841920, 203392079424, 203849265152, 204301399104,
  204748481280, 205190511680, 205627490304, 206059417152, 206486292224, 206908115520, 207324887040, 207736606784, 208143274752, 208544890944,
  208941455360, 209332968000, 209719428864, 210100837952, 210477195264, 210848500800, 211214754560, 211575956544, 211932106752, 212283205184,
  212629251840, 212970246720, 213306189824, 213637081152, 213962920704, 214283708480, 214599444480, 214910128704, 215215761152, 215516341824,
  215811870720, 216102347840, 216387773184, 216668146752, 216943468544, 217213738560, 217478956800, 217739123264, 217994237952, 218244300864,
  218489312000, 218729271360, 218964178944, 219194034752, 219418838784, 219638591040, 219853291520, 220062940224, 220267537152, 220467082304,
  220661575680, 220851017280, 221035407104, 221214745152, 221389031424, 221558265920, 221722448640, 221881579584, 222035658752, 222184686144,
  222328661760, 222467585600, 222601457664, 222730277952, 222854046464, 222972763200, 223086428160, 223195041344, 223298602752, 223397112384,
  223490570240, 223578976320, 223662330624, 223740633152, 223813883904, 223882082880, 223945230080, 224003325504, 224056369152, 224104361024,
  224147301120, 224185189440, 224218025984, 224245810752, 224268543744, 224286224960, 224298854400, 224306432064, 224308957952, 224306432064,
  224298854400, 224286224960, 224268543744, 224245810752, 224218025984, 224185189440, 224147301120, 224104361024, 224056369152, 224003325504,
  223945230080, 223882082880, 223813883904, 223740633152, 223662330624, 223578976320, 223490570240, 223397112384, 223298602752, 223195041344,
  223086428160, 222972763200, 222854046464, 222730277952, 222601457664, 222467585600, 222328661760, 222184686144, 222035658752, 221881579584,
  221722448640, 221558265920, 221389031424, 221214745152, 221035407104, 220851017280, 220661575680, 220467082304, 220267537152, 220062940224,
  219853291520, 219638591040, 219418838784, 219194034752, 218964178944, 218729271360, 218489312000, 218244300864, 217994237952, 217739123264,
  217478956800, 217213738560, 216943468544, 216668146752, 216387773184, 216102347840, 215811870720, 215516341824, 215215761152, 214910128704,
  214599444480, 214283708480, 213962920704, 213637081152, 213306189824, 212970246720, 212629251840, 212283205184, 211932106752, 211575956544,
  211214754560, 210848500800, 210477195264, 210100837952, 209719428864, 209332968000, 208941455360, 208544890944, 208143274752, 207736606784,
  207324887040, 206908115520, 206486292224, 206059417152, 205627490304, 205190511680, 204748481280, 204301399104, 203849265152, 203392079424,
  202929841920, 202462552640, 201990211584, 201512818752, 201030374144, 200542877760, 200050329600, 199552729664, 199050077952, 198542374464,
  198029619200, 197511812160, 196988953344, 196461042752, 195928080384, 195390066240, 194847000320, 194298882624, 193745713152, 193187491904,
  192624218880, 192055894080, 191482517504, 190904089152, 190320609024, 189732077120, 189138493440, 188539857984, 187936170752, 187327431744,
  186713640960, 186094798400, 185470904064, 184841957952, 184207960064, 183568910400, 182924808960, 182275655744, 181621450752, 180962193984,
  180297885440, 179628525120, 178954113024, 178274649152, 177590133504, 176900566080, 176205946880, 175506275904, 174801553152, 174091778624,
  173376952320, 172657074240, 171932144384, 171202162752, 170467129344, 169727044160, 168981907200, 168231718464, 167476477952, 166716185664,
  165950841600, 165180445760, 164404998144, 163624498752, 162838947584, 162048344640, 161252689920, 160451983424, 159646225152, 158835415104,
  158019553280, 157198639680, 156372674304, 155541657152, 154705588224, 153864467520, 153018295040, 152167070784, 151310794752, 150449466944,
  149583087360, 148711656000, 147835172864, 146953637952, 146067051264, 145175412800, 144278722560, 143376980544, 142470186752, 141558341184,
  140641443840, 139719494720, 138792493824, 137860441152, 136923336704, 135981180480, 135033972480, 134081712704, 133124401152, 132162037824,
  131194622720, 130222155840, 129244637184, 128262066752, 127274444544, 126281770560, 125284044800, 124281267264, 123273437952, 122260556864,
  121242624000, 120219639360, 119191602944, 118158514752, 117120374784, 116077183040, 115028939520, 113975644224, 112917297152, 111853898304,
  110785447680, 109711945280, 108633391104, 107549785152, 106461127424, 105367417920, 104268656640, 103164843584, 102055978752, 100942062144,
  99823093760, 98699073600, 97570001664, 96435877952, 95296702464, 94152475200, 93003196160, 91848865344, 90689482752, 89525048384,
  88355562240, 87181024320, 86001434624, 84816793152, 83627099904, 82432354880, 81232558080, 80027709504, 78817809152, 77602857024,
  76382853120, 75157797440, 73927689984, 72692530752, 71452319744, 70207056960, 68956742400, 67701376064, 66440957952, 65175488064,
  63904966400, 62629392960, 61348767744, 60063090752, 58772361984, 57476581440, 56175749120, 54869865024, 53558929152, 52242941504,
  50921902080, 49595810880, 48264667904, 46928473152, 45587226624, 44240928320, 42889578240, 41533176384, 40171722752, 38805217344,
  37433660160, 36057051200, 34675390464, 33288677952, 31896913664, 30500097600, 29098229760, 27691310144, 26279338752, 24862315584,
  23440240640, 22013113920, 20580935424, 19143705152, 17701423104, 16254089280, 14801703680, 13344266304, 11881777152, 10414236224,
  8941643520, 7463999040, 5981302784, 4493554752, 3000754944, 1502903360, 0]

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
[0, 215010191, 429300810, 642871855, 855723325, 1067855218, 1279267533, 1489960268, 1699933422, 1909186995,
  2117720986, 2325535394, 2532630220, 2739005463, 2944661124, 3149597204, 3353813704, 3557310625, 3760087968, 3962145735,
  4163483928, 4364102549, 4564001601, 4763181086, 4961641008, 5159381370, 5356402176, 5552703430, 5748285135, 5943147297,
  6137289920, 6330713009, 6523416570, 6715400608, 6906665129, 7097210139, 7287035644, 7476141651, 7664528166, 7852195196,
  8039142749, 8225370832, 8410879452, 8595668616, 8779738333, 8963088610, 9145719455, 9327630876, 9508822882, 9689295480,
  9869048678, 10048082485, 10226396908, 10403991956, 10580867636, 10757023956, 10932460924, 11107178547, 11281176832, 11454455786,
  11627015416, 11798855727, 11969976726, 12140378418, 12310060808, 12479023900, 12647267699, 12814792207, 12981597426, 13147683359,
  13313050006, 13477697367, 13641625441, 13804834226, 13967323719, 14129093915, 14290144809, 14450476394, 14610088660, 14768981598,
  14927155196, 15084609439, 15241344313, 15397359802, 15552655887, 15707232551, 15861089773, 16014227534, 16166645813, 16318344588,
  16469323837, 16619583538, 16769123669, 16917944207, 17066045130, 17213426415, 17360088040, 17506029984, 17651252224, 17795754740,
  17939537511, 18082600517, 18224943739, 18366567158, 18507470756, 18647654517, 18787118424, 18925862463, 19063886619, 19201190879,
  19337775232, 19473639666, 19608784173, 19743208744, 19876913371, 20009898050, 20142162776, 20273707545, 20404532356, 20534637209,
  20664022105, 20792687046, 20920632037, 21047857083, 21174362191, 21300147370, 21425212630, 21549557983, 21673183442, 21796089021,
  21918274737, 22039740607, 22160486651, 22280512889, 22399819342, 22518406034, 22636272990, 22753420235, 22869847797, 22985555704,
  23100543985, 23214812671, 23328361793, 23441191384, 23553301478, 23664692109, 23775363312, 23885315123, 23994547580, 24103060719,
  24210854579, 24317929199, 24424284617, 24529920873, 24634838006, 24739036057, 24842515065, 24945275070, 25047316112, 25148638231,
  25249241465, 25349125854, 25448291437, 25546738251, 25644466333, 25741475719, 25837766445, 25933338544, 26028192050, 26122326994,
  26215743406, 26308441315, 26400420747, 26491681726, 26582224275, 26672048414, 26761154161, 26849541531, 26937210536, 27024161185,
  27110393484, 27195907436, 27280703040, 27364780291, 27448139179, 27530779692, 27612701812, 27693905516, 27774390776, 27854157560,
  27933205828, 28011535536, 28089146632, 28166039059, 28242212752, 28317667639, 28392403640, 28466420666, 28539718621, 28612297398,
  28684156882, 28755296946, 28825717452, 28895418252, 28964399185, 29032660076, 29100200736, 29167020961, 29233120531, 29298499208,
  29363156771, 29427093018, 29490307765, 29552800843, 29614572100, 29675621399, 29735948625, 29795553672, 29854436449, 29912596880,
  29970034902, 30026750468, 30082743542, 30138014101, 30192562136, 30246387649, 30299490654, 30351871175, 30403529249, 30454464922,
  30504678251, 30554169302, 30602938152, 30650984885, 30698309595, 30744912384, 30790793362, 30835952647, 30880390363, 30924106642,
  30967101622, 31009375448, 31050928270, 31091760245, 31131871533, 31171262300, 31209932716, 31247882955, 31285113195, 31321623618,
  31357414414, 31392485784, 31426837932, 31460471062, 31493385381, 31525581093, 31557058406, 31587817525, 31617858655, 31647182006,
  31675787786, 31703676201, 31730847455, 31757301748, 31783039278, 31808060239, 31832364823, 31855953217, 31878825605, 31900982164,
  31922423068, 31943148484, 31963158575, 31982453498, 32001033402, 32018898433, 32036048730, 32052484424, 32068205638, 32083212485,
  32097505070, 32111083487, 32123947822, 32136098149, 32147534530, 32158257018, 32168265652, 32177560460, 32186141456, 32194008641,
  32201162003, 32207601516, 32213327138, 32218338810, 32222636459, 32226219993, 32229089303, 32231244262, 32232684724, 32233410523,
  32233421474, 32232717369, 32231297979, 32229163052, 32226312313, 32222745462, 32218462173, 32213462094, 32207744846, 32201310020,
  32194157179, 32186285854, 32177695546, 32168385720, 32158355807, 32147605201, 32136133257, 32123939291, 32111022575, 32097382339,
  32083017765, 32067927988, 32052112092, 32035569105, 32018297998, 32000297683, 31981567006, 31962104744, 31941909601, 31920980203,
  31899315091, 31876912713, 31853771419, 31829889447, 31805264916, 31779895808, 31753779955, 31726915012, 31699298424, 31670932314,
  31641818850, 31611960081, 31581357892, 31550014216, 31517930949, 31485110670, 31451554598, 31417264558, 31382242341, 31346489698,
  31310008344, 31272799956, 31234866174, 31196208601, 31156828757, 31116728170, 31075908330, 31034370689, 30992116662, 30949147626,
  30905464872, 30861069700, 30815963373, 30770147116, 30723622114, 30676389464, 30628450274, 30579805613, 30530456511, 30480403958,
  30429648905, 30378192263, 30326034901, 30273177597, 30219621140, 30165366278, 30110413720, 30054764130, 29998418133, 29941376986,
  29883642462, 29825214925, 29766094812, 29706282398, 29645777916, 29584581671, 29522693804, 29460114410, 29396844269, 29332883377,
  29268231682, 29202889084, 29136855435, 29070130537, 29002714143, 28934606085, 28865806013, 28796313524, 28726128161, 28655249552,
  28583677131, 28511410277, 28438448454, 28364790925, 28290437336, 28215386975, 28139638919, 28063192183, 27986045717, 27908198407,
  27829649232, 27750396943, 27670440219, 27589777670, 27508407833, 27426329342, 27343540581, 27260039854, 27175825385, 27090895580,
  27005248631, 26918882243, 26831794448, 26743983092, 26655445751, 26566180219, 26476183843, 26385454264, 26293988569, 26201784030,
  26108837718, 26015146567, 25920707413, 25825516928, 25729571615, 25632867858, 25535401887, 25437169772, 25338167431, 25238390566,
  25137834879, 25036495682, 24934368076, 24831446942, 24727726926, 24623202421, 24517867558, 24411716177, 24304741816, 24196937684,
  24088296723, 23978811377, 23868473671, 23757275178, 23645206969, 23532259563, 23418422872, 23303686128, 23188037833, 23071465569,
  22953955929, 22835494364, 22716064976, 22595650279, 22474230832, 22351784791, 22228287245, 22103708498, 21978654102, 21853131980,
  21727128753, 21600625437, 21473629973, 21346139480, 21218244654, 21089771194, 20960799387, 20831326220, 20701348641, 20570863555,
  20439867823, 20308358263, 20176331650, 20043778808, 19910702325, 19777098833, 19642964914, 19508297101, 19373091875, 19237339473,
  19101042468, 18964197179, 18826799880, 18688846763, 18550327505, 18411244667, 18271594283, 18131372299, 17990574606, 17849197029,
  17707235324, 17564685176, 17421535270, 17277788079, 17133439065, 16988483609, 16842917011, 16696734490, 16550018952, 16402838775,
  16255012621, 16106550102, 15957430939, 15807649632, 15657215967, 15506108857, 15354322509, 15201946039, 15048878255, 14895112976,
  14740643926, 14585464667, 14429568644, 14272949180, 14115616572, 13957546657, 13798732314, 13639166227, 13478858951, 13317784805,
  13155936000, 12993323244, 12829919599, 12665774258, 12500840362, 12335089655, 12168513132, 12001101515, 11832845308, 11663755621,
  11493801543, 11322972792, 11151258828, 10978648770, 10805153930, 10630740294, 10455396005, 10279108875, 10101900646, 9923742168,
  9744568058, 9564418864, 9383268114, 9201078693, 9017876460, 8833601255, 8648288502, 8461863806, 8274348368, 8085713396,
  7895938067, 7705006471, 7512894335, 7319576182, 7125033115, 6929241499, 6732176834, 6533815396, 6334124874, 6133101232,
  5930689139, 5726856766, 5521570555, 5314794772, 5106491222, 4896620125, 4685137927, 4471999201, 4257154609, 4040562705,
  3822151625, 3601859571, 3379619514, 3155357933, 2928994137, 2700439702, 2469596066, 2236357669, 2000593416, 1762162342,
  1520902345, 1276623839, 1029104303, 778072077, 523195383, 264053754, 0]

private def eVec130 : List Nat :=
[0, 7379129, 14739901, 22082148, 29405701, 36710393, 43996057, 51262530, 58509645, 65737241,
  72945155, 80133226, 87301293, 94449197, 101576780, 108683884, 115770354, 122836033, 129880767, 136904403,
  143906789, 150887773, 157847206, 164784936, 171700817, 178594701, 185466442, 192315894, 199142912, 205947355,
  212729079, 219487943, 226223807, 232936532, 239625979, 246292012, 252934494, 259553290, 266148266, 272719289,
  279266227, 285788948, 292287324, 298761224, 305210522, 311635089, 318034800, 324409531, 330759157, 337083556,
  343382605, 349656185, 355904175, 362126457, 368322912, 374493425, 380637880, 386756163, 392848158, 398913755,
  404952842, 410965308, 416951044, 422909941, 428841892, 434746790, 440624531, 446475010, 452298124, 458093770,
  463861847, 469602255, 475314895, 480999668, 486656478, 492285228, 497885823, 503458169, 509002172, 514517741,
  520004785, 525463213, 530892937, 536293868, 541665919, 547009004, 552323039, 557607939, 562863622, 568090006,
  573287009, 578454553, 583592559, 588700949, 593779647, 598828577, 603847665, 608836838, 613796023, 618725150,
  623624148, 628492948, 633331483, 638139686, 642917490, 647664833, 652381649, 657067877, 661723455, 666348322,
  670942421, 675505692, 680038079, 684539525, 689009977, 693449379, 697857680, 702234828, 706580772, 710895463,
  715178853, 719430893, 723651539, 727840745, 731998466, 736124660, 740219285, 744282300, 748313664, 752313341,
  756281290, 760217477, 764121864, 767994419, 771835106, 775643894, 779420751, 783165647, 786878551, 790559437,
  794208276, 797825041, 801409709, 804962253, 808482652, 811970881, 815426921, 818850751, 822242351, 825601703,
  828928789, 832223593, 835486100, 838716295, 841914163, 845079694, 848212874, 851313694, 854382143, 857418213,
  860421895, 863393183, 866332070, 869238552, 872112623, 874954281, 877763523, 880540347, 883284754, 885996742,
  888676312, 891323468, 893938211, 896520546, 899070476, 901588007, 904073145, 906525898, 908946272, 911334278,
  913689923, 916013218, 918304176, 920562806, 922789123, 924983139, 927144869, 929274328, 931371532, 933436497,
  935469241, 937469781, 939438137, 941374329, 943278375, 945150299, 946990121, 948797864, 950573551, 952317206,
  954028853, 955708519, 957356229, 958972010, 960555889, 962107894, 963628054, 965116398, 966572957, 967997761,
  969390843, 970752235, 972081972, 973380092, 974646630, 975881627, 977085122, 978257156, 979397773, 980507015,
  981584928, 982631558, 983646952, 984631159, 985584227, 986506208, 987397153, 988257115, 989086148, 989884306,
  990651645, 991388221, 992094093, 992769318, 993413957, 994028070, 994611717, 995164961, 995687866, 996180494,
  996642910, 997075180, 997477371, 997849548, 998191780, 998504134, 998786681, 999039490, 999262632, 999456177,
  999620199, 999754768, 999859959, 999935845, 999982500, 1000000000, 999988420, 999947836, 999878325, 999779964,
  999652831, 999497003, 999312561, 999099582, 998858147, 998588335, 998290228, 997963906, 997609451, 997226945,
  996816470, 996378108, 995911943, 995418059, 994896538, 994347466, 993770926, 993167004, 992535784, 991877353,
  991191795, 990479197, 989739645, 988973226, 988180027, 987360134, 986513636, 985640619, 984741172, 983815383,
  982863339, 981885129, 980880843, 979850568, 978794394, 977712410, 976604705, 975471368, 974312490, 973128161,
  971918469, 970683505, 969423360, 968138123, 966827884, 965492735, 964132766, 962748067, 961338729, 959904843,
  958446499, 956963789, 955456804, 953925634, 952370370, 950791103, 949187925, 947560927, 945910199, 944235832,
  942537919, 940816550, 939071815, 937303807, 935512615, 933698332, 931861049, 930000855, 928117842, 926212101,
  924283723, 922332799, 920359419, 918363674, 916345655, 914305452, 912243155, 910158855, 908052643, 905924686,
  903775153, 901604208, 899412018, 897198744, 894964550, 892709596, 890434042, 888138047, 885821767, 883485359,
  881128978, 878752777, 876356908, 873941523, 871506773, 869052805, 866579769, 864087810, 861577074, 859047705,
  856499848, 853933643, 851349233, 848746757, 846126354, 843488163, 840832319, 838158959, 835468218, 832760228,
  830035124, 827293036, 824534096, 821758432, 818966174, 816157448, 813332383, 810491103, 807633733, 804760397,
  801871218, 798966318, 796045817, 793109836, 790158493, 787191907, 784210195, 781213474, 778201859, 775175464,
  772134403, 769078789, 766008734, 762924349, 759825745, 756713030, 753586313, 750445702, 747291303, 744123224,
  740941568, 737746441, 734537946, 731316186, 728081263, 724833278, 721572332, 718298524, 715011954, 711712719,
  708400917, 705076644, 701739997, 698391071, 695029960, 691656758, 688271558, 684874452, 681465531, 678044888,
  674612611, 671168790, 667713515, 664246873, 660768951, 657279837, 653779617, 650268375, 646746197, 643213167,
  639669369, 636114884, 632549796, 628974186, 625388135, 621791723, 618185030, 614568135, 610941116, 607304052,
  603657019, 600000094, 596333354, 592656874, 588970729, 585274992, 581569739, 577855042, 574130974, 570397606,
  566655011, 562903259, 559142421, 555372567, 551593766, 547806087, 544009598, 540204367, 536390461, 532567947,
  528736891, 524897359, 521049416, 517193127, 513328555, 509455766, 505574821, 501685784, 497796747, 493907710,
  490018673, 486129636, 482240599, 478351562, 474462525, 470573488, 466684451, 462795414, 458906377, 455017340,
  451128303, 447239266, 443350229, 439461192, 435572155, 431683118, 427794081, 423905044, 420016007, 416126970,
  412237933, 408348896, 404459859, 400570822, 396681785, 392792748, 388903711, 385014674, 381125637, 377236600,
  373347563, 369458526, 365569489, 361680452, 357791415, 353902378, 350013341, 346124304, 342235267, 338346230,
  334457193, 330568156, 326679119, 322790082, 318901045, 315012008, 311122971, 307233934, 303344897, 299455860,
  295566823, 291677786, 287788749, 283899712, 280010675, 276121638, 272232601, 268343564, 264454527, 260565490,
  256676453, 252787416, 248898379, 245009342, 241120305, 237231268, 233342231, 229453194, 225564157, 221675120,
  217786083, 213897046, 210008009, 206118972, 202229935, 198340898, 194451861, 190562824, 186673787, 182784750,
  178895713, 175006676, 171117639, 167228602, 163339565, 159450528, 155561491, 151672454, 147783417, 143894380,
  140005343, 136116306, 132227269, 128338232, 124449195, 120560158, 116671121, 112782084, 108893047, 105004010,
  101114973, 97225936, 93336899, 89447862, 85558825, 81669788, 77780751, 73891714, 70002677, 66113640,
  62224603, 58335566, 54446529, 50557492, 46668455, 42779418, 38890380, 35001342, 31112304, 27223266,
  23334228, 19445190, 15556152, 11667114, 7778076, 3889038, 0]

private def u130 : List Nat :=
[0, 215010192, 429300811, 642871856, 855723326, 1067855219, 1279267534, 1489960269, 1699933423, 1909186997,
  2117720988, 2325535396, 2532630222, 2739005465, 2944661126, 3149597206, 3353813706, 3557310627, 3760087971, 3962145738,
  4163483931, 4364102552, 4564001604, 4763181089, 4961641011, 5159381373, 5356402179, 5552703434, 5748285139, 5943147301,
  6137289924, 6330713013, 6523416574, 6715400612, 6906665133, 7097210143, 7287035649, 7476141656, 7664528171, 7852195201,
  8039142754, 8225370837, 8410879457, 8595668621, 8779738338, 8963088615, 9145719461, 9327630882, 9508822888, 9689295486,
  9869048684, 10048082491, 10226396914, 10403991962, 10580867642, 10757023962, 10932460931, 11107178554, 11281176839, 11454455793,
  11627015423, 11798855734, 11969976733, 12140378425, 12310060815, 12479023907, 12647267707, 12814792215, 12981597434, 13147683367,
  13313050014, 13477697375, 13641625449, 13804834234, 13967323727, 14129093923, 14290144817, 14450476403, 14610088669, 14768981607,
  14927155205, 15084609448, 15241344322, 15397359811, 15552655896, 15707232560, 15861089782, 16014227543, 16166645823, 16318344598,
  16469323847, 16619583548, 16769123679, 16917944217, 17066045140, 17213426425, 17360088050, 17506029994, 17651252234, 17795754750,
  17939537521, 18082600528, 18224943750, 18366567169, 18507470767, 18647654528, 18787118435, 18925862474, 19063886630, 19201190890,
  19337775243, 19473639677, 19608784184, 19743208755, 19876913383, 20009898062, 20142162788, 20273707557, 20404532368, 20534637221,
  20664022117, 20792687058, 20920632049, 21047857095, 21174362203, 21300147382, 21425212642, 21549557995, 21673183454, 21796089034,
  21918274750, 22039740620, 22160486664, 22280512902, 22399819355, 22518406047, 22636273003, 22753420248, 22869847810, 22985555717,
  23100543998, 23214812684, 23328361806, 23441191397, 23553301491, 23664692122, 23775363326, 23885315137, 23994547594, 24103060733,
  24210854593, 24317929213, 24424284631, 24529920887, 24634838020, 24739036071, 24842515079, 24945275084, 25047316126, 25148638245,
  25249241479, 25349125868, 25448291451, 25546738265, 25644466347, 25741475733, 25837766460, 25933338559, 26028192065, 26122327009,
  26215743421, 26308441330, 26400420762, 26491681741, 26582224290, 26672048429, 26761154176, 26849541546, 26937210551, 27024161200,
  27110393499, 27195907451, 27280703055, 27364780306, 27448139194, 27530779707, 27612701827, 27693905531, 27774390791, 27854157575,
  27933205843, 28011535551, 28089146648, 28166039075, 28242212768, 28317667655, 28392403656, 28466420682, 28539718637, 28612297414,
  28684156898, 28755296962, 28825717468, 28895418268, 28964399201, 29032660092, 29100200752, 29167020977, 29233120547, 29298499224,
  29363156787, 29427093034, 29490307781, 29552800859, 29614572116, 29675621415, 29735948641, 29795553688, 29854436465, 29912596896,
  29970034918, 30026750484, 30082743558, 30138014117, 30192562152, 30246387665, 30299490670, 30351871191, 30403529265, 30454464938,
  30504678267, 30554169318, 30602938168, 30650984901, 30698309611, 30744912400, 30790793378, 30835952663, 30880390379, 30924106658,
  30967101638, 31009375464, 31050928286, 31091760261, 31131871549, 31171262316, 31209932732, 31247882971, 31285113211, 31321623634,
  31357414430, 31392485800, 31426837948, 31460471078, 31493385397, 31525581109, 31557058422, 31587817541, 31617858671, 31647182022,
  31675787802, 31703676217, 31730847471, 31757301764, 31783039294, 31808060255, 31832364839, 31855953233, 31878825621, 31900982180,
  31922423084, 31943148500, 31963158591, 31982453514, 32001033418, 32018898449, 32036048746, 32052484440, 32068205654, 32083212501,
  32097505086, 32111083503, 32123947838, 32136098165, 32147534546, 32158257034, 32168265668, 32177560476, 32186141472, 32194008657,
  32201162019, 32207601532, 32213327154, 32218338826, 32222636475, 32226220009, 32229089319, 32231244278, 32232684740, 32233410539,
  32233421490, 32232717385, 32231297995, 32229163068, 32226312329, 32222745478, 32218462189, 32213462110, 32207744862, 32201310036,
  32194157195, 32186285870, 32177695562, 32168385736, 32158355823, 32147605217, 32136133273, 32123939307, 32111022591, 32097382355,
  32083017781, 32067928004, 32052112108, 32035569120, 32018298013, 32000297698, 31981567021, 31962104759, 31941909616, 31920980218,
  31899315106, 31876912728, 31853771434, 31829889462, 31805264931, 31779895823, 31753779970, 31726915027, 31699298439, 31670932329,
  31641818865, 31611960096, 31581357907, 31550014231, 31517930964, 31485110685, 31451554613, 31417264573, 31382242356, 31346489713,
  31310008359, 31272799971, 31234866189, 31196208615, 31156828771, 31116728184, 31075908344, 31034370703, 30992116676, 30949147640,
  30905464886, 30861069714, 30815963387, 30770147130, 30723622128, 30676389478, 30628450288, 30579805627, 30530456525, 30480403972,
  30429648919, 30378192277, 30326034915, 30273177611, 30219621154, 30165366292, 30110413734, 30054764143, 29998418146, 29941376999,
  29883642475, 29825214938, 29766094825, 29706282411, 29645777929, 29584581684, 29522693817, 29460114423, 29396844282, 29332883390,
  29268231695, 29202889097, 29136855448, 29070130550, 29002714156, 28934606098, 28865806026, 28796313537, 28726128173, 28655249564,
  28583677143, 28511410289, 28438448466, 28364790937, 28290437348, 28215386987, 28139638931, 28063192195, 27986045729, 27908198419,
  27829649244, 27750396955, 27670440231, 27589777682, 27508407845, 27426329354, 27343540593, 27260039865, 27175825396, 27090895591,
  27005248642, 26918882254, 26831794459, 26743983103, 26655445762, 26566180230, 26476183854, 26385454275, 26293988580, 26201784041,
  26108837729, 26015146578, 25920707424, 25825516939, 25729571626, 25632867868, 25535401897, 25437169782, 25338167441, 25238390576,
  25137834889, 25036495692, 24934368086, 24831446952, 24727726936, 24623202431, 24517867568, 24411716187, 24304741826, 24196937694,
  24088296733, 23978811387, 23868473680, 23757275187, 23645206978, 23532259572, 23418422881, 23303686137, 23188037842, 23071465578,
  22953955938, 22835494373, 22716064985, 22595650288, 22474230841, 22351784800, 22228287254, 22103708507, 21978654110, 21853131988,
  21727128761, 21600625445, 21473629981, 21346139488, 21218244662, 21089771202, 20960799395, 20831326228, 20701348649, 20570863563,
  20439867831, 20308358271, 20176331658, 20043778816, 19910702332, 19777098840, 19642964921, 19508297108, 19373091882, 19237339480,
  19101042475, 18964197186, 18826799887, 18688846770, 18550327512, 18411244674, 18271594290, 18131372306, 17990574613, 17849197036,
  17707235330, 17564685182, 17421535276, 17277788085, 17133439071, 16988483615, 16842917017, 16696734496, 16550018958, 16402838781,
  16255012627, 16106550108, 15957430945, 15807649638, 15657215973, 15506108863, 15354322514, 15201946044, 15048878260, 14895112981,
  14740643931, 14585464672, 14429568649, 14272949185, 14115616577, 13957546662, 13798732319, 13639166232, 13478858956, 13317784810,
  13155936005, 12993323249, 12829919603, 12665774262, 12500840366, 12335089659, 12168513136, 12001101519, 11832845312, 11663755625,
  11493801547, 11322972796, 11151258832, 10978648774, 10805153934, 10630740298, 10455396009, 10279108879, 10101900649, 9923742171,
  9744568061, 9564418867, 9383268117, 9201078696, 9017876463, 8833601258, 8648288505, 8461863809, 8274348371, 8085713399,
  7895938070, 7705006474, 7512894338, 7319576185, 7125033117, 6929241501, 6732176836, 6533815398, 6334124876, 6133101234,
  5930689141, 5726856768, 5521570557, 5314794774, 5106491224, 4896620127, 4685137929, 4471999203, 4257154611, 4040562707,
  3822151626, 3601859572, 3379619515, 3155357934, 2928994138, 2700439703, 2469596067, 2236357670, 2000593417, 1762162343,
  1520902346, 1276623840, 1029104304, 778072078, 523195384, 264053755, 0]

private def c170_out : List Nat :=
[0, 181743742, 362881478, 543413175, 723338801, 902658325, 1081371717, 1259478948, 1436979990, 1613874815,
  1790163396, 1965845707, 2140921724, 2315391422, 2489254777, 2662511767, 2835162369, 3007206561, 3178644323, 3349475634,
  3519700474, 3689318823, 3858330663, 4026735974, 4194534739, 4361726939, 4528312557, 4694291575, 4859663976, 5024429742,
  5188588857, 5352141304, 5515087066, 5677426126, 5839158466, 6000284070, 6160802920, 6320714999, 6480020288, 6638718769,
  6796810424, 6954295233, 7111173176, 7267444233, 7423108383, 7578165604, 7732615874, 7886459168, 8039695463, 8192324733,
  8344346951, 8495762090, 8646570120, 8796771012, 8946364733, 9095351250, 9243730528, 9391502530, 9538667218, 9685224551,
  9831174487, 9976516981, 10121251987, 10265379456, 10408899336, 10551811573, 10694116110, 10835812887, 10976901842, 11117382909,
  11257256018, 11396521098, 11535178072, 11673226860, 11810667378, 11947499539, 12083723249, 12219338412, 12354344926, 12488742685,
  12622531575, 12755711480, 12888282275, 13020243830, 13151596009, 13282338668, 13412471655, 13541994812, 13670907970, 13799210953,
  13926903593, 14053985733, 14180457226, 14306317938, 14431567745, 14556206531, 14680234188, 14803650617, 14926455727, 15048649436,
  15170231669, 15291202359, 15411561448, 15531308883, 15650444620, 15768968623, 15886880861, 16004181311, 16120869956, 16236946786,
  16352411798, 16467264994, 16581506382, 16695135978, 16808153801, 16920559880, 17032354246, 17143536938, 17254107999, 17364067477,
  17473415426, 17582151903, 17690276970, 17797790695, 17904693148, 18010984405, 18116664545, 18221733652, 18326191813, 18430039118,
  18533275662, 18635901543, 18737916863, 18839321726, 18940116239, 19040300511, 19139874659, 19238838797, 19337193043, 19434937518,
  19532072344, 19628597645, 19724513548, 19819820181, 19914517674, 20008606158, 20102085766, 20194956631, 20287218889, 20378872676,
  20469918128, 20560355383, 20650184579, 20739405854, 20828019347, 20916025197, 21003423542, 21090214521, 21176398272, 21261974933,
  21346944641, 21431307533, 21515063744, 21598213410, 21680756664, 21762693638, 21844024462, 21924749266, 22004868177, 22084381321,
  22163288825, 22241590819, 22319287429, 22396378781, 22472864995, 22548746190, 22624022480, 22698693976, 22772760785, 22846223014,
  22919080765, 22991334135, 23062983218, 23134028102, 23204468870, 23274305601, 23343538368, 23412167239, 23480192276, 23547613536,
  23614431070, 23680644923, 23746255133, 23811261732, 23875664745, 23939464193, 24002660090, 24065252442, 24127241247, 24188626495,
  24249408168, 24309586240, 24369160677, 24428131436, 24486498464, 24544261698, 24601421067, 24657976490, 24713927875, 24769275119,
  24824018111, 24878156727, 24931690831, 24984620277, 25036944906, 25088664545, 25139779010, 25190288102, 25240191611, 25289489310,
  25338180959, 25386266302, 25433745069, 25480616973, 25526881711, 25572538962, 25617588389, 25662029634, 25705862323, 25749086061,
  25791700433, 25833705003, 25875099315, 25915882888, 25956055219, 25995615780, 26034564018, 26072899352, 26110621174, 26147728847,
  26184221704, 26220099045, 26255360139, 26290004217, 26324030475, 26357438069, 26390226113, 26422393677, 26453939785, 26484863410,
  26515163471, 26544838829, 26573888282, 26602310560, 26630104315, 26657268116, 26683800437, 26709699644, 26734963969, 26759594867,
  26783593771, 26806962460, 26829702862, 26851816339, 26873304233, 26894167842, 26914408473, 26934027412, 26953025927, 26971405268,
  26989166641, 27006311258, 27022840312, 27038754979, 27054056416, 27068745733, 27082823996, 27096292306, 27109151800, 27121403485,
  27133048324, 27144087370, 27154521631, 27164352122, 27173579981, 27182206128, 27190231437, 27197656790, 27204483108, 27210711235,
  27216341996, 27221376195, 27225814619, 27229658034, 27232907217, 27235562926, 27237625868, 27239096730, 27239976211, 27240264990,
  27239963789, 27239073246, 27237593884, 27235526269, 27232870948, 27229628997, 27225800462, 27221385859, 27216385685, 27210800415,
  27204630503, 27197876382, 27190538464, 27182617139, 27174112742, 27165025620, 27155356098, 27145104480, 27134271047, 27122856058,
  27110859713, 27098282226, 27085123787, 27071384565, 27057064704, 27042164286, 27026683410, 27010622148, 26993980550, 26976758640,
  26958956418, 26940573860, 26921610914, 26902067465, 26881943411, 26861238624, 26839952950, 26818086209, 26795638193, 26772609183,
  26748999860, 26724809835, 26700038778, 26674686241, 26648751747, 26622234878, 26595135096, 26567451831, 26539185041, 26510334088,
  26480898303, 26450876982, 26420269389, 26389074753, 26357292268, 26324921194, 26291960652, 26258409728, 26224267468, 26189532987,
  26154205255, 26118283200, 26081765821, 26044651963, 26006940769, 25968631109, 25929721695, 25890211193, 25850098223, 25809381356,
  25768059237, 25726130337, 25683593076, 25640445820, 25596686883, 25552314652, 25507327326, 25461723044, 25415499884, 25368656063,
  25321189636, 25273098287, 25224379950, 25175032416, 25125053271, 25074440267, 25023190814, 24971302547, 24918772677, 24865598555,
  24811777379, 24757306240, 24702182153, 24646402007, 24589962559, 24532860475, 24475092300, 24416654456, 24357543246, 24297754803,
  24237285261, 24176130449, 24114286034, 24051747510, 23988510188, 23924569180, 23859919394, 23794555509, 23728471969, 23661662960,
  23594122457, 23525844046, 23456820988, 23387046188, 23316512158, 23245210979, 23173134256, 23100273063, 23026617902, 22952158557,
  22876884040, 22800782469, 22723840911, 22646045192, 22567379610, 22487826583, 22407366118, 22325974152, 22244194385, 22162025077,
  22079526067, 21996724600, 21913526256, 21829929232, 21745927439, 21661523303, 21576714963, 21491500540, 21405878133, 21319841435,
  21233392897, 21146530559, 21059252438, 20971556533, 20883436299, 20794885105, 20705909995, 20616518095, 20526688793, 20436415231,
  20345713957, 20254578078, 20163010134, 20071031815, 19978607345, 19885729580, 19792401011, 19698629067, 19604401542, 19509716006,
  19414569990, 19318961017, 19222886568, 19126349196, 19029346353, 18931870285, 18833918336, 18735493094, 18636591870, 18537222585,
  18437371856, 18337020696, 18236177045, 18134838019, 18033094310, 17930771615, 17827950217, 17724627102, 17620799213, 17516463453,
  17411616680, 17306255709, 17200377310, 17093972306, 16987043280, 16879586861, 16771599628, 16663078111, 16554018786, 16444411888,
  16334259985, 16223559392, 16112306380, 16000497137, 15888121336, 15775181533, 15661673759, 15547593955, 15432938008, 15317701738,
  15201880898, 15085471166, 14968461224, 14850853540, 14732643571, 14613826693, 14494398201, 14374353309, 14253774917, 14132731398,
  14011041407, 13888714551, 13765730546, 13642083885, 13517784349, 13392810844, 13267157570, 13140913637, 13013977846, 12886344009,
  12758005842, 12628956902, 12499190624, 12368700324, 12237496291, 12105554355, 11972867386, 11839428059, 11705246920, 11570298279,
  11434574337, 11298085793, 11160805699, 11022783237, 10883971538, 10744342335, 10603886612, 10462595079, 10320458228, 10177487156,
  10033650938, 9888939280, 9743341627, 9596847085, 9449466950, 9301167192, 9151935939, 9001760986, 8850664057, 8698615983,
  8545551363, 8391510725, 8236467575, 8080384778, 7923288169, 7765117565, 7605908365, 7445586147, 7284172085, 7121637358,
  6957961113, 6793127408, 6627111935, 6459889181, 6291440210, 6121741347, 5950768049, 5778496546, 5604894477, 5429957753,
  5253630986, 5075882286, 4896678029, 4715982409, 4533757154, 4349962399, 4164554496, 3977487917, 3788713210, 3598188803,
  3405842693, 3211612922, 3015432283, 2817227050, 2616916297, 2414411323, 2209613242, 2002416102, 1792688331, 1580288368,
  1365053342, 1146792645, 925282323, 700248568, 471356019, 238177048, 0]

private def c171_out : List Nat :=
[0, 179804502, 359009832, 537615982, 715622945, 893030714, 1069839283, 1246048646, 1421658798, 1596669734,
  1771081451, 1944893945, 2118107213, 2290721253, 2462736063, 2634151641, 2804967986, 2975185097, 3144802973, 3313821614,
  3482241019, 3650061189, 3817282123, 3983903822, 4149926286, 4315349515, 4480173509, 4644398269, 4808023794, 4971050085,
  5133477141, 5295304961, 5456533545, 5617162891, 5777192998, 5936623863, 6095455484, 6253687858, 6411320981, 6568354849,
  6724789456, 6880624796, 7035860862, 7190497646, 7344535139, 7497973332, 7650812213, 7803051769, 7954691987, 8105732853,
  8256174349, 8406016457, 8555259158, 8703902431, 8851946252, 8999390596, 9146235436, 9292480743, 9438126486, 9583172631,
  9727619142, 9871465981, 10014713106, 10157360474, 10299408037, 10440855746, 10581703549, 10721951388, 10861599205, 11000646936,
  11139094514, 11276941868, 11414188923, 11550835600, 11686881814, 11822327478, 11957172498, 12091416775, 12225060205, 12358102677,
  12490544077, 12622384281, 12753623161, 12884260580, 13014296395, 13143730454, 13272562596, 13400792651, 13528420458, 13655445866,
  13781868735, 13907688936, 14032906349, 14157520862, 14281532372, 14404940783, 14527746008, 14649947967, 14771546588, 14892541806,
  15012933564, 15132721811, 15251906503, 15370487604, 15488465084, 15605838920, 15722609094, 15838775595, 15954338418, 16069297564,
  16183653040, 16297404858, 16410553036, 16523097598, 16635038574, 16746375999, 16857109911, 16967240355, 17076767379, 17185691037,
  17294011386, 17401728487, 17508842406, 17615353213, 17721260981, 17826565787, 17931267711, 18035366837, 18138863253, 18241757050,
  18344048322, 18445737165, 18546823678, 18647307962, 18747190125, 18846470274, 18945148517, 19043224965, 19140699732, 19237572932,
  19333844683, 19429515103, 19524584311, 19619052429, 19712919578, 19806185883, 19898851467, 19990916456, 20082380975, 20173245151,
  20263509110, 20353172979, 20442236885, 20530700955, 20618565315, 20705830093, 20792495414, 20878561403, 20964028186, 21048895886,
  21133164627, 21216834530, 21299905716, 21382378305, 21464252413, 21545528157, 21626205651, 21706285007, 21785766338, 21864649761,
  21942935389, 22020623332, 22097713698, 22174206591, 22250102111, 22325400355, 22400101417, 22474205388, 22547712357, 22620622406,
  22692935615, 22764652057, 22835771801, 22906294911, 22976221446, 23045551459, 23114284999, 23182422107, 23249962819, 23316907166,
  23383255171, 23449006852, 23514162220, 23578721280, 23642684031, 23706050465, 23768820566, 23830994309, 23892571661, 23953552582,
  24013937023, 24073724926, 24132916224, 24191510840, 24249508689, 24306909675, 24363713691, 24419920621, 24475530338, 24530542706,
  24584957574, 24638774782, 24691994156, 24744615511, 24796638648, 24848063356, 24898889409, 24949116568, 24998744579, 25047773174,
  25096202069, 25144030964, 25191259543, 25237887472, 25283914401, 25329339961, 25374163765, 25418385405, 25462004455, 25505020468,
  25547432975, 25589241484, 25630445481, 25671044427, 25711037758, 25750424883, 25789205183, 25827378012, 25864942692, 25901898515,
  25938244740, 25973980590, 26009105252, 26043617874, 26077517563, 26110803382, 26143474348, 26175529428, 26206967535, 26237787525,
  26267988192, 26297568262, 26326526384, 26354861126, 26382570960, 26409654252, 26436109237, 26461937331, 26487139933, 26511718422,
  26535674521, 26559010100, 26581726467, 26603824911, 26625306679, 26646173025, 26666425184, 26686064372, 26705091789, 26723508589,
  26741315935, 26758514971, 26775106823, 26791092598, 26806473360, 26821250126, 26835423949, 26848995918, 26861966994, 26874338094,
  26886110225, 26897284348, 26907861434, 26917842574, 26927228644, 26936020473, 26944218900, 26951824803, 26958838982, 26965262219,
  26971095277, 26976338900, 26980993813, 26985060752, 26988540433, 26991433523, 26993740669, 26995462530, 26996599745, 26997152996,
  26997122883, 26996509891, 26995314548, 26993537363, 26991179371, 26988240584, 26984721481, 26980622523, 26975944148, 26970686774,
  26964850800, 26958436601, 26951444534, 26943874898, 26935728006, 26927004150, 26917703600, 26907826604, 26897373387, 26886344118,
  26874738978, 26862558125, 26849801696, 26836469805, 26822562503, 26808079857, 26793021910, 26777388681, 26761180165, 26744396333,
  26727037130, 26709102478, 26690592232, 26671506262, 26651844413, 26631606503, 26610792324, 26589401642, 26567434709, 26544892174,
  26521773622, 26498078698, 26473806930, 26448957815, 26423530912, 26397525659, 26370941462, 26343778253, 26316035372, 26287712127,
  26258807792, 26229321610, 26199252788, 26168600499, 26137363982, 26105542337, 26073134630, 26040139888, 26006557206, 25972385534,
  25937623783, 25902270932, 25866325808, 25829787534, 25792654963, 25754926790, 25716601665, 25677678190, 25638154922, 25598030489,
  25557303348, 25515971903, 25474034508, 25431489461, 25388335137, 25344569720, 25300191338, 25255198055, 25209588077, 25163359447,
  25116509839, 25069037176, 25020939239, 24972213605, 24922858016, 24872869875, 24822246808, 24770986019, 24719084852, 24666540498,
  24613350044, 24559510499, 24505018747, 24449871543, 24394065549, 24337597308, 24280463240, 24222659647, 24164182664, 24105028423,
  24045192756, 23984671332, 23923459650, 23861553025, 23798946575, 23735635215, 23671613634, 23606876285, 23541417364, 23475230860,
  23408310374, 23340649182, 23272240208, 23203075985, 23133148616, 23062449733, 22990970438, 22918701264, 22845632032, 22771751794,
  22697048713, 22621509907, 22545121260, 22467867137, 22389730033, 22310690045, 22230723224, 22150370333, 22069629641, 21988499408,
  21907039473, 21825277082, 21743117814, 21660559866, 21577597149, 21494232088, 21410462824, 21326287477, 21241704146, 21156706524,
  21071297062, 20985473799, 20899234754, 20812577925, 20725496766, 20637984648, 20550048613, 20461695788, 20372905562, 20283671076,
  20194008878, 20103912075, 20013383207, 19922443964, 19831058570, 19739219880, 19646930387, 19554197518, 19461009069, 19367362609,
  19273255669, 19178685772, 19083650398, 18988152102, 18892188335, 18795751343, 18698838470, 18601452303, 18503590155, 18405259945,
  18306448292, 18207136208, 18107331633, 18007031682, 17906327049, 17805043430, 17703261108, 17600977069, 17498188256, 17394891572,
  17291083875, 17186761980, 17081922657, 16976556729, 16870666779, 16764249436, 16657301279, 16549818838, 16441798589, 16333230767,
  16224117940, 16114456423, 16004242487, 15893472320, 15782135595, 15670234868, 15557766170, 15444725442, 15331108571, 15216911377,
  15102129612, 14986758956, 14870788090, 14754219482, 14637048589, 14519270787, 14400881371, 14281875554, 14162336238, 14042331794,
  13921680879, 13800393099, 13678448170, 13555840585, 13432580125, 13308645696, 13184031498, 13058826641, 12932929925, 12806335164,
  12679036073, 12551026208, 12422299006, 12292847782, 12162682825, 12031779965, 11900132072, 11767731821, 11634589758, 11500680193,
  11365995327, 11230545859, 11094304841, 10957321455, 10819548832, 10680958705, 10541542058, 10401289601, 10260191825, 10118259828,
  9975462686, 9831790104, 9687231527, 9541776061, 9395435002, 9248174320, 9099982143, 8950846266, 8800788413, 8649779415,
  8497753871, 8344752309, 8190748235, 8035704514, 7879646981, 7722515453, 7564345329, 7405062187, 7244687201, 7083191550,
  6920554381, 6756759752, 6591783355, 6425599676, 6258189781, 6089529994, 5919595772, 5748363344, 5575800351, 5401902703,
  5226615012, 5049905388, 4871740207, 4692083663, 4510897484, 4328141805, 4143772978, 3957745475, 3770009844, 3580524513,
  3389217478, 3196026783, 3000885220, 2803719063, 2604447386, 2402981488, 2199222483, 1993064419, 1784375724, 1573014837,
  1358818887, 1141597266, 921126020, 697131340, 469277867, 237137972, 0]

private def c172_m0 : List Nat :=
[0, 177487305, 354382955, 530686973, 706399382, 881520207, 1056049471, 1229987199, 1403333415, 1576088145,
  1748251413, 1919823245, 2090803666, 2261192701, 2430990375, 2600196714, 2768811744, 2936835489, 3104267975, 3271109227,
  3437359269, 3603018126, 3768085823, 3932562384, 4096447832, 4259742191, 4422445484, 4584557733, 4746078960, 4907009186,
  5067348432, 5227096718, 5386254063, 5544820485, 5702796002, 5860180631, 6016974388, 6173177287, 6328789341, 6483810564,
  6638240966, 6792080557, 6945329346, 7097987340, 7250054545, 7401530964, 7552416600, 7702711454, 7852415524, 8001528808,
  8150051300, 8297982993, 8445323878, 8592073944, 8738233176, 8883801558, 9028779071, 9173165694, 9316961402, 9460166167,
  9602779960, 9744802746, 9886234489, 10027075149, 10167324681, 10306983038, 10446050168, 10584526016, 10722410522, 10859703622,
  10996405247, 11132515323, 11268033771, 11402960507, 11537295442, 11671038480, 11804189519, 11936748451, 12068715161, 12200089528,
  12330871421, 12461060703, 12590657227, 12719660837, 12848071386, 12975888735, 13103112754, 13229743322, 13355780328, 13481223672,
  13606073262, 13730329013, 13853990847, 13977058695, 14099532495, 14221412191, 14342697734, 14463389082, 14583486200, 14702989059,
  14821897637, 14940211918, 15057931891, 15175057552, 15291588902, 15407525948, 15522868702, 15637617182, 15751771410, 15865331415,
  15978297229, 16090668892, 16202446446, 16313629940, 16424219425, 16534214958, 16643616600, 16752424414, 16860638469, 16968258837,
  17075285593, 17181718816, 17287558588, 17392804994, 17497458123, 17601518066, 17704984917, 17807858773, 17910139735, 18011827905,
  18112923387, 18213426287, 18313336716, 18412654786, 18511380608, 18609514297, 18707055969, 18804005741, 18900363731, 18996130060,
  19091304849, 19185888219, 19279880294, 19373281196, 19466091050, 19558309981, 19649938113, 19740975572, 19831422482, 19921278968,
  20010545155, 20099221168, 20187307130, 20274803165, 20361709396, 20448025944, 20533752930, 20618890474, 20703438695, 20787397709,
  20870767632, 20953548578, 21035740659, 21117343986, 21198358666, 21278784805, 21358622510, 21437871890, 21516533051, 21594606097,
  21672091128, 21748988239, 21825297524, 21901019071, 21976152966, 22050699291, 22124658126, 22198029546, 22270813620, 22343010412,
  22414619983, 22485642386, 22556077671, 22625925881, 22695187055, 22763861224, 22831948414, 22899448645, 22966361930, 23032688276,
  23098427683, 23163580146, 23228145653, 23292124184, 23355515712, 23418320201, 23480537607, 23542167878, 23603210954, 23663666765,
  23723535232, 23782816267, 23841509772, 23899615640, 23957133752, 24014063980, 24070406186, 24126160220, 24181325921, 24235903115,
  24289891617, 24343291229, 24396101741, 24448322929, 24499954556, 24550996370, 24601448105, 24651309481, 24700580202, 24749259955,
  24797348413, 24844845231, 24891750046, 24938062478, 24983782127, 25028908575, 25073441383, 25117380093, 25160724224, 25203473274,
  25245626718, 25287184005, 25328144561, 25368507784, 25408273045, 25447439687, 25486007023, 25523974335, 25561340872, 25598105849,
  25634268443, 25669827793, 25704782998, 25739133113, 25772877147, 25806014060, 25838542759, 25870462094, 25901770853, 25932467756,
  25962551450, 25992020498, 26020873370, 26049108430, 26076723914, 26103721189, 26130101604, 26155866491, 26181017165, 26205555279,
  26229482636, 26252800480, 26275510036, 26297612488, 26319109026, 26340000823, 26360289034, 26379974796, 26399059204, 26417543358,
  26435428343, 26452715226, 26469405054, 26485498832, 26500997519, 26515902111, 26530213639, 26543933007, 26557061076, 26569598797,
  26581547075, 26592906825, 26603679083, 26613864670, 26623464362, 26632478945, 26640909242, 26648756002, 26656019954, 26662701810,
  26668802263, 26674321986, 26679261664, 26683621964, 26687403503, 26690606878, 26693232700, 26695281559, 26696754088, 26697650839,
  26697972250, 26697718802, 26696890958, 26695489705, 26693515010, 26690967307, 26687847011, 26684154516, 26679890197, 26675054407,
  26669647478, 26663669724, 26657121401, 26650002780, 26642314110, 26634055619, 26625227514, 26615829980, 26605863144, 26595327147,
  26584222109, 26572548126, 26560305271, 26547493559, 26534113017, 26520163651, 26505645442, 26490558347, 26474902300, 26458677210,
  26441882962, 26424519375, 26406586284, 26388083498, 26369010802, 26349367952, 26329154680, 26308371200, 26287018124, 26265095004,
  26242601452, 26219536964, 26195901006, 26171693105, 26146912669, 26121559073, 26095632216, 26069131408, 26042055928, 26014405022,
  25986177903, 25957373751, 25927991711, 25898030993, 25867490672, 25836369785, 25804667334, 25772382387, 25739513869, 25706060665,
  25672021729, 25637395864, 25602182167, 25566379466, 25529986433, 25493001695, 25455423833, 25417251381, 25378482945, 25339116960,
  25299151811, 25258585830, 25217417296, 25175644563, 25133265798, 25090279108, 25046682541, 25002474282, 24957652358, 24912214427,
  24866158395, 24819482028, 24772182887, 24724258699, 24675706855, 24626524964, 24576710219, 24526259952, 24475171341, 24423441462,
  24371067313, 24318045769, 24264373575, 24210047385, 24155063734, 24099419035, 24043109584, 23986131510, 23928480940, 23870153703,
  23811145465, 23751451724, 23691067794, 23629988795, 23568209643, 23505725030, 23442529413, 23378616996, 23313981773, 23248617356,
  23182517032, 23115673738, 23048080022, 22979728006, 22910609342, 22840715154, 22770036004, 22698561742, 22626281455, 22553183347,
  22479254581, 22404481093, 22328847309, 22252335797, 22174926738, 22096596292, 22017881481, 21938780601, 21859291920, 21779413698,
  21699205774, 21618695393, 21537788135, 21456482197, 21374771490, 21292658440, 21210141187, 21127217850, 21043886530, 20960140918,
  20875983466, 20791412214, 20706425179, 20621020360, 20535191212, 20448931104, 20362247080, 20275146266, 20187608050, 20099625574,
  20011215386, 19922370593, 19833093735, 19743406502, 19653273118, 19562686439, 19471648956, 19380168098, 19288231659, 19195837209,
  19102982279, 19009664393, 18915881030, 18821634744, 18726922987, 18631738005, 18536077142, 18439942986, 18343332848, 18246254649,
  18148695006, 18050634933, 17952082368, 17853034428, 17753581805, 17653550196, 17553019884, 17451987855, 17350451052, 17248406378,
  17145850691, 17042780806, 16939193494, 16835079576, 16730441636, 16625276303, 16519580157, 16413349726, 16306581487, 16199265675,
  16091404858, 15982995351, 15874033425, 15764515268, 15654430553, 15543781836, 15432565148, 15320776430, 15208411569, 15095466385,
  14981936631, 14867817986, 14753099130, 14637782532, 14521863649, 14405337857, 14288200451, 14170446645, 14052159339, 13933406906,
  13814008001, 13693972231, 13573279312, 13451923737, 13329915287, 13207232868, 13083870680, 12959917833, 12835273128, 12709930377,
  12583883297, 12457125443, 12329650252, 12201451038, 12072538092, 11942887242, 11812491359, 11681343118, 11549453065, 11416795510,
  11283362655, 11149165197, 11014176189, 10878444814, 10741924201, 10604586085, 10466421448, 10327421001, 10187575236, 10046895250,
  9905350118, 9762929546, 9619622980, 9475419524, 9330330475, 9184321803, 9037381636, 8889497769, 8740691926, 8590934938,
  8440161404, 8288411852, 8135659788, 7981868077, 7827062554, 7671183036, 7514264922, 7356233790, 7197110814, 7036867173,
  6875482014, 6712939395, 6549215008, 6384283340, 6218125455, 6050717678, 5882035466, 5712055049, 5540744066, 5368098428,
  5194062747, 5018605133, 4841691962, 4663287428, 4483353259, 4301849590, 4118732773, 3933957280, 3747473659, 3559240338,
  3369185314, 3177246629, 2983357077, 2787442930, 2589423264, 2389209376, 2186702381, 1981796327, 1774359643, 1564250766,
  1351306826, 1135337215, 916117979, 693375310, 466773847, 235885962, 0]

private def c172_out : List Nat :=
[0, 177480640, 354369647, 530667044, 706372855, 881487104, 1056009815, 1229941013, 1403280722, 1576028968,
  1748185775, 1919751169, 2090725176, 2261107820, 2430899127, 2600099123, 2768707833, 2936725283, 3104151498, 3270986503,
  3437230323, 3602882982, 3767944505, 3932414917, 4096294241, 4259582501, 4422279719, 4584385918, 4745901120, 4906825347,
  5067158619, 5226900956, 5386052378, 5544612903, 5702582549, 5859961332, 6016749269, 6172946374, 6328552661, 6483568142,
  6637992829, 6791826731, 6945069858, 7097722216, 7249783811, 7401254647, 7552134727, 7702424052, 7852122620, 8001230428,
  8149747472, 8297673744, 8445009235, 8591753934, 8737907827, 8883470897, 9028443126, 9172824492, 9316614970, 9459814534,
  9602423153, 9744440793, 9885867418, 10026702987, 10166947457, 10306600780, 10445662905, 10584133776, 10722013333, 10859301512,
  10995998244, 11132103456, 11267617068, 11402538997, 11536869153, 11670607441, 11803753759, 11936307999, 12068270046, 12199639778,
  12330417065, 12460601770, 12590193746, 12719192837, 12847598896, 12975411785, 13102631373, 13229257539, 13355290173, 13480729174,
  13605574450, 13729825916, 13853483495, 13976547118, 14099016721, 14220892250, 14342173656, 14462860896, 14582953936, 14702452747,
  14821357306, 14939667598, 15057383612, 15174505343, 15291032793, 15406965968, 15522304882, 15637049551, 15751199999, 15864756253,
  15977718346, 16090086317, 16201860210, 16313040072, 16423625955, 16533617916, 16643016015, 16751820317, 16860030890, 16967647805,
  17074671138, 17181100968, 17286937377, 17392180450, 17496830275, 17600886944, 17704350551, 17807221194, 17909498972, 18011183988,
  18112276345, 18212776150, 18312683515, 18411998550, 18510721367, 18608852081, 18706390807, 18803337663, 18899692767, 18995456240,
  19090628202, 19185208775, 19279198082, 19372596247, 19465403393, 19557619645, 19649245128, 19740279967, 19830724287, 19920578213,
  20009841869, 20098515380, 20186598870, 20274092462, 20360996279, 20447310443, 20533035074, 20618170292, 20702716216, 20786672963,
  20870040648, 20952819385, 21035009287, 21116610463, 21197623021, 21278047067, 21357882708, 21437130053, 21515789208, 21593860277,
  21671343359, 21748238551, 21824545945, 21900265630, 21975397691, 22049942212, 22123899271, 22197268943, 22270051297, 22342246399,
  22413854307, 22484875076, 22555308755, 22625155388, 22694415012, 22763087660, 22831173357, 22898672123, 22965583971, 23031908908,
  23097646934, 23162798044, 23227362226, 23291339460, 23354729718, 23417532965, 23479749157, 23541378242, 23602420159, 23662874839,
  23722742203, 23782022162, 23840714618, 23898819464, 23956336582, 24013265843, 24069607109, 24125360230, 24180525045, 24235101380,
  24289089050, 24342487857, 24395297591, 24447518027, 24499148929, 24550190045, 24600641109, 24650501840, 24699771942, 24748451103,
  24796538996, 24844035275, 24890939577, 24937251522, 24982970710, 25028096723, 25072629122, 25116567449, 25159911224, 25202659944,
  25244813083, 25286370091, 25327330393, 25367693388, 25407458447, 25446624913, 25485192098, 25523159285, 25560525722, 25597290623,
  25633453167, 25669012492, 25703967697, 25738317837, 25772061921, 25805198909, 25837727708, 25869647168, 25900956076, 25931653153,
  25961737045, 25991206316, 26020059436, 26048294768, 26075910548, 26102908143, 26129288903, 26155054159, 26180205225, 26204743755,
  26228671552, 26251989859, 26274699902, 26296802863, 26318299934, 26339192286, 26359481075, 26379167438, 26398252468, 26416737268,
  26434622921, 26451910493, 26468601032, 26484695543, 26500194985, 26515100353, 26529412678, 26543132865, 26556261774, 26568800356,
  26580749516, 26592110169, 26602883350, 26613069881, 26622670538, 26631686106, 26640117408, 26647965193, 26655230191, 26661913112,
  26668014649, 26673535476, 26678476278, 26682837721, 26686620422, 26689824979, 26692452002, 26694502081, 26695975849, 26696873857,
  26697196544, 26696944391, 26696117860, 26694717938, 26692744592, 26690198257, 26687079347, 26683388256, 26679125358, 26674291006,
  26668885534, 26662909253, 26656362421, 26649245308, 26641558163, 26633301215, 26624474670, 26615078713, 26605113470, 26594579083,
  26583475671, 26571803331, 26559562136, 26546752099, 26533373249, 26519425591, 26504909105, 26489823750, 26474169459, 26457946140,
  26441153679, 26423791894, 26405860621, 26387359669, 26368288821, 26348647835, 26328436442, 26307654856, 26286303689, 26264382493,
  26241890879, 26218828344, 26195194354, 26170988436, 26146209996, 26120858411, 26094933579, 26068434810, 26041361383, 26013712544,
  25985487506, 25956685449, 25927305518, 25897346923, 25866808738, 25835690001, 25803989713, 25771706943, 25738840615, 25705389614,
  25671352894, 25636729258, 25601517803, 25565717357, 25529326592, 25492344135, 25454768566, 25416598419, 25377832301, 25338468647,
  25298505841, 25257942215, 25216776048, 25175005695, 25132629321, 25089645035, 25046050884, 25001845053, 24957025569, 24911590089,
  24865536520, 24818862627, 24771565972, 24723644282, 24675094947, 24625915577, 24576103364, 24525655639, 24474569582, 24422842268,
  24370470695, 24317451738, 24263782142, 24209458561, 24154477529, 24098835460, 24042528650, 23985553227, 23927905319, 23869580754,
  23810575199, 23750884151, 23690502925, 23629426640, 23567650212, 23505168333, 23441975460, 23378065797, 23313433338, 23248071694,
  23181974154, 23115133653, 23047542740, 22979193537, 22910077695, 22840186339, 22769510030, 22698038619, 22625761192, 22552665953,
  22478740065, 22403969465, 22328338578, 22251829972, 22174423828, 22096096306, 22017384419, 21938286463, 21858800706, 21778925408,
  21698720408, 21618212951, 21537308617, 21456005603, 21374297820, 21292187693, 21209673363, 21126752950, 21043424553, 20959681865,
  20875527337, 20790959009, 20705974898, 20620573003, 20534746779, 20448489595, 20361808495, 20274710605, 20187175313, 20099195761,
  20010788497, 19921946628, 19832672694, 19742988385, 19652857925, 19562274170, 19471239611, 19379761677, 19287828162, 19195436636,
  19102584630, 19009269667, 18915489228, 18821245866, 18726537033, 18631354975, 18535697036, 18439565804, 18342958590, 18245883315,
  18148326596, 18050269446, 17951719805, 17852674789, 17753225090, 17653196405, 17552669017, 17451639912, 17350106033, 17248064283,
  17145511520, 17042444559, 16938860170, 16834749176, 16730114160, 16624951751, 16519258528, 16413031021, 16306265706, 16198952818,
  16091094925, 15982688342, 15873729340, 15764214107, 15654132316, 15543486523, 15432272759, 15320486965, 15208125028, 15095182768,
  14981655938, 14867540216, 14752824284, 14637510610, 14521594651, 14405071783, 14287937301, 14170186419, 14051902037, 13933152528,
  13813756547, 13693723701, 13573033706, 13451681055, 13329675529, 13206996034, 13083636770, 12959686847, 12835045066, 12709705239,
  12583661082, 12456906152, 12329433884, 12201237594, 12072327571, 11942679645, 11812286686, 11681141369, 11549254240, 11416599609,
  11283169677, 11148975143, 11013989059, 10878260607, 10741742918, 10604407725, 10466246012, 10327248489, 10187405648, 10046728586,
  9905186378, 9762768730, 9619465087, 9475264555, 9330178430, 9184172682, 9037235439, 8889354496, 8740551577, 8590797513,
  8440026903, 8288280275, 8135531135, 7981742348, 7826939749, 7671063155, 7514147965, 7356119757, 7196999705, 7036758988,
  6875376753, 6712837058, 6549115595, 6384186851, 6218031890, 6050627037, 5881947749, 5711970256, 5540662197, 5368019483,
  5193986726, 5018532036, 4841621789, 4663220179, 4483288934, 4301788189, 4118674296, 3933901727, 3747421030, 3559190633,
  3369138533, 3177202772, 2983316143, 2787404920, 2589388177, 2389177213, 2186673142, 1981770012, 1774336251, 1564230298,
  1351289282, 1135322595, 916106283, 693366538, 466767999, 235883038, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 596 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 466 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 101704116 102492520 1000000 tailC_130_1024 466 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 318549113175 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    318549113175 * 788404 ^ 100 ≤ 16 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 16 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 596, (runPrimalTours 596 130 1024 100 (gsInitList180 596)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 596) (b := 130) (epsP := 1024) (s_sub_b := 466) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 101704116) (bp := 102492520) (p := 788404) (q := 1000000)
    (D := 1000000000) (A := 318549113175) (B := 16) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 596 170 44000 7 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 426) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 596 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 425) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 596 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 424) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 596 172 44000 6 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 424) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 596 172 44000 20 c171_out = c172_out := by
  have ha0 : runPrimalTours 596 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 596 172 44000 20 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 596 172 44000 t c171_out) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 596 172 44000 14 6 c171_out).trans
        ((congrArg (runPrimalTours 596 172 44000 6) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 596 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 596 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 177480227 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 596 W14_D_FIN W14_EPS_172 (runCone 596 w14OuterCone c172_out) = 177480227 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 177480227 D24 (1982095 * 1982095) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 596 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 596 596 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 596 596 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 596, (gsSchedUQ24_180 596 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 596 w14OuterStages = (runPrimalTours 596 172 W14_EPS_172 20 (runPrimalTours 596 171 W14_EPS_172 2 (runPrimalTours 596 170 W14_EPS_172 7 (runPrimalTours 596 130 W14_EPS_PRE 100 (gsInitList180 596))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 596 w14OuterStages = (runPrimalTours 596 172 44000 20 (runPrimalTours 596 171 44000 2 (runPrimalTours 596 170 44000 7 (runPrimalTours 596 130 1024 100 (gsInitList180 596))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 596, (runPrimalTours 596 170 44000 7 (runPrimalTours 596 130 1024 100 (gsInitList180 596))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h_stage0_le r hr
  have h2 : ∀ r ≤ 596, (runPrimalTours 596 171 44000 2 (runPrimalTours 596 170 44000 7 (runPrimalTours 596 130 1024 100 (gsInitList180 596)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 596 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 596) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 596) (le_refl 596)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 596) (le_refl 596)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 177480227 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 596 W14_D_FIN W14_EPS_172
            (runCone 596 w14OuterCone (gsSchedUQ24_180 596 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 596 W14_D_FIN W14_EPS_172 (runCone 596 w14OuterCone c172_out) := hmono_n
      _ = 177480227 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((177480227 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1982095 * 1982095 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
