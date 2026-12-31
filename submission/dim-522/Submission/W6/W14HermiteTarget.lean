import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 522` Hermite Multiplier (`gamma = 1039975 / 10000 = 103.997500`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 170x3 -> 171x5 -> 172x23` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `155839090` (`gamma_exact = 103.997494 <= 103.997500`).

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
def W14_GAMMA_NUM : Nat := 1039975
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 170 3 W14_EPS_172
  , .primal 171 5 W14_EPS_172
  , .primal 172 23 W14_EPS_172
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
[0, 1315987648, 2626923520, 3932807616, 5233639936, 6529420480, 7820149248, 9105826240, 10386451456, 11662024896,
  12932546560, 14198016448, 15458434560, 16713800896, 17964115456, 19209378240, 20449589248, 21684748480, 22914855936, 24139911616,
  25359915520, 26574867648, 27784768000, 28989616576, 30189413376, 31384158400, 32573851648, 33758493120, 34938082816, 36112620736,
  37282106880, 38446541248, 39605923840, 40760254656, 41909533696, 43053760960, 44192936448, 45327060160, 46456132096, 47580152256,
  48699120640, 49813037248, 50921902080, 52025715136, 53124476416, 54218185920, 55306843648, 56390449600, 57469003776, 58542506176,
  59610956800, 60674355648, 61732702720, 62785998016, 63834241536, 64877433280, 65915573248, 66948661440, 67976697856, 68999682496,
  70017615360, 71030496448, 72038325760, 73041103296, 74038829056, 75031503040, 76019125248, 77001695680, 77979214336, 78951681216,
  79919096320, 80881459648, 81838771200, 82791030976, 83738238976, 84680395200, 85617499648, 86549552320, 87476553216, 88398502336,
  89315399680, 90227245248, 91134039040, 92035781056, 92932471296, 93824109760, 94710696448, 95592231360, 96468714496, 97340145856,
  98206525440, 99067853248, 99924129280, 100775353536, 101621526016, 102462646720, 103298715648, 104129732800, 104955698176, 105776611776,
  106592473600, 107403283648, 108209041920, 109009748416, 109805403136, 110596006080, 111381557248, 112162056640, 112937504256, 113707900096,
  114473244160, 115233536448, 115988776960, 116738965696, 117484102656, 118224187840, 118959221248, 119689202880, 120414132736, 121134010816,
  121848837120, 122558611648, 123263334400, 123963005376, 124657624576, 125347192000, 126031707648, 126711171520, 127385583616, 128054943936,
  128719252480, 129378509248, 130032714240, 130681867456, 131325968896, 131965018560, 132599016448, 133227962560, 133851856896, 134470699456,
  135084490240, 135693229248, 136296916480, 136895551936, 137489135616, 138077667520, 138661147648, 139239576000, 139812952576, 140381277376,
  140944550400, 141502771648, 142055941120, 142604058816, 143147124736, 143685138880, 144218101248, 144746011840, 145268870656, 145786677696,
  146299432960, 146807136448, 147309788160, 147807388096, 148299936256, 148787432640, 149269877248, 149747270080, 150219611136, 150686900416,
  151149137920, 151606323648, 152058457600, 152505539776, 152947570176, 153384548800, 153816475648, 154243350720, 154665174016, 155081945536,
  155493665280, 155900333248, 156301949440, 156698513856, 157090026496, 157476487360, 157857896448, 158234253760, 158605559296, 158971813056,
  159333015040, 159689165248, 160040263680, 160386310336, 160727305216, 161063248320, 161394139648, 161719979200, 162040766976, 162356502976,
  162667187200, 162972819648, 163273400320, 163568929216, 163859406336, 164144831680, 164425205248, 164700527040, 164970797056, 165236015296,
  165496181760, 165751296448, 166001359360, 166246370496, 166486329856, 166721237440, 166951093248, 167175897280, 167395649536, 167610350016,
  167819998720, 168024595648, 168224140800, 168418634176, 168608075776, 168792465600, 168971803648, 169146089920, 169315324416, 169479507136,
  169638638080, 169792717248, 169941744640, 170085720256, 170224644096, 170358516160, 170487336448, 170611104960, 170729821696, 170843486656,
  170952099840, 171055661248, 171154170880, 171247628736, 171336034816, 171419389120, 171497691648, 171570942400, 171639141376, 171702288576,
  171760384000, 171813427648, 171861419520, 171904359616, 171942247936, 171975084480, 172002869248, 172025602240, 172043283456, 172055912896,
  172063490560, 172066016448, 172063490560, 172055912896, 172043283456, 172025602240, 172002869248, 171975084480, 171942247936, 171904359616,
  171861419520, 171813427648, 171760384000, 171702288576, 171639141376, 171570942400, 171497691648, 171419389120, 171336034816, 171247628736,
  171154170880, 171055661248, 170952099840, 170843486656, 170729821696, 170611104960, 170487336448, 170358516160, 170224644096, 170085720256,
  169941744640, 169792717248, 169638638080, 169479507136, 169315324416, 169146089920, 168971803648, 168792465600, 168608075776, 168418634176,
  168224140800, 168024595648, 167819998720, 167610350016, 167395649536, 167175897280, 166951093248, 166721237440, 166486329856, 166246370496,
  166001359360, 165751296448, 165496181760, 165236015296, 164970797056, 164700527040, 164425205248, 164144831680, 163859406336, 163568929216,
  163273400320, 162972819648, 162667187200, 162356502976, 162040766976, 161719979200, 161394139648, 161063248320, 160727305216, 160386310336,
  160040263680, 159689165248, 159333015040, 158971813056, 158605559296, 158234253760, 157857896448, 157476487360, 157090026496, 156698513856,
  156301949440, 155900333248, 155493665280, 155081945536, 154665174016, 154243350720, 153816475648, 153384548800, 152947570176, 152505539776,
  152058457600, 151606323648, 151149137920, 150686900416, 150219611136, 149747270080, 149269877248, 148787432640, 148299936256, 147807388096,
  147309788160, 146807136448, 146299432960, 145786677696, 145268870656, 144746011840, 144218101248, 143685138880, 143147124736, 142604058816,
  142055941120, 141502771648, 140944550400, 140381277376, 139812952576, 139239576000, 138661147648, 138077667520, 137489135616, 136895551936,
  136296916480, 135693229248, 135084490240, 134470699456, 133851856896, 133227962560, 132599016448, 131965018560, 131325968896, 130681867456,
  130032714240, 129378509248, 128719252480, 128054943936, 127385583616, 126711171520, 126031707648, 125347192000, 124657624576, 123963005376,
  123263334400, 122558611648, 121848837120, 121134010816, 120414132736, 119689202880, 118959221248, 118224187840, 117484102656, 116738965696,
  115988776960, 115233536448, 114473244160, 113707900096, 112937504256, 112162056640, 111381557248, 110596006080, 109805403136, 109009748416,
  108209041920, 107403283648, 106592473600, 105776611776, 104955698176, 104129732800, 103298715648, 102462646720, 101621526016, 100775353536,
  99924129280, 99067853248, 98206525440, 97340145856, 96468714496, 95592231360, 94710696448, 93824109760, 92932471296, 92035781056,
  91134039040, 90227245248, 89315399680, 88398502336, 87476553216, 86549552320, 85617499648, 84680395200, 83738238976, 82791030976,
  81838771200, 80881459648, 79919096320, 78951681216, 77979214336, 77001695680, 76019125248, 75031503040, 74038829056, 73041103296,
  72038325760, 71030496448, 70017615360, 68999682496, 67976697856, 66948661440, 65915573248, 64877433280, 63834241536, 62785998016,
  61732702720, 60674355648, 59610956800, 58542506176, 57469003776, 56390449600, 55306843648, 54218185920, 53124476416, 52025715136,
  50921902080, 49813037248, 48699120640, 47580152256, 46456132096, 45327060160, 44192936448, 43053760960, 41909533696, 40760254656,
  39605923840, 38446541248, 37282106880, 36112620736, 34938082816, 33758493120, 32573851648, 31384158400, 30189413376, 28989616576,
  27784768000, 26574867648, 25359915520, 24139911616, 22914855936, 21684748480, 20449589248, 19209378240, 17964115456, 16713800896,
  15458434560, 14198016448, 12932546560, 11662024896, 10386451456, 9105826240, 7820149248, 6529420480, 5233639936, 3932807616,
  2626923520, 1315987648, 0]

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
[0, 188527522, 376335741, 563424651, 749794243, 935444506, 1120375429, 1304586998, 1488079197, 1670852011,
  1852905422, 2034239411, 2214853959, 2394749045, 2573924649, 2752380749, 2930117323, 3107134349, 3283431805, 3459009668,
  3633867916, 3808006526, 3981425477, 4154124746, 4326104312, 4497364153, 4667904249, 4837724580, 5006825127, 5175205871,
  5342866795, 5509807881, 5676029113, 5841530477, 6006311958, 6170373543, 6333715221, 6496336980, 6658238812, 6819420708,
  6979882661, 7139624665, 7298646716, 7456948810, 7614530946, 7771393124, 7927535345, 8082957611, 8237659927, 8391642298,
  8544904731, 8697447235, 8849269820, 9000372498, 9150755282, 9300418186, 9449361227, 9597584422, 9745087791, 9891871354,
  10037935132, 10183279149, 10327903430, 10471808001, 10614992888, 10757458120, 10899203726, 11040229737, 11180536184, 11320123100,
  11458990519, 11597138475, 11734567003, 11871276140, 12007265922, 12142536387, 12277087572, 12410919517, 12544032260, 12676425841,
  12808100300, 12939055676, 13069292009, 13198809339, 13327607706, 13455687150, 13583047710, 13709689424, 13835612332, 13960816471,
  14085301878, 14209068589, 14332116640, 14454446065, 14576056896, 14696949165, 14817122902, 14936578136, 15055314893, 15173333197,
  15290633071, 15407214535, 15523077607, 15638222302, 15752648632, 15866356606, 15979346230, 16091617507, 16203170436, 16314005012,
  16424121226, 16533519064, 16642198509, 16750159538, 16857402123, 16963926232, 17069731825, 17174818858, 17279187279, 17382837031,
  17485768049, 17587980261, 17689473587, 17790247939, 17890303219, 17989639321, 18088256130, 18186153519, 18283331351, 18379789476,
  18475527734, 18570545950, 18664843935, 18758421485, 18851278380, 18943414382, 19034829270, 19125522842, 19215494914, 19304745318,
  19393273900, 19481080524, 19568165075, 19654527447, 19740167549, 19825085305, 19909280652, 19992753543, 20075503942, 20157531826,
  20238837186, 20319420024, 20399280354, 20478418200, 20556833599, 20634526597, 20711497251, 20787745628, 20863271803, 20938075861,
  21012157896, 21085518010, 21158156313, 21230072923, 21301267964, 21371741568, 21441493873, 21510525024, 21578835171, 21646424471,
  21713293084, 21779441176, 21844868917, 21909576481, 21973564046, 22036831794, 22099379915, 22161208610, 22222318083, 22282708539,
  22342380183, 22401333220, 22459567858, 22517084302, 22573882758, 22629963435, 22685326540, 22739972280, 22793900859, 22847112477,
  22899607332, 22951385618, 23002447527, 23052793246, 23102422959, 23151336843, 23199535072, 23247017814, 23293785230, 23339837478,
  23385174707, 23429797063, 23473704685, 23516897704, 23559376243, 23601140415, 23642190325, 23682526067, 23722147727, 23761055379,
  23799249086, 23836728899, 23873494858, 23909546991, 23944885312, 23979509822, 24013420509, 24046617347, 24079100294, 24110869291,
  24141924265, 24172265124, 24201891759, 24230804043, 24259001830, 24286484954, 24313253230, 24339306450, 24364644385, 24389266783,
  24413173369, 24436363843, 24458837879, 24480595126, 24501635203, 24521957702, 24541562186, 24560448186, 24578615203, 24596062702,
  24612790114, 24628796833, 24644082214, 24658645573, 24672486182, 24685603271, 24697996022, 24709663570, 24720604999, 24730819337,
  24740305556, 24749062566, 24757089214, 24764384277, 24770946460, 24776774387, 24781866600, 24786221548, 24789837579, 24792712932,
  24794845726, 24796233943, 24796875415, 24796767797, 24795908534, 24794299750, 24791943612, 24788842168, 24784997304, 24780410953,
  24775085011, 24769022057, 24762223310, 24754690596, 24746425704, 24737430386, 24727706357, 24717255294, 24706078837, 24694178589,
  24681556070, 24668212808, 24654150293, 24639369977, 24623873275, 24607661564, 24590736135, 24573098288, 24554749287, 24535690355,
  24515922678, 24495447353, 24474265488, 24452378152, 24429786375, 24406491148, 24382493420, 24357794103, 24332394066, 24306294087,
  24279494955, 24251997419, 24223802186, 24194909922, 24165321250, 24135037428, 24104060229, 24072390017, 24040027229, 24006972140,
  23973224983, 23938786063, 23903655521, 23867833452, 23831320636, 23794117069, 23756222699, 23717637427, 23678361103, 23638393530,
  23597734461, 23556383728, 23514340981, 23471605817, 23428177779, 23384056495, 23339241400, 23293731871, 23247527373, 23200627169,
  23153030905, 23104737869, 23055747138, 23006057727, 22955668586, 22904578601, 22852786751, 22800291787, 22747092388, 22693187165,
  22638574653, 22583253487, 22527222051, 22470478649, 22413021506, 22354849026, 22295959402, 22236350339, 22176019870, 22114965839,
  22053185823, 21990677616, 21927438565, 21863466311, 21798757941, 21733310727, 21667121740, 21600187915, 21532506086, 21464072927,
  21394884939, 21324938507, 21254229861, 21182755071, 21110510055, 21037490515, 20963692154, 20889110282, 20813740001, 20737576192,
  20660613501, 20582846321, 20504268783, 20424874727, 20344657691, 20263610884, 20181727248, 20098999227, 20015418847, 19930977679,
  19845666795, 19759476714, 19672397348, 19584417929, 19495526959, 19405712020, 19314959706, 19223255466, 19130583403, 19036926031,
  18942263909, 18846575193, 18749834972, 18652013550, 18553716479, 18454951682, 18355705780, 18255959789, 18155721650, 18054988482,
  17953850981, 17852134847, 17749920365, 17647204523, 17543984269, 17440256508, 17336018101, 17231265867, 17125996579, 17020201062,
  16913881904, 16807035737, 16699659143, 16591748655, 16483300754, 16374305677, 16264765997, 16154678033, 16044038059, 15932842267,
  15821080334, 15708754821, 15595861763, 15482397104, 15368356736, 15253736484, 15138532104, 15022739281, 14906346700, 14789356834,
  14671765145, 14553567014, 14434757742, 14315332546, 14195374333, 14074951482, 13953882653, 13832177459, 13709815621, 13586791639,
  13463115300, 13338765516, 13213736493, 13088117348, 12961806889, 12834798935, 12707087210, 12578665277, 12449526579, 12319664440,
  12189089157, 12057776568, 11925719550, 11792910788, 11659360837, 11525044017, 11389952537, 11254097106, 11117450786, 10980062770,
  10841886199, 10702892817, 10563073619, 10422419327, 10280920445, 10138588083, 9995391330, 9851319905, 9706363266, 9560510534,
  9413773019, 9266116708, 9117529745, 8967999941, 8817549038, 8666147885, 8513731100, 8360339232, 8205945807, 8050513711,
  7894068803, 7736550923, 7577995495, 7418328124, 7257570011, 7095692364, 6932674360, 6768500090, 6603145280, 6436584452,
  6268798710, 6099764419, 5929457079, 5757852966, 5584919769, 5410653452, 5234998684, 5057923636, 4879394750, 4699376292,
  4517830067, 4334716295, 4149991422, 3963610021, 3775522755, 3585688176, 3394034422, 3200499693, 3005016961, 2807512705,
  2607906235, 2406109125, 2202022814, 1995541742, 1786534814, 1574861066, 1360358394, 1142837213, 922075003, 697800102,
  469680733, 237296429, 0]

private def eVec130 : List Nat :=
[0, 8813554, 17598349, 26354142, 35080687, 43777742, 52445068, 61082426, 69689580, 78266295,
  86812338, 95327479, 103811488, 112264139, 120685206, 129074466, 137431699, 145756684, 154049204, 162309045,
  170535992, 178729835, 186890364, 195017371, 203110652, 211170002, 219195221, 227186110, 235142470, 243064107,
  250950827, 258802440, 266618756, 274399588, 282144750, 289854061, 297527339, 305164404, 312765081, 320329194,
  327856571, 335347041, 342800434, 350216586, 357595331, 364936506, 372239952, 379505509, 386733021, 393922335,
  401073298, 408185759, 415259571, 422294587, 429290663, 436247658, 443165430, 450043843, 456882760, 463682046,
  470441571, 477161203, 483840816, 490480282, 497079479, 503638284, 510156576, 516634238, 523071154, 529467210,
  535822293, 542136293, 548409102, 554640613, 560830722, 566979327, 573086327, 579151623, 585175118, 591156718,
  597096329, 602993861, 608849224, 614662330, 620433094, 626161433, 631847264, 637490508, 643091086, 648648922,
  654163941, 659636070, 665065239, 670451378, 675794420, 681094299, 686350951, 691564313, 696734326, 701860931,
  706944070, 711983688, 716979731, 721932148, 726840889, 731705904, 736527146, 741304571, 746038135, 750727796,
  755373512, 759975246, 764532960, 769046618, 773516187, 777941634, 782322928, 786660039, 790952941, 795201605,
  799406008, 803566127, 807681939, 811753424, 815780564, 819763341, 823701738, 827595743, 831445340, 835250520,
  839011272, 842727586, 846399456, 850026876, 853609840, 857148346, 860642393, 864091983, 867497120, 870857812,
  874174069, 877445903, 880673328, 883856362, 886995023, 890089334, 893139318, 896145003, 899106415, 902023587,
  904896551, 907725341, 910509995, 913250553, 915947054, 918599542, 921208062, 923772661, 926293388, 928770293,
  931203429, 933592850, 935938612, 938240773, 940499392, 942714530, 944886251, 947014617, 949099696, 951141555,
  953140262, 955095888, 957008505, 958878187, 960705008, 962489044, 964230374, 965929075, 967585229, 969198916,
  970770219, 972299223, 973786012, 975230674, 976633295, 977993964, 979312772, 980589808, 981825166, 983018938,
  984171218, 985282102, 986351685, 987380065, 988367339, 989313608, 990218969, 991083525, 991907377, 992690628,
  993433380, 994135738, 994797806, 995419692, 996001500, 996543338, 997045315, 997507538, 997930117, 998313163,
  998656785, 998961095, 999226204, 999452226, 999639274, 999787461, 999896901, 999967709, 1000000000, 999993891,
  999949497, 999866935, 999746323, 999587778, 999391418, 999157363, 998885730, 998576640, 998230212, 997846566,
  997425823, 996968103, 996473528, 995942220, 995374299, 994769889, 994129112, 993452090, 992738946, 991989804,
  991204787, 990384019, 989527623, 988635724, 987708446, 986745913, 985748251, 984715583, 983648036, 982545733,
  981408802, 980237366, 979031551, 977791484, 976517289, 975209093, 973867021, 972491200, 971081756, 969638815,
  968162502, 966652945, 965110269, 963534600, 961926066, 960284918, 958611408, 956905784, 955168294, 953399183,
  951598694, 949767068, 947904544, 946011362, 944087756, 942133960, 940150206, 938136726, 936093748, 934021498,
  931920202, 929790083, 927631363, 925444262, 923228998, 920985788, 918714848, 916416389, 914090624, 911737763,
  909358014, 906951585, 904518680, 902059503, 899574256, 897063140, 894526353, 891964094, 889376558, 886763939,
  884126431, 881464225, 878777510, 876066476, 873331310, 870572197, 867789321, 864982865, 862153011, 859299938,
  856423826, 853524851, 850603189, 847659014, 844692501, 841703820, 838693143, 835660638, 832606474, 829530816,
  826433831, 823315682, 820176532, 817016543, 813835875, 810634688, 807413138, 804171382, 800909577, 797627876,
  794326432, 791005397, 787664922, 784305157, 780926249, 777528346, 774111595, 770676139, 767222124, 763749691,
  760258982, 756750139, 753223300, 749678604, 746116189, 742536190, 738938743, 735323982, 731692040, 728043050,
  724377142, 720694447, 716995093, 713279210, 709546924, 705798361, 702033647, 698252905, 694456260, 690643833,
  686815745, 682972118, 679113071, 675238722, 671349189, 667444589, 663525037, 659590650, 655641541, 651677822,
  647699607, 643707008, 639700134, 635679095, 631644001, 627594960, 623532078, 619455463, 615365220, 611261454,
  607144268, 603013767, 598870052, 594713225, 590543387, 586360639, 582165078, 577956805, 573735916, 569502509,
  565256681, 560998525, 556728139, 552445615, 548163091, 543880567, 539598043, 535315519, 531032995, 526750471,
  522467947, 518185423, 513902899, 509620375, 505337851, 501055327, 496772803, 492490279, 488207755, 483925231,
  479642707, 475360183, 471077659, 466795135, 462512611, 458230087, 453947563, 449665039, 445382515, 441099991,
  436817467, 432534943, 428252419, 423969895, 419687371, 415404847, 411122323, 406839799, 402557275, 398274751,
  393992227, 389709703, 385427179, 381144655, 376862131, 372579607, 368297083, 364014559, 359732035, 355449511,
  351166987, 346884463, 342601939, 338319415, 334036891, 329754367, 325471843, 321189319, 316906795, 312624271,
  308341747, 304059223, 299776699, 295494175, 291211651, 286929127, 282646603, 278364079, 274081555, 269799031,
  265516507, 261233983, 256951459, 252668935, 248386411, 244103887, 239821363, 235538839, 231256315, 226973791,
  222691267, 218408743, 214126219, 209843695, 205561171, 201278647, 196996123, 192713599, 188431075, 184148551,
  179866027, 175583503, 171300979, 167018455, 162735931, 158453407, 154170883, 149888359, 145605835, 141323311,
  137040787, 132758263, 128475739, 124193215, 119910691, 115628167, 111345643, 107063119, 102780595, 98498071,
  94215547, 89933023, 85650499, 81367975, 77085450, 72802925, 68520400, 64237875, 59955350, 55672825,
  51390300, 47107775, 42825250, 38542725, 34260200, 29977675, 25695150, 21412625, 17130100, 12847575,
  8565050, 4282525, 0]

private def u130 : List Nat :=
[0, 188527523, 376335742, 563424652, 749794244, 935444507, 1120375430, 1304586999, 1488079198, 1670852012,
  1852905423, 2034239412, 2214853960, 2394749046, 2573924650, 2752380750, 2930117324, 3107134350, 3283431806, 3459009669,
  3633867917, 3808006527, 3981425478, 4154124747, 4326104313, 4497364154, 4667904250, 4837724581, 5006825128, 5175205872,
  5342866797, 5509807883, 5676029115, 5841530479, 6006311960, 6170373545, 6333715223, 6496336982, 6658238814, 6819420710,
  6979882663, 7139624667, 7298646718, 7456948812, 7614530948, 7771393126, 7927535347, 8082957613, 8237659929, 8391642300,
  8544904733, 8697447237, 8849269822, 9000372500, 9150755284, 9300418188, 9449361229, 9597584424, 9745087793, 9891871356,
  10037935134, 10183279151, 10327903432, 10471808003, 10614992890, 10757458123, 10899203729, 11040229740, 11180536187, 11320123103,
  11458990522, 11597138478, 11734567006, 11871276143, 12007265925, 12142536390, 12277087575, 12410919520, 12544032263, 12676425844,
  12808100303, 12939055679, 13069292012, 13198809342, 13327607709, 13455687153, 13583047713, 13709689427, 13835612335, 13960816474,
  14085301881, 14209068592, 14332116643, 14454446068, 14576056899, 14696949168, 14817122905, 14936578139, 15055314896, 15173333200,
  15290633074, 15407214538, 15523077610, 15638222305, 15752648635, 15866356609, 15979346233, 16091617510, 16203170439, 16314005016,
  16424121230, 16533519068, 16642198513, 16750159542, 16857402127, 16963926236, 17069731829, 17174818862, 17279187283, 17382837035,
  17485768053, 17587980265, 17689473591, 17790247943, 17890303223, 17989639325, 18088256134, 18186153523, 18283331355, 18379789480,
  18475527738, 18570545954, 18664843939, 18758421489, 18851278384, 18943414386, 19034829274, 19125522846, 19215494918, 19304745322,
  19393273904, 19481080528, 19568165079, 19654527451, 19740167553, 19825085309, 19909280656, 19992753547, 20075503946, 20157531830,
  20238837190, 20319420028, 20399280358, 20478418204, 20556833603, 20634526601, 20711497255, 20787745632, 20863271807, 20938075865,
  21012157900, 21085518014, 21158156317, 21230072927, 21301267968, 21371741572, 21441493877, 21510525028, 21578835175, 21646424475,
  21713293088, 21779441180, 21844868921, 21909576485, 21973564050, 22036831798, 22099379919, 22161208614, 22222318087, 22282708543,
  22342380187, 22401333224, 22459567862, 22517084306, 22573882762, 22629963439, 22685326544, 22739972284, 22793900863, 22847112481,
  22899607336, 22951385622, 23002447531, 23052793250, 23102422963, 23151336847, 23199535076, 23247017818, 23293785234, 23339837482,
  23385174711, 23429797067, 23473704689, 23516897708, 23559376247, 23601140419, 23642190329, 23682526071, 23722147731, 23761055383,
  23799249090, 23836728903, 23873494862, 23909546995, 23944885316, 23979509826, 24013420513, 24046617351, 24079100298, 24110869295,
  24141924269, 24172265128, 24201891763, 24230804047, 24259001834, 24286484958, 24313253234, 24339306454, 24364644389, 24389266787,
  24413173373, 24436363847, 24458837883, 24480595130, 24501635207, 24521957706, 24541562190, 24560448190, 24578615207, 24596062706,
  24612790118, 24628796837, 24644082218, 24658645577, 24672486186, 24685603275, 24697996026, 24709663574, 24720605003, 24730819341,
  24740305560, 24749062570, 24757089218, 24764384281, 24770946464, 24776774391, 24781866604, 24786221552, 24789837583, 24792712936,
  24794845730, 24796233947, 24796875419, 24796767801, 24795908538, 24794299754, 24791943616, 24788842172, 24784997308, 24780410957,
  24775085015, 24769022061, 24762223314, 24754690600, 24746425708, 24737430390, 24727706361, 24717255298, 24706078841, 24694178593,
  24681556074, 24668212812, 24654150297, 24639369981, 24623873279, 24607661568, 24590736139, 24573098292, 24554749291, 24535690359,
  24515922682, 24495447357, 24474265492, 24452378156, 24429786379, 24406491152, 24382493424, 24357794107, 24332394070, 24306294091,
  24279494959, 24251997423, 24223802190, 24194909926, 24165321254, 24135037432, 24104060233, 24072390021, 24040027233, 24006972144,
  23973224987, 23938786067, 23903655525, 23867833456, 23831320640, 23794117073, 23756222703, 23717637431, 23678361107, 23638393534,
  23597734465, 23556383732, 23514340985, 23471605821, 23428177783, 23384056499, 23339241404, 23293731875, 23247527377, 23200627173,
  23153030909, 23104737873, 23055747142, 23006057731, 22955668590, 22904578605, 22852786755, 22800291791, 22747092392, 22693187169,
  22638574657, 22583253491, 22527222055, 22470478652, 22413021509, 22354849029, 22295959405, 22236350342, 22176019873, 22114965842,
  22053185826, 21990677619, 21927438568, 21863466314, 21798757944, 21733310730, 21667121743, 21600187918, 21532506089, 21464072930,
  21394884942, 21324938510, 21254229864, 21182755074, 21110510058, 21037490518, 20963692157, 20889110285, 20813740004, 20737576195,
  20660613504, 20582846324, 20504268786, 20424874730, 20344657694, 20263610887, 20181727251, 20098999230, 20015418850, 19930977682,
  19845666798, 19759476717, 19672397351, 19584417932, 19495526962, 19405712023, 19314959709, 19223255469, 19130583406, 19036926034,
  18942263912, 18846575196, 18749834975, 18652013553, 18553716482, 18454951685, 18355705783, 18255959792, 18155721653, 18054988485,
  17953850984, 17852134850, 17749920368, 17647204526, 17543984272, 17440256511, 17336018103, 17231265869, 17125996581, 17020201064,
  16913881906, 16807035739, 16699659145, 16591748657, 16483300756, 16374305679, 16264765999, 16154678035, 16044038061, 15932842269,
  15821080336, 15708754823, 15595861765, 15482397106, 15368356738, 15253736486, 15138532106, 15022739283, 14906346702, 14789356836,
  14671765147, 14553567016, 14434757744, 14315332548, 14195374335, 14074951484, 13953882655, 13832177461, 13709815623, 13586791641,
  13463115302, 13338765518, 13213736495, 13088117350, 12961806891, 12834798937, 12707087212, 12578665279, 12449526581, 12319664442,
  12189089159, 12057776570, 11925719552, 11792910790, 11659360839, 11525044019, 11389952539, 11254097108, 11117450788, 10980062772,
  10841886201, 10702892819, 10563073621, 10422419329, 10280920446, 10138588084, 9995391331, 9851319906, 9706363267, 9560510535,
  9413773020, 9266116709, 9117529746, 8967999942, 8817549039, 8666147886, 8513731101, 8360339233, 8205945808, 8050513712,
  7894068804, 7736550924, 7577995496, 7418328125, 7257570012, 7095692365, 6932674361, 6768500091, 6603145281, 6436584453,
  6268798711, 6099764420, 5929457080, 5757852967, 5584919770, 5410653453, 5234998685, 5057923637, 4879394751, 4699376293,
  4517830068, 4334716296, 4149991423, 3963610022, 3775522756, 3585688177, 3394034423, 3200499694, 3005016962, 2807512706,
  2607906236, 2406109126, 2202022815, 1995541743, 1786534815, 1574861067, 1360358395, 1142837214, 922075004, 697800103,
  469680734, 237296430, 0]

private def c170_out : List Nat :=
[0, 166412723, 332191579, 497336244, 661846390, 825721686, 988961796, 1151566380, 1313535094, 1474867589,
  1635563511, 1795622500, 1955044190, 2113828209, 2271974177, 2429481707, 2586350424, 2742579967, 2898169990, 3053120162,
  3207430165, 3361099692, 3514128449, 3666516154, 3818262535, 3969367332, 4119830297, 4269651192, 4418829789, 4567365872,
  4715259234, 4862509679, 5009117021, 5155081084, 5300401700, 5445078712, 5589111972, 5732501341, 5875246687, 6017347890,
  6158804836, 6299617422, 6439785552, 6579309138, 6718188101, 6856422369, 6994011876, 7130956566, 7267256388, 7402911298,
  7537921260, 7672286243, 7806006224, 7939081186, 8071511117, 8203296013, 8334435874, 8464930707, 8594780524, 8723985343,
  8852545186, 8980460080, 9107730061, 9234355165, 9360335435, 9485670916, 9610361660, 9734407721, 9857809157, 9980566031,
  10102678410, 10224146362, 10344969961, 10465149282, 10584684405, 10703575411, 10821822385, 10939425414, 11056384588, 11172699998,
  11288371737, 11403399902, 11517784589, 11631525898, 11744623928, 11857078781, 11968890560, 12080059368, 12190585310, 12300468491,
  12409709016, 12518306991, 12626262522, 12733575714, 12840246673, 12946275504, 13051662315, 13156407219, 13260510327, 13363971748,
  13466791591, 13568969962, 13670506966, 13771402705, 13871657279, 13971270787, 14070243328, 14168574995, 14266265879, 14363316068,
  14459725645, 14555494690, 14650623280, 14745111487, 14838959378, 14932167017, 15024734462, 15116661766, 15207948979, 15298596143,
  15388603296, 15477970472, 15566697699, 15654784999, 15742232387, 15829039871, 15915207452, 16000735123, 16085622871, 16169870675,
  16253478504, 16336446321, 16418774078, 16500461720, 16581509183, 16661916391, 16741683260, 16820809698, 16899295599, 16977140847,
  17054345315, 17130908864, 17206831344, 17282112591, 17356752429, 17430750669, 17504107108, 17576821528, 17648893698, 17720323370,
  17791110281, 17861254152, 17930754687, 17999611571, 18067824473, 18135393043, 18202316910, 18268595684, 18334228954, 18399216287,
  18463557228, 18527251296, 18590297986, 18652696768, 18714447084, 18775548347, 18835999941, 18895801219, 18954951501, 19013450073,
  19071296184, 19128489043, 19185027820, 19240911641, 19296139584, 19350710679, 19404623903, 19457878174, 19510472348, 19562405213,
  19613675480, 19664281778, 19714222641, 19763496495, 19812101633, 19860039709, 19907312354, 19953921544, 19999869402, 20045157484,
  20089787325, 20133760417, 20177078256, 20219742319, 20261754063, 20303114925, 20343826297, 20383889577, 20423306143, 20462077353,
  20500204546, 20537689014, 20574532004, 20610734794, 20646298699, 20681224904, 20715514548, 20749168858, 20782189015, 20814576209,
  20846331748, 20877456724, 20907952179, 20937819165, 20967058770, 20995672005, 21023659860, 21051023306, 21077763292, 21103880747,
  21129376611, 21154251801, 21178507185, 21202143610, 21225161932, 21247562988, 21269347655, 21290516727, 21311070881, 21331010838,
  21350337296, 21369051484, 21387153598, 21404644304, 21421524248, 21437794053, 21453454321, 21468505631, 21482948541, 21496783586,
  21510011244, 21522632005, 21534646337, 21546054685, 21556857470, 21567055091, 21576647887, 21585636210, 21594020388, 21601800725,
  21608977501, 21615550934, 21621521255, 21626888671, 21631653363, 21635815488, 21639375177, 21642332535, 21644687641, 21646440507,
  21647591159, 21648139597, 21648085793, 21647429693, 21646171213, 21644310758, 21641849134, 21638786074, 21635121369, 21630854693,
  21625985689, 21620514060, 21614439386, 21607761216, 21600479625, 21592594093, 21584104067, 21575008959, 21565308147, 21555000975,
  21544086751, 21532564847, 21520434497, 21507694898, 21494345208, 21480384652, 21465812308, 21450627215, 21434828480, 21418415056,
  21401386192, 21383740866, 21365477895, 21346596050, 21327094055, 21306970586, 21286224391, 21264854045, 21242858069, 21220234931,
  21196983045, 21173100900, 21148586794, 21123438965, 21097655590, 21071234984, 21044175300, 21016474318, 20988130069, 20959140439,
  20929503110, 20899215927, 20868276396, 20836682245, 20804430777, 20771519437, 20737945513, 20703706189, 20668798570, 20633219636,
  20596966233, 20560035117, 20522422921, 20484126155, 20445141210, 20405464307, 20365091665, 20324019200, 20282242665, 20239757639,
  20196559516, 20152643494, 20108004563, 20062637487, 20016536791, 19969696744, 19922111402, 19873774433, 19824679179, 19774818624,
  19724185360, 19672771548, 19620568871, 19567568482, 19513760960, 19459136168, 19403683194, 19347390233, 19290244427, 19232231679,
  19173336361, 19113540967, 19052825577, 18991166202, 18929119026, 18866682309, 18803915890, 18740847015, 18677381262, 18613516829,
  18549247628, 18484576083, 18419500335, 18354018503, 18288128688, 18221824582, 18155108636, 18087978889, 18020433360, 17952470046,
  17884082403, 17815263801, 17746021282, 17676361973, 17606265263, 17535724293, 17464755610, 17393352323, 17321516971, 17249271243,
  17176579364, 17103434190, 17029838213, 16955798860, 16881303926, 16806350981, 16730937557, 16655061176, 16578719318, 16501914538,
  16424644286, 16346900809, 16268681451, 16189988800, 16110820167, 16031183473, 15951065335, 15870446767, 15789335707, 15707729272,
  15625718154, 15543128050, 15460039244, 15376448720, 15292353423, 15207750254, 15122636072, 15037007692, 14950861885, 14864189472,
  14776993038, 14689269211, 14601014570, 14512225644, 14422898911, 14333024604, 14242605293, 14151637292, 14060116871, 13968040219,
  13875397010, 13782189798, 13688414616, 13594067403, 13499144047, 13403640369, 13307552120, 13210874980, 13113597630, 13015722538,
  12917245161, 12818160875, 12718464975, 12618152674, 12517306873, 12415995945, 12314038545, 12211444281, 12108192867, 12004278797,
  11899711852, 11794470938, 11688550255, 11582038913, 11474835713, 11366934467, 11258328892, 11149012543, 11038978857, 10928221149,
  10816749708, 10704540364, 10591585986, 10477879250, 10363430702, 10248214653, 10132223303, 10015467351, 9897919848, 9779629978,
  9660550871, 9540654260, 9419931128, 9298372186, 9175967926, 9052729445, 8928625819, 8803646753, 8677781692, 8551019742,
  8423372198, 8294805032, 8165306371, 8034864009, 7903499671, 7771184188, 7637852159, 7503544112, 7368233554, 7231883348,
  7094519331, 6956081319, 6816604711, 6676015085, 6534333615, 6391531480, 6247587826, 6102486712, 5956203830, 5808713667,
  5659997287, 5510031015, 5358790309, 5206251397, 5052381919, 4897177786, 4740583610, 4582567502, 4423095836, 4262132808,
  4099640144, 3935577980, 3769902668, 3602568680, 3433526565, 3262734750, 3090121231, 2915624052, 2739176005, 2560703364,
  2380125203, 2197352821, 2012287331, 1824822782, 1634827603, 1442160231, 1246657796, 1048129690, 846351959, 641050795,
  431890837, 218444457, 0]

private def c171_out : List Nat :=
[0, 157137533, 313677989, 469621263, 624967244, 779715816, 933866854, 1087420229, 1240375804, 1392733433,
  1544492964, 1695654235, 1846217075, 1996181322, 2145546824, 2294313437, 2442481028, 2590049476, 2737018668, 2883388499,
  3029158873, 3174329701, 3318900901, 3462872400, 3606244132, 3749016037, 3891188064, 4032760168, 4173732310, 4314104459,
  4453876590, 4593048684, 4731620727, 4869592714, 5006964644, 5143736521, 5279908356, 5415480165, 5550451969, 5684823796,
  5818595678, 5951767653, 6084339763, 6216312055, 6347684580, 6478457394, 6608630556, 6738204129, 6867178181, 6995552784,
  7123328012, 7250503944, 7377080662, 7503058251, 7628436799, 7753216398, 7877397143, 8000979131, 8123962461, 8246347235,
  8368133561, 8489321546, 8609911298, 8729902928, 8849296549, 8968092276, 9086290225, 9203890514, 9320893261, 9437298587,
  9553106614, 9668317463, 9782931258, 9896948122, 10010368180, 10123191556, 10235418376, 10347048764, 10458082846, 10568520746,
  10678362590, 10787608501, 10896258603, 11004313020, 11111771874, 11218635286, 11324903377, 11430576266, 11535654070, 11640136906,
  11744024888, 11847318130, 11950016742, 12052120833, 12153630513, 12254545895, 12354867088, 12454594200, 12553727334, 12652266590,
  12750212065, 12847563853, 12944322042, 13040486720, 13136057971, 13231035874, 13325420504, 13419211929, 13512410215, 13605015421,
  13697027601, 13788446803, 13879273071, 13969506442, 14059146948, 14148194614, 14236649458, 14324511493, 14411780725, 14498457154,
  14584540774, 14670031571, 14754929524, 14839234603, 14922946769, 15006065977, 15088592172, 15170525291, 15251865261, 15332611999,
  15412765414, 15492325404, 15571291857, 15649664651, 15727443653, 15804628720, 15881219696, 15957216414, 16032618695, 16107426347,
  16181639165, 16255256931, 16328279414, 16400706368, 16472537533, 16543772634, 16614411380, 16684453465, 16753898567, 16822746345,
  16890996442, 16958648483, 17025702074, 17092156800, 17158012228, 17223267905, 17287923354, 17351978078, 17415431554, 17478283237,
  17540532556, 17602178913, 17663221682, 17723660210, 17783493812, 17842721773, 17901343344, 17959357742, 18016764146, 18073561697,
  18129749495, 18185326595, 18240292007, 18294644690, 18348383551, 18401507439, 18454015140, 18505905371, 18557176776, 18607827914,
  18657857250, 18707263142, 18756043818, 18804200677, 18851735098, 18898648444, 18944942418, 18990618874, 19035679102, 19080124375,
  19123955921, 19167174977, 19209782760, 19251780471, 19293169291, 19333950359, 19374124820, 19413693802, 19452658414, 19491019747,
  19528778847, 19565936716, 19602494392, 19638452946, 19673813325, 19708576428, 19742743247, 19776314728, 19809291825, 19841675615,
  19873466958, 19904666668, 19935275568, 19965294520, 19994724311, 20023565707, 20051819456, 20079486288, 20106566913, 20133062051,
  20158972405, 20184298627, 20209041350, 20233201218, 20256778856, 20279774932, 20302190032, 20324024626, 20345279230, 20365954338,
  20386050972, 20405569130, 20424509277, 20442871861, 20460657306, 20477866018, 20494498381, 20510554759, 20526035494, 20540940873,
  20555271196, 20569026741, 20582207766, 20594814506, 20606847175, 20618305927, 20629190932, 20639502336, 20649240263, 20658404813,
  20666996027, 20675013959, 20682458640, 20689330078, 20695628255, 20701353130, 20706504638, 20711082687, 20715087121, 20718517799,
  20721374554, 20723657193, 20725365497, 20726499220, 20727058602, 20727044282, 20726455834, 20725292892, 20723554972, 20721241561,
  20718352207, 20714886336, 20710843345, 20706223154, 20701025093, 20695248460, 20688892518, 20681956499, 20674439601, 20666340986,
  20657659882, 20648395380, 20638546536, 20628112366, 20617091955, 20605484244, 20593288133, 20580502591, 20567126437, 20553158783,
  20538598473, 20523444192, 20507694580, 20491348230, 20474403689, 20456859577, 20438714341, 20419966376, 20400614026, 20380655580,
  20360089404, 20338913674, 20317126507, 20294725960, 20271710229, 20248077348, 20223824983, 20198951048, 20173453315, 20147329353,
  20120576895, 20093193335, 20065176291, 20036522959, 20007230674, 19977296619, 19946717872, 19915491434, 19883614182, 19851082862,
  19817894128, 19784044515, 19749530435, 19714348182, 19678493882, 19641963660, 19604753341, 19566858586, 19528274885, 19488997546,
  19449021681, 19408342195, 19366953770, 19324850852, 19282027630, 19238478084, 19194195809, 19149174074, 19103405795, 19056883497,
  19009599278, 18961544761, 18912711041, 18863088645, 18812667386, 18761436309, 18709383570, 18656496281, 18602760318, 18548160040,
  18492677934, 18436294091, 18378984556, 18321288952, 18263205547, 18204732601, 18145929953, 18086824848, 18027322866, 17967422204,
  17907116773, 17846408999, 17785297022, 17723778961, 17661852917, 17599512581, 17536760405, 17473594429, 17410012670, 17346013127,
  17281589255, 17216734423, 17151455675, 17085760137, 17019627197, 16953049997, 16886045085, 16818605568, 16750733986, 16682452029,
  16613723921, 16544542518, 16474910312, 16404834730, 16334303567, 16263314393, 16191864739, 16119952129, 16047574042, 15974733032,
  15901426551, 15827646845, 15753391258, 15678662378, 15603457516, 15527784593, 15451630226, 15374975429, 15297828140, 15220185476,
  15142138129, 15063511796, 14984386760, 14904760007, 14824628480, 14743989082, 14662838671, 14581174062, 14498992026, 14416283384,
  14333050720, 14249290663, 14164999793, 14080174638, 13994811675, 13908901139, 13822445598, 13735441367, 13647884717, 13559771836,
  13471092397, 13381848956, 13292037544, 13201654102, 13110694517, 13019154609, 12927030131, 12834316762, 12741003182, 12647091860,
  12552578253, 12457457738, 12361725609, 12265377079, 12168495049, 12071147892, 11973154263, 11874523770, 11775236127, 11675285828,
  11574682654, 11473405511, 11371448599, 11268901028, 11165661599, 11061724124, 10957082320, 10851729742, 10745659827, 10638865889,
  10531358219, 10423112645, 10314122038, 10204379073, 10093894296, 9982642017, 9870614438, 9757822256, 9644238524, 9529912425,
  9414797088, 9298864248, 9182104887, 9064509716, 8946069227, 8826794517, 8706654661, 8585639365, 8463738075, 8340939895,
  8217256122, 8092652726, 7967117835, 7840639244, 7713238677, 7584886965, 7455518707, 7325174431, 7193827643, 7061441208,
  6928040962, 6793566720, 6658053882, 6521428026, 6383710326, 6244871961, 6104892078, 5963754735, 5821435624, 5677909232,
  5533156623, 5387154122, 5239877186, 5091302045, 4941396338, 4790155976, 4637525571, 4483473233, 4327965338, 4170966080,
  4012437187, 3852338794, 3690627253, 3527257036, 3362178691, 3195350646, 3026700898, 2856167489, 2683683213, 2509174342,
  2332559952, 2153751340, 1972649621, 1789148843, 1603117435, 1414413834, 1222875170, 1028310835, 830496875, 629159482,
  423963295, 214480686, 0]

private def c172_m0 : List Nat :=
[0, 155839778, 311087586, 465743315, 619806851, 773278071, 926156846, 1078443038, 1230136500, 1381237077,
  1531744621, 1681658994, 1830980066, 1979707716, 2127841832, 2275382315, 2422329072, 2568682018, 2714441077, 2859606179,
  3004177261, 3148154267, 3291537149, 3434325865, 3576520380, 3718120665, 3859126698, 3999538462, 4139355948, 4278579150,
  4417208070, 4555242715, 4692683097, 4829529234, 4965781149, 5101438869, 5236502428, 5370971864, 5504847221, 5638128546,
  5770815891, 5902909313, 6034408873, 6165314634, 6295626665, 6425345038, 6554469828, 6683001113, 6810938976, 6938283503,
  7065034781, 7191192902, 7316757960, 7441730053, 7566109280, 7689895744, 7813089548, 7935690799, 8057699609, 8179116088,
  8299940348, 8420172504, 8539812671, 8658860967, 8777317510, 8895182421, 9012455820, 9129137829, 9245228571, 9360728170,
  9475636749, 9589954433, 9703681347, 9816817616, 9929363365, 10041318718, 10152683801, 10263458738, 10373643653, 10483238669,
  10592243909, 10700659494, 10808485546, 10915722184, 11022369526, 11128427690, 11233896791, 11338776943, 11443068258, 11546770846,
  11649884816, 11752410273, 11854347323, 11955696076, 12056456638, 12156629113, 12256213600, 12355210196, 12453618993, 12551440080,
  12648673542, 12745319462, 12841377919, 12936848988, 13031732739, 13126029236, 13219738538, 13312860700, 13405395771, 13497343794,
  13588704808, 13679478844, 13769665928, 13859266080, 13948279313, 14036705634, 14124545043, 14211797535, 14298463097, 14384541710,
  14470033346, 14554937970, 14639255538, 14722985998, 14806129289, 14888685341, 14970654076, 15052035405, 15132829230, 15213035444,
  15292653929, 15371684556, 15450127186, 15527981670, 15605247847, 15681925543, 15758014573, 15833514739, 15908425831, 15982747624,
  16056479881, 16129622351, 16202174768, 16274136851, 16345508304, 16416288815, 16486478056, 16556075682, 16625081330, 16693494620,
  16761315152, 16828542508, 16895176249, 16961215917, 17026661031, 17091511089, 17155765565, 17219423909, 17282485546, 17344949875,
  17406816267, 17468084064, 17528752579, 17588821095, 17648288860, 17707155088, 17765418957, 17823079607, 17880136136, 17936587598,
  17992433003, 18047671311, 18102301429, 18156322207, 18209732432, 18262530825, 18314716032, 18366286616, 18417241048, 18467577692,
  18517294782, 18566393686, 18614875754, 18662742317, 18709994689, 18756634524, 18802663624, 18848083234, 18892894578, 18937098840,
  18980697210, 19023690861, 19066080947, 19107868606, 19149054932, 19189641026, 19229627972, 19269016836, 19307808667, 19346004468,
  19383605200, 19420611857, 19457025470, 19492846944, 19528077139, 19562717005, 19596767448, 19630229383, 19663103846, 19695391658,
  19727093595, 19758210441, 19788743021, 19818692083, 19848058357, 19876842554, 19905045366, 19932667467, 19959709542, 19986172257,
  20012056229, 20037362056, 20062090348, 20086241695, 20109816730, 20132816005, 20155239958, 20177089070, 20198363803, 20219065144,
  20239193060, 20258747986, 20277730336, 20296140505, 20313978866, 20331245773, 20347941558, 20364066534, 20379620958, 20394605100,
  20409019210, 20422863516, 20436138224, 20448843519, 20460979528, 20472546392, 20483544230, 20493973139, 20503833192, 20513124403,
  20521846800, 20530000388, 20537585148, 20544601037, 20551047989, 20556925914, 20562234695, 20566974152, 20571144120, 20574744408,
  20577774800, 20580235053, 20582124898, 20583444550, 20584194619, 20584374659, 20583984281, 20583022981, 20581490225, 20579385540,
  20576708333, 20573457980, 20569634380, 20565236843, 20560264647, 20554717038, 20548593230, 20541892401, 20534613698, 20526756330,
  20518319371, 20509301860, 20499702798, 20489521253, 20478756149, 20467406371, 20455470874, 20442948461, 20429838228, 20416139003,
  20401849459, 20386968222, 20371493873, 20355424945, 20338760045, 20321497609, 20303636020, 20285173611, 20266108661, 20246439524,
  20226164365, 20205281293, 20183788356, 20161683738, 20138965466, 20115631198, 20091678841, 20067106160, 20041910716, 20016090236,
  19989642110, 19962563949, 19934852945, 19906506429, 19877521580, 19847895473, 19817625107, 19786707356, 19755138966, 19722916590,
  19690036763, 19656495899, 19622290292, 19587416072, 19551869367, 19515646004, 19478741651, 19441151805, 19402871780, 19363896695,
  19324221467, 19283840787, 19242749113, 19200940649, 19158409388, 19115148942, 19071152599, 19026413295, 18980923579, 18934675572,
  18887660925, 18839870764, 18791295650, 18741925433, 18691749200, 18640755154, 18588930459, 18536261051, 18482731356, 18428323941,
  18373018988, 18316792657, 18260181961, 18203185195, 18145800628, 18088026520, 18029922710, 17971516444, 17912713301, 17853511478,
  17793904886, 17733895950, 17673482811, 17612663589, 17551436383, 17489794886, 17427741549, 17365274412, 17302391492, 17239090788,
  17175365754, 17111209761, 17046629852, 16981633152, 16916199051, 16850320690, 16784014617, 16717273939, 16650101196, 16582518078,
  16514488809, 16446006245, 16377072877, 16307696134, 16237863810, 16167573475, 16096822660, 16025608888, 15953929640, 15881787469,
  15809179827, 15736098960, 15662542212, 15588512171, 15514006148, 15439032063, 15363576535, 15287620576, 15211172126, 15134228301,
  15056879793, 14978952299, 14900526102, 14821598188, 14742165500, 14662224941, 14581773369, 14500807599, 14419324401, 14337314598,
  14254780773, 14171719555, 14088127523, 14004001207, 13919337083, 13834125386, 13748368684, 13662063292, 13575205481, 13487791439,
  13399810839, 13311266237, 13222153664, 13132469061, 13042208315, 12951367246, 12859941607, 12767927076, 12675312335, 12582099852,
  12488285084, 12393863407, 12298830116, 12203180425, 12106997234, 12010348915, 11913054125, 11815122470, 11716533666, 11617282206,
  11517377871, 11416799567, 11315541494, 11213692762, 11111152171, 11007913535, 10903970569, 10799316830, 10693945753, 10587850654,
  10481041822, 10373495087, 10265203319, 10156159193, 10046373255, 9935819815, 9824491074, 9712397731, 9599512838, 9485885577,
  9371469079, 9256235077, 9140174555, 9023278223, 8905536572, 8786960700, 8667519683, 8547203226, 8426000774, 8303901433,
  8180916499, 8057011942, 7932175890, 7806396138, 7679694410, 7552041537, 7423372118, 7293726681, 7163078732, 7031391136,
  6898689728, 6764914325, 6630100326, 6494173309, 6357154448, 6219014922, 6079733878, 5939295374, 5797675102, 5654847549,
  5510793779, 5365490117, 5218912020, 5071035717, 4921828849, 4771287326, 4619355760, 4466002261, 4311193205, 4154892786,
  3997062732, 3837663178, 3676650476, 3513979098, 3349599592, 3183470386, 3015519477, 2845684907, 2673899469, 2500089437,
  2324173885, 2146064112, 1965661232, 1782859293, 1597526723, 1409521961, 1218682136, 1024816640, 827701519, 627062965,
  422565617, 213781847, 0]

private def c172_out : List Nat :=
[0, 155839094, 311086221, 465741272, 619804133, 773274681, 926152787, 1078438313, 1230131113, 1381231030,
  1531737918, 1681651638, 1830972060, 1979699063, 2127832535, 2275372377, 2422318497, 2568670809, 2714429237, 2859593711,
  3004164168, 3148140553, 3291522818, 3434310920, 3576504824, 3718104502, 3859109930, 3999521093, 4139337981, 4278560589,
  4417188918, 4555222975, 4692662773, 4829508329, 4965759666, 5101416812, 5236479800, 5370948668, 5504823461, 5638104225,
  5770791013, 5902883882, 6034382891, 6165288105, 6295599593, 6425317426, 6554441679, 6682972431, 6810909765, 6938253766,
  7065004522, 7191162124, 7316726667, 7441698248, 7566076967, 7689862926, 7813056229, 7935656983, 8057665298, 8179081286,
  8299905059, 8420136731, 8539776418, 8658824237, 8777280307, 8895144748, 9012417681, 9129099228, 9245189511, 9360688654,
  9475596781, 9589914017, 9703640486, 9816776314, 9929321625, 10041276544, 10152641196, 10263415706, 10373600197, 10483194793,
  10592199616, 10700614789, 10808440432, 10915676664, 11022323604, 11128381370, 11233850077, 11338729838, 11443020766, 11546722970,
  11649836559, 11752361639, 11854298316, 11955646700, 12056406896, 12156579008, 12256163136, 12355159376, 12453567821, 12551388560,
  12648621677, 12745267256, 12841325376, 12936796111, 13031679531, 13125975701, 13219684680, 13312806522, 13405341276, 13497288987,
  13588649691, 13679423421, 13769610203, 13859210056, 13948222994, 14036649023, 14124488144, 14211740351, 14298405632, 14384483968,
  14469975330, 14554879684, 14639196985, 14722927181, 14806070212, 14888626008, 14970594490, 15051975569, 15132769148, 15212975119,
  15292593364, 15371623755, 15450066153, 15527920409, 15605186360, 15681863834, 15757952646, 15833452597, 15908363477, 15982685062,
  16056417114, 16129559382, 16202111601, 16274073489, 16345444751, 16416225074, 16486414131, 16556011576, 16625017047, 16693430162,
  16761250523, 16828477711, 16895111288, 16961150795, 17026595752, 17091445656, 17155699981, 17219358178, 17282419671, 17344883859,
  17406750113, 17468017776, 17528686160, 17588754548, 17648222188, 17707088295, 17765352047, 17823012582, 17880068999, 17936520353,
  17992365654, 18047603861, 18102233881, 18156254563, 18209664696, 18262463000, 18314648122, 18366218624, 18417172977, 18467509545,
  18517226563, 18566325398, 18614807399, 18662673899, 18709926211, 18756565989, 18802595035, 18848014594, 18892825890, 18937030107,
  18980628435, 19023622047, 19066012098, 19107799724, 19148986020, 19189572087, 19229559009, 19268947852, 19307739664, 19345935450,
  19383536169, 19420542816, 19456956422, 19492777891, 19528008084, 19562647951, 19596698398, 19630160340, 19663034812, 19695322636,
  19727024587, 19758141451, 19788674051, 19818623136, 19847989435, 19876773659, 19904976501, 19932598635, 19959640745, 19986103498,
  20011987511, 20037293381, 20062021718, 20086173113, 20109748199, 20132747527, 20155171535, 20177020705, 20198295498, 20218996902,
  20239124883, 20258679877, 20277662297, 20296072538, 20313910973, 20331177956, 20347873820, 20363998877, 20379553384, 20394537612,
  20408951810, 20422796206, 20436071006, 20448776395, 20460912501, 20472479464, 20483477403, 20493906415, 20503766574, 20513057892,
  20521780399, 20529934099, 20537518973, 20544534978, 20550982049, 20556860094, 20562168997, 20566908578, 20571078672, 20574679088,
  20577709610, 20580169995, 20582059974, 20583379762, 20584129970, 20584310150, 20583919914, 20582958758, 20581426148, 20579321611,
  20576644554, 20573394353, 20569570906, 20565173524, 20560201485, 20554654035, 20548530387, 20541829721, 20534551182, 20526693980,
  20518257189, 20509239848, 20499640957, 20489459585, 20478694656, 20467345055, 20455409736, 20442887503, 20429777451, 20416078410,
  20401789051, 20386908001, 20371433840, 20355365102, 20338700394, 20321438151, 20303576757, 20285114545, 20266049793, 20246380855,
  20226105898, 20205223029, 20183730296, 20161625884, 20138907820, 20115573761, 20091621614, 20067049145, 20041853915, 20016033650,
  19989585741, 19962507798, 19934797013, 19906450718, 19877466091, 19847840208, 19817570067, 19786652543, 19755084381, 19722862234,
  19689982638, 19656442006, 19622236633, 19587362649, 19551816180, 19515593055, 19478688941, 19441099335, 19402819552, 19363844710,
  19324169726, 19283789292, 19242697866, 19200889650, 19158358639, 19115098444, 19071102353, 19026363303, 18980873842, 18934626091,
  18887611702, 18839821800, 18791246946, 18741876990, 18691701020, 18640707238, 18588882808, 18536213666, 18482684239, 18428277093,
  18372972410, 18316746349, 18260135924, 18203139429, 18145755133, 18087981296, 18029877757, 17971471762, 17912668890, 17853467338,
  17793861017, 17733852352, 17673439484, 17612620533, 17551393598, 17489752372, 17427699306, 17365232439, 17302349790, 17239049357,
  17175324594, 17111168872, 17046589233, 16981592804, 16916158974, 16850280884, 16783975081, 16717234674, 16650062202, 16582479355,
  16514450356, 16445968062, 16377034965, 16307658492, 16237826438, 16167536374, 16096785830, 16025572329, 15953893351, 15881751451,
  15809144079, 15736063482, 15662507004, 15588477233, 15513971481, 15438997667, 15363542410, 15287586722, 15211138543, 15134194988,
  15056846751, 14978919528, 14900493602, 14821565958, 14742133541, 14662193252, 14581741950, 14500776451, 14419293524, 14337283992,
  14254750438, 14171689491, 14088097730, 14003971685, 13919307832, 13834096406, 13748339975, 13662034854, 13575177314, 13487763542,
  13399783213, 13311238882, 13222126580, 13132442248, 13042181773, 12951340975, 12859915606, 12767901346, 12675286876, 12582074664,
  12488260167, 12393838761, 12298805741, 12203156320, 12106973400, 12010325352, 11913030833, 11815099449, 11716510916, 11617259727,
  11517355663, 11416777630, 11315519828, 11213671367, 11111131047, 11007892681, 10903949986, 10799296517, 10693925711, 10587830883,
  10481022322, 10373475858, 10265184361, 10156140506, 10046354838, 9935801669, 9824473199, 9712380127, 9599495505, 9485868515,
  9371452288, 9256218557, 9140158306, 9023262245, 8905520865, 8786945264, 8667504518, 8547188332, 8425986151, 8303887081,
  8180902418, 8056998132, 7932162351, 7806382869, 7679681411, 7552028809, 7423359660, 7293714494, 7163066816, 7031379490,
  6898678353, 6764903221, 6630089493, 6494162747, 6357144157, 6219004902, 6079724129, 5939285896, 5797665895, 5654838612,
  5510785113, 5365481722, 5218903896, 5071027864, 4921821267, 4771280015, 4619348720, 4465995492, 4311186707, 4154886559,
  3997056776, 3837657493, 3676645062, 3513973954, 3349594719, 3183465784, 3015515145, 2845680846, 2673895679, 2500085918,
  2324170637, 2146061135, 1965658526, 1782856858, 1597524559, 1409520068, 1218680514, 1024815288, 827700438, 627062154,
  422565076, 213781576, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 522 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 392 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 94466571 95198870 1000000 tailC_130_1024 392 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 251882060000 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    251882060000 * 732299 ^ 80 ≤ 4 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 4 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 522, (runPrimalTours 522 130 1024 80 (gsInitList180 522)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 522) (b := 130) (epsP := 1024) (s_sub_b := 392) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 94466571) (bp := 95198870) (p := 732299) (q := 1000000)
    (D := 1000000000) (A := 251882060000) (B := 4) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 522 170 44000 3 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 352) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 522 171 44000 5 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 351) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 522 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 350) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 522 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 350) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 522 172 44000 23 c171_out = c172_out := by
  have ha0 : runPrimalTours 522 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 522 172 44000 23 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 522 172 44000 t c171_out) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 522 172 44000 14 9 c171_out).trans
        ((congrArg (runPrimalTours 522 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 522 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 522 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 155839090 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 522 W14_D_FIN W14_EPS_172 (runCone 522 w14OuterCone c172_out) = 155839090 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 155839090 D24 (1039975 * 1039975) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 522 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 522 522 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 522 522 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 522, (gsSchedUQ24_180 522 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 522 w14OuterStages = (runPrimalTours 522 172 W14_EPS_172 23 (runPrimalTours 522 171 W14_EPS_172 5 (runPrimalTours 522 170 W14_EPS_172 3 (runPrimalTours 522 130 W14_EPS_PRE 80 (gsInitList180 522))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 522 w14OuterStages = (runPrimalTours 522 172 44000 23 (runPrimalTours 522 171 44000 5 (runPrimalTours 522 170 44000 3 (runPrimalTours 522 130 1024 80 (gsInitList180 522))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 522, (runPrimalTours 522 170 44000 3 (runPrimalTours 522 130 1024 80 (gsInitList180 522))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 522, (runPrimalTours 522 171 44000 5 (runPrimalTours 522 170 44000 3 (runPrimalTours 522 130 1024 80 (gsInitList180 522)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 522 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 522) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 522) (le_refl 522)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 522) (le_refl 522)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 155839090 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 522 W14_D_FIN W14_EPS_172
            (runCone 522 w14OuterCone (gsSchedUQ24_180 522 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 522 W14_D_FIN W14_EPS_172 (runCone 522 w14OuterCone c172_out) := hmono_n
      _ = 155839090 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((155839090 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1039975 * 1039975 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
