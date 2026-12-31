import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 601` Hermite Multiplier (`gamma = 2070692 / 10000 = 207.069200`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 170x9 -> 171x2 -> 172x19` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `178947469` (`gamma_exact = 207.068605 <= 207.069200`).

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
def W14_GAMMA_NUM : Nat := 2070692
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 170 9 W14_EPS_172
  , .primal 171 2 W14_EPS_172
  , .primal 172 19 W14_EPS_172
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
[0, 1515532800, 3026013824, 4531443072, 6031820544, 7527146240, 9017420160, 10502642304, 11982812672, 13457931264,
  14927998080, 16393013120, 17852976384, 19307887872, 20757747584, 22202555520, 23642311680, 25077016064, 26506668672, 27931269504,
  29350818560, 30765315840, 32174761344, 33579155072, 34978497024, 36372787200, 37762025600, 39146212224, 40525347072, 41899430144,
  43268461440, 44632440960, 45991368704, 47345244672, 48694068864, 50037841280, 51376561920, 52710230784, 54038847872, 55362413184,
  56680926720, 57994388480, 59302798464, 60606156672, 61904463104, 63197717760, 64485920640, 65769071744, 67047171072, 68320218624,
  69588214400, 70851158400, 72109050624, 73361891072, 74609679744, 75852416640, 77090101760, 78322735104, 79550316672, 80772846464,
  81990324480, 83202750720, 84410125184, 85612447872, 86809718784, 88001937920, 89189105280, 90371220864, 91548284672, 92720296704,
  93887256960, 95049165440, 96206022144, 97357827072, 98504580224, 99646281600, 100782931200, 101914529024, 103041075072, 104162569344,
  105279011840, 106390402560, 107496741504, 108598028672, 109694264064, 110785447680, 111871579520, 112952659584, 114028687872, 115099664384,
  116165589120, 117226462080, 118282283264, 119333052672, 120378770304, 121419436160, 122455050240, 123485612544, 124511123072, 125531581824,
  126546988800, 127557344000, 128562647424, 129562899072, 130558098944, 131548247040, 132533343360, 133513387904, 134488380672, 135458321664,
  136423210880, 137383048320, 138337833984, 139287567872, 140232249984, 141171880320, 142106458880, 143035985664, 143960460672, 144879883904,
  145794255360, 146703575040, 147607842944, 148507059072, 149401223424, 150290336000, 151174396800, 152053405824, 152927363072, 153796268544,
  154660122240, 155518924160, 156372674304, 157221372672, 158065019264, 158903614080, 159737157120, 160565648384, 161389087872, 162207475584,
  163020811520, 163829095680, 164632328064, 165430508672, 166223637504, 167011714560, 167794739840, 168572713344, 169345635072, 170113505024,
  170876323200, 171634089600, 172386804224, 173134467072, 173877078144, 174614637440, 175347144960, 176074600704, 176797004672, 177514356864,
  178226657280, 178933905920, 179636102784, 180333247872, 181025341184, 181712382720, 182394372480, 183071310464, 183743196672, 184410031104,
  185071813760, 185728544640, 186380223744, 187026851072, 187668426624, 188304950400, 188936422400, 189562842624, 190184211072, 190800527744,
  191411792640, 192018005760, 192619167104, 193215276672, 193806334464, 194392340480, 194973294720, 195549197184, 196120047872, 196685846784,
  197246593920, 197802289280, 198352932864, 198898524672, 199439064704, 199974552960, 200504989440, 201030374144, 201550707072, 202065988224,
  202576217600, 203081395200, 203581521024, 204076595072, 204566617344, 205051587840, 205531506560, 206006373504, 206476188672, 206940952064,
  207400663680, 207855323520, 208304931584, 208749487872, 209188992384, 209623445120, 210052846080, 210477195264, 210896492672, 211310738304,
  211719932160, 212124074240, 212523164544, 212917203072, 213306189824, 213690124800, 214069008000, 214442839424, 214811619072, 215175346944,
  215534023040, 215887647360, 216236219904, 216579740672, 216918209664, 217251626880, 217579992320, 217903305984, 218221567872, 218534777984,
  218842936320, 219146042880, 219444097664, 219737100672, 220025051904, 220307951360, 220585799040, 220858594944, 221126339072, 221389031424,
  221646672000, 221899260800, 222146797824, 222389283072, 222626716544, 222859098240, 223086428160, 223308706304, 223525932672, 223738107264,
  223945230080, 224147301120, 224344320384, 224536287872, 224723203584, 224905067520, 225081879680, 225253640064, 225420348672, 225582005504,
  225738610560, 225890163840, 226036665344, 226178115072, 226314513024, 226445859200, 226572153600, 226693396224, 226809587072, 226920726144,
  227026813440, 227127848960, 227223832704, 227314764672, 227400644864, 227481473280, 227557249920, 227627974784, 227693647872, 227754269184,
  227809838720, 227860356480, 227905822464, 227946236672, 227981599104, 228011909760, 228037168640, 228057375744, 228072531072, 228082634624,
  228087686400, 228087686400, 228082634624, 228072531072, 228057375744, 228037168640, 228011909760, 227981599104, 227946236672, 227905822464,
  227860356480, 227809838720, 227754269184, 227693647872, 227627974784, 227557249920, 227481473280, 227400644864, 227314764672, 227223832704,
  227127848960, 227026813440, 226920726144, 226809587072, 226693396224, 226572153600, 226445859200, 226314513024, 226178115072, 226036665344,
  225890163840, 225738610560, 225582005504, 225420348672, 225253640064, 225081879680, 224905067520, 224723203584, 224536287872, 224344320384,
  224147301120, 223945230080, 223738107264, 223525932672, 223308706304, 223086428160, 222859098240, 222626716544, 222389283072, 222146797824,
  221899260800, 221646672000, 221389031424, 221126339072, 220858594944, 220585799040, 220307951360, 220025051904, 219737100672, 219444097664,
  219146042880, 218842936320, 218534777984, 218221567872, 217903305984, 217579992320, 217251626880, 216918209664, 216579740672, 216236219904,
  215887647360, 215534023040, 215175346944, 214811619072, 214442839424, 214069008000, 213690124800, 213306189824, 212917203072, 212523164544,
  212124074240, 211719932160, 211310738304, 210896492672, 210477195264, 210052846080, 209623445120, 209188992384, 208749487872, 208304931584,
  207855323520, 207400663680, 206940952064, 206476188672, 206006373504, 205531506560, 205051587840, 204566617344, 204076595072, 203581521024,
  203081395200, 202576217600, 202065988224, 201550707072, 201030374144, 200504989440, 199974552960, 199439064704, 198898524672, 198352932864,
  197802289280, 197246593920, 196685846784, 196120047872, 195549197184, 194973294720, 194392340480, 193806334464, 193215276672, 192619167104,
  192018005760, 191411792640, 190800527744, 190184211072, 189562842624, 188936422400, 188304950400, 187668426624, 187026851072, 186380223744,
  185728544640, 185071813760, 184410031104, 183743196672, 183071310464, 182394372480, 181712382720, 181025341184, 180333247872, 179636102784,
  178933905920, 178226657280, 177514356864, 176797004672, 176074600704, 175347144960, 174614637440, 173877078144, 173134467072, 172386804224,
  171634089600, 170876323200, 170113505024, 169345635072, 168572713344, 167794739840, 167011714560, 166223637504, 165430508672, 164632328064,
  163829095680, 163020811520, 162207475584, 161389087872, 160565648384, 159737157120, 158903614080, 158065019264, 157221372672, 156372674304,
  155518924160, 154660122240, 153796268544, 152927363072, 152053405824, 151174396800, 150290336000, 149401223424, 148507059072, 147607842944,
  146703575040, 145794255360, 144879883904, 143960460672, 143035985664, 142106458880, 141171880320, 140232249984, 139287567872, 138337833984,
  137383048320, 136423210880, 135458321664, 134488380672, 133513387904, 132533343360, 131548247040, 130558098944, 129562899072, 128562647424,
  127557344000, 126546988800, 125531581824, 124511123072, 123485612544, 122455050240, 121419436160, 120378770304, 119333052672, 118282283264,
  117226462080, 116165589120, 115099664384, 114028687872, 112952659584, 111871579520, 110785447680, 109694264064, 108598028672, 107496741504,
  106390402560, 105279011840, 104162569344, 103041075072, 101914529024, 100782931200, 99646281600, 98504580224, 97357827072, 96206022144,
  95049165440, 93887256960, 92720296704, 91548284672, 90371220864, 89189105280, 88001937920, 86809718784, 85612447872, 84410125184,
  83202750720, 81990324480, 80772846464, 79550316672, 78322735104, 77090101760, 75852416640, 74609679744, 73361891072, 72109050624,
  70851158400, 69588214400, 68320218624, 67047171072, 65769071744, 64485920640, 63197717760, 61904463104, 60606156672, 59302798464,
  57994388480, 56680926720, 55362413184, 54038847872, 52710230784, 51376561920, 50037841280, 48694068864, 47345244672, 45991368704,
  44632440960, 43268461440, 41899430144, 40525347072, 39146212224, 37762025600, 36372787200, 34978497024, 33579155072, 32174761344,
  30765315840, 29350818560, 27931269504, 26506668672, 25077016064, 23642311680, 22202555520, 20757747584, 19307887872, 17852976384,
  16393013120, 14927998080, 13457931264, 11982812672, 10502642304, 9017420160, 7527146240, 6031820544, 4531443072, 3026013824,
  1515532800, 0]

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
[0, 216801285, 432883010, 648245173, 862887771, 1076810802, 1290014263, 1502498153, 1714262469, 1925307210,
  2135632373, 2345237958, 2554123963, 2762290388, 2969737231, 3176464492, 3382472171, 3587760267, 3792328781, 3996177713,
  4199307064, 4401716834, 4603407025, 4804377638, 5004628675, 5204160138, 5402972029, 5601064351, 5798437107, 5995090299,
  6191023932, 6386238008, 6580732532, 6774507508, 6967562940, 7159898834, 7351515194, 7542412025, 7732589333, 7922047124,
  8110785404, 8298804179, 8486103456, 8672683242, 8858543543, 9043684366, 9228105719, 9411807609, 9594790044, 9777053031,
  9958596579, 10139420695, 10319525387, 10498910663, 10677576531, 10855523000, 11032750077, 11209257771, 11385046089, 11560115040,
  11734464631, 11908094869, 12081005762, 12253197317, 12424669541, 12595422441, 12765456023, 12934770293, 13103365256, 13271240917,
  13438397280, 13604834349, 13770552127, 13935550617, 14099829820, 14263389737, 14426230369, 14588351714, 14749753770, 14910436534,
  15070400001, 15229644166, 15388169021, 15545974558, 15703060766, 15859427634, 16015075148, 16170003293, 16324212052, 16477701408,
  16630471342, 16782521835, 16933852866, 17084464415, 17234356460, 17383528979, 17531981951, 17679715352, 17826729161, 17973023354,
  18118597910, 18263452806, 18407588020, 18551003531, 18693699318, 18835675360, 18976931637, 19117468129, 19257284819, 19396381688,
  19534758719, 19672415897, 19809353206, 19945570632, 20081068163, 20215845786, 20349903491, 20483241268, 20615859109, 20747757007,
  20878934956, 21009392952, 21139130992, 21268149074, 21396447198, 21524025364, 21650883576, 21777021837, 21902440153, 22027138531,
  22151116980, 22274375510, 22396914133, 22518732862, 22639831712, 22760210698, 22879869839, 22998809153, 23117028661, 23234528385,
  23351308348, 23467368574, 23582709090, 23697329922, 23811231099, 23924412650, 24036874606, 24148616999, 24259639861, 24369943225,
  24479527126, 24588391599, 24696536681, 24803962408, 24910668818, 25016655949, 25121923839, 25226472528, 25330302054, 25433412458,
  25535803779, 25637476057, 25738429333, 25838663645, 25938179034, 26036975539, 26135053199, 26232412052, 26329052136, 26424973488,
  26520176145, 26614660141, 26708425511, 26801472287, 26893800502, 26985410185, 27076301364, 27166474066, 27255928316, 27344664136,
  27432681546, 27519980563, 27606561203, 27692423478, 27777567398, 27861992968, 27945700190, 28028689064, 28110959585, 28192511744,
  28273345527, 28353460917, 28432857891, 28511536422, 28589496476, 28666738015, 28743260993, 28819065360, 28894151058, 28968518022,
  29042166179, 29115095450, 29187305747, 29258796972, 29329569020, 29399621774, 29468955108, 29537568885, 29605462956, 29672637159,
  29739091320, 29804825250, 29869838746, 29934131587, 29997703534, 30060554367, 30122683885, 30184091903, 30244778252, 30304742780,
  30363985350, 30422505846, 30480304163, 30537380210, 30593733911, 30649365204, 30704274040, 30758460384, 30811924214, 30864665520,
  30916684303, 30967980578, 31018554370, 31068405714, 31117534657, 31165941256, 31213625578, 31260587698, 31306827701, 31352345681,
  31397141741, 31441215989, 31484568544, 31527199530, 31569109079, 31610297329, 31650764425, 31690510518, 31729535763, 31767840321,
  31805424358, 31842288044, 31878431553, 31913855064, 31948558758, 31982542824, 32015807465, 32048352883, 32080179284, 32111286873,
  32141675856, 32171346439, 32200298828, 32228533229, 32256049851, 32282848902, 32308930588, 32334295112, 32358942675, 32382873475,
  32406087707, 32428585561, 32450367226, 32471432884, 32491782713, 32511416887, 32530335574, 32548538936, 32566027129, 32582800303,
  32598858604, 32614202172, 32628831137, 32642745622, 32655945740, 32668431595, 32680203283, 32691260888, 32701604485, 32711234137,
  32720149895, 32728351799, 32735839877, 32742614143, 32748674598, 32754021230, 32758654014, 32762572906, 32765777849, 32768268768,
  32770045572, 32771108152, 32771456381, 32771090114, 32770009184, 32768213405, 32765702570, 32762476450, 32758534794, 32753877326,
  32748503746, 32742413728, 32735606920, 32728082942, 32719841387, 32710881816, 32701203762, 32690806724, 32679690168, 32667853525,
  32655296189, 32642017516, 32628016820, 32613293375, 32597846409, 32581675106, 32564778600, 32547155974, 32528806257, 32509728421,
  32489921376, 32469383969, 32448114977, 32426113105, 32403376978, 32379905136, 32355696029, 32330748005, 32305059303, 32278628042,
  32251452205, 32223529622, 32194857949, 32165434631, 32135261792, 32104341599, 32072676100, 32040267181, 32007116776, 31973226780,
  31938599772, 31903236970, 31867140201, 31830311254, 31792751881, 31754463797, 31715448679, 31675708168, 31635243866, 31594057293,
  31552149976, 31509523406, 31466179035, 31422118278, 31377342512, 31331853028, 31285651127, 31238738071, 31191115084, 31142783352,
  31093743972, 31043998052, 30993546662, 30942390831, 30890531549, 30837969767, 30784706395, 30730742304, 30676078270, 30620715083,
  30564653492, 30507894204, 30450437885, 30392285159, 30333437283, 30273896029, 30213661763, 30152734920, 30091115777, 30028804565,
  29965801590, 29902106993, 29837720869, 29772643999, 29706876378, 29640417954, 29573268627, 29505428249, 29436896622, 29367673498,
  29297758711, 29227151910, 29155852691, 29083860598, 29011175260, 28937796110, 28863722526, 28788953974, 28713489715, 28637329396,
  28560472306, 28482917521, 28404664055, 28325710859, 28246056819, 28165700915, 28084641896, 28002878443, 27920409165, 27837232598,
  27753347378, 27668751887, 27583444431, 27497423233, 27410686698, 27323233020, 27235059902, 27146165378, 27056547293, 26966203223,
  26875130961, 26783327855, 26690791547, 26597519122, 26503507853, 26408754812, 26313256932, 26217011048, 26120013834, 26022261792,
  25923751305, 25824478604, 25724439759, 25623630689, 25522047094, 25419684678, 25316538751, 25212604415, 25107876551, 25002349805,
  24896018571, 24788876978, 24680918867, 24572137777, 24462526916, 24352079226, 24240787150, 24128642715, 24015637493, 23901762555,
  23787008420, 23671365000, 23554821526, 23437366501, 23318987507, 23199671138, 23079402843, 22958166725, 22835945299, 22712719122,
  22588466351, 22463162076, 22336776599, 22209915474, 22082586623, 21954776667, 21826466621, 21697664428, 21568367206, 21438665651,
  21308385462, 21177606925, 21046327029, 20914542720, 20782250904, 20649448442, 20516132153, 20382298810, 20247939239, 20113056026,
  19977645804, 19841705155, 19705230613, 19568218657, 19430659526, 19292555792, 19153903773, 19014699744, 18874939897, 18734613910,
  18593724342, 18452267229, 18310238515, 18167634092, 18024449785, 17880681351, 17736324473, 17591367837, 17445813916, 17299658173,
  17152895988, 17005522661, 16857533411, 16709011144, 16560024238, 16410391354, 16260122105, 16109196212, 15957608175, 15805367781,
  15652453942, 15498860864, 15344677665, 15189803151, 15034231142, 14877955362, 14720969374, 14563266622, 14404840428, 14245701090,
  14085824446, 13925203374, 13763830558, 13601716552, 13438835677, 13275180143, 13110760657, 12945550282, 12779598211, 12612857585,
  12445300149, 12276916897, 12107698551, 11937635615, 11766739199, 11594978391, 11422342911, 11248822217, 11074405430, 10899103861,
  10722883495, 10545732477, 10367638618, 10188623660, 10008658453, 9827677614, 9645721691, 9462764212, 9278768061, 9093759099,
  8907677165, 8720557683, 8532326257, 8343004089, 8152562387, 7960980328, 7768242003, 7574323138, 7379198256, 7182848459,
  6985250113, 6786378719, 6586210551, 6384713300, 6181882928, 5977664105, 5772025003, 5564932062, 5356349549, 5146239269,
  4934561443, 4721272515, 4506327060, 4289675739, 4071277106, 3851059297, 3628960513, 3404913727, 3178845416, 2950674891,
  2720313726, 2487663361, 2252618234, 2015047251, 1774809448, 1531742721, 1285657486, 1036331221, 783492266, 526808842,
  265860484, 0]

private def eVec130 : List Nat :=
[0, 7298296, 14578745, 21841180, 29085438, 36311356, 43518771, 50707522, 57877448, 65028390,
  72160190, 79272689, 86365731, 93439161, 100492823, 107526563, 114540229, 121533668, 128506730, 135459265,
  142391123, 149302157, 156192218, 163061162, 169908842, 176735115, 183539837, 190322866, 197084060, 203823279,
  210540384, 217235236, 223907697, 230557632, 237184905, 243789381, 250370927, 256929410, 263464698, 269976662,
  276465170, 282930096, 289371311, 295788688, 302182103, 308551429, 314896544, 321217326, 327513651, 333785400,
  340032453, 346254691, 352451996, 358624253, 364771344, 370893155, 376989573, 383060485, 389105779, 395125344,
  401119071, 407086851, 413028575, 418944138, 424833432, 430696355, 436532801, 442342668, 448125854, 453882258,
  459611780, 465314322, 470989785, 476638073, 482259090, 487852740, 493418930, 498957566, 504468557, 509951812,
  515407241, 520834754, 526234263, 531605682, 536948924, 542263903, 547550537, 552808741, 558038433, 563239532,
  568411958, 573555631, 578670473, 583756407, 588813357, 593841247, 598840004, 603809554, 608749824, 613660744,
  618542244, 623394255, 628216708, 633009537, 637772675, 642506058, 647209622, 651883303, 656527041, 661140775,
  665724444, 670277989, 674801355, 679294483, 683757318, 688189806, 692591894, 696963528, 701304658, 705615233,
  709895204, 714144522, 718363141, 722551014, 726708096, 730834343, 734929712, 738994161, 743027649, 747030135,
  751001582, 754941950, 758851203, 762729305, 766576221, 770391917, 774176360, 777929519, 781651362, 785341859,
  789000982, 792628703, 796224995, 799789831, 803323187, 806825039, 810295364, 813734139, 817141344, 820516959,
  823860964, 827173341, 830454073, 833703143, 836920537, 840106239, 843260236, 846382516, 849473066, 852531877,
  855558938, 858554240, 861517776, 864449537, 867349519, 870217714, 873054120, 875858733, 878631549, 881372567,
  884081786, 886759205, 889404826, 892018650, 894600679, 897150917, 899669368, 902156036, 904610928, 907034050,
  909425408, 911785013, 914112871, 916408994, 918673392, 920906075, 923107057, 925276349, 927413966, 929519923,
  931594233, 933636914, 935647981, 937627452, 939575346, 941491681, 943376476, 945229752, 947051531, 948841833,
  950600681, 952328099, 954024109, 955688737, 957322008, 958923947, 960494581, 962033937, 963542043, 965018927,
  966464619, 967879148, 969262544, 970614839, 971936064, 973226252, 974485438, 975713656, 976910945, 978077341,
  979212885, 980317617, 981391578, 982434813, 983447364, 984429278, 985380601, 986301379, 987191663, 988051501,
  988880944, 989680044, 990448854, 991187427, 991895818, 992574083, 993222278, 993840460, 994428688, 994987022,
  995515521, 996014246, 996483259, 996922623, 997332400, 997712656, 998063455, 998384862, 998676944, 998939769,
  999173404, 999377917, 999553378, 999699856, 999817423, 999906148, 999966105, 999997364, 1000000000, 999974085,
  999919694, 999836902, 999725782, 999586412, 999418868, 999223225, 998999561, 998747954, 998468482, 998161224,
  997826258, 997463663, 997073521, 996655911, 996210913, 995738609, 995239080, 994712408, 994158675, 993577963,
  992970356, 992335936, 991674787, 990986993, 990272637, 989531804, 988764578, 987971045, 987151290, 986305397,
  985433453, 984535542, 983611753, 982662169, 981686879, 980685969, 979659525, 978607634, 977530385, 976427863,
  975300157, 974147355, 972969544, 971766811, 970539246, 969286936, 968009970, 966708436, 965382423, 964032018,
  962657312, 961258392, 959835348, 958388268, 956917241, 955422357, 953903704, 952361372, 950795449, 949206025,
  947593189, 945957031, 944297638, 942615102, 940909511, 939180953, 937429519, 935655298, 933858379, 932038850,
  930196802, 928332322, 926445501, 924536428, 922605190, 920651878, 918676580, 916679385, 914660381, 912619658,
  910557303, 908473406, 906368055, 904241338, 902093420, 899924463, 897734629, 895524080, 893292974, 891041470,
  888769724, 886477892, 884166129, 881834588, 879483421, 877112779, 874722812, 872313669, 869885496, 867438441,
  864972649, 862488264, 859985428, 857464284, 854924973, 852367634, 849792406, 847199427, 844588833, 841960759,
  839315341, 836652712, 833973003, 831276346, 828562873, 825832711, 823085990, 820322836, 817543377, 814747738,
  811936042, 809108414, 806264977, 803405851, 800531158, 797641016, 794735546, 791814865, 788879090, 785928337,
  782962721, 779982356, 776987357, 773977836, 770953903, 767915671, 764863250, 761796747, 758716272, 755621933,
  752513835, 749392085, 746256787, 743108047, 739945966, 736770649, 733582196, 730380709, 727166288, 723939032,
  720699041, 717446412, 714181242, 710903628, 707613666, 704311450, 700997075, 697670635, 694332221, 690981928,
  687619844, 684246062, 680860672, 677463762, 674055421, 670635738, 667204799, 663762691, 660309500, 656845311,
  653370209, 649884277, 646387600, 642880260, 639362338, 635833916, 632295075, 628745895, 625186456, 621616836,
  618037114, 614447368, 610847674, 607238110, 603618750, 599989671, 596350947, 592702652, 589044860, 585377645,
  581701078, 578015231, 574320176, 570615984, 566902725, 563180469, 559449285, 555709241, 551960406, 548202847,
  544436632, 540661827, 536878498, 533086710, 529286530, 525478021, 521661247, 517836272, 514003159, 510161971,
  506312770, 502455617, 498590574, 494725531, 490860488, 486995445, 483130402, 479265359, 475400316, 471535273,
  467670230, 463805187, 459940144, 456075101, 452210058, 448345015, 444479972, 440614929, 436749886, 432884843,
  429019800, 425154757, 421289714, 417424671, 413559628, 409694585, 405829542, 401964499, 398099456, 394234413,
  390369370, 386504327, 382639284, 378774241, 374909198, 371044155, 367179112, 363314069, 359449026, 355583983,
  351718940, 347853897, 343988854, 340123811, 336258768, 332393725, 328528682, 324663639, 320798596, 316933553,
  313068510, 309203467, 305338424, 301473381, 297608338, 293743295, 289878252, 286013209, 282148166, 278283123,
  274418080, 270553037, 266687994, 262822951, 258957908, 255092865, 251227822, 247362779, 243497736, 239632693,
  235767650, 231902607, 228037564, 224172521, 220307478, 216442435, 212577392, 208712349, 204847306, 200982263,
  197117220, 193252177, 189387134, 185522091, 181657048, 177792005, 173926962, 170061919, 166196876, 162331833,
  158466790, 154601747, 150736704, 146871661, 143006618, 139141575, 135276532, 131411489, 127546446, 123681403,
  119816360, 115951317, 112086274, 108221231, 104356188, 100491144, 96626100, 92761056, 88896012, 85030968,
  81165924, 77300880, 73435836, 69570792, 65705748, 61840704, 57975660, 54110616, 50245572, 46380528,
  42515484, 38650440, 34785396, 30920352, 27055308, 23190264, 19325220, 15460176, 11595132, 7730088,
  3865044, 0]

private def u130 : List Nat :=
[0, 216801286, 432883011, 648245174, 862887772, 1076810803, 1290014265, 1502498155, 1714262471, 1925307212,
  2135632375, 2345237960, 2554123965, 2762290391, 2969737234, 3176464495, 3382472174, 3587760270, 3792328784, 3996177717,
  4199307068, 4401716838, 4603407029, 4804377642, 5004628679, 5204160143, 5402972034, 5601064356, 5798437112, 5995090304,
  6191023937, 6386238013, 6580732538, 6774507514, 6967562946, 7159898840, 7351515200, 7542412031, 7732589340, 7922047131,
  8110785411, 8298804186, 8486103463, 8672683249, 8858543550, 9043684374, 9228105727, 9411807617, 9594790052, 9777053039,
  9958596587, 10139420703, 10319525396, 10498910672, 10677576540, 10855523009, 11032750086, 11209257780, 11385046098, 11560115050,
  11734464641, 11908094879, 12081005772, 12253197327, 12424669551, 12595422451, 12765456034, 12934770304, 13103365267, 13271240928,
  13438397291, 13604834360, 13770552138, 13935550628, 14099829832, 14263389749, 14426230381, 14588351726, 14749753782, 14910436546,
  15070400013, 15229644178, 15388169034, 15545974571, 15703060779, 15859427647, 16015075161, 16170003306, 16324212065, 16477701421,
  16630471356, 16782521849, 16933852880, 17084464429, 17234356474, 17383528993, 17531981965, 17679715366, 17826729176, 17973023369,
  18118597925, 18263452821, 18407588035, 18551003546, 18693699333, 18835675375, 18976931652, 19117468144, 19257284835, 19396381704,
  19534758735, 19672415913, 19809353222, 19945570648, 20081068179, 20215845802, 20349903507, 20483241285, 20615859126, 20747757024,
  20878934973, 21009392969, 21139131009, 21268149091, 21396447215, 21524025381, 21650883593, 21777021854, 21902440171, 22027138549,
  22151116998, 22274375528, 22396914151, 22518732880, 22639831730, 22760210716, 22879869857, 22998809171, 23117028679, 23234528404,
  23351308367, 23467368593, 23582709109, 23697329941, 23811231118, 23924412669, 24036874625, 24148617018, 24259639880, 24369943244,
  24479527145, 24588391619, 24696536701, 24803962428, 24910668838, 25016655969, 25121923859, 25226472548, 25330302074, 25433412478,
  25535803799, 25637476077, 25738429353, 25838663665, 25938179054, 26036975560, 26135053220, 26232412073, 26329052157, 26424973509,
  26520176166, 26614660162, 26708425532, 26801472308, 26893800523, 26985410206, 27076301385, 27166474087, 27255928337, 27344664157,
  27432681567, 27519980584, 27606561225, 27692423500, 27777567420, 27861992990, 27945700212, 28028689086, 28110959607, 28192511766,
  28273345549, 28353460939, 28432857913, 28511536444, 28589496498, 28666738037, 28743261015, 28819065382, 28894151080, 28968518044,
  29042166201, 29115095472, 29187305769, 29258796994, 29329569043, 29399621797, 29468955131, 29537568908, 29605462979, 29672637182,
  29739091343, 29804825273, 29869838769, 29934131610, 29997703557, 30060554390, 30122683908, 30184091926, 30244778275, 30304742803,
  30363985373, 30422505869, 30480304186, 30537380233, 30593733934, 30649365227, 30704274063, 30758460407, 30811924237, 30864665543,
  30916684326, 30967980601, 31018554393, 31068405737, 31117534680, 31165941279, 31213625601, 31260587721, 31306827724, 31352345704,
  31397141764, 31441216012, 31484568567, 31527199553, 31569109102, 31610297352, 31650764448, 31690510541, 31729535786, 31767840344,
  31805424381, 31842288067, 31878431576, 31913855087, 31948558781, 31982542847, 32015807488, 32048352906, 32080179307, 32111286896,
  32141675879, 32171346462, 32200298851, 32228533252, 32256049874, 32282848925, 32308930611, 32334295135, 32358942698, 32382873498,
  32406087730, 32428585584, 32450367249, 32471432907, 32491782736, 32511416910, 32530335597, 32548538959, 32566027152, 32582800326,
  32598858627, 32614202195, 32628831160, 32642745645, 32655945763, 32668431618, 32680203306, 32691260911, 32701604508, 32711234160,
  32720149918, 32728351822, 32735839900, 32742614166, 32748674621, 32754021253, 32758654037, 32762572929, 32765777872, 32768268791,
  32770045595, 32771108175, 32771456404, 32771090137, 32770009207, 32768213428, 32765702593, 32762476473, 32758534817, 32753877349,
  32748503769, 32742413751, 32735606943, 32728082965, 32719841410, 32710881838, 32701203784, 32690806746, 32679690190, 32667853547,
  32655296211, 32642017538, 32628016842, 32613293397, 32597846431, 32581675128, 32564778622, 32547155996, 32528806279, 32509728443,
  32489921398, 32469383991, 32448114999, 32426113127, 32403377000, 32379905158, 32355696051, 32330748027, 32305059325, 32278628063,
  32251452226, 32223529643, 32194857970, 32165434652, 32135261813, 32104341620, 32072676121, 32040267202, 32007116797, 31973226801,
  31938599793, 31903236991, 31867140222, 31830311275, 31792751902, 31754463818, 31715448700, 31675708189, 31635243887, 31594057313,
  31552149996, 31509523426, 31466179055, 31422118298, 31377342532, 31331853048, 31285651147, 31238738091, 31191115104, 31142783372,
  31093743992, 31043998072, 30993546682, 30942390851, 30890531569, 30837969786, 30784706414, 30730742323, 30676078289, 30620715102,
  30564653511, 30507894223, 30450437904, 30392285178, 30333437302, 30273896048, 30213661782, 30152734939, 30091115796, 30028804584,
  29965801609, 29902107011, 29837720887, 29772644017, 29706876396, 29640417972, 29573268645, 29505428267, 29436896640, 29367673516,
  29297758729, 29227151928, 29155852709, 29083860616, 29011175278, 28937796127, 28863722543, 28788953991, 28713489732, 28637329413,
  28560472323, 28482917538, 28404664072, 28325710876, 28246056836, 28165700932, 28084641913, 28002878460, 27920409181, 27837232614,
  27753347394, 27668751903, 27583444447, 27497423249, 27410686714, 27323233036, 27235059918, 27146165394, 27056547309, 26966203239,
  26875130977, 26783327870, 26690791562, 26597519137, 26503507868, 26408754827, 26313256947, 26217011063, 26120013849, 26022261807,
  25923751320, 25824478619, 25724439774, 25623630703, 25522047108, 25419684692, 25316538765, 25212604429, 25107876565, 25002349819,
  24896018585, 24788876992, 24680918881, 24572137791, 24462526930, 24352079239, 24240787163, 24128642728, 24015637506, 23901762568,
  23787008433, 23671365013, 23554821539, 23437366514, 23318987520, 23199671151, 23079402855, 22958166737, 22835945311, 22712719134,
  22588466363, 22463162088, 22336776611, 22209915486, 22082586635, 21954776679, 21826466633, 21697664440, 21568367217, 21438665662,
  21308385473, 21177606936, 21046327040, 20914542731, 20782250915, 20649448453, 20516132164, 20382298821, 20247939250, 20113056036,
  19977645814, 19841705165, 19705230623, 19568218667, 19430659536, 19292555802, 19153903783, 19014699754, 18874939907, 18734613920,
  18593724351, 18452267238, 18310238524, 18167634101, 18024449794, 17880681360, 17736324482, 17591367846, 17445813925, 17299658182,
  17152895997, 17005522670, 16857533419, 16709011152, 16560024246, 16410391362, 16260122113, 16109196220, 15957608183, 15805367789,
  15652453950, 15498860872, 15344677673, 15189803158, 15034231149, 14877955369, 14720969381, 14563266629, 14404840435, 14245701097,
  14085824453, 13925203381, 13763830565, 13601716559, 13438835683, 13275180149, 13110760663, 12945550288, 12779598217, 12612857591,
  12445300155, 12276916903, 12107698557, 11937635621, 11766739205, 11594978396, 11422342916, 11248822222, 11074405435, 10899103866,
  10722883500, 10545732482, 10367638623, 10188623665, 10008658458, 9827677619, 9645721696, 9462764216, 9278768065, 9093759103,
  8907677169, 8720557687, 8532326261, 8343004093, 8152562391, 7960980332, 7768242007, 7574323142, 7379198259, 7182848462,
  6985250116, 6786378722, 6586210554, 6384713303, 6181882931, 5977664108, 5772025006, 5564932065, 5356349552, 5146239271,
  4934561445, 4721272517, 4506327062, 4289675741, 4071277108, 3851059299, 3628960515, 3404913729, 3178845418, 2950674893,
  2720313727, 2487663362, 2252618235, 2015047252, 1774809449, 1531742722, 1285657487, 1036331222, 783492267, 526808843,
  265860485, 0]

private def c170_out : List Nat :=
[0, 181721345, 362841611, 543360791, 723278879, 902595869, 1081311757, 1259426539, 1436940211, 1613852772,
  1790164219, 1965874551, 2140983768, 2315491870, 2489398858, 2662704733, 2835409497, 3007513152, 3179015702, 3349917150,
  3520217499, 3689916755, 3859014921, 4027512003, 4195408006, 4362702936, 4529396798, 4695489598, 4860981343, 5025872039,
  5190161692, 5353850308, 5516937894, 5679424457, 5841310002, 6002594536, 6163278065, 6323360594, 6482842129, 6641722675,
  6800002237, 6957680819, 7114758425, 7271235058, 7427110721, 7582385417, 7737059146, 7891131909, 8044603706, 8197474535,
  8349744395, 8501413282, 8652481192, 8802948119, 8952814057, 9102078997, 9250742931, 9398805847, 9546267732, 9693128573,
  9839388353, 9985047055, 10130104659, 10274561144, 10418416485, 10561670657, 10704323631, 10846375376, 10987825859, 11128675044,
  11268922892, 11408569361, 11547614406, 11686057979, 11823900029, 11961140501, 12097779337, 12233816474, 12369251846, 12504085383,
  12638317009, 12771946646, 12904974209, 13037399608, 13169222750, 13300443534, 13431061854, 13561077599, 13690490650, 13819300882,
  13947508162, 14075112350, 14202113298, 14328510849, 14454304836, 14579495102, 14704081498, 14828063888, 14951442148, 15074216161,
  15196385819, 15317951024, 15438911683, 15559267714, 15679019041, 15798165596, 15916707319, 16034644157, 16151976064, 16268703002,
  16384824939, 16500341849, 16615253714, 16729560522, 16843262267, 16956358949, 17068850574, 17180737154, 17292018706, 17402695254,
  17512766827, 17622233461, 17731095196, 17839352076, 17947004151, 18054051475, 18160494107, 18266332110, 18371565551, 18476194502,
  18580219038, 18683639238, 18786455185, 18888666966, 18990274670, 19091278390, 19191678224, 19291474271, 19390666633, 19489255416,
  19587240727, 19684622679, 19781401385, 19877576960, 19973149520, 20068119185, 20162486076, 20256250316, 20349412029, 20441971341,
  20533928379, 20625283271, 20716036146, 20806187135, 20895736369, 20984683980, 21073030099, 21160774859, 21247918393, 21334460834,
  21420402315, 21505742968, 21590482925, 21674622318, 21758161279, 21841099937, 21923438423, 22005176865, 22086315391, 22166854128,
  22246793199, 22326132728, 22404872836, 22483013643, 22560555267, 22637497826, 22713841442, 22789586233, 22864732315, 22939279801,
  23013228800, 23086579418, 23159331757, 23231485914, 23303041987, 23374000069, 23444360248, 23514122607, 23583287225, 23651854175,
  23719823526, 23787195341, 23853969678, 23920146589, 23985726120, 24050708311, 24115093197, 24178880806, 24242071159, 24304664270,
  24366660149, 24428058799, 24488860214, 24549064381, 24608671280, 24667680881, 24726093147, 24783908032, 24841125481, 24897745429,
  24953767802, 25009192517, 25064019481, 25118248590, 25171879729, 25224912774, 25277347590, 25329184028, 25380421930, 25431061124,
  25481101425, 25530542636, 25579384546, 25627626931, 25675269553, 25722312158, 25768754478, 25814596230, 25859837113, 25904476812,
  25948514992, 25991951303, 26034785375, 26077016819, 26118645228, 26159670173, 26200091205, 26239907854, 26279119627, 26317726006,
  26355726450, 26393120391, 26429907236, 26466086363, 26501657121, 26536618829, 26570970775, 26604712212, 26637842358, 26670360395,
  26702265464, 26733556666, 26764233057, 26794293647, 26823737395, 26852563205, 26880769925, 26908356339, 26935321161, 26961663030,
  26987380501, 27012472034, 27036935979, 27060770555, 27083977184, 27106557268, 27128512553, 27149844935, 27170555744, 27190646290,
  27210117842, 27228971674, 27247209042, 27264831183, 27281839316, 27298234617, 27314018267, 27329191431, 27343755253, 27357710861,
  27371059336, 27383801715, 27395939069, 27407472505, 27418403003, 27428731497, 27438459011, 27447586524, 27456115024, 27464045621,
  27471379208, 27478116629, 27484258740, 27489806435, 27494760530, 27499121823, 27502891092, 27506069097, 27508656577, 27510654283,
  27512062946, 27512883248, 27513115850, 27512761425, 27511820626, 27510294149, 27508182608, 27505486500, 27502206367, 27498342730,
  27493896641, 27488868121, 27483257662, 27477065736, 27470292794, 27462939266, 27455005562, 27446492070, 27437399156, 27427727132,
  27417476321, 27406647026, 27395239527, 27383254082, 27370690928, 27357550241, 27343832214, 27329537014, 27314664787, 27299215656,
  27283189681, 27266586938, 27249407479, 27231651332, 27213318499, 27194408959, 27174922666, 27154859548, 27134219468, 27113002304,
  27091207907, 27068836103, 27045886691, 27022359442, 26998254618, 26973572879, 26948313817, 26922477081, 26896062204, 26869068689,
  26841496099, 26813343875, 26784611429, 26755298700, 26725405031, 26694929733, 26663872084, 26632231329, 26600006678, 26567197308,
  26533802459, 26499821234, 26465252701, 26430095888, 26394349892, 26358013665, 26321086117, 26283566230, 26245452831, 26206745045,
  26167441726, 26127541568, 26087043220, 26045945285, 26004246316, 25961944942, 25919039618, 25875528746, 25831410677, 25786683707,
  25741346208, 25695396362, 25648832292, 25601652059, 25553853865, 25505435750, 25456395380, 25406730675, 25356439410, 25305519155,
  25253967647, 25201782281, 25148960677, 25095500029, 25041397675, 24986650796, 24931256470, 24875211696, 24818513349, 24761158172,
  24703142815, 24644463810, 24585117563, 24525100363, 24464408330, 24403037583, 24340983938, 24278243047, 24214810391, 24150681266,
  24085850771, 24020313800, 23954065019, 23887098858, 23819409490, 23750990876, 23681836590, 23611939879, 23541293635, 23469890357,
  23397722113, 23324780496, 23251056566, 23176540813, 23101223008, 23025092151, 22948136348, 22870342653, 22791696879, 22712183313,
  22631784360, 22550480014, 22468246201, 22385624587, 22302613432, 22219272575, 22135629262, 22051589072, 21967150202, 21882306563,
  21797060580, 21711410394, 21625354125, 21538889872, 21452011328, 21364720944, 21277016759, 21188896792, 21100359041, 21011396960,
  20922003920, 20832186963, 20741953216, 20651282068, 20560166660, 20468623539, 20376645814, 20284236024, 20191415858, 20098149541,
  20004429929, 19910259514, 19815645723, 19720576351, 19625048968, 19529061106, 19432610287, 19335693991, 19238314773, 19140470083,
  19042152168, 18943358372, 18844091283, 18744348212, 18644137080, 18543444505, 18442251499, 18340566002, 18238385129, 18135799574,
  18032635033, 17928971789, 17824806827, 17720137092, 17614959485, 17509270865, 17403068047, 17296347802, 17189100951, 17081330079,
  16973031814, 16864202735, 16754839372, 16644938201, 16534489456, 16423495707, 16311953268, 16199858410, 16087207320, 15973989673,
  15860208024, 15745858404, 15630936753, 15515438959, 15399360843, 15282698156, 15165446578, 15047594790, 14929145260, 14810093445,
  14690434721, 14570164383, 14449277644, 14327857405, 14205972039, 14083440202, 13960271500, 13836445648, 13711957140, 13586815758,
  13461000406, 13334505285, 13207419505, 13079641867, 12951166183, 12821986170, 12692095383, 12561487259, 12430155113, 12298109234,
  12165325452, 12031796636, 11897515462, 11762492476, 11626701989, 11490136201, 11352805811, 11214683871, 11075819563, 10936166018,
  10795694969, 10654397399, 10512264020, 10369285322, 10225472403, 10080794339, 9935240835, 9788801336, 9641464948, 9493242967,
  9344101363, 9194028264, 9043011464, 8891072688, 8738182767, 8584276300, 8429393815, 8273508819, 8116584175, 7958645720,
  7799633270, 7639582224, 7478418160, 7316162252, 7152785679, 6988267588, 6822592036, 6655734716, 6487670115, 6318379297,
  6147838587, 5976023443, 5802910093, 5628466177, 5452687606, 5275518993, 5096928447, 4916882344, 4735344878, 4552277777,
  4367641175, 4181391425, 3993482999, 3803866446, 3612500193, 3419312236, 3224240619, 3027218134, 2828171055, 2627018456,
  2423671636, 2218031708, 2009992722, 1799423105, 1586181295, 1370104423, 1151001879, 928649711, 702774109, 473039713,
  239018895, 0]

private def c171_out : List Nat :=
[0, 180638579, 360680058, 540124440, 718971726, 897221919, 1074875022, 1251931040, 1428389977, 1604251838,
  1779516629, 1954184356, 2128255027, 2301728648, 2474605227, 2646884772, 2818567292, 2989652796, 3160141293, 3330032793,
  3499327306, 3668024842, 3836125411, 4003629024, 4170535691, 4336845424, 4502558233, 4667674129, 4832193123, 4996115225,
  5159440447, 5322168799, 5484300292, 5645834935, 5806772739, 5967113714, 6126857869, 6286005212, 6444555752, 6602509498,
  6759866456, 6916626633, 7072790036, 7228356669, 7383326538, 7537699646, 7691475995, 7844655588, 7997238425, 8149224507,
  8300613831, 8451406395, 8601602195, 8751201225, 8900203478, 9048608946, 9196417619, 9343629485, 9490244530, 9636262739,
  9781684094, 9926508576, 10070736163, 10214366830, 10357400552, 10499837299, 10641677040, 10782919740, 10923565363, 11063613868,
  11203065213, 11341919351, 11480176232, 11617835803, 11754898006, 11891362781, 12027230064, 12162499785, 12297171871, 12431246243,
  12564722819, 12697601511, 12829882226, 12961564865, 13092649323, 13223135490, 13353023249, 13482312476, 13611003040, 13739094801,
  13866587613, 13993481320, 14119775757, 14245470768, 14370566205, 14495061932, 14618957825, 14742253768, 14864949653, 14987045381,
  15108540859, 15229436003, 15349730737, 15469424991, 15588518704, 15707011821, 15824904294, 15942196083, 16058887153, 16174977477,
  16290467034, 16405355808, 16519643790, 16633330978, 16746417373, 16858902984, 16970787825, 17082071915, 17192755280, 17302837951,
  17412319962, 17521201354, 17629482173, 17737162467, 17844242290, 17950721700, 18056600759, 18161879533, 18266558092, 18370636509,
  18474114861, 18576993228, 18679271695, 18780950348, 18882029278, 18982508578, 19082388344, 19181668675, 19280349671, 19378431438,
  19475914082, 19572797711, 19669082435, 19764768366, 19859855618, 19954344306, 20048234547, 20141526459, 20234220162, 20326315776,
  20417813422, 20508713224, 20599015304, 20688719786, 20777826794, 20866336453, 20954248887, 21041564221, 21128282580, 21214404087,
  21299928867, 21384857043, 21469188738, 21552924074, 21636063173, 21718606154, 21800553137, 21881904239, 21962659576, 22042819263,
  22122383413, 22201352136, 22279725541, 22357503739, 22434686842, 22511274960, 22587268200, 22662666666, 22737470458, 22811679673,
  22885294404, 22958314741, 23030740772, 23102572581, 23173810247, 23244453845, 23314503445, 23383959112, 23452820905, 23521088879,
  23588763084, 23655843563, 23722330353, 23788223487, 23853522990, 23918228882, 23982341176, 24045859878, 24108784989, 24171116504,
  24232854409, 24293998683, 24354549297, 24414506214, 24473869389, 24532638768, 24590814288, 24648395877, 24705383453, 24761776926,
  24817576195, 24872781149, 24927391666, 24981407614, 25034828852, 25087655224, 25139886564, 25191522694, 25242563423, 25293008547,
  25342857849, 25392111098, 25440768050, 25488828446, 25536292012, 25583158458, 25629427480, 25675098755, 25720171945, 25764646694,
  25808522627, 25851799351, 25894476454, 25936553503, 25978030046, 26018905608, 26059179692, 26098851777, 26137921319, 26176387748,
  26214250468, 26251508854, 26288162254, 26324209984, 26359651331, 26394485547, 26428711850, 26462329421, 26495337402, 26527734894,
  26559520954, 26590694593, 26621254772, 26651200398, 26680530322, 26709243331, 26737338145, 26764813408, 26791667681, 26817899430,
  26843507015, 26868488665, 26892845783, 26916579753, 26939691941, 26962184055, 26984057953, 27005314929, 27025956259, 27045983177,
  27065396923, 27084198718, 27102389767, 27119971255, 27136944325, 27153310126, 27169069789, 27184224427, 27198775136, 27212722966,
  27226068922, 27238814045, 27250959411, 27262505969, 27273454624, 27283806370, 27293562157, 27302722943, 27311289808, 27319263616,
  27326645184, 27333435340, 27339634949, 27345244800, 27350265664, 27354698293, 27358543419, 27361801755, 27364474026, 27366560938,
  27368063145, 27368981285, 27369316005, 27369067933, 27368237741, 27366826017, 27364833235, 27362259914, 27359106551, 27355374172,
  27351062777, 27346172836, 27340704798, 27334659092, 27328036126, 27320836287, 27313059942, 27304707436, 27295779060, 27286275116,
  27276195886, 27265541630, 27254312587, 27242508973, 27230130945, 27217178676, 27203652315, 27189551989, 27174877801, 27159629794,
  27143808026, 27127412530, 27110443316, 27092900371, 27074783655, 27056093106, 27036828635, 27016990089, 26996577329, 26975590191,
  26954028485, 26931891994, 26909180475, 26885894171, 26862033723, 26837598708, 26812588762, 26787003404, 26760842123, 26734104470,
  26706789874, 26678897734, 26650427973, 26621379922, 26591752882, 26561546120, 26530758869, 26499390329, 26467439665, 26434906107,
  26401788750, 26368086650, 26333798827, 26298924368, 26263462215, 26227411272, 26190770510, 26153538750, 26115715106, 26077298424,
  26038287392, 25998680651, 25958476798, 25917674381, 25876272022, 25834268171, 25791661225, 25748449530, 25704631377, 25660205134,
  25615168979, 25569521032, 25523259351, 25476382134, 25428887419, 25380772871, 25332036408, 25282675804, 25232688630, 25182072620,
  25130825172, 25078943904, 25026426014, 24973268840, 24919469567, 24865025274, 24809932964, 24754189517, 24697791679, 24640736107,
  24583019338, 24524637786, 24465587746, 24405865347, 24345466716, 24284387678, 24222623897, 24160170865, 24097023892, 24033178090,
  23968628368, 23903369409, 23837395660, 23770701312, 23703280347, 23635126362, 23566232627, 23496592060, 23426197188, 23355040110,
  23283112451, 23210405308, 23136909209, 23062613969, 22987508635, 22911581365, 22834819271, 22757208232, 22678732607, 22599374887,
  22519115163, 22437929482, 22356357731, 22274398179, 22192049086, 22109370291, 22026389040, 21943010912, 21859234103, 21775052526,
  21690468605, 21605480481, 21520086273, 21434284082, 21348067600, 21261439278, 21174397155, 21086939250, 20999063561, 20910763542,
  20822032564, 20732877669, 20643305984, 20553296898, 20462843552, 20371962493, 20280646830, 20188899102, 20096740998, 20004136743,
  19911079193, 19817570840, 19723619111, 19629211801, 19534346480, 19439020680, 19343231923, 19246977689, 19150260533, 19053077905,
  18955422052, 18857290318, 18758685291, 18659604282, 18560055212, 18460024698, 18359493754, 18258470318, 18156951507, 18055028014,
  17952525535, 17849524353, 17746021453, 17642013780, 17537498235, 17432471677, 17326930921, 17220872738, 17114287949, 17007179139,
  16899542936, 16791375919, 16682674618, 16573435509, 16463648826, 16353317139, 16242436762, 16131003966, 16019014938, 15906459353,
  15793339766, 15679652208, 15565392619, 15450556887, 15335140833, 15219140208, 15102550692, 14985360966, 14867573498, 14749183745,
  14630187083, 14510578807, 14390354130, 14269595953, 14148372649, 14026502874, 13903996234, 13780832444, 13657005998, 13532526678,
  13407373388, 13281540329, 13155116611, 13028001035, 12900187413, 12771669462, 12642440737, 12512494675, 12381824591, 12250440774,
  12118319054, 11985452300, 11851833188, 11717472264, 11582343839, 11446440113, 11309771785, 11172311906, 11034109660, 10895118177,
  10755309190, 10614673682, 10473202364, 10330885728, 10187734871, 10043718869, 9898827427, 9753049990, 9606375664, 9458815744,
  9310336202, 9160925165, 9010570427, 8859293713, 8707065854, 8553821449, 8399601026, 8244378092, 8088115510, 7930839117,
  7772488729, 7613099745, 7452597743, 7291003897, 7128289386, 6964433357, 6799419867, 6633224609, 6465822070, 6297193314,
  6127314666, 5956161584, 5783710296, 5609928442, 5434811933, 5258305382, 5080376898, 4900992857, 4720117453, 4537712414,
  4353737874, 4168150186, 3980903822, 3791949331, 3601245140, 3408719245, 3214309690, 3017949267, 2819564250, 2619073713,
  2416388955, 2211411089, 2004034165, 1794126610, 1581546862, 1366132051, 1147691569, 926001463, 700787923, 471715589,
  238356833, 0]

private def c172_m0 : List Nat :=
[0, 178953348, 357314934, 535084779, 712262905, 888849334, 1064844089, 1240247192, 1415058667, 1589278537,
  1762906826, 1935943558, 2108388758, 2280242450, 2451504659, 2622175411, 2792254730, 2961742642, 3130639172, 3298944345,
  3466658187, 3633780723, 3800311979, 3966251980, 4131600750, 4296358315, 4460524699, 4624099927, 4787084023, 4949477010,
  5111278912, 5272489752, 5433109552, 5593138335, 5752576121, 5911422931, 6069678786, 6227343704, 6384417704, 6540900803,
  6696793018, 6852094365, 7006804859, 7160924513, 7314453340, 7467391350, 7619738554, 7771494961, 7922660577, 8073235408,
  8223219458, 8372612730, 8521415224, 8669626939, 8817247872, 8964278018, 9110717370, 9256565919, 9401823653, 9546490558,
  9690566618, 9834051814, 9976946124, 10119249524, 10260961986, 10402083480, 10542613973, 10682553428, 10821901804, 10960659057,
  11098825140, 11236400002, 11373383586, 11509775833, 11645576679, 11780786055, 11915403887, 12049430096, 12182864598, 12315707303,
  12447958116, 12579616936, 12710683654, 12841158156, 12971040319, 13100330013, 13229027101, 13357131436, 13484642862, 13611561232,
  13737886408, 13863618260, 13988756666, 14113301515, 14237252707, 14360610150, 14483373759, 14605543457, 14727119174, 14848100848,
  14968488423, 15088281850, 15207481088, 15326086101, 15444096860, 15561513343, 15678335534, 15794563423, 15910197005, 16025236281,
  16139681259, 16253531950, 16366788372, 16479450548, 16591518506, 16702992279, 16813871906, 16924157430, 17033848899, 17142946364,
  17251449883, 17359359515, 17466675325, 17573397382, 17679525757, 17785060525, 17890001765, 17994349560, 18098103994, 18201265156,
  18303833138, 18405808033, 18507189939, 18607978956, 18708175186, 18807778734, 18906789705, 19005208211, 19103034363, 19200268273,
  19296910055, 19392959825, 19488417700, 19583283799, 19677558242, 19771241150, 19864332645, 19956832850, 20048741888, 20140059884,
  20230786961, 20320923245, 20410468861, 20499423933, 20587788587, 20675562948, 20762747140, 20849341286, 20935345511, 21020759936,
  21105584684, 21189819876, 21273465631, 21356522068, 21438989304, 21520867454, 21602156632, 21682856951, 21762968520, 21842491448,
  21921425840, 21999771803, 22077529446, 22154698876, 22231280196, 22307273506, 22382678902, 22457496477, 22531726320, 22605368515,
  22678423146, 22750890292, 22822770028, 22894062423, 22964767542, 23034885444, 23104416184, 23173359811, 23241716368, 23309485894,
  23376668420, 23443263972, 23509272570, 23574694228, 23639528952, 23703776742, 23767437593, 23830511493, 23892998423, 23954898354,
  24016211251, 24076937071, 24137075761, 24196627261, 24255591501, 24313968402, 24371757876, 24428959825, 24485574142, 24541600708,
  24597039395, 24651890065, 24706152568, 24759826743, 24812912416, 24865409402, 24917317503, 24968636509, 25019366196, 25069506326,
  25119056648, 25168016897, 25216386791, 25264166035, 25311354316, 25357951307, 25403956663, 25449370021, 25494191000, 25538419201,
  25582054206, 25625095576, 25667542852, 25709395555, 25750653182, 25791315207, 25831381080, 25870850226, 25909722044, 25947995905,
  25985671152, 26022747098, 26059223024, 26095098180, 26130371780, 26165043001, 26199110983, 26232574825, 26265433581, 26297686261,
  26329331825, 26360369179, 26390797174, 26420614597, 26449820169, 26478412536, 26506390262, 26533751817, 26560495565, 26586619740,
  26612125711, 26637014827, 26661288420, 26684947803, 26707994631, 26730430706, 26752257272, 26773475555, 26794086738, 26814092012,
  26833492549, 26852289504, 26870484014, 26888077174, 26905070085, 26921463831, 26937259478, 26952458075, 26967060625, 26981068089,
  26994481462, 27007301774, 27019529931, 27031166792, 27042213309, 27052670387, 27062538941, 27071820006, 27080514405, 27088622912,
  27096146314, 27103085434, 27109441020, 27115213803, 27120404493, 27125013783, 27129042347, 27132490870, 27135360018, 27137650408,
  27139362639, 27140497320, 27141055041, 27141036436, 27140442056, 27139272340, 27137527769, 27135208805, 27132316435, 27128850626,
  27124811813, 27120200410, 27115016812, 27109261392, 27102934504, 27096036482, 27088567637, 27080528226, 27071918520, 27062738769,
  27052989200, 27042670020, 27031781414, 27020323510, 27008296448, 26995700347, 26982535304, 26968801393, 26954498627, 26939627035,
  26924186621, 26908177367, 26891599230, 26874452144, 26856736018, 26838450737, 26819596120, 26800172002, 26780178192, 26759614474,
  26738480606, 26716776318, 26694501825, 26671657738, 26648243611, 26624259054, 26599703564, 26574576607, 26548877710, 26522606279,
  26495761692, 26468343846, 26440352052, 26411785589, 26382643702, 26352925605, 26322630477, 26291757464, 26260305775, 26228274485,
  26195662633, 26162469219, 26128693312, 26094333836, 26059389676, 26023859786, 25987742970, 25951038324, 25913744677, 25875860701,
  25837385022, 25798316221, 25758652832, 25718393461, 25677536544, 25636080465, 25594023556, 25551364096, 25508100440, 25464230754,
  25419753145, 25374665661, 25328966488, 25282653652, 25235724811, 25188177871, 25140010598, 25091220554, 25041805465, 24991762721,
  24941089933, 24889784293, 24837843133, 24785263631, 24732042863, 24678177827, 24623665398, 24568502321, 24512685250, 24456210720,
  24399075144, 24341274818, 24282805871, 24223664430, 24163846324, 24103347219, 24042162613, 23980287820, 23917717960, 23854447948,
  23790472477, 23725786005, 23660382734, 23594256659, 23527401391, 23459810219, 23391476078, 23322391517, 23252548658, 23181939152,
  23110554125, 23038384137, 22965419039, 22891647918, 22817058977, 22741639380, 22665375063, 22588250452, 22510248114, 22431348231,
  22351526962, 22271321329, 22190729626, 22109750122, 22028381077, 21946682330, 21864681127, 21782283047, 21699486286, 21616284757,
  21532680884, 21448672808, 21364258648, 21279436505, 21194200071, 21108551797, 21022489722, 20936011865, 20849116224, 20761796253,
  20674045323, 20585870476, 20497278839, 20408249801, 20318776503, 20228875492, 20138539877, 20047772197, 19956594141, 19864969934,
  19772892432, 19680364127, 19587392446, 19493965184, 19400079911, 19305734159, 19210925450, 19115651264, 19019914156, 18923711576,
  18827035771, 18729884085, 18632259106, 18534158145, 18435589123, 18336538657, 18236987761, 18136944373, 18036405610, 17935462165,
  17833939734, 17731918600, 17629395748, 17526368123, 17422832626, 17318786116, 17214225408, 17109147273, 17003542532, 16897413770,
  16790757615, 16683570646, 16575849392, 16467590331, 16358783696, 16249432057, 16139531728, 16029078980, 15918070000, 15806494463,
  15694354924, 15581647414, 15468367873, 15354512189, 15240076183, 15125055606, 15009446138, 14893236460, 14776429040, 14659019335,
  14541002721, 14422374493, 14303129864, 14183351735, 14063108479, 13942218751, 13820692159, 13698508417, 13575662019, 13452162746,
  13327989504, 13203136493, 13077692823, 12951557295, 12824723721, 12697185818, 12568937141, 12439971127, 12310281091, 12179877322,
  12048735650, 11916848944, 11784209880, 11650829004, 11516680627, 11381756949, 11246068669, 11109588838, 10972366640, 10834355205,
  10695526266, 10555870806, 10415379536, 10274042948, 10131872139, 9988836185, 9844924791, 9700127402, 9554433124, 9407853252,
  9260353758, 9111922769, 8962548079, 8812251413, 8661003602, 8508739245, 8355498870, 8201255984, 8045973450, 7889677105,
  7732306765, 7573897829, 7414375875, 7253762077, 7092027614, 6929151632, 6765118190, 6599902980, 6433480489, 6265831781,
  6096933181, 5926760147, 5755288907, 5582487101, 5408350640, 5232824137, 5055875701, 4877471707, 4697576351, 4516151359,
  4333156867, 4148549227, 3962282911, 3774308468, 3584584325, 3393038478, 3199608971, 3004228596, 2806823627, 2607313138,
  2405608428, 2201610610, 1995213733, 1786286226, 1574686526, 1360251763, 1142791329, 922081271, 697847779, 469755493,
  237376785, 0]

private def c172_out : List Nat :=
[0, 178948015, 357304285, 535068832, 712241678, 888822845, 1064812355, 1240210232, 1415016498, 1589231178,
  1762854295, 1935885874, 2108325939, 2280174514, 2451431625, 2622097297, 2792171555, 2961654425, 3130545932, 3298846102,
  3466554960, 3633672531, 3800198841, 3966133915, 4131477778, 4296230455, 4460391971, 4623962351, 4786941618, 4949329797,
  5111126911, 5272332983, 5432948035, 5592972089, 5752405167, 5911247290, 6069498477, 6227158748, 6384228122, 6540706616,
  6696594246, 6851891029, 7006596979, 7160712110, 7314236435, 7467169965, 7619512710, 7771264678, 7922425877, 8072996312,
  8222975988, 8372364907, 8521163069, 8669370474, 8816987119, 8964012998, 9110448105, 9256292430, 9401545962, 9546208687,
  9690280589, 9833761649, 9976651845, 10118951153, 10260659545, 10401776992, 10542303459, 10682238910, 10821583305, 10960336600,
  11098498747, 11236069695, 11373049388, 11509437766, 11645234765, 11780440317, 11915054348, 12049076779, 12182507525, 12315346498,
  12447593601, 12579248734, 12710311788, 12840782648, 12970661193, 13099947292, 13228640808, 13356741594, 13484249494, 13611164361,
  13737486057, 13863214452, 13988349425, 14112890864, 14236838669, 14360192748, 14482953017, 14605119398, 14726691822, 14847670226,
  14968054554, 15087844758, 15207040796, 15325642633, 15443650240, 15561063595, 15677882681, 15794107488, 15909738012, 16024774254,
  16139216221, 16253063925, 16366317384, 16478976620, 16591041662, 16702512542, 16813389300, 16923671978, 17033360625, 17142455292,
  17250956036, 17358862918, 17466176002, 17572895355, 17679021050, 17784553162, 17889491770, 17993836956, 18097588805, 18200747406,
  18303312850, 18405285231, 18506664647, 18607451198, 18707644985, 18807246113, 18906254688, 19004670822, 19102494625, 19199726210,
  19296365690, 19392413182, 19487868803, 19582732671, 19677004907, 19770685632, 19863774967, 19956273035, 20048179960, 20139495866,
  20230220877, 20320355118, 20409898714, 20498851790, 20587214471, 20674986882, 20762169147, 20848761390, 20934763735, 21020176304,
  21104999218, 21189232599, 21272876566, 21355931238, 21438396732, 21520273164, 21601560647, 21682259294, 21762369214, 21841890515,
  21920823304, 21999167687, 22076923773, 22154091669, 22230671477, 22306663298, 22382067228, 22456883359, 22531111781, 22604752578,
  22677805833, 22750271626, 22822150031, 22893441118, 22964144951, 23034261590, 23103791089, 23172733498, 23241088860, 23308857212,
  23376038587, 23442633010, 23508640501, 23574061074, 23638894735, 23703141485, 23766801318, 23829874222, 23892360177, 23954259156,
  24015571123, 24076296034, 24136433837, 24195984471, 24254947867, 24313323946, 24371112620, 24428313790, 24484927350, 24540953181,
  24596391154, 24651241131, 24705502963, 24759176488, 24812261532, 24864757911, 24916665426, 24967983867, 25018713010, 25068852617,
  25118402438, 25167362206, 25215731640, 25263510445, 25310698308, 25357294902, 25403299881, 25448712883, 25493533527, 25537761413,
  25581396124, 25624437220, 25666884243, 25708736713, 25749994128, 25790655961, 25830721663, 25870190658, 25909062345, 25947336095,
  25985011251, 26022087126, 26058563002, 26094438127, 26129711716, 26164382947, 26198450959, 26231914850, 26264773675, 26297026444,
  26328672116, 26359709598, 26390137740, 26419955330, 26449161088, 26477753661, 26505731612, 26533093411, 26559837422, 26585961880,
  26611468152, 26636357588, 26660631520, 26684291261, 26707338466, 26729774937, 26751601917, 26772820632, 26793432266, 26813438008,
  26832839031, 26851636490, 26869831522, 26887425221, 26904418689, 26920813010, 26936609249, 26951808455, 26966411632, 26980419740,
  26993833773, 27006654763, 27018883614, 27030521186, 27041568430, 27052026252, 27061895566, 27071177408, 27079872600, 27087981917,
  27095506144, 27102446105, 27108802548, 27114576203, 27119767781, 27124377975, 27128407459, 27131856917, 27134727015, 27137018371,
  27138731582, 27139867258, 27140425990, 27140408410, 27139815070, 27138646408, 27136902906, 27134585026, 27131693754, 27128229058,
  27124191372, 27119581110, 27114398667, 27108644416, 27102318712, 27095421886, 27087954252, 27079916066, 27071307598, 27062129098,
  27052380794, 27042062893, 27031175579, 27019718979, 27007693235, 26995098465, 26981934766, 26968202212, 26953900816, 26939030606,
  26923591587, 26907583741, 26891007025, 26873861372, 26856146692, 26837862868, 26819009721, 26799587085, 26779594769, 26759032557,
  26737900207, 26716197449, 26693924498, 26671081965, 26647669403, 26623686423, 26599132521, 26574007164, 26548309878, 26522040070,
  26495197117, 26467780916, 26439790778, 26411225982, 26382085774, 26352369366, 26322075938, 26291204636, 26259754669, 26227725112,
  26195115003, 26161923343, 26128149200, 26093791499, 26058849124, 26023321030, 25987206020, 25950503190, 25913211369, 25875329229,
  25836855396, 25797788451, 25758126928, 25717869434, 25677014403, 25635560220, 25593505217, 25550847673, 25507585942, 25463718190,
  25419242525, 25374156994, 25328459783, 25282148919, 25235222059, 25187677110, 25139511836, 25090723800, 25041310729, 24991270012,
  24940599260, 24889295665, 24837356558, 24784779118, 24731560421, 24677697464, 24623187123, 24568026143, 24512211177, 24455738761,
  24398605307, 24340807112, 24282340304, 24223201010, 24163385059, 24102888118, 24041705684, 23979833071, 23917265398, 23853997582,
  23790024315, 23725340054, 23659939003, 23593815156, 23526962124, 23459373195, 23391041305, 23321959003, 23252118410, 23181511178,
  23110128432, 23037960732, 22964997930, 22891229112, 22816642482, 22741225203, 22664963211, 22587840932, 22509840933, 22430943396,
  22351124481, 22270921201, 22190331852, 22109354702, 22027988011, 21946291618, 21864292768, 21781897041, 21699102634, 21615903458,
  21532301939, 21448296217, 21363884411, 21279064622, 21193830541, 21108184620, 21022124899, 20935649395, 20848756107, 20761438490,
  20673689913, 20585517420, 20496928137, 20407901452, 20318430507, 20228531850, 20138198588, 20047433261, 19956257559, 19864635706,
  19772560558, 19680034607, 19587065280, 19493640372, 19399757453, 19305414054, 19210607699, 19115335867, 19019601112, 18923400886,
  18826727435, 18729578103, 18631955478, 18533856871, 18435290203, 18336242091, 18236693549, 18136652515, 18036116106, 17935175014,
  17833654936, 17731636156, 17629115658, 17526090386, 17422557243, 17318513087, 17213954733, 17108878952, 17003276565, 16897150156,
  16790496354, 16683311739, 16575592839, 16467336131, 16358531850, 16249182564, 16139284588, 16028834193, 15917827567, 15806254383,
  15694117197, 15581412041, 15468134854, 15354281524, 15239847871, 15124829648, 15009222534, 14893015209, 14776210142, 14658802790,
  14540788530, 14422162656, 14302920381, 14183144606, 14062903704, 13942016330, 13820492092, 13698310704, 13575466660, 13451969741,
  13327798853, 13202948196, 13077506880, 12951373706, 12824542486, 12697006937, 12568760614, 12439796954, 12310109271, 12179707856,
  12048568537, 11916684185, 11784047475, 11650668953, 11516522930, 11381601606, 11245915679, 11109438202, 10972218358, 10834209276,
  10695382691, 10555729585, 10415240669, 10273906435, 10131737980, 9988704379, 9844795338, 9700000303, 9554308378, 9407730860,
  9260233719, 9111805083, 8962432747, 8812138435, 8660892978, 8508630975, 8355392954, 8201152422, 8045872242, 7889578251,
  7732210264, 7573803681, 7414284080, 7253672635, 7091940526, 6929066898, 6765035810, 6599822954, 6433402817, 6265756463,
  6096860217, 5926689536, 5755220650, 5582421198, 5408287091, 5232762941, 5055816858, 4877415218, 4697522215, 4516099577,
  4333107439, 4148502153, 3962238191, 3774266101, 3584544311, 3393000818, 3199573664, 3004195643, 2806793027, 2607284892,
  2405582535, 2201587071, 1995192548, 1786267395, 1574670049, 1360237640, 1142779560, 922071855, 697840717, 469750785,
  237374431, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 601 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 471 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 102112659 102904230 1000000 tailC_130_1024 471 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 323326801972 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    323326801972 * 791571 ^ 100 ≤ 23 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 23 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 601, (runPrimalTours 601 130 1024 100 (gsInitList180 601)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 601) (b := 130) (epsP := 1024) (s_sub_b := 471) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 102112659) (bp := 102904230) (p := 791571) (q := 1000000)
    (D := 1000000000) (A := 323326801972) (B := 23) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 601 170 44000 9 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 431) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 601 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 430) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 601 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 429) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 601 172 44000 5 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 429) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 601 172 44000 19 c171_out = c172_out := by
  have ha0 : runPrimalTours 601 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 601 172 44000 19 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 601 172 44000 t c171_out) (show (19 : Nat) = 14 + 5 from rfl)).trans
      ((runPrimalTours_add 601 172 44000 14 5 c171_out).trans
        ((congrArg (runPrimalTours 601 172 44000 5) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 601 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 601 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 178947469 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 601 W14_D_FIN W14_EPS_172 (runCone 601 w14OuterCone c172_out) = 178947469 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 178947469 D24 (2070692 * 2070692) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 601 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 601 601 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 601 601 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 601, (gsSchedUQ24_180 601 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 601 w14OuterStages = (runPrimalTours 601 172 W14_EPS_172 19 (runPrimalTours 601 171 W14_EPS_172 2 (runPrimalTours 601 170 W14_EPS_172 9 (runPrimalTours 601 130 W14_EPS_PRE 100 (gsInitList180 601))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 601 w14OuterStages = (runPrimalTours 601 172 44000 19 (runPrimalTours 601 171 44000 2 (runPrimalTours 601 170 44000 9 (runPrimalTours 601 130 1024 100 (gsInitList180 601))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 601, (runPrimalTours 601 170 44000 9 (runPrimalTours 601 130 1024 100 (gsInitList180 601))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 9 h_stage0_le r hr
  have h2 : ∀ r ≤ 601, (runPrimalTours 601 171 44000 2 (runPrimalTours 601 170 44000 9 (runPrimalTours 601 130 1024 100 (gsInitList180 601)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 19 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 601 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 601) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 601) (le_refl 601)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 601) (le_refl 601)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 178947469 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 601 W14_D_FIN W14_EPS_172
            (runCone 601 w14OuterCone (gsSchedUQ24_180 601 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 601 W14_D_FIN W14_EPS_172 (runCone 601 w14OuterCone c172_out) := hmono_n
      _ = 178947469 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((178947469 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2070692 * 2070692 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
