import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 626` Hermite Multiplier (`gamma = 2577451 / 10000 = 257.745100`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 169x3 -> 170x4 -> 171x3 -> 172x18` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `186293237` (`gamma_exact = 257.745099 <= 257.745100`).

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
def W14_GAMMA_NUM : Nat := 2577451
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 4 W14_EPS_172
  , .primal 171 3 W14_EPS_172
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
[0, 1578680000, 3152308224, 4720884672, 6284409344, 7842882240, 9396303360, 10944672704, 12487990272, 14026256064,
  15559470080, 17087632320, 18610742784, 20128801472, 21641808384, 23149763520, 24652666880, 26150518464, 27643318272, 29131066304,
  30613762560, 32091407040, 33563999744, 35031540672, 36494029824, 37951467200, 39403852800, 40851186624, 42293468672, 43730698944,
  45162877440, 46590004160, 48012079104, 49429102272, 50841073664, 52247993280, 53649861120, 55046677184, 56438441472, 57825153984,
  59206814720, 60583423680, 61954980864, 63321486272, 64682939904, 66039341760, 67390691840, 68736990144, 70078236672, 71414431424,
  72745574400, 74071665600, 75392705024, 76708692672, 78019628544, 79325512640, 80626344960, 81922125504, 83212854272, 84498531264,
  85779156480, 87054729920, 88325251584, 89590721472, 90851139584, 92106505920, 93356820480, 94602083264, 95842294272, 97077453504,
  98307560960, 99532616640, 100752620544, 101967572672, 103177473024, 104382321600, 105582118400, 106776863424, 107966556672, 109151198144,
  110330787840, 111505325760, 112674811904, 113839246272, 114998628864, 116152959680, 117302238720, 118446465984, 119585641472, 120719765184,
  121848837120, 122972857280, 124091825664, 125205742272, 126314607104, 127418420160, 128517181440, 129610890944, 130699548672, 131783154624,
  132861708800, 133935211200, 135003661824, 136067060672, 137125407744, 138178703040, 139226946560, 140270138304, 141308278272, 142341366464,
  143369402880, 144392387520, 145410320384, 146423201472, 147431030784, 148433808320, 149431534080, 150424208064, 151411830272, 152394400704,
  153371919360, 154344386240, 155311801344, 156274164672, 157231476224, 158183736000, 159130944000, 160073100224, 161010204672, 161942257344,
  162869258240, 163791207360, 164708104704, 165619950272, 166526744064, 167428486080, 168325176320, 169216814784, 170103401472, 170984936384,
  171861419520, 172732850880, 173599230464, 174460558272, 175316834304, 176168058560, 177014231040, 177855351744, 178691420672, 179522437824,
  180348403200, 181169316800, 181985178624, 182795988672, 183601746944, 184402453440, 185198108160, 185988711104, 186774262272, 187554761664,
  188330209280, 189100605120, 189865949184, 190626241472, 191381481984, 192131670720, 192876807680, 193616892864, 194351926272, 195081907904,
  195806837760, 196526715840, 197241542144, 197951316672, 198656039424, 199355710400, 200050329600, 200739897024, 201424412672, 202103876544,
  202778288640, 203447648960, 204111957504, 204771214272, 205425419264, 206074572480, 206718673920, 207357723584, 207991721472, 208620667584,
  209244561920, 209863404480, 210477195264, 211085934272, 211689621504, 212288256960, 212881840640, 213470372544, 214053852672, 214632281024,
  215205657600, 215773982400, 216337255424, 216895476672, 217448646144, 217996763840, 218539829760, 219077843904, 219610806272, 220138716864,
  220661575680, 221179382720, 221692137984, 222199841472, 222702493184, 223200093120, 223692641280, 224180137664, 224662582272, 225139975104,
  225612316160, 226079605440, 226541842944, 226999028672, 227451162624, 227898244800, 228340275200, 228777253824, 229209180672, 229636055744,
  230057879040, 230474650560, 230886370304, 231293038272, 231694654464, 232091218880, 232482731520, 232869192384, 233250601472, 233626958784,
  233998264320, 234364518080, 234725720064, 235081870272, 235432968704, 235779015360, 236120010240, 236455953344, 236786844672, 237112684224,
  237433472000, 237749208000, 238059892224, 238365524672, 238666105344, 238961634240, 239252111360, 239537536704, 239817910272, 240093232064,
  240363502080, 240628720320, 240888886784, 241144001472, 241394064384, 241639075520, 241879034880, 242113942464, 242343798272, 242568602304,
  242788354560, 243003055040, 243212703744, 243417300672, 243616845824, 243811339200, 244000780800, 244185170624, 244364508672, 244538794944,
  244708029440, 244872212160, 245031343104, 245185422272, 245334449664, 245478425280, 245617349120, 245751221184, 245880041472, 246003809984,
  246122526720, 246236191680, 246344804864, 246448366272, 246546875904, 246640333760, 246728739840, 246812094144, 246890396672, 246963647424,
  247031846400, 247094993600, 247153089024, 247206132672, 247254124544, 247297064640, 247334952960, 247367789504, 247395574272, 247418307264,
  247435988480, 247448617920, 247456195584, 247458721472, 247456195584, 247448617920, 247435988480, 247418307264, 247395574272, 247367789504,
  247334952960, 247297064640, 247254124544, 247206132672, 247153089024, 247094993600, 247031846400, 246963647424, 246890396672, 246812094144,
  246728739840, 246640333760, 246546875904, 246448366272, 246344804864, 246236191680, 246122526720, 246003809984, 245880041472, 245751221184,
  245617349120, 245478425280, 245334449664, 245185422272, 245031343104, 244872212160, 244708029440, 244538794944, 244364508672, 244185170624,
  244000780800, 243811339200, 243616845824, 243417300672, 243212703744, 243003055040, 242788354560, 242568602304, 242343798272, 242113942464,
  241879034880, 241639075520, 241394064384, 241144001472, 240888886784, 240628720320, 240363502080, 240093232064, 239817910272, 239537536704,
  239252111360, 238961634240, 238666105344, 238365524672, 238059892224, 237749208000, 237433472000, 237112684224, 236786844672, 236455953344,
  236120010240, 235779015360, 235432968704, 235081870272, 234725720064, 234364518080, 233998264320, 233626958784, 233250601472, 232869192384,
  232482731520, 232091218880, 231694654464, 231293038272, 230886370304, 230474650560, 230057879040, 229636055744, 229209180672, 228777253824,
  228340275200, 227898244800, 227451162624, 226999028672, 226541842944, 226079605440, 225612316160, 225139975104, 224662582272, 224180137664,
  223692641280, 223200093120, 222702493184, 222199841472, 221692137984, 221179382720, 220661575680, 220138716864, 219610806272, 219077843904,
  218539829760, 217996763840, 217448646144, 216895476672, 216337255424, 215773982400, 215205657600, 214632281024, 214053852672, 213470372544,
  212881840640, 212288256960, 211689621504, 211085934272, 210477195264, 209863404480, 209244561920, 208620667584, 207991721472, 207357723584,
  206718673920, 206074572480, 205425419264, 204771214272, 204111957504, 203447648960, 202778288640, 202103876544, 201424412672, 200739897024,
  200050329600, 199355710400, 198656039424, 197951316672, 197241542144, 196526715840, 195806837760, 195081907904, 194351926272, 193616892864,
  192876807680, 192131670720, 191381481984, 190626241472, 189865949184, 189100605120, 188330209280, 187554761664, 186774262272, 185988711104,
  185198108160, 184402453440, 183601746944, 182795988672, 181985178624, 181169316800, 180348403200, 179522437824, 178691420672, 177855351744,
  177014231040, 176168058560, 175316834304, 174460558272, 173599230464, 172732850880, 171861419520, 170984936384, 170103401472, 169216814784,
  168325176320, 167428486080, 166526744064, 165619950272, 164708104704, 163791207360, 162869258240, 161942257344, 161010204672, 160073100224,
  159130944000, 158183736000, 157231476224, 156274164672, 155311801344, 154344386240, 153371919360, 152394400704, 151411830272, 150424208064,
  149431534080, 148433808320, 147431030784, 146423201472, 145410320384, 144392387520, 143369402880, 142341366464, 141308278272, 140270138304,
  139226946560, 138178703040, 137125407744, 136067060672, 135003661824, 133935211200, 132861708800, 131783154624, 130699548672, 129610890944,
  128517181440, 127418420160, 126314607104, 125205742272, 124091825664, 122972857280, 121848837120, 120719765184, 119585641472, 118446465984,
  117302238720, 116152959680, 114998628864, 113839246272, 112674811904, 111505325760, 110330787840, 109151198144, 107966556672, 106776863424,
  105582118400, 104382321600, 103177473024, 101967572672, 100752620544, 99532616640, 98307560960, 97077453504, 95842294272, 94602083264,
  93356820480, 92106505920, 90851139584, 89590721472, 88325251584, 87054729920, 85779156480, 84498531264, 83212854272, 81922125504,
  80626344960, 79325512640, 78019628544, 76708692672, 75392705024, 74071665600, 72745574400, 71414431424, 70078236672, 68736990144,
  67390691840, 66039341760, 64682939904, 63321486272, 61954980864, 60583423680, 59206814720, 57825153984, 56438441472, 55046677184,
  53649861120, 52247993280, 50841073664, 49429102272, 48012079104, 46590004160, 45162877440, 43730698944, 42293468672, 40851186624,
  39403852800, 37951467200, 36494029824, 35031540672, 33563999744, 32091407040, 30613762560, 29131066304, 27643318272, 26150518464,
  24652666880, 23149763520, 21641808384, 20128801472, 18610742784, 17087632320, 15559470080, 14026256064, 12487990272, 10944672704,
  9396303360, 7842882240, 6284409344, 4720884672, 3152308224, 1578680000, 0]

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
[0, 225757515, 450795546, 675114090, 898713144, 1121592707, 1343752775, 1565193346, 1785914417, 2005915985,
  2225198046, 2443760598, 2661603638, 2878727162, 3095131168, 3310815652, 3525780610, 3740026040, 3953551938, 4166358301,
  4378445125, 4589812407, 4800460145, 5010388335, 5219596974, 5428086059, 5635855587, 5842905555, 6049235961, 6254846802,
  6459738076, 6663909780, 6867361912, 7070094471, 7272107454, 7473400860, 7673974688, 7873828936, 8072963603, 8271378689,
  8469074193, 8666050115, 8862306454, 9057843211, 9252660386, 9446757979, 9640135992, 9832794426, 10024733282, 10215952562,
  10406452268, 10596232402, 10785292967, 10973633966, 11161255401, 11348157276, 11534339595, 11719802362, 11904545581, 12088569256,
  12271873392, 12454457995, 12636323069, 12817468620, 12997894654, 13177601177, 13356588195, 13534855715, 13712403743, 13889232287,
  14065341353, 14240730949, 14415401082, 14589351760, 14762582990, 14935094780, 15106887139, 15277960074, 15448313593, 15617947704,
  15786862416, 15955057736, 16122533673, 16289290234, 16455327427, 16620645260, 16785243741, 16949122877, 17112282675, 17274723142,
  17436444285, 17597446110, 17757728622, 17917291827, 18076135730, 18234260336, 18391665648, 18548351669, 18704318402, 18859565848,
  19014094008, 19167902882, 19320992470, 19473362769, 19625013775, 19775945485, 19926157892, 20075650990, 20224424770, 20372479221,
  20519814332, 20666430089, 20812326477, 20957503479, 21101961078, 21245699255, 21388717991, 21531017265, 21672597057, 21813457345,
  21953598107, 22093019321, 22231720965, 22369703016, 22506965452, 22643508251, 22779331390, 22914434847, 23048818601, 23182482630,
  23315426914, 23447651434, 23579156169, 23709941101, 23840006213, 23969351487, 24097976908, 24225882460, 24353068129, 24479533902,
  24605279768, 24730305716, 24854611736, 24978197820, 25101063961, 25223210153, 25344636392, 25465342675, 25585329000, 25704595366,
  25823141775, 25940968230, 26058074734, 26174461293, 26290127914, 26405074606, 26519301379, 26632808245, 26745595217, 26857662309,
  26969009538, 27079636921, 27189544478, 27298732229, 27407200196, 27514948402, 27621976871, 27728285630, 27833874705, 27938744125,
  28042893919, 28146324118, 28249034753, 28351025857, 28452297464, 28552849608, 28652682324, 28751795649, 28850189619, 28947864272,
  29044819646, 29141055779, 29236572710, 29331370479, 29425449126, 29518808690, 29611449211, 29703370729, 29794573284, 29885056916,
  29974821664, 30063867567, 30152194663, 30239802990, 30326692585, 30412863484, 30498315723, 30583049336, 30667064355, 30750360812,
  30832938738, 30914798160, 30995939105, 31076361598, 31156065660, 31235051313, 31313318573, 31390867456, 31467697974, 31543810136,
  31619203949, 31693879414, 31767836531, 31841075295, 31913595697, 31985397723, 32056481356, 32126846573, 32196493347, 32265421644,
  32333631425, 32401122646, 32467895256, 32533949196, 32599284402, 32663900802, 32727798316, 32790976856, 32853436324, 32915176615,
  32976197612, 33036499189, 33096081209, 33154943523, 33213085969, 33270508373, 33327210546, 33383192285, 33438453368, 33492993558,
  33546812634, 33599910395, 33652286655, 33703941247, 33754874018, 33805084831, 33854573570, 33903340130, 33951384420, 33998706364,
  34045305900, 34091182979, 34136337566, 34180769639, 34224479187, 34267466213, 34309730731, 34351272765, 34392092352, 34432189538,
  34471564380, 34510216945, 34548147308, 34585355554, 34621841777, 34657606079, 34692648570, 34726969368, 34760568597, 34793446389,
  34825602882, 34857038221, 34887752557, 34917746045, 34947018846, 34975571126, 35003403055, 35030514807, 35056906561, 35082578497,
  35107530806, 35131763689, 35155277350, 35178071994, 35200147826, 35221505052, 35242143878, 35262064510, 35281267154, 35299752019,
  35317519313, 35334569241, 35350902008, 35366517814, 35381416857, 35395599331, 35409065428, 35421815336, 35433849237, 35445167309,
  35455769726, 35465656656, 35474828261, 35483284697, 35491026114, 35498052658, 35504364468, 35509961676, 35514844403, 35519012764,
  35522466862, 35525206793, 35527232641, 35528544481, 35529142376, 35529026377, 35528196524, 35526652845, 35524395354, 35521424052,
  35517738927, 35513339953, 35508227088, 35502400274, 35495859436, 35488604483, 35480635306, 35471951778, 35462553753, 35452441066,
  35441613530, 35430070938, 35417813061, 35404839647, 35391150421, 35376745083, 35361623308, 35345784743, 35329229008, 35311955696,
  35293964368, 35275254557, 35255825762, 35235677449, 35214809049, 35193219956, 35170909525, 35147877072, 35124121870, 35099643147,
  35074440087, 35048511824, 35021857441, 34994475967, 34966366374, 34937527572, 34907958408, 34877657659, 34846624030, 34814856146,
  34782352547, 34749111683, 34715131902, 34680411443, 34644948425, 34608740831, 34571786491, 34534083061, 34495627986, 34456423390,
  34416471440, 34375774184, 34334333508, 34292151346, 34249229593, 34205570828, 34161176269, 34116047743, 34070187039, 34023595909,
  33976276068, 33928229193, 33879456925, 33829960866, 33779742535, 33728803461, 33677145134, 33624769006, 33571676492, 33517868969,
  33463347728, 33408114070, 33352169257, 33295514513, 33238151024, 33180079887, 33121302210, 33061819062, 33001631473, 32940740434,
  32879146895, 32816851766, 32753855918, 32690160127, 32625765183, 32560671835, 32494880790, 32428392714, 32361208231, 32293328597,
  32224755586, 32155489563, 32085530963, 32014880062, 31943537093, 31871502361, 31798776007, 31725358126, 31651249499, 31576450120,
  31500959938, 31424778854, 31347906718, 31270343333, 31192088452, 31113141908, 31033503349, 30953172373, 30872148523, 30790431428,
  30708020521, 30624915180, 30541114871, 30456618855, 30371426779, 30285537932, 30198951390, 30111666167, 30023681214, 29934995417,
  29845607756, 29755516980, 29664721770, 29573220735, 29481012411, 29388095433, 29294468185, 29200128971, 29105076016, 29009307724,
  28912822289, 28815617414, 28717691133, 28619041290, 28519665462, 28419561443, 28318726580, 28217158514, 28114854332, 28011811306,
  27908026507, 27803496870, 27698219229, 27592190258, 27485406458, 27377864214, 27269559756, 27160489154, 27050648327, 26940032975,
  26828638802, 26716461118, 26603495025, 26489735404, 26375176901, 26259813909, 26143640559, 26026650691, 25908837844, 25790195226,
  25670715778, 25550391945, 25429215753, 25307178773, 25184272077, 25060486184, 24935811007, 24810235776, 24683748994, 24556338243,
  24427990117, 24298690065, 24168422190, 24037169006, 23904911072, 23771626544, 23637290511, 23501873277, 23365980394, 23229619786,
  23092778072, 22955436269, 22817602318, 22679273339, 22540540026, 22401228080, 22261417786, 22121106133, 21980290067, 21838966494,
  21697132275, 21554784229, 21411919129, 21268527800, 21124612830, 20980170851, 20835198445, 20689692146, 20543648433, 20397057545,
  20249922053, 20102238277, 19954002491, 19805210887, 19655853143, 19505931818, 19355442948, 19204382477, 19052746297, 18900530233,
  18747730041, 18594341406, 18440353013, 18285767335, 18130579834, 17974785892, 17818380808, 17661359801, 17503805777, 17345787114,
  17187122473, 17027821467, 16867863817, 16707244023, 16545971872, 16384026276, 16221401441, 16058186484, 15894280213, 15729676447,
  15564368910, 15398351165, 15231616656, 15064158705, 14895987610, 14727079209, 14557426380, 14387021806, 14215876043, 14043963411,
  13871276119, 13697824876, 13523582744, 13348598916, 13172826533, 12996237339, 12818822329, 12640572226, 12461477533, 12281549360,
  12100756795, 11919089558, 11736537107, 11553088563, 11368755236, 11183503113, 10997320338, 10810194722, 10622148007, 10433151042,
  10243138445, 10052150765, 9860161528, 9667133620, 9473092901, 9277979209, 9081827970, 8884564787, 8686210862, 8486737403,
  8286123587, 8084353505, 7881402883, 7677246243, 7471864689, 7265234586, 7057331434, 6848131509, 6637602501, 6425740372,
  6212489792, 5997818932, 5781694234, 5564079964, 5344937927, 5124228343, 4901907658, 4677930446, 4452247368, 4224816977,
  3995567411, 3764436870, 3531358326, 3296258258, 3059055976, 2819663054, 2577980931, 2333904047, 2087301307, 1838031747,
  1585933263, 1330816271, 1072458249, 810587537, 544872356, 274892241, 0]

private def eVec130 : List Nat :=
[0, 6918340, 13821116, 20708179, 27579384, 34434586, 41273640, 48096403, 54902731, 61692481,
  68465514, 75221686, 81960860, 88682894, 95387652, 102074994, 108744785, 115396887, 122031166, 128647486,
  135245714, 141825716, 148387360, 154930516, 161455051, 167960835, 174447741, 180915638, 187364400, 193793900,
  200204011, 206594608, 212965568, 219316765, 225648078, 231959383, 238250561, 244521491, 250772052, 257002126,
  263211595, 269400342, 275568250, 281715203, 287841088, 293945790, 300029195, 306091192, 312131669, 318150516,
  324147621, 330122877, 336076175, 342007408, 347916469, 353803253, 359667654, 365509568, 371328892, 377125524,
  382899363, 388650306, 394378255, 400083110, 405764773, 411423146, 417058133, 422669638, 428257567, 433821824,
  439362317, 444878953, 450371640, 455840288, 461284807, 466705108, 472101101, 477472701, 482819820, 488142372,
  493440272, 498713436, 503961782, 509185225, 514383686, 519557082, 524705334, 529828362, 534926089, 539998437,
  545045328, 550066688, 555062441, 560032512, 564976829, 569895319, 574787910, 579654530, 584495111, 589309583,
  594097876, 598859924, 603595659, 608305016, 612987929, 617644334, 622274166, 626877365, 631453866, 636003609,
  640526534, 645022581, 649491691, 653933806, 658348869, 662736824, 667097614, 671431187, 675737486, 680016461,
  684268058, 688492225, 692688914, 696858073, 700999654, 705113609, 709199891, 713258454, 717289252, 721292241,
  725267377, 729214617, 733133919, 737025242, 740888547, 744723792, 748530941, 752309954, 756060796, 759783430,
  763477821, 767143936, 770781739, 774391200, 777972286, 781524966, 785049211, 788544991, 792012278, 795451044,
  798861263, 802242909, 805595958, 808920384, 812216166, 815483280, 818721704, 821931419, 825112404, 828264641,
  831388110, 834482794, 837548678, 840585744, 843593979, 846573367, 849523896, 852445553, 855338326, 858202205,
  861037178, 863843237, 866620374, 869368579, 872087847, 874778171, 877439546, 880071967, 882675430, 885249931,
  887795470, 890312043, 892799650, 895258291, 897687966, 900088677, 902460427, 904803217, 907117051, 909401934,
  911657870, 913884866, 916082927, 918252061, 920392276, 922503580, 924585983, 926639494, 928664124, 930659884,
  932626786, 934564844, 936474069, 938354477, 940206082, 942028898, 943822943, 945588232, 947324783, 949032614,
  950711743, 952362189, 953983973, 955577113, 957141632, 958677551, 960184892, 961663678, 963113933, 964535679,
  965928942, 967293748, 968630120, 969938087, 971217674, 972468910, 973691821, 974886437, 976052787, 977190900,
  978300806, 979382537, 980436122, 981461594, 982458986, 983428329, 984369657, 985283005, 986168405, 987025893,
  987855505, 988657278, 989431249, 990177458, 990895945, 991586752, 992249919, 992885491, 993493512, 994074027,
  994627081, 995152722, 995650997, 996121956, 996565648, 996982123, 997371433, 997733630, 998068766, 998376896,
  998658074, 998912355, 999139795, 999340451, 999514380, 999661641, 999782292, 999876393, 999944004, 999985186,
  1000000000, 999988508, 999950774, 999886859, 999796829, 999680746, 999538678, 999370688, 999176843, 998957210,
  998711855, 998440846, 998144251, 997822139, 997474579, 997101639, 996703391, 996279903, 995831247, 995357494,
  994858715, 994334983, 993786369, 993212947, 992614788, 991991967, 991344557, 990672632, 989976266, 989255534,
  988510511, 987741273, 986947893, 986130449, 985289016, 984423671, 983534490, 982621550, 981684927, 980724700,
  979740944, 978733739, 977703162, 976649290, 975572202, 974471977, 973348693, 972202428, 971033262, 969841273,
  968626541, 967389144, 966129163, 964846677, 963541765, 962214507, 960864983, 959493273, 958099457, 956683614,
  955245826, 953786172, 952304733, 950801589, 949276821, 947730508, 946162732, 944573573, 942963111, 941331428,
  939678603, 938004718, 936309853, 934594089, 932857506, 931100184, 929322206, 927523651, 925704600, 923865133,
  922005331, 920125275, 918225045, 916304721, 914364384, 912404115, 910423993, 908424099, 906404512, 904365314,
  902306584, 900228403, 898130849, 896014004, 893877946, 891722755, 889548511, 887355294, 885143182, 882912322,
  880662857, 878394930, 876108684, 873804260, 871481796, 869141433, 866783307, 864407556, 862014314, 859603717,
  857175898, 854730989, 852269122, 849790428, 847295035, 844783073, 842254668, 839709947, 837149037, 834572060,
  831979141, 829370402, 826745966, 824105952, 821450482, 818779672, 816093643, 813392510, 810676390, 807945397,
  805199648, 802439255, 799664330, 796874985, 794071333, 791253481, 788421540, 785575619, 782715824, 779842262,
  776955039, 774054261, 771140031, 768212454, 765271631, 762317664, 759350656, 756370705, 753377912, 750372376,
  747354193, 744323463, 741280281, 738224742, 735156943, 732076977, 728984938, 725880919, 722765012, 719637308,
  716497898, 713346873, 710184321, 707010331, 703824992, 700628390, 697420612, 694201745, 690971872, 687731080,
  684479452, 681217071, 677944021, 674660382, 671366237, 668061667, 664746752, 661421570, 658086202, 654740726,
  651385218, 648019758, 644644420, 641259281, 637864417, 634459902, 631045811, 627622216, 624189192, 620746811,
  617295144, 613834264, 610364240, 606885144, 603397045, 599900013, 596394116, 592879422, 589355999, 585823914,
  582283234, 578734025, 575176352, 571610281, 568035877, 564453202, 560862322, 557263298, 553656194, 550041073,
  546417994, 542787020, 539148212, 535501630, 531847333, 528185381, 524515832, 520838746, 517154180, 513462192,
  509762839, 506056177, 502342262, 498621152, 494892900, 491157561, 487415191, 483665844, 479916497, 476167150,
  472417803, 468668456, 464919109, 461169762, 457420415, 453671068, 449921721, 446172374, 442423027, 438673680,
  434924333, 431174986, 427425639, 423676292, 419926945, 416177598, 412428251, 408678904, 404929557, 401180210,
  397430863, 393681516, 389932169, 386182822, 382433475, 378684128, 374934781, 371185434, 367436087, 363686740,
  359937393, 356188046, 352438699, 348689352, 344940005, 341190658, 337441311, 333691964, 329942617, 326193270,
  322443923, 318694576, 314945229, 311195882, 307446535, 303697188, 299947840, 296198492, 292449144, 288699796,
  284950448, 281201100, 277451752, 273702404, 269953056, 266203708, 262454360, 258705012, 254955664, 251206316,
  247456968, 243707620, 239958272, 236208924, 232459576, 228710228, 224960880, 221211532, 217462184, 213712836,
  209963488, 206214140, 202464792, 198715444, 194966096, 191216748, 187467400, 183718052, 179968704, 176219356,
  172470008, 168720660, 164971312, 161221964, 157472616, 153723268, 149973920, 146224572, 142475224, 138725876,
  134976528, 131227180, 127477832, 123728484, 119979136, 116229788, 112480440, 108731092, 104981744, 101232396,
  97483048, 93733700, 89984352, 86235004, 82485656, 78736308, 74986960, 71237612, 67488264, 63738916,
  59989568, 56240220, 52490872, 48741524, 44992176, 41242828, 37493480, 33744132, 29994784, 26245436,
  22496088, 18746740, 14997392, 11248044, 7498696, 3749348, 0]

private def u130 : List Nat :=
[0, 225757516, 450795547, 675114091, 898713145, 1121592708, 1343752776, 1565193347, 1785914418, 2005915986,
  2225198047, 2443760599, 2661603639, 2878727163, 3095131169, 3310815653, 3525780611, 3740026041, 3953551939, 4166358302,
  4378445126, 4589812408, 4800460146, 5010388336, 5219596975, 5428086060, 5635855588, 5842905556, 6049235962, 6254846803,
  6459738077, 6663909781, 6867361913, 7070094472, 7272107455, 7473400861, 7673974689, 7873828937, 8072963604, 8271378690,
  8469074194, 8666050116, 8862306455, 9057843212, 9252660387, 9446757980, 9640135993, 9832794427, 10024733283, 10215952563,
  10406452269, 10596232403, 10785292969, 10973633968, 11161255403, 11348157278, 11534339597, 11719802364, 11904545583, 12088569258,
  12271873394, 12454457997, 12636323071, 12817468622, 12997894656, 13177601179, 13356588197, 13534855717, 13712403745, 13889232289,
  14065341355, 14240730951, 14415401084, 14589351762, 14762582992, 14935094782, 15106887141, 15277960076, 15448313595, 15617947706,
  15786862418, 15955057738, 16122533675, 16289290236, 16455327429, 16620645262, 16785243743, 16949122879, 17112282677, 17274723144,
  17436444287, 17597446112, 17757728624, 17917291829, 18076135732, 18234260338, 18391665650, 18548351671, 18704318404, 18859565850,
  19014094010, 19167902884, 19320992472, 19473362771, 19625013777, 19775945487, 19926157894, 20075650992, 20224424772, 20372479223,
  20519814334, 20666430091, 20812326479, 20957503481, 21101961080, 21245699257, 21388717994, 21531017268, 21672597060, 21813457348,
  21953598110, 22093019324, 22231720968, 22369703019, 22506965455, 22643508254, 22779331393, 22914434850, 23048818604, 23182482633,
  23315426917, 23447651437, 23579156172, 23709941104, 23840006216, 23969351490, 24097976911, 24225882463, 24353068132, 24479533905,
  24605279771, 24730305719, 24854611739, 24978197823, 25101063964, 25223210156, 25344636395, 25465342678, 25585329003, 25704595369,
  25823141778, 25940968233, 26058074737, 26174461296, 26290127917, 26405074609, 26519301382, 26632808248, 26745595220, 26857662312,
  26969009541, 27079636924, 27189544481, 27298732232, 27407200199, 27514948405, 27621976874, 27728285633, 27833874708, 27938744128,
  28042893922, 28146324121, 28249034756, 28351025860, 28452297467, 28552849611, 28652682327, 28751795652, 28850189622, 28947864275,
  29044819649, 29141055782, 29236572713, 29331370482, 29425449129, 29518808693, 29611449214, 29703370732, 29794573287, 29885056919,
  29974821667, 30063867570, 30152194666, 30239802993, 30326692588, 30412863487, 30498315726, 30583049339, 30667064358, 30750360815,
  30832938741, 30914798163, 30995939108, 31076361601, 31156065663, 31235051316, 31313318576, 31390867459, 31467697977, 31543810139,
  31619203952, 31693879417, 31767836534, 31841075298, 31913595700, 31985397726, 32056481359, 32126846576, 32196493350, 32265421647,
  32333631428, 32401122649, 32467895259, 32533949199, 32599284405, 32663900805, 32727798319, 32790976859, 32853436327, 32915176618,
  32976197615, 33036499192, 33096081212, 33154943526, 33213085972, 33270508376, 33327210549, 33383192288, 33438453371, 33492993561,
  33546812637, 33599910398, 33652286658, 33703941250, 33754874021, 33805084834, 33854573573, 33903340133, 33951384423, 33998706367,
  34045305903, 34091182982, 34136337569, 34180769642, 34224479190, 34267466216, 34309730734, 34351272768, 34392092355, 34432189541,
  34471564383, 34510216948, 34548147311, 34585355557, 34621841780, 34657606082, 34692648573, 34726969371, 34760568600, 34793446392,
  34825602885, 34857038224, 34887752560, 34917746048, 34947018849, 34975571129, 35003403058, 35030514810, 35056906564, 35082578500,
  35107530809, 35131763692, 35155277353, 35178071997, 35200147829, 35221505055, 35242143881, 35262064513, 35281267157, 35299752022,
  35317519316, 35334569244, 35350902011, 35366517817, 35381416860, 35395599334, 35409065431, 35421815339, 35433849240, 35445167312,
  35455769729, 35465656659, 35474828264, 35483284700, 35491026117, 35498052661, 35504364471, 35509961679, 35514844406, 35519012767,
  35522466865, 35525206796, 35527232644, 35528544484, 35529142379, 35529026380, 35528196527, 35526652848, 35524395357, 35521424055,
  35517738930, 35513339956, 35508227091, 35502400277, 35495859439, 35488604486, 35480635309, 35471951781, 35462553756, 35452441069,
  35441613533, 35430070941, 35417813064, 35404839650, 35391150424, 35376745086, 35361623311, 35345784746, 35329229011, 35311955699,
  35293964371, 35275254560, 35255825765, 35235677452, 35214809052, 35193219959, 35170909528, 35147877075, 35124121873, 35099643150,
  35074440090, 35048511827, 35021857444, 34994475970, 34966366377, 34937527575, 34907958411, 34877657662, 34846624033, 34814856149,
  34782352550, 34749111686, 34715131905, 34680411446, 34644948428, 34608740834, 34571786494, 34534083064, 34495627989, 34456423393,
  34416471443, 34375774187, 34334333511, 34292151349, 34249229596, 34205570831, 34161176272, 34116047746, 34070187042, 34023595912,
  33976276071, 33928229196, 33879456928, 33829960869, 33779742538, 33728803464, 33677145137, 33624769009, 33571676495, 33517868972,
  33463347731, 33408114073, 33352169260, 33295514516, 33238151027, 33180079890, 33121302213, 33061819065, 33001631476, 32940740437,
  32879146898, 32816851769, 32753855921, 32690160130, 32625765186, 32560671838, 32494880793, 32428392717, 32361208234, 32293328600,
  32224755589, 32155489566, 32085530966, 32014880065, 31943537096, 31871502364, 31798776010, 31725358129, 31651249502, 31576450123,
  31500959941, 31424778857, 31347906721, 31270343336, 31192088455, 31113141911, 31033503352, 30953172376, 30872148526, 30790431431,
  30708020524, 30624915183, 30541114874, 30456618858, 30371426782, 30285537935, 30198951393, 30111666170, 30023681217, 29934995420,
  29845607759, 29755516983, 29664721773, 29573220738, 29481012414, 29388095436, 29294468187, 29200128973, 29105076018, 29009307726,
  28912822291, 28815617416, 28717691135, 28619041292, 28519665464, 28419561445, 28318726582, 28217158516, 28114854334, 28011811308,
  27908026509, 27803496872, 27698219231, 27592190260, 27485406460, 27377864216, 27269559758, 27160489156, 27050648329, 26940032977,
  26828638804, 26716461120, 26603495027, 26489735406, 26375176903, 26259813911, 26143640561, 26026650693, 25908837846, 25790195228,
  25670715780, 25550391947, 25429215755, 25307178775, 25184272079, 25060486186, 24935811009, 24810235778, 24683748996, 24556338245,
  24427990119, 24298690067, 24168422192, 24037169008, 23904911074, 23771626546, 23637290513, 23501873279, 23365980396, 23229619788,
  23092778074, 22955436271, 22817602320, 22679273341, 22540540028, 22401228082, 22261417788, 22121106135, 21980290069, 21838966496,
  21697132277, 21554784231, 21411919131, 21268527802, 21124612832, 20980170853, 20835198447, 20689692148, 20543648435, 20397057547,
  20249922055, 20102238279, 19954002493, 19805210889, 19655853145, 19505931820, 19355442950, 19204382479, 19052746299, 18900530235,
  18747730043, 18594341408, 18440353015, 18285767337, 18130579836, 17974785894, 17818380810, 17661359803, 17503805778, 17345787115,
  17187122474, 17027821468, 16867863818, 16707244024, 16545971873, 16384026277, 16221401442, 16058186485, 15894280214, 15729676448,
  15564368911, 15398351166, 15231616657, 15064158706, 14895987611, 14727079210, 14557426381, 14387021807, 14215876044, 14043963412,
  13871276120, 13697824877, 13523582745, 13348598917, 13172826534, 12996237340, 12818822330, 12640572227, 12461477534, 12281549361,
  12100756796, 11919089559, 11736537108, 11553088564, 11368755237, 11183503114, 10997320339, 10810194723, 10622148008, 10433151043,
  10243138446, 10052150766, 9860161529, 9667133621, 9473092902, 9277979210, 9081827971, 8884564788, 8686210863, 8486737404,
  8286123588, 8084353506, 7881402884, 7677246244, 7471864690, 7265234587, 7057331435, 6848131510, 6637602502, 6425740373,
  6212489793, 5997818933, 5781694235, 5564079965, 5344937928, 5124228344, 4901907659, 4677930447, 4452247369, 4224816978,
  3995567412, 3764436871, 3531358327, 3296258259, 3059055977, 2819663055, 2577980932, 2333904048, 2087301308, 1838031748,
  1585933264, 1330816272, 1072458250, 810587538, 544872357, 274892242, 0]

private def c169_out : List Nat :=
[0, 204210099, 407784274, 610722233, 813023685, 1014688338, 1215715902, 1416106088, 1615858606, 1814973167,
  2013449484, 2211287271, 2408486241, 2605046109, 2800966591, 2996247404, 3190888265, 3384888893, 3578249008, 3770968331,
  3963046583, 4154483488, 4345278770, 4535432155, 4724943369, 4913812140, 5102038197, 5289621270, 5476561091, 5662857392,
  5848509908, 6033518374, 6217882527, 6401602105, 6584676848, 6767106496, 6948890792, 7130029479, 7310522302, 7490369008,
  7669569344, 7848123060, 8026029907, 8203289636, 8379902001, 8555866757, 8731183660, 8905852468, 9079872939, 9253244834,
  9425967914, 9598041943, 9769466684, 9940241903, 10110367367, 10279842844, 10448668102, 10616842913, 10784367047, 10951240278,
  11117462379, 11283033125, 11447952292, 11612219658, 11775835000, 11938798097, 12101108728, 12262766675, 12423771719, 12584123643,
  12743822230, 12902867263, 13061258528, 13218995809, 13376078892, 13532507563, 13688281609, 13843400817, 13997864975, 14151673871,
  14304827292, 14457325027, 14609166864, 14760352591, 14910881997, 15060754869, 15209970996, 15358530165, 15506432164, 15653676780,
  15800263799, 15946193007, 16091464190, 16236077131, 16380031614, 16523327421, 16665964334, 16807942133, 16949260596, 17089919501,
  17229918623, 17369257736, 17507936613, 17645955023, 17783312734, 17920009511, 18056045118, 18191419314, 18326131857, 18460182501,
  18593570997, 18726297092, 18858360530, 18989761050, 19120498387, 19250572272, 19379982429, 19508728579, 19636810437, 19764227710,
  19890980099, 20017067298, 20142488994, 20267244885, 20391334685, 20514758126, 20637514950, 20759604913, 20881027783, 21001783339,
  21121871373, 21241291688, 21360044098, 21478128429, 21595544518, 21712292212, 21828371369, 21943781858, 22058523557, 22172596355,
  22286000150, 22398734851, 22510800375, 22622196648, 22732923606, 22842981194, 22952369365, 23061088083, 23169137319, 23276517053,
  23383227272, 23489267971, 23594639153, 23699340828, 23803373014, 23906735736, 24009429025, 24111452919, 24212807463, 24313492708,
  24413508712, 24512855538, 24611533256, 24709541942, 24806881678, 24903552549, 24999554648, 25094888071, 25189552922, 25283549309,
  25376877342, 25469537138, 25561528816, 25652852501, 25743508321, 25833496409, 25922816901, 26011469935, 26099455655, 26186774206,
  26273425738, 26359410402, 26444728352, 26529379746, 26613364743, 26696683504, 26779336193, 26861322976, 26942644020, 27023299493,
  27103289565, 27182614408, 27261274194, 27339269097, 27416599291, 27493264950, 27569266250, 27644603365, 27719276471, 27793285743,
  27866631356, 27939313485, 28011332307, 28082688004, 28153380756, 28223410742, 28292778139, 28361483123, 28429525867, 28496906542,
  28563625316, 28629682358, 28695077834, 28759811906, 28823884734, 28887296473, 28950047274, 29012137286, 29073566652, 29134335513,
  29194444003, 29253892252, 29312680387, 29370808528, 29428276790, 29485085284, 29541234113, 29596723378, 29651553173, 29705723586,
  29759234698, 29812086582, 29864279305, 29915812926, 29966687497, 30016903061, 30066459653, 30115357299, 30163596017, 30211175816,
  30258096694, 30304358640, 30349961634, 30394905647, 30439190635, 30482816546, 30525783316, 30568090867, 30609739112, 30650727948,
  30691057262, 30730726925, 30769736795, 30808086716, 30845776516, 30882806008, 30919174989, 30954883239, 30989930521, 31024316581,
  31058041146, 31091103923, 31123504599, 31155242843, 31186318301, 31216730597, 31246479332, 31275564082, 31303984397, 31331739803,
  31358829797, 31385253846, 31411011389, 31436101832, 31460524549, 31484278878, 31507364120, 31529779536, 31551524347, 31572597729,
  31592998811, 31612726671, 31631780335, 31650158768, 31667860874, 31684885486, 31701231361, 31716897171, 31731881493, 31746182794,
  31759799408, 31772733082, 31784985906, 31796560119, 31807457388, 31817679360, 31827227635, 31836103819, 31844309497, 31851846234,
  31858715574, 31864919015, 31870458059, 31875334190, 31879548870, 31883103541, 31885999597, 31888238386, 31889821288, 31890749718,
  31891024960, 31890648251, 31889620918, 31887944238, 31885619498, 31882648104, 31879031242, 31874770049, 31869865671, 31864319290,
  31858132009, 31851304910, 31843839054, 31835735481, 31826995211, 31817619272, 31807608671, 31796964363, 31785687283, 31773778373,
  31761238556, 31748068796, 31734269971, 31719842843, 31704788215, 31689106869, 31672800118, 31655868238, 31638311976, 31620132058,
  31601329188, 31581904047, 31561857293, 31541189561, 31519901464, 31497993557, 31475466407, 31452320558, 31428556529, 31404174817,
  31379175894, 31353560173, 31327328078, 31300480010, 31273016345, 31244937434, 31216243565, 31186935040, 31157012135, 31126475101,
  31095324162, 31063559517, 31031181339, 30998189773, 30964584897, 30930366804, 30895535558, 30860091196, 30824033727, 30787363131,
  30750079880, 30712184846, 30673677824, 30634558667, 30594827109, 30554482853, 30513525660, 30471955170, 30429770989, 30386973253,
  30343561499, 30299535230, 30254893915, 30209636987, 30163763844, 30117273848, 30070166426, 30022440865, 29974096414, 29925132284,
  29875547751, 29825341946, 29774513957, 29723062941, 29670987901, 29618288137, 29564962675, 29511010380, 29456430071, 29401220519,
  29345380444, 29288908642, 29231803731, 29174064277, 29115688793, 29056675734, 28997023634, 28936730832, 28875795607, 28814216177,
  28751990898, 28689117964, 28625595191, 28561420650, 28496592265, 28431107754, 28364965000, 28298161543, 28230695147, 28162563148,
  28093763025, 28024292100, 27954147587, 27883326624, 27811826220, 27739643252, 27666774503, 27593216635, 27518966185, 27444019569,
  27368373033, 27292022822, 27214964874, 27137194963, 27058708689, 26979501467, 26899568511, 26818904829, 26737505199, 26655364161,
  26572475995, 26488834769, 26404434159, 26319267513, 26233327819, 26146607673, 26059099233, 25970794181, 25881683662, 25791758246,
  25701007780, 25609421335, 25516987082, 25423692134, 25329522356, 25234462075, 25138493728, 25041597324, 24943748780, 24845510695,
  24746942908, 24648072665, 24548805545, 24449139745, 24349069176, 24248596263, 24147719147, 24046435948, 23944744765, 23842639291,
  23740121977, 23637190862, 23533843965, 23430079284, 23325890273, 23221270303, 23116226416, 23010765739, 22904867661, 22798525323,
  22691755272, 22584550617, 22476913897, 22368866802, 22260373556, 22151427014, 22042029669, 21932188948, 21821892646, 21711138334,
  21599923542, 21488245793, 21376102567, 21263496419, 21150424800, 21036879956, 20922859231, 20808365212, 20693395212, 20577957150,
  20462037645, 20345617709, 20228705282, 20111297479, 19993484994, 19875093523, 19756203349, 19636811458, 19516914793, 19396510257,
  19275594708, 19154164961, 19032217786, 18909744006, 18786746204, 18663221009, 18539165000, 18414574707, 18289446606, 18163770932,
  18037550253, 17910780884, 17783459096, 17655581076, 17527136499, 17398127920, 17268551370, 17138402790, 17007678067, 16876373021,
  16744483404, 16612004896, 16478926178, 16345249718, 16210970973, 16076085319, 15940588051, 15804474382, 15667827214, 15530714918,
  15392956151, 15254560519, 15115507738, 14975792301, 14835423989, 14694381708, 14552659658, 14410346949, 14267342381, 14123639768,
  13979232825, 13834115108, 13688280054, 13541720978, 13394448169, 13246437457, 13097681712, 12948173609, 12797923694, 12646906277,
  12495113559, 12342556239, 12189207369, 12035116131, 11880235656, 11724537677, 11568013178, 11410652869, 11252447241, 11093407392,
  10933502398, 10772721964, 10611055535, 10448492217, 10285043306, 10120674772, 9955374743, 9789131014, 9621965309, 9453848459,
  9284715063, 9114605649, 8943493723, 8771342150, 8598176765, 8423937385, 8248659409, 8072268415, 7894785577, 7716182074,
  7536437053, 7355534572, 7173450323, 6990158792, 6805641045, 6619873406, 6432831332, 6244491052, 6054820207, 5863814707,
  5671419164, 5477601688, 5282328655, 5085564259, 4887270228, 4687406697, 4485930018, 4282794663, 4077951180, 3871357997,
  3662943110, 3452644563, 3240395148, 3026121139, 2809741610, 2591167860, 2370301003, 2147035087, 1921238540, 1692769801,
  1461465999, 1227136526, 989557428, 748454896, 503493571, 254245824, 0]

private def c170_out : List Nat :=
[0, 191815736, 383022553, 573620380, 763609147, 952988784, 1141759223, 1329920397, 1517472241, 1704414691,
  1890747683, 2076471157, 2261585051, 2446089307, 2629983867, 2813268674, 2995943673, 3178008809, 3359464030, 3540309284,
  3720544521, 3900169691, 4079184746, 4257589640, 4435384326, 4612568761, 4789142900, 4965106702, 5140460125, 5315203130,
  5489335677, 5662857729, 5835769248, 6008070199, 6179760548, 6350840261, 6521309305, 6691167649, 6860415262, 7029052114,
  7197078177, 7364493422, 7531297823, 7697491354, 7863073989, 8028045703, 8192406473, 8356156275, 8519295087, 8681822886,
  8843739652, 9005045364, 9165740001, 9325823544, 9485295973, 9644157270, 9802407416, 9960046392, 10117074181, 10273490765,
  10429296126, 10584490247, 10739073110, 10893044699, 11046404995, 11199153982, 11351291642, 11502817957, 11653732909, 11804036480,
  11953728652, 12102809405, 12251278721, 12399136579, 12546382958, 12693017837, 12839041194, 12984453006, 13129253250, 13273441901,
  13417018933, 13559984319, 13702338032, 13844080041, 13985210317, 14125728827, 14265635537, 14404930412, 14543613415, 14681684507,
  14819143647, 14955990793, 15092225899, 15227848918, 15362859800, 15497258492, 15631044940, 15764219087, 15896780871, 16028730229,
  16160067094, 16290791396, 16420903060, 16550402010, 16679288163, 16807561434, 16935221734, 17062268968, 17188703036, 17314523835,
  17439731255, 17564325181, 17688305492, 17811672061, 17934424754, 18056563431, 18178087943, 18298998135, 18419293842, 18538974890,
  18658041115, 18776492362, 18894328489, 19011549367, 19128154874, 19244144898, 19359519335, 19474278091, 19588421079, 19701948221,
  19814859447, 19927154694, 20038833908, 20149897043, 20260344058, 20370174922, 20479389610, 20587988103, 20695970390, 20803336467,
  20910086335, 21016220003, 21121737484, 21226638798, 21330923972, 21434593040, 21537646039, 21640083014, 21741904014, 21843109094,
  21943698312, 22043671733, 22143029426, 22241771464, 22339897925, 22437408891, 22534304447, 22630584684, 22726249696, 22821299581,
  22915734440, 23009554378, 23102759504, 23195349929, 23287325767, 23378687136, 23469434158, 23559566956, 23649085655, 23737990383,
  23826281270, 23913958449, 24001022053, 24087472218, 24173309082, 24258532784, 24343143464, 24427141264, 24510526328, 24593298799,
  24675458823, 24757006544, 24837942109, 24918265665, 24997977359, 25077077337, 25155565747, 25233442736, 25310708450, 25387363036,
  25463406639, 25538839405, 25613661478, 25687873001, 25761474117, 25834464967, 25906845690, 25978616423, 26049777304, 26120328467,
  26190270047, 26259602183, 26328325011, 26396438665, 26463943275, 26530838968, 26597125868, 26662804095, 26727873765, 26792334994,
  26856187893, 26919432570, 26982069126, 27044097659, 27105518261, 27166331021, 27226536021, 27286133338, 27345123044, 27403505205,
  27461279881, 27518447127, 27575006990, 27630959512, 27686304728, 27741042668, 27795173355, 27848696804, 27901613024, 27953922014,
  28005623766, 28056718264, 28107205482, 28157085387, 28206357936, 28255023076, 28303080746, 28350530874, 28397373377, 28443608163,
  28489235130, 28534254164, 28578665139, 28622467918, 28665662352, 28708248278, 28750225521, 28791593893, 28832353193, 28872503204,
  28912043696, 28950974423, 28989295124, 29027005522, 29064105324, 29100594219, 29136471878, 29171737955, 29206392085, 29240433883,
  29273862944, 29306678842, 29338881130, 29370469337, 29401442970, 29431801511, 29461544416, 29490671115, 29519181010, 29547073473,
  29574347846, 29601003441, 29627039535, 29652455370, 29677250151, 29701423044, 29724973173, 29747899618, 29770201412, 29791877538,
  29812926925, 29833348444, 29853140903, 29872303040, 29890833519, 29908730918, 29925993721, 29942620302, 29958608905, 29973961002,
  29988678045, 30002761830, 30016214304, 30029036845, 30041230814, 30052797527, 30063738307, 30074054458, 30083747266, 30092817998,
  30101267876, 30109098130, 30116309970, 30122904589, 30128883159, 30134246808, 30138996619, 30143133708, 30146659228, 30149574204,
  30151879613, 30153576526, 30154665965, 30155148962, 30155026671, 30154300027, 30152969919, 30151037246, 30148502943, 30145367870,
  30141632866, 30137298752, 30132366329, 30126836378, 30120709690, 30113987038, 30106669144, 30098756710, 30090250450, 30081151056,
  30071459264, 30061175727, 30050300982, 30038835610, 30026780171, 30014135756, 30000902423, 29987080703, 29972671106, 29957674120,
  29942090214, 29925919833, 29909163404, 29891821329, 29873893956, 29855381646, 29836284737, 29816603545, 29796338364, 29775489466,
  29754057064, 29732041384, 29709442630, 29686260982, 29662496597, 29638149569, 29613220009, 29587708002, 29561613610, 29534936869,
  29507677791, 29479836363, 29451412547, 29422406238, 29392817346, 29362645755, 29331891322, 29300553879, 29268633229, 29236129664,
  29203043878, 29169375492, 29135124187, 29100289527, 29064871045, 29028868335, 28992280869, 28955108088, 28917349960, 28879005859,
  28840075126, 28800557069, 28760450961, 28719756042, 28678471516, 28636596653, 28594130586, 28551072409, 28507421180, 28463176024,
  28418335919, 28372899805, 28326866690, 28280235430, 28233005176, 28185174809, 28136743050, 28087708576, 28038070015, 27987825948,
  27936975029, 27885515739, 27833446508, 27780765711, 27727471670, 27673562783, 27619037257, 27563893240, 27508128819, 27451742220,
  27394731508, 27337094375, 27278828764, 27219932475, 27160403102, 27100238406, 27039435806, 26977992945, 26915907043, 26853175459,
  26789795399, 26725763963, 26661078174, 26595734930, 26529730996, 26463063046, 26395727633, 26327721187, 26259040019, 26189680271,
  26119638083, 26048909293, 25977489576, 25905374434, 25832559185, 25759038949, 25684808641, 25609862949, 25534196324, 25457802959,
  25380676836, 25302811550, 25224200369, 25144836204, 25064711576, 24983818572, 24902148805, 24819693355, 24736442732, 24652386728,
  24567514361, 24481813756, 24395271988, 24307874888, 24219606763, 24130450037, 24040384723, 23949386765, 23858001006, 23766225706,
  23674120704, 23581713246, 23488908910, 23395705894, 23302098109, 23208087981, 23113673650, 23018853235, 22923624837, 22827982147,
  22731927617, 22635459287, 22538575174, 22441273277, 22343547051, 22245389865, 22146808763, 22047810871, 21948375577, 21848496024,
  21748188758, 21647446888, 21546272952, 21444688641, 21342658179, 21240174422, 21137239862, 21033861926, 20930028409, 20825736881,
  20720984874, 20615769910, 20510089469, 20403946105, 20297337270, 20190255210, 20082697269, 19974666035, 19866158819, 19757183542,
  19647726821, 19537769670, 19427320027, 19316375009, 19205025308, 19093096621, 18980669232, 18867740125, 18754306244, 18640364492,
  18525911727, 18410944764, 18295460374, 18179449378, 18062914361, 17945851950, 17828258726, 17710131217, 17591465900, 17472253010,
  17352495115, 17232188530, 17111329526, 16989914291, 16867932498, 16745386703, 16622272938, 16498587142, 16374325203, 16249482941,
  16124056109, 15998040386, 15871424452, 15744210777, 15616394816, 15487971947, 15358937464, 15229286580, 15099102196, 14968452685,
  14837156702, 14705223855, 14572633858, 14439381205, 14305475677, 14170896180, 14035636914, 13899786989, 13763245206, 13626005377,
  13488061219, 13349406287, 13210034018, 13069937726, 12929127702, 12787579774, 12645286813, 12502241494, 12358454363, 12213899731,
  12068569798, 11922475262, 11775589176, 11627960723, 11479543032, 11330307838, 11180246123, 11029348598, 10877605755, 10725028691,
  10571586481, 10417268831, 10262065187, 10105964653, 9948978526, 9791072776, 9632235531, 9472454586, 9311751665, 9150097599,
  8987426987, 8823780357, 8659131216, 8493442427, 8326739827, 8158963231, 7990148039, 7820219830, 7649199776, 7477059058,
  7303776821, 7129337124, 6953715659, 6776886913, 6598831950, 6419527095, 6238947805, 6057070310, 5873862249, 5689319533,
  5503386774, 5316032082, 5127221833, 4936920221, 4745088974, 4551688227, 4356674332, 4160001761, 3961621062, 3761490663,
  3559538561, 3355702798, 3149916168, 2942104943, 2732188199, 2520077234, 2305673161, 2088870029, 1869536267, 1647530312,
  1422689294, 1194822605, 963706291, 729066544, 490568003, 247783040, 0]

private def c171_out : List Nat :=
[0, 188656578, 376713964, 564172133, 751031059, 937290718, 1122951088, 1308012145, 1492473869, 1676336239,
  1859599235, 2042262838, 2224327031, 2405791797, 2586657119, 2766922983, 2946589374, 3125656278, 3304123682, 3481991575,
  3659259946, 3835928784, 4011998080, 4187467825, 4362338012, 4536608633, 4710279682, 4883351153, 5055823041, 5227695341,
  5398968051, 5569641167, 5739714687, 5909188610, 6078062935, 6246337662, 6414012791, 6581088323, 6747564259, 6913440601,
  7078717352, 7243394515, 7407472092, 7570950088, 7733828506, 7896107351, 8057786628, 8218866341, 8379346495, 8539227096,
  8698508149, 8857189660, 9015271634, 9172754077, 9329636995, 9485920393, 9641604276, 9796688650, 9951173520, 10105058891,
  10258344767, 10411031153, 10563118053, 10714605470, 10865493407, 11015781867, 11165470851, 11314560361, 11463050397, 11610940958,
  11758232044, 11904923653, 12051015781, 12196508425, 12341401579, 12485695237, 12629389391, 12772484033, 12914979152, 13056874736,
  13198170772, 13338867246, 13478964140, 13618461436, 13757359114, 13895657151, 14033355522, 14170454201, 14306953159, 14442852364,
  14578151783, 14712851378, 14846951111, 14980450939, 15113350817, 15245650696, 15377350525, 15508450249, 15638949808, 15768849141,
  15898148180, 16026846856, 16154945093, 16282442812, 16409339928, 16535636353, 16661331992, 16786426746, 16910920509, 17034813170,
  17158104610, 17280794705, 17402883324, 17524370327, 17645255567, 17765538887, 17885220122, 18004299116, 18122775722, 18240649802,
  18357921229, 18474589888, 18590655672, 18706118482, 18820978228, 18935234826, 19048888202, 19161938288, 19274385024, 19386228357,
  19497468242, 19608104640, 19718137520, 19827566856, 19936392630, 20044614829, 20152233447, 20259248484, 20365659946, 20471467845,
  20576672198, 20681273027, 20785270361, 20888664235, 20991454688, 21093641764, 21195225513, 21296205988, 21396583248, 21496357355,
  21595528376, 21694096382, 21792061448, 21889423652, 21986183076, 22082339806, 22177893932, 22272845546, 22367194743, 22460941623,
  22554086289, 22646628844, 22738569396, 22829908054, 22920644934, 23010780149, 23100313816, 23189246054, 23277576983, 23365306726,
  23452435406, 23538963149, 23624890082, 23710216333, 23794942031, 23879067306, 23962592289, 24045517112, 24127841907, 24209566806,
  24290691942, 24371217449, 24451143459, 24530470105, 24609197521, 24687325838, 24764855188, 24841785702, 24918117511, 24993850744,
  25068985530, 25143521996, 25217460268, 25290800470, 25363542725, 25435687154, 25507233876, 25578183008, 25648534668, 25718288977,
  25787446053, 25856006011, 25923968963, 25991335018, 26058104280, 26124276851, 26189852828, 26254832307, 26319215380, 26383002135,
  26446192654, 26508787015, 26570785291, 26632187549, 26692993852, 26753204257, 26812818815, 26871837572, 26930260567, 26988087834,
  27045319400, 27101955286, 27157995506, 27213440069, 27268288976, 27322542222, 27376199794, 27429261670, 27481727821, 27533598209,
  27584872788, 27635551502, 27685634287, 27735121068, 27784011763, 27832306278, 27880004509, 27927106343, 27973611655, 28019520310,
  28064832160, 28109547047, 28153664800, 28197185234, 28240108154, 28282433350, 28324160599, 28365289663, 28405820290, 28445752213,
  28485085150, 28523818804, 28561952859, 28599486984, 28636420830, 28672754029, 28708486196, 28743616925, 28778145790, 28812072346,
  28845396125, 28878116638, 28910233371, 28941745786, 28972653319, 29002955382, 29032651357, 29061740598, 29090222428, 29118096141,
  29145360996, 29172016218, 29198060994, 29223494473, 29248315762, 29272523926, 29296117981, 29319096896, 29341459585, 29363204904,
  29384331648, 29404838543, 29424724239, 29443987304, 29462626211, 29480639326, 29498024884, 29514784298, 29530918961, 29546430249,
  29561319879, 29575589718, 29589241070, 29602275220, 29614693410, 29626496889, 29637686889, 29648264622, 29658231283, 29667588023,
  29676336000, 29684476354, 29692010207, 29698938663, 29705262781, 29710983574, 29716102092, 29720619419, 29724536513, 29727854287,
  29730573744, 29732695841, 29734221545, 29735151944, 29735487909, 29735230267, 29734379852, 29732937538, 29730904123, 29728280384,
  29725067081, 29721264955, 29716874726, 29711897127, 29706332871, 29700182621, 29693447020, 29686126725, 29678222370, 29669734635,
  29660664115, 29651011292, 29640776691, 29629960818, 29618564705, 29606588359, 29594032258, 29580896857, 29567182593, 29552889880,
  29538019113, 29522570666, 29506544891, 29489942084, 29472762555, 29455006593, 29436674465, 29417766415, 29398282667, 29378223385,
  29357588747, 29336378910, 29314594006, 29292234146, 29269299379, 29245789769, 29221705355, 29197046154, 29171812159, 29146003336,
  29119619629, 29092660956, 29065127169, 29037018136, 29008333699, 28979073674, 28949237850, 28918825989, 28887838340, 28856275551,
  28824137204, 28791422941, 28758132286, 28724264736, 28689819845, 28654797049, 28619195752, 28583015883, 28546256780, 28508917748,
  28470998059, 28432496952, 28393413633, 28353747272, 28313497105, 28272662230, 28231241710, 28189234571, 28146639904, 28103456657,
  28059683739, 28015320126, 27970364644, 27924816412, 27878674282, 27831936945, 27784603050, 27736671197, 27688139939, 27639007903,
  27589273544, 27538935264, 27487991413, 27436440288, 27384280262, 27331509517, 27278126177, 27224128306, 27169514106, 27114281619,
  27058428517, 27001952720, 26944852008, 26887123955, 26828766302, 26769776449, 26710152020, 26649890217, 26588988382, 26527443704,
  26465253268, 26402414081, 26338923025, 26274776853, 26209972225, 26144505682, 26078373643, 26011572407, 25944098107, 25875946873,
  25807114536, 25737596763, 25667389050, 25596486711, 25524884863, 25452578418, 25379562063, 25305830249, 25231377172, 25156196817,
  25080282784, 25003628348, 24926226430, 24848069562, 24769149846, 24689458911, 24608987857, 24527727216, 24445666808, 24362795682,
  24279102000, 24194572878, 24109194198, 24022950324, 23935823749, 23847794568, 23758838832, 23669497026, 23579767419, 23489648271,
  23399199421, 23308448115, 23217299932, 23125753068, 23033801436, 22941447460, 22848689281, 22755525018, 22661952772, 22567966235,
  22473567858, 22378755680, 22283527720, 22187881976, 22091811902, 21995310869, 21898385919, 21801044179, 21703265038, 21605041637,
  21506390523, 21407304805, 21307787022, 21207858863, 21107484553, 21006656948, 20905378540, 20803656756, 20701479391, 20598844015,
  20495748160, 20392189348, 20288165059, 20183677848, 20078725165, 19973299257, 19867397468, 19761022386, 19654171322, 19546852197,
  19439051628, 19330750629, 19221957138, 19112668272, 19002974724, 18892702190, 18781930953, 18670657998, 18558880270, 18446594670,
  18333798057, 18220487246, 18106659008, 17992304164, 17877425299, 17762019041, 17646081969, 17529610613, 17412601449, 17295044711,
  17176942969, 17058292537, 16939089686, 16819330603, 16699004963, 16578115321, 16456657708, 16334628064, 16212022277, 16088836168,
  15965065488, 15840705917, 15715746136, 15590188613, 15464028805, 15337262088, 15209883757, 15081889025, 14953360793, 14824367434,
  14694727604, 14564450909, 14433517064, 14301920563, 14169671188, 14036747843, 13903144729, 13768950956, 13634065325, 13498481648,
  13362193642, 13225194862, 13087478745, 12949038606, 12809884734, 12669992959, 12529356150, 12387966983, 12245836004, 12102937524,
  11959263743, 11814825360, 11669595426, 11523623125, 11376861587, 11229282545, 11080876982, 10931635609, 10781548918, 10630628006,
  10478841949, 10326180452, 10172632960, 10018188579, 9862858604, 9706609007, 9549427915, 9391303122, 9232256353, 9072258439,
  8911243979, 8749253501, 8586260512, 8422227875, 8257181427, 8091060984, 7923901945, 7755629888, 7586265987, 7415781421,
  7244155337, 7071371792, 6897406479, 6722233885, 6545835074, 6368186371, 6189263234, 6009041891, 5827489982, 5644603418,
  5460326812, 5274628273, 5087474177, 4898828718, 4708653624, 4516909029, 4323551286, 4128534867, 3931810321, 3733336075,
  3533040125, 3330860515, 3126730037, 2920574965, 2712314373, 2501859560, 2289111639, 2073964660, 1856287050, 1635937247,
  1412752381, 1186541844, 957081683, 724098088, 487255699, 246126888, 0]

private def c172_m0 : List Nat :=
[0, 186305050, 372017972, 557138772, 741667456, 925604032, 1108948507, 1291700891, 1473861193, 1655429423,
  1836405592, 2016789711, 2196581793, 2375781850, 2554389896, 2732405944, 2909830009, 3086662106, 3262902251, 3438550461,
  3613606752, 3788071142, 3961943649, 4135224292, 4307913089, 4480010060, 4651515226, 4822428606, 4992750222, 5162480096,
  5331618249, 5500164704, 5668119484, 5835482611, 6002254110, 6168434004, 6334022317, 6499019073, 6663424298, 6827238016,
  6990460251, 7153091030, 7315130377, 7476578317, 7637434876, 7797700080, 7957373953, 8116456521, 8274947809, 8432847842,
  8590156645, 8746874242, 8903000658, 9058535917, 9213480042, 9367833057, 9521594985, 9674765848, 9827345668, 9979334466,
  10130732263, 10281539079, 10431754933, 10581379843, 10730413827, 10878856902, 11026709083, 11173970385, 11320640821, 11466720404,
  11612209145, 11757107054, 11901414140, 12045130409, 12188255868, 12330790520, 12472734368, 12614087412, 12754849651, 12895021082,
  13034601700, 13173591498, 13311990466, 13449798593, 13587015865, 13723642265, 13859677775, 13995122373, 14129976034, 14264238731,
  14397910434, 14530991109, 14663480719, 14795379224, 14926686580, 15057402739, 15187527650, 15317061257, 15446003501, 15574354317,
  15702113636, 15829281384, 15955857483, 16081841848, 16207234390, 16332035013, 16456243616, 16579860091, 16702884322, 16825316188,
  16947155559, 17068402296, 17189056254, 17309117276, 17428585215, 17547459933, 17665741300, 17783429194, 17900523504, 18017024130,
  18132930980, 18248243969, 18362963021, 18477088065, 18590619039, 18703555887, 18815898560, 18927647017, 19038801222, 19149361147,
  19259326769, 19368698072, 19477475046, 19585657686, 19693245993, 19800239975, 19906639644, 20012445017, 20117656117, 20222272972,
  20326295615, 20429724085, 20532558425, 20634798683, 20736444911, 20837497166, 20937955508, 21037820001, 21137090714, 21235767718,
  21333851089, 21431340905, 21528237249, 21624540206, 21720249864, 21815366315, 21909889653, 22003819976, 22097157384, 22189901978,
  22282053863, 22373613145, 22464579936, 22554954346, 22644736488, 22733926475, 22822524424, 22910530452, 22997944678, 23084767222,
  23170998205, 23256637749, 23341685977, 23426143012, 23510008978, 23593284000, 23675968203, 23758061711, 23839564650, 23920477145,
  24000799321, 24080531302, 24159673212, 24238225175, 24316187313, 24393559748, 24470342601, 24546535991, 24622140038, 24697154858,
  24771580567, 24845417279, 24918665106, 24991324158, 25063394544, 25134876369, 25205769740, 25276074766, 25345791554, 25414920207,
  25483460824, 25551413503, 25618778335, 25685555410, 25751744813, 25817346627, 25882360931, 25946787800, 26010627304, 26073879507,
  26136544469, 26198622244, 26260112882, 26321016426, 26381332914, 26441062378, 26500204844, 26558760332, 26616728855, 26674110420,
  26730905028, 26787112673, 26842733343, 26897767018, 26952213671, 27006073266, 27059345760, 27112031101, 27164129228, 27215640071,
  27266563552, 27316899582, 27366648064, 27415808890, 27464381943, 27512367093, 27559764202, 27606573122, 27652793690, 27698425733,
  27743469066, 27787923492, 27831788799, 27875064764, 27917751150, 27959847705, 28001354164, 28042270246, 28082595655, 28122330079,
  28161473190, 28200024643, 28237984076, 28275351108, 28312125340, 28348306353, 28383893709, 28418886950, 28453285595, 28487089142,
  28520297066, 28552908816, 28584923817, 28616341468, 28647161141, 28677382178, 28707003892, 28736025565, 28764446446, 28792265750,
  28819482654, 28846096298, 28872105780, 28897510156, 28922308434, 28946499575, 28970082485, 28993056015, 29015418953, 29037170019,
  29058307859, 29078831037, 29098738023, 29118027181, 29136696747, 29154748088, 29172182553, 29189001475, 29205206167, 29220798284,
  29235779629, 29250151445, 29263914958, 29277071352, 29289621817, 29301567526, 29312909634, 29323649278, 29333787553, 29343325560,
  29352264383, 29360605089, 29368348726, 29375496298, 29382048766, 29388007124, 29393372404, 29398145510, 29402327303, 29405918734,
  29408920708, 29411334140, 29413160066, 29414399308, 29415052642, 29415120853, 29414604765, 29413505127, 29411822668, 29409558100,
  29406712115, 29403285388, 29399278603, 29394692427, 29389527477, 29383784351, 29377463659, 29370565992, 29363091983, 29355042183,
  29346417031, 29337217008, 29327442577, 29317094724, 29306173417, 29294679091, 29282612160, 29269973018, 29256762040, 29242979579,
  29228625969, 29213701521, 29198206493, 29182141155, 29165505757, 29148300528, 29130525673, 29112181378, 29093267770, 29073784990,
  29053733158, 29033112370, 29011922700, 28990164161, 28967836782, 28944940568, 28921475500, 28897441536, 28872838610, 28847666631,
  28821925483, 28795614986, 28768734975, 28741285259, 28713265622, 28684675822, 28655515590, 28625785140, 28595485084, 28564614975,
  28533174424, 28501162927, 28468579951, 28435425022, 28401697548, 28367396905, 28332522992, 28297075119, 28261052564, 28224454574,
  28187280362, 28149529107, 28111199955, 28072292117, 28032804666, 27992736641, 27952087043, 27910854940, 27869039257, 27826638880,
  27783652762, 27740079706, 27695918810, 27651168902, 27605828653, 27559896691, 27513371596, 27466251902, 27418536216, 27370222974,
  27321310559, 27271797304, 27221681488, 27170961465, 27119635402, 27067701406, 27015157525, 26962001945, 26908232692, 26853847424,
  26798844047, 26743220327, 26686973826, 26630102271, 26572603051, 26514473778, 26455711643, 26396313978, 26336277963, 26275600672,
  26214279104, 26152310133, 26089690505, 26026416874, 25962485775, 25897893621, 25832636708, 25766711165, 25700113119, 25632838399,
  25564882672, 25496241435, 25426910002, 25356883493, 25286156824, 25214724687, 25142581541, 25069721588, 24996138823, 24921826856,
  24846778976, 24770988120, 24694446836, 24617147245, 24539080999, 24460239224, 24380612480, 24300190618, 24218962725, 24136917004,
  24054040619, 23970319507, 23885738093, 23800278944, 23713922243, 23626644149, 23538981690, 23450933161, 23362496831, 23273670960,
  23184515387, 23095057358, 23005202452, 22914948866, 22824290511, 22733229812, 22641764910, 22549893925, 22457614956, 22364921696,
  22271816596, 22178297695, 22084363012, 21990010545, 21895233748, 21800025992, 21704394319, 21608345856, 21511859992, 21414929868,
  21317572031, 21219779590, 21121555084, 21022920203, 20923839171, 20824304843, 20724319712, 20623891205, 20523007117, 20421665019,
  20319862441, 20217596906, 20114865894, 20011671960, 19908012555, 19803879925, 19699271414, 19594189609, 19488631823, 19382605975,
  19276098684, 19169090962, 19061590749, 18953595160, 18845194889, 18736215632, 18626737672, 18516757995, 18406273544, 18295281221,
  18183777886, 18071760353, 17959225392, 17846163826, 17732578238, 17618465257, 17503821462, 17388643383, 17272927496, 17156664036,
  17039855571, 16922498416, 16804588842, 16686123036, 16567090673, 16447494308, 16327329972, 16206593606, 16085281097, 15963388265,
  15840910862, 15717844568, 15594178064, 15469913818, 15345047287, 15219573847, 15093488793, 14966787338, 14839552384, 14711852302,
  14583505749, 14454522331, 14324881764, 14194578541, 14063622443, 13931992376, 13799682540, 13666782045, 13533189691, 13398899292,
  13263904563, 13128199060, 12991776220, 12854629358, 12716768763, 12578170265, 12438826734, 12298730845, 12157893143, 12016287940,
  11873907436, 11730762330, 11586825674, 11442146650, 11296678389, 11150392624, 11003280339, 10855332244, 10706538830, 10556911195,
  10406418415, 10255050195, 10102795980, 9949644876, 9795608179, 9640651859, 9484764044, 9327932529, 9170179038, 9011474402,
  8851753220, 8691056020, 8529356308, 8366616948, 8202863777, 8038036611, 7872170849, 7705192069, 7537121445, 7367930156,
  7197597349, 7026107082, 6853435047, 6679555730, 6504450197, 6328094772, 6150464912, 5971536846, 5791278215, 5609684929,
  5426701600, 5242296338, 5056435519, 4869083337, 4680201520, 4489750203, 4297685738, 4103962597, 3908531328, 3711350359,
  3512347686, 3311461353, 3108624152, 2903762357, 2696795042, 2487633506, 2276178863, 2062325161, 1845940828, 1626884303,
  1404992715, 1180075456, 951908572, 720218254, 484669143, 244833610, 0]

private def c172_out : List Nat :=
[0, 186295116, 371998134, 557109060, 741627900, 925554663, 1108889356, 1291631989, 1473782571, 1655341112,
  1836307623, 2016682116, 2196464603, 2375655097, 2554253612, 2732260161, 2909674760, 3086497424, 3262728168, 3438367010,
  3613413966, 3787869054, 3961732292, 4135003699, 4307683294, 4479771097, 4651267128, 4822171408, 4992483958, 5162204800,
  5331333956, 5499871448, 5667817300, 5835171534, 6001934174, 6168105245, 6333684770, 6498672774, 6663069282, 6826874318,
  6990087908, 7152710077, 7314740850, 7476180253, 7637028311, 7797285050, 7956950495, 8116024671, 8274507604, 8432399319,
  8589699840, 8746409193, 8902527402, 9058054491, 9212990484, 9367335404, 9521089275, 9674252118, 9826823956, 9978804810,
  10130194701, 10280993649, 10431201673, 10580818792, 10729845023, 10878280384, 11026124889, 11173378554, 11320041392, 11466113416,
  11611594637, 11756485065, 11900784709, 12044493576, 12187611671, 12330138999, 12472075562, 12613421361, 12754176395, 12894340660,
  13033914152, 13172896864, 13311288786, 13449089907, 13586300213, 13722919688, 13858948312, 13994386065, 14129232921, 14263488854,
  14397153833, 14530227825, 14662710793, 14794602696, 14925903491, 15056613130, 15186731562, 15316258731, 15445194577, 15573539036,
  15701292039, 15828453513, 15955023379, 16081001552, 16206387943, 16331182457, 16455384992, 16578995440, 16702013686, 16824439608,
  16946273077, 17067513954, 17188162093, 17308217338, 17427679542, 17546548566, 17664824281, 17782506565, 17899595307, 18016090407,
  18131991773, 18247299320, 18362012971, 18476132657, 18589658315, 18702589889, 18814927330, 18926670597, 19037819655, 19148374474,
  19258335033, 19367701315, 19476473310, 19584651013, 19692234425, 19799223554, 19905618412, 20011419017, 20116625391, 20221237562,
  20325255563, 20428679433, 20531509216, 20633744959, 20735386714, 20836434538, 20936888491, 21036748637, 21136015045, 21234687786,
  21332766936, 21430252574, 21527144781, 21623443643, 21719149249, 21814261690, 21908781060, 22002707456, 22096040979, 22188781730,
  22280929814, 22372485337, 22463448410, 22553819144, 22643597651, 22732784046, 22821378444, 22909380963, 22996791721, 23083610839,
  23169838437, 23255474638, 23340519564, 23424973338, 23508836085, 23592107929, 23674788995, 23756879408, 23838379293, 23919288775,
  23999607979, 24079337029, 24158476049, 24237025162, 24314984491, 24392354158, 24469134284, 24545324988, 24620926389, 24695938604,
  24770361749, 24844195937, 24917441281, 24990097890, 25062165873, 25133645335, 25204536383, 25274839127, 25344553672, 25413680122,
  25482218577, 25550169133, 25617531883, 25684306916, 25750494316, 25816094167, 25881106548, 25945531533, 26009369192, 26072619590,
  26135282786, 26197358834, 26258847784, 26319749679, 26380064558, 26439792451, 26498933385, 26557487380, 26615454449, 26672834599,
  26729627830, 26785834136, 26841453506, 26896485919, 26950931349, 27004789759, 27058061106, 27110745337, 27162842393, 27214352203,
  27265274689, 27315609762, 27365357324, 27414517268, 27463089476, 27511073819, 27558470158, 27605278345, 27651498217, 27697129602,
  27742172314, 27786626155, 27830490915, 27873766369, 27916452281, 27958548399, 28000054457, 28040970175, 28081295256, 28121029388,
  28160172244, 28198723478, 28236682728, 28274049613, 28310823734, 28347004672, 28382591988, 28417585224, 28451983900, 28485787514,
  28518995540, 28551607427, 28583622601, 28615040460, 28645860375, 28676081690, 28705703717, 28734725737, 28763147000, 28790966720,
  28818184075, 28844798204, 28870808206, 28896213136, 28921012002, 28945203765, 28968787332, 28991761552, 29014125213, 29035877036,
  29057015667, 29077539669, 29097447513, 29116737563, 29135408053, 29153460351, 29170895807, 29187715752, 29203921500, 29219514705,
  29234497170, 29248870138, 29262634835, 29275792444, 29288344156, 29300291143, 29311634560, 29322375544, 29332515189, 29342054597,
  29350994851, 29359337018, 29367082146, 29374231239, 29380785257, 29386745195, 29392112084, 29396886829, 29401070289, 29404663416,
  29407667114, 29410082299, 29411910007, 29413151059, 29413806230, 29413876306, 29413362111, 29412264393, 29410583882, 29408321288,
  29405477305, 29402052606, 29398047876, 29393463782, 29388300940, 29382559948, 29376241416, 29369345935, 29361874137, 29353826574,
  29345203684, 29336005949, 29326233831, 29315888316, 29304969372, 29293477433, 29281412914, 29268776209, 29255567692, 29241787716,
  29227436614, 29212514699, 29197022227, 29180959469, 29164326675, 29147124072, 29129351867, 29111010245, 29092099333, 29072619272,
  29052570181, 29031952157, 29010765273, 28989009543, 28966684995, 28943791634, 28920329441, 28896298374, 28871698366, 28846529326,
  28820791139, 28794483624, 28767606616, 28740159924, 28712143332, 28683556597, 28654399451, 28624672108, 28594375179, 28563508217,
  28532070833, 28500062523, 28467482754, 28434331052, 28400606825, 28366309448, 28331438820, 28295994252, 28259975021, 28223380374,
  28186209524, 28148461651, 28110135899, 28071231479, 28031747465, 27991682896, 27951036772, 27909808162, 27867995990, 27825599141,
  27782616569, 27739047078, 27694889763, 27650143454, 27604806822, 27558878494, 27512357051, 27465241026, 27417529027, 27369219488,
  27320310793, 27270801275, 27220689212, 27169972959, 27118650682, 27066720489, 27014180427, 26961028682, 26907263281, 26852881880,
  26797882387, 26742262567, 26686019982, 26629152358, 26571657085, 26513531774, 26454773617, 26395379945, 26335347938, 26274674670,
  26213357140, 26151392223, 26088776664, 26025507116, 25961580115, 25896992073, 25831739287, 25765817885, 25699223995, 25631953445,
  25564001902, 25495364863, 25426037642, 25356015359, 25285292930, 25213865047, 25141726168, 25068870496, 24995292025, 24920984367,
  24845940809, 24770154288, 24693617352, 24616322122, 24538260251, 24459422863, 24379800519, 24299383070, 24218159603, 24136118321,
  24053246388, 23969529739, 23884952801, 23799498141, 23713145941, 23625872360, 23538214414, 23450170399, 23361738583, 23272917226,
  23183766167, 23094312652, 23004462259, 22914213186, 22823559344, 22732503159, 22641042771, 22549176299, 22456901844, 22364213097,
  22271112510, 22177598123, 22083667953, 21989319999, 21894547716, 21799344473, 21703717314, 21607673365, 21511192014, 21414266404,
  21316913081, 21219125154, 21120905161, 21022274793, 20923198274, 20823668460, 20723687843, 20623263850, 20522384276, 20421046691,
  20319248627, 20216987606, 20114261108, 20011071687, 19907416795, 19803288678, 19698684680, 19593607389, 19488054116, 19382032782,
  19275530004, 19168526796, 19061031096, 18953040021, 18844644263, 18735669519, 18626196073, 18516220909, 18405740971, 18294753162,
  18183254340, 18071241320, 17958710873, 17845653820, 17732072745, 17617964277, 17503324996, 17388151430, 17272440056, 17156181109,
  17039377157, 16922024515, 16804119454, 16685658162, 16566630312, 16447038460, 16326878638, 16206146785, 16084838789, 15962950470,
  15840477581, 15717415801, 15593753810, 15469494078, 15344632060, 15219163134, 15093082594, 14966385653, 14839155212, 14711459644,
  14583117604, 14454138700, 14324502646, 14194203936, 14063252351, 13931626797, 13799321474, 13666425492, 13532837652, 13398551766,
  13263561551, 13127860562, 12991442236, 12854299887, 12716443806, 12577849821, 12438510803, 12298419427, 12157586239, 12015985550,
  11873609560, 11730468967, 11586536824, 11441862314, 11296398566, 11150117315, 11003009543, 10855065961, 10706277061, 10556653940,
  10406165673, 10254801966, 10102552265, 9949405674, 9795373490, 9640421683, 9484538381, 9327711379, 9169962401, 9011262278,
  8851545609, 8690852922, 8529157724, 8366422878, 8202674221, 8037851568, 7871990319, 7705016053, 7536949942, 7367763167,
  7197434873, 7025949119, 6853281597, 6679406794, 6504305774, 6327954862, 6150329515, 5971405963, 5791151845, 5609563072,
  5426584256, 5242183507, 5056327201, 4868979532, 4680102228, 4489655424, 4297595472, 4103876844, 3908450088, 3711273632,
  3512275473, 3311393653, 3108560966, 2903703684, 2696740883, 2487583861, 2276133731, 2062284542, 1845904723, 1626852711,
  1404965636, 1180052890, 951890519, 720204715, 484660117, 244829097, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 626 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 496 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 104029470 104835900 1000000 tailC_130_1024 496 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 347737195641 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    347737195641 * 806430 ^ 120 ≤ 3 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 3 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 626, (runPrimalTours 626 130 1024 120 (gsInitList180 626)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 626) (b := 130) (epsP := 1024) (s_sub_b := 496) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 104029470) (bp := 104835900) (p := 806430) (q := 1000000)
    (D := 1000000000) (A := 347737195641) (B := 3) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 626 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 457) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 626 170 44000 4 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 456) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 626 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 455) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 626 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 454) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 626 172 44000 4 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 454) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 626 172 44000 18 c171_out = c172_out := by
  have ha0 : runPrimalTours 626 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 626 172 44000 18 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 626 172 44000 t c171_out) (show (18 : Nat) = 14 + 4 from rfl)).trans
      ((runPrimalTours_add 626 172 44000 14 4 c171_out).trans
        ((congrArg (runPrimalTours 626 172 44000 4) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 626 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 626 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 186293237 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 626 W14_D_FIN W14_EPS_172 (runCone 626 w14OuterCone c172_out) = 186293237 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 186293237 D24 (2577451 * 2577451) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 626 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 626 626 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 626 626 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 626, (gsSchedUQ24_180 626 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 626 w14OuterStages = (runPrimalTours 626 172 W14_EPS_172 18 (runPrimalTours 626 171 W14_EPS_172 3 (runPrimalTours 626 170 W14_EPS_172 4 (runPrimalTours 626 169 W14_EPS_172 3 (runPrimalTours 626 130 W14_EPS_PRE 120 (gsInitList180 626)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 626 w14OuterStages = (runPrimalTours 626 172 44000 18 (runPrimalTours 626 171 44000 3 (runPrimalTours 626 170 44000 4 (runPrimalTours 626 169 44000 3 (runPrimalTours 626 130 1024 120 (gsInitList180 626)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 626, (runPrimalTours 626 169 44000 3 (runPrimalTours 626 130 1024 120 (gsInitList180 626))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 626, (runPrimalTours 626 170 44000 4 (runPrimalTours 626 169 44000 3 (runPrimalTours 626 130 1024 120 (gsInitList180 626)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h1 r hr
  have h3 : ∀ r ≤ 626, (runPrimalTours 626 171 44000 3 (runPrimalTours 626 170 44000 4 (runPrimalTours 626 169 44000 3 (runPrimalTours 626 130 1024 120 (gsInitList180 626))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 18 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 626 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 626) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 626) (le_refl 626)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 626) (le_refl 626)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 186293237 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 626 W14_D_FIN W14_EPS_172
            (runCone 626 w14OuterCone (gsSchedUQ24_180 626 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 626 W14_D_FIN W14_EPS_172 (runCone 626 w14OuterCone c172_out) := hmono_n
      _ = 186293237 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((186293237 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2577451 * 2577451 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
