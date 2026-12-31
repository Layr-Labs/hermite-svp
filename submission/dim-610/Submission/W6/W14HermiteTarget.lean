import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 610` Hermite Multiplier (`gamma = 2240396 / 10000 = 224.039600`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 169x5 -> 170x3 -> 171x2 -> 172x19` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `181590307` (`gamma_exact = 224.037371 <= 224.039600`).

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
def W14_GAMMA_NUM : Nat := 2240396
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 169 5 W14_EPS_172
  , .primal 170 3 W14_EPS_172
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
[0, 1538265792, 3071479808, 4599642048, 6122752512, 7640811200, 9153818112, 10661773248, 12164676608, 13662528192,
  15155328000, 16643076032, 18125772288, 19603416768, 21076009472, 22543550400, 24006039552, 25463476928, 26915862528, 28363196352,
  29805478400, 31242708672, 32674887168, 34102013888, 35524088832, 36941112000, 38353083392, 39760003008, 41161870848, 42558686912,
  43950451200, 45337163712, 46718824448, 48095433408, 49466990592, 50833496000, 52194949632, 53551351488, 54902701568, 56248999872,
  57590246400, 58926441152, 60257584128, 61583675328, 62904714752, 64220702400, 65531638272, 66837522368, 68138354688, 69434135232,
  70724864000, 72010540992, 73291166208, 74566739648, 75837261312, 77102731200, 78363149312, 79618515648, 80868830208, 82114092992,
  83354304000, 84589463232, 85819570688, 87044626368, 88264630272, 89479582400, 90689482752, 91894331328, 93094128128, 94288873152,
  95478566400, 96663207872, 97842797568, 99017335488, 100186821632, 101351256000, 102510638592, 103664969408, 104814248448, 105958475712,
  107097651200, 108231774912, 109360846848, 110484867008, 111603835392, 112717752000, 113826616832, 114930429888, 116029191168, 117122900672,
  118211558400, 119295164352, 120373718528, 121447220928, 122515671552, 123579070400, 124637417472, 125690712768, 126738956288, 127782148032,
  128820288000, 129853376192, 130881412608, 131904397248, 132922330112, 133935211200, 134943040512, 135945818048, 136943543808, 137936217792,
  138923840000, 139906410432, 140883929088, 141856395968, 142823811072, 143786174400, 144743485952, 145695745728, 146642953728, 147585109952,
  148522214400, 149454267072, 150381267968, 151303217088, 152220114432, 153131960000, 154038753792, 154940495808, 155837186048, 156728824512,
  157615411200, 158496946112, 159373429248, 160244860608, 161111240192, 161972568000, 162828844032, 163680068288, 164526240768, 165367361472,
  166203430400, 167034447552, 167860412928, 168681326528, 169497188352, 170307998400, 171113756672, 171914463168, 172710117888, 173500720832,
  174286272000, 175066771392, 175842219008, 176612614848, 177377958912, 178138251200, 178893491712, 179643680448, 180388817408, 181128902592,
  181863936000, 182593917632, 183318847488, 184038725568, 184753551872, 185463326400, 186168049152, 186867720128, 187562339328, 188251906752,
  188936422400, 189615886272, 190290298368, 190959658688, 191623967232, 192283224000, 192937428992, 193586582208, 194230683648, 194869733312,
  195503731200, 196132677312, 196756571648, 197375414208, 197989204992, 198597944000, 199201631232, 199800266688, 200393850368, 200982382272,
  201565862400, 202144290752, 202717667328, 203285992128, 203849265152, 204407486400, 204960655872, 205508773568, 206051839488, 206589853632,
  207122816000, 207650726592, 208173585408, 208691392448, 209204147712, 209711851200, 210214502912, 210712102848, 211204651008, 211692147392,
  212174592000, 212651984832, 213124325888, 213591615168, 214053852672, 214511038400, 214963172352, 215410254528, 215852284928, 216289263552,
  216721190400, 217148065472, 217569888768, 217986660288, 218398380032, 218805048000, 219206664192, 219603228608, 219994741248, 220381202112,
  220762611200, 221138968512, 221510274048, 221876527808, 222237729792, 222593880000, 222944978432, 223291025088, 223632019968, 223967963072,
  224298854400, 224624693952, 224945481728, 225261217728, 225571901952, 225877534400, 226178115072, 226473643968, 226764121088, 227049546432,
  227329920000, 227605241792, 227875511808, 228140730048, 228400896512, 228656011200, 228906074112, 229151085248, 229391044608, 229625952192,
  229855808000, 230080612032, 230300364288, 230515064768, 230724713472, 230929310400, 231128855552, 231323348928, 231512790528, 231697180352,
  231876518400, 232050804672, 232220039168, 232384221888, 232543352832, 232697432000, 232846459392, 232990435008, 233129358848, 233263230912,
  233392051200, 233515819712, 233634536448, 233748201408, 233856814592, 233960376000, 234058885632, 234152343488, 234240749568, 234324103872,
  234402406400, 234475657152, 234543856128, 234607003328, 234665098752, 234718142400, 234766134272, 234809074368, 234846962688, 234879799232,
  234907584000, 234930316992, 234947998208, 234960627648, 234968205312, 234970731200, 234968205312, 234960627648, 234947998208, 234930316992,
  234907584000, 234879799232, 234846962688, 234809074368, 234766134272, 234718142400, 234665098752, 234607003328, 234543856128, 234475657152,
  234402406400, 234324103872, 234240749568, 234152343488, 234058885632, 233960376000, 233856814592, 233748201408, 233634536448, 233515819712,
  233392051200, 233263230912, 233129358848, 232990435008, 232846459392, 232697432000, 232543352832, 232384221888, 232220039168, 232050804672,
  231876518400, 231697180352, 231512790528, 231323348928, 231128855552, 230929310400, 230724713472, 230515064768, 230300364288, 230080612032,
  229855808000, 229625952192, 229391044608, 229151085248, 228906074112, 228656011200, 228400896512, 228140730048, 227875511808, 227605241792,
  227329920000, 227049546432, 226764121088, 226473643968, 226178115072, 225877534400, 225571901952, 225261217728, 224945481728, 224624693952,
  224298854400, 223967963072, 223632019968, 223291025088, 222944978432, 222593880000, 222237729792, 221876527808, 221510274048, 221138968512,
  220762611200, 220381202112, 219994741248, 219603228608, 219206664192, 218805048000, 218398380032, 217986660288, 217569888768, 217148065472,
  216721190400, 216289263552, 215852284928, 215410254528, 214963172352, 214511038400, 214053852672, 213591615168, 213124325888, 212651984832,
  212174592000, 211692147392, 211204651008, 210712102848, 210214502912, 209711851200, 209204147712, 208691392448, 208173585408, 207650726592,
  207122816000, 206589853632, 206051839488, 205508773568, 204960655872, 204407486400, 203849265152, 203285992128, 202717667328, 202144290752,
  201565862400, 200982382272, 200393850368, 199800266688, 199201631232, 198597944000, 197989204992, 197375414208, 196756571648, 196132677312,
  195503731200, 194869733312, 194230683648, 193586582208, 192937428992, 192283224000, 191623967232, 190959658688, 190290298368, 189615886272,
  188936422400, 188251906752, 187562339328, 186867720128, 186168049152, 185463326400, 184753551872, 184038725568, 183318847488, 182593917632,
  181863936000, 181128902592, 180388817408, 179643680448, 178893491712, 178138251200, 177377958912, 176612614848, 175842219008, 175066771392,
  174286272000, 173500720832, 172710117888, 171914463168, 171113756672, 170307998400, 169497188352, 168681326528, 167860412928, 167034447552,
  166203430400, 165367361472, 164526240768, 163680068288, 162828844032, 161972568000, 161111240192, 160244860608, 159373429248, 158496946112,
  157615411200, 156728824512, 155837186048, 154940495808, 154038753792, 153131960000, 152220114432, 151303217088, 150381267968, 149454267072,
  148522214400, 147585109952, 146642953728, 145695745728, 144743485952, 143786174400, 142823811072, 141856395968, 140883929088, 139906410432,
  138923840000, 137936217792, 136943543808, 135945818048, 134943040512, 133935211200, 132922330112, 131904397248, 130881412608, 129853376192,
  128820288000, 127782148032, 126738956288, 125690712768, 124637417472, 123579070400, 122515671552, 121447220928, 120373718528, 119295164352,
  118211558400, 117122900672, 116029191168, 114930429888, 113826616832, 112717752000, 111603835392, 110484867008, 109360846848, 108231774912,
  107097651200, 105958475712, 104814248448, 103664969408, 102510638592, 101351256000, 100186821632, 99017335488, 97842797568, 96663207872,
  95478566400, 94288873152, 93094128128, 91894331328, 90689482752, 89479582400, 88264630272, 87044626368, 85819570688, 84589463232,
  83354304000, 82114092992, 80868830208, 79618515648, 78363149312, 77102731200, 75837261312, 74566739648, 73291166208, 72010540992,
  70724864000, 69434135232, 68138354688, 66837522368, 65531638272, 64220702400, 62904714752, 61583675328, 60257584128, 58926441152,
  57590246400, 56248999872, 54902701568, 53551351488, 52194949632, 50833496000, 49466990592, 48095433408, 46718824448, 45337163712,
  43950451200, 42558686912, 41161870848, 39760003008, 38353083392, 36941112000, 35524088832, 34102013888, 32674887168, 31242708672,
  29805478400, 28363196352, 26915862528, 25463476928, 24006039552, 22543550400, 21076009472, 19603416768, 18125772288, 16643076032,
  15155328000, 13662528192, 12164676608, 10661773248, 9153818112, 7640811200, 6122752512, 4599642048, 3071479808, 1538265792,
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
[0, 220025398, 439331264, 657917595, 875784387, 1092931638, 1309359344, 1525067502, 1740056109, 1954325162,
  2167874658, 2380704594, 2592814968, 2804205777, 3014877019, 3224828691, 3434060792, 3642573319, 3850366271, 4057439646,
  4263793442, 4469427658, 4674342294, 4878537348, 5082012820, 5284768710, 5486805017, 5688121742, 5888718885, 6088596447,
  6287754428, 6486192830, 6683911654, 6880910902, 7077190576, 7272750679, 7467591212, 7661712179, 7855113583, 8047795427,
  8239757714, 8431000449, 8621523636, 8811327279, 9000411384, 9188775955, 9376420997, 9563346517, 9749552519, 9935039010,
  10119805997, 10303853485, 10487181482, 10669789994, 10851679028, 11032848592, 11213298693, 11393029339, 11572040537, 11750332296,
  11927904623, 12104757526, 12280891013, 12456305092, 12630999772, 12804975060, 12978230965, 13150767494, 13322584656, 13493682458,
  13664060907, 13833720011, 14002659778, 14170880214, 14338381325, 14505163118, 14671225599, 14836568773, 15001192645, 15165097219,
  15328282499, 15490748488, 15652495189, 15813522603, 15973830732, 16133419575, 16292289131, 16450439398, 16607870373, 16764582051,
  16920574427, 17075847493, 17230401241, 17384235661, 17537350740, 17689746465, 17841422821, 17992379791, 18142617358, 18292135503,
  18440934207, 18589013450, 18736373210, 18883013466, 19028934197, 19174135380, 19318616992, 19462379012, 19605421416, 19747744183,
  19889347290, 20030230715, 20170394437, 20309838435, 20448562688, 20586567176, 20723851879, 20860416780, 20996261860, 21131387102,
  21265792491, 21399478011, 21532443648, 21664689390, 21796215224, 21927021140, 22057107128, 22186473180, 22315119289, 22443045449,
  22570251656, 22696737907, 22822504200, 22947550535, 23071876913, 23195483336, 23318369808, 23440536335, 23561982925, 23682709585,
  23802716326, 23922003160, 24040570100, 24158417161, 24275544358, 24391951710, 24507639235, 24622606954, 24736854889, 24850383063,
  24963191500, 25075280227, 25186649270, 25297298658, 25407228421, 25516438588, 25624929192, 25732700265, 25839751840, 25946083952,
  26051696637, 26156589930, 26260763868, 26364218489, 26466953831, 26568969932, 26670266832, 26770844569, 26870703184, 26969842716,
  27068263205, 27165964692, 27262947216, 27359210816, 27454755532, 27549581403, 27643688467, 27737076762, 27829746325, 27921697193,
  28012929400, 28103442981, 28193237969, 28282314395, 28370672289, 28458311679, 28545232592, 28631435053, 28716919084, 28801684705,
  28885731934, 28969060785, 29051671271, 29133563402, 29214737183, 29295192617, 29374929702, 29453948434, 29532248804, 29609830799,
  29686694400, 29762839585, 29838266327, 29912974592, 29986964342, 30060235531, 30132788109, 30204622018, 30275737193, 30346133562,
  30415811044, 30484769552, 30553008988, 30620529247, 30687330212, 30753411757, 30818773745, 30883416027, 30947338441, 31010540813,
  31073022954, 31134784661, 31195825713, 31256145871, 31315744915, 31374622644, 31432778873, 31490213433, 31546926172, 31602916953,
  31658185660, 31712732188, 31766556446, 31819658358, 31872037862, 31923694909, 31974629464, 32024841505, 32074331022, 32123098016,
  32171142502, 32218464505, 32265064060, 32310941214, 32356096024, 32400528557, 32444238888, 32487227102, 32529493293, 32571037564,
  32611860024, 32651960790, 32691339987, 32729997747, 32767934208, 32805149515, 32841643819, 32877417275, 32912470044, 32946802292,
  32980414189, 33013305910, 33045477632, 33076929537, 33107661814, 33137674666, 33166968295, 33195542907, 33223398707, 33250535901,
  33276954695, 33302655295, 33327637907, 33351902740, 33375450002, 33398279899, 33420392634, 33441788408, 33462467419, 33482429862,
  33501675927, 33520205803, 33538019672, 33555117712, 33571500097, 33587166995, 33602118568, 33616354972, 33629876357, 33642682869,
  33654774648, 33666151824, 33676814520, 33686762849, 33695996915, 33704516814, 33712322630, 33719414438, 33725792301, 33731456270,
  33736406385, 33740642674, 33744165151, 33746973817, 33749068660, 33750449655, 33751116758, 33751069912, 33750309042, 33748834057,
  33746644849, 33743741289, 33740123233, 33735790514, 33730742946, 33724980322, 33718502413, 33711308968, 33703399711, 33694774342,
  33685432535, 33675373938, 33664598171, 33653104827, 33640893467, 33627963624, 33614314797, 33599946452, 33584858020, 33569048895,
  33552518433, 33535265948, 33517290714, 33498591959, 33479168867, 33459020572, 33438146157, 33416544651, 33394215026, 33371156192,
  33347366996, 33322846216, 33297592555, 33271604639, 33244881008, 33217420112, 33189220299, 33160279808, 33130596758, 33100169132,
  33068994760, 33037071298, 33004396192, 32970971564, 32936799582, 32901882294, 32866221587, 32829819393, 32792677608, 32754798811,
  32716184220, 32676835662, 32636754926, 32595943764, 32554403891, 32512136984, 32469144684, 32425428593, 32380990231, 32335831125,
  32289952766, 32243356606, 32196044060, 32148016505, 32099275232, 32049821542, 31999656697, 31948781921, 31897198400, 31844907231,
  31791909522, 31738206343, 31683798723, 31628687652, 31572874081, 31516358920, 31459143040, 31401227217, 31342612241, 31283298861,
  31223287784, 31162579676, 31101175161, 31039075496, 30976282453, 30912796398, 30848617766, 30783746834, 30718183833, 30651929069,
  30584982683, 30517344770, 30449016111, 30379996701, 30310286488, 30239885372, 30168793205, 30097009789, 30024534876, 29951368300,
  29877509710, 29802958702, 29727714820, 29651777693, 29575146754, 29497821381, 29419801040, 29341084992, 29261672884, 29181564005,
  29100757431, 29019252176, 28937047191, 28854141362, 28770533669, 28686222861, 28601207619, 28515486552, 28429058196, 28341921187,
  28254073907, 28165514662, 28076241675, 27986253351, 27895547884, 27804122977, 27711976664, 27619106790, 27525510931, 27431186880,
  27336131985, 27240343888, 27143819674, 27046556616, 26948551786, 26849802117, 26750304444, 26650055441, 26549051610, 26447289334,
  26344764844, 26241474210, 26137413351, 26032577967, 25926963762, 25820566046, 25713379921, 25605400268, 25496621733, 25387038710,
  25276645328, 25165435428, 25053402549, 24940539899, 24826840420, 24712296555, 24596900331, 24480643320, 24363516593, 24245510669,
  24126615460, 24006820197, 23886113383, 23764482600, 23641914442, 23518394358, 23393906451, 23268433236, 23141955270, 23014450710,
  22885894646, 22756257380, 22626144466, 22495563826, 22364502081, 22232940246, 22100886264, 21968337253, 21835383909, 21701851931,
  21567821605, 21433289920, 21298253822, 21162710217, 21026655966, 20890087888, 20753002756, 20615391396, 20477256394, 20338594383,
  20199401945, 20059675614, 19919411869, 19778600949, 19637245426, 19495341618, 19352885800, 19209874164, 19066296388, 18922155031,
  18777446129, 18632165626, 18486309414, 18339873318, 18192853095, 18045244428, 17897036003, 17748230293, 17598822761, 17448808787,
  17298183671, 17146942632, 16995168576, 16842929881, 16690045208, 16536524170, 16382346488, 16227506662, 16072014479, 15915848851,
  15759003984, 15601568996, 15443442693, 15284618895, 15125091326, 14964853549, 14803899008, 14642221025, 14479829898, 14316701465,
  14152828604, 13988203999, 13822838204, 13656705540, 13489798217, 13322126942, 13153664778, 12984460918, 12814468503, 12643659278,
  12472024237, 12299554102, 12126239377, 11952091172, 11777078575, 11601191306, 11424418823, 11246750247, 11068196889, 10888724734,
  10708321927, 10526976279, 10344709532, 10161492536, 9977259908, 9792052196, 9605842928, 9418594988, 9230334237, 9041000514,
  8850629243, 8659146028, 8466572071, 8272878580, 8078044732, 7882054618, 7684883964, 7486507293, 7286905707, 7086055572,
  6883932389, 6680512432, 6475763392, 6269681231, 6062210619, 5853319728, 5642974998, 5431140696, 5217778627, 5002849012,
  4786308295, 4568111051, 4348207941, 4126557519, 3903087921, 3677737348, 3450438773, 3221118673, 2989696359, 2756083405,
  2520181251, 2281884335, 2041061563, 1797571971, 1551253455, 1301916431, 1049338377, 793247633, 533312420, 269112273,
  0]

private def eVec130 : List Nat :=
[0, 7156966, 14296954, 21419806, 28525364, 35613472, 42683975, 49736717, 56771545, 63788305,
  70786846, 77767016, 84728664, 91671642, 98595799, 105500989, 112387064, 119253879, 126101288, 132929146,
  139737311, 146525640, 153293991, 160042224, 166770198, 173477775, 180164817, 186831186, 193476746, 200101362,
  206704900, 213287225, 219848206, 226387710, 232905607, 239401767, 245876060, 252328360, 258758538, 265166469,
  271552027, 277915088, 284255528, 290573225, 296868057, 303139904, 309388646, 315614163, 321816338, 327995055,
  334150196, 340281647, 346389294, 352473023, 358532723, 364568281, 370579587, 376566531, 382529006, 388466903,
  394380115, 400268537, 406132064, 411970592, 417784017, 423572238, 429335154, 435072664, 440784669, 446471071,
  452131771, 457766675, 463375685, 468958707, 474515648, 480046415, 485550916, 491029060, 496480756, 501905916,
  507304452, 512676276, 518021301, 523339443, 528630617, 533894740, 539131727, 544341499, 549523974, 554679071,
  559806713, 564906820, 569979316, 575024125, 580041170, 585030378, 589991674, 594924987, 599830244, 604707374,
  609556309, 614376978, 619169314, 623933250, 628668719, 633375657, 638053999, 642703682, 647324644, 651916823,
  656480159, 661014593, 665520066, 669996521, 674443901, 678862150, 683251215, 687611041, 691941576, 696242768,
  700514567, 704756922, 708969786, 713153110, 717306847, 721430952, 725525380, 729590086, 733625029, 737630166,
  741605455, 745550858, 749466334, 753351847, 757207358, 761032832, 764828233, 768593527, 772328681, 776033662,
  779708439, 783352981, 786967259, 790551245, 794104910, 797628228, 801121173, 804583721, 808015847, 811417528,
  814788743, 818129469, 821439688, 824719379, 827968523, 831187105, 834375106, 837532511, 840659305, 843755475,
  846821006, 849855888, 852860108, 855833657, 858776523, 861688700, 864570179, 867420952, 870241014, 873030360,
  875788984, 878516884, 881214057, 883880499, 886516211, 889121192, 891695443, 894238964, 896751758, 899233827,
  901685176, 904105809, 906495731, 908854948, 911183467, 913481295, 915748441, 917984914, 920190724, 922365881,
  924510397, 926624284, 928707554, 930760222, 932782301, 934773806, 936734754, 938665160, 940565042, 942434417,
  944273304, 946081723, 947859693, 949607234, 951324369, 953011118, 954667505, 956293552, 957889283, 959454724,
  960989899, 962494833, 963969554, 965414088, 966828464, 968212708, 969566851, 970890921, 972184949, 973448965,
  974683002, 975887089, 977061260, 978205549, 979319988, 980404614, 981459464, 982484574, 983479985, 984445737,
  985381870, 986288428, 987165454, 988012993, 988831090, 989619792, 990379148, 991109205, 991810014, 992481626,
  993124091, 993737464, 994321797, 994877144, 995403562, 995901106, 996369833, 996809802, 997221071, 997603699,
  997957747, 998283275, 998580346, 998849022, 999089367, 999301444, 999485317, 999641054, 999768718, 999868377,
  999940098, 999983950, 1000000000, 999988318, 999948973, 999882036, 999787577, 999665668, 999516381, 999339788,
  999135962, 998904976, 998646905, 998361822, 998049803, 997710923, 997345257, 996952881, 996533873, 996088308,
  995616265, 995117822, 994593055, 994042044, 993464867, 992861604, 992232334, 991577136, 990896092, 990189281,
  989456784, 988698682, 987915056, 987105988, 986271559, 985411852, 984526949, 983616932, 982681884, 981721888,
  980737027, 979727384, 978693043, 977634088, 976550603, 975442671, 974310376, 973153804, 971973038, 970768164,
  969539265, 968286427, 967009735, 965709274, 964385129, 963037386, 961666129, 960271444, 958853418, 957412135,
  955947681, 954460142, 952949603, 951416152, 949859872, 948280851, 946679174, 945054928, 943408198, 941739070,
  940047630, 938333964, 936598159, 934840300, 933060473, 931258764, 929435260, 927590045, 925723207, 923834830,
  921925001, 919993806, 918041329, 916067657, 914072875, 912057070, 910020325, 907962728, 905884362, 903785314,
  901665668, 899525509, 897364924, 895184067, 892983097, 890762166, 888521430, 886261040, 883981147, 881681901,
  879363452, 877025947, 874669532, 872294353, 869900555, 867488280, 865057671, 862608869, 860142014, 857657244,
  855154697, 852634511, 850096820, 847541760, 844969464, 842380064, 839773693, 837150480, 834510556, 831854049,
  829181086, 826491794, 823786299, 821064725, 818327196, 815573834, 812804762, 810020101, 807219969, 804404487,
  801573772, 798727942, 795867112, 792991399, 790100916, 787195778, 784276096, 781341983, 778393550, 775430907,
  772454164, 769463428, 766458808, 763440410, 760408340, 757362703, 754303604, 751231147, 748145433, 745046566,
  741934645, 738809773, 735672047, 732521568, 729358433, 726182739, 722994584, 719794063, 716581270, 713356302,
  710119250, 706870209, 703609270, 700336525, 697052065, 693755980, 690448358, 687129290, 683798863, 680457164,
  677104281, 673740298, 670365303, 666979378, 663582609, 660175078, 656756869, 653328064, 649888744, 646438990,
  642978882, 639508500, 636027924, 632537230, 629036498, 625525805, 622005226, 618474839, 614934718, 611384939,
  607825575, 604256701, 600678390, 597090713, 593493744, 589887554, 586272214, 582647793, 579014363, 575371991,
  571720748, 568060701, 564391918, 560714466, 557028412, 553333822, 549630761, 545919296, 542199490, 538471407,
  534735112, 530990668, 527238136, 523477580, 519709061, 515932641, 512148379, 508356337, 504556575, 500749151,
  496934124, 493111554, 489288984, 485466414, 481643844, 477821274, 473998704, 470176134, 466353564, 462530994,
  458708424, 454885854, 451063284, 447240714, 443418144, 439595574, 435773004, 431950434, 428127864, 424305294,
  420482724, 416660154, 412837584, 409015014, 405192444, 401369874, 397547304, 393724734, 389902164, 386079594,
  382257024, 378434454, 374611884, 370789314, 366966744, 363144174, 359321604, 355499034, 351676464, 347853894,
  344031324, 340208754, 336386184, 332563614, 328741044, 324918474, 321095904, 317273334, 313450764, 309628194,
  305805624, 301983054, 298160484, 294337914, 290515344, 286692774, 282870204, 279047634, 275225064, 271402494,
  267579924, 263757354, 259934784, 256112214, 252289644, 248467074, 244644504, 240821934, 236999364, 233176794,
  229354224, 225531654, 221709084, 217886514, 214063944, 210241374, 206418804, 202596234, 198773664, 194951094,
  191128524, 187305954, 183483384, 179660814, 175838244, 172015674, 168193104, 164370534, 160547964, 156725394,
  152902824, 149080254, 145257684, 141435114, 137612544, 133789974, 129967404, 126144834, 122322264, 118499694,
  114677124, 110854554, 107031984, 103209414, 99386844, 95564274, 91741704, 87919133, 84096562, 80273991,
  76451420, 72628849, 68806278, 64983707, 61161136, 57338565, 53515994, 49693423, 45870852, 42048281,
  38225710, 34403139, 30580568, 26757997, 22935426, 19112855, 15290284, 11467713, 7645142, 3822571,
  0]

private def u130 : List Nat :=
[0, 220025399, 439331265, 657917597, 875784389, 1092931640, 1309359347, 1525067505, 1740056112, 1954325166,
  2167874662, 2380704598, 2592814973, 2804205782, 3014877024, 3224828697, 3434060798, 3642573325, 3850366278, 4057439653,
  4263793449, 4469427666, 4674342302, 4878537356, 5082012829, 5284768719, 5486805026, 5688121751, 5888718895, 6088596457,
  6287754438, 6486192841, 6683911665, 6880910913, 7077190588, 7272750691, 7467591224, 7661712192, 7855113596, 8047795440,
  8239757728, 8431000463, 8621523650, 8811327293, 9000411399, 9188775970, 9376421012, 9563346533, 9749552535, 9935039026,
  10119806014, 10303853502, 10487181499, 10669790011, 10851679046, 11032848610, 11213298711, 11393029358, 11572040556, 11750332315,
  11927904642, 12104757546, 12280891033, 12456305112, 12630999793, 12804975081, 12978230986, 13150767515, 13322584678, 13493682480,
  13664060929, 13833720033, 14002659801, 14170880237, 14338381348, 14505163142, 14671225623, 14836568797, 15001192669, 15165097244,
  15328282524, 15490748513, 15652495214, 15813522629, 15973830758, 16133419601, 16292289157, 16450439425, 16607870400, 16764582078,
  16920574454, 17075847521, 17230401269, 17384235689, 17537350768, 17689746494, 17841422850, 17992379820, 18142617387, 18292135533,
  18440934237, 18589013480, 18736373240, 18883013496, 19028934228, 19174135411, 19318617023, 19462379043, 19605421448, 19747744215,
  19889347322, 20030230747, 20170394469, 20309838468, 20448562721, 20586567209, 20723851912, 20860416814, 20996261894, 21131387136,
  21265792525, 21399478045, 21532443683, 21664689425, 21796215259, 21927021175, 22057107163, 22186473216, 22315119325, 22443045485,
  22570251692, 22696737943, 22822504236, 22947550572, 23071876950, 23195483373, 23318369845, 23440536372, 23561982963, 23682709623,
  23802716364, 23922003198, 24040570138, 24158417199, 24275544397, 24391951749, 24507639274, 24622606993, 24736854928, 24850383102,
  24963191540, 25075280267, 25186649310, 25297298698, 25407228461, 25516438628, 25624929233, 25732700306, 25839751881, 25946083993,
  26051696678, 26156589971, 26260763909, 26364218531, 26466953873, 26568969974, 26670266874, 26770844611, 26870703226, 26969842758,
  27068263248, 27165964735, 27262947259, 27359210859, 27454755575, 27549581446, 27643688510, 27737076805, 27829746369, 27921697237,
  28012929444, 28103443025, 28193238013, 28282314439, 28370672333, 28458311723, 28545232636, 28631435098, 28716919129, 28801684750,
  28885731979, 28969060830, 29051671316, 29133563447, 29214737228, 29295192662, 29374929747, 29453948480, 29532248850, 29609830845,
  29686694446, 29762839631, 29838266373, 29912974638, 29986964388, 30060235577, 30132788155, 30204622064, 30275737239, 30346133609,
  30415811091, 30484769599, 30553009035, 30620529294, 30687330259, 30753411804, 30818773792, 30883416074, 30947338488, 31010540860,
  31073023001, 31134784708, 31195825760, 31256145918, 31315744963, 31374622692, 31432778921, 31490213481, 31546926220, 31602917001,
  31658185708, 31712732236, 31766556494, 31819658406, 31872037910, 31923694957, 31974629512, 32024841553, 32074331070, 32123098064,
  32171142550, 32218464553, 32265064108, 32310941262, 32356096072, 32400528605, 32444238936, 32487227150, 32529493341, 32571037612,
  32611860072, 32651960838, 32691340035, 32729997795, 32767934256, 32805149563, 32841643867, 32877417323, 32912470092, 32946802340,
  32980414237, 33013305958, 33045477680, 33076929585, 33107661862, 33137674714, 33166968343, 33195542955, 33223398755, 33250535949,
  33276954743, 33302655343, 33327637955, 33351902788, 33375450050, 33398279947, 33420392682, 33441788456, 33462467467, 33482429910,
  33501675975, 33520205851, 33538019720, 33555117760, 33571500145, 33587167043, 33602118616, 33616355020, 33629876405, 33642682917,
  33654774696, 33666151872, 33676814568, 33686762897, 33695996963, 33704516862, 33712322678, 33719414486, 33725792349, 33731456318,
  33736406433, 33740642722, 33744165198, 33746973864, 33749068707, 33750449702, 33751116805, 33751069959, 33750309089, 33748834104,
  33746644896, 33743741336, 33740123280, 33735790561, 33730742993, 33724980369, 33718502460, 33711309015, 33703399758, 33694774388,
  33685432581, 33675373984, 33664598217, 33653104873, 33640893513, 33627963670, 33614314843, 33599946498, 33584858066, 33569048941,
  33552518479, 33535265994, 33517290759, 33498592004, 33479168912, 33459020617, 33438146202, 33416544696, 33394215071, 33371156237,
  33347367041, 33322846261, 33297592600, 33271604683, 33244881052, 33217420156, 33189220343, 33160279852, 33130596802, 33100169176,
  33068994804, 33037071342, 33004396236, 32970971607, 32936799625, 32901882337, 32866221630, 32829819436, 32792677651, 32754798854,
  32716184263, 32676835705, 32636754968, 32595943806, 32554403933, 32512137026, 32469144726, 32425428635, 32380990273, 32335831167,
  32289952808, 32243356647, 32196044101, 32148016546, 32099275273, 32049821583, 31999656738, 31948781962, 31897198441, 31844907271,
  31791909562, 31738206383, 31683798763, 31628687692, 31572874121, 31516358960, 31459143080, 31401227256, 31342612280, 31283298900,
  31223287823, 31162579715, 31101175200, 31039075535, 30976282491, 30912796436, 30848617804, 30783746872, 30718183871, 30651929107,
  30584982721, 30517344807, 30449016148, 30379996738, 30310286525, 30239885409, 30168793242, 30097009826, 30024534912, 29951368336,
  29877509746, 29802958738, 29727714856, 29651777729, 29575146790, 29497821416, 29419801075, 29341085027, 29261672919, 29181564040,
  29100757466, 29019252210, 28937047225, 28854141396, 28770533703, 28686222895, 28601207653, 28515486585, 28429058229, 28341921220,
  28254073940, 28165514695, 28076241708, 27986253384, 27895547916, 27804123009, 27711976696, 27619106822, 27525510963, 27431186912,
  27336132016, 27240343919, 27143819705, 27046556647, 26948551817, 26849802148, 26750304474, 26650055471, 26549051640, 26447289364,
  26344764874, 26241474240, 26137413380, 26032577996, 25926963791, 25820566075, 25713379950, 25605400296, 25496621761, 25387038738,
  25276645356, 25165435456, 25053402577, 24940539926, 24826840447, 24712296582, 24596900358, 24480643347, 24363516620, 24245510695,
  24126615486, 24006820223, 23886113409, 23764482626, 23641914467, 23518394383, 23393906476, 23268433261, 23141955295, 23014450735,
  22885894670, 22756257404, 22626144490, 22495563850, 22364502105, 22232940269, 22100886287, 21968337276, 21835383932, 21701851954,
  21567821628, 21433289942, 21298253844, 21162710239, 21026655988, 20890087910, 20753002777, 20615391417, 20477256415, 20338594404,
  20199401966, 20059675634, 19919411889, 19778600969, 19637245446, 19495341638, 19352885820, 19209874183, 19066296407, 18922155050,
  18777446148, 18632165645, 18486309432, 18339873336, 18192853113, 18045244446, 17897036021, 17748230311, 17598822778, 17448808804,
  17298183688, 17146942649, 16995168593, 16842929897, 16690045224, 16536524186, 16382346504, 16227506678, 16072014495, 15915848866,
  15759003999, 15601569011, 15443442708, 15284618910, 15125091340, 14964853563, 14803899022, 14642221039, 14479829912, 14316701479,
  14152828617, 13988204012, 13822838217, 13656705553, 13489798230, 13322126954, 13153664790, 12984460930, 12814468515, 12643659290,
  12472024249, 12299554113, 12126239388, 11952091183, 11777078586, 11601191317, 11424418833, 11246750257, 11068196899, 10888724744,
  10708321937, 10526976288, 10344709541, 10161492545, 9977259917, 9792052205, 9605842937, 9418594996, 9230334245, 9041000522,
  8850629251, 8659146036, 8466572078, 8272878587, 8078044739, 7882054625, 7684883971, 7486507300, 7286905713, 7086055578,
  6883932395, 6680512438, 6475763398, 6269681236, 6062210624, 5853319733, 5642975003, 5431140701, 5217778632, 5002849016,
  4786308299, 4568111055, 4348207945, 4126557523, 3903087924, 3677737351, 3450438776, 3221118676, 2989696362, 2756083408,
  2520181253, 2281884337, 2041061565, 1797571973, 1551253457, 1301916432, 1049338378, 793247634, 533312421, 269112274,
  0]

private def c169_out : List Nat :=
[0, 190948591, 381275756, 570981369, 760065307, 948527447, 1136367670, 1323585857, 1510181891, 1696155658,
  1881507044, 2066235937, 2250342228, 2433825808, 2616686571, 2798924412, 2980539228, 3161530917, 3341899378, 3521644513,
  3700766226, 3879264421, 4057139004, 4234389883, 4411016968, 4587020169, 4762399398, 4937154569, 5111285597, 5284792398,
  5457674890, 5629932992, 5801566625, 5972575710, 6142960170, 6312719929, 6481854912, 6650365045, 6818250255, 6985510471,
  7152145622, 7318155638, 7483540451, 7648299992, 7812434194, 7975942991, 8138826317, 8301084107, 8462716297, 8623722822,
  8784103620, 8943858627, 9102987782, 9261491022, 9419368285, 9576619510, 9733244636, 9889243601, 10044616344, 10199362804,
  10353482920, 10506976631, 10659843875, 10812084590, 10963698714, 11114686184, 11265046938, 11414780911, 11563888040, 11712368259,
  11860221502, 12007447702, 12154046791, 12300018701, 12445363361, 12590080699, 12734170643, 12877633118, 13020468048, 13162675356,
  13304254961, 13445206782, 13585530735, 13725226735, 13864294692, 14002734516, 14140546113, 14277729387, 14414284238, 14550210564,
  14685508259, 14820177213, 14954217313, 15087628442, 15220410478, 15352563296, 15484086766, 15614980752, 15745245113, 15874879704,
  16003884372, 16132258959, 16260003300, 16387117223, 16513600549, 16639453089, 16764674647, 16889265036, 17013224082, 17136551626,
  17259247518, 17381311618, 17502743796, 17623543931, 17743711911, 17863247635, 17982151009, 18100421950, 18218060381, 18335066236,
  18451439456, 18567179990, 18682287796, 18796762839, 18910605092, 19023814535, 19136391156, 19248334950, 19359645918, 19470324068,
  19580369417, 19689781987, 19798561808, 19906708915, 20014223350, 20121105160, 20227354398, 20332971122, 20437955397, 20542307291,
  20646026879, 20749114239, 20851569456, 20953392619, 21054583820, 21155143157, 21255070732, 21354366651, 21453031025, 21551063967,
  21648465594, 21745236027, 21841375393, 21936883819, 22031761436, 22126008377, 22219624779, 22312610781, 22404966524, 22496692152,
  22587787811, 22678253649, 22768089817, 22857296466, 22945873750, 23033821824, 23121140844, 23207830967, 23293892352, 23379325159,
  23464129548, 23548305679, 23631853714, 23714773814, 23797066141, 23878730856, 23959768121, 24040178097, 24119960946, 24199116827,
  24277645900, 24355548324, 24432824256, 24509473852, 24585497268, 24660894656, 24735666172, 24809811975, 24883332221, 24956227064,
  25028496654, 25100141140, 25171160667, 25241555376, 25311325406, 25380470895, 25448991976, 25516888778, 25584161428, 25650810045,
  25716834746, 25782235642, 25847012840, 25911166441, 25974696541, 26037603231, 26099886595, 26161546713, 26222583658, 26282997496,
  26342788288, 26401956090, 26460500950, 26518422910, 26575722004, 26632398258, 26688451690, 26743882311, 26798690122, 26852875116,
  26906437277, 26959376579, 27011692988, 27063386459, 27114456938, 27164904359, 27214728647, 27263929717, 27312507470, 27360461797,
  27407792576, 27454499672, 27500582938, 27546042214, 27590877326, 27635088086, 27678674291, 27721635724, 27763972151, 27805683323,
  27846768975, 27887228824, 27927062569, 27966269892, 28004850455, 28042803900, 28080129850, 28116827907, 28152897651, 28188338639,
  28223150405, 28257332458, 28290884280, 28323805328, 28356095030, 28387752786, 28418777964, 28449169900, 28478927898, 28508051225,
  28536539112, 28564390749, 28591605284, 28618181822, 28644119419, 28669417082, 28694073763, 28718088354, 28741459685, 28764186516,
  28786267530, 28807701325, 28828486403, 28848621156, 28868103844, 28886936019, 28905119581, 28922656577, 28939548485, 28955796762,
  28971402823, 28986368086, 29000693952, 29014381801, 29027432994, 29039848847, 29051630683, 29062779804, 29073297494, 29083185018,
  29092443593, 29101074391, 29109078618, 29116457515, 29123212195, 29129343722, 29134853253, 29139741896, 29144010769, 29147661111,
  29150693942, 29153110234, 29154910967, 29156097160, 29156669754, 29156629669, 29155977806, 29154715045, 29152842247, 29150360283,
  29147270002, 29143572205, 29139267670, 29134357186, 29128841523, 29122721492, 29115997820, 29108671118, 29100742040, 29092211220,
  29083079823, 29073347977, 29063016284, 29052085325, 29040555659, 29028427823, 29015702333, 29002379683, 28988460345, 28973944734,
  28958833277, 28943126379, 28926824422, 28909927766, 28892436748, 28874351644, 28855672745, 28836400318, 28816534606, 28796075828,
  28775024141, 28753379717, 28731142701, 28708313216, 28684891358, 28660877198, 28636270782, 28611072130, 28585281195, 28558897945,
  28531922320, 28504354235, 28476193576, 28447440202, 28418094464, 28388157114, 28357627828, 28326506340, 28294792266, 28262485191,
  28229584760, 28196090497, 28162001894, 28127318972, 28092041154, 28056167829, 28019698354, 27982632050, 27944968204, 27906706068,
  27867844959, 27828384055, 27788322496, 27747659385, 27706393892, 27664525040, 27622051811, 27578973257, 27535288276, 27490996064,
  27446095544, 27400585479, 27354464584, 27307731528, 27260384931, 27212423488, 27163845717, 27114650086, 27064835007, 27014398839,
  26963340017, 26911656784, 26859347323, 26806409755, 26752842341, 26698643180, 26643809995, 26588340763, 26532233315, 26475485276,
  26418094437, 26360058247, 26301374379, 26242040080, 26182052737, 26121409584, 26060107746, 25998144273, 25935516086, 25872219975,
  25808252637, 25743610648, 25678290458, 25612288399, 25545600632, 25478223318, 25410152312, 25341383304, 25271911812, 25201733168,
  25130842505, 25059234749, 24986904599, 24913846514, 24840054694, 24765523127, 24690245412, 24614214817, 24537424254, 24459866240,
  24381532857, 24302415710, 24222505868, 24141793825, 24060269355, 23977921452, 23894738214, 23810706680, 23725812641, 23640040352,
  23553372176, 23465788051, 23377263823, 23288350054, 23199106583, 23109560655, 23019617850, 22929276365, 22838530111, 22747381514,
  22655828714, 22563869830, 22471502962, 22378721803, 22285528804, 22191922005, 22097899423, 22003459057, 21908594362, 21813298707,
  21717579136, 21621442775, 21524869012, 21427850989, 21330405254, 21232524914, 21134212509, 21035489729, 20936320798, 20836698572,
  20736625542, 20636109137, 20535137151, 20433707154, 20331816677, 20229463243, 20126644333, 20023362500, 19919615196, 19815394667,
  19710698257, 19605528554, 19499882869, 19393769123, 19287173933, 19180078313, 19072490201, 18964406714, 18855918544, 18746851388,
  18637285529, 18527217953, 18416645603, 18305565382, 18193974148, 18081868716, 17969245856, 17856096391, 17742422904, 17628222024,
  17513490330, 17398224352, 17282420566, 17166069207, 17049172843, 16931727789, 16813730316, 16695176612, 16576056350, 16456372086,
  16336119851, 16215295586, 16093895178, 15971914447, 15849349146, 15726194954, 15602440551, 15478088406, 15353133976, 15227572637,
  15101399684, 14974610331, 14847287478, 14719499498, 14591065046, 14461993729, 14332265263, 14201874141, 14070830144, 13939112178,
  13806714443, 13673726049, 13540045797, 13405667499, 13270584872, 13134791471, 12998280733, 12861045972, 12723097479, 12584411082,
  12444979652, 12304795864, 12163870264, 12022177162, 11879708759, 11736475754, 11592451199, 11447684277, 11302128117, 11155754454,
  11008554270, 10860518276, 10711636964, 10561921431, 10411340752, 10259884633, 10107542520, 9954303517, 9800178921, 9645134702,
  9489158988, 9332239574, 9174398184, 9015605649, 8855796568, 8695011469, 8533223858, 8370396600, 8206555530, 8041640465,
  7875686804, 7708620125, 7540461602, 7371182414, 7200761708, 7029183542, 6856423608, 6682456393, 6507262961, 6330819637,
  6153101878, 5974085914, 5793739384, 5612058199, 5428986971, 5244493810, 5058545092, 4871105011, 4682135295, 4491596079,
  4299443715, 4105632675, 3910113507, 3712844639, 3513754068, 3312779836, 3109854736, 2904905042, 2697849828, 2488600393,
  2277057851, 2063116250, 1846644019, 1627499595, 1405520108, 1180514950, 952260167, 720481951, 484844941, 244921509,
  0]

private def c170_out : List Nat :=
[0, 185571337, 370538047, 554900096, 738657450, 921810076, 1104357941, 1286301015, 1467639268, 1648372671,
  1828501195, 2008024814, 2186943501, 2365257231, 2542965980, 2720069724, 2896568440, 3072462107, 3247750704, 3422434210,
  3596512607, 3769985876, 3942854000, 4115116962, 4286774745, 4457827335, 4628274716, 4798116875, 4967353798, 5135985472,
  5304011884, 5471433023, 5638248878, 5804459437, 5970064691, 6135064629, 6299459241, 6463248518, 6626432451, 6789011030,
  6950984247, 7112352094, 7273114562, 7433271642, 7592823326, 7751769606, 7910110473, 8067845918, 8224975933, 8381500508,
  8537419634, 8692733302, 8847441501, 9001544221, 9155041450, 9307933177, 9460219390, 9611900076, 9762975221, 9913444810,
  10063308828, 10212567259, 10361220085, 10509267287, 10656708846, 10803544740, 10949774948, 11095399445, 11240418206, 11384831205,
  11528638412, 11671839797, 11814435328, 11956424971, 12097808689, 12238586443, 12378758193, 12518323895, 12657283504, 12795636971,
  12933384245, 13070525272, 13207059994, 13342988351, 13478310279, 13613025711, 13747134575, 13880636797, 14013532298, 14145820995,
  14277502800, 14408577621, 14539045361, 14668905917, 14798159182, 14926805043, 15054843380, 15182274067, 15309096972, 15435311956,
  15560918871, 15685917563, 15810307867, 15934089611, 16057262631, 16179826773, 16301781894, 16423127864, 16543864562, 16663991875,
  16783509698, 16902417936, 17020716501, 17138405314, 17255484303, 17371953403, 17487812559, 17603061721, 17717700848, 17831729905,
  17945148864, 18057957704, 18170156411, 18281744977, 18392723400, 18503091684, 18612849840, 18721997885, 18830535840, 18938463735,
  19045781604, 19152489486, 19258587426, 19364075473, 19468953682, 19573222111, 19676880824, 19779929889, 19882369378, 19984199368,
  20085419938, 20186031173, 20286033160, 20385425991, 20484209761, 20582384568, 20679950514, 20776907704, 20873256246, 20968996249,
  21064127829, 21158651101, 21252566183, 21345873195, 21438572260, 21530663502, 21622147047, 21713023023, 21803291560, 21892952789,
  21982006841, 22070453851, 22158293952, 22245527280, 22332153972, 22418174164, 22503587993, 22588395597, 22672597114, 22756192682,
  22839182438, 22921566520, 23003345065, 23084518210, 23165086091, 23245048843, 23324406601, 23403159499, 23481307669, 23558851241,
  23635790345, 23712125109, 23787855658, 23862982117, 23937504611, 24011423269, 24084738215, 24157449573, 24229557462, 24301061999,
  24371963296, 24442261462, 24511956603, 24581048824, 24649538224, 24717424900, 24784708942, 24851390437, 24917469466, 24982946105,
  25047820426, 25112092494, 25175762370, 25238830107, 25301295755, 25363159356, 25424420946, 25485080555, 25545138206, 25604593917,
  25663447700, 25721699557, 25779349485, 25836397471, 25892843495, 25948687529, 26003929535, 26058569468, 26112607272, 26166042882,
  26218876224, 26271107214, 26322735757, 26373761748, 26424185073, 26474005605, 26523223206, 26571837726, 26619849003, 26667256862,
  26714061116, 26760261564, 26805857991, 26850850168, 26895237852, 26939020785, 26982198693, 27024771286, 27066738258, 27108099285,
  27148854026, 27189002121, 27228543192, 27267476842, 27305802652, 27343520183, 27380628976, 27417128547, 27453018389, 27488297972,
  27522966738, 27557024104, 27590469459, 27623302162, 27655521542, 27687126898, 27718117493, 27748492557, 27778251281, 27807392818,
  27835916279, 27863820730, 27891105192, 27917768635, 27943809974, 27969228067, 27994021709, 28018189625, 28041730464, 28064642793,
  28086925081, 28108575690, 28129592851, 28149978008, 28169732587, 28188858359, 28207357243, 28225230592, 28242479740, 28259105979,
  28275110605, 28290494898, 28305260118, 28319407507, 28332938261, 28345853586, 28358154668, 28369842674, 28380918752, 28391384007,
  28401239496, 28410486313, 28419125586, 28427158316, 28434585458, 28441408058, 28447627116, 28453243640, 28458258761, 28462673392,
  28466488399, 28469704657, 28472323080, 28474344505, 28475769750, 28476599613, 28476834872, 28476476288, 28475524630, 28473980649,
  28471845046, 28469118501, 28465801707, 28461895336, 28457400102, 28452316638, 28446645459, 28440387126, 28433542179, 28426111688,
  28418095692, 28409494701, 28400309205, 28390539673, 28380186554, 28369250274, 28357731238, 28345629831, 28332946381, 28319681230,
  28305834696, 28291407078, 28276398650, 28260809666, 28244640319, 28227890818, 28210561347, 28192652069, 28174163122, 28155094584,
  28135446546, 28115219076, 28094412217, 28073025989, 28051060386, 28028515377, 28005390907, 27981686853, 27957403109, 27932539542,
  27907095993, 27881072275, 27854468175, 27827283969, 27799520334, 27771176875, 27742253257, 27712749026, 27682663700, 27651996857,
  27620747953, 27588916413, 27556502190, 27523504642, 27489923094, 27455756838, 27421005133, 27385667203, 27349742237, 27313229490,
  27276128079, 27238437084, 27200155547, 27161282579, 27121817144, 27081758167, 27041104641, 26999855408, 26958009604, 26915566097,
  26872523593, 26828880754, 26784636195, 26739788483, 26694336259, 26648277990, 26601612091, 26554336925, 26506450799, 26457952098,
  26408839016, 26359109688, 26308762187, 26257794727, 26206205359, 26153991762, 26101151866, 26047683459, 25993584122, 25938851603,
  25883483308, 25827476868, 25770829490, 25713538522, 25655601157, 25597014483, 25537775510, 25477881124, 25417328079, 25356113036,
  25294232537, 25231683000, 25168460723, 25104561837, 25039982472, 24974718453, 24908765444, 24842118935, 24774774233, 24706726447,
  24637970480, 24568501010, 24498312476, 24427399060, 24355754734, 24283373082, 24210247360, 24136370470, 24061734921, 23986332790,
  23910155679, 23833194658, 23755440227, 23676882166, 23597509484, 23517310295, 23436271664, 23354379413, 23271617837, 23187969351,
  23103413958, 23017927592, 22932053426, 22845789718, 22759196308, 22672300442, 22585007699, 22497316276, 22409220084, 22320721548,
  22231818809, 22142509987, 22052793181, 21962662084, 21872119147, 21781162410, 21689789890, 21597999586, 21505784953, 21413139360,
  21320069851, 21226583551, 21132659850, 21038291889, 20943496216, 20848265938, 20752603595, 20656530877, 20560012008, 20463039844,
  20365616876, 20267750533, 20169428609, 20070648674, 19971408259, 19871704887, 19771536039, 19670904268, 19569807026, 19468236559,
  19366190211, 19263670570, 19160674947, 19057211262, 18953266134, 18848820575, 18743882525, 18638449100, 18532610992, 18426193898,
  18319278101, 18211860587, 18103938299, 17995508140, 17886566968, 17777111598, 17667138800, 17556639397, 17445615972, 17334065154,
  17221983522, 17109367606, 16996213882, 16882512585, 16768266283, 16653471291, 16538123880, 16422220238, 16305750038, 16188715836,
  16071113663, 15952939460, 15834189114, 15714858445, 15594943206, 15474439075, 15353334734, 15231632651, 15109328283, 14986417006,
  14862894115, 14738754824, 14614082033, 14488944114, 14363159724, 14236738469, 14109660065, 13981919005, 13853525070, 13724457166,
  13594709493, 13464371161, 13333340971, 13201612735, 13069180169, 12936036830, 12802176153, 12667591454, 12532293022, 12396256687,
  12259475319, 12121941593, 11983666055, 11844623015, 11704804674, 11564221731, 11422847238, 11280730377, 11137824279, 10994100677,
  10849550555, 10704164623, 10557933372, 10410867900, 10262937283, 10114131226, 9964439174, 9813850233, 9662375699, 9509981542,
  9356655890, 9202386538, 9047195210, 8891052737, 8733893718, 8575758681, 8416621132, 8256443936, 8095252928, 7932987925,
  7769684326, 7605267709, 7439759248, 7273130122, 7105359478, 6936431374, 6766321502, 6595004349, 6422460979, 6248667717,
  6073600020, 5897234117, 5719537649, 5540506526, 5360085360, 5178242261, 4994943605, 4810153586, 4623833932, 4435944778,
  4246442476, 4055281498, 3862412392, 3667793586, 3471353077, 3273028907, 3072753869, 2870454237, 2666049085, 2459449712,
  2250557232, 2039265693, 1825443523, 1608949161, 1389619736, 1167264640, 941659919, 712531765, 479544817, 242271447,
  0]

private def c171_out : List Nat :=
[0, 183861914, 367124887, 549788905, 731853955, 913320024, 1094187101, 1274455175, 1454124236, 1633194275,
  1811665283, 1989537253, 2166810177, 2343484050, 2519558866, 2695034620, 2869911308, 3044188927, 3217867474, 3390946947,
  3563427344, 3735308664, 3906590907, 4077274074, 4247358165, 4416843181, 4585729123, 4754015994, 4921703796, 5088792532,
  5255282206, 5421172820, 5586464378, 5751156885, 5915250344, 6078744759, 6241640135, 6403936476, 6565633786, 6726732070,
  6887231332, 7047131577, 7206432808, 7365135030, 7523238246, 7680742460, 7837647674, 7993953892, 8149661115, 8304769346,
  8459278585, 8613188833, 8766500090, 8919212356, 9071325628, 9222839905, 9373755183, 9524071457, 9673788723, 9822906974,
  9971426202, 10119346399, 10266667554, 10413389656, 10559512692, 10705036647, 10849961504, 10994287246, 11138013853, 11281141303,
  11423669572, 11565598635, 11706928463, 11847659026, 11987790291, 12127322223, 12266254783, 12404587931, 12542321623, 12679455813,
  12815990450, 12951925481, 13087260850, 13221996496, 13356132355, 13489668359, 13622604436, 13754940509, 13886676497, 14017812315,
  14148347871, 14278283070, 14407617810, 14536351984, 14664485479, 14792018174, 14918949944, 15045280654, 15171010164, 15296138324,
  15420664975, 15544589951, 15667913093, 15790634252, 15912753290, 16034270080, 16155184505, 16275496455, 16395205829, 16514312534,
  16632816484, 16750717602, 16868015817, 16984711066, 17100803294, 17216292452, 17331178499, 17445461400, 17559141127, 17672217657,
  17784690976, 17896561074, 18007827948, 18118491600, 18228552038, 18338009276, 18446863334, 18555114237, 18662762017, 18769806709,
  18876248354, 18982086997, 19087322689, 19191955483, 19295985439, 19399412619, 19502237090, 19604458922, 19706078191, 19807094974,
  19907509353, 20007321412, 20106531241, 20205138931, 20303144577, 20400548276, 20497350128, 20593550236, 20689148708, 20784145651,
  20878541175, 20972335391, 21065528414, 21158120359, 21250111344, 21341501488, 21432290911, 21522479735, 21612068083, 21701056078,
  21789443846, 21877231512, 21964419203, 22051007045, 22136995165, 22222383690, 22307172748, 22391362466, 22474952971, 22557944391,
  22640336851, 22722130477, 22803325394, 22883921727, 22963919599, 23043319132, 23122120447, 23200323663, 23277928898, 23354936268,
  23431345887, 23507157868, 23582372324, 23656989371, 23731009122, 23804431689, 23877257178, 23949485694, 24021117337, 24092152204,
  24162590388, 24232431981, 24301677071, 24370325742, 24438378071, 24505834133, 24572693996, 24638957724, 24704625375, 24769697003,
  24834172656, 24898052375, 24961336196, 25024024150, 25086116259, 25147612541, 25208513007, 25268817662, 25328526504, 25387639525,
  25446156708, 25504078028, 25561403452, 25618132940, 25674266442, 25729803899, 25784745244, 25839090400, 25892839281, 25945991791,
  25998547823, 26050507259, 26101869973, 26152635827, 26202804671, 26252376344, 26301350672, 26349727468, 26397506534, 26444687656,
  26491270610, 26537255156, 26582641039, 26627427990, 26671615724, 26715203941, 26758192325, 26800580541, 26842368238, 26883555047,
  26924140579, 26964124427, 27003506163, 27042285340, 27080461488, 27118034115, 27155002705, 27191366719, 27227125592, 27262278732,
  27296825520, 27330765309, 27364097421, 27396821146, 27428935743, 27460440434, 27491334405, 27521616803, 27551286735, 27580343262,
  27608785401, 27636612117, 27663822324, 27690414877, 27716388568, 27741742122, 27766474189, 27790583334, 27814068030, 27836926641,
  27859157401, 27880761724, 27901741006, 27922096623, 27941830295, 27960943891, 27979438715, 27997316055, 28014577154, 28031223264,
  28047255617, 28062675427, 28077483891, 28091682161, 28105271398, 28118252742, 28130627318, 28142396230, 28153560539, 28164121261,
  28174079446, 28183436180, 28192192423, 28200349088, 28207907180, 28214867659, 28221231492, 28226999769, 28232173363, 28236753101,
  28240739820, 28244134395, 28246937624, 28249150287, 28250773145, 28251806940, 28252252395, 28252110243, 28251381198, 28250065925,
  28248165069, 28245679287, 28242609216, 28238955535, 28234718843, 28229899622, 28224498398, 28218515678, 28211952497, 28204808862,
  28197085252, 28188782125, 28179899917, 28170439046, 28160399906, 28149782873, 28138588300, 28126816484, 28114467737, 28101542349,
  28088040588, 28073962700, 28059308909, 28044079380, 28028274294, 28011893807, 27994938054, 27977407146, 27959301134, 27940620082,
  27921364032, 27901533001, 27881126982, 27860145944, 27838589832, 27816458564, 27793751994, 27770469991, 27746612397, 27722179030,
  27697169680, 27671584110, 27645422571, 27618685710, 27591373112, 27563484419, 27535019157, 27505976823, 27476356973, 27446159043,
  27415382439, 27384027090, 27352092335, 27319577480, 27286481799, 27252804532, 27218544885, 27183702029, 27148275202, 27112263503,
  27075665995, 27038481705, 27000709726, 26962349006, 26923398455, 26883857050, 26843723618, 26802997279, 26761676886, 26719761131,
  26677248663, 26634138084, 26590427948, 26546116882, 26501203342, 26455685731, 26409562401, 26362831649, 26315491848, 26267541181,
  26218977774, 26169799692, 26120005137, 26069592152, 26018558409, 25966901831, 25914620197, 25861711082, 25808172228, 25754001036,
  25699195131, 25643751715, 25587668132, 25530941572, 25473569119, 25415547781, 25356874443, 25297545857, 25237558684, 25176909466,
  25115594622, 25053610453, 24990953091, 24927618669, 24863603017, 24798901803, 24733510525, 24667424496, 24600638835, 24533148454,
  24464948041, 24396032048, 24326394671, 24256029896, 24184931324, 24113092230, 24040505537, 23967163776, 23893059050, 23818182990,
  23742526696, 23666080701, 23588834824, 23510778117, 23431898741, 23352183814, 23271619218, 23190189317, 23107876605, 23024661178,
  22940519087, 22855990927, 22771074966, 22685769464, 22600134260, 22514196599, 22427862061, 22341128843, 22253990856, 22166450526,
  22078505993, 21990155376, 21901396775, 21812223883, 21722639151, 21632640619, 21542226304, 21451394205, 21360137777, 21268450389,
  21176339085, 21083810991, 20990845495, 20897435739, 20803598271, 20709326198, 20614622060, 20519507547, 20423946883, 20327932924,
  20231468161, 20134560023, 20037196304, 19939374574, 19841092364, 19742347197, 19643136554, 19543462988, 19443323951, 19342711689,
  19241623546, 19140062110, 19038024692, 18935519213, 18832532290, 18729044937, 18625065092, 18520589872, 18415709969, 18310251080,
  18204293488, 18097834179, 17990870096, 17883398142, 17775415175, 17666918010, 17557903417, 17448362219, 17338296999, 17227704386,
  17116580959, 17004923248, 16892727729, 16779984637, 16666696540, 16552859753, 16438470547, 16323525110, 16208013115, 16091937118,
  15975293150, 15858077152, 15740285011, 15621912547, 15502955513, 15383409588, 15263263452, 15142519574, 15021173411, 14899220339,
  14776655653, 14653474567, 14529759981, 14405580268, 14280754083, 14155291033, 14029170834, 13902387979, 13774952249, 13646842550,
  13518053082, 13388672955, 13258600970, 13127830939, 12996356579, 12864171445, 12731268974, 12597642480, 12463302254, 12328224124,
  12192400961, 12055825440, 11918508107, 11780423272, 11641563136, 11501938398, 11361522110, 11220363455, 11078415562, 10935650166,
  10792058249, 10647630522, 10502357477, 10356250211, 10209277799, 10061429947, 9912696101, 9763065365, 9612549036, 9461113084,
  9308745637, 9155434490, 9001201367, 8846017099, 8689816285, 8532639453, 8374460109, 8215241118, 8055008315, 7893701517,
  7731356123, 7567897711, 7403347455, 7237676534, 7070864095, 6902894196, 6733742529, 6563383581, 6391798416, 6218963359,
  6044853867, 5869446170, 5692707907, 5514634989, 5335172028, 5154287134, 4971946683, 4788114869, 4602753420, 4415822471,
  4227278374, 4037075601, 3845164700, 3651504099, 3456021795, 3258655830, 3059338997, 2857997570, 2654550624, 2448909456,
  2240975181, 2030641847, 1817777883, 1602241726, 1383870506, 1162473615, 937827099, 709657150, 477628407, 241313242,
  0]

private def c172_m0 : List Nat :=
[0, 181599270, 362606600, 543022006, 722845506, 902077117, 1080716857, 1258764744, 1436220798, 1613085039,
  1789357486, 1965038160, 2140127082, 2314624274, 2488529758, 2661843556, 2834565691, 3006696186, 3178235065, 3349182351,
  3519538069, 3689302243, 3858474898, 4027056058, 4195045748, 4362443994, 4529250821, 4695466254, 4861090319, 5026123041,
  5190564445, 5354414556, 5517673400, 5680341002, 5842417386, 6003902577, 6164796600, 6325099479, 6484811237, 6643931898,
  6802461484, 6960400018, 7117747522, 7274504017, 7430669524, 7586244062, 7741227651, 7895620309, 8049422054, 8202632903,
  8355252871, 8507281973, 8658720223, 8809567632, 8959824213, 9109489975, 9258564926, 9407049074, 9554942424, 9702244980,
  9848956745, 9995077719, 10140607901, 10285547289, 10429895877, 10573653658, 10716820622, 10859396758, 11001382052, 11142776488,
  11283580047, 11423792707, 11563414443, 11702445229, 11840885033, 11978733823, 12115991561, 12252658207, 12388733717, 12524218044,
  12659111136, 12793412937, 12927123388, 13060242424, 13192769976, 13324705971, 13456050330, 13586802968, 13716963796, 13846532719,
  13975509635, 14103894436, 14231687006, 14358887224, 14485494960, 14611510076, 14736932426, 14861761854, 14985998212, 15109641362,
  15232691174, 15355147526, 15477010308, 15598279419, 15718954767, 15839036268, 15958523844, 16077417426, 16195716951, 16313422363,
  16430533614, 16547050662, 16662973471, 16778302013, 16893036265, 17007176212, 17120721842, 17233673152, 17346030142, 17457792820,
  17568961198, 17679535293, 17789515128, 17898900732, 18007692137, 18115889382, 18223492510, 18330501569, 18436916611, 18542737693,
  18647964875, 18752598221, 18856637800, 18960083683, 19062935946, 19165194667, 19266859929, 19367931817, 19468410419, 19568295827,
  19667588135, 19766287441, 19864393844, 19961907446, 20058828352, 20155156668, 20250892505, 20346035974, 20440587188, 20534546261,
  20627913308, 20720688447, 20812871796, 20904463476, 20995463608, 21085872313, 21175689714, 21264915935, 21353551100, 21441595333,
  21529048760, 21615911505, 21702183693, 21787865450, 21872956900, 21957458167, 22041369376, 22124690650, 22207422111, 22289563882,
  22371116083, 22452078834, 22532452254, 22612236460, 22691431567, 22770037689, 22848054938, 22925483425, 23002323257, 23078574540,
  23154237381, 23229311890, 23303798172, 23377696331, 23451006467, 23523728676, 23595863051, 23667409681, 23738368651, 23808740044,
  23878523939, 23947720411, 24016329529, 24084351358, 24151785958, 24218633383, 24284893682, 24350566899, 24415653072, 24480152233,
  24544064407, 24607389615, 24670127869, 24732279177, 24793843539, 24854820949, 24915211396, 24975014860, 25034231313, 25092860720,
  25150903037, 25208358212, 25265226184, 25321506884, 25377200233, 25432306143, 25486824516, 25540755244, 25594098209, 25646853283,
  25699020328, 25750599194, 25801589719, 25851991731, 25901805044, 25951029460, 25999664769, 26047710746, 26095167155, 26142033744,
  26188310248, 26233996385, 26279091860, 26323596361, 26367509560, 26410831112, 26453560654, 26495697806, 26537242168, 26578193322,
  26618550830, 26658314233, 26697483051, 26736056781, 26774034898, 26811416852, 26848202068, 26884389944, 26919979852, 26954971134,
  26989363104, 27023155043, 27056346200, 27088935790, 27120922991, 27152306941, 27183086740, 27213261442, 27242830057, 27271791545,
  27300144812, 27327888709, 27355022023, 27381543475, 27407451711, 27432745295, 27457422697, 27481482281, 27504922282, 27527744068,
  27549948988, 27571538374, 27592513540, 27612876141, 27632627979, 27651770298, 27670304323, 27688231238, 27705552233, 27722268481,
  27738381137, 27753891339, 27768800180, 27783108762, 27796818169, 27809929468, 27822443707, 27834361890, 27845684977, 27856413963,
  27866549879, 27876093630, 27885046076, 27893408169, 27901180813, 27908364924, 27914961538, 27920971476, 27926395514, 27931234437,
  27935489069, 27939160159, 27942248436, 27944754612, 27946679379, 27948023411, 27948787394, 27948971993, 27948577826, 27947605491,
  27946055597, 27943928736, 27941225540, 27937946561, 27934092237, 27929663050, 27924659462, 27919082460, 27912932011, 27906208550,
  27898912491, 27891044229, 27882604138, 27873592571, 27864009861, 27853856321, 27843132208, 27831837792, 27819973323, 27807539029,
  27794535116, 27780961770, 27766819118, 27752107301, 27736826438, 27720976625, 27704557937, 27687570387, 27670014003, 27651888791,
  27633194731, 27613931782, 27594099877, 27573698925, 27552728810, 27531189353, 27509080388, 27486401724, 27463153145, 27439334409,
  27414945247, 27389985873, 27364456899, 27338357878, 27311688421, 27284448024, 27256636153, 27228252336, 27199295979, 27169766459,
  27139663674, 27108986935, 27077735520, 27045908676, 27013505615, 26980525517, 26946967528, 26912830857, 26878114579, 26842817733,
  26806939319, 26770478406, 26733433918, 26695804741, 26657589828, 26618787983, 26579398302, 26539419614, 26498850591, 26457689860,
  26415936001, 26373587549, 26330643110, 26287101119, 26242959960, 26198217966, 26152873416, 26106924664, 26060369876, 26013207160,
  25965434564, 25917050274, 25868052316, 25818438347, 25768206275, 25717353864, 25665878677, 25613778440, 25561050543, 25507692597,
  25453701794, 25399075466, 25343810791, 25287904845, 25231354626, 25174157010, 25116308741, 25057806473, 24998646741, 24938825959,
  24878340422, 24817186259, 24755359597, 24692856265, 24629671930, 24565802089, 24501242057, 24435986953, 24370031693, 24303370969,
  24235999240, 24167910708, 24099099367, 24029558829, 23959282382, 23888262962, 23816493118, 23743964972, 23670670175, 23596599852,
  23521744564, 23446094162, 23369637733, 23292363480, 23214258566, 23135308928, 23055498992, 22974811325, 22893226109, 22810719504,
  22727828534, 22644551494, 22560886654, 22476832273, 22392448189, 22307761649, 22222678232, 22137196135, 22051309269, 21965020059,
  21878326646, 21791227150, 21703719670, 21615797899, 21527464288, 21438716877, 21349553683, 21259972705, 21169967398, 21079531131,
  20988670948, 20897393975, 20805679600, 20713520965, 20620934618, 20527913666, 20434460649, 20340597257, 20246287714, 20151524876,
  20056311234, 19960654217, 19864541619, 19767971010, 19670939921, 19573445875, 19475486353, 19377063908, 19278175992, 19178814851,
  19078977829, 18978667514, 18877881217, 18776626858, 18674891056, 18572654823, 18469926099, 18366702000, 18263073218, 18158865450,
  18054158979, 17948950791, 17843237829, 17737016996, 17630285150, 17523039106, 17415275634, 17306985557, 17198171458, 17088829966,
  16978957660, 16868551070, 16757606672, 16646114701, 16534077725, 16421492059, 16308353974, 16194659658, 16080398784, 15965573908,
  15850181061, 15734216184, 15617675164, 15500553821, 15382847908, 15264553103, 15145658088, 15026165331, 14906070289, 14785368338,
  14664054773, 14542124808, 14419661343, 14296732751, 14173157687, 14048945758, 13924076680, 13798544946, 13672360337, 13545501759,
  13417963412, 13289834406, 13161013542, 13031494632, 12901271392, 12770337379, 12638686028, 12506310655, 12373221549, 12239394540,
  12104822498, 11969498098, 11833431886, 11696598172, 11558989157, 11420615540, 11281450373, 11141542838, 11000846066, 10859331790,
  10716990994, 10573814388, 10429792463, 10284936318, 10139215027, 9992618296, 9845135570, 9696755955, 9547490747, 9397305916,
  9246189590, 9094129564, 8941147562, 8787214415, 8632264722, 8476339011, 8319410788, 8161442918, 8002461236, 7842405559,
  7681311286, 7519103995, 7355804860, 7191385060, 7025823742, 6859104964, 6691204418, 6522096591, 6351762547, 6180178611,
  6007320240, 5833163663, 5657676521, 5480854724, 5302642884, 5123009111, 4941919781, 4759339088, 4575228760, 4389548932,
  4202255956, 4013304304, 3822644524, 3630235044, 3436003861, 3239889017, 3041823305, 2841732999, 2639537173, 2435147126,
  2228463972, 2019381759, 1807768915, 1593483879, 1376363780, 1156218010, 932822615, 705903787, 475126165, 240062121,
  0]

private def c172_out : List Nat :=
[0, 181591182, 362590450, 542997820, 722813309, 902036936, 1080668718, 1258708674, 1436156823, 1613013186,
  1789277782, 1964950632, 2140031757, 2314521179, 2488418921, 2661725004, 2834439452, 3006562288, 3178093536, 3349033219,
  3519381362, 3689137989, 3858303126, 4026876797, 4194859027, 4362249841, 4529049265, 4695257324, 4860874044, 5025899450,
  5190333568, 5354176423, 5517428040, 5680088445, 5842157662, 6003635716, 6164522632, 6324818434, 6484523145, 6643636790,
  6802159391, 6960090970, 7117431550, 7274181152, 7430339796, 7585907503, 7740884292, 7895270181, 8049065189, 8202269332,
  8354882625, 8506905084, 8658336722, 8809177552, 8959427585, 9109086831, 9258155298, 9406632994, 9554519924, 9701816093,
  9848521503, 9994636155, 10140160048, 10285093178, 10429435541, 10573187130, 10716347935, 10858917945, 11000897146, 11142285522,
  11283083054, 11423289720, 11562905496, 11701930354, 11840364265, 11978207194, 12115459105, 12252119958, 12388189709, 12523668310,
  12658555710, 12792851853, 12926556679, 13059670125, 13192192121, 13324122594, 13455461465, 13586208650, 13716364059, 13845927597,
  13974899162, 14103278646, 14231065934, 14358260905, 14484863428, 14610873366, 14736290572, 14861114890, 14985346173, 15108984283,
  15232029090, 15354480472, 15476338319, 15597602530, 15718273013, 15838349683, 15957832464, 16076721285, 16195016084, 16312716806,
  16429823402, 16546335830, 16662254054, 16777578046, 16892307784, 17006443251, 17119984438, 17232931339, 17345283956, 17457042296,
  17568206371, 17678776199, 17788751802, 17898133209, 18006920452, 18115113570, 18222712607, 18329717610, 18436128632, 18541945729,
  18647168961, 18751798393, 18855834093, 18959276132, 19062124586, 19164379534, 19266041058, 19367109243, 19467584178, 19567465954,
  19666754665, 19765450409, 19863553286, 19961063397, 20057980847, 20154305742, 20250038194, 20345178313, 20439726211, 20533682003,
  20627045805, 20719817734, 20811997908, 20903586448, 20994583474, 21084989109, 21174803475, 21264026695, 21352658894, 21440700196,
  21528150726, 21615010609, 21701279970, 21786958934, 21872047626, 21956546171, 22040454692, 22123773312, 22206502154, 22288641340,
  22370190991, 22451151226, 22531522164, 22611303922, 22690496616, 22769100359, 22847115263, 22924541439, 23001378994, 23077628035,
  23153288668, 23228361002, 23302845144, 23376741196, 23450049259, 23522769429, 23594901799, 23666446457, 23737403488, 23807772976,
  23877555000, 23946749634, 24015356948, 24083377006, 24150809868, 24217655588, 24283914216, 24349585795, 24414670363, 24479167951,
  24543078586, 24606402287, 24669139068, 24731288935, 24792851889, 24853827924, 24914217028, 24974019181, 25033234356, 25091862517,
  25149903621, 25207357615, 25264224439, 25320504023, 25376196288, 25431301145, 25485818497, 25539748237, 25593090246, 25645844395,
  25698010546, 25749588550, 25800578245, 25850979458, 25900792004, 25950015684, 25998650289, 26046695593, 26094151361, 26141017340,
  26187293264, 26232978853, 26278073811, 26322577826, 26366490569, 26409811696, 26452540844, 26494677632, 26536221661, 26577172512,
  26617529747, 26657292908, 26696461514, 26735035062, 26773013027, 26810394859, 26847179983, 26883367797, 26918957673, 26953948953,
  26988340950, 27022132946, 27055324190, 27087913896, 27119901242, 27151285367, 27182065370, 27212240305, 27241809182, 27270770961,
  27299124548, 27326868794, 27354002486, 27380524345, 27406433016, 27431727064, 27456404958, 27480465063, 27503905613, 27526727976,
  27548933501, 27570523520, 27591499347, 27611862636, 27631615189, 27650758250, 27669293045, 27687220757, 27704542576, 27721259674,
  27737373207, 27752884311, 27767794081, 27782103618, 27795814006, 27808926311, 27821441582, 27833360822, 27844684991, 27855415085,
  27865552134, 27875097043, 27884050671, 27892413970, 27900187845, 27907373211, 27913971104, 27919982345, 27925407709, 27930247982,
  27934503988, 27938176475, 27941266173, 27943773793, 27945700027, 27947045549, 27947811044, 27947997178, 27947604568, 27946633813,
  27945085521, 27942960284, 27940258734, 27936981423, 27933128788, 27928701312, 27923699456, 27918124207, 27911975533, 27905253868,
  27897959626, 27890093202, 27881654969, 27872645281, 27863064471, 27852912851, 27842190677, 27830898221, 27819035732, 27806603438,
  27793601545, 27780030238, 27765889644, 27751179905, 27735901139, 27720053443, 27703636891, 27686651496, 27669097286, 27650974266,
  27632282417, 27613021697, 27593192039, 27572793353, 27551825523, 27530288368, 27508181723, 27485505397, 27462259174, 27438442812,
  27414056041, 27389099076, 27363572528, 27337475950, 27310808953, 27283571033, 27255761657, 27227380351, 27198426522, 27168899547,
  27138799324, 27108125163, 27076876343, 27045052109, 27012651675, 26979674220, 26946118890, 26911984894, 26877271307, 26841977167,
  26806101475, 26769643300, 26732601565, 26694975156, 26656763027, 26617963981, 26578577114, 26538601256, 26498035077, 26456877205,
  26415126220, 26372780656, 26329839120, 26286300046, 26242161819, 26197422771, 26152081181, 26106135404, 26059583605, 26012423892,
  25964654313, 25916273053, 25867278139, 25817667228, 25767438227, 25716588901, 25665116812, 25613019687, 25560294915, 25506940107,
  25452952455, 25398329291, 25343067794, 25287165038, 25230618022, 25173423621, 25115578580, 25057079553, 24997923075, 24938105559,
  24877623300, 24816472427, 24754649068, 24692149052, 24628968045, 24565101544, 24500544863, 24435293122, 24369341237, 24302683900,
  24235315569, 24167230447, 24098422528, 24028885423, 23958612421, 23887596457, 23815830080, 23743305412, 23670014104, 23595947282,
  23521095506, 23445448627, 23368995731, 23291725022, 23213623663, 23134677591, 23054871232, 22974187152, 22892605534, 22810102537,
  22727215175, 22643941743, 22560280511, 22476229738, 22391849262, 22307166330, 22222086521, 22136608032, 22050724774, 21964439172,
  21877749367, 21790653479, 21703149607, 21615231444, 21526901441, 21438157638, 21348998052, 21259420682, 21169418983, 21078986324,
  20988129749, 20896856384, 20805145617, 20712990590, 20620407851, 20527390507, 20433941098, 20340081314, 20245775379, 20151016149,
  20055806115, 19960152706, 19864043716, 19767476715, 19670449234, 19572958796, 19475002882, 19376584045, 19277699737, 19178342204,
  19078508790, 18978202083, 18877419394, 18776168643, 18674436449, 18572203824, 18469478708, 18366258217, 18262633043, 18158428883,
  18053726020, 17948521440, 17842812086, 17736594861, 17629866623, 17522624187, 17414864323, 17306577854, 17197767363, 17088429479,
  16978560781, 16868157799, 16757217009, 16645728646, 16533695278, 16421113220, 16307978743, 16194288035, 16080030769, 15965209501,
  15849820262, 15733858993, 15617321581, 15500203846, 15382501541, 15264210344, 15145318937, 15025829788, 14905738354, 14785040011,
  14663730054, 14541803697, 14419343840, 14296418855, 14172847399, 14048639078, 13923773608, 13798245482, 13672064481, 13545209511,
  13417674772, 13289549374, 13160732118, 13031216816, 12900997184, 12770066779, 12638419036, 12506047271, 12372961773, 12239138372,
  12104569938, 11969249146, 11833186542, 11696356436, 11558751029, 11420381020, 11281219461, 11141315534, 11000622370, 10859111702,
  10716774514, 10573601516, 10429583199, 10284730662, 10139012979, 9992419856, 9844940738, 9696564731, 9547303131, 9397121908,
  9246009190, 9093952772, 8940974378, 8787044839, 8632098754, 8476176651, 8319252036, 8161287774, 8002309700, 7842257631,
  7681166966, 7518963283, 7355667756, 7191251564, 7025693854, 6858978684, 6691081746, 6521977527, 6351647091, 6180066763,
  6007212000, 5833059031, 5657575497, 5480757308, 5302549076, 5122918911, 4941833189, 4759256104, 4575149384, 4389473164,
  4202183796, 4013235752, 3822579580, 3630173708, 3435946133, 3239834897, 3041772793, 2841686095, 2639493877, 2435107438,
  2228427892, 2019349287, 1807740051, 1593458623, 1376342132, 1156199970, 932808183, 705892963, 475118949, 240058513,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 610 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 480 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 102826287 103623390 1000000 tailC_130_1024 480 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 332015682378 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    332015682378 * 797103 ^ 100 ≤ 48 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 48 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 610, (runPrimalTours 610 130 1024 100 (gsInitList180 610)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 610) (b := 130) (epsP := 1024) (s_sub_b := 480) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 102826287) (bp := 103623390) (p := 797103) (q := 1000000)
    (D := 1000000000) (A := 332015682378) (B := 48) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 610 169 44000 5 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 441) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 610 170 44000 3 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 440) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 610 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 439) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 610 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 438) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 610 172 44000 5 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 438) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 610 172 44000 19 c171_out = c172_out := by
  have ha0 : runPrimalTours 610 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 610 172 44000 19 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 610 172 44000 t c171_out) (show (19 : Nat) = 14 + 5 from rfl)).trans
      ((runPrimalTours_add 610 172 44000 14 5 c171_out).trans
        ((congrArg (runPrimalTours 610 172 44000 5) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 610 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 610 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 181590307 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 610 W14_D_FIN W14_EPS_172 (runCone 610 w14OuterCone c172_out) = 181590307 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 181590307 D24 (2240396 * 2240396) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 610 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 610 610 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 610 610 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 610, (gsSchedUQ24_180 610 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 610 w14OuterStages = (runPrimalTours 610 172 W14_EPS_172 19 (runPrimalTours 610 171 W14_EPS_172 2 (runPrimalTours 610 170 W14_EPS_172 3 (runPrimalTours 610 169 W14_EPS_172 5 (runPrimalTours 610 130 W14_EPS_PRE 100 (gsInitList180 610)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 610 w14OuterStages = (runPrimalTours 610 172 44000 19 (runPrimalTours 610 171 44000 2 (runPrimalTours 610 170 44000 3 (runPrimalTours 610 169 44000 5 (runPrimalTours 610 130 1024 100 (gsInitList180 610)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 610, (runPrimalTours 610 169 44000 5 (runPrimalTours 610 130 1024 100 (gsInitList180 610))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h_stage0_le r hr
  have h2 : ∀ r ≤ 610, (runPrimalTours 610 170 44000 3 (runPrimalTours 610 169 44000 5 (runPrimalTours 610 130 1024 100 (gsInitList180 610)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  have h3 : ∀ r ≤ 610, (runPrimalTours 610 171 44000 2 (runPrimalTours 610 170 44000 3 (runPrimalTours 610 169 44000 5 (runPrimalTours 610 130 1024 100 (gsInitList180 610))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 19 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 610 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 610) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 610) (le_refl 610)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 610) (le_refl 610)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 181590307 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 610 W14_D_FIN W14_EPS_172
            (runCone 610 w14OuterCone (gsSchedUQ24_180 610 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 610 W14_D_FIN W14_EPS_172 (runCone 610 w14OuterCone c172_out) := hmono_n
      _ = 181590307 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((181590307 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2240396 * 2240396 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
