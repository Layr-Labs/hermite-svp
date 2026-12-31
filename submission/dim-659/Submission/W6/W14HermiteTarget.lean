import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 659` Hermite Multiplier (`gamma = 3442294 / 10000 = 344.229400`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 170x8 -> 171x5 -> 172x15` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `196001673` (`gamma_exact = 344.228282 <= 344.229400`).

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
def W14_GAMMA_NUM : Nat := 3442294
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 170 8 W14_EPS_172
  , .primal 171 5 W14_EPS_172
  , .primal 172 15 W14_EPS_172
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
[0, 1662034304, 3319016832, 4970947584, 6617826560, 8259653760, 9896429184, 11528152832, 13154824704, 14776444800,
  16393013120, 18004529664, 19610994432, 21212407424, 22808768640, 24400078080, 25986335744, 27567541632, 29143695744, 30714798080,
  32280848640, 33841847424, 35397794432, 36948689664, 38494533120, 40035324800, 41571064704, 43101752832, 44627389184, 46147973760,
  47663506560, 49173987584, 50679416832, 52179794304, 53675120000, 55165393920, 56650616064, 58130786432, 59605905024, 61075971840,
  62540986880, 64000950144, 65455861632, 66905721344, 68350529280, 69790285440, 71224989824, 72654642432, 74079243264, 75498792320,
  76913289600, 78322735104, 79727128832, 81126470784, 82520760960, 83909999360, 85294185984, 86673320832, 88047403904, 89416435200,
  90780414720, 92139342464, 93493218432, 94842042624, 96185815040, 97524535680, 98858204544, 100186821632, 101510386944, 102828900480,
  104142362240, 105450772224, 106754130432, 108052436864, 109345691520, 110633894400, 111917045504, 113195144832, 114468192384, 115736188160,
  116999132160, 118257024384, 119509864832, 120757653504, 122000390400, 123238075520, 124470708864, 125698290432, 126920820224, 128138298240,
  129350724480, 130558098944, 131760421632, 132957692544, 134149911680, 135337079040, 136519194624, 137696258432, 138868270464, 140035230720,
  141197139200, 142353995904, 143505800832, 144652553984, 145794255360, 146930904960, 148062502784, 149189048832, 150310543104, 151426985600,
  152538376320, 153644715264, 154746002432, 155842237824, 156933421440, 158019553280, 159100633344, 160176661632, 161247638144, 162313562880,
  163374435840, 164430257024, 165481026432, 166526744064, 167567409920, 168603024000, 169633586304, 170659096832, 171679555584, 172694962560,
  173705317760, 174710621184, 175710872832, 176706072704, 177696220800, 178681317120, 179661361664, 180636354432, 181606295424, 182571184640,
  183531022080, 184485807744, 185435541632, 186380223744, 187319854080, 188254432640, 189183959424, 190108434432, 191027857664, 191942229120,
  192851548800, 193755816704, 194655032832, 195549197184, 196438309760, 197322370560, 198201379584, 199075336832, 199944242304, 200808096000,
  201666897920, 202520648064, 203369346432, 204212993024, 205051587840, 205885130880, 206713622144, 207537061632, 208355449344, 209168785280,
  209977069440, 210780301824, 211578482432, 212371611264, 213159688320, 213942713600, 214720687104, 215493608832, 216261478784, 217024296960,
  217782063360, 218534777984, 219282440832, 220025051904, 220762611200, 221495118720, 222222574464, 222944978432, 223662330624, 224374631040,
  225081879680, 225784076544, 226481221632, 227173314944, 227860356480, 228542346240, 229219284224, 229891170432, 230558004864, 231219787520,
  231876518400, 232528197504, 233174824832, 233816400384, 234452924160, 235084396160, 235710816384, 236332184832, 236948501504, 237559766400,
  238165979520, 238767140864, 239363250432, 239954308224, 240540314240, 241121268480, 241697170944, 242268021632, 242833820544, 243394567680,
  243950263040, 244500906624, 245046498432, 245587038464, 246122526720, 246652963200, 247178347904, 247698680832, 248213961984, 248724191360,
  249229368960, 249729494784, 250224568832, 250714591104, 251199561600, 251679480320, 252154347264, 252624162432, 253088925824, 253548637440,
  254003297280, 254452905344, 254897461632, 255336966144, 255771418880, 256200819840, 256625169024, 257044466432, 257458712064, 257867905920,
  258272048000, 258671138304, 259065176832, 259454163584, 259838098560, 260216981760, 260590813184, 260959592832, 261323320704, 261681996800,
  262035621120, 262384193664, 262727714432, 263066183424, 263399600640, 263727966080, 264051279744, 264369541632, 264682751744, 264990910080,
  265294016640, 265592071424, 265885074432, 266173025664, 266455925120, 266733772800, 267006568704, 267274312832, 267537005184, 267794645760,
  268047234560, 268294771584, 268537256832, 268774690304, 269007072000, 269234401920, 269456680064, 269673906432, 269886081024, 270093203840,
  270295274880, 270492294144, 270684261632, 270871177344, 271053041280, 271229853440, 271401613824, 271568322432, 271729979264, 271886584320,
  272038137600, 272184639104, 272326088832, 272462486784, 272593832960, 272720127360, 272841369984, 272957560832, 273068699904, 273174787200,
  273275822720, 273371806464, 273462738432, 273548618624, 273629447040, 273705223680, 273775948544, 273841621632, 273902242944, 273957812480,
  274008330240, 274053796224, 274094210432, 274129572864, 274159883520, 274185142400, 274205349504, 274220504832, 274230608384, 274235660160,
  274235660160, 274230608384, 274220504832, 274205349504, 274185142400, 274159883520, 274129572864, 274094210432, 274053796224, 274008330240,
  273957812480, 273902242944, 273841621632, 273775948544, 273705223680, 273629447040, 273548618624, 273462738432, 273371806464, 273275822720,
  273174787200, 273068699904, 272957560832, 272841369984, 272720127360, 272593832960, 272462486784, 272326088832, 272184639104, 272038137600,
  271886584320, 271729979264, 271568322432, 271401613824, 271229853440, 271053041280, 270871177344, 270684261632, 270492294144, 270295274880,
  270093203840, 269886081024, 269673906432, 269456680064, 269234401920, 269007072000, 268774690304, 268537256832, 268294771584, 268047234560,
  267794645760, 267537005184, 267274312832, 267006568704, 266733772800, 266455925120, 266173025664, 265885074432, 265592071424, 265294016640,
  264990910080, 264682751744, 264369541632, 264051279744, 263727966080, 263399600640, 263066183424, 262727714432, 262384193664, 262035621120,
  261681996800, 261323320704, 260959592832, 260590813184, 260216981760, 259838098560, 259454163584, 259065176832, 258671138304, 258272048000,
  257867905920, 257458712064, 257044466432, 256625169024, 256200819840, 255771418880, 255336966144, 254897461632, 254452905344, 254003297280,
  253548637440, 253088925824, 252624162432, 252154347264, 251679480320, 251199561600, 250714591104, 250224568832, 249729494784, 249229368960,
  248724191360, 248213961984, 247698680832, 247178347904, 246652963200, 246122526720, 245587038464, 245046498432, 244500906624, 243950263040,
  243394567680, 242833820544, 242268021632, 241697170944, 241121268480, 240540314240, 239954308224, 239363250432, 238767140864, 238165979520,
  237559766400, 236948501504, 236332184832, 235710816384, 235084396160, 234452924160, 233816400384, 233174824832, 232528197504, 231876518400,
  231219787520, 230558004864, 229891170432, 229219284224, 228542346240, 227860356480, 227173314944, 226481221632, 225784076544, 225081879680,
  224374631040, 223662330624, 222944978432, 222222574464, 221495118720, 220762611200, 220025051904, 219282440832, 218534777984, 217782063360,
  217024296960, 216261478784, 215493608832, 214720687104, 213942713600, 213159688320, 212371611264, 211578482432, 210780301824, 209977069440,
  209168785280, 208355449344, 207537061632, 206713622144, 205885130880, 205051587840, 204212993024, 203369346432, 202520648064, 201666897920,
  200808096000, 199944242304, 199075336832, 198201379584, 197322370560, 196438309760, 195549197184, 194655032832, 193755816704, 192851548800,
  191942229120, 191027857664, 190108434432, 189183959424, 188254432640, 187319854080, 186380223744, 185435541632, 184485807744, 183531022080,
  182571184640, 181606295424, 180636354432, 179661361664, 178681317120, 177696220800, 176706072704, 175710872832, 174710621184, 173705317760,
  172694962560, 171679555584, 170659096832, 169633586304, 168603024000, 167567409920, 166526744064, 165481026432, 164430257024, 163374435840,
  162313562880, 161247638144, 160176661632, 159100633344, 158019553280, 156933421440, 155842237824, 154746002432, 153644715264, 152538376320,
  151426985600, 150310543104, 149189048832, 148062502784, 146930904960, 145794255360, 144652553984, 143505800832, 142353995904, 141197139200,
  140035230720, 138868270464, 137696258432, 136519194624, 135337079040, 134149911680, 132957692544, 131760421632, 130558098944, 129350724480,
  128138298240, 126920820224, 125698290432, 124470708864, 123238075520, 122000390400, 120757653504, 119509864832, 118257024384, 116999132160,
  115736188160, 114468192384, 113195144832, 111917045504, 110633894400, 109345691520, 108052436864, 106754130432, 105450772224, 104142362240,
  102828900480, 101510386944, 100186821632, 98858204544, 97524535680, 96185815040, 94842042624, 93493218432, 92139342464, 90780414720,
  89416435200, 88047403904, 86673320832, 85294185984, 83909999360, 82520760960, 81126470784, 79727128832, 78322735104, 76913289600,
  75498792320, 74079243264, 72654642432, 71224989824, 69790285440, 68350529280, 66905721344, 65455861632, 64000950144, 62540986880,
  61075971840, 59605905024, 58130786432, 56650616064, 55165393920, 53675120000, 52179794304, 50679416832, 49173987584, 47663506560,
  46147973760, 44627389184, 43101752832, 41571064704, 40035324800, 38494533120, 36948689664, 35397794432, 33841847424, 32280848640,
  30714798080, 29143695744, 27567541632, 25986335744, 24400078080, 22808768640, 21212407424, 19610994432, 18004529664, 16393013120,
  14776444800, 13154824704, 11528152832, 9896429184, 8259653760, 6617826560, 4970947584, 3319016832, 1662034304, 0]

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
[0, 237582702, 474445916, 710589644, 946013887, 1180718646, 1414703923, 1647969720, 1880516038, 2112342878,
  2343450242, 2573838131, 2803506546, 3032455488, 3260684959, 3488194959, 3714985489, 3941056550, 4166408142, 4391040265,
  4614952920, 4838146107, 5060619826, 5282374076, 5503408857, 5723724168, 5943320009, 6162196379, 6380353276, 6597790699,
  6814508647, 7030507119, 7245786112, 7460345625, 7674185655, 7887306201, 8099707260, 8311388829, 8522350907, 8732593490,
  8942116576, 9150920162, 9359004245, 9566368821, 9773013888, 9978939443, 10184145482, 10388632003, 10592399002, 10795446475,
  10997774420, 11199382833, 11400271711, 11600441050, 11799890847, 11998621100, 12196631805, 12393922959, 12590494559, 12786346602,
  12981479085, 13175892006, 13369585362, 13562559151, 13754813370, 13946348017, 14137163091, 14327258589, 14516634510, 14705290853,
  14893227616, 15080444798, 15266942399, 15452720418, 15637778855, 15822117709, 16005736981, 16188636671, 16370816779, 16552277307,
  16733018256, 16913039627, 17092341422, 17270923643, 17448786292, 17625929372, 17802352886, 17978056836, 18153041226, 18327306060,
  18500851342, 18673677076, 18845783266, 19017169917, 19187837035, 19357784624, 19527012690, 19695521239, 19863310277, 20030379810,
  20196729845, 20362360388, 20527271447, 20691463028, 20854935139, 21017687787, 21179720980, 21341034725, 21501629030, 21661503903,
  21820659353, 21979095387, 22136812013, 22293809240, 22450087075, 22605645527, 22760484603, 22914604311, 23068004659, 23220685655,
  23372647306, 23523889619, 23674412601, 23824216259, 23973300599, 24121665626, 24269311346, 24416237764, 24562444885, 24707932712,
  24852701248, 24996750496, 25140080457, 25282691132, 25424582521, 25565754624, 25706207438, 25845940959, 25984955184, 26123250106,
  26260825719, 26397682014, 26533818980, 26669236606, 26803934878, 26937913781, 27071173298, 27203713412, 27335534104, 27466635355,
  27597017144, 27726679451, 27855622254, 27983845531, 28111349260, 28238133419, 28364197985, 28489542936, 28614168249, 28738073903,
  28861259875, 28983726144, 29105472688, 29226499487, 29346806522, 29466393772, 29585261219, 29703408846, 29820836635, 29937544570,
  30053532637, 30168800821, 30283349109, 30397177490, 30510285953, 30622674488, 30734343087, 30845291743, 30955520450, 31065029204,
  31173818002, 31281886842, 31389235723, 31495864647, 31601773617, 31706962636, 31811431710, 31915180846, 32018210053, 32120519341,
  32222108722, 32322978209, 32423127816, 32522557560, 32621267458, 32719257530, 32816527796, 32913078278, 33008908999, 33104019983,
  33198411257, 33292082847, 33385034782, 33477267091, 33568779805, 33659572955, 33749646574, 33839000696, 33927635355, 34015550586,
  34102746426, 34189222911, 34274980079, 34360017968, 34444336616, 34527936062, 34610816346, 34692977508, 34774419587, 34855142623,
  34935146656, 35014431726, 35092997873, 35170845136, 35247973554, 35324383165, 35400074007, 35475046117, 35549299531, 35622834285,
  35695650413, 35767747947, 35839126919, 35909787360, 35979729297, 36048952757, 36117457764, 36185244341, 36252312509, 36318662284,
  36384293682, 36449206715, 36513401392, 36576877720, 36639635700, 36701675332, 36762996611, 36823599528, 36883484069, 36942650217,
  37001097949, 37058827238, 37115838050, 37172130346, 37227704082, 37282559207, 37336695662, 37390113383, 37442812298, 37494792327,
  37546053382, 37596595365, 37646418171, 37695521683, 37743905775, 37791570310, 37838515139, 37884740100, 37930245019, 37975029707,
  38019093961, 38062437559, 38105060264, 38146961855, 38188142131, 38228600906, 38268338013, 38307353299, 38345646627, 38383217881,
  38420066956, 38456193761, 38491598220, 38526280270, 38560239864, 38593476966, 38625991554, 38657783617, 38688853158, 38719200191,
  38748824740, 38777726842, 38805906543, 38833363900, 38860098980, 38886111858, 38911402619, 38935971357, 38959818174, 38982943180,
  39005346493, 39027028237, 39047988544, 39068227552, 39087745406, 39106542256, 39124618259, 39141973575, 39158608370, 39174522814,
  39189717081, 39204191350, 39217945801, 39230980625, 39243296023, 39254892199, 39265769358, 39275927705, 39285367446, 39294088787,
  39302091934, 39309377093, 39315944473, 39321794282, 39326926725, 39331342007, 39335040328, 39338021886, 39340286875, 39341835487,
  39342667910, 39342784326, 39342184913, 39340869845, 39338839290, 39336093410, 39332632361, 39328456293, 39323565352, 39317959677,
  39311639400, 39304604642, 39296855518, 39288392131, 39279214576, 39269322939, 39258717294, 39247397704, 39235364220, 39222616882,
  39209155718, 39194980742, 39180091955, 39164489345, 39148172886, 39131142536, 39113398236, 39094939913, 39075767475, 39055880813,
  39035279800, 39013964290, 38991934118, 38969189097, 38945729020, 38921553658, 38896662759, 38871056048, 38844733225, 38817693965,
  38789937915, 38761464695, 38732273898, 38702365085, 38671737788, 38640391508, 38608325710, 38575539825, 38542033247, 38507805331,
  38472855393, 38437182706, 38400786498, 38363665953, 38325820205, 38287248337, 38247949378, 38207922300, 38167166013, 38125679364,
  38083461130, 38040510016, 37996824647, 37952403563, 37907245214, 37861347948, 37814710004, 37767329501, 37719204422, 37670332597,
  37620711682, 37570339122, 37519217041, 37467347606, 37414732865, 37361374704, 37307275057, 37252435819, 37196859569, 37140547525,
  37083501514, 37025723325, 36967214710, 36907977384, 36848013024, 36787323271, 36725909727, 36663773911, 36600917352, 36537341540,
  36473047927, 36408037928, 36342312920, 36275874194, 36208723050, 36140860752, 36072288523, 36003007549, 35933018927, 35862323765,
  35790923132, 35718818058, 35646009534, 35572498510, 35498285896, 35423372563, 35347759287, 35271446858, 35194436025, 35116727495,
  35038321934, 34959219966, 34879422847, 34798932351, 34717748843, 34635872758, 34553304372, 34470043918, 34386091701, 34301447862,
  34216112496, 34130086384, 34043369520, 33955961853, 33867863284, 33779073663, 33689592793, 33599420427, 33508556398, 33417000354,
  33324751893, 33231810558, 33138175978, 33043847586, 32948824760, 32853106965, 32756693464, 32659583903, 32561777570, 32463273543,
  32364070835, 32264168397, 32163565115, 32062259969, 31960251708, 31857539013, 31754120493, 31649994684, 31545160221, 31439615488,
  31333358789, 31226388349, 31118702572, 31010299652, 30901177292, 30791333526, 30680766198, 30569472885, 30457451381, 30344699033,
  30231213482, 30116991815, 30002031304, 29886329020, 29769881898, 29652686772, 29534740316, 29416039031, 29296579302, 29176357359,
  29055369272, 28933610960, 28811078123, 28687766465, 28563671296, 28438787718, 28313110612, 28186634624, 28059354147, 27931263312,
  27802355959, 27672625627, 27542065523, 27410668590, 27278427272, 27145333595, 27011379130, 26876554949, 26740851571, 26604258909,
  26466766193, 26328361926, 26189033690, 26048768079, 25907550542, 25765365182, 25622194513, 25478019094, 25332817081, 25186563563,
  25039228844, 24891418476, 24743140383, 24594381184, 24445121896, 24295370460, 24145123996, 23994473198, 23843243767, 23691515988,
  23539286850, 23386553299, 23233312241, 23079560537, 22925295006, 22770512421, 22615203607, 22459371152, 22303011688, 22146121797,
  21988698013, 21830736815, 21672228441, 21513175464, 21353574203, 21193420932, 21032711843, 20871436614, 20709597804, 20547191449,
  20384213493, 20220659828, 20056526279, 19891808602, 19726502482, 19560596604, 19394093441, 19226988455, 19059277028, 18890954459,
  18722015966, 18552544457, 18382608309, 18212026183, 18040807692, 17868932557, 17696395278, 17523205642, 17349342561, 17174800241,
  16999667799, 16823844043, 16647322792, 16470097770, 16292162540, 16113510546, 15934135110, 15754046530, 15573220644, 15391650330,
  15209328271, 15026265023, 14842434906, 14657830129, 14472461401, 14286301784, 14099400471, 13911710603, 13723203924, 13533871429,
  13343703841, 13152691663, 12960846005, 12768135955, 12574551233, 12380081297, 12184715268, 11988464456, 11791294848, 11593194588,
  11394151487, 11194187287, 10993272837, 10791342755, 10588437590, 10384530868, 10179585475, 9973627271, 9766596094, 9558527370,
  9349346702, 9139075292, 8927684348, 8715153047, 8501465480, 8286597373, 8070523248, 7853224209, 7634676621, 7414855984,
  7193738574, 6971292081, 6747512467, 6522344402, 6295756057, 6067713874, 5838182119, 5607122597, 5374495528, 5140257358,
  4904362661, 4666762098, 4427414222, 4186247171, 3943199145, 3698203116, 3451185563, 3202065796, 2950755389, 2697155781,
  2441161412, 2182641187, 1921454142, 1657438173, 1390403696, 1120128189, 846339992, 568707326, 286809726, 0]

private def eVec130 : List Nat :=
[0, 6471761, 12930411, 19375822, 25807870, 32226429, 38631376, 45022585, 51399933, 57763299,
  64112559, 70447593, 76768278, 83074495, 89366124, 95643045, 101905140, 108152290, 114384378, 120601288,
  126802902, 132989105, 139159781, 145314817, 151454098, 157577511, 163684942, 169776280, 175851414, 181910231,
  187952622, 193978477, 199987686, 205980142, 211955736, 217914360, 223855909, 229780275, 235687354, 241577041,
  247449230, 253303819, 259140705, 264959785, 270760957, 276544121, 282309175, 288056020, 293784556, 299494685,
  305186309, 310859331, 316513653, 322149180, 327765817, 333363467, 338942038, 344501436, 350041568, 355562341,
  361063664, 366545446, 372007597, 377450027, 382872648, 388275370, 393658106, 399020769, 404363272, 409685531,
  414987459, 420268973, 425529988, 430770422, 435990192, 441189216, 446367413, 451524703, 456661006, 461776242,
  466870333, 471943202, 476994771, 482024963, 487033704, 492020917, 496986528, 501930463, 506852650, 511753015,
  516631487, 521487994, 526322466, 531134834, 535925027, 540692978, 545438618, 550161881, 554862700, 559541008,
  564196741, 568829835, 573440225, 578027848, 582592641, 587134543, 591653493, 596149429, 600622293, 605072024,
  609498565, 613901857, 618281843, 622638467, 626971672, 631281403, 635567607, 639830228, 644069213, 648284510,
  652476067, 656643833, 660787756, 664907787, 669003877, 673075977, 677124038, 681148013, 685147856, 689123520,
  693074960, 697002131, 700904989, 704783490, 708637592, 712467252, 716272429, 720053081, 723809168, 727540651,
  731247490, 734929647, 738587084, 742219765, 745827652, 749410709, 752968901, 756502195, 760010555, 763493948,
  766952342, 770385704, 773794004, 777177210, 780535292, 783868222, 787175970, 790458508, 793715808, 796947845,
  800154592, 803336023, 806492115, 809622842, 812728181, 815808110, 818862606, 821891648, 824895216, 827873289,
  830825848, 833752874, 836654350, 839530257, 842380579, 845205300, 848004405, 850777879, 853525707, 856247877,
  858944376, 861615191, 864260312, 866879727, 869473427, 872041401, 874583642, 877100141, 879590890, 882055883,
  884495114, 886908577, 889296267, 891658180, 893994312, 896304660, 898589222, 900847997, 903080982, 905288179,
  907469586, 909625204, 911755036, 913859082, 915937347, 917989832, 920016541, 922017480, 923992654, 925942067,
  927865726, 929763638, 931635810, 933482251, 935302969, 937097973, 938867273, 940610880, 942328803, 944021055,
  945687648, 947328594, 948943907, 950533599, 952097686, 953636183, 955149103, 956636465, 958098283, 959534574,
  960945358, 962330650, 963690470, 965024838, 966333771, 967617291, 968875419, 970108174, 971315580, 972497657,
  973654428, 974785918, 975892148, 976973143, 978028928, 979059528, 980064967, 981045273, 982000471, 982930588,
  983835652, 984715690, 985570730, 986400801, 987205933, 987986154, 988741495, 989471986, 990177657, 990858540,
  991514668, 992146070, 992752781, 993334833, 993892259, 994425093, 994933369, 995417121, 995876384, 996311194,
  996721586, 997107595, 997469259, 997806614, 998119699, 998408552, 998673214, 998913724, 999130125, 999322458,
  999490766, 999635093, 999755484, 999851984, 999924638, 999973494, 999998599, 1000000000, 999977747, 999931888,
  999862474, 999769555, 999653183, 999513410, 999350287, 999163867, 998954205, 998721355, 998465370, 998186307,
  997884221, 997559168, 997211205, 996840388, 996446777, 996030429, 995591402, 995129755, 994645549, 994138842,
  993609696, 993058170, 992484327, 991888226, 991269932, 990629505, 989967008, 989282504, 988576057, 987847729,
  987097586, 986325690, 985532107, 984716902, 983880139, 983021885, 982142203, 981241162, 980318826, 979375262,
  978410537, 977424718, 976417872, 975390066, 974341367, 973271844, 972181564, 971070596, 969939007, 968786867,
  967614244, 966421206, 965207823, 963974163, 962720297, 961446293, 960152221, 958838150, 957504150, 956150292,
  954776644, 953383278, 951970263, 950537669, 949085567, 947614027, 946123120, 944612916, 943083486, 941534901,
  939967230, 938380545, 936774917, 935150417, 933507115, 931845082, 930164389, 928465107, 926747307, 925011060,
  923256437, 921483509, 919692346, 917883020, 916055602, 914210163, 912346772, 910465502, 908566423, 906649606,
  904715122, 902763041, 900793434, 898806372, 896801925, 894780163, 892741159, 890684981, 888611700, 886521386,
  884414110, 882289942, 880148951, 877991209, 875816784, 873625746, 871418166, 869194113, 866953656, 864696866,
  862423810, 860134559, 857829238, 855507969, 853170876, 850818079, 848449701, 846065861, 843666677, 841252268,
  838822751, 836378243, 833918857, 831444710, 828955914, 826452582, 823934827, 821402758, 818856486, 816296120,
  813721769, 811133540, 808531540, 805915875, 803286651, 800643970, 797987938, 795318656, 792636226, 789940750,
  787232328, 784511060, 781777044, 779030378, 776271160, 773499487, 770715453, 767919155, 765110686, 762290141,
  759457611, 756613190, 753756969, 750889038, 748009487, 745118406, 742215884, 739302009, 736376868, 733440547,
  730493133, 727534711, 724565365, 721585181, 718594240, 715592626, 712580421, 709557706, 706524563, 703481070,
  700427309, 697363358, 694289296, 691205199, 688111146, 685007213, 681893475, 678770010, 675636890, 672494191,
  669341986, 666180348, 663009350, 659829064, 656639561, 653440913, 650233189, 647016459, 643790793, 640556259,
  637312926, 634060861, 630800132, 627530804, 624252945, 620966620, 617671893, 614368831, 611057495, 607737952,
  604410263, 601074491, 597730698, 594378946, 591019297, 587651810, 584276547, 580893567, 577502930, 574104694,
  570698917, 567285659, 563864976, 560436925, 557001563, 553558947, 550109133, 546652174, 543188128, 539717047,
  536238986, 532754000, 529262140, 525763461, 522258014, 518745851, 515227025, 511701586, 508169585, 504631073,
  501086100, 497534716, 493976969, 490412910, 486842586, 483266045, 479683336, 476094505, 472499601, 468898669,
  465291757, 461684845, 458077933, 454471021, 450864109, 447257197, 443650285, 440043373, 436436461, 432829549,
  429222637, 425615725, 422008813, 418401901, 414794989, 411188077, 407581165, 403974253, 400367341, 396760429,
  393153517, 389546604, 385939691, 382332778, 378725865, 375118952, 371512039, 367905126, 364298213, 360691300,
  357084387, 353477474, 349870561, 346263648, 342656735, 339049822, 335442909, 331835996, 328229083, 324622170,
  321015257, 317408344, 313801431, 310194518, 306587605, 302980692, 299373779, 295766866, 292159953, 288553040,
  284946127, 281339214, 277732301, 274125388, 270518475, 266911562, 263304649, 259697736, 256090823, 252483910,
  248876997, 245270084, 241663171, 238056258, 234449345, 230842432, 227235519, 223628606, 220021693, 216414780,
  212807867, 209200954, 205594041, 201987128, 198380215, 194773302, 191166389, 187559476, 183952563, 180345650,
  176738737, 173131824, 169524911, 165917998, 162311085, 158704172, 155097259, 151490346, 147883433, 144276520,
  140669607, 137062694, 133455781, 129848868, 126241955, 122635042, 119028129, 115421216, 111814303, 108207390,
  104600477, 100993564, 97386651, 93779738, 90172825, 86565912, 82958999, 79352086, 75745173, 72138260,
  68531347, 64924434, 61317521, 57710608, 54103695, 50496782, 46889869, 43282956, 39676043, 36069130,
  32462217, 28855304, 25248391, 21641478, 18034565, 14427652, 10820739, 7213826, 3606913, 0]

private def u130 : List Nat :=
[0, 237582703, 474445917, 710589645, 946013888, 1180718647, 1414703925, 1647969722, 1880516040, 2112342880,
  2343450244, 2573838134, 2803506549, 3032455491, 3260684962, 3488194962, 3714985493, 3941056554, 4166408146, 4391040269,
  4614952924, 4838146112, 5060619831, 5282374081, 5503408862, 5723724173, 5943320015, 6162196385, 6380353282, 6597790705,
  6814508653, 7030507126, 7245786119, 7460345632, 7674185662, 7887306208, 8099707267, 8311388837, 8522350915, 8732593498,
  8942116584, 9150920170, 9359004254, 9566368830, 9773013897, 9978939452, 10184145491, 10388632012, 10592399012, 10795446485,
  10997774430, 11199382843, 11400271721, 11600441060, 11799890858, 11998621111, 12196631816, 12393922970, 12590494570, 12786346614,
  12981479097, 13175892018, 13369585374, 13562559163, 13754813382, 13946348030, 14137163104, 14327258602, 14516634523, 14705290866,
  14893227629, 15080444812, 15266942413, 15452720432, 15637778869, 15822117723, 16005736995, 16188636685, 16370816794, 16552277322,
  16733018271, 16913039642, 17092341437, 17270923658, 17448786308, 17625929388, 17802352902, 17978056852, 18153041242, 18327306076,
  18500851359, 18673677093, 18845783283, 19017169934, 19187837052, 19357784641, 19527012707, 19695521257, 19863310295, 20030379828,
  20196729863, 20362360406, 20527271465, 20691463046, 20854935158, 21017687806, 21179720999, 21341034744, 21501629049, 21661503922,
  21820659372, 21979095407, 22136812033, 22293809260, 22450087095, 22605645547, 22760484623, 22914604331, 23068004679, 23220685676,
  23372647327, 23523889640, 23674412622, 23824216280, 23973300620, 24121665647, 24269311367, 24416237786, 24562444907, 24707932734,
  24852701270, 24996750518, 25140080479, 25282691154, 25424582543, 25565754647, 25706207461, 25845940982, 25984955207, 26123250129,
  26260825742, 26397682037, 26533819003, 26669236630, 26803934902, 26937913805, 27071173322, 27203713436, 27335534128, 27466635379,
  27597017168, 27726679475, 27855622278, 27983845556, 28111349285, 28238133444, 28364198010, 28489542961, 28614168274, 28738073928,
  28861259900, 28983726169, 29105472714, 29226499513, 29346806548, 29466393798, 29585261245, 29703408872, 29820836661, 29937544596,
  30053532663, 30168800847, 30283349135, 30397177517, 30510285980, 30622674515, 30734343114, 30845291770, 30955520477, 31065029231,
  31173818029, 31281886869, 31389235750, 31495864674, 31601773644, 31706962664, 31811431738, 31915180874, 32018210081, 32120519369,
  32222108750, 32322978237, 32423127844, 32522557588, 32621267486, 32719257558, 32816527824, 32913078306, 33008909027, 33104020012,
  33198411286, 33292082876, 33385034811, 33477267120, 33568779834, 33659572984, 33749646603, 33839000725, 33927635384, 34015550615,
  34102746455, 34189222940, 34274980108, 34360017997, 34444336645, 34527936092, 34610816376, 34692977538, 34774419617, 34855142653,
  34935146686, 35014431756, 35092997903, 35170845166, 35247973584, 35324383195, 35400074037, 35475046147, 35549299561, 35622834315,
  35695650443, 35767747977, 35839126949, 35909787390, 35979729327, 36048952787, 36117457795, 36185244372, 36252312540, 36318662315,
  36384293713, 36449206746, 36513401423, 36576877751, 36639635731, 36701675363, 36762996642, 36823599559, 36883484100, 36942650248,
  37001097980, 37058827269, 37115838081, 37172130377, 37227704113, 37282559238, 37336695693, 37390113414, 37442812329, 37494792358,
  37546053413, 37596595396, 37646418202, 37695521714, 37743905806, 37791570341, 37838515170, 37884740131, 37930245050, 37975029738,
  38019093992, 38062437590, 38105060295, 38146961886, 38188142162, 38228600937, 38268338044, 38307353330, 38345646658, 38383217912,
  38420066987, 38456193792, 38491598251, 38526280301, 38560239895, 38593476997, 38625991585, 38657783648, 38688853189, 38719200222,
  38748824771, 38777726873, 38805906574, 38833363931, 38860099011, 38886111889, 38911402650, 38935971388, 38959818205, 38982943211,
  39005346524, 39027028268, 39047988575, 39068227583, 39087745437, 39106542287, 39124618290, 39141973606, 39158608401, 39174522845,
  39189717112, 39204191381, 39217945832, 39230980656, 39243296054, 39254892230, 39265769389, 39275927736, 39285367477, 39294088818,
  39302091965, 39309377124, 39315944504, 39321794313, 39326926756, 39331342038, 39335040359, 39338021917, 39340286906, 39341835518,
  39342667941, 39342784357, 39342184944, 39340869876, 39338839321, 39336093441, 39332632392, 39328456324, 39323565383, 39317959708,
  39311639430, 39304604672, 39296855548, 39288392161, 39279214606, 39269322969, 39258717324, 39247397734, 39235364250, 39222616912,
  39209155748, 39194980772, 39180091985, 39164489375, 39148172916, 39131142566, 39113398266, 39094939943, 39075767505, 39055880843,
  39035279830, 39013964320, 38991934148, 38969189126, 38945729049, 38921553687, 38896662788, 38871056077, 38844733254, 38817693994,
  38789937944, 38761464724, 38732273927, 38702365114, 38671737817, 38640391537, 38608325739, 38575539854, 38542033276, 38507805360,
  38472855422, 38437182734, 38400786526, 38363665981, 38325820233, 38287248365, 38247949406, 38207922328, 38167166041, 38125679392,
  38083461158, 38040510044, 37996824675, 37952403591, 37907245242, 37861347976, 37814710032, 37767329528, 37719204449, 37670332624,
  37620711709, 37570339149, 37519217068, 37467347633, 37414732892, 37361374731, 37307275084, 37252435846, 37196859596, 37140547552,
  37083501541, 37025723351, 36967214736, 36907977410, 36848013050, 36787323297, 36725909753, 36663773937, 36600917378, 36537341566,
  36473047953, 36408037954, 36342312946, 36275874219, 36208723075, 36140860777, 36072288548, 36003007574, 35933018952, 35862323790,
  35790923157, 35718818083, 35646009559, 35572498535, 35498285921, 35423372587, 35347759311, 35271446882, 35194436049, 35116727519,
  35038321958, 34959219990, 34879422871, 34798932375, 34717748867, 34635872782, 34553304396, 34470043941, 34386091724, 34301447885,
  34216112519, 34130086407, 34043369543, 33955961876, 33867863307, 33779073686, 33689592816, 33599420449, 33508556420, 33417000376,
  33324751915, 33231810580, 33138176000, 33043847608, 32948824782, 32853106987, 32756693486, 32659583925, 32561777591, 32463273564,
  32364070856, 32264168418, 32163565136, 32062259990, 31960251729, 31857539034, 31754120514, 31649994705, 31545160241, 31439615508,
  31333358809, 31226388369, 31118702592, 31010299672, 30901177312, 30791333546, 30680766218, 30569472905, 30457451400, 30344699052,
  30231213501, 30116991834, 30002031323, 29886329039, 29769881917, 29652686791, 29534740335, 29416039050, 29296579320, 29176357377,
  29055369290, 28933610978, 28811078141, 28687766483, 28563671314, 28438787736, 28313110630, 28186634641, 28059354164, 27931263329,
  27802355976, 27672625644, 27542065540, 27410668607, 27278427289, 27145333612, 27011379146, 26876554965, 26740851587, 26604258925,
  26466766209, 26328361942, 26189033706, 26048768095, 25907550558, 25765365197, 25622194528, 25478019109, 25332817096, 25186563578,
  25039228859, 24891418491, 24743140398, 24594381199, 24445121910, 24295370474, 24145124010, 23994473212, 23843243781, 23691516002,
  23539286864, 23386553313, 23233312255, 23079560550, 22925295019, 22770512434, 22615203620, 22459371165, 22303011701, 22146121810,
  21988698026, 21830736828, 21672228453, 21513175476, 21353574215, 21193420944, 21032711855, 20871436626, 20709597816, 20547191461,
  20384213505, 20220659839, 20056526290, 19891808613, 19726502493, 19560596615, 19394093452, 19226988466, 19059277039, 18890954470,
  18722015976, 18552544467, 18382608319, 18212026193, 18040807702, 17868932567, 17696395288, 17523205652, 17349342571, 17174800250,
  16999667808, 16823844052, 16647322801, 16470097779, 16292162549, 16113510555, 15934135119, 15754046539, 15573220652, 15391650338,
  15209328279, 15026265031, 14842434914, 14657830137, 14472461409, 14286301792, 14099400479, 13911710610, 13723203931, 13533871436,
  13343703848, 13152691670, 12960846012, 12768135962, 12574551240, 12380081304, 12184715274, 11988464462, 11791294854, 11593194594,
  11394151493, 11194187293, 10993272843, 10791342761, 10588437596, 10384530873, 10179585480, 9973627276, 9766596099, 9558527375,
  9349346707, 9139075297, 8927684353, 8715153052, 8501465484, 8286597377, 8070523252, 7853224213, 7634676625, 7414855988,
  7193738578, 6971292085, 6747512471, 6522344405, 6295756060, 6067713877, 5838182122, 5607122600, 5374495531, 5140257361,
  4904362664, 4666762101, 4427414224, 4186247173, 3943199147, 3698203118, 3451185565, 3202065798, 2950755391, 2697155783,
  2441161414, 2182641188, 1921454143, 1657438174, 1390403697, 1120128190, 846339993, 568707327, 286809727, 0]

private def c170_out : List Nat :=
[0, 201210862, 401815290, 601813207, 801204537, 999989205, 1198167136, 1395738255, 1592702489, 1789059765,
  1984810010, 2179953153, 2374489123, 2568417850, 2761739265, 2954453299, 3146559885, 3338058956, 3528950447, 3719234292,
  3908910428, 4097978792, 4286439321, 4474291955, 4661536634, 4848173299, 5034201891, 5219622354, 5404434633, 5588638672,
  5772234418, 5955221818, 6137600820, 6319371374, 6500533431, 6681086943, 6861031863, 7040368145, 7219095744, 7397214616,
  7574724719, 7751626011, 7927918453, 8103602005, 8278676629, 8453142288, 8626998946, 8800246569, 8972885124, 9144914578,
  9316334900, 9487146059, 9657348027, 9826940775, 9995924277, 10164298506, 10332063438, 10499219049, 10665765317, 10831702219,
  10997029735, 11161747845, 11325856531, 11489355774, 11652245558, 11814525866, 11976196684, 12137257997, 12297709793, 12457552059,
  12616784784, 12775407957, 12933421568, 13090825608, 13247620069, 13403804944, 13559380225, 13714345907, 13868701984, 14022448450,
  14175585302, 14328112536, 14480030148, 14631338135, 14782036495, 14932125226, 15081604326, 15230473793, 15378733626, 15526383825,
  15673424388, 15819855315, 15965676605, 16110888258, 16255490273, 16399482650, 16542865388, 16685638487, 16827801945, 16969355761,
  17110299934, 17250634462, 17390359342, 17529474572, 17667980148, 17805876066, 17943162322, 18079838910, 18215905824, 18351363058,
  18486210603, 18620448450, 18754076589, 18887095009, 19019503697, 19151302640, 19282491822, 19413071227, 19543040836, 19672400630,
  19801150587, 19929290683, 20056820892, 20183741187, 20310051539, 20435751915, 20560842280, 20685322598, 20809192829, 20932452931,
  21055102858, 21177142562, 21298571991, 21419391091, 21539599803, 21659198065, 21778185811, 21896562972, 22014329473, 22131485235,
  22248030176, 22363964207, 22479287235, 22593999162, 22708099883, 22821589288, 22934467261, 23046733678, 23158388409, 23269431316,
  23379862252, 23489681064, 23598887587, 23707481667, 23815463159, 23922831930, 24029587859, 24135730834, 24241260751, 24346177515,
  24450481040, 24554171248, 24657248068, 24759711438, 24861561303, 24962797616, 25063420338, 25163429436, 25262824886, 25361606669,
  25459774773, 25557329193, 25654269931, 25750596995, 25846310399, 25941410162, 26035896311, 26129768877, 26223027899, 26315673421,
  26407705491, 26499124164, 26589929499, 26680121560, 26769700416, 26858666139, 26947018807, 27034758502, 27121885309, 27208399319,
  27294300625, 27379589325, 27464265519, 27548329313, 27631780814, 27714620134, 27796847388, 27878462692, 27959466166, 28039857935,
  28119638124, 28198806861, 28277364276, 28355310500, 28432645668, 28509369915, 28585483379, 28660986200, 28735878518, 28810160474,
  28883832212, 28956893876, 29029345611, 29101187563, 29172419878, 29243042703, 29313056185, 29382460471, 29451255709, 29519442047,
  29587019631, 29653988609, 29720349126, 29786101329, 29851245362, 29915781370, 29979709495, 30043029880, 30105742665, 30167847988,
  30229345987, 30290236797, 30350520552, 30410197387, 30469267440, 30527730845, 30585587735, 30642838239, 30699482482, 30755520587,
  30810952672, 30865778853, 30919999243, 30973613952, 31026623084, 31079026741, 31130825018, 31182018005, 31232605788, 31282588448,
  31331966060, 31380738694, 31428906413, 31476469275, 31523427332, 31569780629, 31615529205, 31660673092, 31705212318, 31749146903,
  31792476860, 31835202193, 31877322900, 31918838969, 31959750381, 32000057109, 32039759115, 32078856353, 32117348767, 32155236292,
  32192518852, 32229196363, 32265268728, 32300735841, 32335597586, 32369853833, 32403504441, 32436549257, 32468988114, 32500820835,
  32532047226, 32562667083, 32592680186, 32622086299, 32650885174, 32679076545, 32706660131, 32733635635, 32760002742, 32785761120,
  32810910417, 32835450264, 32859380272, 32882700031, 32905409112, 32927507062, 32948993408, 32969867651, 32990129268, 33009777711,
  33028812405, 33047232747, 33065038106, 33082227819, 33098801192, 33114757498, 33130095975, 33144815822, 33158916201, 33172396231,
  33185254987, 33197491497, 33209104739, 33220093638, 33230457059, 33240193805, 33249302610, 33257782132, 33265630945, 33272847526,
  33279430246, 33285377343, 33290690275, 33295370480, 33299419741, 33302839991, 33305632595, 33307798899, 33309340207, 33310257829,
  33310553055, 33310227159, 33309281393, 33307716968, 33305535099, 33302736985, 33299323805, 33295296719, 33290656842, 33285405244,
  33279543030, 33273071340, 33265991186, 33258303534, 33250009442, 33241109920, 33231605988, 33221498788, 33210789244, 33199478232,
  33187566639, 33175055390, 33161945332, 33148237293, 33133932082, 33119030489, 33103533283, 33087441245, 33070755136, 33053475667,
  33035603529, 33017139425, 32998084036, 32978438087, 32958202221, 32937376963, 32915962884, 32893960533, 32871370990, 32848194304,
  32824430994, 32800081561, 32775146482, 32749626216, 32723521198, 32696831844, 32669558547, 32641701644, 32613261486, 32584238401,
  32554632696, 32524444656, 32493674542, 32462322557, 32430388918, 32397873819, 32364777431, 32331099901, 32296841315, 32262001774,
  32226581353, 32190580105, 32153998058, 32116835214, 32079091551, 32040767021, 32001861511, 31962374922, 31922307129, 31881657981,
  31840427300, 31798614881, 31756221008, 31713246365, 31669690566, 31625553283, 31580834070, 31535532453, 31489648018, 31443180228,
  31396128516, 31348492842, 31300272572, 31251467038, 31202075540, 31152097344, 31101531682, 31050377750, 30998634810, 30946301986,
  30893378365, 30839862998, 30785755001, 30731053346, 30675756964, 30619864856, 30563375871, 30506289152, 30448603573, 30390317847,
  30331430644, 30271940584, 30211846242, 30151146264, 30089839125, 30027923246, 29965396996, 29902258690, 29838506719, 29774139283,
  29709154523, 29643550519, 29577325491, 29510477496, 29443004220, 29374903599, 29306173426, 29236811289, 29166814942, 29096181798,
  29024909494, 28952995242, 28880436395, 28807230153, 28733373610, 28658863782, 28583697561, 28507871706, 28431382884, 28354227642,
  28276402405, 28197903476, 28118726992, 28038869088, 27958325595, 27877092181, 27795164343, 27712537393, 27629206446, 27545166410,
  27460411968, 27374937565, 27288737388, 27201805414, 27114135232, 27025720104, 26936552936, 26846626243, 26755932107, 26664462135,
  26572207402, 26479158412, 26385304951, 26290636033, 26195139778, 26098803254, 26001612289, 25903551182, 25804602353, 25704745810,
  25603957492, 25502781373, 25401215713, 25299320351, 25197122533, 25094527838, 24991534463, 24888136319, 24784335831, 24680131140,
  24575520366, 24470501608, 24365068559, 24259223670, 24152964980, 24046290508, 23939198252, 23831681666, 23723734121, 23615362660,
  23506574408, 23397348755, 23287678842, 23177581217, 23067048987, 22956084692, 22844710022, 22732889201, 22620615084, 22507890164,
  22394721868, 22281097992, 22167016105, 22052473738, 21937468414, 21821997613, 21706063890, 21589664696, 21472792277, 21355443977,
  21237622384, 21119324809, 21000559172, 20881312092, 20761564581, 20641324579, 20520589202, 20399449142, 20277730096, 20155512347,
  20032792881, 19909568641, 19785836530, 19661593406, 19536836084, 19411561334, 19285759979, 19159434602, 19032581832, 18905198248,
  18777280380, 18648824704, 18519821455, 18390273201, 18260176257, 18129526894, 17998321300, 17866549148, 17734212994, 17601308869,
  17467832714, 17333780416, 17199147795, 17063930603, 16928124520, 16791718227, 16654714192, 16517107872, 16378894643, 16240069800,
  16100628556, 15960653813, 15820213942, 15679127600, 15537404393, 15395024037, 15251981025, 15108285138, 14963915282, 14818865657,
  14673225373, 14526893230, 14379863042, 14232128524, 14083683232, 13934520603, 13784633952, 13634033568, 13482695281, 13330611961,
  13177776283, 13024198793, 12869853801, 12714733508, 12558848613, 12402172168, 12244753355, 12086545305, 11927519751, 11767667677,
  11606979793, 11445446590, 11283079166, 11119846597, 10955738588, 10790744584, 10624853691, 10458077205, 10290381096, 10121753492,
  9952182188, 9781688908, 9610244483, 9437783512, 9264346523, 9089907022, 8914427874, 8737934914, 8560367959, 8381762408,
  8202043839, 8021233426, 7839302348, 7656229752, 7471999696, 7286587872, 7099968766, 6912123444, 6723028230, 6532658581,
  6340990726, 6147992306, 5953659231, 5757936113, 5560791062, 5362190454, 5162098483, 4960476877, 4757285771, 4552481517,
  4346018587, 4137847529, 3927926771, 3716184310, 3502558188, 3286981198, 3069379614, 2849672510, 2627771185, 2403576753,
  2176983262, 1947859140, 1716062826, 1481431449, 1243774401, 1002867728, 758437621, 510148721, 257573399, 0]

private def c171_out : List Nat :=
[0, 197647104, 394697581, 591151403, 787008541, 982268968, 1176932656, 1370999579, 1564469709, 1757343021,
  1949619489, 2141299088, 2332381793, 2522867580, 2712756425, 2902048306, 3090743200, 3278841086, 3466341943, 3653245750,
  3839552487, 4025262135, 4210374676, 4394890093, 4578808368, 4762129485, 4944853429, 5126980185, 5308509739, 5489442078,
  5669777189, 5849515061, 6028655683, 6207199045, 6385145138, 6562493953, 6739245483, 6915399720, 7090956659, 7265916295,
  7440278622, 7614043638, 7787211339, 7959781723, 8131754789, 8303130537, 8473908967, 8644090080, 8813673877, 8982660361,
  9151049536, 9318841405, 9486035973, 9652633246, 9818633230, 9984035932, 10148841359, 10313049520, 10476660423, 10639674078,
  10802090495, 10963909685, 11125131659, 11285756429, 11445784008, 11605214409, 11764047646, 11922283733, 12079922684, 12236964515,
  12393409242, 12549256880, 12704507446, 12859160957, 13013217430, 13166676883, 13319539334, 13471804800, 13623473300, 13774544852,
  13925019475, 14074897188, 14224178009, 14372861957, 14520949051, 14668439310, 14815332753, 14961629398, 15107329263, 15252432367,
  15396938727, 15540848361, 15684161287, 15826877521, 15968997080, 16110519980, 16251446237, 16391775865, 16531508879, 16670645292,
  16809185117, 16947128366, 17084475049, 17221225177, 17357378759, 17492935803, 17627896316, 17762260304, 17896027771, 18029198719,
  18161773151, 18293751067, 18425132465, 18555917342, 18686105693, 18815697512, 18944692790, 19073091516, 19200893677, 19328099259,
  19454708244, 19580720613, 19706136343, 19830955409, 19955177784, 20078803438, 20201832337, 20324264445, 20446099722, 20567338124,
  20687979605, 20808024115, 20927471599, 21046321999, 21164575252, 21282231292, 21399290046, 21515751439, 21631615389, 21746881809,
  21861550607, 21975621684, 22089094937, 22201970255, 22314247520, 22425926607, 22537007384, 22647489711, 22757373437, 22866658405,
  22975344464, 23083431473, 23190919301, 23297807826, 23404096939, 23509786538, 23614876530, 23719366830, 23823257359, 23926548047,
  24029238831, 24131329656, 24232820473, 24333711241, 24434001924, 24533692495, 24632782933, 24731273222, 24829163353, 24926453323,
  25023143135, 25119232799, 25214722328, 25309611741, 25403901064, 25497590328, 25590679569, 25683168829, 25775058154, 25866347594,
  25957037205, 26047127047, 26136617184, 26225507683, 26313798616, 26401490059, 26488582091, 26575074795, 26660968258, 26746262569,
  26830957820, 26915054108, 26998551532, 27081450194, 27163750198, 27245451651, 27326554662, 27407059345, 27486965814, 27566274185,
  27644984575, 27723097104, 27800611893, 27877529065, 27953848744, 28029571056, 28104696127, 28179224084, 28253155056, 28326489172,
  28399226561, 28471367354, 28542911682, 28613859675, 28684211463, 28753967178, 28823126950, 28891690908, 28959659183, 29027031904,
  29093809199, 29159991195, 29225578019, 29290569797, 29354966653, 29418768709, 29481976086, 29544588904, 29606607280, 29668031329,
  29728861166, 29789096904, 29848738661, 29907786550, 29966240684, 30024101170, 30081368112, 30138041611, 30194121765, 30249608666,
  30304502406, 30358803073, 30412510750, 30465625515, 30518147441, 30570076596, 30621413044, 30672156842, 30722308042, 30771866691,
  30820832829, 30869206491, 30916987706, 30964176496, 31010772876, 31056776856, 31102188438, 31147007620, 31191234391, 31234868732,
  31277910616, 31320360007, 31362216863, 31403481132, 31444152753, 31484231656, 31523717761, 31562610979, 31600911211, 31638618347,
  31675732267, 31712252841, 31748179929, 31783513376, 31818253018, 31852398678, 31885950166, 31918907280, 31951269803, 31983037506,
  32014210146, 32044787464, 32074769187, 32104155027, 32132944679, 32161137822, 32188734118, 32215733212, 32242134730, 32267938279,
  32293143447, 32317749802, 32341756892, 32365164242, 32387971356, 32410177714, 32431782772, 32452785959, 32473186679, 32492984308,
  32512178193, 32530767651, 32548751969, 32566130398, 32582902156, 32599066424, 32614622344, 32629569017, 32643905499, 32657630801,
  32670743883, 32683243653, 32695128961, 32706398593, 32717051268, 32727085630, 32736500240, 32745293563, 32753463958, 32761009653,
  32767932044, 32774232508, 32779912404, 32784973434, 32789417447, 32793245731, 32796459555, 32799060145, 32801048735, 32802426539,
  32803194755, 32803354562, 32802907095, 32801853497, 32800194893, 32797932389, 32795067074, 32791599991, 32787532139, 32782864553,
  32777598302, 32771734330, 32765273533, 32758216901, 32750565377, 32742319913, 32733481582, 32724051242, 32714029705, 32703417792,
  32692216362, 32680426198, 32668048065, 32655082709, 32641530856, 32627393214, 32612670501, 32597363417, 32581472612, 32564998716,
  32547942372, 32530304202, 32512084871, 32493284963, 32473904946, 32453945333, 32433406616, 32412289815, 32390594925, 32368322410,
  32345472714, 32322046261, 32298043453, 32273464672, 32248310280, 32222580617, 32196275968, 32169396630, 32141942880, 32113914973,
  32085313143, 32056137600, 32026388498, 31996066003, 31965170260, 31933701390, 31901659493, 31869044606, 31835856782, 31802096050,
  31767762415, 31732855858, 31697376336, 31661323781, 31624698100, 31587499134, 31549726741, 31511380752, 31472460972, 31432967180,
  31392899128, 31352257055, 31311041597, 31269252327, 31226888876, 31183950759, 31140437462, 31096348530, 31051683388, 31006441430,
  30960622575, 30914226151, 30867251454, 30819697746, 30771564257, 30722850183, 30673554684, 30623676987, 30573216182, 30522171321,
  30470541420, 30418325563, 30365522687, 30312131692, 30258151546, 30203581065, 30148419359, 30092665271, 30036317485, 29979374639,
  29921835325, 29863698087, 29804961544, 29745624142, 29685684274, 29625140282, 29563990455, 29502233156, 29439866560, 29376888783,
  29313297880, 29249092045, 29184269312, 29118827344, 29052764054, 28986077213, 28918764388, 28850823311, 28782251375, 28713046195,
  28643204966, 28572725023, 28501603547, 28429837614, 28357424225, 28284360254, 28210642446, 28136267454, 28061231811, 27985531929,
  27909164100, 27832124448, 27754409098, 27676013872, 27596934431, 27517166264, 27436704677, 27355544780, 27273681478, 27191109452,
  27107823146, 27023816747, 26939084235, 26853619203, 26767414919, 26680464298, 26592759864, 26504293713, 26415057467, 26325042220,
  26234238498, 26142636113, 26050224109, 25956990641, 25862922818, 25768006517, 25672226094, 25575564037, 25478000435, 25379511331,
  25280636157, 25181373182, 25081720666, 24981738448, 24881453774, 24780772223, 24679691992, 24578206992, 24476319648, 24374028101,
  24271330471, 24168224857, 24064704952, 23960773207, 23856427661, 23751666333, 23646487221, 23540883779, 23434849378, 23328391060,
  23221515952, 23114203443, 23006446674, 22898262193, 22789643107, 22680591956, 22571130430, 22461222753, 22350861780, 22240050004,
  22128794852, 22017084120, 21904915377, 21792286154, 21679193974, 21565636317, 21451615738, 21337129688, 21222170413, 21106735257,
  20990826808, 20874442377, 20757589884, 20640255948, 20522421581, 20404094723, 20285272490, 20166045574, 20046239672, 19925935067,
  19805128745, 19683817649, 19561998682, 19439668702, 19316824524, 19193462918, 19069574707, 18945162474, 18820222848, 18694752408,
  18568747684, 18442205152, 18315115047, 18187479937, 18059296137, 17930559918, 17801267468, 17671408460, 17540985450, 17409994469,
  17278431458, 17146292304, 17013572827, 16880268779, 16746375840, 16611882691, 16476791800, 16341098624, 16204798539, 16067886840,
  15930358740, 15792297141, 15653770414, 15514597216, 15374787153, 15234319941, 15093190073, 14951407330, 14808950618, 14665814137,
  14522086997, 14377667998, 14232550954, 14086729580, 13940197432, 13792947947, 13644974440, 13496287200, 13346862057, 13196691881,
  13045769347, 12894105001, 12741673153, 12588466004, 12434494253, 12279730952, 12124225283, 11967930377, 11810817967, 11652879037,
  11494104297, 11334484238, 11174029958, 11012710533, 10850515668, 10687434808, 10523457059, 10358593717, 10192810752, 10026096292,
  9858438132, 9689857996, 9520326715, 9349778888, 9178255043, 9005728686, 8832162682, 8657582866, 8481929055, 8305236648,
  8127431223, 7948533954, 7768516020, 7587356568, 7405039656, 7221540976, 7036835014, 6850902836, 6663720766, 6475264261,
  6285509550, 6094424274, 5902004343, 5708194369, 5512962462, 5316274998, 5118096171, 4918387709, 4717109747, 4514218637,
  4309668851, 4103410937, 3895403323, 3685574006, 3473861028, 3260197182, 3044508742, 2826714782, 2606726601, 2384445313,
  2159764966, 1932553988, 1702670818, 1469952585, 1234208681, 995215152, 752698189, 506322433, 255660255, 0]

private def c172_m0 : List Nat :=
[0, 196013284, 391434585, 586263890, 780501187, 974146463, 1167199706, 1359660905, 1551530049, 1742807127,
  1933492129, 2123585045, 2313085867, 2501994585, 2690311191, 2878035678, 3065168039, 3251708267, 3437656356, 3623012301,
  3807776097, 3991947740, 4175527227, 4358514555, 4540909722, 4722712727, 4903923568, 5084542246, 5264568761, 5444003114,
  5622845307, 5801095343, 5978753225, 6155818957, 6332292544, 6508173991, 6683463304, 6858160489, 7032265555, 7205778509,
  7378699360, 7551028117, 7722764791, 7893909393, 8064461933, 8234422425, 8403790880, 8572567312, 8740751736, 8908344165,
  9075344615, 9241753102, 9407569642, 9572794253, 9737426951, 9901467755, 10064916683, 10227773755, 10390038990, 10551712408,
  10712794030, 10873283877, 11033181970, 11192488332, 11351202985, 11509325951, 11666857254, 11823796918, 11980144966, 12135901422,
  12291066311, 12445639657, 12599621485, 12753011821, 12905810689, 13058018115, 13209634123, 13360658740, 13511091990, 13660933899,
  13810184493, 13958843796, 14106911834, 14254388631, 14401274212, 14547568601, 14693271823, 14838383901, 14982904858, 15126834718,
  15270173502, 15412921233, 15555077932, 15696643620, 15837618316, 15978002040, 16117794810, 16256996644, 16395607559, 16533627570,
  16671056692, 16807894938, 16944142321, 17079798852, 17214864541, 17349339397, 17483223426, 17616516635, 17749219027, 17881330605,
  18012851369, 18143781319, 18274120451, 18403868760, 18533026239, 18661592879, 18789568668, 18916953592, 19043747635, 19169950778,
  19295563000, 19420584275, 19545014577, 19668853875, 19792102136, 19914759323, 20036825395, 20158300309, 20279184016, 20399476466,
  20519177603, 20638287367, 20756805694, 20874732514, 20992067755, 21108811337, 21224963176, 21340523183, 21455491262, 21569867312,
  21683651224, 21796842884, 21909442169, 22021448950, 22132863089, 22243684439, 22353912844, 22463548158, 22572590242, 22681038965,
  22788894207, 22896155856, 23002823813, 23108897985, 23214378287, 23319264643, 23423556982, 23527255242, 23630359368, 23732869311,
  23834785029, 23936106487, 24036833656, 24136966513, 24236505043, 24335449235, 24433799085, 24531554594, 24628715769, 24725282622,
  24821255171, 24916633439, 25011417453, 25105607247, 25199202860, 25292204335, 25384611720, 25476425067, 25567644432, 25658269876,
  25748301463, 25837739262, 25926583344, 26014833785, 26102490663, 26189554061, 26276024064, 26361900760, 26447184241, 26531874602,
  26615971939, 26699476353, 26782387946, 26864706822, 26946433087, 27027566853, 27108108230, 27188057331, 27267414271, 27346179165,
  27424352130, 27501933286, 27578922752, 27655320649, 27731127100, 27806342227, 27880966153, 27954999003, 28028440902, 28101291974,
  28173552344, 28245222138, 28316301480, 28386790496, 28456689310, 28525998045, 28594716826, 28662845775, 28730385014, 28797334663,
  28863694843, 28929465672, 28994647267, 29059239744, 29123243217, 29186657798, 29249483597, 29311720723, 29373369281, 29434429378,
  29494901123, 29554784623, 29614079981, 29672787297, 29730906667, 29788438184, 29845381937, 29901738011, 29957506490, 30012687453,
  30067280974, 30121287123, 30174705964, 30227537558, 30279781958, 30331439214, 30382509370, 30432992463, 30482888526, 30532197584,
  30580919658, 30629054761, 30676602899, 30723564073, 30769938278, 30815725501, 30860925724, 30905538918, 30949565048, 30993004070,
  31035855933, 31078120576, 31119797929, 31160887914, 31201390442, 31241305416, 31280632728, 31319372260, 31357523883, 31395087460,
  31432062841, 31468449864, 31504248356, 31539458133, 31574078996, 31608110735, 31641553126, 31674405932, 31706668901, 31738341768,
  31769424252, 31799916057, 31829816872, 31859126368, 31887844201, 31915970008, 31943503408, 31970444002, 31996791372, 32022545079,
  32047704665, 32072269650, 32096239531, 32119613783, 32142391856, 32164573175, 32186157138, 32207143117, 32227530455, 32247318465,
  32266506429, 32285093595, 32303079179, 32320462358, 32337242271, 32353418017, 32368988651, 32383953182, 32398310571, 32412059724,
  32425199492, 32437728662, 32449645955, 32460950017, 32471639412, 32481712610, 32491167975, 32500003742, 32508221279, 32515821936,
  32522807045, 32529177919, 32534936213, 32540083730, 32544621713, 32548551389, 32551873940, 32554590558, 32556702415, 32558210666,
  32559116449, 32559420857, 32559124993, 32558229941, 32556736767, 32554646519, 32551960202, 32548678776, 32544803236, 32540334613,
  32535273812, 32529621693, 32523379208, 32516547262, 32509126770, 32501118768, 32492524078, 32483343475, 32473577745, 32463227712,
  32452294124, 32440777711, 32428679185, 32415999238, 32402738545, 32388897790, 32374477640, 32359478712, 32343901604, 32327746926,
  32311015269, 32293707265, 32275823467, 32257364313, 32238330284, 32218721843, 32198539977, 32177784653, 32156456306, 32134555350,
  32112082180, 32089037170, 32065420674, 32041233024, 32016474533, 31991145458, 31965246070, 31938776619, 31911737332, 31884128417,
  31855950058, 31827202382, 31797885531, 31767999624, 31737544758, 31706521006, 31674928382, 31642766915, 31610036609, 31576737446,
  31542869384, 31508432356, 31473426272, 31437851016, 31401706408, 31364992282, 31327708449, 31289854691, 31251430767, 31212436408,
  31172871828, 31132737638, 31092033392, 31050758701, 31008913061, 30966495939, 30923506862, 30879945236, 30835810438, 30791102367,
  30745820333, 30699963615, 30653531459, 30606523078, 30558937651, 30510774324, 30462032308, 30412710676, 30362808467, 30312324683,
  30261258391, 30209608517, 30157373945, 30104553630, 30051146375, 29997151276, 29942567162, 29887392705, 29831626532, 29775267224,
  29718313314, 29660763410, 29602615946, 29543869307, 29484521826, 29424571781, 29364017527, 29302857230, 29241088997, 29178710877,
  29115721055, 29052117558, 28987898043, 28923060418, 28857602447, 28791521693, 28724815882, 28657482404, 28589518870, 28520922472,
  28451690542, 28381820259, 28311308698, 28240152857, 28168349612, 28095895708, 28022787798, 27949022418, 27874595981, 27799504782,
  27723744951, 27647312615, 27570203603, 27492413582, 27413938048, 27334772317, 27254911508, 27174350537, 27093084096, 27011106643,
  26928412381, 26844995304, 26760849024, 26675966829, 26590341655, 26503966051, 26416832139, 26328931570, 26240255470, 26150794399,
  26060538208, 25969475984, 25877595930, 25784885210, 25691329761, 25596914008, 25501620519, 25405429475, 25308317036, 25210820232,
  25112937359, 25014666685, 24916006470, 24817016553, 24717724180, 24618034930, 24517946999, 24417454300, 24316559257, 24215260011,
  24113554681, 24011441368, 23908913764, 23805974320, 23702621075, 23598852048, 23494665236, 23390054095, 23285011995, 23179545978,
  23073663171, 22967342963, 22860578495, 22753386314, 22645759529, 22537700679, 22429231453, 22320316076, 22210947404, 22101127929,
  21990865078, 21880146646, 21768970203, 21657333281, 21545233402, 21432668046, 21319639768, 21206146018, 21092179043, 20977736187,
  20862820038, 20747427907, 20631567715, 20515226079, 20398384013, 20281049455, 20163219522, 20044984906, 19926171305, 19806859001,
  19687044979, 19566726184, 19445899517, 19324561837, 19202709959, 19080340654, 18957444743, 18834024811, 18710077486, 18585599347,
  18460586923, 18335036692, 18208938887, 18082296078, 17955104579, 17827360661, 17699060511, 17570193804, 17440763094, 17310764414,
  17180193703, 17049046849, 16917319673, 16785007926, 16652107288, 16518606440, 16384507850, 16249806975, 16114499191, 15978579793,
  15842043994, 15704974695, 15567440269, 15429259371, 15290441609, 15150966697, 15010829129, 14870038686, 14728574274, 14586430093,
  14443695253, 14300268555, 14156143811, 14011314738, 13865774891, 13719517707, 13572536501, 13424841562, 13276408720, 13127230844,
  12977300610, 12826628564, 12675189017, 12522974169, 12369994719, 12216223718, 12061710350, 11906407745, 11750287636, 11593341006,
  11435558566, 11276930808, 11117468829, 10957141705, 10795939141, 10633850582, 10470865134, 10306994092, 10142203428, 9976481269,
  9809815409, 9642227573, 9473688592, 9304133065, 9133601520, 8962067464, 8789493760, 8615906245, 8441244735, 8265544629,
  8088731505, 7910826537, 7731800904, 7551633752, 7370309140, 7187802760, 7004089099, 6819149221, 6632959451, 6445495247,
  6256732837, 6066639861, 5875212230, 5682394557, 5488154951, 5292459787, 5095273261, 4896557099, 4696271437, 4494372627,
  4290815141, 4085549528, 3878534215, 3669697198, 3458976521, 3246304976, 3031608837, 2814807178, 2595811298, 2374522310,
  2150834263, 1924615586, 1695724716, 1463998783, 1229247179, 991245951, 749721289, 504337833, 254667955, 0]

private def c172_out : List Nat :=
[0, 196008764, 391425557, 586250367, 780483181, 974123986, 1167172771, 1359629525, 1551494236, 1742766894,
  1933447489, 2123536011, 2313032452, 2501936802, 2690249053, 2877969198, 3065097230, 3251633143, 3437576931, 3622928588,
  3807688110, 3991855493, 4175430733, 4358413828, 4540804776, 4722603575, 4903810225, 5084424725, 5264447076, 5443877280,
  5622715338, 5800961253, 5978615029, 6155676669, 6332146178, 6508023562, 6683308826, 6858001978, 7032103024, 7205611974,
  7378528835, 7550853618, 7722586332, 7893726989, 8064275600, 8234232177, 8403596733, 8572369281, 8740549836, 8908138412,
  9075135024, 9241539688, 9407352421, 9572573240, 9737202162, 9901239205, 10064684388, 10227537730, 10389799251, 10551468971,
  10712546911, 10873033092, 11032927535, 11192230262, 11350941296, 11509060660, 11666588377, 11823524471, 11979868965, 12135621884,
  12290783252, 12445353093, 12599331433, 12752718297, 12905513709, 13057717695, 13209330281, 13360351492, 13510781353, 13660619890,
  13809867128, 13958523092, 14106587807, 14254061298, 14400943590, 14547234707, 14692934673, 14838043512, 14982561248, 15126487903,
  15269823500, 15412568061, 15554721607, 15696284158, 15837255735, 15977636357, 16117426042, 16256624809, 16395232673, 16533249651,
  16670675757, 16807511005, 16943755407, 17079408974, 17214471717, 17348943644, 17482824762, 17616115077, 17748814593, 17880923312,
  18012441235, 18143368361, 18273704687, 18403450207, 18532604915, 18661168802, 18789141855, 18916524061, 19043315404, 19169515865,
  19295125422, 19420144051, 19544571724, 19668408411, 19791654078, 19914308689, 20036372203, 20157844577, 20278725762, 20399015708,
  20518714358, 20637821653, 20756337529, 20874261917, 20991594743, 21108335928, 21224485389, 21340043035, 21455008772, 21569382497,
  21683164103, 21796353474, 21908950489, 22020955018, 22132366923, 22243186057, 22353412264, 22463045398, 22572085320, 22680531900,
  22788385016, 22895644558, 23002310425, 23108382525, 23213860774, 23318745095, 23423035417, 23526731679, 23629833824, 23732341804,
  23834255578, 23935575109, 24036300370, 24136431337, 24235967995, 24334910333, 24433258347, 24531012038, 24628171413, 24724736485,
  24820707271, 24916083794, 25010866082, 25105054167, 25198648089, 25291647891, 25384053621, 25475865331, 25567083077, 25657706920,
  25747736925, 25837173159, 25926015694, 26014264606, 26101919973, 26188981878, 26275450406, 26361325646, 26446607688, 26531296627,
  26615392561, 26698895590, 26781805815, 26864123341, 26945848274, 27026980726, 27107520807, 27187468630, 27266824309, 27345587959,
  27423759699, 27501339647, 27578327922, 27654724646, 27730529941, 27805743930, 27880366736, 27954398484, 28027839298, 28100689302,
  28172948622, 28244617383, 28315695710, 28386183728, 28456081561, 28525389333, 28594107168, 28662235188, 28729773515, 28796722270,
  28863081573, 28928851542, 28994032295, 29058623947, 29122626612, 29186040402, 29248865427, 29311101795, 29372749613, 29433808986,
  29494280025, 29554162835, 29613457520, 29672164180, 29730282911, 29787813806, 29844756954, 29901112439, 29956880346, 30012060753,
  30066653735, 30120659361, 30174077697, 30226908801, 30279152728, 30330809528, 30381879244, 30432361914, 30482257570, 30531566238,
  30580287937, 30628422681, 30675970477, 30722931325, 30769305220, 30815092150, 30860292095, 30904905028, 30948930913, 30992369706,
  31035221355, 31077485800, 31119162972, 31160252791, 31200755169, 31240670008, 31279997201, 31318736630, 31356888166, 31394451671,
  31431426996, 31467813979, 31503612447, 31538822214, 31573443083, 31607474843, 31640917271, 31673770129, 31706033166, 31737706116,
  31768788698, 31799280617, 31829181560, 31858491200, 31887209191, 31915335171, 31942868760, 31969809558, 31996157146, 32021911087,
  32047070921, 32071636169, 32095606328, 32118980873, 32141759253, 32163940894, 32185525194, 32206511525, 32226899229, 32246687619,
  32265875978, 32284463554, 32302449561, 32319833178, 32336613544, 32352789757, 32368360872, 32383325899, 32397683797, 32411433474,
  32424573779, 32437103501, 32449021360, 32460326002, 32471015990, 32481089795, 32490545781, 32499382184, 32507600370, 32515201690,
  32522187475, 32528559039, 32534318036, 32539466269, 32544004982, 32547935401, 32551258709, 32553976096, 32556088735, 32557597781,
  32558504372, 32558809601, 32558514570, 32557620364, 32556128048, 32554038671, 32551353237, 32548072707, 32544198075, 32539730372,
  32534670503, 32529019329, 32522777800, 32515946822, 32508527310, 32500520299, 32491926612, 32482747024, 32472982320, 32462633324,
  32451700785, 32440185433, 32428087979, 32415409115, 32402149516, 32388309866, 32373890832, 32358893031, 32343317061, 32327163532,
  32310433034, 32293126201, 32275243584, 32256785621, 32237752794, 32218145566, 32197964923, 32177210832, 32155883728, 32133984026,
  32111512120, 32088468384, 32064853172, 32040666816, 32015909629, 31990581868, 31964683804, 31938215686, 31911177742, 31883570179,
  31855393182, 31826646878, 31797331408, 31767446892, 31736993426, 31705971083, 31674379878, 31642219839, 31609490970, 31576193253,
  31542326646, 31507891082, 31472886471, 31437312697, 31401169579, 31364456953, 31327174628, 31289322387, 31250899988, 31211907162,
  31172344124, 31132211485, 31091508798, 31050235675, 31008391611, 30965976073, 30922988588, 30879428563, 30835295374, 30790588920,
  30745308511, 30699453426, 30653022910, 30606016177, 30558432407, 30510270745, 30461530401, 30412210449, 30362309928, 30311827839,
  30260763250, 30209115086, 30156882232, 30104063642, 30050658119, 29996664760, 29942082394, 29886909692, 29831145281, 29774787742,
  29717835609, 29660287488, 29602141815, 29543396974, 29484051297, 29424103063, 29363550627, 29302392155, 29240625754, 29178249473,
  29115261497, 29051659852, 28987442196, 28922606436, 28857150337, 28791071462, 28724367536, 28657035950, 28589074314, 28520479821,
  28451249802, 28381381436, 28310871798, 28239717887, 28167916578, 28095464616, 28022358654, 27948595228, 27874170751, 27799081519,
  27723323661, 27646893304, 27569786276, 27491998245, 27413524707, 27334360978, 27254502176, 27173943218, 27092678796, 27010703368,
  26928011136, 26844596096, 26760451858, 26675571711, 26589948590, 26503575045, 26416443197, 26328544698, 26239870672, 26150411681,
  26060157576, 25969097443, 25877219486, 25784510868, 25690957525, 25596543884, 25501252512, 25405063590, 25307953278, 25210458602,
  25112577856, 25014309309, 24915651221, 24816663431, 24717373185, 24617686062, 24517600259, 24417109687, 24316216771, 24214919652,
  24113216450, 24011105264, 23908579787, 23805642470, 23702291352, 23598524452, 23494339768, 23389730754, 23284690781, 23179226891,
  23073346211, 22967028130, 22860265789, 22753075735, 22645451077, 22537394354, 22428927255, 22320014005, 22210647460, 22100830112,
  21990569388, 21879853083, 21768678767, 21657043972, 21544946220, 21432382991, 21319356840, 21205865217, 21091900369, 20977459640,
  20862545618, 20747155615, 20631297550, 20514958042, 20398118103, 20280785673, 20162957867, 20044725379, 19925913905, 19806603728,
  19686791833, 19566475165, 19445650625, 19324315072, 19202465321, 19080098143, 18957204360, 18833786555, 18709841357, 18585365345,
  18460355049, 18334806945, 18208711268, 18082070586, 17954881214, 17827139423, 17698841400, 17569976820, 17440548238, 17310551685,
  17179983102, 17048838376, 16917113327, 16784803707, 16651905196, 16518406475, 16384310012, 16249611264, 16114305607, 15978388336,
  15841854664, 15704787492, 15567255193, 15429076423, 15290260788, 15150788003, 15010652563, 14869864248, 14728401964, 14586259910,
  14443527198, 14300102627, 14155980010, 14011153064, 13865615344, 13719360287, 13572381208, 13424688396, 13276257681, 13127081933,
  12977153827, 12826483908, 12675046488, 12522833767, 12369856444, 12216087571, 12061576330, 11906275852, 11750157870, 11593213368,
  11435433056, 11276807425, 11117347573, 10957022576, 10795822139, 10633735707, 10470752386, 10306883472, 10142094935, 9976374903,
  9809711170, 9642125461, 9473588608, 9304035208, 9133505791, 8961973862, 8789402285, 8615816897, 8441157514, 8265459535,
  8088648538, 7910745697, 7731722191, 7551557167, 7370234683, 7187730431, 7004018897, 6819081147, 6632893505, 6445431428,
  6256671145, 6066580297, 5875154793, 5682339247, 5488101768, 5292408732, 5095224333, 4896510299, 4696226765, 4494330083,
  4290774724, 4085511238, 3878498052, 3669663162, 3458944612, 3246275194, 3031581182, 2814781650, 2595787897, 2374501037,
  2150815118, 1924598568, 1695709825, 1463986020, 1229236543, 991237442, 749714907, 504333578, 254665827, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 659 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 529 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 106271619 107095430 1000000 tailC_130_1024 529 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 381274673939 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    381274673939 * 823811 ^ 120 ≤ 31 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 31 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 659, (runPrimalTours 659 130 1024 120 (gsInitList180 659)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 659) (b := 130) (epsP := 1024) (s_sub_b := 529) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 106271619) (bp := 107095430) (p := 823811) (q := 1000000)
    (D := 1000000000) (A := 381274673939) (B := 31) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 659 170 44000 8 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 489) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 659 171 44000 5 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 488) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 659 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 487) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 659 172 44000 1 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 487) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 659 172 44000 15 c171_out = c172_out := by
  have ha0 : runPrimalTours 659 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 659 172 44000 15 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 659 172 44000 t c171_out) (show (15 : Nat) = 14 + 1 from rfl)).trans
      ((runPrimalTours_add 659 172 44000 14 1 c171_out).trans
        ((congrArg (runPrimalTours 659 172 44000 1) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 659 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 659 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 196001673 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 659 W14_D_FIN W14_EPS_172 (runCone 659 w14OuterCone c172_out) = 196001673 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 196001673 D24 (3442294 * 3442294) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 659 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 659 659 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 659 659 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 659, (gsSchedUQ24_180 659 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 659 w14OuterStages = (runPrimalTours 659 172 W14_EPS_172 15 (runPrimalTours 659 171 W14_EPS_172 5 (runPrimalTours 659 170 W14_EPS_172 8 (runPrimalTours 659 130 W14_EPS_PRE 120 (gsInitList180 659))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 659 w14OuterStages = (runPrimalTours 659 172 44000 15 (runPrimalTours 659 171 44000 5 (runPrimalTours 659 170 44000 8 (runPrimalTours 659 130 1024 120 (gsInitList180 659))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 659, (runPrimalTours 659 170 44000 8 (runPrimalTours 659 130 1024 120 (gsInitList180 659))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 8 h_stage0_le r hr
  have h2 : ∀ r ≤ 659, (runPrimalTours 659 171 44000 5 (runPrimalTours 659 170 44000 8 (runPrimalTours 659 130 1024 120 (gsInitList180 659)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 15 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 659 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 659) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 659) (le_refl 659)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 659) (le_refl 659)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 196001673 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 659 W14_D_FIN W14_EPS_172
            (runCone 659 w14OuterCone (gsSchedUQ24_180 659 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 659 W14_D_FIN W14_EPS_172 (runCone 659 w14OuterCone c172_out) := hmono_n
      _ = 196001673 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((196001673 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((3442294 * 3442294 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
