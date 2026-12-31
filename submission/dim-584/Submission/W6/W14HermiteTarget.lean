import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 584` Hermite Multiplier (`gamma = 1784801 / 10000 = 178.480100`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 170x6 -> 171x4 -> 172x20` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `173962164` (`gamma_exact = 178.479990 <= 178.480100`).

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
def W14_GAMMA_NUM : Nat := 1784801
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 170 6 W14_EPS_172
  , .primal 171 4 W14_EPS_172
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
[0, 1472592704, 2940133632, 4402622784, 5860060160, 7312445760, 8759779584, 10202061632, 11639291904, 13071470400,
  14498597120, 15920672064, 17337695232, 18749666624, 20156586240, 21558454080, 22955270144, 24347034432, 25733746944, 27115407680,
  28492016640, 29863573824, 31230079232, 32591532864, 33947934720, 35299284800, 36645583104, 37986829632, 39323024384, 40654167360,
  41980258560, 43301297984, 44617285632, 45928221504, 47234105600, 48534937920, 49830718464, 51121447232, 52407124224, 53687749440,
  54963322880, 56233844544, 57499314432, 58759732544, 60015098880, 61265413440, 62510676224, 63750887232, 64986046464, 66216153920,
  67441209600, 68661213504, 69876165632, 71086065984, 72290914560, 73490711360, 74685456384, 75875149632, 77059791104, 78239380800,
  79413918720, 80583404864, 81747839232, 82907221824, 84061552640, 85210831680, 86355058944, 87494234432, 88628358144, 89757430080,
  90881450240, 92000418624, 93114335232, 94223200064, 95327013120, 96425774400, 97519483904, 98608141632, 99691747584, 100770301760,
  101843804160, 102912254784, 103975653632, 105034000704, 106087296000, 107135539520, 108178731264, 109216871232, 110249959424, 111277995840,
  112300980480, 113318913344, 114331794432, 115339623744, 116342401280, 117340127040, 118332801024, 119320423232, 120302993664, 121280512320,
  122252979200, 123220394304, 124182757632, 125140069184, 126092328960, 127039536960, 127981693184, 128918797632, 129850850304, 130777851200,
  131699800320, 132616697664, 133528543232, 134435337024, 135337079040, 136233769280, 137125407744, 138011994432, 138893529344, 139770012480,
  140641443840, 141507823424, 142369151232, 143225427264, 144076651520, 144922824000, 145763944704, 146600013632, 147431030784, 148256996160,
  149077909760, 149893771584, 150704581632, 151510339904, 152311046400, 153106701120, 153897304064, 154682855232, 155463354624, 156238802240,
  157009198080, 157774542144, 158534834432, 159290074944, 160040263680, 160785400640, 161525485824, 162260519232, 162990500864, 163715430720,
  164435308800, 165150135104, 165859909632, 166564632384, 167264303360, 167958922560, 168648489984, 169333005632, 170012469504, 170686881600,
  171356241920, 172020550464, 172679807232, 173334012224, 173983165440, 174627266880, 175266316544, 175900314432, 176529260544, 177153154880,
  177771997440, 178385788224, 178994527232, 179598214464, 180196849920, 180790433600, 181378965504, 181962445632, 182540873984, 183114250560,
  183682575360, 184245848384, 184804069632, 185357239104, 185905356800, 186448422720, 186986436864, 187519399232, 188047309824, 188570168640,
  189087975680, 189600730944, 190108434432, 190611086144, 191108686080, 191601234240, 192088730624, 192571175232, 193048568064, 193520909120,
  193988198400, 194450435904, 194907621632, 195359755584, 195806837760, 196248868160, 196685846784, 197117773632, 197544648704, 197966472000,
  198383243520, 198794963264, 199201631232, 199603247424, 199999811840, 200391324480, 200777785344, 201159194432, 201535551744, 201906857280,
  202273111040, 202634313024, 202990463232, 203341561664, 203687608320, 204028603200, 204364546304, 204695437632, 205021277184, 205342064960,
  205657800960, 205968485184, 206274117632, 206574698304, 206870227200, 207160704320, 207446129664, 207726503232, 208001825024, 208272095040,
  208537313280, 208797479744, 209052594432, 209302657344, 209547668480, 209787627840, 210022535424, 210252391232, 210477195264, 210696947520,
  210911648000, 211121296704, 211325893632, 211525438784, 211719932160, 211909373760, 212093763584, 212273101632, 212447387904, 212616622400,
  212780805120, 212939936064, 213094015232, 213243042624, 213387018240, 213525942080, 213659814144, 213788634432, 213912402944, 214031119680,
  214144784640, 214253397824, 214356959232, 214455468864, 214548926720, 214637332800, 214720687104, 214798989632, 214872240384, 214940439360,
  215003586560, 215061681984, 215114725632, 215162717504, 215205657600, 215243545920, 215276382464, 215304167232, 215326900224, 215344581440,
  215357210880, 215364788544, 215367314432, 215364788544, 215357210880, 215344581440, 215326900224, 215304167232, 215276382464, 215243545920,
  215205657600, 215162717504, 215114725632, 215061681984, 215003586560, 214940439360, 214872240384, 214798989632, 214720687104, 214637332800,
  214548926720, 214455468864, 214356959232, 214253397824, 214144784640, 214031119680, 213912402944, 213788634432, 213659814144, 213525942080,
  213387018240, 213243042624, 213094015232, 212939936064, 212780805120, 212616622400, 212447387904, 212273101632, 212093763584, 211909373760,
  211719932160, 211525438784, 211325893632, 211121296704, 210911648000, 210696947520, 210477195264, 210252391232, 210022535424, 209787627840,
  209547668480, 209302657344, 209052594432, 208797479744, 208537313280, 208272095040, 208001825024, 207726503232, 207446129664, 207160704320,
  206870227200, 206574698304, 206274117632, 205968485184, 205657800960, 205342064960, 205021277184, 204695437632, 204364546304, 204028603200,
  203687608320, 203341561664, 202990463232, 202634313024, 202273111040, 201906857280, 201535551744, 201159194432, 200777785344, 200391324480,
  199999811840, 199603247424, 199201631232, 198794963264, 198383243520, 197966472000, 197544648704, 197117773632, 196685846784, 196248868160,
  195806837760, 195359755584, 194907621632, 194450435904, 193988198400, 193520909120, 193048568064, 192571175232, 192088730624, 191601234240,
  191108686080, 190611086144, 190108434432, 189600730944, 189087975680, 188570168640, 188047309824, 187519399232, 186986436864, 186448422720,
  185905356800, 185357239104, 184804069632, 184245848384, 183682575360, 183114250560, 182540873984, 181962445632, 181378965504, 180790433600,
  180196849920, 179598214464, 178994527232, 178385788224, 177771997440, 177153154880, 176529260544, 175900314432, 175266316544, 174627266880,
  173983165440, 173334012224, 172679807232, 172020550464, 171356241920, 170686881600, 170012469504, 169333005632, 168648489984, 167958922560,
  167264303360, 166564632384, 165859909632, 165150135104, 164435308800, 163715430720, 162990500864, 162260519232, 161525485824, 160785400640,
  160040263680, 159290074944, 158534834432, 157774542144, 157009198080, 156238802240, 155463354624, 154682855232, 153897304064, 153106701120,
  152311046400, 151510339904, 150704581632, 149893771584, 149077909760, 148256996160, 147431030784, 146600013632, 145763944704, 144922824000,
  144076651520, 143225427264, 142369151232, 141507823424, 140641443840, 139770012480, 138893529344, 138011994432, 137125407744, 136233769280,
  135337079040, 134435337024, 133528543232, 132616697664, 131699800320, 130777851200, 129850850304, 128918797632, 127981693184, 127039536960,
  126092328960, 125140069184, 124182757632, 123220394304, 122252979200, 121280512320, 120302993664, 119320423232, 118332801024, 117340127040,
  116342401280, 115339623744, 114331794432, 113318913344, 112300980480, 111277995840, 110249959424, 109216871232, 108178731264, 107135539520,
  106087296000, 105034000704, 103975653632, 102912254784, 101843804160, 100770301760, 99691747584, 98608141632, 97519483904, 96425774400,
  95327013120, 94223200064, 93114335232, 92000418624, 90881450240, 89757430080, 88628358144, 87494234432, 86355058944, 85210831680,
  84061552640, 82907221824, 81747839232, 80583404864, 79413918720, 78239380800, 77059791104, 75875149632, 74685456384, 73490711360,
  72290914560, 71086065984, 69876165632, 68661213504, 67441209600, 66216153920, 64986046464, 63750887232, 62510676224, 61265413440,
  60015098880, 58759732544, 57499314432, 56233844544, 54963322880, 53687749440, 52407124224, 51121447232, 49830718464, 48534937920,
  47234105600, 45928221504, 44617285632, 43301297984, 41980258560, 40654167360, 39323024384, 37986829632, 36645583104, 35299284800,
  33947934720, 32591532864, 31230079232, 29863573824, 28492016640, 27115407680, 25733746944, 24347034432, 22955270144, 21558454080,
  20156586240, 18749666624, 17337695232, 15920672064, 14498597120, 13071470400, 11639291904, 10202061632, 8759779584, 7312445760,
  5860060160, 4402622784, 2940133632, 1472592704, 0]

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
[0, 210711939, 420704296, 629977072, 838530267, 1046363883, 1253477921, 1459872383, 1665547271, 1870502588,
  2074738335, 2278254516, 2481051134, 2683128192, 2884485693, 3085123642, 3285042043, 3484240901, 3682720220, 3880480005,
  4077520262, 4273840996, 4469442213, 4664323918, 4858486119, 5051928821, 5244652032, 5436655758, 5627940006, 5818504784,
  6008350099, 6197475959, 6385882371, 6573569344, 6760536885, 6946785002, 7132313703, 7317122997, 7501212891, 7684583393,
  7867234512, 8049166255, 8230378631, 8410871647, 8590645310, 8769699628, 8948034609, 9125650259, 9302546584, 9478723591,
  9654181286, 9828919674, 10002938760, 10176238548, 10348819042, 10520680245, 10691822160, 10862244788, 11031948131, 11200932188,
  11369196958, 11536742439, 11703568628, 11869675520, 12035063110, 12199731390, 12363680352, 12526909986, 12689420279, 12851211218,
  13012282788, 13172634972, 13332267753, 13491181112, 13649375030, 13806849487, 13963604461, 14119639931, 14274955876, 14429552273,
  14583429099, 14736586333, 14889023951, 15040741932, 15191740253, 15342018892, 15491577828, 15640417040, 15788536507, 15935936209,
  16082616127, 16228576242, 16373816536, 16518336992, 16662137595, 16805218329, 16947579180, 17089220136, 17230141184, 17370342314,
  17509823516, 17648584782, 17786626105, 17923947479, 18060548900, 18196430365, 18331591872, 18466033421, 18599755013, 18732756650,
  18865038336, 18996600077, 19127441881, 19257563756, 19386965712, 19515647760, 19643609914, 19770852189, 19897374600, 20023177166,
  20148259905, 20272622838, 20396265987, 20519189375, 20641393027, 20762876968, 20883641226, 21003685828, 21123010805, 21241616186,
  21359502004, 21476668291, 21593115080, 21708842406, 21823850305, 21938138812, 22051707964, 22164557799, 22276688355, 22388099670,
  22498791784, 22608764736, 22718018565, 22826553311, 22934369015, 23041465716, 23147843454, 23253502268, 23358442198, 23462663283,
  23566165561, 23668949070, 23771013847, 23872359929, 23972987350, 24072896145, 24172086347, 24270557987, 24368311095, 24465345699,
  24561661826, 24657259501, 24752138746, 24846299581, 24939742024, 25032466089, 25124471789, 25215759134, 25306328129, 25396178777,
  25485311076, 25573725022, 25661420606, 25748397815, 25834656630, 25920197029, 26005018985, 26089122464, 26172507428, 26255173831,
  26337121623, 26418350746, 26498861135, 26578652718, 26657725414, 26736079136, 26813713787, 26890629260, 26966825439, 27042302198,
  27117059400, 27191096896, 27264414524, 27337012110, 27408889466, 27480046387, 27550482653, 27620198025, 27689192283, 27757465226,
  27825016669, 27891846443, 27957954396, 28023340391, 28088004312, 28151946054, 28215165526, 28277662652, 28339437370, 28400489631,
  28460819400, 28520426655, 28579311386, 28637473595, 28694913295, 28751630512, 28807625281, 28862897649, 28917447674, 28971275421,
  29024380966, 29076764395, 29128425801, 29179365286, 29229582960, 29279078940, 29327853351, 29375906325, 29423238000, 29469848521,
  29515738039, 29560906709, 29605354692, 29649082154, 29692089265, 29734376200, 29775943136, 29816790255, 29856917746, 29896325812,
  29935014655, 29972984481, 30010235495, 30046767903, 30082581911, 30117677726, 30152055552, 30185715599, 30218658075, 30250883186,
  30282391135, 30313182123, 30343256348, 30372614005, 30401255285, 30429180375, 30456389458, 30482882712, 30508660311, 30533722423,
  30558069210, 30581700828, 30604617427, 30626819153, 30648306146, 30669078536, 30689136446, 30708479989, 30727109269, 30745024382,
  30762225412, 30778712434, 30794485511, 30809544694, 30823890023, 30837521526, 30850439217, 30862643097, 30874133154, 30884909363,
  30894971680, 30904320048, 30912954392, 30920874621, 30928080627, 30934572281, 30940349439, 30945411934, 30949759580, 30953392170,
  30956309475, 30958511244, 30959997201, 30960767046, 30960820453, 30960157070, 30958776517, 30956678387, 30953862241, 30950327612,
  30946073999, 30941100868, 30935407650, 30928993739, 30921858491, 30914001220, 30905421200, 30896117660, 30886089782, 30875336701,
  30863857500, 30851651208, 30838716797, 30825053178, 30810659196, 30795533630, 30779675183, 30763082481, 30745754065, 30727688383,
  30708883784, 30689338507, 30669050671, 30648018259, 30626239101, 30603710853, 30580430961, 30556401547, 30531624779, 30506102705,
  30479837212, 30452830232, 30425083661, 30396600078, 30367380701, 30337427357, 30306741835, 30275325887, 30243181228, 30210309536,
  30176712450, 30142391573, 30107348425, 30071584533, 30035101388, 29997900442, 29959983111, 29921350770, 29882004711, 29841946235,
  29801176604, 29759697043, 29717508736, 29674612781, 29631010286, 29586702321, 29541689915, 29495974058, 29449555701, 29402435754,
  29354615088, 29306094479, 29256874717, 29206956551, 29156340688, 29105027794, 29053018493, 29000314042, 28946916213, 28892825372,
  28838041954, 28782566236, 28726398449, 28669538899, 28611987727, 28553745029, 28494811584, 28435187388, 28374872389, 28313866487,
  28252169534, 28189781332, 28126701633, 28062930271, 27998466895, 27933311101, 27867462433, 27800920520, 27733684795, 27665754636,
  27597129509, 27527808675, 27457791781, 27387078116, 27315666756, 27243556715, 27170746944, 27097236329, 27023023850, 26948108256,
  26872488228, 26796162375, 26719129233, 26641387438, 26562935372, 26483771341, 26403893568, 26323300458, 26241990205, 26159960512,
  26077209413, 25993734753, 25909534108, 25824605271, 25738945591, 25652552708, 25565423708, 25477555864, 25388946248, 25299591793,
  25209489335, 25118635546, 25027026929, 24934659867, 24841530591, 24747635171, 24652969526, 24557529356, 24461310365, 24364307863,
  24266516952, 24167932513, 24068549192, 23968361383, 23867363215, 23765548529, 23662910864, 23559443428, 23455139163, 23349990512,
  23243989502, 23137127705, 23029396192, 22920785482, 22811285487, 22700885439, 22589573839, 22477338270, 22364165326, 22250040456,
  22134947764, 22018869763, 21901787011, 21783677665, 21664516815, 21544274763, 21423557063, 21302371637, 21180705106, 21058538485,
  20935879717, 20812725920, 20689167790, 20565031026, 20440395914, 20315259443, 20189618560, 20063470169, 19936811132, 19809638268,
  19681948350, 19553732204, 19424992417, 19295725620, 19165928397, 19035597280, 18904728749, 18773313043, 18641352734, 18508844140,
  18375783536, 18242167114, 18107984552, 17973238409, 17837924721, 17702039432, 17565578434, 17428537552, 17290912543, 17152699090,
  17013885879, 16874475384, 16734463066, 16593844306, 16452614404, 16310768579, 16168389737, 16025546256, 15882056797, 15737930973,
  15593148505, 15447703893, 15301606924, 15154836510, 15007386857, 14859347083, 14710615994, 14561187411, 14411055056, 14260212493,
  14108653166, 13956370397, 13803374484, 13649641265, 13495163618, 13339934227, 13183963646, 13027226196, 12869714087, 12711438026,
  12552371076, 12392562430, 12231965229, 12070551218, 11908311391, 11745236470, 11581316959, 11416563968, 11250946586, 11084454531,
  10917077263, 10748803901, 10579645757, 10409568816, 10238561223, 10066610789, 9893739256, 9719917474, 9545080060, 9369267562,
  9192453508, 9014600783, 8835735246, 8655796737, 8474820680, 8292732679, 8109553936, 7925255659, 7739817026, 7553222126,
  7365446686, 7176465229, 6986258857, 6794803936, 6602075967, 6408051225, 6212697399, 6016010452, 5817935055, 5618439378,
  5417489862, 5215050774, 5011083919, 4805549518, 4598404015, 4389601985, 4179094089, 3966838881, 3752764497, 3536809138,
  3318905777, 3098980891, 2876953791, 2652736051, 2426229111, 2197327409, 1965899851, 1731805473, 1494882171, 1254940361,
  1011757521, 765061991, 514521992, 259717059, 0]

private def eVec130 : List Nat :=
[0, 7580369, 15141081, 22681955, 30202814, 37703481, 45183780, 52643536, 60082576, 67500728,
  74897818, 82273678, 89628138, 96961029, 104272184, 111561438, 118828625, 126073582, 133296146, 140496155,
  147673448, 154827867, 161959252, 169067448, 176152296, 183213644, 190251336, 197265219, 204255144, 211220957,
  218162512, 225079658, 231972249, 238840139, 245683182, 252501236, 259294157, 266061804, 272804036, 279520714,
  286211700, 292876857, 299516049, 306129140, 312715998, 319276489, 325810483, 332317848, 338798456, 345252179,
  351678889, 358078461, 364450770, 370795692, 377113106, 383402889, 389664921, 395899084, 402105259, 408283329,
  414433179, 420554693, 426647759, 432712264, 438748097, 444755147, 450733306, 456682465, 462602517, 468493357,
  474354881, 480186984, 485989564, 491762519, 497505751, 503219160, 508902648, 514556118, 520179475, 525772625,
  531335474, 536867931, 542369904, 547841305, 553282044, 558692035, 564071191, 569419427, 574736660, 580022808,
  585277788, 590501521, 595693928, 600854932, 605984455, 611082422, 616148760, 621183395, 626186256, 631157272,
  636096373, 641003492, 645878562, 650721516, 655532291, 660310823, 665057050, 669770911, 674452346, 679101296,
  683717704, 688301514, 692852671, 697371120, 701856810, 706309688, 710729704, 715116810, 719470956, 723792096,
  728080185, 732335177, 736557030, 740745701, 744901149, 749023333, 753112216, 757167759, 761189926, 765178681,
  769133989, 773055819, 776944136, 780798912, 784620114, 788407716, 792161688, 795882004, 799568639, 803221569,
  806840769, 810426217, 813977892, 817495774, 820979844, 824430083, 827846474, 831229002, 834577650, 837892406,
  841173256, 844420189, 847633192, 850812257, 853957374, 857068535, 860145733, 863188962, 866198218, 869173495,
  872114792, 875022105, 877895433, 880734777, 883540136, 886311513, 889048910, 891752330, 894421778, 897057259,
  899658779, 902226345, 904759964, 907259647, 909725402, 912157240, 914555173, 916919212, 919249371, 921545664,
  923808105, 926036710, 928231496, 930392480, 932519680, 934613115, 936672804, 938698768, 940691029, 942649607,
  944574527, 946465811, 948323485, 950147572, 951938099, 953695093, 955418581, 957108590, 958765151, 960388294,
  961978053, 963534460, 965057553, 966547367, 968003941, 969427316, 970817531, 972174629, 973498655, 974789653,
  976047669, 977272752, 978464949, 979624311, 980750889, 981844735, 982905902, 983934446, 984930422, 985893886,
  986824896, 987723511, 988589791, 989423797, 990225590, 990995234, 991732791, 992438327, 993111907, 993753598,
  994363466, 994941580, 995488009, 996002822, 996486091, 996937886, 997358280, 997747345, 998105156, 998431786,
  998727310, 998991805, 999225347, 999428012, 999599879, 999741026, 999851531, 999931475, 999980938, 1000000000,
  999988743, 999947248, 999875597, 999773875, 999642164, 999480547, 999289111, 999067938, 998817115, 998536728,
  998226862, 997887604, 997519042, 997121262, 996694353, 996238403, 995753500, 995239733, 994697192, 994125966,
  993526144, 992897819, 992241079, 991556015, 990842720, 990101283, 989331798, 988534355, 987709048, 986855967,
  985975207, 985066859, 984131018, 983167775, 982177225, 981159462, 980114578, 979042668, 977943827, 976818148,
  975665726, 974486655, 973281030, 972048946, 970790499, 969505781, 968194890, 966857921, 965494967, 964106126,
  962691492, 961251160, 959785228, 958293789, 956776940, 955234776, 953667394, 952074888, 950457355, 948814891,
  947147590, 945455550, 943738866, 941997633, 940231948, 938441905, 936627602, 934789133, 932926595, 931040082,
  929129691, 927195516, 925237654, 923256200, 921251249, 919222896, 917171236, 915096450, 912998714, 910878205,
  908735099, 906569569, 904381787, 902171926, 899940154, 897686641, 895411553, 893115057, 890797317, 888458496,
  886098757, 883718261, 881317167, 878895634, 876453819, 873991877, 871509965, 869008235, 866486840, 863945931,
  861385659, 858806171, 856207617, 853590142, 850953893, 848299013, 845625646, 842933934, 840224019, 837496040,
  834750136, 831986445, 829205104, 826406249, 823590015, 820756534, 817905941, 815038366, 812153939, 809252792,
  806335052, 803400847, 800450303, 797483547, 794500703, 791501895, 788487245, 785456875, 782410907, 779349461,
  776272654, 773180606, 770073434, 766951255, 763814182, 760662332, 757495818, 754314752, 751119247, 747909413,
  744685361, 741447201, 738195040, 734928987, 731649148, 728355629, 725048536, 721727972, 718394043, 715046850,
  711686495, 708313080, 704926705, 701527470, 698115473, 694690814, 691253589, 687803895, 684341828, 680867483,
  677380954, 673882336, 670371721, 666849202, 663314870, 659768815, 656211129, 652641900, 649061218, 645469171,
  641865845, 638251328, 634625706, 630989064, 627341487, 623683059, 620013863, 616333983, 612643501, 608942498,
  605231054, 601509252, 597777169, 594034885, 590282479, 586520028, 582747611, 578965302, 575173179, 571371317,
  567559791, 563738675, 559908043, 556067969, 552218524, 548359781, 544491812, 540614687, 536728477, 532833251,
  528929080, 525016031, 521094174, 517163576, 513224304, 509276425, 505328546, 501380667, 497432788, 493484909,
  489537030, 485589151, 481641272, 477693393, 473745514, 469797635, 465849756, 461901877, 457953998, 454006119,
  450058240, 446110361, 442162482, 438214603, 434266724, 430318845, 426370966, 422423087, 418475208, 414527329,
  410579450, 406631571, 402683692, 398735813, 394787934, 390840055, 386892176, 382944297, 378996418, 375048539,
  371100660, 367152781, 363204902, 359257023, 355309144, 351361265, 347413386, 343465507, 339517628, 335569749,
  331621870, 327673991, 323726112, 319778233, 315830354, 311882475, 307934596, 303986717, 300038838, 296090959,
  292143080, 288195201, 284247322, 280299443, 276351564, 272403685, 268455806, 264507927, 260560048, 256612169,
  252664290, 248716411, 244768532, 240820653, 236872774, 232924895, 228977016, 225029137, 221081258, 217133379,
  213185500, 209237621, 205289742, 201341863, 197393984, 193446105, 189498226, 185550347, 181602468, 177654589,
  173706710, 169758831, 165810952, 161863073, 157915194, 153967315, 150019436, 146071557, 142123678, 138175799,
  134227920, 130280040, 126332160, 122384280, 118436400, 114488520, 110540640, 106592760, 102644880, 98697000,
  94749120, 90801240, 86853360, 82905480, 78957600, 75009720, 71061840, 67113960, 63166080, 59218200,
  55270320, 51322440, 47374560, 43426680, 39478800, 35530920, 31583040, 27635160, 23687280, 19739400,
  15791520, 11843640, 7895760, 3947880, 0]

private def u130 : List Nat :=
[0, 210711940, 420704297, 629977073, 838530268, 1046363884, 1253477922, 1459872384, 1665547272, 1870502589,
  2074738336, 2278254517, 2481051135, 2683128193, 2884485694, 3085123643, 3285042044, 3484240902, 3682720221, 3880480006,
  4077520263, 4273840997, 4469442214, 4664323920, 4858486121, 5051928823, 5244652034, 5436655760, 5627940008, 5818504786,
  6008350101, 6197475961, 6385882373, 6573569346, 6760536887, 6946785004, 7132313705, 7317122999, 7501212893, 7684583395,
  7867234514, 8049166257, 8230378633, 8410871649, 8590645312, 8769699630, 8948034611, 9125650261, 9302546587, 9478723594,
  9654181289, 9828919677, 10002938763, 10176238551, 10348819045, 10520680248, 10691822163, 10862244791, 11031948134, 11200932191,
  11369196961, 11536742442, 11703568631, 11869675523, 12035063113, 12199731393, 12363680355, 12526909989, 12689420282, 12851211221,
  13012282791, 13172634975, 13332267756, 13491181115, 13649375033, 13806849491, 13963604465, 14119639935, 14274955880, 14429552277,
  14583429103, 14736586337, 14889023955, 15040741936, 15191740257, 15342018896, 15491577832, 15640417044, 15788536511, 15935936213,
  16082616131, 16228576246, 16373816540, 16518336996, 16662137599, 16805218333, 16947579184, 17089220140, 17230141188, 17370342318,
  17509823520, 17648584786, 17786626109, 17923947483, 18060548904, 18196430369, 18331591876, 18466033426, 18599755018, 18732756655,
  18865038341, 18996600082, 19127441886, 19257563761, 19386965717, 19515647765, 19643609919, 19770852194, 19897374605, 20023177171,
  20148259910, 20272622843, 20396265992, 20519189380, 20641393032, 20762876973, 20883641231, 21003685833, 21123010810, 21241616191,
  21359502009, 21476668296, 21593115085, 21708842411, 21823850310, 21938138817, 22051707969, 22164557804, 22276688360, 22388099675,
  22498791789, 22608764741, 22718018570, 22826553316, 22934369020, 23041465721, 23147843459, 23253502273, 23358442204, 23462663289,
  23566165567, 23668949076, 23771013853, 23872359935, 23972987356, 24072896151, 24172086353, 24270557993, 24368311101, 24465345705,
  24561661832, 24657259507, 24752138752, 24846299587, 24939742030, 25032466095, 25124471795, 25215759140, 25306328135, 25396178783,
  25485311082, 25573725028, 25661420612, 25748397821, 25834656636, 25920197035, 26005018991, 26089122470, 26172507434, 26255173837,
  26337121629, 26418350752, 26498861141, 26578652724, 26657725420, 26736079142, 26813713793, 26890629266, 26966825445, 27042302204,
  27117059406, 27191096902, 27264414530, 27337012116, 27408889472, 27480046393, 27550482659, 27620198031, 27689192289, 27757465232,
  27825016675, 27891846449, 27957954402, 28023340397, 28088004318, 28151946060, 28215165532, 28277662658, 28339437376, 28400489637,
  28460819406, 28520426661, 28579311392, 28637473601, 28694913301, 28751630518, 28807625287, 28862897655, 28917447680, 28971275427,
  29024380972, 29076764401, 29128425807, 29179365292, 29229582966, 29279078946, 29327853357, 29375906331, 29423238006, 29469848527,
  29515738045, 29560906715, 29605354698, 29649082160, 29692089271, 29734376206, 29775943142, 29816790261, 29856917752, 29896325818,
  29935014661, 29972984487, 30010235501, 30046767909, 30082581917, 30117677732, 30152055558, 30185715605, 30218658081, 30250883192,
  30282391141, 30313182129, 30343256354, 30372614011, 30401255291, 30429180381, 30456389464, 30482882718, 30508660317, 30533722429,
  30558069216, 30581700834, 30604617433, 30626819159, 30648306152, 30669078542, 30689136452, 30708479995, 30727109275, 30745024388,
  30762225418, 30778712440, 30794485517, 30809544700, 30823890029, 30837521532, 30850439223, 30862643103, 30874133160, 30884909369,
  30894971686, 30904320054, 30912954398, 30920874627, 30928080633, 30934572287, 30940349445, 30945411940, 30949759586, 30953392176,
  30956309481, 30958511250, 30959997207, 30960767052, 30960820459, 30960157076, 30958776523, 30956678393, 30953862247, 30950327618,
  30946074005, 30941100874, 30935407656, 30928993745, 30921858497, 30914001226, 30905421206, 30896117666, 30886089788, 30875336707,
  30863857506, 30851651214, 30838716803, 30825053184, 30810659202, 30795533636, 30779675189, 30763082487, 30745754071, 30727688389,
  30708883790, 30689338513, 30669050677, 30648018265, 30626239107, 30603710859, 30580430967, 30556401553, 30531624785, 30506102711,
  30479837218, 30452830238, 30425083667, 30396600084, 30367380707, 30337427363, 30306741841, 30275325893, 30243181234, 30210309542,
  30176712456, 30142391579, 30107348431, 30071584539, 30035101394, 29997900448, 29959983117, 29921350776, 29882004717, 29841946241,
  29801176610, 29759697049, 29717508742, 29674612787, 29631010292, 29586702327, 29541689921, 29495974064, 29449555707, 29402435760,
  29354615094, 29306094484, 29256874722, 29206956556, 29156340693, 29105027799, 29053018498, 29000314047, 28946916218, 28892825377,
  28838041959, 28782566241, 28726398454, 28669538904, 28611987732, 28553745034, 28494811589, 28435187393, 28374872394, 28313866492,
  28252169539, 28189781337, 28126701638, 28062930276, 27998466900, 27933311106, 27867462438, 27800920525, 27733684800, 27665754641,
  27597129514, 27527808680, 27457791786, 27387078121, 27315666761, 27243556720, 27170746949, 27097236334, 27023023855, 26948108261,
  26872488233, 26796162380, 26719129238, 26641387443, 26562935377, 26483771346, 26403893573, 26323300463, 26241990210, 26159960517,
  26077209418, 25993734758, 25909534113, 25824605276, 25738945595, 25652552712, 25565423712, 25477555868, 25388946252, 25299591797,
  25209489339, 25118635550, 25027026933, 24934659871, 24841530595, 24747635175, 24652969530, 24557529360, 24461310369, 24364307867,
  24266516956, 24167932517, 24068549196, 23968361387, 23867363219, 23765548533, 23662910868, 23559443432, 23455139167, 23349990516,
  23243989506, 23137127709, 23029396196, 22920785486, 22811285491, 22700885443, 22589573843, 22477338274, 22364165330, 22250040460,
  22134947768, 22018869767, 21901787015, 21783677669, 21664516819, 21544274767, 21423557067, 21302371641, 21180705109, 21058538488,
  20935879720, 20812725923, 20689167793, 20565031029, 20440395917, 20315259446, 20189618563, 20063470172, 19936811135, 19809638271,
  19681948353, 19553732207, 19424992420, 19295725623, 19165928400, 19035597283, 18904728752, 18773313046, 18641352737, 18508844143,
  18375783539, 18242167117, 18107984555, 17973238412, 17837924724, 17702039435, 17565578437, 17428537555, 17290912546, 17152699093,
  17013885882, 16874475387, 16734463069, 16593844309, 16452614407, 16310768582, 16168389740, 16025546259, 15882056800, 15737930976,
  15593148507, 15447703895, 15301606926, 15154836512, 15007386859, 14859347085, 14710615996, 14561187413, 14411055058, 14260212495,
  14108653168, 13956370399, 13803374486, 13649641267, 13495163620, 13339934229, 13183963648, 13027226198, 12869714089, 12711438028,
  12552371078, 12392562432, 12231965231, 12070551220, 11908311393, 11745236472, 11581316961, 11416563970, 11250946588, 11084454533,
  10917077265, 10748803903, 10579645759, 10409568818, 10238561225, 10066610791, 9893739258, 9719917476, 9545080062, 9369267564,
  9192453510, 9014600785, 8835735247, 8655796738, 8474820681, 8292732680, 8109553937, 7925255660, 7739817027, 7553222127,
  7365446687, 7176465230, 6986258858, 6794803937, 6602075968, 6408051226, 6212697400, 6016010453, 5817935056, 5618439379,
  5417489863, 5215050775, 5011083920, 4805549519, 4598404016, 4389601986, 4179094090, 3966838882, 3752764498, 3536809139,
  3318905778, 3098980892, 2876953792, 2652736052, 2426229112, 2197327410, 1965899852, 1731805474, 1494882172, 1254940362,
  1011757522, 765061992, 514521993, 259717060, 0]

private def c170_out : List Nat :=
[0, 179175625, 357741772, 535698393, 713045441, 889782868, 1065910628, 1241428676, 1416336967, 1590635457,
  1764324103, 1937402862, 2109871692, 2281730551, 2452979398, 2623618192, 2793646893, 2963065461, 3131873856, 3300072039,
  3467659970, 3634637611, 3801004922, 3966761865, 4131908400, 4296444489, 4460370092, 4623685171, 4786389686, 4948483597,
  5109966864, 5270839446, 5431101302, 5590752391, 5749792671, 5908222099, 6066040631, 6223248222, 6379844827, 6535830400,
  6691204893, 6845968258, 7000120444, 7153661401, 7306591076, 7458909414, 7610616360, 7761711856, 7912195843, 8062068259,
  8211329041, 8359978124, 8508015440, 8655440918, 8802254486, 8948456069, 9094045588, 9239022962, 9383388107, 9527140936,
  9670281357, 9812809276, 9954724595, 10096027211, 10236717018, 10376793904, 10516257754, 10655108448, 10793345860, 10930969858,
  11067980306, 11204377061, 11340159974, 11475328888, 11609883639, 11743824056, 11877149960, 12009861161, 12141957480, 12273438748,
  12404304807, 12534555513, 12664190731, 12793210335, 12921614207, 13049402238, 13176574328, 13303130386, 13429070328, 13554394078,
  13679101570, 13803192743, 13926667546, 14049525934, 14171767869, 14293393321, 14414402267, 14534794690, 14654570580, 14773729933,
  14892272753, 15010199048, 15127508833, 15244202131, 15360278969, 15475739380, 15590583403, 15704811083, 15818422468, 15931417612,
  16043796574, 16155559417, 16266706209, 16377237023, 16487151935, 16596451026, 16705134380, 16813202086, 16920654237, 17027490928,
  17133712260, 17239318335, 17344309259, 17448685141, 17552446095, 17655592236, 17758123681, 17860040550, 17961342965, 18062031050,
  18162104932, 18261564740, 18360410603, 18458642654, 18556261026, 18653265853, 18749657272, 18845435420, 18940600435, 19035152456,
  19129091623, 19222418076, 19315131955, 19407233402, 19498722557, 19589599561, 19679864555, 19769517679, 19858559074, 19946988879,
  20034807232, 20122014272, 20208610135, 20294594957, 20379968873, 20464732015, 20548884514, 20632426500, 20715358104, 20797679460,
  20879390699, 20960491950, 21040983339, 21120864988, 21200137017, 21278799542, 21356852675, 21434296527, 21511131205, 21587356813,
  21662973448, 21737981205, 21812380172, 21886170434, 21959352069, 22031925152, 22103889750, 22175245926, 22245993738, 22316133236,
  22385664465, 22454587463, 22522902262, 22590608889, 22657707365, 22724197702, 22790079905, 22855353971, 22920019890, 22984077642,
  23047527200, 23110368528, 23172601580, 23234226301, 23295242628, 23355650486, 23415449791, 23474640449, 23533222354, 23591195392,
  23648559434, 23705314341, 23761459963, 23816996135, 23871922680, 23926239408, 23979946117, 24033042588, 24085528589, 24137403874,
  24188668179, 24239321227, 24289362723, 24338792355, 24387609793, 24435814689, 24483406677, 24530385371, 24576750365, 24622501233,
  24667637526, 24712158773, 24756064479, 24799354126, 24842027169, 24884083037, 24925521131, 24966340823, 25006541455, 25046122337,
  25085082746, 25123421924, 25161139075, 25198233364, 25234703916, 25270549810, 25305770079, 25340363706, 25374329619, 25407666690,
  25440373725, 25472449464, 25503892569, 25534701619, 25564875098, 25594411380, 25623308709, 25651568562, 25679192398, 25706182018,
  25732539374, 25758265851, 25783362814, 25807831586, 25831673495, 25854889851, 25877481945, 25899451049, 25920798390, 25941525204,
  25961632706, 25981122094, 25999994546, 26018251195, 26035893129, 26052921470, 26069337375, 26085141874, 26100335951, 26114920680,
  26128897089, 26142266215, 26155029216, 26167187033, 26178740559, 26189690698, 26200038390, 26209784500, 26218929872, 26227475331,
  26235421683, 26242769714, 26249520220, 26255673978, 26261231715, 26266194137, 26270561962, 26274335888, 26277516656, 26280104922,
  26282101228, 26283506159, 26284320279, 26284544684, 26284179437, 26283225072, 26281682104, 26279551026, 26276832310, 26273526406,
  26269633744, 26265154732, 26260089722, 26254439077, 26248203141, 26241382234, 26233976654, 26225986676, 26217412518, 26208254409,
  26198512558, 26188187148, 26177278340, 26165786234, 26153710942, 26141052555, 26127811137, 26113986729, 26099579346, 26084588979,
  26069015594, 26052859089, 26036119378, 26018796349, 26000889864, 25982399756, 25963325833, 25943668391, 25923428126, 25902604664,
  25881197689, 25859206768, 25836631438, 25813471296, 25789725818, 25765394448, 25740477159, 25714973327, 25688882296, 25662203377,
  25634935847, 25607078949, 25578631891, 25549593947, 25519964251, 25489741902, 25458925960, 25427515553, 25395509664, 25362907234,
  25329707275, 25295908646, 25261510502, 25226511726, 25190911043, 25154707132, 25117898624, 25080484104, 25042462229, 25003831482,
  24964590296, 24924737049, 24884270067, 24843187750, 24801488308, 24759169892, 24716230591, 24672668635, 24628482091, 24583668654,
  24538226270, 24492152741, 24445445665, 24398102804, 24350121581, 24301499642, 24252234209, 24202322644, 24151762155, 24100549846,
  24048682741, 23996157741, 23942971614, 23889121037, 23834602565, 23779412631, 23723547547, 23667003459, 23609776509, 23551862538,
  23493257223, 23433956068, 23373954394, 23313247324, 23251829774, 23189696435, 23126841761, 23063259947, 22998944978, 22933890450,
  22868089634, 22801535443, 22734220400, 22666136596, 22597275645, 22527628629, 22457186061, 22385937734, 22313872669, 22240978994,
  22167243785, 22092652876, 22017190575, 21940839309, 21863579093, 21785385874, 21706804854, 21627834293, 21548534030, 21468931311,
  21388931714, 21308533437, 21227730391, 21146525002, 21064915410, 20982899734, 20900476075, 20817638124, 20734388333, 20650724742,
  20566645368, 20482148210, 20397226723, 20311874276, 20226097913, 20139904760, 20053274205, 19966199391, 19878696864, 19790759733,
  19702390536, 19613610964, 19524385241, 19434706223, 19344576402, 19254003205, 19162974427, 19071487638, 18979540370, 18887130145,
  18794254443, 18700915818, 18607111722, 18512834401, 18418081199, 18322854704, 18227152227, 18130981689, 18034329707, 17937177295,
  17839532391, 17741392112, 17642847150, 17543723202, 17444100552, 17343976184, 17243347042, 17142210029, 17040562003, 16938399779,
  16835720128, 16732513871, 16628783593, 16524525921, 16419737436, 16314414666, 16208554088, 16102145937, 15995192781, 15887690935,
  15779636670, 15671026174, 15561849120, 15452108064, 15341799038, 15230917981, 15119460781, 15007423258, 14894801165, 14781590181,
  14667778986, 14553370050, 14438358828, 14322740698, 14206510954, 14089664809, 13972285164, 13854440392, 13735949148, 13616821040,
  13497035782, 13376587868, 13255487079, 13133712321, 13011257794, 12888212608, 12764475564, 12640040474, 12514901055, 12389050862,
  12262483332, 12135191779, 12007186494, 11878443305, 11748955083, 11618714503, 11487732111, 11355982218, 11223457024, 11090167227,
  10956085880, 10821262166, 10685649214, 10549218759, 10411961783, 10273868997, 10134930893, 9995158568, 9854521097, 9713008186,
  9570609281, 9427313486, 9283132098, 9138031087, 8991998581, 8845022375, 8697124193, 8548274866, 8398408993, 8247567102,
  8095722700, 7942838650, 7788940789, 7633968932, 7477958479, 7320835009, 7162619694, 7003283715, 6842806217, 6681171259,
  6518354533, 6354330526, 6189080302, 6022580186, 5854805635, 5685732879, 5515329557, 5343591580, 5170463560, 4995913607,
  4819908097, 4642411224, 4463384716, 4282788708, 4100579552, 3916711720, 3731135760, 3543810100, 3354662737, 3163631713,
  2970649822, 2775643336, 2578531331, 2379225105, 2177625771, 1973627378, 1767098355, 1557897139, 1345860860, 1130798910,
  912487335, 690652327, 464958525, 234978301, 0]

private def c171_out : List Nat :=
[0, 175504852, 350412943, 524724282, 698438878, 871556741, 1044077881, 1216002307, 1387330030, 1558061059,
  1728195405, 1897733078, 2066674087, 2235018443, 2402766155, 2569917232, 2736471684, 2902429520, 3067790748, 3232555377,
  3396723414, 3560294867, 3723269742, 3885648046, 4047429784, 4208614961, 4369203580, 4529195645, 4688591159, 4847390122,
  5005592535, 5163198397, 5320207706, 5476620459, 5632436651, 5787656276, 5942279327, 6096305796, 6249735671, 6402568941,
  6554805591, 6706445606, 6857488968, 7007935657, 7157785651, 7307038926, 7455695456, 7603755211, 7751218159, 7898084266,
  8044353495, 8190025806, 8335101155, 8479579496, 8623460780, 8766744953, 8909431958, 9051521735, 9193014218, 9333909339,
  9474207025, 9613907197, 9753009774, 9891514667, 10029421784, 10166731026, 10303442289, 10439555463, 10575070432, 10709987071,
  10844305251, 10978024832, 11111145669, 11243667607, 11375590480, 11506914134, 11637638422, 11767763207, 11897288363, 12026213774,
  12154539334, 12282264944, 12409390514, 12535915960, 12661841208, 12787166190, 12911890845, 13036015120, 13159538969, 13282462353,
  13404785239, 13526507601, 13647629420, 13768150682, 13888071380, 14007391513, 14126111085, 14244230106, 14361748593, 14478666566,
  14594984052, 14710701084, 14825817700, 14940333942, 15054249857, 15167565497, 15280280919, 15392396182, 15503911351, 15614826495,
  15725141686, 15834856999, 15943972515, 16052488317, 16160404491, 16267721127, 16374438317, 16480556158, 16586074750, 16690994193,
  16795314592, 16899036053, 17002158688, 17104682607, 17206607924, 17307934754, 17408663214, 17508793422, 17608325499, 17707259567,
  17805595749, 17903334169, 18000474953, 18097018226, 18192964116, 18288312750, 18383064256, 18477218763, 18570776399, 18663737293,
  18756101574, 18847869371, 18939040812, 19029616025, 19119595137, 19208978275, 19297765565, 19385957131, 19473553098, 19560553588,
  19646958722, 19732768620, 19817983399, 19902603176, 19986628065, 20070058178, 20152893628, 20235134531, 20316781000, 20397833145,
  20478291073, 20558154887, 20637424687, 20716100569, 20794182625, 20871670946, 20948565618, 21024866724, 21100574341, 21175688541,
  21250209391, 21324136953, 21397471285, 21470212438, 21542360458, 21613915384, 21684877251, 21755246087, 21825021913, 21894204744,
  21962794589, 22030791450, 22098195324, 22165006199, 22231224057, 22296848870, 22361880602, 22426319210, 22490164641, 22553416835,
  22616075720, 22678141217, 22739613236, 22800491679, 22860776435, 22920467384, 22979564396, 23038067330, 23095976032, 23153290337,
  23210010069, 23266135037, 23321665039, 23376599858, 23430939266, 23484683018, 23537830857, 23590382509, 23642337686, 23693696084,
  23744457381, 23794621240, 23844187306, 23893155205, 23941524544, 23989294912, 24036465877, 24083036986, 24129007766, 24174377720,
  24219146329, 24263313049, 24306877309, 24349838514, 24392196040, 24433949235, 24475097416, 24515639870, 24555575849, 24594904572,
  24633625219, 24671736933, 24709238815, 24746129923, 24782409267, 24818075809, 24853128457, 24887566060, 24921387407, 24954591216,
  24987176132, 25019140716, 25050483435, 25081202648, 25111296584, 25140766642, 25169614202, 25197840627, 25225447621, 25252437037,
  25278810166, 25304568281, 25329712612, 25354244394, 25378164847, 25401475170, 25424176546, 25446270113, 25467757017, 25488638386,
  25508915329, 25528588938, 25547660260, 25566130297, 25584000086, 25601270699, 25617943083, 25634018138, 25649496857, 25664380185,
  25678669077, 25692364609, 25705467642, 25717978991, 25729899479, 25741229969, 25751971247, 25762124080, 25771689216, 25780667385,
  25789059297, 25796865674, 25804087218, 25810724581, 25816778397, 25822249310, 25827137946, 25831444973, 25835170976, 25838316427,
  25840881841, 25842867712, 25844275064, 25845103894, 25845354668, 25845027833, 25844123815, 25842643019, 25840585830, 25837952611,
  25834743705, 25830959399, 25826599994, 25821665769, 25816156981, 25810073865, 25803416635, 25796185447, 25788380469, 25780001849,
  25771049710, 25761524154, 25751425220, 25740752964, 25729507417, 25717688586, 25705296455, 25692330982, 25678792102, 25664679724,
  25649993692, 25634733865, 25618900077, 25602492134, 25585509818, 25567952883, 25549821570, 25531116517, 25511837299, 25491983550,
  25471554786, 25450550494, 25428970223, 25406813399, 25384079419, 25360768204, 25336879083, 25312411354, 25287364282, 25261737098,
  25235528999, 25208739149, 25181366776, 25153410971, 25124870789, 25095745248, 25066033433, 25035734284, 25004846702, 24973369657,
  24941301967, 24908642744, 24875390833, 24841544918, 24807103640, 24772065593, 24736429324, 24700193452, 24663356424, 24625916637,
  24587872434, 24549222104, 24509964013, 24470096338, 24429617196, 24388524644, 24346816878, 24304491933, 24261547474, 24217981416,
  24173791531, 24128975388, 24083530720, 24037454922, 23990745611, 23943399984, 23895415376, 23846788970, 23797517844, 23747599000,
  23697029314, 23645805533, 23593924311, 23541382183, 23488175561, 23434300739, 23379753844, 23324531001, 23268628034, 23212040605,
  23154764205, 23096794141, 23038125525, 22978753263, 22918672036, 22857876291, 22796360217, 22734117795, 22671142619, 22607427958,
  22542966728, 22477751456, 22411774238, 22345026698, 22277499931, 22209184465, 22140070112, 22070145918, 21999400039, 21927819586,
  21855390437, 21782096949, 21707921611, 21632844514, 21556841702, 21480452820, 21403676137, 21326509913, 21249013987, 21171215605,
  21093020346, 21014426407, 20935427699, 20856026647, 20776221392, 20696010054, 20615390732, 20534357119, 20452911666, 20371052412,
  20288777376, 20206084556, 20122967406, 20039419297, 19955447271, 19871058455, 19786232238, 19700961761, 19615263571, 19529130777,
  19442565918, 19355590684, 19268169298, 19180294617, 19091969133, 19003200273, 18913975832, 18824293381, 18734150450, 18643544562,
  18552473197, 18460938910, 18368939152, 18276466169, 18183517305, 18090095147, 17996197008, 17901830807, 17806983163, 17711635088,
  17615794522, 17519458580, 17422717956, 17325398346, 17227580033, 17129260003, 17030435199, 16931102523, 16831258835, 16730900949,
  16630025635, 16528623716, 16426697775, 16324244441, 16221260293, 16117741861, 16013685621, 15909081808, 15803932990, 15698235482,
  15591985555, 15485179396, 15377806680, 15269869962, 15161365273, 15052288554, 14942635692, 14832402507, 14721584751, 14610178104,
  14498171247, 14385566648, 14272359764, 14158545971, 14044120564, 13929078756, 13813503449, 13697463014, 13580776108, 13463452337,
  13345471417, 13226827841, 13107531390, 12987560970, 12866910781, 12745669933, 12623737226, 12501106474, 12377771392, 12253725536,
  12128962343, 12003475128, 11877274180, 11750335329, 11622651445, 11494215203, 11365037148, 11235091592, 11104370735, 10972885276,
  10840608267, 10707588890, 10573780276, 10439154158, 10303701520, 10167413072, 10030279305, 9892311317, 9753478184, 9613769611,
  9473175043, 9331683586, 9189306536, 9046009863, 8901781695, 8756609827, 8610515982, 8463470993, 8315409458, 8166371905,
  8016331840, 7865252127, 7713158603, 7559991084, 7405784969, 7250465836, 7094054859, 6936523217, 6777850057, 6618019437,
  6457007049, 6294787379, 6131341493, 5966645715, 5800675502, 5633407083, 5464808099, 5294874460, 5123550778, 4950805163,
  4776603991, 4600911456, 4423689286, 4244897616, 4064492798, 3882429304, 3698657682, 3513136360, 3325793334, 3136566648,
  2945389094, 2752186946, 2556879278, 2359377389, 2159582393, 1957388338, 1752663652, 1545266774, 1335034833, 1121777221,
  905269984, 685239313, 461349849, 233173963, 0]

private def c172_m0 : List Nat :=
[0, 173965961, 347340574, 520123864, 692315856, 863916576, 1034926050, 1205344302, 1375171357, 1544407240,
  1713051975, 1881105586, 2048568097, 2215439532, 2381719913, 2547409263, 2712507604, 2877014957, 3040931343, 3204256782,
  3366991293, 3529134895, 3690687605, 3851649440, 4012020416, 4171800547, 4330989847, 4489588328, 4647596002, 4805012879,
  4961838967, 5118074273, 5273718803, 5428772562, 5583235551, 5737107771, 5890389221, 6043079898, 6195179798, 6346688912,
  6497607232, 6647934746, 6797671441, 6946817299, 7095372302, 7243336429, 7390709655, 7537491952, 7683683290, 7829283636,
  7974292953, 8118711200, 8262538334, 8405774307, 8548419067, 8690472559, 8831934724, 8972805496, 9113084807, 9252772584,
  9391868747, 9530373213, 9668285891, 9805606687, 9942335498, 10078472217, 10214016729, 10348968911, 10483328634, 10617095760,
  10750270143, 10882851626, 11014840062, 11146235313, 11277037249, 11407245749, 11536860701, 11665882006, 11794309571, 11922143311,
  12049383150, 12176029017, 12302080850, 12427538594, 12552402200, 12676671626, 12800346836, 12923427802, 13045914501, 13167806918,
  13289105042, 13409808868, 13529918398, 13649433639, 13768354603, 13886681307, 14004413774, 14121552033, 14238096116, 14354046062,
  14469401914, 14584163721, 14698331534, 14811905409, 14924885407, 15037271593, 15149064035, 15260262804, 15370867976, 15480879629,
  15590297846, 15699122712, 15807354315, 15914992747, 16022038102, 16128490477, 16234349972, 16339616690, 16444290734, 16548372211,
  16651861232, 16754757908, 16857062351, 16958774676, 17059894998, 17160423435, 17260360105, 17359705128, 17458458625, 17556620718,
  17654191530, 17751171185, 17847559806, 17943357518, 18038564446, 18133180715, 18227206449, 18320641774, 18413486815, 18505741696,
  18597406541, 18688481473, 18778966615, 18868862088, 18958168014, 19046884512, 19135011701, 19222549698, 19309498618, 19395858575,
  19481629682, 19566812048, 19651405781, 19735410988, 19818827775, 19901656251, 19983896522, 20065548692, 20146612861, 20227089125,
  20306977576, 20386278304, 20464991393, 20543116927, 20620654985, 20697605641, 20773968965, 20849745021, 20924933869, 20999535564,
  21073550154, 21146977684, 21219818191, 21292071706, 21363738256, 21434817861, 21505310534, 21575216281, 21644535103, 21713266995,
  21781411944, 21848969931, 21915940928, 21982324900, 22048121802, 22113331583, 22177954182, 22241989530, 22305437547, 22368298145,
  22430571227, 22492256685, 22553354400, 22613864245, 22673786080, 22733119757, 22791865113, 22850021976, 22907590160, 22964569467,
  23020959687, 23076760596, 23131971957, 23186593518, 23240625013, 23294066162, 23346916668, 23399176220, 23450844490, 23501921132,
  23552405784, 23602298065, 23651597576, 23700303898, 23748416593, 23795935203, 23842859247, 23889188223, 23934921605, 23980058843,
  24024599362, 24068542560, 24111887809, 24154634451, 24196781800, 24238329137, 24279275711, 24319620737, 24359363392, 24398502815,
  24437038105, 24474968318, 24512292462, 24549009497, 24585118330, 24620617811, 24655506728, 24689783801, 24723447676, 24756496917,
  24788929994, 24820745272, 24851940985, 24882518500, 24912479168, 24941824319, 24970555268, 24998673669, 25026181325, 25053079479,
  25079369356, 25105052140, 25130129022, 25154601174, 25178469750, 25201735889, 25224400684, 25246465236, 25267930630, 25288797932,
  25309068190, 25328742408, 25347821546, 25366306599, 25384198598, 25401498448, 25418207009, 25434325232, 25449854022, 25464794294,
  25479147084, 25492913214, 25506093459, 25518688604, 25530699473, 25542126815, 25552971359, 25563233816, 25572914879, 25582015222,
  25590535530, 25598476469, 25605838656, 25612622689, 25618829178, 25624458713, 25629511927, 25633989372, 25637891486, 25641218751,
  25643971628, 25646151104, 25647757147, 25648790192, 25649250652, 25649138922, 25648455376, 25647200367, 25645374229, 25642977273,
  25640009757, 25636471951, 25632364105, 25627686446, 25622439182, 25616622497, 25610236518, 25603281386, 25595757220, 25587664117,
  25579002151, 25569771335, 25559971698, 25549603244, 25538665954, 25527159787, 25515084675, 25502440528, 25489227230, 25475444601,
  25461092475, 25446170662, 25430678946, 25414617084, 25397984807, 25380782330, 25363010263, 25344668160, 25325755632, 25306272175,
  25286217255, 25265590399, 25244391014, 25222618477, 25200272686, 25177352951, 25153858550, 25129788730, 25105142704, 25079919651,
  25054118717, 25027739112, 25000779910, 24973240149, 24945118831, 24916415023, 24887127650, 24857255598, 24826797820, 24795753120,
  24764120593, 24731899069, 24699087220, 24665683672, 24631687005, 24597095754, 24561908525, 24526123754, 24489739825, 24452755070,
  24415167767, 24376976271, 24338178749, 24298773308, 24258757995, 24218130997, 24176890339, 24135033680, 24092558926, 24049463842,
  24005745990, 23961403097, 23916432552, 23870831967, 23824598533, 23777729582, 23730222293, 23682073741, 23633280924, 23583840718,
  23533749867, 23483005025, 23431602727, 23379539387, 23326811300, 23273414594, 23219345398, 23164599540, 23109172687, 23053060335,
  22996257799, 22938760199, 22880562451, 22821659246, 22762045043, 22701714044, 22640660245, 22578877256, 22516358365, 22453096508,
  22389084234, 22324313665, 22258776452, 22192463720, 22125366031, 22057473235, 21988774418, 21919257784, 21848910497, 21777718492,
  21705666196, 21632736176, 21558908613, 21484159668, 21409026358, 21333506978, 21257599797, 21181303075, 21104676651, 21027747771,
  20950422014, 20872697577, 20794568371, 20716036821, 20637101068, 20557759232, 20478009412, 20397845301, 20317269350, 20236279598,
  20154874064, 20073050746, 19990803098, 19908124491, 19825021967, 19741502653, 19657545938, 19573144963, 19488316275, 19403052983,
  19317357626, 19231251894, 19144700011, 19057694832, 18970238850, 18882339492, 18793984553, 18705171604, 18615898175, 18526161789,
  18435959926, 18345295141, 18254164885, 18162561404, 18070482042, 17977929386, 17884900749, 17791404050, 17697425908, 17602947335,
  17507976271, 17412509831, 17316638709, 17220188601, 17123239790, 17025789262, 16927833960, 16829370786, 16730396600, 16630908216,
  16530902404, 16430369987, 16329313548, 16227729716, 16125615070, 16022966140, 15919779402, 15816045091, 15711765775, 15606937769,
  15501557344, 15395620687, 15289117473, 15182050257, 15074415070, 14966207853, 14857424493, 14748060810, 14638112556, 14527575411,
  14416438056, 14304702959, 14192365577, 14079421286, 13965865381, 13851693075, 13736987270, 13621816337, 13505998933, 13389544664,
  13272433246, 13154659172, 13036232223, 12917131305, 12797350618, 12676979272, 12555916067, 12434154817, 12311689237, 12188512883,
  12064619192, 11940001479, 11814670033, 11688600684, 11561786302, 11434219562, 11305911010, 11176834956, 11046983601, 10916367644,
  10784960137, 10652810262, 10519871150, 10386114534, 10251531398, 10116112452, 9979848187, 9842749701, 9704786070, 9565946999,
  9426221933, 9285599978, 9144092430, 9001665259, 8858306593, 8714004227, 8568779885, 8422604398, 8275412365, 8127244314,
  7978073751, 7827863541, 7676639519, 7524341502, 7371004889, 7216555258, 7061013783, 6904351643, 6746547985, 6587586867,
  6427443981, 6266093813, 6103517429, 5939691153, 5774590442, 5608191525, 5440462043, 5271397906, 5100943726, 4929067613,
  4755735943, 4580912910, 4404560242, 4226638074, 4047102758, 3865908766, 3683006646, 3498354826, 3311881302, 3123524118,
  2933216066, 2740883420, 2546445254, 2349812867, 2150887373, 1949562820, 1745707636, 1539180260, 1329817821, 1117429711,
  901791976, 682630807, 459610845, 232304461, 0]

private def c172_out : List Nat :=
[0, 173962366, 347333397, 520113117, 692301553, 863898729, 1034904671, 1205319404, 1375142953, 1544375343,
  1713016598, 1881066743, 2048525801, 2215393796, 2381670751, 2547356688, 2712451629, 2876955596, 3040868609, 3204190688,
  3366921853, 3529062123, 3690611515, 3851570045, 4011937730, 4171714584, 4330900621, 4489495854, 4647500293, 4804913949,
  4961736831, 5117968945, 5273610298, 5428660893, 5583120733, 5736989819, 5890268149, 6042955721, 6195052529, 6346558567,
  6497473825, 6647798292, 6797531954, 6946674795, 7095226796, 7243187935, 7390558188, 7537337527, 7683525923, 7829123341,
  7974129745, 8118545095, 8262369347, 8405602453, 8548244362, 8690295018, 8831754362, 8972622329, 9112898851, 9252583853,
  9391677257, 9530178979, 9668088930, 9805407013, 9942133128, 10078267166, 10213809012, 10348758545, 10483115635, 10616880143,
  10750051924, 10882630821, 11014616687, 11146009384, 11276808782, 11407014760, 11536627206, 11665646021, 11794071112, 11921902394,
  12049139791, 12175783233, 12301832657, 12427288007, 12552149236, 12676416301, 12800089167, 12923167805, 13045652192, 13167542313,
  13288838157, 13409539720, 13529647003, 13649160013, 13768078763, 13886403270, 14004133556, 14121269650, 14237811584, 14353759398,
  14469113135, 14583872842, 14698038572, 14811610381, 14924588330, 15036972483, 15148762908, 15259959676, 15370562864, 15480572549,
  15589988815, 15698811746, 15807041431, 15914677961, 16021721431, 16128171937, 16234029580, 16339294462, 16443966687, 16548046361,
  16651533596, 16754428502, 16856731192, 16958441780, 17059560381, 17160087113, 17260022095, 17359365447, 17458117290, 17556277745,
  17653846935, 17750824984, 17847212016, 17943008155, 18038213526, 18132828255, 18226852466, 18320286284, 18413129834, 18505383240,
  18597046626, 18688120116, 18778603832, 18868497896, 18957802428, 19046517549, 19134643377, 19222180029, 19309127621, 19395486266,
  19481256076, 19566437162, 19651029631, 19735033590, 19818449145, 19901276405, 19983515477, 20065166464, 20146229465, 20226704577,
  20306591893, 20385891501, 20464603486, 20542727932, 20620264917, 20697214517, 20773576800, 20849351832, 20924539672, 20999140374,
  21073153987, 21146580555, 21219420116, 21291672701, 21363338337, 21434417043, 21504908832, 21574813712, 21644131682, 21712862737,
  21781006865, 21848564046, 21915534253, 21981917450, 22047713593, 22112922630, 22177544500, 22241579134, 22305026453, 22367886368,
  22430158782, 22491843587, 22552940665, 22613449888, 22673371116, 22732704201, 22791448981, 22849605282, 22907172920, 22964151696,
  23020541400, 23076341807, 23131552681, 23186173770, 23240204808, 23293645515, 23346495594, 23398754733, 23450422605, 23501498864,
  23551983147, 23601875074, 23651174246, 23699880244, 23747992629, 23795510943, 23842434706, 23888763415, 23934496544, 23979633544,
  24024173839, 24068116828, 24111461882, 24154208344, 24196355526, 24237902711, 24278849147, 24319194049, 24358936594, 24398075921,
  24436611129, 24474541274, 24511865364, 24548582359, 24584691166, 24620190635, 24655079553, 24689356641, 24723020545, 24756069829,
  24788502963, 24820318311, 24851514107, 24882091720, 24912052498, 24941397774, 24970128861, 24998247413, 25025755232, 25052653562,
  25078943629, 25104626616, 25129703713, 25154176093, 25178044911, 25201311303, 25223976364, 25246041195, 25267506880, 25288374485,
  25308645059, 25328319605, 25347399083, 25365884489, 25383776853, 25401077079, 25417786028, 25433904651, 25449433852, 25464374547,
  25478727772, 25492494348, 25505675050, 25518270664, 25530282013, 25541709846, 25552554892, 25562817863, 25572499451, 25581600330,
  25590121185, 25598062681, 25605425436, 25612210048, 25618417126, 25624047261, 25629101086, 25633579152, 25637481898, 25640809805,
  25643563334, 25645743473, 25647350189, 25648383916, 25648845069, 25648734042, 25648051209, 25646796923, 25644971517, 25642575304,
  25639608540, 25636071496, 25631964421, 25627287543, 25622041069, 25616225183, 25609840013, 25602885700, 25595362362, 25587270096,
  25578608976, 25569379015, 25559580242, 25549212661, 25538276254, 25526770978, 25514696766, 25502053528, 25488841148, 25475059445,
  25460708254, 25445787385, 25430296621, 25414235719, 25397604411, 25380402911, 25362631830, 25344290721, 25325379195, 25305896748,
  25285842847, 25265217018, 25244018668, 25222247174, 25199902433, 25176983756, 25153490422, 25129421676, 25104776732, 25079554769,
  25053754933, 25027376433, 25000418344, 24972879704, 24944759513, 24916056841, 24886770611, 24856899709, 24826443088, 24795399552,
  24763768197, 24731547852, 24698737189, 24665334834, 24631339368, 24596749325, 24561563311, 24525779761, 24489397060, 24452413540,
  24414827480, 24376637234, 24337840968, 24298436789, 24258422746, 24217797024, 24176557649, 24134702279, 24092228820, 24049135038,
  24005418495, 23961076917, 23916107694, 23870508436, 23824276336, 23777408725, 23729902782, 23681755582, 23632964124, 23583525283,
  23533435803, 23482692338, 23431291423, 23379229472, 23326502780, 23273107475, 23219039686, 23164295240, 23108869805, 23052758877,
  22995957771, 22938461607, 22880265300, 22821363542, 22761750792, 22701421252, 22640368916, 22578587396, 22516069980, 22452809604,
  22388798816, 22324029738, 22258494022, 22192182792, 22125086610, 22057195326, 21988498027, 21918982916, 21848637156, 21777446684,
  21705395926, 21632467449, 21558641435, 21483894043, 21408762286, 21333244460, 21257338833, 21181043665, 21104418795, 21027491469,
  20950167265, 20872444381, 20794316728, 20715786732, 20636852533, 20557512250, 20477763984, 20397601426, 20317027028, 20236038830,
  20154634849, 20072813084, 19990566990, 19907889936, 19824788966, 19741271206, 19657316044, 19572916622, 19488089488, 19402827750,
  19317133946, 19231029767, 19144479437, 19057475812, 18970021384, 18882123580, 18793770195, 18704958799, 18615686924, 18525952092,
  18435751783, 18345088551, 18253959848, 18162357920, 18070280111, 17977729009, 17884701925, 17791206780, 17697230191, 17602753172,
  17507783661, 17412318775, 17316449206, 17220000651, 17123053394, 17025604419, 16927650670, 16829189050, 16730216417, 16630729586,
  16530725328, 16430194464, 16329139578, 16227557299, 16125444207, 16022796830, 15919611645, 15815878887, 15711601124, 15606774671,
  15501395799, 15395460696, 15288959035, 15181893372, 15074259739, 14966054075, 14857272268, 14747910138, 14637963438, 14527427847,
  14416292045, 14304558502, 14192222673, 14079279936, 13965725585, 13851554833, 13736850581, 13621681202, 13505865351, 13389412636,
  13272302771, 13154530250, 13036104854, 12917005489, 12797226355, 12676856562, 12555794911, 12434035214, 12311571188, 12188396388,
  12064504251, 11939888091, 11814558199, 11688490403, 11561677574, 11434112387, 11305805388, 11176730888, 11046881087, 10916266683,
  10784860729, 10652712408, 10519774849, 10386019787, 10251438204, 10116020811, 9979758100, 9842661168, 9704699090, 9565861572,
  9426138060, 9285517658, 9144011663, 9001586045, 8858228932, 8713928119, 8568705330, 8422531396, 8275340916, 8127174418,
  7978005409, 7827796752, 7676574284, 7524277820, 7370942760, 7216494682, 7060954760, 6904294174, 6746492069, 6587532504,
  6427391171, 6266042557, 6103467726, 5939643003, 5774543845, 5608146482, 5440418553, 5271355969, 5100903342, 4929028782,
  4755698665, 4580877185, 4404526070, 4226605455, 4047071692, 3865879253, 3682978686, 3498328419, 3311856449, 3123500818,
  2933194320, 2740863227, 2546426615, 2349795782, 2150871841, 1949548841, 1745695211, 1539169388, 1329808502, 1117421945,
  901785763, 682626148, 459607739, 232302908, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 584 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 454 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 100686693 101467210 1000000 tailC_130_1024 454 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 307222014094 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    307222014094 * 780517 ^ 100 ≤ 6 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 6 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 584, (runPrimalTours 584 130 1024 100 (gsInitList180 584)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 584) (b := 130) (epsP := 1024) (s_sub_b := 454) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 100686693) (bp := 101467210) (p := 780517) (q := 1000000)
    (D := 1000000000) (A := 307222014094) (B := 6) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 584 170 44000 6 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 414) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 584 171 44000 4 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 413) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 584 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 412) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 584 172 44000 6 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 412) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 584 172 44000 20 c171_out = c172_out := by
  have ha0 : runPrimalTours 584 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 584 172 44000 20 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 584 172 44000 t c171_out) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 584 172 44000 14 6 c171_out).trans
        ((congrArg (runPrimalTours 584 172 44000 6) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 584 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 584 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 173962164 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 584 W14_D_FIN W14_EPS_172 (runCone 584 w14OuterCone c172_out) = 173962164 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 173962164 D24 (1784801 * 1784801) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 584 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 584 584 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 584 584 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 584, (gsSchedUQ24_180 584 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 584 w14OuterStages = (runPrimalTours 584 172 W14_EPS_172 20 (runPrimalTours 584 171 W14_EPS_172 4 (runPrimalTours 584 170 W14_EPS_172 6 (runPrimalTours 584 130 W14_EPS_PRE 100 (gsInitList180 584))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 584 w14OuterStages = (runPrimalTours 584 172 44000 20 (runPrimalTours 584 171 44000 4 (runPrimalTours 584 170 44000 6 (runPrimalTours 584 130 1024 100 (gsInitList180 584))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 584, (runPrimalTours 584 170 44000 6 (runPrimalTours 584 130 1024 100 (gsInitList180 584))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h_stage0_le r hr
  have h2 : ∀ r ≤ 584, (runPrimalTours 584 171 44000 4 (runPrimalTours 584 170 44000 6 (runPrimalTours 584 130 1024 100 (gsInitList180 584)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 584 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 584) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 584) (le_refl 584)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 584) (le_refl 584)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 173962164 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 584 W14_D_FIN W14_EPS_172
            (runCone 584 w14OuterCone (gsSchedUQ24_180 584 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 584 W14_D_FIN W14_EPS_172 (runCone 584 w14OuterCone c172_out) := hmono_n
      _ = 173962164 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((173962164 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1784801 * 1784801 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
