import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 956` Hermite Multiplier (`gamma = 48246346 / 10000 = 4824.634600`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x3 -> 170x16 -> 171x8` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `284590744` (`gamma_exact = 4824.513122 <= 4824.634600`).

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
def W14_GAMMA_NUM : Nat := 48246346
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 16 W14_EPS_172
  , .primal 171 8 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨685, 172, W14_EPS_172⟩
  , ⟨514, 172, W14_EPS_172⟩
  , ⟨343, 172, W14_EPS_172⟩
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
[0, 2412223040, 4819394304, 7221513792, 9618581504, 12010597440, 14397561600, 16779473984, 19156334592, 21528143424,
  23894900480, 26256605760, 28613259264, 30964860992, 33311410944, 35652909120, 37989355520, 40320750144, 42647092992, 44968384064,
  47284623360, 49595810880, 51901946624, 54203030592, 56499062784, 58790043200, 61075971840, 63356848704, 65632673792, 67903447104,
  70169168640, 72429838400, 74685456384, 76936022592, 79181537024, 81421999680, 83657410560, 85887769664, 88113076992, 90333332544,
  92548536320, 94758688320, 96963788544, 99163836992, 101358833664, 103548778560, 105733671680, 107913513024, 110088302592, 112258040384,
  114422726400, 116582360640, 118736943104, 120886473792, 123030952704, 125170379840, 127304755200, 129434078784, 131558350592, 133677570624,
  135791738880, 137900855360, 140004920064, 142103932992, 144197894144, 146286803520, 148370661120, 150449466944, 152523220992, 154591923264,
  156655573760, 158714172480, 160767719424, 162816214592, 164859657984, 166898049600, 168931389440, 170959677504, 172982913792, 175001098304,
  177014231040, 179022312000, 181025341184, 183023318592, 185016244224, 187004118080, 188986940160, 190964710464, 192937428992, 194905095744,
  196867710720, 198825273920, 200777785344, 202725244992, 204667652864, 206605008960, 208537313280, 210464565824, 212386766592, 214303915584,
  216216012800, 218123058240, 220025051904, 221921993792, 223813883904, 225700722240, 227582508800, 229459243584, 231330926592, 233197557824,
  235059137280, 236915664960, 238767140864, 240613564992, 242454937344, 244291257920, 246122526720, 247948743744, 249769908992, 251586022464,
  253397084160, 255203094080, 257004052224, 258799958592, 260590813184, 262376616000, 264157367040, 265933066304, 267703713792, 269469309504,
  271229853440, 272985345600, 274735785984, 276481174592, 278221511424, 279956796480, 281687029760, 283412211264, 285132340992, 286847418944,
  288557445120, 290262419520, 291962342144, 293657212992, 295347032064, 297031799360, 298711514880, 300386178624, 302055790592, 303720350784,
  305379859200, 307034315840, 308683720704, 310328073792, 311967375104, 313601624640, 315230822400, 316854968384, 318474062592, 320088105024,
  321697095680, 323301034560, 324899921664, 326493756992, 328082540544, 329666272320, 331244952320, 332818580544, 334387156992, 335950681664,
  337509154560, 339062575680, 340610945024, 342154262592, 343692528384, 345225742400, 346753904640, 348277015104, 349795073792, 351308080704,
  352816035840, 354318939200, 355816790784, 357309590592, 358797338624, 360280034880, 361757679360, 363230272064, 364697812992, 366160302144,
  367617739520, 369070125120, 370517458944, 371959740992, 373396971264, 374829149760, 376256276480, 377678351424, 379095374592, 380507345984,
  381914265600, 383316133440, 384712949504, 386104713792, 387491426304, 388873087040, 390249696000, 391621253184, 392987758592, 394349212224,
  395705614080, 397056964160, 398403262464, 399744508992, 401080703744, 402411846720, 403737937920, 405058977344, 406374964992, 407685900864,
  408991784960, 410292617280, 411588397824, 412879126592, 414164803584, 415445428800, 416721002240, 417991523904, 419256993792, 420517411904,
  421772778240, 423023092800, 424268355584, 425508566592, 426743725824, 427973833280, 429198888960, 430418892864, 431633844992, 432843745344,
  434048593920, 435248390720, 436443135744, 437632828992, 438817470464, 439997060160, 441171598080, 442341084224, 443505518592, 444664901184,
  445819232000, 446968511040, 448112738304, 449251913792, 450386037504, 451515109440, 452639129600, 453758097984, 454872014592, 455980879424,
  457084692480, 458183453760, 459277163264, 460365820992, 461449426944, 462527981120, 463601483520, 464669934144, 465733332992, 466791680064,
  467844975360, 468893218880, 469936410624, 470974550592, 472007638784, 473035675200, 474058659840, 475076592704, 476089473792, 477097303104,
  478100080640, 479097806400, 480090480384, 481078102592, 482060673024, 483038191680, 484010658560, 484978073664, 485940436992, 486897748544,
  487850008320, 488797216320, 489739372544, 490676476992, 491608529664, 492535530560, 493457479680, 494374377024, 495286222592, 496193016384,
  497094758400, 497991448640, 498883087104, 499769673792, 500651208704, 501527691840, 502399123200, 503265502784, 504126830592, 504983106624,
  505834330880, 506680503360, 507521624064, 508357692992, 509188710144, 510014675520, 510835589120, 511651450944, 512462260992, 513268019264,
  514068725760, 514864380480, 515654983424, 516440534592, 517221033984, 517996481600, 518766877440, 519532221504, 520292513792, 521047754304,
  521797943040, 522543080000, 523283165184, 524018198592, 524748180224, 525473110080, 526192988160, 526907814464, 527617588992, 528322311744,
  529021982720, 529716601920, 530406169344, 531090684992, 531770148864, 532444560960, 533113921280, 533778229824, 534437486592, 535091691584,
  535740844800, 536384946240, 537023995904, 537657993792, 538286939904, 538910834240, 539529676800, 540143467584, 540752206592, 541355893824,
  541954529280, 542548112960, 543136644864, 543720124992, 544298553344, 544871929920, 545440254720, 546003527744, 546561748992, 547114918464,
  547663036160, 548206102080, 548744116224, 549277078592, 549804989184, 550327848000, 550845655040, 551358410304, 551866113792, 552368765504,
  552866365440, 553358913600, 553846409984, 554328854592, 554806247424, 555278588480, 555745877760, 556208115264, 556665300992, 557117434944,
  557564517120, 558006547520, 558443526144, 558875452992, 559302328064, 559724151360, 560140922880, 560552642624, 560959310592, 561360926784,
  561757491200, 562149003840, 562535464704, 562916873792, 563293231104, 563664536640, 564030790400, 564391992384, 564748142592, 565099241024,
  565445287680, 565786282560, 566122225664, 566453116992, 566778956544, 567099744320, 567415480320, 567726164544, 568031796992, 568332377664,
  568627906560, 568918383680, 569203809024, 569484182592, 569759504384, 570029774400, 570294992640, 570555159104, 570810273792, 571060336704,
  571305347840, 571545307200, 571780214784, 572010070592, 572234874624, 572454626880, 572669327360, 572878976064, 573083572992, 573283118144,
  573477611520, 573667053120, 573851442944, 574030780992, 574205067264, 574374301760, 574538484480, 574697615424, 574851694592, 575000721984,
  575144697600, 575283621440, 575417493504, 575546313792, 575670082304, 575788799040, 575902464000, 576011077184, 576114638592, 576213148224,
  576306606080, 576395012160, 576478366464, 576556668992, 576629919744, 576698118720, 576761265920, 576819361344, 576872404992, 576920396864,
  576963336960, 577001225280, 577034061824, 577061846592, 577084579584, 577102260800, 577114890240, 577122467904, 577124993792, 577122467904,
  577114890240, 577102260800, 577084579584, 577061846592, 577034061824, 577001225280, 576963336960, 576920396864, 576872404992, 576819361344,
  576761265920, 576698118720, 576629919744, 576556668992, 576478366464, 576395012160, 576306606080, 576213148224, 576114638592, 576011077184,
  575902464000, 575788799040, 575670082304, 575546313792, 575417493504, 575283621440, 575144697600, 575000721984, 574851694592, 574697615424,
  574538484480, 574374301760, 574205067264, 574030780992, 573851442944, 573667053120, 573477611520, 573283118144, 573083572992, 572878976064,
  572669327360, 572454626880, 572234874624, 572010070592, 571780214784, 571545307200, 571305347840, 571060336704, 570810273792, 570555159104,
  570294992640, 570029774400, 569759504384, 569484182592, 569203809024, 568918383680, 568627906560, 568332377664, 568031796992, 567726164544,
  567415480320, 567099744320, 566778956544, 566453116992, 566122225664, 565786282560, 565445287680, 565099241024, 564748142592, 564391992384,
  564030790400, 563664536640, 563293231104, 562916873792, 562535464704, 562149003840, 561757491200, 561360926784, 560959310592, 560552642624,
  560140922880, 559724151360, 559302328064, 558875452992, 558443526144, 558006547520, 557564517120, 557117434944, 556665300992, 556208115264,
  555745877760, 555278588480, 554806247424, 554328854592, 553846409984, 553358913600, 552866365440, 552368765504, 551866113792, 551358410304,
  550845655040, 550327848000, 549804989184, 549277078592, 548744116224, 548206102080, 547663036160, 547114918464, 546561748992, 546003527744,
  545440254720, 544871929920, 544298553344, 543720124992, 543136644864, 542548112960, 541954529280, 541355893824, 540752206592, 540143467584,
  539529676800, 538910834240, 538286939904, 537657993792, 537023995904, 536384946240, 535740844800, 535091691584, 534437486592, 533778229824,
  533113921280, 532444560960, 531770148864, 531090684992, 530406169344, 529716601920, 529021982720, 528322311744, 527617588992, 526907814464,
  526192988160, 525473110080, 524748180224, 524018198592, 523283165184, 522543080000, 521797943040, 521047754304, 520292513792, 519532221504,
  518766877440, 517996481600, 517221033984, 516440534592, 515654983424, 514864380480, 514068725760, 513268019264, 512462260992, 511651450944,
  510835589120, 510014675520, 509188710144, 508357692992, 507521624064, 506680503360, 505834330880, 504983106624, 504126830592, 503265502784,
  502399123200, 501527691840, 500651208704, 499769673792, 498883087104, 497991448640, 497094758400, 496193016384, 495286222592, 494374377024,
  493457479680, 492535530560, 491608529664, 490676476992, 489739372544, 488797216320, 487850008320, 486897748544, 485940436992, 484978073664,
  484010658560, 483038191680, 482060673024, 481078102592, 480090480384, 479097806400, 478100080640, 477097303104, 476089473792, 475076592704,
  474058659840, 473035675200, 472007638784, 470974550592, 469936410624, 468893218880, 467844975360, 466791680064, 465733332992, 464669934144,
  463601483520, 462527981120, 461449426944, 460365820992, 459277163264, 458183453760, 457084692480, 455980879424, 454872014592, 453758097984,
  452639129600, 451515109440, 450386037504, 449251913792, 448112738304, 446968511040, 445819232000, 444664901184, 443505518592, 442341084224,
  441171598080, 439997060160, 438817470464, 437632828992, 436443135744, 435248390720, 434048593920, 432843745344, 431633844992, 430418892864,
  429198888960, 427973833280, 426743725824, 425508566592, 424268355584, 423023092800, 421772778240, 420517411904, 419256993792, 417991523904,
  416721002240, 415445428800, 414164803584, 412879126592, 411588397824, 410292617280, 408991784960, 407685900864, 406374964992, 405058977344,
  403737937920, 402411846720, 401080703744, 399744508992, 398403262464, 397056964160, 395705614080, 394349212224, 392987758592, 391621253184,
  390249696000, 388873087040, 387491426304, 386104713792, 384712949504, 383316133440, 381914265600, 380507345984, 379095374592, 377678351424,
  376256276480, 374829149760, 373396971264, 371959740992, 370517458944, 369070125120, 367617739520, 366160302144, 364697812992, 363230272064,
  361757679360, 360280034880, 358797338624, 357309590592, 355816790784, 354318939200, 352816035840, 351308080704, 349795073792, 348277015104,
  346753904640, 345225742400, 343692528384, 342154262592, 340610945024, 339062575680, 337509154560, 335950681664, 334387156992, 332818580544,
  331244952320, 329666272320, 328082540544, 326493756992, 324899921664, 323301034560, 321697095680, 320088105024, 318474062592, 316854968384,
  315230822400, 313601624640, 311967375104, 310328073792, 308683720704, 307034315840, 305379859200, 303720350784, 302055790592, 300386178624,
  298711514880, 297031799360, 295347032064, 293657212992, 291962342144, 290262419520, 288557445120, 286847418944, 285132340992, 283412211264,
  281687029760, 279956796480, 278221511424, 276481174592, 274735785984, 272985345600, 271229853440, 269469309504, 267703713792, 265933066304,
  264157367040, 262376616000, 260590813184, 258799958592, 257004052224, 255203094080, 253397084160, 251586022464, 249769908992, 247948743744,
  246122526720, 244291257920, 242454937344, 240613564992, 238767140864, 236915664960, 235059137280, 233197557824, 231330926592, 229459243584,
  227582508800, 225700722240, 223813883904, 221921993792, 220025051904, 218123058240, 216216012800, 214303915584, 212386766592, 210464565824,
  208537313280, 206605008960, 204667652864, 202725244992, 200777785344, 198825273920, 196867710720, 194905095744, 192937428992, 190964710464,
  188986940160, 187004118080, 185016244224, 183023318592, 181025341184, 179022312000, 177014231040, 175001098304, 172982913792, 170959677504,
  168931389440, 166898049600, 164859657984, 162816214592, 160767719424, 158714172480, 156655573760, 154591923264, 152523220992, 150449466944,
  148370661120, 146286803520, 144197894144, 142103932992, 140004920064, 137900855360, 135791738880, 133677570624, 131558350592, 129434078784,
  127304755200, 125170379840, 123030952704, 120886473792, 118736943104, 116582360640, 114422726400, 112258040384, 110088302592, 107913513024,
  105733671680, 103548778560, 101358833664, 99163836992, 96963788544, 94758688320, 92548536320, 90333332544, 88113076992, 85887769664,
  83657410560, 81421999680, 79181537024, 76936022592, 74685456384, 72429838400, 70169168640, 67903447104, 65632673792, 63356848704,
  61075971840, 58790043200, 56499062784, 54203030592, 51901946624, 49595810880, 47284623360, 44968384064, 42647092992, 40320750144,
  37989355520, 35652909120, 33311410944, 30964860992, 28613259264, 26256605760, 23894900480, 21528143424, 19156334592, 16779473984,
  14397561600, 12010597440, 9618581504, 7221513792, 4819394304, 2412223040, 0]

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

private def sStar130 : List Nat :=
[0, 344160498, 687601491, 1030322979, 1372324962, 1713607441, 2054170415, 2394013884, 2733137848, 3071542307,
  3409227260, 3746192708, 4082438651, 4417965089, 4752772022, 5086859450, 5420227373, 5752875791, 6084804704, 6416014112,
  6746504014, 7076274411, 7405325303, 7733656690, 8061268572, 8388160948, 8714333819, 9039787185, 9364521045, 9688535400,
  10011830250, 10334405594, 10656261433, 10977397767, 11297814595, 11617511918, 11936489735, 12254748047, 12572286853, 12889106154,
  13205205949, 13520586239, 13835247023, 14149188302, 14462410075, 14774912343, 15086695105, 15397758362, 15708102113, 16017726359,
  16326631099, 16634816334, 16942282063, 17249028287, 17555055006, 17860362219, 18164949927, 18468818129, 18771966826, 19074396018,
  19376105704, 19677095885, 19977366561, 20276917731, 20575749396, 20873861556, 21171254211, 21467927361, 21763881006, 22059115146,
  22353629781, 22647424911, 22940500536, 23232856656, 23524493271, 23815410381, 24105607986, 24395086087, 24683844683, 24971883774,
  25259203361, 25545803443, 25831684021, 26116845094, 26401286663, 26685008728, 26968011288, 27250294344, 27531857896, 27812701943,
  28092826486, 28372231525, 28650917060, 28928883091, 29206129618, 29482656641, 29758464159, 30033552173, 30307920683, 30581569689,
  30854499191, 31126709189, 31398199683, 31668970673, 31939022159, 32208354141, 32476966619, 32744859592, 33012033061, 33278487026,
  33544221487, 33809236443, 34073531895, 34337107843, 34599964286, 34862101225, 35123518659, 35384216588, 35644195013, 35903453933,
  36161993348, 36419813258, 36676913663, 36933294563, 37188955958, 37443897847, 37698120231, 37951623109, 38204406482, 38456470349,
  38707814710, 38958439566, 39208344916, 39457530759, 39705997096, 39953743927, 40200771252, 40447079070, 40692667382, 40937536187,
  41181685485, 41425115277, 41667825562, 41909816340, 42151087611, 42391639375, 42631471631, 42870584380, 43108977622, 43346651356,
  43583605583, 43819840303, 44055355515, 44290151220, 44524227417, 44757584107, 44990221289, 45222138963, 45453337130, 45683815790,
  45913574942, 46142614587, 46370934724, 46598535354, 46825416477, 47051578093, 47277020202, 47501742804, 47725745899, 47949029487,
  48171593569, 48393438145, 48614563214, 48834968777, 49054654835, 49273621387, 49491868434, 49709395975, 49926204011, 50142292543,
  50357661570, 50572311093, 50786241112, 50999451627, 51211942639, 51423714147, 51634766152, 51845098655, 52054711655, 52263605153,
  52471779149, 52679233643, 52885968636, 53091984128, 53297280119, 53501856609, 53705713599, 53908851088, 54111269077, 54312967566,
  54513946556, 54714206046, 54913746037, 55112566528, 55310667520, 55508049013, 55704711007, 55900653502, 56095876498, 56290379994,
  56484163991, 56677228489, 56869573488, 57061198988, 57252104988, 57442291489, 57631758490, 57820505991, 58008533992, 58195842492,
  58382431491, 58568300989, 58753450986, 58937881481, 59121592474, 59304583965, 59486855953, 59668408438, 59849241419, 60029354896,
  60208748869, 60387423337, 60565378299, 60742613755, 60919129705, 61094926147, 61270003082, 61444360509, 61617998427, 61790916836,
  61963115735, 62134595123, 62305355001, 62475395367, 62644716221, 62813317562, 62981199390, 63148361705, 63314804506, 63480527792,
  63645531563, 63809815818, 63973380557, 64136225780, 64298351486, 64459757675, 64620444347, 64780411501, 64939659137, 65098187255,
  65255995854, 65413084935, 65569454497, 65725104540, 65880035064, 66034246069, 66187737556, 66340509524, 66492561973, 66643894904,
  66794508317, 66944402212, 67093576590, 67242031451, 67389766796, 67536782625, 67683078938, 67828655737, 67973513022, 68117650794,
  68261069053, 68403767801, 68545747038, 68687006765, 68827546984, 68967367695, 69106468900, 69244850599, 69382512794, 69519455487,
  69655678678, 69791182369, 69925966562, 70060031257, 70193376457, 70326002162, 70457908375, 70589095097, 70719562329, 70849310073,
  70978338330, 71106647102, 71234236391, 71361106198, 71487256524, 71612687371, 71737398741, 71861390634, 71984663052, 72107215996,
  72229049468, 72350163468, 72470557997, 72590233056, 72709188646, 72827424767, 72944941420, 73061738605, 73177816321, 73293174569,
  73407813348, 73521732658, 73634932499, 73747412869, 73859173768, 73970215195, 74080537148, 74190139626, 74299022627, 74407186149,
  74514630191, 74621354751, 74727359826, 74832645414, 74937211513, 75041058120, 75144185233, 75246592848, 75348280963, 75449249575,
  75549498681, 75649028278, 75747838362, 75845928931, 75943299981, 76039951509, 76135883512, 76231095986, 76325588928, 76419362335,
  76512416204, 76604750531, 76696365313, 76787260547, 76877436230, 76966892359, 77055628931, 77143645944, 77230943394, 77317521279,
  77403379597, 77488518346, 77572937523, 77656637126, 77739617154, 77821877605, 77903418477, 77984239770, 78064341482, 78143723612,
  78222386160, 78300329126, 78377552509, 78454056310, 78529840529, 78604905167, 78679250225, 78752875703, 78825781604, 78897967928,
  78969434678, 79040181857, 79110209466, 79179517509, 79248105989, 79315974909, 79383124273, 79449554084, 79515264347, 79580255067,
  79644526248, 79708077895, 79770910014, 79833022610, 79894415689, 79955089256, 80015043319, 80074277883, 80132792956, 80190588544,
  80247664655, 80304021295, 80359658472, 80414576194, 80468774468, 80522253303, 80575012706, 80627052685, 80678373248, 80728974404,
  80778856160, 80828018524, 80876461505, 80924185110, 80971189348, 81017474226, 81063039751, 81107885931, 81152012774, 81195420286,
  81238108473, 81280077342, 81321326899, 81361857149, 81401668097, 81440759747, 81479132103, 81516785168, 81553718945, 81589933436,
  81625428641, 81660204560, 81694261192, 81727598535, 81760216586, 81792115340, 81823294792, 81853754934, 81883495758, 81912517254,
  81940819409, 81968402210, 81995265642, 82021409688, 82046834331, 82071539552, 82095525332, 82118791651, 82141338487, 82163165819,
  82184273626, 82204661885, 82224330573, 82243279669, 82261509149, 82279018992, 82295809175, 82311879676, 82327230474, 82341861548,
  82355772877, 82368964441, 82381436221, 82393188198, 82404220354, 82414532673, 82424125138, 82432997734, 82441150447, 82448583265,
  82455296175, 82461289167, 82466562231, 82471115359, 82474948544, 82478061780, 82480455063, 82482128390, 82483081759, 82483315170,
  82482828624, 82481622123, 82479695672, 82477049276, 82473682942, 82469596679, 82464790497, 82459264407, 82453018423, 82446052560,
  82438366833, 82429961261, 82420835862, 82410990657, 82400425668, 82389140918, 82377136432, 82364412235, 82350968355, 82336804819,
  82321921658, 82306318901, 82289996581, 82272954730, 82255193381, 82236712569, 82217512330, 82197592699, 82176953713, 82155595410,
  82133517828, 82110721005, 82087204981, 82062969795, 82038015486, 82012342094, 81985949660, 81958838223, 81931007823, 81902458499,
  81873190291, 81843203238, 81812497378, 81781072749, 81748929388, 81716067332, 81682486615, 81648187272, 81613169336, 81577432838,
  81540977808, 81503804274, 81465912263, 81427301800, 81387972907, 81347925604, 81307159909, 81265675837, 81223473400, 81180552607,
  81136913464, 81092555974, 81047480135, 81001685943, 80955173389, 80907942460, 80859993138, 80811325400, 80761939218, 80711834559,
  80661011385, 80609469650, 80557209304, 80504230289, 80450532540, 80396115985, 80340980544, 80285126128, 80228552641, 80171259976,
  80113248017, 80054516638, 79995065702, 79934895060, 79874004550, 79812393998, 79750063216, 79687011999, 79623240127, 79558747361,
  79493533482, 79427598287, 79360941592, 79293563228, 79225463043, 79156640900, 79087096683, 79016830287, 78945841621, 78874130609,
  78801697189, 78728541312, 78654662943, 78580062060, 78504738653, 78428692724, 78351924286, 78274433365, 78196219996, 78117284227,
  78037626114, 77957245723, 77876143130, 77794318421, 77711771689, 77628503036, 77544512572, 77459800414, 77374366687, 77288211523,
  77201335061, 77113737445, 77025418825, 76936379357, 76846619203, 76756138527, 76664937500, 76573016297, 76480375095, 76387014076,
  76292933429, 76198133357, 76102614063, 76006375751, 75909418627, 75811742897, 75713348767, 75614236444, 75514406132, 75413858041,
  75312592379, 75210609352, 75107909163, 75004492013, 74900358100, 74795507619, 74689940761, 74583657713, 74476658658, 74368943774,
  74260513235, 74151367209, 74041505858, 73930929338, 73819637800, 73707631389, 73594910244, 73481474496, 73367324268, 73252459673,
  73136880815, 73020587790, 72903580683, 72785859567, 72667424506, 72548275551, 72428412743, 72307836108, 72186545662, 72064541404,
  71941823323, 71818391394, 71694245573, 71569385803, 71443812010, 71317524101, 71190521969, 71062805485, 70934374505, 70805228862,
  70675368370, 70544792823, 70413501991, 70281495622, 70148773441, 70015335148, 69881180417, 69746308896, 69610720206, 69474413938,
  69337389654, 69199646887, 69061185136, 68922003868, 68782102513, 68641480465, 68500137079, 68358071670, 68215283512, 68071771834,
  67927535818, 67782574599, 67636887260, 67490472830, 67343330281, 67195458524, 67046856405, 66897522701, 66747456116, 66596655276,
  66445118722, 66292844902, 66139832165, 65986078751, 65831582777, 65676342227, 65520354931, 65363618545, 65206130515, 65047892963,
  64888908057, 64729177845, 64568704214, 64407489096, 64245534387, 64082842666, 63919415151, 63755253669, 63590360009, 63424735924,
  63258383127, 63091303297, 62923498073, 62754969058, 62585717772, 62415745742, 62245054459, 62073645376, 61901519907, 61728679429,
  61555125232, 61380858618, 61205880849, 61030193150, 60853796706, 60676692614, 60498881982, 60320365879, 60141145335, 59961221340,
  59780594845, 59599266760, 59417237956, 59234509209, 59051081310, 58866955006, 58682131005, 58496609973, 58310392534, 58123479945,
  57935873979, 57747575000, 57558583444, 57368899588, 57178523664, 56987455977, 56795696668, 56603245832, 56410104249, 56216271915,
  56021748778, 55826534738, 55630629647, 55434033307, 55236745470, 55038765970, 54840094456, 54640730524, 54440673719, 54239923668,
  54038479805, 53836341508, 53633508243, 53429979272, 53225754241, 53020832438, 52815212940, 52608894762, 52401876854, 52194158102,
  51985737485, 51776613753, 51566785587, 51356251596, 51145010317, 50933060384, 50720400180, 50507028011, 50292942100, 50078140853,
  49862622462, 49646384631, 49429425394, 49211742596, 48993333813, 48774196838, 48554329020, 48333727999, 48112390862, 47890314880,
  47667497126, 47443934533, 47219623937, 46994562010, 46768745255, 46542170056, 46314832642, 46086729085, 45857855302, 45628206995,
  45397779866, 45166569226, 44934570177, 44701777601, 44468186143, 44233790196, 43998583891, 43762561068, 43525715265, 43288039691,
  43049527288, 42810170499, 42569961351, 42328891416, 42086951765, 41844132917, 41600424784, 41355816598, 41110296860, 40863853154,
  40616472072, 40368139064, 40118838234, 39868552095, 39617261206, 39364943722, 39111574734, 38857124544, 38602198706, 38346805142,
  38090930473, 37834555714, 37577688808, 37320326873, 37062560605, 36804215703, 36545372454, 36286027845, 36026178824, 35765822295,
  35504955121, 35243574119, 34981676064, 34719251780, 34456303855, 34192828920, 33928823559, 33664284304, 33399207635, 33133583791,
  32867415344, 32600698612, 32333429871, 32065605311, 31797214611, 31528260330, 31258738504, 30988645077, 30717975942, 30446726922,
  30174893775, 29902472184, 29629450835, 29355832202, 29081611746, 28806784848, 28531346808, 28255292845, 27978705865, 27701654246,
  27423956650, 27145622689, 26866632084, 26586979334, 26306674227, 26025695675, 25744037885, 25461789973, 25178850747, 24895214026,
  24610873534, 24325822833, 24040055368, 23753564461, 23466360410, 23178419053, 22889733268, 22600295739, 22310117021, 22019171433,
  21727451186, 21434966988, 21141691901, 20847675118, 20552869779, 20257247630, 19960799665, 19663516606, 19365388957, 19066427828,
  18766602308, 18465902115, 18164316709, 17861835209, 17558468927, 17254183848, 16948968117, 16642809545, 16335729874, 16027699954,
  15718654402, 15408633766, 15097611574, 14785550711, 14472477036, 14158330389, 13843146194, 13526850056, 13209463175, 12890956760,
  12571309989, 12250506951, 11928523373, 11605333778, 11280919268, 10955256209, 10628320102, 10300087222, 9970525258, 9639630174,
  9307346639, 8973642824, 8638485170, 8301837944, 7963662952, 7623920413, 7282566772, 6939556604, 6594840570, 6248377224,
  5900094702, 5549931206, 5197819707, 4843686683, 4487451445, 4129025567, 3768310489, 3405200649, 3039564954, 2671262438,
  2300130999, 1925981051, 1548590073, 1167686405, 782938268, 393925197, 0]

private def eVec130 : List Nat :=
[0, 4070048, 8136217, 12198466, 16256755, 20311043, 24361288, 28407450, 32449489, 36487363,
  40521033, 44550457, 48575596, 52596409, 56612857, 60624898, 64632493, 68635603, 72634187, 76628206,
  80617619, 84602388, 88582474, 92557835, 96528434, 100494232, 104455188, 108411264, 112362422, 116308622,
  120249825, 124185993, 128117088, 132043071, 135963903, 139879546, 143789962, 147695114, 151594962, 155489470,
  159378598, 163262311, 167140569, 171013335, 174880573, 178742244, 182598312, 186448738, 190293488, 194132522,
  197965805, 201793299, 205614969, 209430777, 213240687, 217044663, 220842668, 224634666, 228420622, 232200499,
  235974262, 239741874, 243503300, 247258504, 251007452, 254750107, 258486435, 262216399, 265939967, 269657101,
  273367768, 277071933, 280769561, 284460617, 288145068, 291822879, 295494015, 299158443, 302816129, 306467038,
  310111137, 313748393, 317378771, 321002239, 324618762, 328228309, 331830844, 335426337, 339014753, 342596059,
  346170224, 349737214, 353296998, 356849542, 360394814, 363932783, 367463416, 370986681, 374502547, 378010981,
  381511953, 385005430, 388491382, 391969776, 395440583, 398903771, 402359308, 405807165, 409247310, 412679713,
  416104343, 419521171, 422930165, 426331297, 429724534, 433109849, 436487211, 439856590, 443217957, 446571282,
  449916537, 453253691, 456582717, 459903584, 463216264, 466520728, 469816948, 473104896, 476384542, 479655859,
  482918818, 486173391, 489419551, 492657270, 495886519, 499107273, 502319502, 505523180, 508718280, 511904774,
  515082635, 518251838, 521412354, 524564158, 527707223, 530841523, 533967031, 537083721, 540191568, 543290545,
  546380627, 549461788, 552534003, 555597246, 558651492, 561696716, 564732893, 567759998, 570778006, 573786893,
  576786634, 579777205, 582758581, 585730739, 588693654, 591647303, 594591661, 597526705, 600452412, 603368758,
  606275721, 609173275, 612061400, 614940072, 617809268, 620668965, 623519141, 626359774, 629190841, 632012321,
  634824190, 637626428, 640419013, 643201922, 645975135, 648738631, 651492387, 654236382, 656970597, 659695009,
  662409599, 665114345, 667809227, 670494225, 673169318, 675834487, 678489711, 681134971, 683770247, 686395519,
  689010767, 691615974, 694211118, 696796182, 699371146, 701935992, 704490701, 707035253, 709569632, 712093818,
  714607793, 717111540, 719605040, 722088276, 724561230, 727023884, 729476222, 731918225, 734349877, 736771161,
  739182059, 741582556, 743972634, 746352277, 748721468, 751080192, 753428433, 755766174, 758093399, 760410093,
  762716241, 765011826, 767296834, 769571249, 771835056, 774088241, 776330789, 778562684, 780783913, 782994461,
  785194314, 787383458, 789561878, 791729561, 793886493, 796032661, 798168051, 800292649, 802406443, 804509419,
  806601564, 808682867, 810753313, 812812890, 814861587, 816899390, 818926288, 820942268, 822947319, 824941429,
  826924586, 828896779, 830857996, 832808226, 834747459, 836675682, 838592886, 840499059, 842394191, 844278271,
  846151290, 848013237, 849864102, 851703874, 853532545, 855350105, 857156544, 858951852, 860736021, 862509041,
  864270904, 866021600, 867761120, 869489457, 871206602, 872912545, 874607280, 876290798, 877963091, 879624151,
  881273971, 882912543, 884539859, 886155913, 887760696, 889354203, 890936426, 892507359, 894066994, 895615326,
  897152348, 898678053, 900192436, 901695490, 903187210, 904667591, 906136625, 907594308, 909040635, 910475601,
  911899199, 913311426, 914712277, 916101746, 917479830, 918846523, 920201822, 921545722, 922878219, 924199310,
  925508991, 926807257, 928094105, 929369533, 930633536, 931886112, 933127257, 934356969, 935575244, 936782081,
  937977476, 939161428, 940333933, 941494991, 942644598, 943782753, 944909455, 946024701, 947128490, 948220821,
  949301693, 950371104, 951429053, 952475540, 953510564, 954534124, 955546219, 956546851, 957536017, 958513718,
  959479955, 960434726, 961378034, 962309877, 963230256, 964139173, 965036628, 965922622, 966797155, 967660230,
  968511847, 969352008, 970180714, 970997967, 971803769, 972598122, 973381027, 974152488, 974912506, 975661083,
  976398223, 977123927, 977838199, 978541042, 979232459, 979912452, 980581025, 981238183, 981883927, 982518262,
  983141191, 983752719, 984352849, 984941587, 985518935, 986084898, 986639481, 987182689, 987714526, 988234998,
  988744108, 989241863, 989728267, 990203327, 990667046, 991119432, 991560490, 991990225, 992408644, 992815753,
  993211558, 993596064, 993969280, 994331211, 994681864, 995021245, 995349363, 995666223, 995971832, 996266199,
  996549331, 996821234, 997081917, 997331388, 997569653, 997796722, 998012602, 998217301, 998410828, 998593191,
  998764399, 998924460, 999073383, 999211177, 999337850, 999453413, 999557873, 999651241, 999733526, 999804737,
  999864884, 999913976, 999952024, 999979037, 999995026, 1000000000, 999993970, 999976946, 999948939, 999909960,
  999860018, 999799125, 999727291, 999644528, 999550847, 999446259, 999330775, 999204406, 999067165, 998919062,
  998760110, 998590321, 998409706, 998218277, 998016047, 997803028, 997579232, 997344672, 997099361, 996843311,
  996576535, 996299046, 996010857, 995711982, 995402433, 995082225, 994751370, 994409882, 994057775, 993695064,
  993321760, 992937880, 992543437, 992138446, 991722920, 991296874, 990860324, 990413283, 989955767, 989487790,
  989009368, 988520516, 988021248, 987511581, 986991530, 986461111, 985920339, 985369230, 984807800, 984236064,
  983654040, 983061744, 982459191, 981846398, 981223381, 980590159, 979946746, 979293159, 978629417, 977955536,
  977271532, 976577424, 975873228, 975158962, 974434643, 973700290, 972955919, 972201549, 971437197, 970662881,
  969878620, 969084432, 968280334, 967466346, 966642485, 965808771, 964965221, 964111855, 963248691, 962375747,
  961493044, 960600600, 959698434, 958786565, 957865013, 956933796, 955992935, 955042449, 954082357, 953112679,
  952133435, 951144644, 950146326, 949138502, 948121191, 947094414, 946058190, 945012540, 943957483, 942893042,
  941819235, 940736083, 939643608, 938541828, 937430766, 936310442, 935180877, 934042091, 932894105, 931736941,
  930570620, 929395162, 928210588, 927016921, 925814181, 924602389, 923381568, 922151737, 920912919, 919665136,
  918408408, 917142758, 915868207, 914584777, 913292489, 911991366, 910681429, 909362699, 908035200, 906698953,
  905353980, 904000304, 902637946, 901266930, 899887278, 898499014, 897102161, 895696741, 894282779, 892860297,
  891429321, 889989873, 888541977, 887085658, 885620940, 884147848, 882666405, 881176637, 879678569, 878172224,
  876657629, 875134808, 873603786, 872064590, 870517243, 868961772, 867398201, 865826558, 864246867, 862659155,
  861063447, 859459769, 857848147, 856228607, 854601176, 852965880, 851322745, 849671798, 848013064, 846346571,
  844672345, 842990412, 841300799, 839603534, 837898642, 836186150, 834466085, 832738475, 831003345, 829260724,
  827510637, 825753111, 823988175, 822215854, 820436176, 818649168, 816854857, 815053270, 813244435, 811428377,
  809605125, 807774706, 805937147, 804092475, 802240716, 800381900, 798516051, 796643199, 794763369, 792876589,
  790982887, 789082289, 787174822, 785260514, 783339392, 781411483, 779476814, 777535412, 775587304, 773632518,
  771671080, 769703017, 767728356, 765747125, 763759350, 761765058, 759764276, 757757030, 755743349, 753723258,
  751696784, 749663955, 747624796, 745579335, 743527597, 741469611, 739405401, 737334995, 735258420, 733175701,
  731086865, 728991938, 726890948, 724783919, 722670879, 720551852, 718426867, 716295948, 714159122, 712016414,
  709867851, 707713458, 705553262, 703387288, 701215561, 699038108, 696854954, 694666125, 692471646, 690271542,
  688065839, 685854563, 683637738, 681415391, 679187545, 676954226, 674715459, 672471270, 670221682, 667966738,
  665706479, 663440945, 661170177, 658894216, 656613102, 654326873, 652035570, 649739231, 647437895, 645131601,
  642820387, 640504290, 638183348, 635857599, 633527079, 631191825, 628851874, 626507261, 624158023, 621804195,
  619445812, 617082910, 614715523, 612343685, 609967432, 607586796, 605201812, 602812513, 600418932, 598021102,
  595619057, 593212827, 590802446, 588387945, 585969357, 583546712, 581120041, 578689377, 576254748, 573816187,
  571373723, 568927386, 566477206, 564023213, 561565435, 559103903, 556638644, 554169688, 551697063, 549220797,
  546740918, 544257454, 541770433, 539279882, 536785828, 534288297, 531787318, 529282916, 526775118, 524263949,
  521749436, 519231605, 516710480, 514186088, 511658453, 509127600, 506593555, 504056341, 501515983, 498972506,
  496425932, 493876287, 491323593, 488767875, 486209155, 483647456, 481082802, 478515214, 475944717, 473371331,
  470795080, 468215985, 465634069, 463049352, 460461857, 457871604, 455278616, 452682912, 450084515, 447483444,
  444879721, 442273365, 439664397, 437052837, 434438705, 431822020, 429202803, 426581073, 423956849, 421330150,
  418700996, 416069405, 413435396, 410798988, 408160198, 405519046, 402875550, 400229727, 397581596, 394931174,
  392278479, 389623528, 386966339, 384306928, 381645314, 378981513, 376315541, 373647416, 370977155, 368304772,
  365630285, 362953711, 360275064, 357594361, 354911619, 352226851, 349540075, 346851306, 344162537, 341473768,
  338784999, 336096230, 333407461, 330718692, 328029923, 325341154, 322652385, 319963616, 317274847, 314586078,
  311897309, 309208540, 306519771, 303831002, 301142233, 298453464, 295764695, 293075926, 290387157, 287698388,
  285009619, 282320850, 279632080, 276943310, 274254540, 271565770, 268877000, 266188230, 263499460, 260810690,
  258121920, 255433150, 252744380, 250055610, 247366840, 244678070, 241989300, 239300530, 236611760, 233922990,
  231234220, 228545450, 225856680, 223167910, 220479140, 217790370, 215101600, 212412830, 209724060, 207035290,
  204346520, 201657750, 198968980, 196280210, 193591440, 190902670, 188213900, 185525130, 182836360, 180147590,
  177458820, 174770050, 172081280, 169392510, 166703740, 164014970, 161326200, 158637430, 155948660, 153259890,
  150571120, 147882350, 145193580, 142504810, 139816040, 137127270, 134438500, 131749730, 129060960, 126372190,
  123683420, 120994650, 118305880, 115617110, 112928340, 110239570, 107550800, 104862030, 102173260, 99484490,
  96795720, 94106950, 91418180, 88729410, 86040640, 83351870, 80663100, 77974330, 75285560, 72596790,
  69908020, 67219250, 64530480, 61841710, 59152940, 56464170, 53775400, 51086630, 48397860, 45709090,
  43020320, 40331550, 37642780, 34954010, 32265240, 29576470, 26887700, 24198930, 21510160, 18821390,
  16132620, 13443850, 10755080, 8066310, 5377540, 2688770, 0]

private def u130 : List Nat :=
[0, 344160499, 687601492, 1030322980, 1372324963, 1713607442, 2054170416, 2394013885, 2733137849, 3071542308,
  3409227261, 3746192709, 4082438652, 4417965090, 4752772023, 5086859451, 5420227374, 5752875792, 6084804705, 6416014113,
  6746504015, 7076274412, 7405325304, 7733656691, 8061268573, 8388160949, 8714333820, 9039787186, 9364521046, 9688535401,
  10011830251, 10334405595, 10656261434, 10977397768, 11297814596, 11617511919, 11936489736, 12254748048, 12572286854, 12889106155,
  13205205950, 13520586240, 13835247024, 14149188303, 14462410076, 14774912344, 15086695106, 15397758363, 15708102114, 16017726360,
  16326631100, 16634816335, 16942282064, 17249028288, 17555055007, 17860362220, 18164949928, 18468818130, 18771966827, 19074396019,
  19376105705, 19677095886, 19977366562, 20276917732, 20575749397, 20873861557, 21171254212, 21467927362, 21763881007, 22059115147,
  22353629782, 22647424912, 22940500537, 23232856657, 23524493272, 23815410382, 24105607987, 24395086088, 24683844684, 24971883775,
  25259203362, 25545803444, 25831684022, 26116845095, 26401286664, 26685008729, 26968011289, 27250294345, 27531857897, 27812701944,
  28092826487, 28372231526, 28650917061, 28928883092, 29206129619, 29482656642, 29758464160, 30033552174, 30307920684, 30581569690,
  30854499192, 31126709190, 31398199684, 31668970674, 31939022160, 32208354142, 32476966620, 32744859593, 33012033062, 33278487027,
  33544221488, 33809236444, 34073531896, 34337107844, 34599964287, 34862101226, 35123518660, 35384216589, 35644195014, 35903453934,
  36161993349, 36419813259, 36676913664, 36933294564, 37188955959, 37443897848, 37698120232, 37951623110, 38204406483, 38456470350,
  38707814711, 38958439567, 39208344917, 39457530760, 39705997097, 39953743928, 40200771253, 40447079071, 40692667383, 40937536188,
  41181685486, 41425115278, 41667825563, 41909816341, 42151087612, 42391639376, 42631471632, 42870584381, 43108977623, 43346651357,
  43583605584, 43819840304, 44055355516, 44290151221, 44524227418, 44757584108, 44990221290, 45222138964, 45453337131, 45683815791,
  45913574943, 46142614588, 46370934725, 46598535355, 46825416478, 47051578094, 47277020203, 47501742805, 47725745900, 47949029488,
  48171593570, 48393438146, 48614563215, 48834968778, 49054654836, 49273621388, 49491868435, 49709395976, 49926204012, 50142292544,
  50357661571, 50572311094, 50786241113, 50999451628, 51211942640, 51423714148, 51634766153, 51845098656, 52054711656, 52263605154,
  52471779150, 52679233644, 52885968637, 53091984129, 53297280120, 53501856610, 53705713600, 53908851089, 54111269078, 54312967567,
  54513946557, 54714206047, 54913746038, 55112566529, 55310667521, 55508049014, 55704711008, 55900653503, 56095876499, 56290379995,
  56484163992, 56677228490, 56869573489, 57061198989, 57252104989, 57442291490, 57631758491, 57820505992, 58008533993, 58195842493,
  58382431492, 58568300990, 58753450987, 58937881482, 59121592475, 59304583966, 59486855954, 59668408439, 59849241420, 60029354897,
  60208748870, 60387423338, 60565378300, 60742613756, 60919129706, 61094926148, 61270003083, 61444360510, 61617998428, 61790916837,
  61963115736, 62134595124, 62305355002, 62475395368, 62644716222, 62813317563, 62981199391, 63148361706, 63314804507, 63480527793,
  63645531564, 63809815819, 63973380558, 64136225781, 64298351487, 64459757676, 64620444348, 64780411502, 64939659138, 65098187256,
  65255995855, 65413084936, 65569454498, 65725104541, 65880035065, 66034246070, 66187737557, 66340509525, 66492561974, 66643894905,
  66794508318, 66944402213, 67093576591, 67242031452, 67389766797, 67536782626, 67683078939, 67828655738, 67973513023, 68117650795,
  68261069054, 68403767802, 68545747039, 68687006766, 68827546985, 68967367696, 69106468901, 69244850600, 69382512795, 69519455488,
  69655678679, 69791182370, 69925966563, 70060031258, 70193376458, 70326002163, 70457908376, 70589095098, 70719562330, 70849310074,
  70978338331, 71106647103, 71234236392, 71361106199, 71487256525, 71612687372, 71737398742, 71861390635, 71984663053, 72107215997,
  72229049469, 72350163469, 72470557998, 72590233057, 72709188647, 72827424768, 72944941421, 73061738606, 73177816322, 73293174570,
  73407813349, 73521732659, 73634932500, 73747412870, 73859173769, 73970215196, 74080537149, 74190139627, 74299022628, 74407186150,
  74514630192, 74621354752, 74727359827, 74832645415, 74937211514, 75041058121, 75144185234, 75246592849, 75348280964, 75449249576,
  75549498682, 75649028279, 75747838363, 75845928932, 75943299982, 76039951510, 76135883513, 76231095987, 76325588929, 76419362336,
  76512416205, 76604750532, 76696365314, 76787260548, 76877436231, 76966892360, 77055628932, 77143645945, 77230943395, 77317521280,
  77403379598, 77488518347, 77572937524, 77656637127, 77739617155, 77821877606, 77903418478, 77984239771, 78064341483, 78143723613,
  78222386161, 78300329127, 78377552510, 78454056311, 78529840530, 78604905168, 78679250226, 78752875704, 78825781605, 78897967929,
  78969434679, 79040181858, 79110209467, 79179517510, 79248105990, 79315974910, 79383124274, 79449554085, 79515264348, 79580255068,
  79644526249, 79708077896, 79770910015, 79833022611, 79894415690, 79955089257, 80015043320, 80074277884, 80132792957, 80190588545,
  80247664656, 80304021296, 80359658473, 80414576195, 80468774469, 80522253304, 80575012707, 80627052686, 80678373249, 80728974405,
  80778856161, 80828018525, 80876461506, 80924185111, 80971189349, 81017474227, 81063039752, 81107885932, 81152012775, 81195420287,
  81238108474, 81280077343, 81321326900, 81361857150, 81401668098, 81440759748, 81479132104, 81516785169, 81553718946, 81589933437,
  81625428642, 81660204561, 81694261193, 81727598536, 81760216587, 81792115341, 81823294793, 81853754935, 81883495759, 81912517255,
  81940819410, 81968402211, 81995265643, 82021409689, 82046834332, 82071539553, 82095525333, 82118791652, 82141338488, 82163165820,
  82184273627, 82204661886, 82224330574, 82243279670, 82261509150, 82279018993, 82295809176, 82311879677, 82327230475, 82341861549,
  82355772878, 82368964442, 82381436222, 82393188199, 82404220355, 82414532674, 82424125139, 82432997735, 82441150448, 82448583266,
  82455296176, 82461289168, 82466562232, 82471115360, 82474948545, 82478061781, 82480455064, 82482128391, 82483081760, 82483315171,
  82482828625, 82481622124, 82479695673, 82477049277, 82473682943, 82469596680, 82464790498, 82459264408, 82453018424, 82446052561,
  82438366834, 82429961262, 82420835863, 82410990658, 82400425669, 82389140919, 82377136433, 82364412236, 82350968356, 82336804820,
  82321921659, 82306318902, 82289996582, 82272954731, 82255193382, 82236712570, 82217512331, 82197592700, 82176953714, 82155595411,
  82133517829, 82110721006, 82087204982, 82062969796, 82038015487, 82012342095, 81985949661, 81958838224, 81931007824, 81902458500,
  81873190292, 81843203239, 81812497379, 81781072750, 81748929389, 81716067333, 81682486616, 81648187273, 81613169337, 81577432839,
  81540977809, 81503804275, 81465912264, 81427301801, 81387972908, 81347925605, 81307159910, 81265675838, 81223473401, 81180552608,
  81136913465, 81092555975, 81047480136, 81001685944, 80955173390, 80907942461, 80859993139, 80811325401, 80761939219, 80711834560,
  80661011386, 80609469651, 80557209305, 80504230290, 80450532541, 80396115986, 80340980545, 80285126129, 80228552642, 80171259977,
  80113248018, 80054516639, 79995065703, 79934895061, 79874004551, 79812393999, 79750063217, 79687012000, 79623240128, 79558747362,
  79493533483, 79427598288, 79360941593, 79293563229, 79225463044, 79156640901, 79087096684, 79016830288, 78945841622, 78874130610,
  78801697190, 78728541313, 78654662944, 78580062061, 78504738654, 78428692725, 78351924287, 78274433366, 78196219997, 78117284228,
  78037626115, 77957245724, 77876143131, 77794318422, 77711771690, 77628503037, 77544512573, 77459800415, 77374366688, 77288211524,
  77201335062, 77113737446, 77025418826, 76936379358, 76846619204, 76756138528, 76664937501, 76573016298, 76480375096, 76387014077,
  76292933430, 76198133358, 76102614064, 76006375752, 75909418628, 75811742898, 75713348768, 75614236445, 75514406133, 75413858042,
  75312592380, 75210609353, 75107909164, 75004492014, 74900358101, 74795507620, 74689940762, 74583657714, 74476658659, 74368943775,
  74260513236, 74151367210, 74041505859, 73930929339, 73819637801, 73707631390, 73594910245, 73481474497, 73367324269, 73252459674,
  73136880816, 73020587791, 72903580684, 72785859568, 72667424507, 72548275552, 72428412744, 72307836109, 72186545663, 72064541405,
  71941823324, 71818391395, 71694245574, 71569385804, 71443812011, 71317524102, 71190521970, 71062805486, 70934374506, 70805228863,
  70675368371, 70544792824, 70413501992, 70281495623, 70148773442, 70015335149, 69881180418, 69746308897, 69610720207, 69474413939,
  69337389655, 69199646888, 69061185137, 68922003869, 68782102514, 68641480466, 68500137080, 68358071671, 68215283513, 68071771835,
  67927535819, 67782574600, 67636887261, 67490472831, 67343330282, 67195458525, 67046856406, 66897522702, 66747456117, 66596655277,
  66445118723, 66292844903, 66139832166, 65986078752, 65831582778, 65676342228, 65520354932, 65363618546, 65206130516, 65047892964,
  64888908058, 64729177846, 64568704215, 64407489097, 64245534388, 64082842667, 63919415152, 63755253670, 63590360010, 63424735925,
  63258383128, 63091303298, 62923498074, 62754969059, 62585717773, 62415745743, 62245054460, 62073645377, 61901519908, 61728679430,
  61555125233, 61380858619, 61205880850, 61030193151, 60853796707, 60676692615, 60498881983, 60320365880, 60141145336, 59961221341,
  59780594846, 59599266761, 59417237957, 59234509210, 59051081311, 58866955007, 58682131006, 58496609974, 58310392535, 58123479946,
  57935873980, 57747575001, 57558583445, 57368899589, 57178523665, 56987455978, 56795696669, 56603245833, 56410104250, 56216271916,
  56021748779, 55826534739, 55630629648, 55434033308, 55236745471, 55038765971, 54840094457, 54640730525, 54440673720, 54239923669,
  54038479806, 53836341509, 53633508244, 53429979273, 53225754242, 53020832439, 52815212941, 52608894763, 52401876855, 52194158103,
  51985737486, 51776613754, 51566785588, 51356251597, 51145010318, 50933060385, 50720400181, 50507028012, 50292942101, 50078140854,
  49862622463, 49646384632, 49429425395, 49211742597, 48993333814, 48774196839, 48554329021, 48333728000, 48112390863, 47890314881,
  47667497127, 47443934534, 47219623938, 46994562011, 46768745256, 46542170057, 46314832643, 46086729086, 45857855303, 45628206996,
  45397779867, 45166569227, 44934570178, 44701777602, 44468186144, 44233790197, 43998583892, 43762561069, 43525715266, 43288039692,
  43049527289, 42810170500, 42569961352, 42328891417, 42086951766, 41844132918, 41600424785, 41355816599, 41110296861, 40863853155,
  40616472073, 40368139065, 40118838235, 39868552096, 39617261207, 39364943723, 39111574735, 38857124545, 38602198707, 38346805143,
  38090930474, 37834555715, 37577688809, 37320326874, 37062560606, 36804215704, 36545372455, 36286027846, 36026178825, 35765822296,
  35504955122, 35243574120, 34981676065, 34719251781, 34456303856, 34192828921, 33928823560, 33664284305, 33399207636, 33133583792,
  32867415345, 32600698613, 32333429872, 32065605312, 31797214612, 31528260331, 31258738505, 30988645078, 30717975943, 30446726923,
  30174893776, 29902472185, 29629450836, 29355832203, 29081611747, 28806784849, 28531346809, 28255292846, 27978705866, 27701654247,
  27423956651, 27145622690, 26866632085, 26586979335, 26306674228, 26025695676, 25744037886, 25461789974, 25178850748, 24895214027,
  24610873535, 24325822834, 24040055369, 23753564462, 23466360411, 23178419054, 22889733269, 22600295740, 22310117022, 22019171434,
  21727451187, 21434966989, 21141691902, 20847675119, 20552869780, 20257247631, 19960799666, 19663516607, 19365388958, 19066427829,
  18766602309, 18465902116, 18164316710, 17861835210, 17558468928, 17254183849, 16948968118, 16642809546, 16335729875, 16027699955,
  15718654403, 15408633767, 15097611575, 14785550712, 14472477037, 14158330390, 13843146195, 13526850057, 13209463176, 12890956761,
  12571309990, 12250506952, 11928523374, 11605333779, 11280919269, 10955256210, 10628320103, 10300087223, 9970525259, 9639630175,
  9307346640, 8973642825, 8638485171, 8301837945, 7963662953, 7623920414, 7282566773, 6939556605, 6594840571, 6248377225,
  5900094703, 5549931207, 5197819708, 4843686684, 4487451446, 4129025568, 3768310490, 3405200650, 3039564955, 2671262439,
  2300131000, 1925981052, 1548590074, 1167686406, 782938269, 393925198, 0]

private def c169_out : List Nat :=
[0, 322611282, 644586629, 965925759, 1286628390, 1606694242, 1926123034, 2244914487, 2563068323, 2880584263,
  3197462030, 3513701348, 3829301941, 4144263533, 4458585850, 4772268618, 5085311564, 5397714415, 5709476900, 6020598747,
  6331079687, 6640919449, 6950117765, 7258674366, 7566588985, 7873861354, 8180491208, 8486478281, 8791822308, 9096523025,
  9400580169, 9703993476, 10006762685, 10308887535, 10610367764, 10911203113, 11211393322, 11510938133, 11809837288, 12108090530,
  12405697602, 12702658248, 12998972213, 13294639243, 13589659084, 13884031482, 14177756186, 14470832943, 14763261503, 15055041615,
  15346173030, 15636655498, 15926488772, 16215672603, 16504206745, 16792090952, 17079324978, 17365908578, 17651841508, 17937123524,
  18221754384, 18505733846, 18789061668, 19071737609, 19353761429, 19635132888, 19915851748, 20195917771, 20475330719, 20754090356,
  21032196446, 21309648753, 21586447042, 21862591079, 22138080631, 22412915465, 22687095349, 22960620051, 23233489341, 23505702989,
  23777260765, 24048162440, 24318407786, 24587996576, 24856928583, 25125203580, 25392821342, 25659781644, 25926084262, 26191728972,
  26456715551, 26721043777, 26984713428, 27247724283, 27510076121, 27771768723, 28032801870, 28293175343, 28552888924, 28811942396,
  29070335542, 29328068147, 29585139994, 29841550870, 30097300560, 30352388850, 30606815528, 30860580381, 31113683198, 31366123768,
  31617901881, 31869017327, 32119469896, 32369259380, 32618385572, 32866848264, 33114647249, 33361782321, 33608253275, 33854059907,
  34099202012, 34343679386, 34587491827, 34830639132, 35073121099, 35314937528, 35556088218, 35796572969, 36036391582, 36275543858,
  36514029600, 36751848610, 36989000691, 37225485647, 37461303283, 37696453403, 37930935814, 38164750321, 38397896732, 38630374854,
  38862184495, 39093325464, 39323797571, 39553600625, 39782734437, 40011198819, 40238993582, 40466118538, 40692573501, 40918358284,
  41143472702, 41367916569, 41591689701, 41814791915, 42037223027, 42258982854, 42480071214, 42700487926, 42920232809, 43139305682,
  43357706366, 43575434682, 43792490452, 44008873498, 44224583642, 44439620708, 44653984520, 44867674903, 45080691681, 45293034681,
  45504703729, 45715698651, 45926019276, 46135665431, 46344636945, 46552933648, 46760555369, 46967501939, 47173773188, 47379368949,
  47584289053, 47788533333, 47992101623, 48194993756, 48397209567, 48598748890, 48799611561, 48999797416, 49199306291, 49398138024,
  49596292452, 49793769413, 49990568746, 50186690290, 50382133884, 50576899369, 50770986585, 50964395373, 51157125574, 51349177031,
  51540549586, 51731243082, 51921257362, 52110592270, 52299247650, 52487223346, 52674519204, 52861135070, 53047070789, 53232326208,
  53416901174, 53600795534, 53784009136, 53966541828, 54148393459, 54329563877, 54510052933, 54689860476, 54868986357, 55047430426,
  55225192535, 55402272536, 55578670281, 55754385622, 55929418413, 56103768507, 56277435758, 56450420021, 56622721151, 56794339004,
  56965273435, 57135524301, 57305091459, 57473974766, 57642174081, 57809689261, 57976520166, 58142666655, 58308128588, 58472905825,
  58636998228, 58800405658, 58963127977, 59125165047, 59286516732, 59447182895, 59607163401, 59766458114, 59925066899, 60082989623,
  60240226151, 60396776351, 60552640090, 60707817236, 60862307658, 61016111225, 61169227807, 61321657274, 61473399497, 61624454347,
  61774821697, 61924501419, 62073493387, 62221797474, 62369413555, 62516341504, 62662581197, 62808132511, 62952995322, 63097169507,
  63240654944, 63383451512, 63525559090, 63666977557, 63807706794, 63947746681, 64087097099, 64225757931, 64363729058, 64501010364,
  64637601732, 64773503047, 64908714193, 65043235055, 65177065518, 65310205469, 65442654795, 65574413382, 65705481119, 65835857893,
  65965543593, 66094538108, 66222841328, 66350453142, 66477373441, 66603602116, 66729139058, 66853984159, 66978137310, 67101598404,
  67224367333, 67346443990, 67467828269, 67588520063, 67708519265, 67827825770, 67946439472, 68064360265, 68181588044, 68298122704,
  68413964139, 68529112245, 68643566916, 68757328047, 68870395533, 68982769269, 69094449150, 69205435070, 69315726924, 69425324606,
  69534228010, 69642437030, 69749951559, 69856771489, 69962896714, 70068327125, 70173062614, 70277103073, 70380448393, 70483098466,
  70585053183, 70686312435, 70786876114, 70886744112, 70985916320, 71084392631, 71182172936, 71279257129, 71375645102, 71471336749,
  71566331963, 71660630639, 71754232671, 71847137955, 71939346386, 72030857861, 72121672277, 72211789532, 72301209525, 72389932155,
  72477957321, 72565284925, 72651914868, 72737847052, 72823081381, 72907617758, 72991456089, 73074596280, 73157038237, 73238781868,
  73319827082, 73400173789, 73479821899, 73558771323, 73637021974, 73714573766, 73791426614, 73867580433, 73943035140, 74017790652,
  74091846889, 74165203770, 74237861216, 74309819150, 74381077494, 74451636172, 74521495109, 74590654231, 74659113466, 74726872741,
  74793931985, 74860291128, 74925950101, 74990908836, 75055167265, 75118725322, 75181582941, 75243740058, 75305196608, 75365952528,
  75426007756, 75485362230, 75544015888, 75601968670, 75659220517, 75715771369, 75771621168, 75826769855, 75881217373, 75934963665,
  75988008673, 76040352341, 76091994613, 76142935433, 76193174746, 76242712495, 76291548625, 76339683081, 76387115807, 76433846747,
  76479875846, 76525203048, 76569828297, 76613751536, 76656972708, 76699491756, 76741308622, 76782423247, 76822835572, 76862545537,
  76901553080, 76939858140, 76977460653, 77014360556, 77050557782, 77086052265, 77120843936, 77154932726, 77188318562, 77221001371,
  77252981078, 77284257604, 77314830870, 77344700793, 77373867289, 77402330269, 77430089644, 77457145319, 77483497198, 77509145180,
  77534089161, 77558329033, 77581864684, 77604695997, 77626822850, 77648245118, 77668962668, 77688975363, 77708283059, 77726885606,
  77744782846, 77761974614, 77778460737, 77794241054, 77809315419, 77823683703, 77837345788, 77850301570, 77862550955, 77874093861,
  77884930218, 77895059968, 77904483063, 77913199466, 77921209152, 77928512105, 77935108320, 77940997802, 77946180565, 77950656635,
  77954426045, 77957488839, 77959845070, 77961494799, 77962438097, 77962675042, 77962205722, 77961030234, 77959148683, 77956561181,
  77953267849, 77949268814, 77944564212, 77939154185, 77933038882, 77926218459, 77918693079, 77910462910, 77901528128, 77891888914,
  77881545455, 77870497945, 77858746582, 77846291571, 77833133122, 77819271450, 77804706775, 77789439320, 77773469318, 77756797003,
  77739422612, 77721346388, 77702568577, 77683089429, 77662909198, 77642028141, 77620446520, 77598164598, 77575182641, 77551500920,
  77527119707, 77502039277, 77476259908, 77449781879, 77422605472, 77394730970, 77366158658, 77336888823, 77306921754, 77276257739,
  77244897069, 77212840035, 77180086930, 77146638046, 77112493676, 77077654114, 77042119653, 77005890586, 76968967207, 76931349807,
  76893038679, 76854034115, 76814336407, 76773945854, 76732862752, 76691087395, 76648620076, 76605461084, 76561610708, 76517069232,
  76471836939, 76425914110, 76379301025, 76331997959, 76284005183, 76235322965, 76185951569, 76135891253, 76085142273, 76033704880,
  75981579319, 75928765830, 75875264649, 75821076006, 75766200126, 75710637227, 75654387522, 75597451220, 75539828522, 75481519624,
  75422524714, 75362843973, 75302477573, 75241425680, 75179688451, 75117266035, 75054158572, 74990366193, 74925889021, 74860727168,
  74794880737, 74728349821, 74661134503, 74593234855, 74524650938, 74455382801, 74385430481, 74314794004, 74243473382, 74171468614,
  74098779688, 74025406574, 73951349231, 73876607602, 73801181615, 73725071182, 73648276198, 73570796542, 73492632075, 73413782640,
  73334248062, 73254028145, 73173122673, 73091531411, 73009254101, 72926290463, 72842640193, 72758302963, 72673278418, 72587566177,
  72501165832, 72414076945, 72326299047, 72237831638, 72148674185, 72058826118, 71968286830, 71877055675, 71785131965, 71692514968,
  71599203903, 71505197940, 71410496195, 71315097723, 71219001517, 71122206500, 71024711519, 70926515335, 70827616612, 70728013907,
  70627705641, 70526693684, 70424980250, 70322567699, 70219457820, 70115652380, 70011153100, 69905961704, 69800079896, 69693509359,
  69586251753, 69478308693, 69369681798, 69260372665, 69150382872, 69039713973, 68928367477, 68816344842, 68703647562, 68590277162,
  68476235036, 68361522531, 68246141082, 68130092077, 68013376908, 67895997089, 67777953913, 67659248623, 67539882470, 67419856740,
  67299172640, 67177831356, 67055834052, 66933181870, 66809875931, 66685917365, 66561307278, 66436046726, 66310136741, 66183578366,
  66056372621, 65928520567, 65800023180, 65670881317, 65541095877, 65410667737, 65279598306, 65147887952, 65015537517, 64882547820,
  64748919656, 64614653798, 64479750996, 64344211976, 64208037441, 64071228035, 63933784414, 63795707211, 63656997033, 63517654465,
  63377680066, 63237074334, 63095837781, 62953970892, 62811474129, 62668347927, 62524592658, 62380208707, 62235196434, 62089556171,
  61943288226, 61796392879, 61648870383, 61500720964, 61351944781, 61202542005, 61052512780, 60901857222, 60750575417, 60598667425,
  60446133793, 60292975471, 60139192331, 59984784301, 59829751190, 59674092776, 59517808896, 59360899263, 59203363557, 59045201987,
  58886414164, 58726999662, 58566958022, 58406288749, 58244991312, 58083065144, 57920509742, 57757324463, 57593508626, 57429061510,
  57263982461, 57098270676, 56931925312, 56764945594, 56597330592, 56429079672, 56260191927, 56090666288, 55920501638, 55749696813,
  55578250600, 55406161857, 55233429267, 55060051459, 54886027009, 54711354436, 54536032335, 54360059108, 54183433096, 54006152577,
  53828215969, 53649621526, 53470367125, 53290450896, 53109870824, 52928624684, 52746710419, 52564125627, 52380868131, 52196935325,
  52012324744, 51827033768, 51641059668, 51454399637, 51267050741, 51079009913, 50890273992, 50700839694, 50510703611, 50319862214,
  50128311803, 49936048676, 49743068826, 49549368079, 49354942088, 49159786320, 48963896043, 48767266315, 48569891967, 48371767589,
  48172887513, 47973245857, 47772836349, 47571652385, 47369687005, 47166932853, 46963382137, 46759026587, 46553857397, 46347865185,
  46141039848, 45933370503, 45724845369, 45515451606, 45305175126, 45094000303, 44881909620, 44668883132, 44454896803, 44240520933,
  44025815360, 43810807331, 43595402425, 43379598839, 43163390484, 42946779785, 42729764883, 42512343898, 42294514929, 42076271669,
  41857616569, 41638547669, 41419062986, 41199160519, 40978833723, 40758075967, 40536894295, 40315295833, 40093259969, 39870779845,
  39647872009, 39424529568, 39200755062, 38976570181, 38751939149, 38526854822, 38301319691, 38075341185, 37848907098, 37622015000,
  37394662422, 37166846887, 36938565876, 36709821942, 36480612537, 36250929907, 36020771396, 35790139592, 35559031806, 35327455959,
  35095398668, 34862840946, 34629790733, 34396245145, 34162294874, 33927765617, 33692737657, 33457207980, 33221173529, 32984631207,
  32747577872, 32510010339, 32271925378, 32033313812, 31794178224, 31554515243, 31314321448, 31073593369, 30832327482, 30590514022,
  30348155557, 30105248402, 29861788828, 29617773023, 29373190660, 29128044295, 28882329959, 28636043593, 28389181084, 28141738252,
  27893710850, 27645094556, 27395878052, 27146063806, 26895647275, 26644623835, 26392988781, 26140737327, 25887952373, 25634702292,
  25380805739, 25126272321, 24871081754, 24615228531, 24358722433, 24101542366, 23843682530, 23585232035, 23326089682, 23066249283,
  22805704554, 22544449052, 22282476212, 22019779350, 21756368755, 21492220257, 21227326726, 20961680837, 20695293136, 20428137933,
  20160207429, 19891512323, 19622025667, 19351796643, 19080778382, 18808942617, 18536280332, 18262782237, 17988438824, 17713261190,
  17437218410, 17160300190, 16882495975, 16603794871, 16324208174, 16043701854, 15762264039, 15479882524, 15196579033, 14912324397,
  14627053215, 14340806015, 14053556303, 13765266944, 13475963773, 13185586607, 12894170845, 12601642065, 12308021441, 12013280152,
  11717397345, 11420357078, 11122135043, 10822705727, 10522050194, 10220144769, 9916964909, 9612486844, 9306678213, 8999534927,
  8691001598, 8381046336, 8069635517, 7756733335, 7442301518, 7126300201, 6808685736, 6489412595, 6168431326, 5845700357,
  5521147685, 5194711352, 4866324151, 4535912356, 4203395041, 3868683505, 3531678862, 3192275160, 2850340827, 2505734302,
  2158292714, 1807825455, 1454108571, 1096868254, 735769143, 370383610, 0]

private def c170_m0 : List Nat :=
[0, 290382506, 580162619, 869340295, 1157915490, 1445888159, 1733258259, 2020025745, 2306190575, 2591752704,
  2876712089, 3161068686, 3444822453, 3727973346, 4010521322, 4292466338, 4573808352, 4854547320, 5134683200, 5414215950,
  5693145528, 5971471891, 6249194997, 6526314805, 6802831272, 7078744357, 7354054019, 7628760215, 7902862905, 8176362048,
  8449257602, 8721549527, 8993237782, 9264322326, 9534803119, 9804680121, 10073953292, 10342622591, 10610687979, 10878149415,
  11145006861, 11411260276, 11676909622, 11941954859, 12206395949, 12470232852, 12733465530, 12996093944, 13258118056, 13519537827,
  13780353220, 14040564196, 14300170718, 14559172748, 14817570249, 15075363183, 15332551514, 15589135204, 15845114216, 16100488514,
  16355258061, 16609422821, 16862982758, 17115937835, 17368288017, 17620033269, 17871173554, 18121708837, 18371639084, 18620964259,
  18869684327, 19117799253, 19365309003, 19612213543, 19858512839, 20104206856, 20349295561, 20593778920, 20837656899, 21080929465,
  21323596585, 21565658226, 21807114354, 22047964938, 22288209944, 22527849341, 22766883096, 23005311177, 23243133552, 23480350189,
  23716961057, 23952966124, 24188365359, 24423158731, 24657346209, 24890927762, 25123903360, 25356272972, 25588036567, 25819194115,
  26049745586, 26279690950, 26509030178, 26737763239, 26965890104, 27193410743, 27420325127, 27646633227, 27872335014, 28097430458,
  28321919531, 28545802203, 28769078446, 28991748232, 29213811531, 29435268316, 29656118557, 29876362227, 30095999297, 30315029739,
  30533453524, 30751270625, 30968481013, 31185084661, 31401081541, 31616471625, 31831254885, 32045431293, 32259000822, 32471963444,
  32684319132, 32896067858, 33107209595, 33317744316, 33527671993, 33736992599, 33945706107, 34153812490, 34361311721, 34568203774,
  34774488621, 34980166236, 35185236592, 35389699663, 35593555422, 35796803843, 35999444900, 36201478567, 36402904818, 36603723627,
  36803934968, 37003538815, 37202535143, 37400923927, 37598705141, 37795878760, 37992444759, 38188403114, 38383753799, 38578496790,
  38772632063, 38966159593, 39159079357, 39351391330, 39543095489, 39734191810, 39924680270, 40114560845, 40303833513, 40492498251,
  40680555036, 40868003845, 41054844657, 41241077449, 41426702200, 41611718888, 41796127491, 41979927989, 42163120360, 42345704584,
  42527680641, 42709048510, 42889808171, 43069959605, 43249502791, 43428437711, 43606764346, 43784482677, 43961592685, 44138094353,
  44313987662, 44489272595, 44663949134, 44838017262, 45011476962, 45184328218, 45356571013, 45528205332, 45699231158, 45869648476,
  46039457271, 46208657528, 46377249233, 46545232371, 46712606928, 46879372890, 47045530244, 47211078977, 47376019076, 47540350528,
  47704073321, 47867187443, 48029692883, 48191589629, 48352877669, 48513556993, 48673627591, 48833089452, 48991942566, 49150186924,
  49307822516, 49464849333, 49621267366, 49777076607, 49932277047, 50086868678, 50240851492, 50394225482, 50546990640, 50699146960,
  50850694434, 51001633056, 51151962819, 51301683718, 51450795746, 51599298897, 51747193166, 51894478548, 52041155037, 52187222629,
  52332681318, 52477531100, 52621771971, 52765403926, 52908426960, 53050841070, 53192646251, 53333842500, 53474429812, 53614408184,
  53753777612, 53892538092, 54030689621, 54168232195, 54305165810, 54441490462, 54577206148, 54712312864, 54846810606, 54980699370,
  55113979152, 55246649947, 55378711752, 55510164562, 55641008372, 55771243177, 55900868972, 56029885751, 56158293509, 56286092239,
  56413281935, 56539862590, 56665834197, 56791196748, 56915950235, 57040094649, 57163629981, 57286556221, 57408873359, 57530581383,
  57651680281, 57772170040, 57892050647, 58011322088, 58129984349, 58248037415, 58365481270, 58482315899, 58598541286, 58714157415,
  58829164270, 58943561834, 59057350090, 59170529022, 59283098613, 59395058847, 59506409707, 59617151177, 59727283240, 59836805880,
  59945719082, 60054022829, 60161717107, 60268801900, 60375277193, 60481142972, 60586399223, 60691045933, 60795083088, 60898510676,
  61001328685, 61103537104, 61205135921, 61306125126, 61406504709, 61506274662, 61605434975, 61703985641, 61801926653, 61899258004,
  61995979688, 62092091701, 62187594038, 62282486696, 62376769672, 62470442964, 62563506570, 62655960491, 62747804727, 62839039279,
  62929664149, 63019679340, 63109084856, 63197880701, 63286066881, 63373643402, 63460610271, 63546967496, 63632715086, 63717853051,
  63802381401, 63886300148, 63969609304, 64052308882, 64134398895, 64215879359, 64296750289, 64377011702, 64456663614, 64535706044,
  64614139011, 64691962534, 64769176634, 64845781331, 64921776648, 64997162607, 65071939232, 65146106547, 65219664577, 65292613347,
  65364952883, 65436683213, 65507804363, 65578316362, 65648219239, 65717513024, 65786197746, 65854273436, 65921740125, 65988597845,
  66054846628, 66120486507, 66185517515, 66249939686, 66313753053, 66376957651, 66439553515, 66501540679, 66562919179, 66623689050,
  66683850328, 66743403048, 66802347246, 66860682959, 66918410222, 66975529071, 67032039542, 67087941671, 67143235494, 67197921046,
  67251998363, 67305467480, 67358328431, 67410581251, 67462225974, 67513262634, 67563691263, 67613511894, 67662724559, 67711329289,
  67759326115, 67806715066, 67853496171, 67899669458, 67945234953, 67990192683, 68034542672, 68078284943, 68121419519, 68163946421,
  68205865668, 68247177278, 68287881268, 68327977652, 68367466443, 68406347653, 68444621290, 68482287362, 68519345875, 68555796831,
  68591640230, 68626876071, 68661504350, 68695525059, 68728938189, 68761743728, 68793941659, 68825531964, 68856514621, 68886889605,
  68916656887, 68945816433, 68974368208, 69002312170, 69029648275, 69056376473, 69082496710, 69108008927, 69132913060, 69157209039,
  69180896790, 69203976232, 69226447278, 69248309833, 69269563798, 69290209064, 69310245516, 69329673030, 69348491473, 69366700703,
  69384300587, 69401291000, 69417671830, 69433442977, 69448604347, 69463155857, 69477097432, 69490429003, 69503150511, 69515261903,
  69526763135, 69537654170, 69547934978, 69557605537, 69566665830, 69575115849, 69582955592, 69590185062, 69596804270, 69602813232,
  69608211971, 69613000516, 69617178900, 69620747163, 69623705351, 69626053516, 69627791714, 69628920007, 69629438462, 69629347150,
  69628646147, 69627335533, 69625415393, 69622885816, 69619746894, 69615998723, 69611641404, 69606675041, 69601099741, 69594915615,
  69588122776, 69580721343, 69572711435, 69564093176, 69554866691, 69545032108, 69534589561, 69523539182, 69511881107, 69499615472,
  69486742417, 69473262082, 69459174611, 69444480147, 69429178836, 69413270825, 69396756261, 69379635293, 69361908071, 69343574745,
  69324635466, 69305090385, 69284939654, 69264183424, 69242821848, 69220855077, 69198283262, 69175106554, 69151325104, 69126939062,
  69101948576, 69076353795, 69050154866, 69023351934, 68995945144, 68967934639, 68939320559, 68910103045, 68880282233, 68849858259,
  68818831260, 68787201375, 68754968740, 68722133488, 68688695750, 68654655652, 68620013317, 68584768864, 68548922409, 68512474066,
  68475423945, 68437772150, 68399518783, 68360663938, 68321207706, 68281150172, 68240491416, 68199231512, 68157370529, 68114908530,
  68071845571, 68028181703, 67983916970, 67939051409, 67893585052, 67847517923, 67800850041, 67753581417, 67705712054, 67657241947,
  67608171082, 67558499437, 67508226982, 67457353678, 67405879475, 67353804315, 67301128129, 67247850840, 67193972359, 67139492587,
  67084411415, 67028728722, 66972444375, 66915558230, 66858070130, 66799979905, 66741287373, 66681992337, 66622094589, 66561593903,
  66500490042, 66438782751, 66376471761, 66313556787, 66250037526, 66185913659, 66121184849, 66055850741, 65989910959, 65923365110,
  65856212780, 65788453533, 65720086913, 65651112440, 65581529610, 65511337896, 65440536744, 65369125573, 65297103775, 65224470713,
  65151225718, 65077368092, 65002897101, 64927811976, 64852111912, 64775796064, 64698863546, 64621313426, 64543144727, 64464356420,
  64384947424, 64304916598, 64224262738, 64142984572, 64061080752, 63978549844, 63895390320, 63811600544, 63727178747, 63642126366,
  63556444819, 63470135867, 63383201421, 63295642827, 63207461411, 63118658455, 63029235249, 62939193063, 62848533150, 62757256744,
  62665365034, 62572859217, 62479740472, 62386009958, 62291668816, 62196718142, 62101158986, 62004992434, 61908219607, 61810841499,
  61712859057, 61614273320, 61515085280, 61415295938, 61314906418, 61213917625, 61112330419, 61010145667, 60907364277, 60803987078,
  60700014881, 60595448477, 60490288638, 60384536117, 60278191677, 60171256062, 60063729966, 59955614063, 59846909038, 59737615557,
  59627734328, 59517265976, 59406211011, 59294569987, 59182343438, 59069532427, 58956136986, 58842157620, 58727594812, 58612449025,
  58496720701, 58380410260, 58263518102, 58146044605, 58027990092, 57909354897, 57790139334, 57670343694, 57549968247, 57429013240,
  57307478861, 57185365312, 57062672772, 56939401398, 56815551323, 56691122618, 56566115369, 56440529638, 56314365464, 56187622859,
  56060301813, 55932402290, 55803924228, 55674867500, 55545231994, 55415017571, 55284224067, 55152851290, 55020899022, 54888367534,
  54755257497, 54621568511, 54487300235, 54352452212, 54217023953, 54081015032, 53944424899, 53807252975, 53669499208, 53531162950,
  53392243522, 53252740211, 53112652271, 52971978921, 52830719346, 52688872795, 52546438381, 52403415179, 52259802227, 52115598631,
  51970803350, 51825415305, 51679433484, 51532856724, 51385684158, 51237914648, 51089546896, 50940579560, 50791011250, 50640840529,
  50490066033, 50338686225, 50186699516, 50034104264, 49880898773, 49727081423, 49572650404, 49417603846, 49261939819, 49105656532,
  48948752032, 48791223994, 48633070344, 48474288866, 48314877137, 48154832900, 47994153559, 47832836740, 47670879646, 47508279621,
  47345033855, 47181139431, 47016593356, 46851392512, 46685533649, 46519013424, 46351828376, 46183974918, 46015449346, 45846247787,
  45676366366, 45505800905, 45334547064, 45162600331, 44989956008, 44816609201, 44642554810, 44467787508, 44292301731, 44116091659,
  43939151259, 43761474112, 43583053471, 43403882233, 43223952905, 43043257561, 42861787799, 42679534686, 42496488718, 42312639673,
  42127976555, 41942487477, 41756159499, 41568978441, 41380928594, 41191992370, 41002149769, 40811376722, 40620215874, 40428665485,
  40236785394, 40044602847, 39852023423, 39659045319, 39465662446, 39271877229, 39077687809, 38883092306, 38688088819, 38492671041,
  38296841423, 38100598004, 37903938803, 37706861818, 37509360503, 37311428229, 37113072038, 36914299057, 36715088675, 36515434033,
  36315351678, 36114834719, 35913885695, 35712526296, 35510720745, 35308461899, 35105752250, 34902599225, 34698990619, 34494924002,
  34290396906, 34085406853, 33879951323, 33674032871, 33467648947, 33260791798, 33053458768, 32845652445, 32637370141, 32428619775,
  32219387966, 32009655726, 31799430995, 31588710888, 31377586099, 31165882324, 30953679846, 30740975650, 30527766681, 30314049840,
  30099821986, 29885079934, 29669820455, 29454034371, 29237724265, 29020886766, 28803518453, 28585615856, 28367175451, 28148187473,
  27928654490, 27708572817, 27487938725, 27266748401, 27044991520, 26822670637, 26599781783, 26376320899, 26152283872, 25927666522,
  25702464601, 25476673789, 25250282767, 25023294003, 24795702954, 24567504996, 24338695424, 24109269451, 23879309979, 23648885379,
  23417814308, 23186106372, 22953741286, 22720713545, 22487032929, 22252678344, 22017643989, 21782018976, 21545702104, 21308687186,
  21070967939, 20832537918, 20593390560, 20353519180, 20112934067, 19871611051, 19629543002, 19386722595, 19143160375, 18898830654,
  18653725632, 18407856008, 18161194834, 17913791292, 17665598513, 17416588230, 17166751427, 16916078814, 16664560882, 16412208729,
  16158991431, 15904898693, 15649919960, 15394044338, 15137283123, 14879602285, 14620989952, 14361433918, 14100955908, 13839526754,
  13577081053, 13313659335, 13049235105, 12783771227, 12517293538, 12249741854, 11981151574, 11711448276, 11440653134, 11168737327,
  10895680002, 10621465217, 10346068664, 10069464829, 9791634778, 9512554835, 9232200457, 8950547873, 8667564724, 8383246919,
  8097539072, 7810409292, 7521823955, 7231747255, 6940140920, 6646965085, 6352176102, 6055728442, 5757572655, 5457667168,
  5155939977, 4852329126, 4546767407, 4239181094, 3929489261, 3617603207, 3303424046, 2986845826, 2667736975, 2345955932,
  2021339826, 1693698048, 1362806646, 1028391810, 690118180, 347558128, 0]

private def c170_out : List Nat :=
[0, 289141659, 577682476, 865622420, 1152961457, 1439699556, 1725836684, 2011372809, 2296307900, 2580641924,
  2864374849, 3147506644, 3430037277, 3711966716, 3993294930, 4274021888, 4554147558, 4833671909, 5112594909, 5390916528,
  5668636735, 5945755498, 6222272787, 6498188572, 6773502821, 7048215504, 7322326591, 7595836051, 7868743855, 8141049972,
  8412754372, 8683857025, 8954357901, 9224256971, 9493554205, 9762249573, 10030343046, 10297834595, 10564724191, 10831011804,
  11096697406, 11361780968, 11626262461, 11890141856, 12153419125, 12416094239, 12678167171, 12939637891, 13200506372, 13460772586,
  13720436506, 13979498103, 14237957350, 14495814219, 14753068684, 15009720717, 15265770290, 15521217377, 15776061951, 16030303986,
  16283943454, 16536980330, 16789414586, 17041246197, 17292475137, 17543101379, 17793124898, 18042545668, 18291363664, 18539578860,
  18787191231, 19034200752, 19280607397, 19526411142, 19771611962, 20016209832, 20260204728, 20503596625, 20746385499, 20988571326,
  21230154082, 21471133743, 21711510285, 21951283684, 22190453917, 22429020961, 22666984792, 22904345387, 23141102723, 23377256778,
  23612807528, 23847754951, 24082099024, 24315839725, 24548977031, 24781510920, 25013441370, 25244768359, 25475491865, 25705611866,
  25935128341, 26164041268, 26392350625, 26620056391, 26847158544, 27073657064, 27299551929, 27524843118, 27749530610, 27973614383,
  28197094417, 28419970691, 28642243185, 28863911877, 29084976747, 29305437774, 29525294937, 29744548216, 29963197590, 30181243039,
  30398684542, 30615522079, 30831755629, 31047385172, 31262410687, 31476832154, 31690649552, 31903862861, 32116472061, 32328477132,
  32539878053, 32750674804, 32960867365, 33170455715, 33379439835, 33587819704, 33795595302, 34002766609, 34209333605, 34415296271,
  34620654586, 34825408530, 35029558084, 35233103227, 35436043940, 35638380204, 35840111998, 36041239303, 36241762100, 36441680369,
  36640994091, 36839703247, 37037807817, 37235307783, 37432203125, 37628493825, 37824179864, 38019261223, 38213737883, 38407609826,
  38600877034, 38793539488, 38985597170, 39177050062, 39367898147, 39558141406, 39747779822, 39936813378, 40125242056, 40313065839,
  40500284710, 40686898652, 40872907648, 41058311682, 41243110738, 41427304799, 41610893850, 41793877874, 41976256856, 42158030781,
  42339199633, 42519763397, 42699722059, 42879075603, 43057824015, 43235967281, 43413505387, 43590438319, 43766766064, 43942488608,
  44117605938, 44292118041, 44466024905, 44639326516, 44812022863, 44984113934, 45155599716, 45326480199, 45496755371, 45666425221,
  45835489738, 46003948912, 46171802732, 46339051188, 46505694271, 46671731971, 46837164278, 47001991184, 47166212679, 47329828756,
  47492839405, 47655244619, 47817044390, 47978238711, 48138827574, 48298810972, 48458188898, 48616961346, 48775128309, 48932689781,
  49089645757, 49245996230, 49401741196, 49556880649, 49711414584, 49865342996, 50018665881, 50171383235, 50323495054, 50475001333,
  50625902069, 50776197259, 50925886899, 51074970986, 51223449517, 51371322489, 51518589899, 51665251745, 51811308025, 51956758737,
  52101603878, 52245843446, 52389477440, 52532505858, 52674928698, 52816745958, 52957957637, 53098563733, 53238564245, 53377959171,
  53516748510, 53654932261, 53792510422, 53929482992, 54065849969, 54201611351, 54336767137, 54471317325, 54605261914, 54738600901,
  54871334284, 55003462061, 55134984230, 55265900787, 55396211730, 55525917055, 55655016759, 55783510839, 55911399290, 56038682107,
  56165359286, 56291430821, 56416896707, 56541756937, 56666011504, 56789660401, 56912703620, 57035141153, 57156972990, 57278199121,
  57398819535, 57518834221, 57638243166, 57757046358, 57875243783, 57992835427, 58109821276, 58226201315, 58341975530, 58457143904,
  58571706423, 58685663071, 58799013831, 58911758688, 59023897626, 59135430629, 59246357681, 59356678766, 59466393868, 59575502972,
  59684006062, 59791903122, 59899194138, 60005879095, 60111957978, 60217430773, 60322297466, 60426558044, 60530212494, 60633260804,
  60735702961, 60837538954, 60938768772, 61039392404, 61139409841, 61238821073, 61337626091, 61435824888, 61533417455, 61630403786,
  61726783875, 61822557717, 61917725306, 62012286639, 62106241712, 62199590523, 62292333070, 62384469352, 62475999369, 62566923121,
  62657240609, 62746951836, 62836056804, 62924555517, 63012447980, 63099734198, 63186414177, 63272487924, 63357955446, 63442816752,
  63527071852, 63610720755, 63693763473, 63776200018, 63858030402, 63939254638, 64019872741, 64099884725, 64179290606, 64258090401,
  64336284127, 64413871802, 64490853445, 64567229076, 64642998714, 64718162381, 64792720098, 64866671888, 64940017773, 65012757777,
  65084891924, 65156420240, 65227342750, 65297659480, 65367370456, 65436475707, 65504975260, 65572869143, 65640157386, 65706840018,
  65772917069, 65838388570, 65903254551, 65967515043, 66031170078, 66094219688, 66156663905, 66218502762, 66279736291, 66340364525,
  66400387497, 66459805240, 66518617788, 66576825173, 66634427429, 66691424589, 66747816687, 66803603755, 66858785826, 66913362933,
  66967335108, 67020702384, 67073464792, 67125622363, 67177175129, 67228123120, 67278466366, 67328204896, 67377338740, 67425867925,
  67473792478, 67521112425, 67567827793, 67613938605, 67659444885, 67704346656, 67748643939, 67792336754, 67835425120, 67877909054,
  67919788572, 67961063688, 68001734416, 68041800766, 68081262748, 68120120370, 68158373637, 68196022552, 68233067118, 68269507333,
  68305343194, 68340574695, 68375201829, 68409224584, 68442642947, 68475456902, 68507666429, 68539271505, 68570272105, 68600668199,
  68630459754, 68659646733, 68688229095, 68716206796, 68743579787, 68770348014, 68796511419, 68822069938, 68847023504, 68871372043,
  68895115475, 68918253716, 68940786674, 68962714251, 68984036342, 69004752835, 69024863610, 69044368539, 69063267484, 69081560299,
  69099246846, 69116326996, 69132800632, 69148667649, 69163927950, 69178581446, 69192628056, 69206067708, 69218900338, 69231125888,
  69242744309, 69253755558, 69264159601, 69273956410, 69283145964, 69291728248, 69299703256, 69307070985, 69313831441, 69319984636,
  69325530586, 69330469314, 69334800849, 69338525225, 69341642482, 69344152666, 69346055829, 69347352026, 69348041319, 69348123773,
  69347599458, 69346468448, 69344730822, 69342386663, 69339436058, 69335879097, 69331715875, 69326946489, 69321571041, 69315589635,
  69309002379, 69301809385, 69294010767, 69285606642, 69276597129, 69266982349, 69256762430, 69245937498, 69234507683, 69222473115,
  69209833926, 69196590252, 69182742228, 69168289993, 69153233685, 69137573445, 69121309413, 69104441733, 69086970547, 69068895999,
  69050218233, 69030937395, 69011053629, 68990567080, 68969477894, 68947786215, 68925492188, 68902595958, 68879097668, 68854997461,
  68830295480, 68804991866, 68779086759, 68752580299, 68725472622, 68697763865, 68669454163, 68640543648, 68611032450, 68580920699,
  68550208523, 68518896056, 68486983426, 68454470761, 68421358183, 68387645812, 68353333764, 68318422152, 68282911084, 68246800667,
  68210091005, 68172782195, 68134874331, 68096367501, 68057261789, 68017557273, 67977254026, 67936352115, 67894851602, 67852752543,
  67810054987, 67766758978, 67722864553, 67678371743, 67633280571, 67587591056, 67541303210, 67494417036, 67446932530, 67398849680,
  67350168465, 67300888857, 67251010818, 67200534302, 67149459253, 67097785605, 67045513283, 66992642202, 66939172267, 66885103371,
  66830435398, 66775168221, 66719301700, 66662835683, 66605770006, 66548104493, 66489838954, 66430973186, 66371506973, 66311440084,
  66250772273, 66189503279, 66127632826, 66065160621, 66002086356, 65938409704, 65874130321, 65809247844, 65743761892, 65677672065,
  65610977940, 65543679076, 65475775009, 65407265253, 65338149297, 65268426607, 65198096622, 65127158754, 65055612388, 64983456881,
  64910691557, 64837315710, 64763328600, 64688729452, 64613517453, 64537691751, 64461251453, 64384195621, 64306523271, 64228233368,
  64149324823, 64069796489, 63989647155, 63908875542, 63827480295, 63745459974, 63662813044, 63579537862, 63495632653, 63411098842,
  63325937835, 63240151381, 63153741381, 63066709168, 62979056057, 62890783320, 62801892234, 62712384059, 62622260037, 62531521390,
  62440169296, 62348204942, 62255629495, 62162444103, 62068649897, 61974247963, 61879239340, 61783625103, 61687406363, 61590584103,
  61493159260, 61395132862, 61296505892, 61197279340, 61097454320, 60997031728, 60896012412, 60794397231, 60692187081, 60589382783,
  60485985138, 60381994927, 60277412912, 60172239836, 60066476454, 59960123499, 59853181656, 59745651590, 59637533977, 59528829473,
  59419538777, 59309662505, 59199201158, 59088155281, 58976525398, 58864312564, 58751516802, 58638138608, 58524178457, 58409636802,
  58294514077, 58178810694, 58062527043, 57945663495, 57828220363, 57710197973, 57591596631, 57472416620, 57352658201, 57232321613,
  57111407036, 56989914664, 56867844668, 56745197196, 56621972373, 56498170263, 56373790944, 56248834470, 56123300872, 55997190155,
  55870502300, 55743237264, 55615394978, 55486975306, 55357978129, 55228403301, 55098250650, 54967519978, 54836211058, 54704324154,
  54571859930, 54438817979, 54305197953, 54170999386, 54036221784, 53900864713, 53764927617, 53628409909, 53491311530, 53353631826,
  53215370110, 53076525663, 52937097732, 52797085529, 52656488232, 52515305085, 52373535193, 52231177625, 52088231412, 51944695653,
  51800569302, 51655851272, 51510540545, 51364635952, 51218136620, 51071041404, 50923349001, 50775058062, 50626167191, 50476674944,
  50326579952, 50175880671, 50024575507, 49872662811, 49720140882, 49567008094, 49413262630, 49258902616, 49103926115, 48948331330,
  48792116303, 48635278702, 48477816449, 48319727321, 48161008890, 48001658894, 47841674731, 47681054022, 47519793963, 47357891893,
  47195344997, 47032150353, 46868304962, 46703805701, 46538649314, 46372832454, 46206351654, 46039203323, 45871383750, 45702889058,
  45533715366, 45363858492, 45193314091, 45022077645, 44850144451, 44677509611, 44504168019, 44330114344, 44155343018, 43979848214,
  43803623895, 43626663637, 43448960689, 43270507944, 43091297903, 42911322635, 42730573734, 42549042262, 42366718711, 42183592853,
  41999653690, 41814889329, 41629286825, 41442831994, 41255509123, 41067300620, 40878186479, 40688142628, 40497710976, 40306889783,
  40115738888, 39924285537, 39732435309, 39540186400, 39347532723, 39154476702, 38961016478, 38767150171, 38572875880, 38378187298,
  38183086876, 37987572653, 37791642648, 37595294859, 37398522740, 37201319662, 37003692667, 36805648882, 36607167696, 36408242250,
  36208889091, 36009101328, 35808881500, 35608251296, 35407174941, 35205645291, 35003664838, 34801241009, 34598361599, 34395024178,
  34191226278, 33986965421, 33782239087, 33577049831, 33371395103, 33165267150, 32958663316, 32751586189, 32544033080, 32336011910,
  32127509296, 31918506252, 31709010716, 31499019805, 31288624212, 31077649633, 30866176351, 30654201351, 30441721578, 30228733933,
  30015235275, 29801222419, 29586692136, 29371635247, 29156054337, 28939946034, 28723306917, 28506133516, 28288422307, 28070163524,
  27851359737, 27632007260, 27412102364, 27191641236, 26970613551, 26749021864, 26526862206, 26304130517, 26080822685, 25856934531,
  25632461806, 25407400190, 25181738364, 24955478796, 24728616943, 24501148181, 24273067805, 24044371028, 23815140751, 23585445347,
  23355103472, 23124124732, 22892488842, 22660190296, 22427238876, 22193613486, 21959308327, 21724412509, 21488824833, 21252539111,
  21015549060, 20777848235, 20539430073, 20300287889, 20060431972, 19819838152, 19578499298, 19336408086, 19093575062, 18849974537,
  18605598711, 18360458283, 18114526305, 17867851959, 17620388376, 17372107289, 17122999681, 16873056263, 16622267527, 16370644570,
  16118156468, 15864792926, 15610543389, 15355396963, 15099364943, 14842413301, 14584530164, 14325703326, 14065954512, 13805254553,
  13543538048, 13280845525, 13017150491, 12752415809, 12486667316, 12219844828, 11951983744, 11683009642, 11412943696, 11141757085,
  10869428956, 10595943366, 10321276008, 10045401369, 9768300513, 9489949765, 9210324583, 8929401195, 8647147241, 8363558632,
  8078579981, 7792179397, 7504323256, 7214975752, 6924098613, 6631651973, 6337592185, 6041873721, 5744447130, 5445270839,
  5144272844, 4841391189, 4536558666, 4229701549, 3920738912, 3609582054, 3296132088, 2980283064, 2661903409, 2340851561,
  2016964651, 1690052069, 1359889863, 1026204223, 688659789, 346828933, 0]

private def c171_out : List Nat :=
[0, 285918776, 571241756, 855968927, 1140100276, 1423635791, 1706575460, 1988919270, 2270667208, 2551819261,
  2832375417, 3112335664, 3391699989, 3670468380, 3948640825, 4226217311, 4503197825, 4779582356, 5055370891, 5330563418,
  5605159925, 5879160400, 6152564831, 6425373205, 6697585511, 6969201737, 7240221870, 7510645899, 7780473812, 8049705597,
  8318341243, 8586380738, 8853824070, 9120671227, 9386922198, 9652576971, 9917635535, 10182097879, 10445963991, 10709233860,
  10971907475, 11233984824, 11495465897, 11756350682, 12016639168, 12276331344, 12535427200, 12793926724, 13051829906, 13309136735,
  13565847200, 13821961291, 14077478997, 14332400308, 14586725213, 14840453702, 15093585764, 15346121390, 15598060569, 15849403291,
  16100149546, 16350299324, 16599852615, 16848809409, 17097169696, 17344933467, 17592100712, 17838671422, 18084645587, 18330023197,
  18574804243, 18818988716, 19062576607, 19305567906, 19547962604, 19789760692, 20030962162, 20271567004, 20511575209, 20750986768,
  20989801673, 21228019915, 21465641485, 21702666375, 21939094576, 22174926080, 22410160878, 22644798962, 22878840323, 23112284953,
  23345132844, 23577383988, 23809038376, 24040096000, 24270556853, 24500420926, 24729688211, 24958358700, 25186432385, 25413909258,
  25640789311, 25867072536, 26092758926, 26317848472, 26542341166, 26766237001, 26989535968, 27212238060, 27434343268, 27655851585,
  27876763003, 28097077513, 28316795107, 28535915778, 28754439517, 28972366316, 29189696167, 29406429061, 29622564990, 29838103946,
  30053045920, 30267390904, 30481138890, 30694289869, 30906843833, 31118800772, 31330160679, 31540923544, 31751089359, 31960658115,
  32169629804, 32378004416, 32585781943, 32792962376, 32999545706, 33205531924, 33410921021, 33615712989, 33819907818, 34023505499,
  34226506024, 34428909383, 34630715567, 34831924568, 35032536376, 35232550982, 35431968378, 35630788554, 35829011502, 36026637212,
  36223665676, 36420096885, 36615930830, 36811167502, 37005806893, 37199848994, 37393293796, 37586141290, 37778391468, 37970044321,
  38161099841, 38351558020, 38541418850, 38730682322, 38919348428, 39107417160, 39294888510, 39481762470, 39668039032, 39853718189,
  40038799933, 40223284257, 40407171153, 40590460614, 40773152633, 40955247203, 41136744317, 41317643968, 41497946150, 41677650856,
  41856758080, 42035267815, 42213180056, 42390494797, 42567212032, 42743331755, 42918853961, 43093778644, 43268105799, 43441835422,
  43614967507, 43787502050, 43959439046, 44130778491, 44301520381, 44471664712, 44641211480, 44810160682, 44978512314, 45146266372,
  45313422854, 45479981757, 45645943078, 45811306814, 45976072963, 46140241523, 46303812492, 46466785868, 46629161649, 46790939834,
  46952120421, 47112703410, 47272688799, 47432076588, 47590866776, 47749059363, 47906654348, 48063651731, 48220051513, 48375853693,
  48531058272, 48685665250, 48839674628, 48993086407, 49145900588, 49298117172, 49449736159, 49600757552, 49751181351, 49901007559,
  50050236176, 50198867205, 50346900647, 50494336504, 50641174779, 50787415473, 50933058588, 51078104127, 51222552091, 51366402483,
  51509655305, 51652310559, 51794368248, 51935828374, 52076690939, 52216955945, 52356623394, 52495693288, 52634165629, 52772040419,
  52909317660, 53045997353, 53182079500, 53317564102, 53452451160, 53586740675, 53720432648, 53853527079, 53986023969, 54117923318,
  54249225125, 54379929390, 54510036111, 54639545288, 54768456918, 54896770999, 55024487529, 55151606505, 55278127923, 55404051779,
  55529378068, 55654106784, 55778237922, 55901771475, 56024707435, 56147045794, 56268786543, 56389929672, 56510475171, 56630423028,
  56749773232, 56868525770, 56986680629, 57104237795, 57221197255, 57337558995, 57453323000, 57568489256, 57683057748, 57797028462,
  57910401382, 58023176492, 58135353778, 58246933224, 58357914815, 58468298537, 58578084374, 58687272311, 58795862333, 58903854426,
  59011248576, 59118044768, 59224242989, 59329843226, 59434845465, 59539249694, 59643055901, 59746264073, 59848874200, 59950886270,
  60052300273, 60153116199, 60253334039, 60352953783, 60451975424, 60550398953, 60648224364, 60745451650, 60842080805, 60938111824,
  61033544703, 61128379437, 61222616023, 61316254459, 61409294743, 61501736873, 61593580849, 61684826672, 61775474342, 61865523861,
  61954975231, 62043828456, 62132083539, 62219740486, 62306799301, 62393259991, 62479122562, 62564387023, 62649053381, 62733121646,
  62816591827, 62899463935, 62981737981, 63063413977, 63144491936, 63224971871, 63304853797, 63384137728, 63462823679, 63540911667,
  63618401708, 63695293820, 63771588021, 63847284330, 63922382766, 63996883348, 64070786097, 64144091035, 64216798182, 64288907561,
  64360419195, 64431333107, 64501649320, 64571367859, 64640488749, 64709012015, 64776937682, 64844265776, 64910996324, 64977129352,
  65042664887, 65107602957, 65171943589, 65235686810, 65298832649, 65361381134, 65423332293, 65484686154, 65545442746, 65605602097,
  65665164235, 65724129189, 65782496987, 65840267657, 65897441227, 65954017724, 66009997176, 66065379610, 66120165053, 66174353531,
  66227945070, 66280939695, 66333337431, 66385138303, 66436342334, 66486949547, 66536959964, 66586373607, 66635190496, 66683410650,
  66731034088, 66778060828, 66824490885, 66870324275, 66915561012, 66960201108, 67004244574, 67047691420, 67090541654, 67132795283,
  67174452311, 67215512741, 67255976574, 67295843810, 67335114445, 67373788474, 67411865890, 67449346683, 67486230840, 67522518347,
  67558209187, 67593303339, 67627800780, 67661701484, 67695005421, 67727712559, 67759822861, 67791336288, 67822252796, 67852572338,
  67882294862, 67911420312, 67939948628, 67967879746, 67995213595, 68021950101, 68048089183, 68073630756, 68098574728, 68122921001,
  68146669470, 68169820025, 68192372546, 68214326908, 68235682976, 68256440607, 68276599647, 68296159953, 68315121391, 68333483834,
  68351247166, 68368411284, 68384976091, 68400941500, 68416307431, 68431073811, 68445240575, 68458807665, 68471775032, 68484142631,
  68495910426, 68507078388, 68517646493, 68527614725, 68536983073, 68545751533, 68553920106, 68561488800, 68568457629, 68574826611,
  68580595770, 68585765135, 68590334742, 68594304631, 68597674848, 68600445443, 68602616471, 68604187991, 68605160067, 68605532767,
  68605306162, 68604480328, 68603055344, 68601031293, 68598408262, 68595186340, 68591365621, 68586946200, 68581928177, 68576311654,
  68570096737, 68563283534, 68555872154, 68547862709, 68539255317, 68530050094, 68520247159, 68509846633, 68498848638, 68487253298,
  68475060739, 68462271088, 68448884473, 68434901022, 68420320866, 68405144136, 68389370963, 68373001480, 68356035819, 68338474113,
  68320316495, 68301563099, 68282214057, 68262269502, 68241729566, 68220594380, 68198864076, 68176538785, 68153618636, 68130103757,
  68105994276, 68081290319, 68055992010, 68030099472, 68003612827, 67976532193, 67948857688, 67920589427, 67891727526, 67862272104,
  67832223276, 67801581156, 67770345852, 67738517471, 67706096115, 67673081882, 67639474867, 67605275163, 67570482859, 67535098039,
  67499120783, 67462551165, 67425389254, 67387635115, 67349288806, 67310350381, 67270819887, 67230697366, 67189982854, 67148676380,
  67106777968, 67064287634, 67021205387, 66977531232, 66933265167, 66888407181, 66842957257, 66796915368, 66750281481, 66703055552,
  66655237531, 66606827357, 66557824961, 66508230263, 66458043175, 66407263599, 66355891425, 66303926534, 66251368797, 66198218073,
  66144474209, 66090137040, 66035206390, 65979682069, 65923563876, 65866851594, 65809544995, 65751643835, 65693147857, 65634056787,
  65574370337, 65514088203, 65453210064, 65391735583, 65329664403, 65266996152, 65203730436, 65139866844, 65075404944, 65010344284,
  64944684389, 64878424763, 64811564886, 64744104213, 64676042174, 64607378173, 64538111586, 64468241760, 64397768012, 64326689627,
  64255005858, 64182715923, 64109819002, 64036314237, 63962200728, 63887477532, 63812143659, 63736198070, 63659639672, 63582467314,
  63504679783, 63426275797, 63347254000, 63267612951, 63187351117, 63106466856, 63024958396, 62942827129, 62860074430, 62776701655,
  62692710502, 62608102818, 62522879888, 62437042979, 62350593314, 62263532123, 62175860619, 62087579996, 61998691430, 61909196054,
  61819095008, 61728389414, 61637080376, 61545168979, 61452656265, 61359543230, 61265830906, 61171520359, 61076612531, 60981108316,
  60885008701, 60788314625, 60691027039, 60593147014, 60494675405, 60395613020, 60295960679, 60195719238, 60094889478, 59993472162,
  59891468032, 59788877813, 59685702210, 59581941939, 59477597698, 59372670134, 59267159875, 59161067561, 59054393812, 58947139292,
  58839304581, 58730890145, 58621896495, 58512324121, 58402174041, 58291446248, 58180141203, 58068259348, 57955801105, 57842766874,
  57729157035, 57614971947, 57500211948, 57384877321, 57268968362, 57152485345, 57035428523, 56917798127, 56799594367, 56680817393,
  56561467370, 56441544441, 56321048726, 56199980321, 56078339262, 55956125600, 55833339361, 55709980550, 55586049145, 55461545101,
  55336468348, 55210818791, 55084596271, 54957800642, 54830431734, 54702489350, 54573973267, 54444883235, 54315219491, 54184982670,
  54054172342, 53922788138, 53790829570, 53658296122, 53525187337, 53391502639, 53257241421, 53122403600, 52986988502, 52850995420,
  52714423616, 52577272318, 52439540719, 52301227979, 52162333323, 52022855838, 51882794576, 51742148551, 51600916844, 51459098393,
  51316692094, 51173696914, 51030111668, 50885935465, 50741167146, 50595805392, 50449848841, 50303296083, 50156145661, 50008396192,
  49860046119, 49711093836, 49561537683, 49411375946, 49260606988, 49109228982, 48957240042, 48804638223, 48651421716, 48497588554,
  48343136399, 48188063163, 48032366615, 47876044320, 47719094009, 47561513074, 47403299130, 47244449369, 47084961124, 46924831575,
  46764057798, 46602636791, 46440565428, 46277840452, 46114458514, 45950416147, 45785709761, 45620335647, 45454289928, 45287568727,
  45120167865, 44952083002, 44783309625, 44613843040, 44443678355, 44272810474, 44101234076, 43928943604, 43755933246, 43582196978,
  43407728393, 43232520758, 43056566986, 42879859601, 42702390696, 42524151894, 42345134287, 42165328399, 41984724042, 41803310258,
  41621075201, 41438005980, 41254088469, 41069307024, 40883644132, 40697079880, 40509590311, 40321714673, 40133451234, 39944798254,
  39755815572, 39566530434, 39376848418, 39186767722, 38996282258, 38805394450, 38614102439, 38422404344, 38230298266, 38037777896,
  37844845686, 37651499676, 37457737883, 37263558306, 37068954400, 36873919534, 36678460752, 36482585180, 36286272207, 36089514974,
  35892330028, 35694710478, 35496658862, 35298196871, 35099288729, 34899927292, 34700115052, 34499859436, 34299148239, 34097979031,
  33896349344, 33694256700, 33491698579, 33288677535, 33085191020, 32881231280, 32676795659, 32471886745, 32266501849, 32060648892,
  31854314491, 31647479660, 31440152337, 31232329639, 31024102258, 30815295891, 30605990822, 30396184035, 30185872475, 29975053043,
  29763722598, 29551877955, 29339515885, 29126627209, 28913214512, 28699274421, 28484803517, 28269798328, 28054255332, 27838164762,
  27621529187, 27404344922, 27186608238, 26968315323, 26749455850, 26530032375, 26310040930, 26089477454, 25868337835, 25646617894,
  25424313382, 25201419979, 24977926365, 24753835010, 24529141370, 24303840821, 24077928658, 23851400094, 23624338030, 23396810839,
  23168637176, 22939826649, 22710358972, 22480228639, 22249445431, 22017988254, 21785851308, 21553123703, 21319704240, 21085586731,
  20850764893, 20615232281, 20378982332, 20142008360, 19904320656, 19665895048, 19426724407, 19186801408, 18946136597, 18704704285,
  18462496672, 18219524456, 17975760690, 17731254557, 17485959186, 17239846312, 16992906917, 16745131712, 16496511189, 16247056445,
  15996736556, 15745541227, 15493459903, 15240481689, 14986617882, 14731834452, 14476119527, 14219460902, 13961880301, 13703348555,
  13443800263, 13183275953, 12921749132, 12659182663, 12395602383, 12130948107, 11865255235, 11598449346, 11330551612, 11061533214,
  10791373297, 10520055920, 10247556775, 9973850349, 9698917706, 9422735171, 9145278201, 8866523026, 8586437285, 8305016889,
  8022206450, 7737974079, 7452286150, 7165106859, 6876397932, 6586119505, 6294227930, 6000677679, 5705419300, 5408411222,
  5109581440, 4808867997, 4506203687, 4201514783, 3894720359, 3585731714, 3274449961, 2960769149, 2644557707, 2325674072,
  2003955374, 1679211005, 1351217011, 1019699584, 684323363, 344660720, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 956 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 826 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117742428 118655160 1000000 tailC_130_1024 826 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 750639825274 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    750639825274 * 912732 ^ 300 ≤ 1 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 956, (runPrimalTours 956 130 1024 300 (gsInitList180 956)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 956) (b := 130) (epsP := 1024) (s_sub_b := 826) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117742428) (bp := 118655160) (p := 912732) (q := 1000000)
    (D := 1000000000) (A := 750639825274) (B := 1) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 956 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 787) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 956 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 786) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 956 170 44000 2 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 786) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 956 170 44000 16 c169_out = c170_out := by
  have ha0 : runPrimalTours 956 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 956 170 44000 16 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 956 170 44000 t c169_out) (show (16 : Nat) = 14 + 2 from rfl)).trans
      ((runPrimalTours_add 956 170 44000 14 2 c169_out).trans
        ((congrArg (runPrimalTours 956 170 44000 2) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 956 171 44000 8 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 785) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 956 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 956 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 284590744 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 956 W14_D_FIN W14_EPS_172 (runCone 956 w14OuterCone c171_out) = 284590744 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 284590744 D24 (48246346 * 48246346) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 956 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 956 956 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 956 956 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 956, (gsSchedUQ24_180 956 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 956 w14OuterStages = (runPrimalTours 956 171 W14_EPS_172 8 (runPrimalTours 956 170 W14_EPS_172 16 (runPrimalTours 956 169 W14_EPS_172 3 (runPrimalTours 956 130 W14_EPS_PRE 300 (gsInitList180 956))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 956 w14OuterStages = (runPrimalTours 956 171 44000 8 (runPrimalTours 956 170 44000 16 (runPrimalTours 956 169 44000 3 (runPrimalTours 956 130 1024 300 (gsInitList180 956))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 956, (runPrimalTours 956 169 44000 3 (runPrimalTours 956 130 1024 300 (gsInitList180 956))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 956, (runPrimalTours 956 170 44000 16 (runPrimalTours 956 169 44000 3 (runPrimalTours 956 130 1024 300 (gsInitList180 956)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 16 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 8 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 956 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 956) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 956) (le_refl 956)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 956) (le_refl 956)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 284590744 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 956 W14_D_FIN W14_EPS_172
            (runCone 956 w14OuterCone (gsSchedUQ24_180 956 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 956 W14_D_FIN W14_EPS_172 (runCone 956 w14OuterCone c171_out) := hmono_n
      _ = 284590744 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((284590744 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((48246346 * 48246346 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
