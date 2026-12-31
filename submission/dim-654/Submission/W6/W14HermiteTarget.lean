import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 654` Hermite Multiplier (`gamma = 3294621 / 10000 = 329.462100`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 169x5 -> 170x4 -> 171x3 -> 172x16` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `194530473` (`gamma_exact = 329.461621 <= 329.462100`).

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
def W14_GAMMA_NUM : Nat := 3294621
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 169 5 W14_EPS_172
  , .primal 170 4 W14_EPS_172
  , .primal 171 3 W14_EPS_172
  , .primal 172 16 W14_EPS_172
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
[0, 1649404864, 3293757952, 4933059264, 6567308800, 8196506560, 9820652544, 11439746752, 13053789184, 14662779840,
  16266718720, 17865605824, 19459441152, 21048224704, 22631956480, 24210636480, 25784264704, 27352841152, 28916365824, 30474838720,
  32028259840, 33576629184, 35119946752, 36658212544, 38191426560, 39719588800, 41242699264, 42760757952, 44273764864, 45781720000,
  47284623360, 48782474944, 50275274752, 51763022784, 53245719040, 54723363520, 56195956224, 57663497152, 59125986304, 60583423680,
  62035809280, 63483143104, 64925425152, 66362655424, 67794833920, 69221960640, 70644035584, 72061058752, 73473030144, 74879949760,
  76281817600, 77678633664, 79070397952, 80457110464, 81838771200, 83215380160, 84586937344, 85953442752, 87314896384, 88671298240,
  90022648320, 91368946624, 92710193152, 94046387904, 95377530880, 96703622080, 98024661504, 99340649152, 100651585024, 101957469120,
  103258301440, 104554081984, 105844810752, 107130487744, 108411112960, 109686686400, 110957208064, 112222677952, 113483096064, 114738462400,
  115988776960, 117234039744, 118474250752, 119709409984, 120939517440, 122164573120, 123384577024, 124599529152, 125809429504, 127014278080,
  128214074880, 129408819904, 130598513152, 131783154624, 132962744320, 134137282240, 135306768384, 136471202752, 137630585344, 138784916160,
  139934195200, 141078422464, 142217597952, 143351721664, 144480793600, 145604813760, 146723782144, 147837698752, 148946563584, 150050376640,
  151149137920, 152242847424, 153331505152, 154415111104, 155493665280, 156567167680, 157635618304, 158699017152, 159757364224, 160810659520,
  161858903040, 162902094784, 163940234752, 164973322944, 166001359360, 167024344000, 168042276864, 169055157952, 170062987264, 171065764800,
  172063490560, 173056164544, 174043786752, 175026357184, 176003875840, 176976342720, 177943757824, 178906121152, 179863432704, 180815692480,
  181762900480, 182705056704, 183642161152, 184574213824, 185501214720, 186423163840, 187340061184, 188251906752, 189158700544, 190060442560,
  190957132800, 191848771264, 192735357952, 193616892864, 194493376000, 195364807360, 196231186944, 197092514752, 197948790784, 198800015040,
  199646187520, 200487308224, 201323377152, 202154394304, 202980359680, 203801273280, 204617135104, 205427945152, 206233703424, 207034409920,
  207830064640, 208620667584, 209406218752, 210186718144, 210962165760, 211732561600, 212497905664, 213258197952, 214013438464, 214763627200,
  215508764160, 216248849344, 216983882752, 217713864384, 218438794240, 219158672320, 219873498624, 220583273152, 221287995904, 221987666880,
  222682286080, 223371853504, 224056369152, 224735833024, 225410245120, 226079605440, 226743913984, 227403170752, 228057375744, 228706528960,
  229350630400, 229989680064, 230623677952, 231252624064, 231876518400, 232495360960, 233109151744, 233717890752, 234321577984, 234920213440,
  235513797120, 236102329024, 236685809152, 237264237504, 237837614080, 238405938880, 238969211904, 239527433152, 240080602624, 240628720320,
  241171786240, 241709800384, 242242762752, 242770673344, 243293532160, 243811339200, 244324094464, 244831797952, 245334449664, 245832049600,
  246324597760, 246812094144, 247294538752, 247771931584, 248244272640, 248711561920, 249173799424, 249630985152, 250083119104, 250530201280,
  250972231680, 251409210304, 251841137152, 252268012224, 252689835520, 253106607040, 253518326784, 253924994752, 254326610944, 254723175360,
  255114688000, 255501148864, 255882557952, 256258915264, 256630220800, 256996474560, 257357676544, 257713826752, 258064925184, 258410971840,
  258751966720, 259087909824, 259418801152, 259744640704, 260065428480, 260381164480, 260691848704, 260997481152, 261298061824, 261593590720,
  261884067840, 262169493184, 262449866752, 262725188544, 262995458560, 263260676800, 263520843264, 263775957952, 264026020864, 264271032000,
  264510991360, 264745898944, 264975754752, 265200558784, 265420311040, 265635011520, 265844660224, 266049257152, 266248802304, 266443295680,
  266632737280, 266817127104, 266996465152, 267170751424, 267339985920, 267504168640, 267663299584, 267817378752, 267966406144, 268110381760,
  268249305600, 268383177664, 268511997952, 268635766464, 268754483200, 268868148160, 268976761344, 269080322752, 269178832384, 269272290240,
  269360696320, 269444050624, 269522353152, 269595603904, 269663802880, 269726950080, 269785045504, 269838089152, 269886081024, 269929021120,
  269966909440, 269999745984, 270027530752, 270050263744, 270067944960, 270080574400, 270088152064, 270090677952, 270088152064, 270080574400,
  270067944960, 270050263744, 270027530752, 269999745984, 269966909440, 269929021120, 269886081024, 269838089152, 269785045504, 269726950080,
  269663802880, 269595603904, 269522353152, 269444050624, 269360696320, 269272290240, 269178832384, 269080322752, 268976761344, 268868148160,
  268754483200, 268635766464, 268511997952, 268383177664, 268249305600, 268110381760, 267966406144, 267817378752, 267663299584, 267504168640,
  267339985920, 267170751424, 266996465152, 266817127104, 266632737280, 266443295680, 266248802304, 266049257152, 265844660224, 265635011520,
  265420311040, 265200558784, 264975754752, 264745898944, 264510991360, 264271032000, 264026020864, 263775957952, 263520843264, 263260676800,
  262995458560, 262725188544, 262449866752, 262169493184, 261884067840, 261593590720, 261298061824, 260997481152, 260691848704, 260381164480,
  260065428480, 259744640704, 259418801152, 259087909824, 258751966720, 258410971840, 258064925184, 257713826752, 257357676544, 256996474560,
  256630220800, 256258915264, 255882557952, 255501148864, 255114688000, 254723175360, 254326610944, 253924994752, 253518326784, 253106607040,
  252689835520, 252268012224, 251841137152, 251409210304, 250972231680, 250530201280, 250083119104, 249630985152, 249173799424, 248711561920,
  248244272640, 247771931584, 247294538752, 246812094144, 246324597760, 245832049600, 245334449664, 244831797952, 244324094464, 243811339200,
  243293532160, 242770673344, 242242762752, 241709800384, 241171786240, 240628720320, 240080602624, 239527433152, 238969211904, 238405938880,
  237837614080, 237264237504, 236685809152, 236102329024, 235513797120, 234920213440, 234321577984, 233717890752, 233109151744, 232495360960,
  231876518400, 231252624064, 230623677952, 229989680064, 229350630400, 228706528960, 228057375744, 227403170752, 226743913984, 226079605440,
  225410245120, 224735833024, 224056369152, 223371853504, 222682286080, 221987666880, 221287995904, 220583273152, 219873498624, 219158672320,
  218438794240, 217713864384, 216983882752, 216248849344, 215508764160, 214763627200, 214013438464, 213258197952, 212497905664, 211732561600,
  210962165760, 210186718144, 209406218752, 208620667584, 207830064640, 207034409920, 206233703424, 205427945152, 204617135104, 203801273280,
  202980359680, 202154394304, 201323377152, 200487308224, 199646187520, 198800015040, 197948790784, 197092514752, 196231186944, 195364807360,
  194493376000, 193616892864, 192735357952, 191848771264, 190957132800, 190060442560, 189158700544, 188251906752, 187340061184, 186423163840,
  185501214720, 184574213824, 183642161152, 182705056704, 181762900480, 180815692480, 179863432704, 178906121152, 177943757824, 176976342720,
  176003875840, 175026357184, 174043786752, 173056164544, 172063490560, 171065764800, 170062987264, 169055157952, 168042276864, 167024344000,
  166001359360, 164973322944, 163940234752, 162902094784, 161858903040, 160810659520, 159757364224, 158699017152, 157635618304, 156567167680,
  155493665280, 154415111104, 153331505152, 152242847424, 151149137920, 150050376640, 148946563584, 147837698752, 146723782144, 145604813760,
  144480793600, 143351721664, 142217597952, 141078422464, 139934195200, 138784916160, 137630585344, 136471202752, 135306768384, 134137282240,
  132962744320, 131783154624, 130598513152, 129408819904, 128214074880, 127014278080, 125809429504, 124599529152, 123384577024, 122164573120,
  120939517440, 119709409984, 118474250752, 117234039744, 115988776960, 114738462400, 113483096064, 112222677952, 110957208064, 109686686400,
  108411112960, 107130487744, 105844810752, 104554081984, 103258301440, 101957469120, 100651585024, 99340649152, 98024661504, 96703622080,
  95377530880, 94046387904, 92710193152, 91368946624, 90022648320, 88671298240, 87314896384, 85953442752, 84586937344, 83215380160,
  81838771200, 80457110464, 79070397952, 77678633664, 76281817600, 74879949760, 73473030144, 72061058752, 70644035584, 69221960640,
  67794833920, 66362655424, 64925425152, 63483143104, 62035809280, 60583423680, 59125986304, 57663497152, 56195956224, 54723363520,
  53245719040, 51763022784, 50275274752, 48782474944, 47284623360, 45781720000, 44273764864, 42760757952, 41242699264, 39719588800,
  38191426560, 36658212544, 35119946752, 33576629184, 32028259840, 30474838720, 28916365824, 27352841152, 25784264704, 24210636480,
  22631956480, 21048224704, 19459441152, 17865605824, 16266718720, 14662779840, 13053789184, 11439746752, 9820652544, 8196506560,
  6567308800, 4933059264, 3293757952, 1649404864, 0]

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
[0, 235790658, 470861835, 705213533, 938845753, 1171758497, 1403951766, 1635425561, 1866179884, 2096214735,
  2325530115, 2554126025, 2782002466, 3009159438, 3235596942, 3461314977, 3686313544, 3910592643, 4134152273, 4356992434,
  4579113126, 4800514347, 5021196097, 5241158374, 5460401178, 5678924506, 5896728358, 6113812731, 6330177624, 6545823034,
  6760748960, 6974955399, 7188442349, 7401209807, 7613257770, 7824586236, 8035195202, 8245084665, 8454254622, 8662705069,
  8870436004, 9077447424, 9283739325, 9489311704, 9694164557, 9898297882, 10101711675, 10304405933, 10506380652, 10707635830,
  10908171463, 11107987548, 11307084082, 11505461062, 11703118485, 11900056348, 12096274649, 12291773385, 12486552554, 12680612153,
  12873952181, 13066572635, 13258473514, 13449654815, 13640116538, 13829858681, 14018881244, 14207184225, 14394767624, 14581631441,
  14767775675, 14953200327, 15137905397, 15321890886, 15505156794, 15687703123, 15869529874, 16050637049, 16231024650, 16410692679,
  16589641139, 16767870033, 16945379363, 17122169134, 17298239348, 17473590010, 17648221124, 17822132694, 17995324726, 18167797224,
  18339550193, 18510583639, 18680897568, 18850491986, 19019366899, 19187522314, 19354958238, 19521674677, 19687671638, 19852949129,
  20017507157, 20181345730, 20344464855, 20506864541, 20668544795, 20829505625, 20989747039, 21149269045, 21308071652, 21466154867,
  21623518699, 21780163155, 21936088244, 22091293973, 22245780349, 22399547380, 22552595073, 22704923435, 22856532473, 23007422193,
  23157592601, 23307043702, 23455775501, 23603788002, 23751081209, 23897655125, 24043509753, 24188645094, 24333061149, 24476757919,
  24619735402, 24761993596, 24903532498, 25044352103, 25184452406, 25323833399, 25462495074, 25600437420, 25737660426, 25874164078,
  26009948361, 26145013258, 26279358752, 26412984824, 26545891455, 26678078624, 26809546311, 26940294494, 27070323151, 27199632261,
  27328221800, 27456091747, 27583242078, 27709672772, 27835383806, 27960375158, 28084646807, 28208198732, 28331030912, 28453143327,
  28574535957, 28695208785, 28815161792, 28934394961, 29052908277, 29170701724, 29287775288, 29404128957, 29519762718, 29634676561,
  29748870476, 29862344455, 29975098491, 30087132578, 30198446712, 30309040890, 30418915110, 30528069372, 30636503676, 30744218026,
  30851212425, 30957486879, 31063041395, 31167875982, 31271990650, 31375385411, 31478060278, 31580015266, 31681250390, 31781765669,
  31881561121, 31980636767, 32078992629, 32176628730, 32273545094, 32369741748, 32465218718, 32559976033, 32654013722, 32747331816,
  32839930347, 32931809347, 33022968849, 33113408888, 33203129499, 33292130719, 33380412584, 33467975132, 33554818401, 33640942429,
  33726347256, 33811032920, 33894999462, 33978246921, 34060775337, 34142584751, 34223675201, 34304046728, 34383699371, 34462633169,
  34540848160, 34618344382, 34695121872, 34771180667, 34846520801, 34921142309, 34995045223, 35068229576, 35140695397, 35212442714,
  35283471554, 35353781942, 35423373900, 35492247448, 35560402603, 35627839381, 35694557794, 35760557852, 35825839560, 35890402920,
  35954247932, 36017374591, 36079782888, 36141472809, 36202444337, 36262697449, 36322232118, 36381048310, 36439145987, 36496525103,
  36553185608, 36609127444, 36664350546, 36718854841, 36772640250, 36825706685, 36878054048, 36929682234, 36980591126, 37030780598,
  37080250513, 37129000722, 37177031063, 37224341362, 37270931430, 37316801064, 37361950043, 37406378128, 37450085099, 37493070755,
  37535334911, 37576877398, 37617698064, 37657796772, 37697173406, 37735827861, 37773760046, 37810969885, 37847457316, 37883222290,
  37918264772, 37952584740, 37986182184, 38019057105, 38051209518, 38082639448, 38113346930, 38143332011, 38172594748, 38201135208,
  38228953466, 38256049607, 38282423725, 38308075923, 38333006309, 38357215002, 38380702126, 38403467813, 38425512201, 38446835435,
  38467437666, 38487319049, 38506479745, 38524919920, 38542639744, 38559639391, 38575919040, 38591478872, 38606319076, 38620439855,
  38633841411, 38646523950, 38658487677, 38669732798, 38680259519, 38690068046, 38699158585, 38707531345, 38715186534, 38722124358,
  38728345020, 38733848721, 38738635659, 38742706029, 38746060021, 38748697824, 38750619620, 38751825587, 38752315899, 38752090724,
  38751150224, 38749494555, 38747123867, 38744038306, 38740238012, 38735723115, 38730493738, 38724549994, 38717891987, 38710519813,
  38702433556, 38693633291, 38684119081, 38673890977, 38662949019, 38651293235, 38638923639, 38625840232, 38612043002, 38597531924,
  38582306954, 38566368035, 38549715092, 38532348034, 38514266752, 38495471119, 38475960990, 38455736198, 38434796557, 38413141860,
  38390771878, 38367686360, 38343885030, 38319367588, 38294133708, 38268183038, 38241515198, 38214129781, 38186026348, 38157204432,
  38127663532, 38097403114, 38066422609, 38034721411, 38002298876, 37969154318, 37935287011, 37900696183, 37865381018, 37829340650,
  37792574162, 37755080583, 37716858885, 37677907978, 37638226709, 37597813855, 37556668121, 37514788132, 37472172428, 37428819459,
  37384727573, 37339895009, 37294319886, 37248000187, 37200933742, 37153118207, 37104551027, 37055234326, 37005170271, 36954360910,
  36902808129, 36850513862, 36797480004, 36743709134, 36689202470, 36633961839, 36577989030, 36521285795, 36463853849, 36405694869,
  36346810496, 36287202332, 36226871897, 36165820718, 36104050286, 36041562053, 35978357434, 35914437806, 35849804460, 35784458697,
  35718401779, 35651634930, 35584159336, 35515976094, 35447086312, 35377491060, 35307191367, 35236188223, 35164482579, 35092075345,
  35018967392, 34945159496, 34870652447, 34795446994, 34719543844, 34642943663, 34565647075, 34487655337, 34408970221, 34329592093,
  34249521388, 34168758383, 34087303309, 34005156472, 33922318013, 33838788027, 33754567295, 33669655812, 33584053526, 33497760337,
  33410776097, 33323100608, 33234733622, 33145674973, 33055924310, 32965481229, 32874345274, 32782516074, 32689993062, 32596775616,
  32502863202, 32408255081, 32312950900, 32216949948, 32120251301, 32022853973, 31924756915, 31825959013, 31726459247, 31626256366,
  31525349051, 31423735911, 31321415482, 31218386400, 31114647047, 31010195729, 30905030669, 30799150272, 30692552732, 30585235752,
  30477197366, 30368435419, 30258947487, 30148731363, 30037784395, 29926104225, 29813687938, 29700532807, 29586635904, 29471994162,
  29356604416, 29240463340, 29123567436, 29005913087, 28887496524, 28768313817, 28648360885, 28527633428, 28406127150, 28283837361,
  28160759163, 28036887437, 27912216829, 27786741733, 27660456278, 27533354305, 27405429353, 27276674630, 27147083078, 27016647140,
  26885358843, 26753209759, 26620190959, 26486292962, 26351505680, 26215818344, 26079219457, 25941696601, 25803236370, 25663824213,
  25523444233, 25382078945, 25239708906, 25096312273, 24951864136, 24806334797, 24660329810, 24513857097, 24366903279, 24219449371,
  24071503316, 23923062232, 23774216815, 23624792764, 23474870365, 23324446607, 23173518436, 23022082758, 22870136434, 22717676283,
  22564699078, 22411195645, 22257168570, 22102614486, 21947529975, 21791911571, 21635755753, 21479052760, 21321805164, 21164009283,
  21005661392, 20846757683, 20687287834, 20527254404, 20366653429, 20205480853, 20043732568, 19881404399, 19718492103, 19554991363,
  19390890865, 19226193082, 19060893477, 18894987430, 18728470241, 18561337129, 18393671000, 18225540232, 18056763486, 17887350375,
  17717280620, 17546548721, 17375164465, 17203106764, 17030369824, 16857042763, 16683024387, 16508308516, 16332888874, 16156759024,
  15979912410, 15802342354, 15624059154, 15445038648, 15265273714, 15084757036, 14903499168, 14721474431, 14538675035, 14355111687,
  14170757450, 13985661517, 13799777029, 13613075731, 13425548617, 13237186409, 13047979611, 12857939333, 12667034663, 12475255321,
  12282590765, 12089030116, 11894584685, 11699220457, 11502925577, 11305687856, 11107529036, 10908419967, 10708295266, 10507195481,
  10305094140, 10101954127, 9897801303, 9692575507, 9486312163, 9278936875, 9070470845, 8860885281, 8650159360, 8438277173,
  8225214446, 8010945702, 7795452043, 7578709835, 7360694579, 7141382549, 6920741436, 6698767202, 6475404517, 6250621553,
  6024384750, 5796658375, 5567404233, 5336582545, 5104149755, 4870060438, 4634265255, 4396722760, 4157361089, 3916118443,
  3672927795, 3427715622, 3180401235, 2930896208, 2679101981, 2424912992, 2168198147, 1908816482, 1646605893, 1381376796,
  1112906669, 840923852, 565096566, 285004346, 0]

private def eVec130 : List Nat :=
[0, 6535785, 13058121, 19566880, 26061933, 32543151, 39010409, 45463579, 51902535, 58327152,
  64737304, 71132868, 77513720, 83879736, 90230794, 96566772, 102887550, 109193005, 115483019, 121757471,
  128016243, 134259217, 140486274, 146697299, 152892174, 159070783, 165233013, 171378747, 177507873, 183620276,
  189715845, 195794467, 201856031, 207900427, 213927543, 219937270, 225929501, 231904126, 237861038, 243800130,
  249721296, 255624430, 261509427, 267376183, 273224595, 279054558, 284865972, 290658734, 296432742, 302187898,
  307924100, 313641251, 319339251, 325018002, 330677409, 336317373, 341937800, 347538595, 353119663, 358680910,
  364222243, 369743570, 375244798, 380725838, 386186599, 391626991, 397046924, 402446311, 407825065, 413183097,
  418520321, 423836653, 429132006, 434406298, 439659443, 444891360, 450101966, 455291180, 460458920, 465605107,
  470729661, 475832503, 480913555, 485972740, 491009982, 496025203, 501018328, 505989284, 510937996, 515864390,
  520768395, 525649937, 530508947, 535345353, 540159085, 544950075, 549718254, 554463554, 559185908, 563885249,
  568561512, 573214633, 577844545, 582451186, 587034494, 591594404, 596130857, 600643790, 605133144, 609598860,
  614040877, 618459138, 622853586, 627224164, 631570815, 635893484, 640192117, 644466658, 648717055, 652943255,
  657145205, 661322855, 665476154, 669605051, 673709496, 677789443, 681844841, 685875644, 689881805, 693863278,
  697820018, 701751980, 705659119, 709541392, 713398757, 717231172, 721038594, 724820983, 728578300, 732310504,
  736017556, 739699419, 743356055, 746987427, 750593499, 754174235, 757729601, 761259562, 764764086, 768243139,
  771696689, 775124704, 778527155, 781904011, 785255243, 788580821, 791880719, 795154909, 798403364, 801626058,
  804822966, 807994065, 811139329, 814258736, 817352264, 820419890, 823461594, 826477356, 829467155, 832430974,
  835368793, 838280595, 841166363, 844026082, 846859735, 849667308, 852448787, 855204158, 857933408, 860636527,
  863313501, 865964321, 868588976, 871187457, 873759756, 876305864, 878825775, 881319481, 883786976, 886228255,
  888643314, 891032148, 893394754, 895731130, 898041273, 900325181, 902582855, 904814294, 907019499, 909198470,
  911351209, 913477719, 915578004, 917652065, 919699909, 921721540, 923716963, 925686184, 927629210, 929546050,
  931436709, 933301198, 935139525, 936951700, 938737733, 940497636, 942231420, 943939096, 945620678, 947276179,
  948905612, 950508992, 952086335, 953637654, 955162967, 956662290, 958135641, 959583036, 961004494, 962400034,
  963769675, 965113438, 966431341, 967723407, 968989656, 970230111, 971444794, 972633727, 973796935, 974934441,
  976046269, 977132445, 978192993, 979227940, 980237312, 981221136, 982179439, 983112248, 984019593, 984901501,
  985758002, 986589126, 987394901, 988175360, 988930532, 989660449, 990365143, 991044646, 991698990, 992328209,
  992932336, 993511405, 994065450, 994594506, 995098608, 995577791, 996032091, 996461544, 996866188, 997246060,
  997601200, 997931647, 998237442, 998518626, 998775242, 999007332, 999214941, 999398113, 999556894, 999691330,
  999801468, 999887355, 999949040, 999986572, 1000000000, 999989375, 999954748, 999896170, 999813694, 999707373,
  999577260, 999423410, 999245876, 999044714, 998819981, 998571731, 998300023, 998004913, 997686459, 997344720,
  996979755, 996591622, 996180382, 995746095, 995288821, 994808622, 994305559, 993779695, 993231090, 992659809,
  992065913, 991449468, 990810536, 990149181, 989465469, 988759464, 988031231, 987280836, 986508345, 985713823,
  984897338, 984058955, 983198742, 982316765, 981413094, 980487794, 979540935, 978572584, 977582809, 976571681,
  975539266, 974485635, 973410856, 972315000, 971198135, 970060332, 968901660, 967722190, 966521992, 965301136,
  964059693, 962797734, 961515329, 960212550, 958889468, 957546153, 956182678, 954799113, 953395531, 951972002,
  950528598, 949065392, 947582454, 946079858, 944557674, 943015975, 941454833, 939874320, 938274508, 936655470,
  935017277, 933360002, 931683717, 929988495, 928274407, 926541526, 924789925, 923019675, 921230849, 919423519,
  917597758, 915753637, 913891230, 912010608, 910111843, 908195008, 906260175, 904307415, 902336802, 900348406,
  898342300, 896318555, 894277244, 892218439, 890142210, 888048630, 885937770, 883809702, 881664496, 879502225,
  877322960, 875126772, 872913731, 870683909, 868437377, 866174206, 863894465, 861598284, 859285787, 856957101,
  854612350, 852251658, 849875147, 847482940, 845075156, 842651915, 840213338, 837759540, 835290641, 832806754,
  830307997, 827794484, 825266327, 822723640, 820166534, 817595120, 815009509, 812409809, 809796129, 807168576,
  804527258, 801872279, 799203746, 796521762, 793826431, 791117855, 788396137, 785661377, 782913676, 780153134,
  777379848, 774593918, 771795440, 768984511, 766161226, 763325682, 760477971, 757618189, 754746426, 751862777,
  748967331, 746060180, 743141415, 740211123, 737269394, 734316316, 731351977, 728376462, 725389858, 722392250,
  719383722, 716364360, 713334245, 710293461, 707242090, 704180214, 701107912, 698025266, 694932354, 691829257,
  688716051, 685592815, 682459627, 679316562, 676163697, 673001106, 669828866, 666647049, 663455731, 660254983,
  657044878, 653825489, 650596886, 647359141, 644112324, 640856504, 637591752, 634318135, 631035722, 627744581,
  624444778, 621136380, 617819454, 614494065, 611160278, 607818158, 604467768, 601109173, 597742436, 594367618,
  590984783, 587593992, 584195306, 580788786, 577374493, 573952485, 570522822, 567085564, 563640768, 560188493,
  556728796, 553261735, 549787365, 546305743, 542816926, 539320967, 535817923, 532307847, 528790794, 525266818,
  521735971, 518198307, 514653878, 511102735, 507544932, 503980518, 500409545, 496832064, 493248123, 489657774,
  486061065, 482458045, 478848762, 475233266, 471611603, 467983822, 464356041, 460728260, 457100479, 453472698,
  449844917, 446217136, 442589355, 438961574, 435333793, 431706012, 428078231, 424450450, 420822669, 417194888,
  413567107, 409939326, 406311545, 402683764, 399055983, 395428202, 391800421, 388172640, 384544859, 380917078,
  377289297, 373661516, 370033735, 366405954, 362778173, 359150392, 355522611, 351894830, 348267049, 344639268,
  341011487, 337383706, 333755925, 330128144, 326500363, 322872582, 319244801, 315617020, 311989239, 308361458,
  304733677, 301105896, 297478115, 293850334, 290222553, 286594772, 282966991, 279339210, 275711429, 272083648,
  268455867, 264828086, 261200304, 257572522, 253944740, 250316958, 246689176, 243061394, 239433612, 235805830,
  232178048, 228550266, 224922484, 221294702, 217666920, 214039138, 210411356, 206783574, 203155792, 199528010,
  195900228, 192272446, 188644664, 185016882, 181389100, 177761318, 174133536, 170505754, 166877972, 163250190,
  159622408, 155994626, 152366844, 148739062, 145111280, 141483498, 137855716, 134227934, 130600152, 126972370,
  123344588, 119716806, 116089024, 112461242, 108833460, 105205678, 101577896, 97950114, 94322332, 90694550,
  87066768, 83438986, 79811204, 76183422, 72555640, 68927858, 65300076, 61672294, 58044512, 54416730,
  50788948, 47161166, 43533384, 39905602, 36277820, 32650038, 29022256, 25394474, 21766692, 18138910,
  14511128, 10883346, 7255564, 3627782, 0]

private def u130 : List Nat :=
[0, 235790659, 470861836, 705213534, 938845754, 1171758498, 1403951767, 1635425562, 1866179886, 2096214737,
  2325530117, 2554126027, 2782002468, 3009159440, 3235596944, 3461314980, 3686313547, 3910592646, 4134152276, 4356992437,
  4579113129, 4800514350, 5021196100, 5241158378, 5460401182, 5678924510, 5896728362, 6113812735, 6330177628, 6545823038,
  6760748964, 6974955404, 7188442354, 7401209812, 7613257775, 7824586241, 8035195207, 8245084670, 8454254627, 8662705075,
  8870436010, 9077447430, 9283739331, 9489311710, 9694164563, 9898297888, 10101711681, 10304405940, 10506380659, 10707635837,
  10908171470, 11107987555, 11307084089, 11505461069, 11703118492, 11900056356, 12096274657, 12291773393, 12486552562, 12680612161,
  12873952189, 13066572643, 13258473522, 13449654823, 13640116547, 13829858690, 14018881253, 14207184234, 14394767633, 14581631450,
  14767775684, 14953200336, 15137905407, 15321890896, 15505156804, 15687703133, 15869529884, 16050637059, 16231024660, 16410692689,
  16589641149, 16767870043, 16945379374, 17122169145, 17298239359, 17473590021, 17648221135, 17822132705, 17995324737, 18167797235,
  18339550204, 18510583651, 18680897580, 18850491998, 19019366911, 19187522326, 19354958250, 19521674689, 19687671650, 19852949141,
  20017507169, 20181345743, 20344464868, 20506864554, 20668544808, 20829505638, 20989747052, 21149269058, 21308071665, 21466154880,
  21623518712, 21780163168, 21936088258, 22091293987, 22245780363, 22399547394, 22552595087, 22704923449, 22856532487, 23007422207,
  23157592615, 23307043716, 23455775515, 23603788017, 23751081224, 23897655140, 24043509768, 24188645109, 24333061164, 24476757934,
  24619735417, 24761993611, 24903532513, 25044352118, 25184452421, 25323833415, 25462495090, 25600437436, 25737660442, 25874164094,
  26009948377, 26145013274, 26279358768, 26412984840, 26545891471, 26678078640, 26809546327, 26940294510, 27070323168, 27199632278,
  27328221817, 27456091764, 27583242095, 27709672789, 27835383823, 27960375175, 28084646824, 28208198749, 28331030929, 28453143344,
  28574535974, 28695208802, 28815161810, 28934394979, 29052908295, 29170701742, 29287775306, 29404128975, 29519762736, 29634676579,
  29748870494, 29862344473, 29975098509, 30087132596, 30198446730, 30309040908, 30418915128, 30528069390, 30636503695, 30744218045,
  30851212444, 30957486898, 31063041414, 31167876001, 31271990669, 31375385430, 31478060297, 31580015285, 31681250409, 31781765688,
  31881561140, 31980636786, 32078992648, 32176628749, 32273545113, 32369741767, 32465218737, 32559976053, 32654013742, 32747331836,
  32839930367, 32931809367, 33022968869, 33113408908, 33203129519, 33292130739, 33380412604, 33467975152, 33554818421, 33640942449,
  33726347276, 33811032940, 33894999482, 33978246941, 34060775357, 34142584771, 34223675221, 34304046748, 34383699391, 34462633189,
  34540848180, 34618344402, 34695121892, 34771180688, 34846520822, 34921142330, 34995045244, 35068229597, 35140695418, 35212442735,
  35283471575, 35353781963, 35423373921, 35492247469, 35560402624, 35627839402, 35694557815, 35760557873, 35825839581, 35890402941,
  35954247953, 36017374612, 36079782909, 36141472830, 36202444358, 36262697470, 36322232139, 36381048331, 36439146008, 36496525124,
  36553185629, 36609127465, 36664350567, 36718854862, 36772640271, 36825706706, 36878054069, 36929682255, 36980591147, 37030780619,
  37080250534, 37129000743, 37177031084, 37224341383, 37270931451, 37316801085, 37361950064, 37406378149, 37450085120, 37493070776,
  37535334932, 37576877419, 37617698085, 37657796793, 37697173427, 37735827882, 37773760067, 37810969906, 37847457337, 37883222311,
  37918264793, 37952584761, 37986182205, 38019057126, 38051209539, 38082639469, 38113346951, 38143332032, 38172594769, 38201135229,
  38228953487, 38256049628, 38282423746, 38308075944, 38333006330, 38357215023, 38380702147, 38403467834, 38425512222, 38446835456,
  38467437687, 38487319070, 38506479766, 38524919941, 38542639765, 38559639412, 38575919061, 38591478893, 38606319097, 38620439876,
  38633841432, 38646523971, 38658487698, 38669732819, 38680259540, 38690068067, 38699158606, 38707531366, 38715186555, 38722124379,
  38728345041, 38733848742, 38738635680, 38742706050, 38746060042, 38748697845, 38750619641, 38751825608, 38752315920, 38752090745,
  38751150245, 38749494576, 38747123888, 38744038327, 38740238033, 38735723136, 38730493759, 38724550015, 38717892008, 38710519834,
  38702433577, 38693633312, 38684119102, 38673890998, 38662949040, 38651293256, 38638923660, 38625840253, 38612043023, 38597531944,
  38582306974, 38566368055, 38549715112, 38532348054, 38514266772, 38495471139, 38475961010, 38455736218, 38434796577, 38413141880,
  38390771898, 38367686380, 38343885050, 38319367608, 38294133728, 38268183058, 38241515218, 38214129801, 38186026368, 38157204452,
  38127663552, 38097403134, 38066422629, 38034721431, 38002298896, 37969154338, 37935287031, 37900696202, 37865381037, 37829340669,
  37792574181, 37755080602, 37716858904, 37677907997, 37638226728, 37597813874, 37556668140, 37514788151, 37472172447, 37428819478,
  37384727592, 37339895028, 37294319905, 37248000206, 37200933761, 37153118226, 37104551046, 37055234345, 37005170290, 36954360928,
  36902808147, 36850513880, 36797480022, 36743709152, 36689202488, 36633961857, 36577989048, 36521285813, 36463853867, 36405694887,
  36346810514, 36287202350, 36226871915, 36165820736, 36104050304, 36041562071, 35978357452, 35914437824, 35849804478, 35784458714,
  35718401796, 35651634947, 35584159353, 35515976111, 35447086329, 35377491077, 35307191384, 35236188240, 35164482596, 35092075362,
  35018967409, 34945159513, 34870652464, 34795447011, 34719543861, 34642943680, 34565647091, 34487655353, 34408970237, 34329592109,
  34249521404, 34168758399, 34087303325, 34005156488, 33922318029, 33838788043, 33754567311, 33669655828, 33584053542, 33497760353,
  33410776113, 33323100624, 33234733637, 33145674988, 33055924325, 32965481244, 32874345289, 32782516089, 32689993077, 32596775631,
  32502863217, 32408255096, 32312950915, 32216949963, 32120251316, 32022853988, 31924756930, 31825959027, 31726459261, 31626256380,
  31525349065, 31423735925, 31321415496, 31218386414, 31114647061, 31010195743, 30905030683, 30799150286, 30692552746, 30585235766,
  30477197380, 30368435433, 30258947500, 30148731376, 30037784408, 29926104238, 29813687951, 29700532820, 29586635917, 29471994175,
  29356604429, 29240463353, 29123567449, 29005913100, 28887496537, 28768313830, 28648360897, 28527633440, 28406127162, 28283837373,
  28160759175, 28036887449, 27912216841, 27786741745, 27660456290, 27533354317, 27405429365, 27276674642, 27147083090, 27016647152,
  26885358854, 26753209770, 26620190970, 26486292973, 26351505691, 26215818355, 26079219468, 25941696612, 25803236381, 25663824224,
  25523444244, 25382078956, 25239708917, 25096312283, 24951864146, 24806334807, 24660329820, 24513857107, 24366903289, 24219449381,
  24071503326, 23923062242, 23774216825, 23624792774, 23474870375, 23324446617, 23173518445, 23022082767, 22870136443, 22717676292,
  22564699087, 22411195654, 22257168579, 22102614495, 21947529984, 21791911580, 21635755762, 21479052769, 21321805173, 21164009291,
  21005661400, 20846757691, 20687287842, 20527254412, 20366653437, 20205480861, 20043732576, 19881404407, 19718492111, 19554991371,
  19390890873, 19226193090, 19060893485, 18894987437, 18728470248, 18561337136, 18393671007, 18225540239, 18056763493, 17887350382,
  17717280627, 17546548728, 17375164472, 17203106771, 17030369831, 16857042770, 16683024393, 16508308522, 16332888880, 16156759030,
  15979912416, 15802342360, 15624059160, 15445038654, 15265273720, 15084757042, 14903499174, 14721474437, 14538675041, 14355111692,
  14170757455, 13985661522, 13799777034, 13613075736, 13425548622, 13237186414, 13047979616, 12857939338, 12667034668, 12475255326,
  12282590770, 12089030121, 11894584689, 11699220461, 11502925581, 11305687860, 11107529040, 10908419971, 10708295270, 10507195485,
  10305094144, 10101954131, 9897801307, 9692575511, 9486312167, 9278936878, 9070470848, 8860885284, 8650159363, 8438277176,
  8225214449, 8010945705, 7795452046, 7578709838, 7360694582, 7141382552, 6920741439, 6698767205, 6475404519, 6250621555,
  6024384752, 5796658377, 5567404235, 5336582547, 5104149757, 4870060440, 4634265257, 4396722762, 4157361091, 3916118445,
  3672927797, 3427715623, 3180401236, 2930896209, 2679101982, 2424912993, 2168198148, 1908816483, 1646605894, 1381376797,
  1112906670, 840923853, 565096567, 285004347, 0]

private def c169_out : List Nat :=
[0, 206410175, 412196185, 617357847, 821894978, 1025807398, 1229094928, 1431757389, 1633794604, 1835206397,
  2035992594, 2236153022, 2435687510, 2634595887, 2832877985, 3030533637, 3227562678, 3423964943, 3619740270, 3814888498,
  4009409468, 4203303022, 4396569005, 4589207262, 4781217641, 4972599991, 5163354163, 5353480009, 5542977384, 5731846144,
  5920086146, 6107697251, 6294679320, 6481032216, 6666755804, 6851849952, 7036314528, 7220149402, 7403354447, 7585929536,
  7767874546, 7949189355, 8129873842, 8309927889, 8489351379, 8668144197, 8846306230, 9023837366, 9200737497, 9377006514,
  9552644311, 9727650785, 9902025833, 10075769354, 10248881250, 10421361423, 10593209778, 10764426222, 10935010662, 11104963008,
  11274283172, 11442971066, 11611026605, 11778449706, 11945240286, 12111398265, 12276923564, 12441816106, 12606075816, 12769702619,
  12932696442, 13095057214, 13256784865, 13417879327, 13578340533, 13738168417, 13897362915, 14055923964, 14213851502, 14371145469,
  14527805805, 14683832452, 14839225352, 14993984450, 15148109690, 15301601018, 15454458381, 15606681727, 15758271004, 15909226161,
  16059547149, 16209233918, 16358286420, 16506704607, 16654488432, 16801637847, 16948152806, 17094033264, 17239279174, 17383890491,
  17527867170, 17671209165, 17813916432, 17955988926, 18097426601, 18238229413, 18378397316, 18517930265, 18656828214, 18795091116,
  18932718925, 19069711593, 19206069072, 19341791314, 19476878269, 19611329887, 19745146116, 19878326904, 20010872197, 20142781940,
  20274056076, 20404694548, 20534697296, 20664064259, 20792795374, 20920890576, 21048349798, 21175172970, 21301360021, 21426910876,
  21551825459, 21676103690, 21799745486, 21922750761, 22045119426, 22166851389, 22287946553, 22408404818, 22528226079, 22647410227,
  22765957149, 22883866726, 23001138835, 23117773346, 23233770125, 23349129030, 23463849913, 23577932619, 23691376985, 23804182840,
  23916350004, 24027878307, 24138767594, 24249017721, 24358628556, 24467599977, 24575931870, 24683624132, 24790676670, 24897089398,
  25002862242, 25107995134, 25212488017, 25316340841, 25419553566, 25522126159, 25624058596, 25725350859, 25826002939, 25926014835,
  26025386553, 26124118105, 26222209511, 26319660798, 26416472000, 26512643158, 26608174320, 26703065540, 26797316877, 26890928398,
  26983900174, 27076232282, 27167924804, 27258977828, 27349391447, 27439165758, 27528300865, 27616796874, 27704653898, 27791872053,
  27878451459, 27964392241, 28049694529, 28134358455, 28218384155, 28301771769, 28384521442, 28466633321, 28548107555, 28628944297,
  28709143702, 28788705928, 28867631136, 28945919488, 29023571150, 29100586288, 29176965072, 29252707673, 29327814263, 29402285017,
  29476120109, 29549319717, 29621884018, 29693813190, 29765107413, 29835766866, 29905791730, 29975182186, 30043938414, 30112060595,
  30179548909, 30246403538, 30312624661, 30378212457, 30443167105, 30507488783, 30571177667, 30634233933, 30696657754, 30758449304,
  30819608756, 30880136289, 30940032077, 30999296293, 31057929108, 31115930688, 31173301198, 31230040798, 31286149646, 31341627898,
  31396475707, 31450693221, 31504280585, 31557237938, 31609565415, 31661263147, 31712331258, 31762769870, 31812579097, 31861759048,
  31910309827, 31958231533, 32005524257, 32052188084, 32098223094, 32143629361, 32188406952, 32232555928, 32276076342, 32318968238,
  32361231653, 32402866616, 32443873147, 32484251258, 32524000951, 32563122219, 32601615046, 32639479406, 32676715263, 32713322569,
  32749301268, 32784651293, 32819372564, 32853464989, 32886928466, 32919762877, 32951968094, 32983543975, 33014490364, 33044807091,
  33074493972, 33103550807, 33131977381, 33159773463, 33186938805, 33213473142, 33239376192, 33264647654, 33289287209, 33313294516,
  33336669216, 33359410929, 33381519253, 33402993762, 33423834008, 33444039517, 33463609790, 33482544301, 33500842496, 33518503791,
  33535527573, 33551913195, 33567659979, 33582767209, 33597234132, 33611059957, 33624243849, 33636784930, 33648682274, 33659934904,
  33670541790, 33680501841, 33689813904, 33698476756, 33706489097, 33713849541, 33720556608, 33726608707, 33732004114, 33736744410,
  33740831520, 33744267520, 33747053914, 33749192187, 33750683778, 33751530134, 33751732681, 33751292825, 33750211953, 33748491407,
  33746132536, 33743136667, 33739505110, 33735239154, 33730340042, 33724808971, 33718647171, 33711855909, 33704436320, 33696389494,
  33687716612, 33678418807, 33668497219, 33657953112, 33646787529, 33635001465, 33622595924, 33609571948, 33595930501, 33581672527,
  33566798948, 33551310668, 33535208570, 33518493547, 33501166471, 33483228164, 33464679427, 33445521071, 33425753887, 33405378708,
  33384396283, 33362807243, 33340612264, 33317812001, 33294407640, 33270399330, 33245787693, 33220573331, 33194756824, 33168338729,
  33141319582, 33113699897, 33085480166, 33056660824, 33027242317, 32997225071, 32966609487, 32935395944, 32903584799, 32871176347,
  32838170898, 32804568738, 32770370128, 32735575307, 32700184450, 32664197747, 32627615363, 32590437437, 32552664085, 32514295395,
  32475331432, 32435772233, 32395617769, 32354868025, 32313522960, 32271582505, 32229046564, 32185915013, 32142188220, 32097866955,
  32052950910, 32007439836, 31961333366, 31914631101, 31867332704, 31819437714, 31770945639, 31721856517, 31672169787, 31621884855,
  31571001093, 31519517838, 31467434393, 31414750026, 31361464068, 31307575714, 31253084119, 31197988401, 31142287745, 31085981189,
  31029067731, 30971546438, 30913416222, 30854676294, 30795325592, 30735362893, 30674786927, 30613596377, 30551789878, 30489366139,
  30426323692, 30362661019, 30298376546, 30233468647, 30167935769, 30101776170, 30034988046, 29967569532, 29899518902, 29830834269,
  29761513370, 29691554194, 29620954586, 29549712183, 29477824790, 29405289869, 29332105106, 29258267760, 29183775231, 29108624766,
  29032813503, 28956338503, 28879196701, 28801384899, 28722899805, 28643738008, 28563895971, 28483370037, 28402156380, 28320251172,
  28237650280, 28154349406, 28070344080, 27985629645, 27900201246, 27814053821, 27727182079, 27639580492, 27551243270, 27462164414,
  27372337532, 27281755905, 27190412455, 27098299710, 27005409763, 26911734230, 26817264190, 26721990149, 26625901890, 26528988419,
  26431237844, 26332637215, 26233172333, 26132827463, 26031584979, 25929424829, 25826322868, 25722831366, 25619010162, 25514886502,
  25410365965, 25305446748, 25200122762, 25094396432, 24988265899, 24881729283, 24774784683, 24667425792, 24559655061, 24451470529,
  24342870215, 24233852117, 24124409689, 24014536302, 23904238998, 23793524904, 23682373409, 23570777654, 23458754186, 23346296114,
  23233405977, 23120105464, 23006358800, 22892158841, 22777508079, 22662413941, 22546864222, 22430856492, 22314388283, 22197457117,
  22080060474, 21962200909, 21843875872, 21725077610, 21605803467, 21486056031, 21365832614, 21245141135, 21123968213, 21002294860,
  20880129016, 20757467796, 20634401894, 20510757006, 20386613415, 20261968106, 20136818024, 20011160070, 19884991103, 19758307938,
  19631107346, 19503380148, 19375128929, 19246350317, 19117040891, 18987197181, 18856815663, 18725886571, 18594412475, 18462389689,
  18329814484, 18196683047, 18062985053, 17928723057, 17793893090, 17658491093, 17522512953, 17385954490, 17248811456, 17111079531,
  16972747396, 16833817519, 16694285357, 16554146286, 16413395601, 16272028515, 16130127929, 15987762216, 15844750032, 15701100983,
  15556794784, 15411825930, 15266204201, 15119908503, 14972933035, 14825366909, 14677108924, 14528152893, 14378492533, 14228121399,
  14077032928, 13925220435, 13772694209, 13619430080, 13465420918, 13310659398, 13155156065, 12998885231, 12841839096, 12684028359,
  12525426072, 12366081417, 12205947525, 12044996129, 11883218213, 11720604487, 11557145442, 11392852176, 11227693765, 11061659914,
  10894740068, 10726923333, 10558221005, 10388599054, 10218045608, 10046548461, 9874129338, 9700759071, 9526372257, 9351009425,
  9174644082, 8997239091, 8818820289, 8639327492, 8458796099, 8277151688, 8094415433, 7910558513, 7725560075, 7539404177,
  7352066511, 7163521563, 6973750398, 6782729342, 6590433851, 6396840154, 6201915892, 6005656974, 5808008014, 5608937121,
  5408410671, 5206392858, 5002845410, 4797728461, 4590998364, 4382609591, 4172512691, 3960666091, 3746997787, 3531445823,
  3313942991, 3094415565, 2872782619, 2648955452, 2422835177, 2194315844, 1963265880, 1729543723, 1492986504, 1253403613,
  1010571098, 764215149, 514000406, 259499241, 0]

private def c170_out : List Nat :=
[0, 198831595, 397059029, 594682241, 791701170, 988115757, 1183925942, 1379131667, 1573732874, 1767729506,
  1961121506, 2153908819, 2346091389, 2537669163, 2728642087, 2919010109, 3108773177, 3297931240, 3486484248, 3674432153,
  3861774906, 4048512460, 4234644770, 4420171789, 4605093474, 4789409781, 4973120669, 5156226095, 5338726020, 5520620404,
  5701909209, 5882592398, 6062669934, 6242141783, 6421007910, 6599268282, 6776922867, 6953971634, 7130414553, 7306251595,
  7481482732, 7656107937, 7830127185, 8003540450, 8176347708, 8348548937, 8520144115, 8691133221, 8861516235, 9031293138,
  9200463912, 9369028540, 9536987006, 9704339295, 9871085393, 10037225287, 10202758964, 10367686412, 10532007621, 10695722581,
  10858831284, 11021333721, 11183229884, 11344519768, 11505203366, 11665280674, 11824751687, 11983616402, 12141874816, 12299526927,
  12456572734, 12613012236, 12768845432, 12924072322, 13078692908, 13232707190, 13386115170, 13538916850, 13691112233, 13842701321,
  13993684117, 14144060625, 14293830848, 14442994790, 14591552454, 14739503845, 14886848966, 15033587822, 15179720416, 15325246753,
  15470166836, 15614480668, 15758188254, 15901289596, 16043784696, 16185673558, 16326956183, 16467632572, 16607702726, 16747166645,
  16886024329, 17024275777, 17161920987, 17298959955, 17435392678, 17571219151, 17706439368, 17841053321, 17975061003, 18108462403,
  18241257511, 18373446313, 18505028796, 18636004944, 18766374739, 18896138162, 19025295191, 19153845803, 19281789972, 19409127671,
  19535858869, 19661983534, 19787501631, 19912413121, 20036717964, 20160416116, 20283507530, 20405992156, 20527869941, 20649140827,
  20769804754, 20889861657, 21009311467, 21128154111, 21246389511, 21364017585, 21481038245, 21597451400, 21713256951, 21828454794,
  21943044820, 22057026913, 22170400949, 22283166799, 22395324325, 22506873382, 22617813815, 22728145459, 22837868161, 22946981776,
  23055486169, 23163381220, 23270666816, 23377342853, 23483409235, 23588865875, 23693712693, 23797949618, 23901576587, 24004593544,
  24107000440, 24208797234, 24309983892, 24410560388, 24510526701, 24609882818, 24708628731, 24806764441, 24904289953, 25001205278,
  25097510434, 25193205445, 25288290339, 25382765153, 25476629928, 25569884710, 25662529549, 25754564503, 25845989632, 25936805001,
  26027010680, 26116606744, 26205593270, 26293970341, 26381738044, 26468896468, 26555445707, 26641385858, 26726717022, 26811439304,
  26895552810, 26979057651, 27061953940, 27144241793, 27225921330, 27306992672, 27387455942, 27467311265, 27546558769, 27625198583,
  27703230838, 27780655667, 27857473205, 27933683587, 28009286950, 28084283433, 28158673174, 28232456313, 28305632991, 28378203349,
  28450167529, 28521525673, 28592277922, 28662424419, 28731965306, 28800900724, 28869230814, 28936955717, 29004075574, 29070590523,
  29136500703, 29201806251, 29266507303, 29330603994, 29394096456, 29456984821, 29519269218, 29580949775, 29642026621, 29702499887,
  29762369702, 29821636192, 29880299480, 29938359685, 29995816923, 30052671307, 30108922944, 30164571943, 30219618406, 30274062432,
  30327904115, 30381143545, 30433780805, 30485815974, 30537249126, 30588080330, 30638309648, 30687937137, 30736962848, 30785386827,
  30833209112, 30880429735, 30927048721, 30973066091, 31018481858, 31063296029, 31107508601, 31151119564, 31194128899, 31236536581,
  31278342574, 31319546835, 31360149309, 31400149934, 31439548638, 31478345339, 31516539944, 31554132349, 31591122442, 31627510098,
  31663295180, 31698477541, 31733057020, 31767033443, 31800406625, 31833176366, 31865342454, 31896904661, 31927862745, 31958216449,
  31987965500, 32017109611, 32045648476, 32073581773, 32100909162, 32127630285, 32153744765, 32179252205, 32204152188, 32228444277,
  32252128013, 32275202913, 32297668472, 32319524160, 32340769421, 32361403672, 32381426303, 32400836675, 32419634118, 32437817930,
  32455387377, 32472341689, 32488680058, 32504401637, 32519505538, 32533990829, 32547856531, 32561101614, 32573724994, 32585725530,
  32597102017, 32607853181, 32617977673, 32627474058, 32636340807, 32644576283, 32652178716, 32659149549, 32665490205, 32671202453,
  32676288209, 32680748824, 32684585630, 32687799916, 32690392977, 32692366090, 32693720512, 32694457483, 32694578198, 32694083860,
  32692975652, 32691254739, 32688922269, 32685979342, 32682427014, 32678266377, 32673498557, 32668124553, 32662145317, 32655561893,
  32648375279, 32640586482, 32632196630, 32623206634, 32613617358, 32603429675, 32592644497, 32581262659, 32569284977, 32556712247,
  32543545246, 32529784731, 32515431471, 32500486214, 32484949659, 32468822485, 32452105382, 32434799021, 32416904114, 32398421291,
  32379351067, 32359694000, 32339450629, 32318622021, 32297208214, 32275209716, 32252627015, 32229460579, 32205710853, 32181378263,
  32156463213, 32130966086, 32104887207, 32078226917, 32050985533, 32023163350, 31994760643, 31965777662, 31936214600, 31906071664,
  31875349037, 31844046879, 31812165327, 31779704457, 31746664359, 31713045099, 31678846719, 31644069237, 31608712645, 31572776911,
  31536261978, 31499167723, 31461494036, 31423240784, 31384407806, 31344994914, 31305001893, 31264429018, 31223276964, 31181545335,
  31139233793, 31096341885, 31052869126, 31008815093, 30964179241, 30918960993, 30873160301, 30826776521, 30779808976, 30732256958,
  30684119724, 30635396496, 30586086463, 30536188878, 30485702857, 30434627478, 30382961782, 30330704879, 30277855731, 30224413262,
  30170376464, 30115744177, 30060515537, 30004689409, 29948264499, 29891239468, 29833612929, 29775383448, 29716549664, 29657110043,
  29597062999, 29536406894, 29475140034, 29413260803, 29350767393, 29287657938, 29223930510, 29159583322, 29094614423, 29029021492,
  28962802457, 28895955105, 28828477016, 28760365937, 28691619273, 28622234654, 28552209285, 28481540513, 28410225530, 28338261423,
  28265645202, 28192373751, 28118443823, 28043852078, 27968595056, 27892669175, 27816070732, 27738795857, 27660840678, 27582201020,
  27502872545, 27422850743, 27342130919, 27260708182, 27178577434, 27095733350, 27012170370, 26927882675, 26842864236, 26757108635,
  26670609128, 26583358615, 26495349605, 26406574174, 26317023923, 26226689921, 26135562666, 26043631938, 25950886745, 25857315201,
  25762904369, 25667640070, 25571506599, 25474486369, 25376559383, 25277701574, 25178455964, 25078820813, 24978855960, 24878588651,
  24777924464, 24676861597, 24575393962, 24473523983, 24371249801, 24268569535, 24165481286, 24061978745, 23958064364, 23853736183,
  23748992219, 23643830471, 23538244394, 23432227357, 23325786404, 23218928661, 23111633517, 23003894113, 22895726996, 22787125275,
  22678091488, 22568647326, 22458757013, 22348413405, 22237618994, 22126381207, 22014687839, 21902536460, 21789924602, 21676849787,
  21563309495, 21449306280, 21334837594, 21219895683, 21104477891, 20988586806, 20872219739, 20755384611, 20638068039, 20520251037,
  20401941543, 20283136674, 20163927122, 20044138584, 19923851344, 19803062386, 19681768655, 19559967052, 19437654436, 19314827622,
  19191483381, 19067612534, 18943217666, 18818295404, 18692842329, 18566854969, 18440329802, 18313257061, 18185639315, 18057472879,
  17928754024, 17799478938, 17669637294, 17539231648, 17408258032, 17276712385, 17144590595, 17011888483, 16878601800, 16744726226,
  16610250441, 16475176915, 16339501104, 16203218384, 16066324050, 15928813315, 15790769080, 15652259718, 15513103884, 15373311186,
  15232861338, 15091748834, 14949983455, 14807544107, 14664424990, 14520715214, 14376313580, 14231213900, 14085409891, 13938895108,
  13791662988, 13643706845, 13495036970, 13345629191, 13195476379, 13044571209, 12892924227, 12740509744, 12587319960, 12433365573,
  12278619636, 12123131332, 11966853790, 11809758745, 11651837179, 11493079803, 11333477109, 11173040194, 11011738133, 10849560633,
  10686497138, 10522536753, 10357690775, 10191925174, 10025228078, 9857587282, 9689024510, 9519510593, 9348980130, 9177473649,
  9004964657, 8831416017, 8656853566, 8481217119, 8304542076, 8126754016, 7947874111, 7767873542, 7586731454, 7404431906,
  7220950590, 7036261993, 6850347179, 6663182473, 6474743332, 6285005986, 6093938074, 5901535507, 5707742897, 5512528355,
  5315858255, 5117696793, 4918005695, 4716745097, 4513871351, 4309338929, 4103098379, 3895108130, 3685296177, 3473600563,
  3259954082, 3044283006, 2826506411, 2606535595, 2384271671, 2159608688, 1932415075, 1702549269, 1469848400, 1234121860,
  995145695, 752646097, 506287705, 255642891, 0]

private def c171_out : List Nat :=
[0, 196634118, 392670438, 588108925, 782949544, 977192262, 1170837044, 1363883858, 1556332671, 1748183451,
  1939436167, 2130090788, 2320147285, 2509605627, 2698465786, 2886727734, 3074391444, 3261456889, 3447924043, 3633792882,
  3819063380, 4003735514, 4187809261, 4371284599, 4554161507, 4736439965, 4918119952, 5099201450, 5279684441, 5459568907,
  5638854832, 5817542201, 5995630999, 6173121211, 6350012825, 6526305829, 6702000211, 6877095960, 7051593067, 7225491522,
  7398791318, 7571492447, 7743594903, 7915098680, 8086003773, 8256310177, 8426017890, 8595126908, 8763637230, 8931548855,
  9098861782, 9265576012, 9431691545, 9597208384, 9762126530, 9926445987, 10090166758, 10253288848, 10415812262, 10577737005,
  10739063084, 10899790506, 11059919278, 11219449408, 11378380904, 11536713775, 11694448031, 11851583682, 12008120738, 12164059210,
  12319399108, 12474140444, 12628283230, 12781827478, 12934773200, 13087120408, 13238869115, 13390019333, 13540571075, 13690524354,
  13839879182, 13988635573, 14136793538, 14284353091, 14431314243, 14577677007, 14723441395, 14868607418, 15013175088, 15157144416,
  15300515411, 15443288084, 15585462445, 15727038502, 15868016263, 16008395735, 16148176926, 16287359841, 16425944484, 16563930860,
  16701318972, 16838108822, 16974300410, 17109893735, 17244888796, 17379285590, 17513084111, 17646284354, 17778886311, 17910889972,
  18042295326, 18173102359, 18303311056, 18432921401, 18561933373, 18690346951, 18818162111, 18945378827, 19071997069, 19198016806,
  19323438003, 19448260623, 19572484625, 19696109965, 19819136596, 19941564467, 20063393524, 20184623709, 20305254960, 20425287211,
  20544720391, 20663554424, 20781789231, 20899424727, 21016460821, 21132897418, 21248734416, 21363971707, 21478609178, 21592646707,
  21706084167, 21818921422, 21931158328, 22042794732, 22153830473, 22264265398, 22374099364, 22483332235, 22591963888, 22699994211,
  22807423100, 22914250459, 23020476200, 23126100243, 23231122516, 23335542954, 23439361499, 23542578101, 23645192717, 23747205310,
  23848615851, 23949424317, 24049630691, 24149234963, 24248237129, 24346637190, 24444435155, 24541631036, 24638224852, 24734216628,
  24829606393, 24924394183, 25018580040, 25112164009, 25205146140, 25297526488, 25389305113, 25480482078, 25571057451, 25661031304,
  25750403712, 25839174754, 25927344514, 26014913078, 26101880535, 26188246979, 26274012506, 26359177216, 26443741211, 26527704596,
  26611067479, 26693829969, 26775992181, 26857554230, 26938516232, 27018878306, 27098640572, 27177803153, 27256366172, 27334329755,
  27411694028, 27488459119, 27564625156, 27640192270, 27715160590, 27789530248, 27863301376, 27936474105, 28009048568, 28081024897,
  28152403225, 28223183684, 28293366405, 28362951520, 28431939160, 28500329456, 28568122536, 28635318529, 28701917563, 28767919764,
  28833325256, 28898134163, 28962346606, 29025962705, 29088982578, 29151406340, 29213234109, 29274466003, 29335102140, 29395142633,
  29454587592, 29513437125, 29571691334, 29629350320, 29686414178, 29742883003, 29798756885, 29854035909, 29908720157, 29962809705,
  30016304623, 30069204977, 30121510828, 30173222232, 30224339237, 30274861887, 30324790220, 30374124268, 30422864056, 30471009602,
  30518560918, 30565518011, 30611880881, 30657649520, 30702823913, 30747404036, 30791389857, 30834781336, 30877578425, 30919781066,
  30961389192, 31002402727, 31042821585, 31082645671, 31121874878, 31160509090, 31198548180, 31235992011, 31272840433, 31309093285,
  31344750393, 31379811570, 31414276618, 31448145325, 31481417465, 31514092797, 31546171067, 31577652006, 31608535329, 31638820735,
  31668507907, 31697596511, 31726086195, 31753976589, 31781267304, 31807957931, 31834048043, 31859537191, 31884424905, 31908710692,
  31932394035, 31955474394, 31977951203, 31999823870, 32021091774, 32041754267, 32061810670, 32081260272, 32100102330, 32118336066,
  32135960664, 32152975270, 32169378989, 32185170881, 32200349961, 32214915194, 32228865491, 32242199706, 32254916630, 32267014986,
  32278493421, 32289350500, 32299584693, 32309194363, 32318177743, 32326536237, 32334271231, 32341384094, 32347876536, 32353750417,
  32359007032, 32363647660, 32367673537, 32371085904, 32373885985, 32376074987, 32377654096, 32378624457, 32378987222, 32378743523,
  32377894476, 32376441178, 32374384680, 32371725990, 32368466151, 32364606241, 32360147211, 32355089966, 32349435504, 32343184776,
  32336338741, 32328898482, 32320864864, 32312238706, 32303020838, 32293212126, 32282813362, 32271825318, 32260248747, 32248084383,
  32235332942, 32221995150, 32208071713, 32193563289, 32178470517, 32162794045, 32146534504, 32129692566, 32112268821, 32094263745,
  32075677858, 32056511660, 32036766177, 32016441412, 31995537835, 31974055897, 31951996029, 31929358640, 31906144120, 31882352836,
  31857985136, 31833041310, 31807521663, 31781426479, 31754756019, 31727510523, 31699690208, 31671295234, 31642325775, 31612781981,
  31582663980, 31551971877, 31520705717, 31488865558, 31456451436, 31423463362, 31389901323, 31355765282, 31321055177, 31285770921,
  31249912362, 31213479363, 31176471761, 31138889367, 31100731966, 31061999316, 31022691660, 30982809642, 30942352840, 30901320890,
  30859713314, 30817529602, 30774769305, 30731431854, 30687516649, 30643023614, 30597952083, 30552301356, 30506070702, 30459259356,
  30411866518, 30363891355, 30315333098, 30266190842, 30216463646, 30166150530, 30115250583, 30063762748, 30011685929, 29959019099,
  29905761080, 29851910987, 29797467668, 29742429811, 29686796059, 29630565009, 29573735211, 29516305288, 29458273690, 29399638816,
  29340399013, 29280552573, 29220097865, 29159033068, 29097356303, 29035065629, 28972159246, 28908635191, 28844491132, 28779724987,
  28714334531, 28648317336, 28581671137, 28514393333, 28446481543, 28377932966, 28308744941, 28238914654, 28168439185, 28097315539,
  28025540595, 27953111101, 27880023715, 27806274975, 27731861295, 27656778972, 27581024135, 27504592912, 27427481129, 27349684451,
  27271198371, 27192018200, 27112139051, 27031555833, 26950263230, 26868255691, 26785527408, 26702072363, 26617884153, 26532956050,
  26447280972, 26360851448, 26273659577, 26185696985, 26096954770, 26007423461, 25917092874, 25825952056, 25733989165, 25641191316,
  25547544387, 25453032739, 25357638863, 25261342851, 25164120750, 25066512580, 24968516609, 24870131097, 24771415883, 24672398213,
  24572983665, 24473170437, 24372952441, 24272332101, 24171307558, 24069876931, 23968038321, 23865785419, 23763120677, 23660042135,
  23556547810, 23452635701, 23348299263, 23243531866, 23138340552, 23032732448, 22926686943, 22820197178, 22713279700, 22605927618,
  22498143470, 22389948947, 22281308273, 22172214304, 22062669532, 21952681384, 21842237655, 21731335915, 21619973696, 21508148520,
  21395857867, 21283104291, 21169885244, 21056192972, 20942024819, 20827383373, 20712265945, 20596680456, 20480613523, 20364046160,
  20246986305, 20129431075, 20011471162, 19892932263, 19773894662, 19654355343, 19534311251, 19413759287, 19292696310, 19171119135,
  19049024533, 18926403325, 18803258096, 18679585473, 18555382037, 18430644316, 18305368788, 18179545686, 18053177579, 17926260782,
  17798791566, 17670766119, 17542174114, 17413018107, 17283294130, 17152998122, 17022125971, 16890673498, 16758636454, 16626010519,
  16492784373, 16358960486, 16224534314, 16089501233, 15953856538, 15817595442, 15680800846, 15543541123, 15405634928, 15267091869,
  15127891660, 14988028795, 14847513055, 14706323346, 14564453868, 14421993731, 14278841736, 14134991695, 13990437325, 13845172181,
  13699189700, 13552483196, 13405062960, 13256904820, 13108001647, 12958346116, 12807948773, 12656783929, 12504843784, 12352139036,
  12198642738, 12044404073, 11889376170, 11733530764, 11576858837, 11419351100, 11260998045, 11101810769, 10941758348, 10780830487,
  10619016631, 10456305885, 10292709546, 10128193584, 9962746127, 9796354970, 9629041837, 9460777559, 9291496735, 9121239893,
  8949980540, 8777681539, 8604368727, 8429981919, 8254556515, 8078018094, 7900387828, 7721636898, 7541744449, 7360694540,
  7178462863, 6995023905, 6810358730, 6624443663, 6437254161, 6248766454, 6058948181, 5867795253, 5675252282, 5481287379,
  5285866918, 5088955095, 4890513636, 4690502677, 4488878570, 4285595787, 4080604876, 3873864266, 3665301952, 3454855977,
  3242459135, 3028037699, 2811510743, 2592789566, 2371775281, 2148361937, 1922417963, 1693801796, 1462350566, 1227873665,
  990147139, 748897180, 503788427, 254393252, 0]

private def c172_m0 : List Nat :=
[0, 194545396, 388498742, 581860026, 774629238, 966806367, 1158391404, 1349384339, 1539785164, 1729593871,
  1918810452, 2107434899, 2295467207, 2482907369, 2669755380, 2856011235, 3041674930, 3226746462, 3411225828, 3595113025,
  3778408053, 3961110910, 4143221596, 4324740112, 4505666458, 4686000637, 4865742651, 5044892504, 5223450199, 5401415741,
  5578789135, 5755570387, 5931759504, 6107356493, 6282361363, 6456774122, 6630594779, 6803823345, 6976459830, 7148504246,
  7319956605, 7490816919, 7661085202, 7830761468, 7999845731, 8168338007, 8336238311, 8503546660, 8670263071, 8836387561,
  9001920148, 9166860851, 9331209689, 9494966681, 9658131847, 9820705209, 9982686787, 10144076602, 10304874677, 10465081034,
  10624695696, 10783718685, 10942150026, 11099989742, 11257237857, 11413894396, 11569959383, 11725432843, 11880314801, 12034605282,
  12188304311, 12341411914, 12493928116, 12645852942, 12797186418, 12947928569, 13098079420, 13247638996, 13396607321, 13544984421,
  13692770320, 13839965041, 13986568609, 14132581047, 14278002377, 14422832623, 14567071805, 14710719946, 14853777065, 14996243183,
  15138118319, 15279402492, 15420095719, 15560198016, 15699709399, 15838629883, 15976959482, 16114698208, 16251846072, 16388403084,
  16524369252, 16659744584, 16794529085, 16928722759, 17062325609, 17195337635, 17327758836, 17459589209, 17590828749, 17721477449,
  17851535300, 17981002290, 18109878405, 18238163628, 18365857941, 18492961322, 18619473746, 18745395186, 18870725612, 18995464990,
  19119613284, 19243170453, 19366136453, 19488511236, 19610294751, 19731486942, 19852087750, 19972097110, 20091514954, 20210341207,
  20328575791, 20446218622, 20563269610, 20679728659, 20795595668, 20910870529, 21025553127, 21139643340, 21253141038, 21366046083,
  21478358329, 21590077619, 21701203807, 21811736754, 21921676330, 22031022414, 22139774895, 22247933672, 22355498653, 22462469754,
  22568846898, 22674630015, 22779819042, 22884413924, 22988414612, 23091821064, 23194633245, 23296851126, 23398474685, 23499503906,
  23599938778, 23699779297, 23799025464, 23897677287, 23995734777, 24093197952, 24190066835, 24286341454, 24382021842, 24477108038,
  24571600085, 24665498031, 24758801928, 24851511833, 24943627806, 25035149911, 25126078217, 25216412796, 25306153723, 25395301076,
  25483854938, 25571815395, 25659182534, 25745956448, 25832137230, 25917724978, 26002719792, 26087121774, 26170931028, 26254147661,
  26336771784, 26418803508, 26500242945, 26581090210, 26661345418, 26741008687, 26820080136, 26898559884, 26976448053, 27053744765,
  27130450142, 27206564308, 27282087388, 27357019506, 27431360786, 27505111354, 27578271335, 27650840854, 27722820036, 27794209005,
  27865007886, 27935216802, 28004835875, 28073865227, 28142304980, 28210155253, 28277416165, 28344087833, 28410170372, 28475663897,
  28540568519, 28604884349, 28668611495, 28731750063, 28794300160, 28856261895, 28917635374, 28978420701, 29038617976, 29098227295,
  29157248751, 29215682433, 29273528425, 29330786812, 29387457672, 29443541081, 29499037107, 29553945816, 29608267267, 29662001515,
  29715148609, 29767708592, 29819681503, 29871067373, 29921866229, 29972078091, 30021702971, 30070740877, 30119191809, 30167055762,
  30214332724, 30261022675, 30307125588, 30352641427, 30397570149, 30441911701, 30485666024, 30528833047, 30571412692, 30613404871,
  30654809486, 30695626429, 30735855583, 30775496819, 30814549998, 30853014972, 30890891579, 30928179646, 30964878987, 31000989405,
  31036510690, 31071442617, 31105784950, 31139537437, 31172699812, 31205271795, 31237253090, 31268643385, 31299442352, 31329649647,
  31359264906, 31388287749, 31416717777, 31444554572, 31471797695, 31498446688, 31524501071, 31549960341, 31574823973, 31599091417,
  31622762098, 31645835414, 31668310737, 31690187410, 31711464746, 31732142027, 31752218502, 31771693385, 31790565854, 31808835049,
  31826500068, 31843559966, 31860013753, 31875860389, 31891098780, 31905727777, 31919746168, 31933152673, 31945945939, 31958124529,
  31969686913, 31980631456, 31990956393, 32000663091, 32009752901, 32018227154, 32026087164, 32033334586, 32039971222, 32045998317,
  32051417096, 32056228743, 32060434448, 32064035384, 32067032706, 32069427552, 32071221016, 32072414200, 32073008188, 32073004046,
  32072402823, 32071205523, 32069413106, 32067026568, 32064046940, 32060475126, 32056311987, 32051558474, 32046215493, 32040283959,
  32033764907, 32026659160, 32018967493, 32010690692, 32001829581, 31992384908, 31982357403, 31971747778, 31960556725, 31948784919,
  31936433045, 31923501769, 31909991708, 31895903460, 31881237636, 31865994826, 31850175663, 31833780699, 31816810372, 31799265164,
  31781145538, 31762452480, 31743185958, 31723346406, 31702934239, 31681949852, 31660393619, 31638265893, 31615567008, 31592297276,
  31568456954, 31544046312, 31519065601, 31493515049, 31467394862, 31440705225, 31413446266, 31385618126, 31357220924, 31328254757,
  31298719699, 31268615763, 31237942978, 31206701349, 31174890858, 31142511462, 31109563094, 31076045664, 31041959057, 31007303092,
  30972077605, 30936282404, 30899917274, 30862981972, 30825476230, 30787400262, 30748754679, 30709539034, 30669752939, 30629395890,
  30588467354, 30546966858, 30504893808, 30462247581, 30419028076, 30375234603, 30330866441, 30285922836, 30240403001, 30194306116,
  30147631326, 30100377842, 30052544738, 30004131052, 29955135785, 29905558006, 29855396640, 29804650572, 29753318756, 29701399995,
  29648893386, 29595797758, 29542111782, 29487834086, 29432963250, 29377497808, 29321436367, 29264777363, 29207519179, 29149660148,
  29091198549, 29032132737, 28972460878, 28912181079, 28851291389, 28789789993, 28727674917, 28664943819, 28601594607, 28537625045,
  28473032696, 28407815286, 28341970205, 28275495064, 28208387055, 28140643510, 28072261608, 28003238424, 27933570957, 27863256082,
  27792290544, 27720670996, 27648393974, 27575455891, 27501853043, 27427581559, 27352637567, 27277016895, 27200715210, 27123728009,
  27046050607, 26967678123, 26888605473, 26808827350, 26728338212, 26647132261, 26565203492, 26482545517, 26399151623, 26315014747,
  26230127438, 26144481817, 26058069536, 25970881720, 25882908930, 25794141017, 25704567067, 25614175285, 25522952833, 25430885648,
  25337958157, 25244152926, 25149450137, 25053825950, 24957817398, 24861422777, 24764640355, 24667468392, 24569966727, 24472162606,
  24373961607, 24275361928, 24176357481, 24076950690, 23977139696, 23876922618, 23776297557, 23675258205, 23573807013, 23471942020,
  23369661244, 23266962684, 23163839795, 23060285947, 22956308182, 22851913627, 22747081671, 22641805455, 22536101526, 22429962993,
  22323392395, 22216411421, 22108984296, 22001103876, 21892772653, 21783998054, 21674767874, 21565079683, 21454931013, 21344319386,
  21233242282, 21121702256, 21009696758, 20897218035, 20784263431, 20670835534, 20556931655, 20442559715, 20327706331, 20212352517,
  20096506211, 19980164530, 19863418166, 19746092816, 19628268764, 19509942994, 19391112451, 19271774036, 19151924608, 19031560982,
  18910679929, 18789272270, 18667340590, 18544881517, 18421891630, 18298367458, 18174305479, 18049695926, 17924541369, 17798838122,
  17672582455, 17545770557, 17418392102, 17290449644, 17161939216, 17032856757, 16903198155, 16772959231, 16642135736, 16510723350,
  16378710754, 16246100416, 16112887793, 15979068261, 15844637115, 15709589568, 15574008521, 15437962347, 15301269701, 15163940191,
  15025953531, 14887304215, 14748002024, 14608025864, 14467369935, 14326123347, 14184184901, 14041548409, 13898207588, 13754155993,
  13609387061, 13463894107, 13317687420, 13170742830, 13023053206, 12874611224, 12725427430, 12575476135, 12424749539, 12273258341,
  12120975592, 11967950476, 11814136123, 11659504266, 11504045888, 11347751700, 11190612194, 11032638467, 10873799595, 10714085283,
  10553484976, 10391987780, 10229604990, 10066302578, 9902068671, 9736891063, 9570791479, 9403740750, 9235673475, 9066630182,
  8896584378, 8725498926, 8553399663, 8380226405, 8206014551, 8030689679, 7854272963, 7676735582, 7498056682, 7318220322,
  7137202194, 6954976785, 6771525159, 6586823641, 6400847689, 6213573531, 6024968807, 5835029428, 5643700006, 5450948652,
  5256741740, 5061043466, 4863815556, 4665018146, 4464607588, 4262538354, 4058760993, 3853233932, 3645885167, 3436652742,
  3225469449, 3012261562, 2796948155, 2579440527, 2359639791, 2137439996, 1912709571, 1685306953, 1455069272, 1221805920,
  985292943, 745256533, 501361329, 253179703, 0]

private def c172_out : List Nat :=
[0, 194536312, 388480598, 581832848, 774593051, 966761197, 1158337276, 1349321280, 1539713199, 1729513026,
  1918720753, 2107336373, 2295359880, 2482791268, 2669630532, 2855877667, 3041532670, 3226595536, 3411066264, 3594944851,
  3778231296, 3960925598, 4143027757, 4324537774, 4505455650, 4685781386, 4865514986, 5044656453, 5223205791, 5401163005,
  5578528100, 5755301083, 5931481960, 6107070738, 6282067426, 6456472033, 6630284568, 6803505042, 6976133465, 7148169849,
  7319614206, 7490466549, 7660726891, 7830395246, 7999471629, 8167956056, 8335848542, 8503149104, 8669857758, 8835974523,
  9001499416, 9166432456, 9330773662, 9494523054, 9657680653, 9820246478, 9982220551, 10143602894, 10304393529, 10464592478,
  10624199764, 10783215410, 10941639440, 11099471877, 11256712746, 11413362072, 11569419879, 11724886192, 11879761036, 12034044436,
  12187736417, 12340837005, 12493346225, 12645264103, 12796590664, 12947325933, 13097469936, 13247022698, 13395984243, 13544354597,
  13692133783, 13839321826, 13985918750, 14131924578, 14277339332, 14422163036, 14566395711, 14710037379, 14853088060, 14995547774,
  15137416541, 15278694379, 15419381306, 15559477338, 15698982491, 15837896780, 15976220218, 16113952818, 16251094591, 16387645547,
  16523605695, 16658975042, 16793753593, 16927941353, 17061538324, 17194544507, 17326959900, 17458784501, 17590018304, 17720661303,
  17850713488, 17980174848, 18109045368, 18237325033, 18365013823, 18492111717, 18618618690, 18744534716, 18869859763, 18994593799,
  19118736786, 19242288684, 19365249449, 19487619034, 19609397387, 19730584453, 19851180171, 19971184478, 20090597305, 20209418578,
  20327648218, 20445286141, 20562332257, 20678786471, 20794648682, 20909918781, 21024596653, 21138682177, 21252175222, 21365075651,
  21477383318, 21589098066, 21700219748, 21810748226, 21920683370, 22030025058, 22138773179, 22246927634, 22354488330, 22461455182,
  22567828114, 22673607055, 22778791943, 22883382723, 22987379346, 23090781770, 23193589959, 23295803885, 23397423526, 23498448865,
  23598879893, 23698716604, 23797959000, 23896607088, 23994660881, 24092120395, 24188985654, 24285256685, 24380933522, 24476016203,
  24570504772, 24664399277, 24757699770, 24850406307, 24942518948, 25034037758, 25124962806, 25215294163, 25305031904, 25394176108,
  25482726857, 25570684237, 25658048336, 25744819246, 25830997061, 25916581878, 26001573797, 26085972920, 26169779352, 26252993198,
  26335614571, 26417643580, 26499080339, 26579924961, 26660177563, 26739838261, 26818907175, 26897384424, 26975270130, 27052564414,
  27129267400, 27205379210, 27280899969, 27355829801, 27430168832, 27503917186, 27577074988, 27649642364, 27721619438, 27793006335,
  27863803178, 27934010091, 28003627197, 28072654617, 28141092472, 28208940883, 28276199967, 28342869842, 28408950623, 28474442425,
  28539345359, 28603659535, 28667385062, 28730522045, 28793070592, 28855030811, 28916402809, 28977186689, 29037382551, 29096990491,
  29156010602, 29214442973, 29272287689, 29329544833, 29386214485, 29442296718, 29497791603, 29552699204, 29607019581, 29660752788,
  29713898875, 29766457885, 29818429856, 29869814819, 29920612801, 29970823822, 30020447895, 30069485027, 30117935217, 30165798461,
  30213074747, 30259764055, 30305866357, 30351381618, 30396309794, 30440650833, 30484404675, 30527571250, 30570150479, 30612142274,
  30653546537, 30694363160, 30734592026, 30774233006, 30813285961, 30851750743, 30889627189, 30926915127, 30963614371, 30999724723,
  31035245973, 31070177897, 31104520258, 31138272804, 31171435269, 31204007373, 31235988820, 31267379298, 31298178479, 31328386018,
  31358001552, 31387024701, 31415455065, 31443292226, 31470535746, 31497185166, 31523240006, 31548699763, 31573563912, 31597831903,
  31621503161, 31644577084, 31667053044, 31688930383, 31710208415, 31730886421, 31750963650, 31770439317, 31789312599, 31807582636,
  31825248526, 31842309325, 31858764041, 31874611635, 31889851013, 31904481026, 31918500461, 31931908039, 31944702406, 31956882126,
  31968445669, 31979391398, 31989717549, 31999425490, 32008516570, 32016992121, 32024853457, 32032102232, 32038740248, 32044768750,
  32050188963, 32055002070, 32059209262, 32062811712, 32065810574, 32068206986, 32070002042, 32071196844, 32071792475, 32071790002,
  32071190473, 32069994893, 32068204221, 32065819453, 32062841619, 32059271624, 32055110329, 32050358684, 32045017595, 32039087977,
  32032570865, 32025467082, 32017777402, 32009502612, 32000643535, 31991200920, 31981175496, 31970567975, 31959379049, 31947609392,
  31935259689, 31922330607, 31908822762, 31894736753, 31880073189, 31864832661, 31849015802, 31832623164, 31815655185, 31798112346,
  31779995110, 31761304463, 31742040373, 31722203275, 31701793583, 31680811691, 31659257973, 31637132783, 31614436454, 31591169298,
  31567331572, 31542923547, 31517945472, 31492397575, 31466280063, 31439593121, 31412336876, 31384511470, 31356117021, 31327153626,
  31297621359, 31267520233, 31236850277, 31205611495, 31173803869, 31141427357, 31108481892, 31074967383, 31040883715, 31006230707,
  30971008194, 30935215985, 30898853865, 30861921590, 30824418892, 30786345986, 30747703482, 30708490934, 30668707953, 30628354035,
  30587428646, 30545931314, 30503861445, 30461218416, 30418002125, 30374211882, 30329846966, 30284906623, 30239390067, 30193296476,
  30146624997, 30099374839, 30051545077, 30003134749, 29954142856, 29904568466, 29854410504, 29803667855, 29752339473, 29700424162,
  29647921018, 29594828870, 29541146389, 29486872202, 29432004890, 29376542987, 29320485099, 29263829662, 29206575060, 29148719625,
  29090261636, 29031199448, 28971531227, 28911255080, 28850369055, 28788871338, 28726759955, 28664032564, 28600687072, 28536721244,
  28472132642, 28406918992, 28341077685, 28274606331, 28207502122, 28139762390, 28071384314, 28002364969, 27932701353, 27862390342,
  27791428680, 27719813021, 27647539901, 27574605732, 27501006810, 27426739264, 27351799222, 27276182512, 27199884801, 27122901586,
  27045228182, 26966859708, 26887791080, 26808016991, 26727531898, 26646330004, 26564405304, 26481751408, 26398361605, 26314228831,
  26229345635, 26143704138, 26057295992, 25970112323, 25882143691, 25793379946, 25703810176, 25613422584, 25522204333, 25430141360,
  25337218091, 25243417092, 25148718546, 25053098613, 24957094315, 24860703947, 24763925778, 24666758068, 24569260656, 24471460788,
  24373264043, 24274668618, 24175668424, 24076265886, 23976459145, 23876246321, 23775625513, 23674590414, 23573143475, 23471282735,
  23369006213, 23266311907, 23163193271, 23059643676, 22955670164, 22851279862, 22746452159, 22641180196, 22535480521, 22429346241,
  22322779896, 22215803176, 22108380305, 22000504138, 21892177168, 21783406822, 21674180896, 21564496959, 21454352542, 21343745168,
  21232672317, 21121136544, 21009135300, 20896660831, 20783710481, 20670286837, 20556387212, 20442019525, 20327170395, 20211820834,
  20095978782, 19979641354, 19862899244, 19745578148, 19627758349, 19509436833, 19390610543, 19271276382, 19151431208, 19031071836,
  18910195036, 18788791631, 18666864204, 18544409384, 18421423750, 18297903832, 18173846106, 18049240807, 17924090503, 17798391509,
  17672140096, 17545332451, 17417958249, 17290020045, 17161513870, 17032435665, 16902781317, 16772546646, 16641727404, 16510319271,
  16378310928, 16245704843, 16112496473, 15978681194, 15844254301, 15709211007, 15573634214, 15437592293, 15300903901, 15163578644,
  15025596238, 14886951176, 14747653239, 14607681333, 14467029658, 14325787324, 14183853131, 14041220893, 13897884325, 13753836983,
  13609072304, 13463583603, 13317381169, 13170440832, 13022755462, 12874317734, 12725138194, 12575191152, 12424468809, 12272981864,
  12120703369, 11967682506, 11813872406, 11659244802, 11503790678, 11347500744, 11190365491, 11032396017, 10873561398, 10713851339,
  10553255285, 10391762342, 10229383806, 10066085647, 9901855993, 9736682639, 9570587309, 9403540834, 9235477813, 9066438774,
  8896397223, 8725316025, 8553221015, 8380052010, 8205844409, 8030523790, 7854111327, 7676578199, 7497903553, 7318071447,
  7137057573, 6954836417, 6771389045, 6586691781, 6400720082, 6213450177, 6024849707, 5834914582, 5643589414, 5450842313,
  5256639655, 5060945634, 4863721978, 4664928822, 4464522518, 4262457538, 4058684430, 3853161622, 3645817110, 3436588938,
  3225409898, 3012206264, 2796897110, 2579393735, 2359597253, 2137401712, 1912675540, 1685277176, 1455043749, 1221784651,
  985275928, 745243771, 501352821, 253175449, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 654 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 524 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 105951054 106772380 1000000 tailC_130_1024 524 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 376097714251 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    376097714251 * 821326 ^ 120 ≤ 21 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 21 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 654, (runPrimalTours 654 130 1024 120 (gsInitList180 654)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 654) (b := 130) (epsP := 1024) (s_sub_b := 524) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 105951054) (bp := 106772380) (p := 821326) (q := 1000000)
    (D := 1000000000) (A := 376097714251) (B := 21) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 654 169 44000 5 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 485) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 654 170 44000 4 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 484) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 654 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 483) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 654 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 482) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 654 172 44000 2 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 482) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 654 172 44000 16 c171_out = c172_out := by
  have ha0 : runPrimalTours 654 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 654 172 44000 16 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 654 172 44000 t c171_out) (show (16 : Nat) = 14 + 2 from rfl)).trans
      ((runPrimalTours_add 654 172 44000 14 2 c171_out).trans
        ((congrArg (runPrimalTours 654 172 44000 2) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 654 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 654 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 194530473 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 654 W14_D_FIN W14_EPS_172 (runCone 654 w14OuterCone c172_out) = 194530473 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 194530473 D24 (3294621 * 3294621) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 654 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 654 654 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 654 654 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 654, (gsSchedUQ24_180 654 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 654 w14OuterStages = (runPrimalTours 654 172 W14_EPS_172 16 (runPrimalTours 654 171 W14_EPS_172 3 (runPrimalTours 654 170 W14_EPS_172 4 (runPrimalTours 654 169 W14_EPS_172 5 (runPrimalTours 654 130 W14_EPS_PRE 120 (gsInitList180 654)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 654 w14OuterStages = (runPrimalTours 654 172 44000 16 (runPrimalTours 654 171 44000 3 (runPrimalTours 654 170 44000 4 (runPrimalTours 654 169 44000 5 (runPrimalTours 654 130 1024 120 (gsInitList180 654)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 654, (runPrimalTours 654 169 44000 5 (runPrimalTours 654 130 1024 120 (gsInitList180 654))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h_stage0_le r hr
  have h2 : ∀ r ≤ 654, (runPrimalTours 654 170 44000 4 (runPrimalTours 654 169 44000 5 (runPrimalTours 654 130 1024 120 (gsInitList180 654)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h1 r hr
  have h3 : ∀ r ≤ 654, (runPrimalTours 654 171 44000 3 (runPrimalTours 654 170 44000 4 (runPrimalTours 654 169 44000 5 (runPrimalTours 654 130 1024 120 (gsInitList180 654))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 16 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 654 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 654) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 654) (le_refl 654)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 654) (le_refl 654)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 194530473 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 654 W14_D_FIN W14_EPS_172
            (runCone 654 w14OuterCone (gsSchedUQ24_180 654 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 654 W14_D_FIN W14_EPS_172 (runCone 654 w14OuterCone c172_out) := hmono_n
      _ = 194530473 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((194530473 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((3294621 * 3294621 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
