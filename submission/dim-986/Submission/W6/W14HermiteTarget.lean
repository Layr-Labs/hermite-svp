import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 986` Hermite Multiplier (`gamma = 63413921 / 10000 = 6341.392100`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 170x22 -> 171x5` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `293764123` (`gamma_exact = 6341.388943 <= 6341.392100`).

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
def W14_GAMMA_NUM : Nat := 63413921
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 170 22 W14_EPS_172
  , .primal 171 5 W14_EPS_172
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
[0, 2487999680, 4970947584, 7448843712, 9921688064, 12389480640, 14852221440, 17309910464, 19762547712, 22210133184,
  24652666880, 27090148800, 29522578944, 31949957312, 34372283904, 36789558720, 39201781760, 41608953024, 44011072512, 46408140224,
  48800156160, 51187120320, 53569032704, 55945893312, 58317702144, 60684459200, 63046164480, 65402817984, 67754419712, 70100969664,
  72442467840, 74778914240, 77110308864, 79436651712, 81757942784, 84074182080, 86385369600, 88691505344, 90992589312, 93288621504,
  95579601920, 97865530560, 100146407424, 102422232512, 104693005824, 106958727360, 109219397120, 111475015104, 113725581312, 115971095744,
  118211558400, 120446969280, 122677328384, 124902635712, 127122891264, 129338095040, 131548247040, 133753347264, 135953395712, 138148392384,
  140338337280, 142523230400, 144703071744, 146877861312, 149047599104, 151212285120, 153371919360, 155526501824, 157676032512, 159820511424,
  161959938560, 164094313920, 166223637504, 168347909312, 170467129344, 172581297600, 174690414080, 176794478784, 178893491712, 180987452864,
  183076362240, 185160219840, 187239025664, 189312779712, 191381481984, 193445132480, 195503731200, 197557278144, 199605773312, 201649216704,
  203687608320, 205720948160, 207749236224, 209772472512, 211790657024, 213803789760, 215811870720, 217814899904, 219812877312, 221805802944,
  223793676800, 225776498880, 227754269184, 229726987712, 231694654464, 233657269440, 235614832640, 237567344064, 239514803712, 241457211584,
  243394567680, 245326872000, 247254124544, 249176325312, 251093474304, 253005571520, 254912616960, 256814610624, 258711552512, 260603442624,
  262490280960, 264372067520, 266248802304, 268120485312, 269987116544, 271848696000, 273705223680, 275556699584, 277403123712, 279244496064,
  281080816640, 282912085440, 284738302464, 286559467712, 288375581184, 290186642880, 291992652800, 293793610944, 295589517312, 297380371904,
  299166174720, 300946925760, 302722625024, 304493272512, 306258868224, 308019412160, 309774904320, 311525344704, 313270733312, 315011070144,
  316746355200, 318476588480, 320201769984, 321921899712, 323636977664, 325347003840, 327051978240, 328751900864, 330446771712, 332136590784,
  333821358080, 335501073600, 337175737344, 338845349312, 340509909504, 342169417920, 343823874560, 345473279424, 347117632512, 348756933824,
  350391183360, 352020381120, 353644527104, 355263621312, 356877663744, 358486654400, 360090593280, 361689480384, 363283315712, 364872099264,
  366455831040, 368034511040, 369608139264, 371176715712, 372740240384, 374298713280, 375852134400, 377400503744, 378943821312, 380482087104,
  382015301120, 383543463360, 385066573824, 386584632512, 388097639424, 389605594560, 391108497920, 392606349504, 394099149312, 395586897344,
  397069593600, 398547238080, 400019830784, 401487371712, 402949860864, 404407298240, 405859683840, 407307017664, 408749299712, 410186529984,
  411618708480, 413045835200, 414467910144, 415884933312, 417296904704, 418703824320, 420105692160, 421502508224, 422894272512, 424280985024,
  425662645760, 427039254720, 428410811904, 429777317312, 431138770944, 432495172800, 433846522880, 435192821184, 436534067712, 437870262464,
  439201405440, 440527496640, 441848536064, 443164523712, 444475459584, 445781343680, 447082176000, 448377956544, 449668685312, 450954362304,
  452234987520, 453510560960, 454781082624, 456046552512, 457306970624, 458562336960, 459812651520, 461057914304, 462298125312, 463533284544,
  464763392000, 465988447680, 467208451584, 468423403712, 469633304064, 470838152640, 472037949440, 473232694464, 474422387712, 475607029184,
  476786618880, 477961156800, 479130642944, 480295077312, 481454459904, 482608790720, 483758069760, 484902297024, 486041472512, 487175596224,
  488304668160, 489428688320, 490547656704, 491661573312, 492770438144, 493874251200, 494973012480, 496066721984, 497155379712, 498238985664,
  499317539840, 500391042240, 501459492864, 502522891712, 503581238784, 504634534080, 505682777600, 506725969344, 507764109312, 508797197504,
  509825233920, 510848218560, 511866151424, 512879032512, 513886861824, 514889639360, 515887365120, 516880039104, 517867661312, 518850231744,
  519827750400, 520800217280, 521767632384, 522729995712, 523687307264, 524639567040, 525586775040, 526528931264, 527466035712, 528398088384,
  529325089280, 530247038400, 531163935744, 532075781312, 532982575104, 533884317120, 534781007360, 535672645824, 536559232512, 537440767424,
  538317250560, 539188681920, 540055061504, 540916389312, 541772665344, 542623889600, 543470062080, 544311182784, 545147251712, 545978268864,
  546804234240, 547625147840, 548441009664, 549251819712, 550057577984, 550858284480, 551653939200, 552444542144, 553230093312, 554010592704,
  554786040320, 555556436160, 556321780224, 557082072512, 557837313024, 558587501760, 559332638720, 560072723904, 560807757312, 561537738944,
  562262668800, 562982546880, 563697373184, 564407147712, 565111870464, 565811541440, 566506160640, 567195728064, 567880243712, 568559707584,
  569234119680, 569903480000, 570567788544, 571227045312, 571881250304, 572530403520, 573174504960, 573813554624, 574447552512, 575076498624,
  575700392960, 576319235520, 576933026304, 577541765312, 578145452544, 578744088000, 579337671680, 579926203584, 580509683712, 581088112064,
  581661488640, 582229813440, 582793086464, 583351307712, 583904477184, 584452594880, 584995660800, 585533674944, 586066637312, 586594547904,
  587117406720, 587635213760, 588147969024, 588655672512, 589158324224, 589655924160, 590148472320, 590635968704, 591118413312, 591595806144,
  592068147200, 592535436480, 592997673984, 593454859712, 593906993664, 594354075840, 594796106240, 595233084864, 595665011712, 596091886784,
  596513710080, 596930481600, 597342201344, 597748869312, 598150485504, 598547049920, 598938562560, 599325023424, 599706432512, 600082789824,
  600454095360, 600820349120, 601181551104, 601537701312, 601888799744, 602234846400, 602575841280, 602911784384, 603242675712, 603568515264,
  603889303040, 604205039040, 604515723264, 604821355712, 605121936384, 605417465280, 605707942400, 605993367744, 606273741312, 606549063104,
  606819333120, 607084551360, 607344717824, 607599832512, 607849895424, 608094906560, 608334865920, 608569773504, 608799629312, 609024433344,
  609244185600, 609458886080, 609668534784, 609873131712, 610072676864, 610267170240, 610456611840, 610641001664, 610820339712, 610994625984,
  611163860480, 611328043200, 611487174144, 611641253312, 611790280704, 611934256320, 612073180160, 612207052224, 612335872512, 612459641024,
  612578357760, 612692022720, 612800635904, 612904197312, 613002706944, 613096164800, 613184570880, 613267925184, 613346227712, 613419478464,
  613487677440, 613550824640, 613608920064, 613661963712, 613709955584, 613752895680, 613790784000, 613823620544, 613851405312, 613874138304,
  613891819520, 613904448960, 613912026624, 613914552512, 613912026624, 613904448960, 613891819520, 613874138304, 613851405312, 613823620544,
  613790784000, 613752895680, 613709955584, 613661963712, 613608920064, 613550824640, 613487677440, 613419478464, 613346227712, 613267925184,
  613184570880, 613096164800, 613002706944, 612904197312, 612800635904, 612692022720, 612578357760, 612459641024, 612335872512, 612207052224,
  612073180160, 611934256320, 611790280704, 611641253312, 611487174144, 611328043200, 611163860480, 610994625984, 610820339712, 610641001664,
  610456611840, 610267170240, 610072676864, 609873131712, 609668534784, 609458886080, 609244185600, 609024433344, 608799629312, 608569773504,
  608334865920, 608094906560, 607849895424, 607599832512, 607344717824, 607084551360, 606819333120, 606549063104, 606273741312, 605993367744,
  605707942400, 605417465280, 605121936384, 604821355712, 604515723264, 604205039040, 603889303040, 603568515264, 603242675712, 602911784384,
  602575841280, 602234846400, 601888799744, 601537701312, 601181551104, 600820349120, 600454095360, 600082789824, 599706432512, 599325023424,
  598938562560, 598547049920, 598150485504, 597748869312, 597342201344, 596930481600, 596513710080, 596091886784, 595665011712, 595233084864,
  594796106240, 594354075840, 593906993664, 593454859712, 592997673984, 592535436480, 592068147200, 591595806144, 591118413312, 590635968704,
  590148472320, 589655924160, 589158324224, 588655672512, 588147969024, 587635213760, 587117406720, 586594547904, 586066637312, 585533674944,
  584995660800, 584452594880, 583904477184, 583351307712, 582793086464, 582229813440, 581661488640, 581088112064, 580509683712, 579926203584,
  579337671680, 578744088000, 578145452544, 577541765312, 576933026304, 576319235520, 575700392960, 575076498624, 574447552512, 573813554624,
  573174504960, 572530403520, 571881250304, 571227045312, 570567788544, 569903480000, 569234119680, 568559707584, 567880243712, 567195728064,
  566506160640, 565811541440, 565111870464, 564407147712, 563697373184, 562982546880, 562262668800, 561537738944, 560807757312, 560072723904,
  559332638720, 558587501760, 557837313024, 557082072512, 556321780224, 555556436160, 554786040320, 554010592704, 553230093312, 552444542144,
  551653939200, 550858284480, 550057577984, 549251819712, 548441009664, 547625147840, 546804234240, 545978268864, 545147251712, 544311182784,
  543470062080, 542623889600, 541772665344, 540916389312, 540055061504, 539188681920, 538317250560, 537440767424, 536559232512, 535672645824,
  534781007360, 533884317120, 532982575104, 532075781312, 531163935744, 530247038400, 529325089280, 528398088384, 527466035712, 526528931264,
  525586775040, 524639567040, 523687307264, 522729995712, 521767632384, 520800217280, 519827750400, 518850231744, 517867661312, 516880039104,
  515887365120, 514889639360, 513886861824, 512879032512, 511866151424, 510848218560, 509825233920, 508797197504, 507764109312, 506725969344,
  505682777600, 504634534080, 503581238784, 502522891712, 501459492864, 500391042240, 499317539840, 498238985664, 497155379712, 496066721984,
  494973012480, 493874251200, 492770438144, 491661573312, 490547656704, 489428688320, 488304668160, 487175596224, 486041472512, 484902297024,
  483758069760, 482608790720, 481454459904, 480295077312, 479130642944, 477961156800, 476786618880, 475607029184, 474422387712, 473232694464,
  472037949440, 470838152640, 469633304064, 468423403712, 467208451584, 465988447680, 464763392000, 463533284544, 462298125312, 461057914304,
  459812651520, 458562336960, 457306970624, 456046552512, 454781082624, 453510560960, 452234987520, 450954362304, 449668685312, 448377956544,
  447082176000, 445781343680, 444475459584, 443164523712, 441848536064, 440527496640, 439201405440, 437870262464, 436534067712, 435192821184,
  433846522880, 432495172800, 431138770944, 429777317312, 428410811904, 427039254720, 425662645760, 424280985024, 422894272512, 421502508224,
  420105692160, 418703824320, 417296904704, 415884933312, 414467910144, 413045835200, 411618708480, 410186529984, 408749299712, 407307017664,
  405859683840, 404407298240, 402949860864, 401487371712, 400019830784, 398547238080, 397069593600, 395586897344, 394099149312, 392606349504,
  391108497920, 389605594560, 388097639424, 386584632512, 385066573824, 383543463360, 382015301120, 380482087104, 378943821312, 377400503744,
  375852134400, 374298713280, 372740240384, 371176715712, 369608139264, 368034511040, 366455831040, 364872099264, 363283315712, 361689480384,
  360090593280, 358486654400, 356877663744, 355263621312, 353644527104, 352020381120, 350391183360, 348756933824, 347117632512, 345473279424,
  343823874560, 342169417920, 340509909504, 338845349312, 337175737344, 335501073600, 333821358080, 332136590784, 330446771712, 328751900864,
  327051978240, 325347003840, 323636977664, 321921899712, 320201769984, 318476588480, 316746355200, 315011070144, 313270733312, 311525344704,
  309774904320, 308019412160, 306258868224, 304493272512, 302722625024, 300946925760, 299166174720, 297380371904, 295589517312, 293793610944,
  291992652800, 290186642880, 288375581184, 286559467712, 284738302464, 282912085440, 281080816640, 279244496064, 277403123712, 275556699584,
  273705223680, 271848696000, 269987116544, 268120485312, 266248802304, 264372067520, 262490280960, 260603442624, 258711552512, 256814610624,
  254912616960, 253005571520, 251093474304, 249176325312, 247254124544, 245326872000, 243394567680, 241457211584, 239514803712, 237567344064,
  235614832640, 233657269440, 231694654464, 229726987712, 227754269184, 225776498880, 223793676800, 221805802944, 219812877312, 217814899904,
  215811870720, 213803789760, 211790657024, 209772472512, 207749236224, 205720948160, 203687608320, 201649216704, 199605773312, 197557278144,
  195503731200, 193445132480, 191381481984, 189312779712, 187239025664, 185160219840, 183076362240, 180987452864, 178893491712, 176794478784,
  174690414080, 172581297600, 170467129344, 168347909312, 166223637504, 164094313920, 161959938560, 159820511424, 157676032512, 155526501824,
  153371919360, 151212285120, 149047599104, 146877861312, 144703071744, 142523230400, 140338337280, 138148392384, 135953395712, 133753347264,
  131548247040, 129338095040, 127122891264, 124902635712, 122677328384, 120446969280, 118211558400, 115971095744, 113725581312, 111475015104,
  109219397120, 106958727360, 104693005824, 102422232512, 100146407424, 97865530560, 95579601920, 93288621504, 90992589312, 88691505344,
  86385369600, 84074182080, 81757942784, 79436651712, 77110308864, 74778914240, 72442467840, 70100969664, 67754419712, 65402817984,
  63046164480, 60684459200, 58317702144, 55945893312, 53569032704, 51187120320, 48800156160, 46408140224, 44011072512, 41608953024,
  39201781760, 36789558720, 34372283904, 31949957312, 29522578944, 27090148800, 24652666880, 22210133184, 19762547712, 17309910464,
  14852221440, 12389480640, 9921688064, 7448843712, 4970947584, 2487999680, 0]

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

private def sStar130 : List Nat :=
[0, 354934911, 709150317, 1062646218, 1415422614, 1767479505, 2118816891, 2469434772, 2819333148, 3168512019,
  3516971385, 3864711246, 4211731603, 4558032455, 4903613802, 5248475644, 5592617981, 5936040813, 6278744140, 6620727962,
  6961992279, 7302537091, 7642362398, 7981468201, 8319854499, 8657521292, 8994468580, 9330696363, 9666204641, 10000993414,
  10335062682, 10668412445, 11001042703, 11332953456, 11664144704, 11994616447, 12324368685, 12653401418, 12981714646, 13309308369,
  13636182587, 13962337300, 14287772508, 14612488211, 14936484409, 15259761102, 15582318290, 15904155973, 16225274151, 16545672824,
  16865351991, 17184311653, 17502551810, 17820072462, 18136873608, 18452955249, 18768317385, 19082960016, 19396883141, 19710086761,
  20022570876, 20334335485, 20645380589, 20955706187, 21265312280, 21574198868, 21882365950, 22189813527, 22496541598, 22802550164,
  23107839224, 23412408779, 23716258828, 24019389372, 24321800410, 24623491943, 24924463970, 25224716492, 25524249508, 25823063019,
  26121157024, 26418531524, 26715186518, 27011122007, 27306337990, 27600834468, 27894611441, 28187668908, 28480006870, 28771625326,
  29062524277, 29352703723, 29642163664, 29930904099, 30218925029, 30506226454, 30792808374, 31078670789, 31363813699, 31648237103,
  31931941002, 32214925397, 32497190287, 32778735672, 33059561552, 33339667927, 33619054797, 33897722163, 34175670024, 34452898380,
  34729407232, 35005196579, 35280266422, 35554616760, 35828247594, 36101158924, 36373350749, 36644823070, 36915575887, 37185609199,
  37454923007, 37723517311, 37991392111, 38258547407, 38524983199, 38790699486, 39055696269, 39319973548, 39583531323, 39846369594,
  40108488361, 40369887624, 40630567383, 40890527638, 41149768389, 41408289636, 41666091378, 41923173616, 42179536350, 42435179580,
  42690103306, 42944307527, 43197792244, 43450557456, 43702603164, 43953929367, 44204536066, 44454423260, 44703590949, 44952039134,
  45199767814, 45446776989, 45693066659, 45938636824, 46183487484, 46427618638, 46671030287, 46913722430, 47155695068, 47396948200,
  47637481826, 47877295946, 48116390561, 48354765669, 48592421271, 48829357367, 49065573957, 49301071040, 49535848617, 49769906687,
  50003245250, 50235864307, 50467763857, 50698943900, 50929404436, 51159145464, 51388166985, 51616468999, 51844051506, 52070914505,
  52297057997, 52522481982, 52747186459, 52971171429, 53194436891, 53416982846, 53638809293, 53859916232, 54080303664, 54299971588,
  54518920005, 54737148915, 54954658317, 55171448212, 55387518600, 55602869481, 55817500855, 56031412722, 56244605082, 56457077935,
  56668831282, 56879865123, 57090179457, 57299774285, 57508649608, 57716805425, 57924241737, 58130958543, 58336955844, 58542233641,
  58746791933, 58950630721, 59153750005, 59356149785, 59557830062, 59758790835, 59959032105, 60158553873, 60357356138, 60555438901,
  60752802162, 60949445921, 61145370179, 61340574936, 61535060192, 61728825947, 61921872202, 62114198956, 62305806210, 62496693964,
  62686862219, 62876310974, 63065040230, 63253049986, 63440340243, 63626911001, 63812762260, 63997894020, 64182306281, 64365999042,
  64548972304, 64731226067, 64912760331, 65093575096, 65273670361, 65453046126, 65631702392, 65809639158, 65986856424, 66163354189,
  66339132453, 66514191216, 66688530478, 66862150238, 67035050496, 67207231252, 67378692505, 67549434255, 67719456501, 67888759243,
  68057342481, 68225206214, 68392350441, 68558775162, 68724480377, 68889466084, 69053732284, 69217278976, 69380106159, 69542213833,
  69703601997, 69864270650, 70024219792, 70183449423, 70341959542, 70499750148, 70656821241, 70813172821, 70968804887, 71123717438,
  71277910474, 71431383994, 71584137998, 71736172486, 71887487457, 72038082911, 72187958848, 72337115267, 72485552168, 72633269551,
  72780267415, 72926545761, 73072104588, 73216943896, 73361063685, 73504463955, 73647144707, 73789105940, 73930347654, 74070869850,
  74210672528, 74349755688, 74488119331, 74625763457, 74762688067, 74898893161, 75034378739, 75169144803, 75303191353, 75436518390,
  75569125914, 75701013927, 75832182429, 75962631421, 76092360905, 76221370881, 76349661351, 76477232315, 76604083775, 76730215733,
  76855628189, 76980321145, 77104294603, 77227548563, 77350083028, 77471897998, 77592993476, 77713369463, 77833025960, 77951962969,
  78070180491, 78187678528, 78304457082, 78420516154, 78535855745, 78650475857, 78764376492, 78877557650, 78990019333, 79101761542,
  79212784279, 79323087544, 79432671338, 79541535662, 79649680517, 79757105903, 79863811821, 79969798270, 80075065251, 80179612764,
  80283440808, 80386549383, 80488938489, 80590608124, 80691558288, 80791788980, 80891300198, 80990091941, 81088164207, 81185516994,
  81282150301, 81378064126, 81473258466, 81567733319, 81661488683, 81754524555, 81846840933, 81938437813, 82029315193, 82119473070,
  82208911441, 82297630303, 82385629652, 82472909486, 82559469801, 82645310594, 82730431862, 82814833601, 82898515808, 82981478480,
  83063721614, 83145245206, 83226049253, 83306133752, 83385498700, 83464144094, 83542069931, 83619276209, 83695762924, 83771530074,
  83846577657, 83920905671, 83994514113, 84067402981, 84139572274, 84211021990, 84281752127, 84351762685, 84421053662, 84489625057,
  84557476870, 84624609101, 84691021749, 84756714815, 84821688299, 84885942202, 84949476525, 85012291268, 85074386434, 85135762023,
  85196418038, 85256354482, 85315571356, 85374068664, 85431846409, 85488904594, 85545243223, 85600862299, 85655761827, 85709941812,
  85763402258, 85816143170, 85868164554, 85919466415, 85970048759, 86019911591, 86069054919, 86117478748, 86165183086, 86212167939,
  86258433315, 86303979220, 86348805662, 86392912649, 86436300188, 86478968288, 86520916956, 86562146200, 86602656028, 86642446449,
  86681517470, 86719869099, 86757501345, 86794414215, 86830607718, 86866081861, 86900836651, 86934872096, 86968188204, 87000784981,
  87032662433, 87063820567, 87094259389, 87123978904, 87152979117, 87181260032, 87208821653, 87235663983, 87261787025, 87287190781,
  87311875251, 87335840435, 87359086332, 87381612940, 87403420256, 87424508275, 87444876992, 87464526399, 87483456488, 87501667249,
  87519158669, 87535930735, 87551983432, 87567316743, 87581930651, 87595825137, 87609000182, 87621455766, 87633191867, 87644208464,
  87654505536, 87664083060, 87672941013, 87681079374, 87688498119, 87695197227, 87701176675, 87706436441, 87710976504, 87714796843,
  87717897437, 87720278266, 87721939311, 87722880553, 87723101974, 87722603558, 87721385288, 87719447149, 87716789127, 87713411210,
  87709313385, 87704495642, 87698957971, 87692700364, 87685722814, 87678025315, 87669607863, 87660470455, 87650613089, 87640035765,
  87628738484, 87616721248, 87603984062, 87590526931, 87576349862, 87561452864, 87545835947, 87529499122, 87512442403, 87494665805,
  87476169343, 87456953036, 87437016902, 87416360962, 87394985238, 87372889753, 87350074532, 87326539600, 87302284985, 87277310714,
  87251616818, 87225203326, 87198070271, 87170217685, 87141645601, 87112354054, 87082343080, 87051612714, 87020162993, 86987993955,
  86955105638, 86921498080, 86887171321, 86852125400, 86816360356, 86779876229, 86742673060, 86704750888, 86666109753, 86626749694,
  86586670751, 86545872963, 86504356368, 86462121004, 86419166908, 86375494117, 86331102665, 86285992587, 86240163916, 86193616683,
  86146350918, 86098366649, 86049663903, 86000242705, 85950103077, 85899245039, 85847668609, 85795373802, 85742360630, 85688629102,
  85634179224, 85579010999, 85523124425, 85466519498, 85409196209, 85351154545, 85292394488, 85232916015, 85172719098, 85111803704,
  85050169795, 84987817325, 84924746244, 84860956494, 84796448010, 84731220720, 84665274544, 84598609393, 84531225171, 84463121771,
  84394299077, 84324756963, 84254495292, 84183513915, 84111812670, 84039391383, 83966249866, 83892387914, 83817805307, 83742501806,
  83666477192, 83589731262, 83512263832, 83434074733, 83355163813, 83275530935, 83195175983, 83114098852, 83032299451, 82949777704,
  82866533549, 82782566937, 82697877833, 82612466215, 82526332073, 82439475409, 82351896236, 82263594580, 82174570476, 82084823972,
  81994355124, 81903163998, 81811250670, 81718615226, 81625257759, 81531178371, 81436377172, 81340854279, 81244609817, 81147643918,
  81049956721, 80951548370, 80852419015, 80752568812, 80651997923, 80550706512, 80448694750, 80345962812, 80242510875, 80138339121,
  80033447739, 79927836932, 79821506903, 79714457856, 79606689997, 79498203532, 79388998667, 79279075609, 79168434562, 79057075736,
  78944999339, 78832205577, 78718694653, 78604466768, 78489522120, 78373860904, 78257483311, 78140389528, 78022579738, 77904054119,
  77784812845, 77664856084, 77544183998, 77422796743, 77300694470, 77177877324, 77054345444, 76930098961, 76805137998, 76679462668,
  76553073075, 76425969315, 76298151473, 76169619622, 76040373826, 75910414136, 75779740593, 75648353223, 75516252042, 75383437049,
  75249908233, 75115665569, 74980709013, 74845038508, 74708653980, 74571555336, 74433742469, 74295215250, 74155973535, 74016017157,
  73875345930, 73733959648, 73591858081, 73449040977, 73305508061, 73161259033, 73016293567, 72870611311, 72724211886, 72577094883,
  72429259864, 72280706362, 72131433876, 71981441873, 71830729783, 71679297000, 71527142879, 71374266735, 71220667842, 71066345429,
  70911298678, 70755526724, 70599028650, 70441803485, 70283850201, 70125167709, 69965754855, 69805610416, 69644733096, 69483121521,
  69320774232, 69157689677, 68993866205, 68829302056, 68663995347, 68497944062, 68331146031, 68163598910, 67995300145, 67826251858,
  67656456217, 67485915270, 67314630904, 67142605051, 66969839607, 66796337151, 66622098901, 66447126684, 66271422289, 66094987469,
  65917823937, 65739933372, 65561317413, 65381977663, 65201915642, 65021132877, 64839630859, 64657411041, 64474474837, 64290823624,
  64106458692, 63921381343, 63735592839, 63549094405, 63361887226, 63173972399, 62985351032, 62796024194, 62605992915, 62415258185,
  62223820955, 62031682135, 61838842596, 61645303114, 61451064480, 61256127441, 61060492705, 60864160938, 60667132764, 60469409440,
  60270992739, 60071883025, 59872080734, 59671586143, 59470399484, 59268521062, 59065951018, 58862689447, 58658737129, 58454094060,
  58248760188, 58042735413, 57836019587, 57628612512, 57420513940, 57211723705, 57002241456, 56792066789, 56581199249, 56369638463,
  56157383865, 55944434833, 55730790833, 55516451127, 55301415361, 55085682823, 54869252590, 54652123677, 54434295034, 54215765547,
  53996534195, 53776599728, 53555960827, 53334616101, 53112564087, 52889803419, 52666332480, 52442149576, 52217252930, 51991640948,
  51765311822, 51538263256, 51310493284, 51081999751, 50852780233, 50622832523, 50392153970, 50160742214, 49928594342, 49695707625,
  49462079136, 49227705808, 48992584477, 48756711815, 48520084325, 48282698391, 48044550242, 47805635950, 47565951432, 47325492390,
  47084254526, 46842233151, 46599423367, 46355820056, 46111417863, 45866211181, 45620194141, 45373360583, 45125704045, 44877217736,
  44627894598, 44377727074, 44126707191, 43874826521, 43622076135, 43368446552, 43113927684, 42858508763, 42602178290, 42344923849,
  42086732032, 41827588289, 41567476724, 41306379850, 41044278226, 40781150007, 40516970284, 40251709359, 39985972786, 39719768487,
  39453083083, 39185897589, 38918219948, 38650047278, 38381470275, 38112314638, 37842660654, 37572505310, 37301845554, 37030678290,
  36759000381, 36486808644, 36214099854, 35940864835, 35667106175, 35392820505, 35118004409, 34842654419, 34566767015, 34290332436,
  34013353254, 33735825787, 33457746311, 33179111016, 32899909581, 32620144565, 32339812004, 32058907842, 31777427972, 31495368217,
  31212724335, 30929492009, 30645659925, 30361230557, 30076199366, 29790561733, 29504312958, 29217448260, 28930050545, 28642188191,
  28353679860, 28064535164, 27774733824, 27484270339, 27193154497, 26901365210, 26608896685, 26315838038, 26022088077, 25727640621,
  25432489394, 25136627958, 24840049758, 24542748116, 24244733330, 23945981238, 23646484718, 23346236454, 23045247001, 22743490678,
  22440959696, 22137664763, 21833578941, 21528751423, 21223135349, 20916702465, 20609443765, 20301349971, 19992411587, 19682639723,
  19372003468, 19060492540, 18748096399, 18434804164, 18120627147, 17805531333, 17489504867, 17172535560, 16854645154, 16535804499,
  16215948212, 15895116841, 15573283914, 15250412316, 14926527906, 14601570524, 14275575594, 13948468721, 13620271105, 13290953955,
  12960496449, 12628882676, 12296088363, 11962088033, 11626862788, 11290388994, 10952642152, 10613598537, 10273225838, 9931520019,
  9588425749, 9243911199, 8897942810, 8550484849, 8201499122, 7850945848, 7498781472, 7144960569, 6789433800, 6432159719,
  6073066462, 5712092231, 5349169997, 4984226238, 4617180265, 4247943652, 3876417839, 3502497264, 3126050834, 2746937583,
  2364995409, 1980034726, 1591833013, 1200118610, 804559738, 404735932, 0]

private def eVec130 : List Nat :=
[0, 3921488, 7839466, 11753895, 15664739, 19571960, 23475521, 27375385, 31271515, 35163874,
  39052425, 42937131, 46817956, 50694863, 54567816, 58436777, 62301711, 66162580, 70019350, 73871983,
  77720444, 81564696, 85404704, 89240431, 93071841, 96898900, 100721571, 104539818, 108353607, 112162901,
  115967666, 119767865, 123563464, 127354428, 131140722, 134922310, 138699158, 142471230, 146238493, 150000911,
  153758451, 157511076, 161258754, 165001449, 168739128, 172471756, 176199299, 179921723, 183638994, 187351079,
  191057943, 194759554, 198455877, 202146878, 205832525, 209512785, 213187623, 216857007, 220520903, 224179279,
  227832102, 231479339, 235120957, 238756923, 242387205, 246011771, 249630589, 253243625, 256850847, 260452224,
  264047724, 267637314, 271220963, 274798639, 278370310, 281935944, 285495511, 289048979, 292596316, 296137492,
  299672474, 303201233, 306723737, 310239955, 313749857, 317253412, 320750589, 324241358, 327725688, 331203550,
  334674912, 338139745, 341598019, 345049705, 348494771, 351933188, 355364927, 358789959, 362208253, 365619781,
  369024512, 372422419, 375813472, 379197642, 382574899, 385945216, 389308564, 392664914, 396014238, 399356506,
  402691692, 406019766, 409340702, 412654470, 415961042, 419260392, 422552491, 425837312, 429114827, 432385009,
  435647830, 438903264, 442151283, 445391861, 448624970, 451850583, 455068675, 458279217, 461482185, 464677551,
  467865290, 471045374, 474217779, 477382477, 480539443, 483688652, 486830078, 489963694, 493089477, 496207399,
  499317437, 502419565, 505513757, 508599989, 511678237, 514748475, 517810678, 520864823, 523910884, 526948838,
  529978660, 533000327, 536013813, 539019096, 542016152, 545004956, 547985485, 550957716, 553921626, 556877191,
  559824387, 562763193, 565693585, 568615540, 571529036, 574434049, 577330558, 580218540, 583097972, 585968833,
  588831101, 591684753, 594529768, 597366123, 600193798, 603012771, 605823020, 608624524, 611417262, 614201212,
  616976355, 619742668, 622500131, 625248724, 627988426, 630719216, 633441074, 636153980, 638857915, 641552857,
  644238787, 646915685, 649583532, 652242308, 654891993, 657532569, 660164015, 662786314, 665399445, 668003391,
  670598132, 673183649, 675759925, 678326940, 680884677, 683433117, 685972242, 688502034, 691022475, 693533547,
  696035234, 698527516, 701010377, 703483800, 705947767, 708402262, 710847267, 713282765, 715708740, 718125174,
  720532053, 722929358, 725317074, 727695185, 730063675, 732422527, 734771726, 737111256, 739441101, 741761247,
  744071677, 746372376, 748663330, 750944522, 753215939, 755477565, 757729386, 759971387, 762203554, 764425871,
  766638326, 768840904, 771033591, 773216373, 775389236, 777552166, 779705150, 781848176, 783981228, 786104294,
  788217361, 790320416, 792413446, 794496439, 796569381, 798632261, 800685065, 802727781, 804760398, 806782903,
  808795285, 810797530, 812789629, 814771569, 816743338, 818704926, 820656321, 822597511, 824528487, 826449236,
  828359749, 830260014, 832150021, 834029759, 835899219, 837758389, 839607260, 841445823, 843274066, 845091980,
  846899556, 848696784, 850483655, 852260159, 854026287, 855782030, 857527379, 859262326, 860986862, 862700977,
  864404664, 866097914, 867780719, 869453071, 871114961, 872766383, 874407327, 876037787, 877657755, 879267223,
  880866184, 882454631, 884032556, 885599954, 887156816, 888703136, 890238908, 891764125, 893278780, 894782868,
  896276381, 897759315, 899231663, 900693419, 902144577, 903585132, 905015079, 906434412, 907843126, 909241215,
  910628675, 912005500, 913371686, 914727229, 916072123, 917406364, 918729948, 920042871, 921345128, 922636715,
  923917629, 925187866, 926447421, 927696293, 928934476, 930161968, 931378766, 932584866, 933780266, 934964962,
  936138952, 937302233, 938454803, 939596659, 940727799, 941848220, 942957922, 944056900, 945145155, 946222683,
  947289484, 948345556, 949390897, 950425506, 951449382, 952462523, 953464930, 954456601, 955437534, 956407730,
  957367189, 958315909, 959253890, 960181132, 961097635, 962003399, 962898425, 963782711, 964656260, 965519071,
  966371144, 967212481, 968043082, 968862949, 969672081, 970470481, 971258149, 972035088, 972801297, 973556780,
  974301537, 975035571, 975758883, 976471475, 977173349, 977864509, 978544955, 979214690, 979873718, 980522040,
  981159659, 981786579, 982402802, 983008332, 983603171, 984187323, 984760791, 985323579, 985875691, 986417130,
  986947900, 987468005, 987977449, 988476236, 988964372, 989441859, 989908702, 990364907, 990810478, 991245420,
  991669737, 992083434, 992486518, 992878992, 993260863, 993632136, 993992816, 994342910, 994682422, 995011359,
  995329727, 995637532, 995934779, 996221477, 996497629, 996763245, 997018329, 997262888, 997496931, 997720462,
  997933490, 998136021, 998328063, 998509623, 998680709, 998841328, 998991487, 999131195, 999260459, 999379287,
  999487687, 999585668, 999673237, 999750403, 999817175, 999873560, 999919568, 999955207, 999980486, 999995414,
  1000000000, 999994253, 999978182, 999951797, 999915107, 999868122, 999810850, 999743302, 999665488, 999577417,
  999479099, 999370545, 999251764, 999122767, 998983565, 998834166, 998674583, 998504826, 998324905, 998134830,
  997934614, 997724267, 997503800, 997273224, 997032550, 996781790, 996520956, 996250057, 995969107, 995678117,
  995377099, 995066064, 994745025, 994413994, 994072982, 993722002, 993361067, 992990189, 992609380, 992218654,
  991818022, 991407498, 990987095, 990556825, 990116702, 989666739, 989206950, 988737347, 988257945, 987768756,
  987269795, 986761076, 986242612, 985714417, 985176506, 984628892, 984071590, 983504614, 982927979, 982341699,
  981745789, 981140264, 980525138, 979900427, 979266145, 978622308, 977968930, 977306027, 976633615, 975951709,
  975260324, 974559477, 973849182, 973129456, 972400314, 971661773, 970913849, 970156558, 969389915, 968613938,
  967828644, 967034047, 966230165, 965417016, 964594614, 963762978, 962922124, 962072069, 961212830, 960344425,
  959466870, 958580184, 957684382, 956779484, 955865505, 954942465, 954010380, 953069269, 952119149, 951160038,
  950191954, 949214915, 948228940, 947234046, 946230251, 945217575, 944196034, 943165649, 942126437, 941078417,
  940021607, 938956027, 937881695, 936798629, 935706850, 934606374, 933497223, 932379414, 931252968, 930117902,
  928974236, 927821991, 926661184, 925491835, 924313964, 923127591, 921932734, 920729414, 919517649, 918297461,
  917068868, 915831891, 914586548, 913332861, 912070849, 910800532, 909521930, 908235063, 906939951, 905636615,
  904325074, 903005349, 901677460, 900341428, 898997272, 897645013, 896284672, 894916269, 893539825, 892155359,
  890762894, 889362448, 887954045, 886537704, 885113447, 883681295, 882241271, 880793395, 879337690, 877874177,
  876402879, 874923817, 873437015, 871942494, 870440278, 868930388, 867412848, 865887681, 864354909, 862814555,
  861266643, 859711196, 858148238, 856577791, 854999880, 853414527, 851821758, 850221594, 848614061, 846999182,
  845376981, 843747482, 842110709, 840466687, 838815439, 837156990, 835491365, 833818587, 832138681, 830451671,
  828757583, 827056440, 825348268, 823633090, 821910932, 820181819, 818445774, 816702823, 814952991, 813196303,
  811432782, 809662455, 807885346, 806101481, 804310883, 802513578, 800709591, 798898948, 797081672, 795257789,
  793427324, 791590302, 789746748, 787896687, 786040145, 784177145, 782307714, 780431876, 778549656, 776661079,
  774766171, 772864956, 770957459, 769043705, 767123720, 765197528, 763265153, 761326622, 759381959, 757431189,
  755474336, 753511425, 751542483, 749567532, 747586598, 745599706, 743606880, 741608145, 739603526, 737593047,
  735576734, 733554609, 731526699, 729493028, 727453620, 725408499, 723357690, 721301217, 719239105, 717171378,
  715098060, 713019175, 710934748, 708844803, 706749363, 704648453, 702542096, 700430317, 698313140, 696190588,
  694062686, 691929456, 689790923, 687647111, 685498042, 683343741, 681184230, 679019535, 676849677, 674674680,
  672494568, 670309363, 668119090, 665923770, 663723428, 661518085, 659307766, 657092493, 654872289, 652647191,
  650417238, 648182466, 645942914, 643698617, 641449612, 639195935, 636937623, 634674710, 632407233, 630135226,
  627858724, 625577763, 623292375, 621002596, 618708458, 616409996, 614107243, 611800231, 609488994, 607173564,
  604853974, 602530254, 600202438, 597870556, 595534640, 593194721, 590850829, 588502996, 586151251, 583795625,
  581436147, 579072847, 576705755, 574334900, 571960310, 569582015, 567200042, 564814420, 562425178, 560032343,
  557635942, 555236004, 552832555, 550425622, 548015233, 545601413, 543184189, 540763587, 538339634, 535912355,
  533481776, 531047921, 528610817, 526170488, 523726959, 521280255, 518830399, 516377417, 513921333, 511462170,
  508999951, 506534701, 504066443, 501595199, 499120994, 496643849, 494163787, 491680831, 489195003, 486706325,
  484214819, 481720506, 479223409, 476723548, 474220946, 471715623, 469207599, 466696896, 464183535, 461667536,
  459148918, 456627703, 454103910, 451577559, 449048670, 446517262, 443983355, 441446968, 438908119, 436366829,
  433823115, 431276996, 428728491, 426177619, 423624397, 421068843, 418510975, 415950812, 413388371, 410823668,
  408256723, 405687552, 403116172, 400542599, 397966852, 395388947, 392808900, 390226728, 387642446, 385056073,
  382467622, 379877111, 377284556, 374689971, 372093373, 369494777, 366894198, 364291653, 361687155, 359080720,
  356472362, 353862098, 351249940, 348635905, 346020005, 343402256, 340782672, 338161267, 335539862, 332918457,
  330297052, 327675647, 325054242, 322432837, 319811432, 317190027, 314568622, 311947217, 309325812, 306704407,
  304083002, 301461597, 298840192, 296218787, 293597382, 290975977, 288354572, 285733167, 283111762, 280490357,
  277868952, 275247547, 272626142, 270004737, 267383332, 264761927, 262140522, 259519117, 256897712, 254276307,
  251654902, 249033497, 246412092, 243790687, 241169282, 238547877, 235926472, 233305067, 230683662, 228062257,
  225440852, 222819447, 220198042, 217576637, 214955232, 212333827, 209712422, 207091017, 204469612, 201848207,
  199226802, 196605397, 193983992, 191362587, 188741182, 186119777, 183498372, 180876967, 178255562, 175634157,
  173012752, 170391347, 167769942, 165148537, 162527132, 159905727, 157284322, 154662917, 152041512, 149420107,
  146798702, 144177297, 141555892, 138934487, 136313082, 133691677, 131070272, 128448867, 125827462, 123206057,
  120584652, 117963247, 115341842, 112720437, 110099032, 107477627, 104856222, 102234817, 99613412, 96992007,
  94370602, 91749197, 89127792, 86506387, 83884982, 81263577, 78642172, 76020767, 73399362, 70777957,
  68156552, 65535147, 62913742, 60292337, 57670932, 55049526, 52428120, 49806714, 47185308, 44563902,
  41942496, 39321090, 36699684, 34078278, 31456872, 28835466, 26214060, 23592654, 20971248, 18349842,
  15728436, 13107030, 10485624, 7864218, 5242812, 2621406, 0]

private def u130 : List Nat :=
[0, 354934912, 709150318, 1062646219, 1415422615, 1767479506, 2118816892, 2469434773, 2819333149, 3168512020,
  3516971386, 3864711247, 4211731604, 4558032456, 4903613803, 5248475645, 5592617982, 5936040814, 6278744141, 6620727963,
  6961992280, 7302537092, 7642362399, 7981468202, 8319854500, 8657521293, 8994468581, 9330696364, 9666204642, 10000993415,
  10335062683, 10668412446, 11001042704, 11332953457, 11664144705, 11994616448, 12324368686, 12653401419, 12981714647, 13309308370,
  13636182588, 13962337301, 14287772509, 14612488212, 14936484411, 15259761104, 15582318292, 15904155975, 16225274153, 16545672826,
  16865351993, 17184311655, 17502551812, 17820072464, 18136873610, 18452955251, 18768317387, 19082960018, 19396883143, 19710086763,
  20022570878, 20334335487, 20645380591, 20955706189, 21265312282, 21574198870, 21882365952, 22189813529, 22496541600, 22802550166,
  23107839226, 23412408781, 23716258830, 24019389374, 24321800412, 24623491945, 24924463972, 25224716494, 25524249510, 25823063021,
  26121157026, 26418531526, 26715186520, 27011122009, 27306337992, 27600834470, 27894611443, 28187668910, 28480006872, 28771625328,
  29062524280, 29352703726, 29642163667, 29930904102, 30218925032, 30506226457, 30792808377, 31078670792, 31363813702, 31648237106,
  31931941005, 32214925400, 32497190290, 32778735675, 33059561555, 33339667930, 33619054800, 33897722166, 34175670027, 34452898383,
  34729407235, 35005196582, 35280266425, 35554616763, 35828247597, 36101158927, 36373350752, 36644823073, 36915575890, 37185609202,
  37454923010, 37723517314, 37991392114, 38258547410, 38524983202, 38790699489, 39055696272, 39319973551, 39583531326, 39846369597,
  40108488364, 40369887627, 40630567386, 40890527641, 41149768392, 41408289639, 41666091381, 41923173619, 42179536353, 42435179583,
  42690103309, 42944307531, 43197792248, 43450557460, 43702603168, 43953929371, 44204536070, 44454423264, 44703590953, 44952039138,
  45199767818, 45446776993, 45693066663, 45938636828, 46183487488, 46427618642, 46671030291, 46913722434, 47155695072, 47396948204,
  47637481830, 47877295950, 48116390565, 48354765673, 48592421275, 48829357371, 49065573961, 49301071044, 49535848621, 49769906691,
  50003245254, 50235864311, 50467763861, 50698943904, 50929404440, 51159145468, 51388166989, 51616469003, 51844051510, 52070914509,
  52297058001, 52522481986, 52747186463, 52971171433, 53194436895, 53416982850, 53638809297, 53859916236, 54080303668, 54299971592,
  54518920009, 54737148919, 54954658321, 55171448216, 55387518604, 55602869485, 55817500859, 56031412726, 56244605086, 56457077940,
  56668831287, 56879865128, 57090179462, 57299774290, 57508649613, 57716805430, 57924241742, 58130958548, 58336955849, 58542233646,
  58746791938, 58950630726, 59153750010, 59356149790, 59557830067, 59758790840, 59959032110, 60158553878, 60357356143, 60555438906,
  60752802167, 60949445926, 61145370184, 61340574941, 61535060197, 61728825952, 61921872207, 62114198961, 62305806215, 62496693969,
  62686862224, 62876310979, 63065040235, 63253049991, 63440340248, 63626911006, 63812762265, 63997894025, 64182306286, 64365999047,
  64548972309, 64731226072, 64912760336, 65093575101, 65273670366, 65453046131, 65631702397, 65809639163, 65986856429, 66163354194,
  66339132458, 66514191221, 66688530483, 66862150243, 67035050501, 67207231257, 67378692510, 67549434260, 67719456506, 67888759248,
  68057342486, 68225206219, 68392350446, 68558775167, 68724480382, 68889466089, 69053732289, 69217278981, 69380106164, 69542213838,
  69703602002, 69864270655, 70024219797, 70183449429, 70341959548, 70499750154, 70656821247, 70813172827, 70968804893, 71123717444,
  71277910480, 71431384000, 71584138004, 71736172492, 71887487463, 72038082917, 72187958854, 72337115273, 72485552174, 72633269557,
  72780267421, 72926545767, 73072104594, 73216943902, 73361063691, 73504463961, 73647144713, 73789105946, 73930347660, 74070869856,
  74210672534, 74349755694, 74488119337, 74625763463, 74762688073, 74898893167, 75034378745, 75169144809, 75303191359, 75436518396,
  75569125920, 75701013933, 75832182435, 75962631427, 76092360911, 76221370887, 76349661357, 76477232321, 76604083781, 76730215739,
  76855628195, 76980321151, 77104294609, 77227548569, 77350083034, 77471898004, 77592993482, 77713369469, 77833025966, 77951962975,
  78070180497, 78187678534, 78304457088, 78420516160, 78535855751, 78650475863, 78764376498, 78877557656, 78990019339, 79101761548,
  79212784285, 79323087550, 79432671344, 79541535668, 79649680523, 79757105909, 79863811827, 79969798276, 80075065257, 80179612770,
  80283440814, 80386549389, 80488938495, 80590608130, 80691558294, 80791788986, 80891300204, 80990091947, 81088164213, 81185517000,
  81282150307, 81378064132, 81473258472, 81567733325, 81661488689, 81754524561, 81846840939, 81938437819, 82029315199, 82119473076,
  82208911447, 82297630309, 82385629658, 82472909492, 82559469807, 82645310600, 82730431868, 82814833607, 82898515814, 82981478486,
  83063721620, 83145245212, 83226049259, 83306133758, 83385498706, 83464144100, 83542069937, 83619276215, 83695762930, 83771530080,
  83846577663, 83920905677, 83994514119, 84067402987, 84139572280, 84211021996, 84281752133, 84351762691, 84421053668, 84489625063,
  84557476876, 84624609107, 84691021755, 84756714821, 84821688305, 84885942208, 84949476531, 85012291274, 85074386440, 85135762029,
  85196418044, 85256354488, 85315571362, 85374068670, 85431846415, 85488904600, 85545243229, 85600862305, 85655761833, 85709941818,
  85763402264, 85816143176, 85868164560, 85919466421, 85970048765, 86019911597, 86069054925, 86117478754, 86165183092, 86212167945,
  86258433321, 86303979226, 86348805668, 86392912655, 86436300194, 86478968294, 86520916962, 86562146206, 86602656034, 86642446455,
  86681517476, 86719869105, 86757501351, 86794414221, 86830607724, 86866081867, 86900836657, 86934872102, 86968188210, 87000784987,
  87032662439, 87063820573, 87094259395, 87123978910, 87152979123, 87181260038, 87208821659, 87235663989, 87261787031, 87287190787,
  87311875257, 87335840441, 87359086338, 87381612946, 87403420262, 87424508281, 87444876998, 87464526405, 87483456494, 87501667255,
  87519158675, 87535930741, 87551983438, 87567316749, 87581930657, 87595825143, 87609000188, 87621455772, 87633191873, 87644208470,
  87654505542, 87664083066, 87672941019, 87681079380, 87688498125, 87695197233, 87701176681, 87706436447, 87710976510, 87714796849,
  87717897443, 87720278272, 87721939317, 87722880559, 87723101980, 87722603564, 87721385294, 87719447155, 87716789133, 87713411216,
  87709313391, 87704495648, 87698957977, 87692700370, 87685722820, 87678025321, 87669607869, 87660470461, 87650613095, 87640035771,
  87628738490, 87616721254, 87603984068, 87590526937, 87576349868, 87561452870, 87545835953, 87529499128, 87512442409, 87494665811,
  87476169349, 87456953042, 87437016908, 87416360968, 87394985244, 87372889759, 87350074538, 87326539606, 87302284991, 87277310720,
  87251616824, 87225203332, 87198070277, 87170217691, 87141645607, 87112354060, 87082343086, 87051612720, 87020162999, 86987993961,
  86955105644, 86921498086, 86887171327, 86852125406, 86816360362, 86779876235, 86742673066, 86704750894, 86666109759, 86626749700,
  86586670757, 86545872969, 86504356374, 86462121010, 86419166914, 86375494123, 86331102671, 86285992593, 86240163922, 86193616689,
  86146350924, 86098366655, 86049663909, 86000242711, 85950103083, 85899245045, 85847668615, 85795373808, 85742360636, 85688629108,
  85634179230, 85579011005, 85523124431, 85466519504, 85409196215, 85351154551, 85292394494, 85232916021, 85172719104, 85111803710,
  85050169801, 84987817331, 84924746250, 84860956500, 84796448016, 84731220726, 84665274550, 84598609399, 84531225177, 84463121777,
  84394299083, 84324756969, 84254495298, 84183513921, 84111812676, 84039391389, 83966249872, 83892387920, 83817805313, 83742501812,
  83666477198, 83589731268, 83512263838, 83434074739, 83355163819, 83275530941, 83195175989, 83114098858, 83032299457, 82949777710,
  82866533555, 82782566943, 82697877839, 82612466221, 82526332079, 82439475415, 82351896242, 82263594586, 82174570482, 82084823978,
  81994355130, 81903164004, 81811250676, 81718615232, 81625257765, 81531178377, 81436377178, 81340854285, 81244609823, 81147643924,
  81049956727, 80951548376, 80852419021, 80752568818, 80651997929, 80550706518, 80448694756, 80345962818, 80242510880, 80138339126,
  80033447744, 79927836937, 79821506908, 79714457861, 79606690002, 79498203537, 79388998672, 79279075614, 79168434567, 79057075741,
  78944999344, 78832205582, 78718694658, 78604466773, 78489522125, 78373860909, 78257483316, 78140389533, 78022579743, 77904054124,
  77784812850, 77664856089, 77544184003, 77422796748, 77300694475, 77177877329, 77054345449, 76930098966, 76805138003, 76679462673,
  76553073080, 76425969320, 76298151478, 76169619627, 76040373831, 75910414141, 75779740598, 75648353228, 75516252047, 75383437054,
  75249908238, 75115665574, 74980709018, 74845038513, 74708653985, 74571555341, 74433742474, 74295215255, 74155973540, 74016017162,
  73875345935, 73733959653, 73591858086, 73449040982, 73305508066, 73161259038, 73016293572, 72870611316, 72724211891, 72577094888,
  72429259869, 72280706367, 72131433881, 71981441878, 71830729788, 71679297005, 71527142884, 71374266740, 71220667847, 71066345434,
  70911298683, 70755526729, 70599028655, 70441803490, 70283850206, 70125167714, 69965754860, 69805610421, 69644733101, 69483121526,
  69320774237, 69157689682, 68993866210, 68829302060, 68663995351, 68497944066, 68331146035, 68163598914, 67995300149, 67826251862,
  67656456221, 67485915274, 67314630908, 67142605055, 66969839611, 66796337155, 66622098905, 66447126688, 66271422293, 66094987473,
  65917823941, 65739933376, 65561317417, 65381977667, 65201915646, 65021132881, 64839630863, 64657411045, 64474474841, 64290823628,
  64106458696, 63921381347, 63735592843, 63549094409, 63361887230, 63173972403, 62985351036, 62796024198, 62605992919, 62415258189,
  62223820959, 62031682139, 61838842600, 61645303118, 61451064484, 61256127445, 61060492709, 60864160942, 60667132768, 60469409444,
  60270992743, 60071883029, 59872080738, 59671586147, 59470399488, 59268521066, 59065951022, 58862689451, 58658737133, 58454094064,
  58248760192, 58042735417, 57836019591, 57628612516, 57420513944, 57211723709, 57002241460, 56792066793, 56581199253, 56369638467,
  56157383869, 55944434837, 55730790837, 55516451131, 55301415364, 55085682826, 54869252593, 54652123680, 54434295037, 54215765550,
  53996534198, 53776599731, 53555960830, 53334616104, 53112564090, 52889803422, 52666332483, 52442149579, 52217252933, 51991640951,
  51765311825, 51538263259, 51310493287, 51081999754, 50852780236, 50622832526, 50392153973, 50160742217, 49928594345, 49695707628,
  49462079139, 49227705811, 48992584480, 48756711818, 48520084328, 48282698394, 48044550245, 47805635953, 47565951435, 47325492393,
  47084254529, 46842233154, 46599423370, 46355820059, 46111417866, 45866211184, 45620194144, 45373360586, 45125704048, 44877217739,
  44627894601, 44377727077, 44126707194, 43874826524, 43622076138, 43368446555, 43113927687, 42858508766, 42602178293, 42344923852,
  42086732035, 41827588292, 41567476727, 41306379853, 41044278229, 40781150010, 40516970287, 40251709362, 39985972789, 39719768489,
  39453083085, 39185897591, 38918219950, 38650047280, 38381470277, 38112314640, 37842660656, 37572505312, 37301845556, 37030678292,
  36759000383, 36486808646, 36214099856, 35940864837, 35667106177, 35392820507, 35118004411, 34842654421, 34566767017, 34290332438,
  34013353256, 33735825789, 33457746313, 33179111018, 32899909583, 32620144567, 32339812006, 32058907844, 31777427974, 31495368219,
  31212724337, 30929492011, 30645659927, 30361230559, 30076199368, 29790561735, 29504312960, 29217448262, 28930050547, 28642188193,
  28353679862, 28064535166, 27774733826, 27484270341, 27193154499, 26901365212, 26608896687, 26315838040, 26022088079, 25727640623,
  25432489396, 25136627960, 24840049760, 24542748118, 24244733332, 23945981240, 23646484720, 23346236456, 23045247003, 22743490680,
  22440959698, 22137664765, 21833578943, 21528751424, 21223135350, 20916702466, 20609443766, 20301349972, 19992411588, 19682639724,
  19372003469, 19060492541, 18748096400, 18434804165, 18120627148, 17805531334, 17489504868, 17172535561, 16854645155, 16535804500,
  16215948213, 15895116842, 15573283915, 15250412317, 14926527907, 14601570525, 14275575595, 13948468722, 13620271106, 13290953956,
  12960496450, 12628882677, 12296088364, 11962088034, 11626862789, 11290388995, 10952642153, 10613598538, 10273225839, 9931520020,
  9588425750, 9243911200, 8897942811, 8550484850, 8201499123, 7850945849, 7498781473, 7144960570, 6789433801, 6432159720,
  6073066463, 5712092232, 5349169998, 4984226239, 4617180266, 4247943653, 3876417840, 3502497265, 3126050835, 2746937584,
  2364995410, 1980034727, 1591833014, 1200118611, 804559739, 404735933, 0]

private def c170_m0 : List Nat :=
[0, 303149616, 605692704, 907629187, 1208958989, 1509682033, 1809798244, 2109307546, 2408209864, 2706505122,
  3004193245, 3301274159, 3597747788, 3893614058, 4188872894, 4483524222, 4777567969, 5071004060, 5363832421, 5656052980,
  5947665662, 6238670395, 6529067106, 6818855722, 7108036171, 7396608380, 7684572277, 7971927790, 8258674847, 8544813377,
  8830343308, 9115264570, 9399577091, 9683280800, 9966375627, 10248861502, 10530738354, 10812006113, 11092664710, 11372714075,
  11652154138, 11930984831, 12209206084, 12486817829, 12763819997, 13040212520, 13315995329, 13591168357, 13865731536, 14139684799,
  14413028078, 14685761306, 14957884417, 15229397343, 15500300019, 15770592378, 16040274354, 16309345882, 16577806896, 16845657330,
  17112897120, 17379526201, 17645544508, 17910951977, 18175748544, 18439934144, 18703508714, 18966472191, 19228824512, 19490565613,
  19751695432, 20012213906, 20272120973, 20531416571, 20790100639, 21048173114, 21305633936, 21562483043, 21818720375, 22074345871,
  22329359471, 22583761115, 22837550743, 23090728295, 23343293712, 23595246936, 23846587907, 24097316567, 24347432858, 24596936721,
  24845828099, 25094106935, 25341773171, 25588826750, 25835267616, 26081095712, 26326310982, 26570913370, 26814902820, 27058279277,
  27301042686, 27543192992, 27784730140, 28025654076, 28265964746, 28505662096, 28744746073, 28983216623, 29221073694, 29458317232,
  29694947185, 29930963501, 30166366128, 30401155014, 30635330107, 30868891357, 31101838712, 31334172122, 31565891536, 31796996905,
  32027488178, 32257365306, 32486628239, 32715276928, 32943311324, 33170731379, 33397537044, 33623728271, 33849305011, 34074267218,
  34298614844, 34522347841, 34745466163, 34967969762, 35189858593, 35411132609, 35631791763, 35851836010, 36071265304, 36290079600,
  36508278852, 36725863016, 36942832046, 37159185898, 37374924527, 37590047888, 37804555938, 38018448632, 38231725927, 38444387779,
  38656434144, 38867864979, 39078680241, 39288879887, 39498463874, 39707432160, 39915784702, 40123521457, 40330642383, 40537147439,
  40743036582, 40948309771, 41152966964, 41357008120, 41560433197, 41763242155, 41965434952, 42167011549, 42367971904, 42568315977,
  42768043729, 42967155119, 43165650107, 43363528654, 43560790721, 43757436268, 43953465257, 44148877648, 44343673403, 44537852484,
  44731414853, 44924360472, 45116689303, 45308401309, 45499496452, 45689974696, 45879836004, 46069080339, 46257707665, 46445717946,
  46633111147, 46819887232, 47006046165, 47191587912, 47376512438, 47560819709, 47744509691, 47927582349, 48110037651, 48291875563,
  48473096052, 48653699085, 48833684630, 49013052655, 49191803129, 49369936020, 49547451297, 49724348929, 49900628885, 50076291136,
  50251335652, 50425762403, 50599571361, 50772762496, 50945335781, 51117291187, 51288628686, 51459348252, 51629449857, 51798933475,
  51967799079, 52136046644, 52303676144, 52470687554, 52637080849, 52802856005, 52968012998, 53132551804, 53296472400, 53459774764,
  53622458872, 53784524703, 53945972235, 54106801447, 54267012318, 54426604828, 54585578956, 54743934683, 54901671989, 55058790856,
  55215291265, 55371173197, 55526436635, 55681081562, 55835107961, 55988515815, 56141305108, 56293475825, 56445027949, 56595961466,
  56746276361, 56895972620, 57045050229, 57193509174, 57341349443, 57488571022, 57635173899, 57781158062, 57926523499, 58071270198,
  58215398149, 58358907341, 58501797763, 58644069405, 58785722257, 58926756310, 59067171555, 59206967983, 59346145585, 59484704353,
  59622644278, 59759965353, 59896667570, 60032750922, 60168215402, 60303061002, 60437287716, 60570895538, 60703884461, 60836254479,
  60968005586, 61099137776, 61229651043, 61359545381, 61488820785, 61617477249, 61745514768, 61872933336, 61999732948, 62125913599,
  62251475283, 62376417995, 62500741729, 62624446479, 62747532240, 62869999006, 62991846771, 63113075529, 63233685274, 63353675998,
  63473047695, 63591800358, 63709933980, 63827448552, 63944344067, 64060620515, 64176277888, 64291316175, 64405735367, 64519535453,
  64632716421, 64745278259, 64857220954, 64968544493, 65079248863, 65189334050, 65298800039, 65407646817, 65515874368, 65623482678,
  65730471732, 65836841515, 65942592012, 66047723208, 66152235088, 66256127638, 66359400843, 66462054688, 66564089160, 66665504245,
  66766299929, 66866476199, 66966033042, 67064970446, 67163288398, 67260986888, 67358065904, 67454525436, 67550365474, 67645586008,
  67740187030, 67834168532, 67927530507, 68020272947, 68112395847, 68203899201, 68294783005, 68385047255, 68474691948, 68563717082,
  68652122655, 68739908667, 68827075117, 68913622007, 68999549339, 69084857116, 69169545341, 69253614019, 69337063156, 69419892757,
  69502102831, 69583693385, 69664664429, 69745015972, 69824748026, 69903860603, 69982353716, 70060227378, 70137481604, 70214116411,
  70290131814, 70365527832, 70440304483, 70514461787, 70587999764, 70660918435, 70733217823, 70804897951, 70875958843, 70946400524,
  71016223020, 71085426358, 71154010566, 71221975672, 71289321705, 71356048695, 71422156674, 71487645673, 71552515725, 71616766864,
  71680399123, 71743412538, 71805807144, 71867582977, 71928740075, 71989278475, 72049198216, 72108499337, 72167181878, 72225245880,
  72282691383, 72339518429, 72395727060, 72451317319, 72506289249, 72560642893, 72614378295, 72667495500, 72719994552, 72771875496,
  72823138377, 72873783241, 72923810133, 72973219099, 73022010185, 73070183437, 73117738901, 73164676623, 73210996649, 73256699024,
  73301783795, 73346251006, 73390100703, 73433332931, 73475947735, 73517945159, 73559325247, 73600088042, 73640233587, 73679761924,
  73718673094, 73756967138, 73794644096, 73831704008, 73868146911, 73903972843, 73939181839, 73973773935, 74007749165, 74041107561,
  74073849154, 74105973974, 74137482049, 74168373406, 74198648070, 74228306064, 74257347410, 74285772126, 74313580231, 74340771739,
  74367346663, 74393305014, 74418646800, 74443372027, 74467480697, 74490972811, 74513848365, 74536107354, 74557749768, 74578775595,
  74599184818, 74618977418, 74638153371, 74656712650, 74674655222, 74691981052, 74708690098, 74724782315, 74740257652, 74755116053,
  74769357457, 74782981796, 74795988996, 74808378978, 74820151654, 74831306930, 74841844704, 74851764866, 74861067297, 74869751869,
  74877818462, 74885266967, 74892097285, 74898309329, 74903903022, 74908878294, 74913235085, 74916973341, 74920093018, 74922594079,
  74924476495, 74925740243, 74926385310, 74926411688, 74925819377, 74924608384, 74922778723, 74920330414, 74917263483, 74913577963,
  74909273893, 74904351317, 74898810286, 74892650857, 74885873092, 74878477059, 74870462832, 74861830490, 74852580116, 74842711799,
  74832225632, 74821121712, 74809400141, 74797061026, 74784104476, 74770530606, 74756339533, 74741531379, 74726106270, 74710064333,
  74693405701, 74676130509, 74658238896, 74639731003, 74620606974, 74600866954, 74580511096, 74559539550, 74537952471, 74515750013,
  74492932335, 74469499596, 74445451957, 74420789581, 74395512632, 74369621276, 74343115679, 74315996009, 74288262434, 74259915124,
  74230954249, 74201379979, 74171192484, 74140391936, 74108978505, 74076952363, 74044313680, 74011062626, 73977199370, 73942724082,
  73907636931, 73871938083, 73835627706, 73798705964, 73761173021, 73723029040, 73684274181, 73644908603, 73604932464, 73564345918,
  73523149121, 73481342232, 73438925407, 73395898800, 73352262560, 73308016833, 73263161762, 73217697486, 73171624140, 73124941858,
  73077650769, 73029750998, 72981242666, 72932125888, 72882400774, 72832067428, 72781125951, 72729576437, 72677418974, 72624653645,
  72571280526, 72517299688, 72462711194, 72407515102, 72351711463, 72295300322, 72238281717, 72180655679, 72122422231, 72063581387,
  72004133154, 71944077529, 71883414502, 71822144054, 71760266155, 71697780766, 71634687840, 71570987318, 71506679131, 71441763200,
  71376239435, 71310107736, 71243367989, 71176020070, 71108063842, 71039499154, 70970325845, 70900543737, 70830152641, 70759152352,
  70687542651, 70615323304, 70542494062, 70469054658, 70395004810, 70320344218, 70245072565, 70169189514, 70092694711, 70015587781,
  69937868329, 69859535940, 69780590176, 69701030577, 69620856659, 69540067914, 69458663807, 69376643777, 69294007235, 69210753563,
  69126882112, 69042392202, 68957283119, 68871554114, 68785204401, 68698233153, 68610639503, 68522422540, 68433581304, 68344114787,
  68254021925, 68163301597, 68071952619, 67979973737, 67887363621, 67794120857, 67700243936, 67605731240, 67510581019, 67414794742,
  67318373860, 67221320166, 67123635603, 67025321547, 66926379357, 66826810346, 66726615835, 66625797125, 66524355499, 66422292222,
  66319608514, 66216305601, 66112384692, 66007846976, 65902693624, 65796925762, 65690544469, 65583550860, 65475946085, 65367731166,
  65258907079, 65149474891, 65039435623, 64928790304, 64817540086, 64705685902, 64593228639, 64480169192, 64366508495, 64252247406,
  64137386762, 64021927380, 63905870060, 63789215581, 63671964732, 63554118284, 63435676956, 63316641449, 63197012473, 63076790719,
  62955976922, 62834571731, 62712575682, 62589989353, 62466813303, 62343048620, 62218695361, 62093754055, 61968225209, 61842109310,
  61715406824, 61588118196, 61460243849, 61331784184, 61202739547, 61073110296, 60942896768, 60812099278, 60680718117, 60548753556,
  60416205805, 60283075089, 60149361609, 60015065544, 59880187049, 59744726218, 59608683158, 59472057953, 59334850662, 59197061321,
  59058689940, 58919736503, 58780200971, 58640083237, 58499383210, 58358100772, 58216235779, 58073788059, 57930757415, 57787144138,
  57642948919, 57498171378, 57352811194, 57206867930, 57060341117, 56913230347, 56765535091, 56617254788, 56468389405, 56318938314,
  56168900855, 56018276333, 55867064021, 55715263156, 55562872942, 55409892647, 55256321402, 55102158300, 54947402397, 54792052817,
  54636108537, 54479568495, 54322431697, 54164696998, 54006363548, 53847430226, 53687895752, 53527758801, 53367018000, 53205671928,
  53043719239, 52881158412, 52717987875, 52554206002, 52389811114, 52224801607, 52059175688, 51892931502, 51726067136, 51558580814,
  51390470600, 51221734184, 51052369508, 50882374371, 50711746366, 50540483252, 50368582447, 50196041593, 50022857908, 49849028750,
  49674551325, 49499422731, 49323639989, 49147199997, 48970099518, 48792335225, 48613903670, 48434801282, 48255024370, 48074569075,
  47893431537, 47711607592, 47529092914, 47345883003, 47161973177, 46977358555, 46792034050, 46605994349, 46419233902, 46231746901,
  46043527327, 45854568774, 45664864509, 45474407442, 45283190092, 45091204546, 44898442415, 44704894779, 44510552147, 44315404308,
  44119440281, 43922648189, 43725015106, 43526526863, 43327167765, 43126920235, 42925764285, 42723675859, 42521199632, 42318333864,
  42115138394, 41911640468, 41707745664, 41503452180, 41298753927, 41093653331, 40888148532, 40682237649, 40475918783, 40269185625,
  40062040627, 39854481829, 39646507248, 39438114883, 39229298189, 39020050535, 38810378965, 38600290605, 38389764843, 38178794822,
  37967397088, 37755564750, 37543300346, 37330625567, 37117504637, 36903930412, 36689905384, 36475436980, 36260512995, 36045130999,
  35829288524, 35612983092, 35396212183, 35178978351, 34961279048, 34743106520, 34524458111, 34305336409, 34085738725, 33865672980,
  33645125791, 33424078172, 33202538061, 32980502575, 32758062406, 32535043251, 32311525394, 32087505819, 31862981470, 31637949250,
  31412406017, 31186348586, 30959773728, 30732672264, 30505046778, 30276893899, 30048210207, 29818992230, 29589236445, 29358933087,
  29128084724, 28896687671, 28664738199, 28432232496, 28199160235, 27965523972, 27731319739, 27496543475, 27261191068, 27025258338,
  26788741038, 26551634847, 26313928445, 26075624302, 25836717873, 25597204536, 25357079585, 25116338233, 24875063381, 24633323402,
  24390936951, 24147913636, 23904233171, 23659890050, 23414894054, 23169224089, 22922874355, 22675933962, 22428301711, 22179971414,
  21930936788, 21681191388, 21430728651, 21179541891, 20927641399, 20675003003, 20421619574, 20167483787, 19912606188, 19656961088,
  19400540687, 19143355683, 18885379129, 18626660208, 18367152049, 18106826387, 17845674204, 17583686211, 17320852900, 17057185368,
  16792652690, 16527244572, 16260950460, 15993759458, 15725682863, 15456686645, 15186758932, 14915887519, 14644094130, 14371349596,
  14097588516, 13822851418, 13547111809, 13270332552, 12992539484, 12713672420, 12433766760, 12152748082, 11870637560, 11587406374,
  11303033669, 11017503504, 10730791571, 10442872357, 10153726926, 9863331603, 9571661845, 9278693882, 8984395353, 8688762169,
  8391738942, 8093293782, 7793393065, 7492000985, 7189079270, 6884588055, 6578483692, 6270720653, 5961249486, 5650028619,
  5336986049, 5022059818, 4705182720, 4386281027, 4065273815, 3742072382, 3416577841, 3088684241, 2758260011, 2425163588,
  2089232102, 1750274945, 1408068163, 1062337948, 712748939, 358873508, 0]

private def c170_out : List Nat :=
[0, 297298128, 593996574, 890095315, 1185594327, 1480493586, 1774793070, 2068492755, 2361592618, 2654092636,
  2945992785, 3237293043, 3527993387, 3818093793, 4107594239, 4396494702, 4684795159, 4972495587, 5259595964, 5546096267,
  5831996473, 6117296560, 6401996505, 6686096286, 6969595880, 7252495265, 7534794419, 7816493319, 8097591944, 8378090271,
  8657988278, 8937285943, 9215983244, 9494080159, 9771576666, 10048472743, 10324768369, 10600463522, 10875558180, 11150052322,
  11423945926, 11697238971, 11969931435, 12242023297, 12513514536, 12784405130, 13054695059, 13324384301, 13593472835, 13861960640,
  14129847696, 14397133981, 14663819475, 14929904157, 15195388007, 15460271004, 15724553127, 15988234356, 16251314671, 16513794052,
  16775672478, 17036949929, 17297626386, 17557701828, 17817176235, 18076049588, 18334321867, 18591993052, 18849063124, 19105532064,
  19361399851, 19616666467, 19871331893, 20125396109, 20378859096, 20631720836, 20883981309, 21135640497, 21386698381, 21637154942,
  21887010162, 22136264023, 22384916506, 22632967593, 22880417266, 23127265507, 23373512298, 23619157622, 23864201460, 24108643795,
  24352484609, 24595723885, 24838361606, 25080397754, 25321832312, 25562665263, 25802896590, 26042526277, 26281554306, 26519980661,
  26757805326, 26995028284, 27231649518, 27467669013, 27703086752, 27937902719, 28172116899, 28405729275, 28638739832, 28871148554,
  29102955426, 29334160432, 29564763556, 29794764784, 30024164100, 30252961490, 30481156938, 30708750430, 30935741950, 31162131485,
  31387919019, 31613104538, 31837688027, 32061669473, 32285048860, 32507826175, 32730001404, 32951574532, 33172545546, 33392914432,
  33612681176, 33831845764, 34050408182, 34268368417, 34485726455, 34702482283, 34918635887, 35134187254, 35349136370, 35563483222,
  35777227797, 35990370081, 36202910061, 36414847724, 36626183057, 36836916046, 37047046678, 37256574940, 37465500818, 37673824300,
  37881545372, 38088664021, 38295180233, 38501093996, 38706405296, 38911114120, 39115220454, 39318724286, 39521625602, 39723924388,
  39925620632, 40126714320, 40327205439, 40527093975, 40726379916, 40925063247, 41123143956, 41320622029, 41517497453, 41713770215,
  41909440302, 42104507700, 42298972396, 42492834377, 42686093629, 42878750139, 43070803895, 43262254883, 43453103090, 43643348503,
  43832991109, 44022030895, 44210467848, 44398301956, 44585533205, 44772161583, 44958187077, 45143609675, 45328429364, 45512646132,
  45696259966, 45879270854, 46061678784, 46243483744, 46424685722, 46605284706, 46785280684, 46964673644, 47143463575, 47321650466,
  47499234305, 47676215081, 47852592783, 48028367399, 48203538920, 48378107334, 48552072631, 48725434801, 48898193833, 49070349717,
  49241902444, 49412852003, 49583198386, 49752941582, 49922081583, 50090618379, 50258551962, 50425882323, 50592609453, 50758733344,
  50924253988, 51089171377, 51253485503, 51417196359, 51580303937, 51742808230, 51904709231, 52066006934, 52226701332, 52386792418,
  52546280187, 52705164632, 52863445748, 53021123530, 53178197972, 53334669069, 53490536816, 53645801209, 53800462243, 53954519914,
  54107974218, 54260825152, 54413072712, 54564716894, 54715757696, 54866195114, 55016029146, 55165259790, 55313887043, 55461910903,
  55609331368, 55756148437, 55902362108, 56047972380, 56192979252, 56337382723, 56481182792, 56624379459, 56766972724, 56908962586,
  57050349045, 57191132101, 57331311755, 57470888007, 57609860858, 57748230308, 57885996358, 58023159009, 58159718262, 58295674119,
  58431026580, 58565775647, 58699921321, 58833463604, 58966402497, 59098738002, 59230470121, 59361598855, 59492124205, 59622046174,
  59751364762, 59880079972, 60008191805, 60135700262, 60262605345, 60388907055, 60514605393, 60639700360, 60764191957, 60888080185,
  61011365045, 61134046536, 61256124659, 61377599414, 61498470800, 61618738817, 61738403464, 61857464739, 61975922640, 62093777166,
  62211028314, 62327676081, 62443720463, 62559161457, 62673999058, 62788233260, 62901864058, 63014891446, 63127315416, 63239135960,
  63350353070, 63460966736, 63570976947, 63680383693, 63789186962, 63897386743, 64004983022, 64111975787, 64218365025, 64324150722,
  64429332865, 64533911439, 64637886431, 64741257825, 64844025608, 64946189765, 65047750282, 65148707144, 65249060337, 65348809846,
  65447955658, 65546497758, 65644436133, 65741770770, 65838501655, 65934628775, 66030152117, 66125071670, 66219387421, 66313099359,
  66406207474, 66498711754, 66590612190, 66681908772, 66772601491, 66862690339, 66952175308, 67041056390, 67129333579, 67217006869,
  67304076255, 67390541731, 67476403294, 67561660940, 67646314667, 67730364473, 67813810356, 67896652316, 67978890353, 68060524468,
  68141554663, 68221980940, 68301803302, 68381021753, 68459636298, 68537646943, 68615053694, 68691856558, 68768055543, 68843650658,
  68918641912, 68993029315, 69066812878, 69139992613, 69212568533, 69284540651, 69355908981, 69426673537, 69496834336, 69566391394,
  69635344727, 69703694354, 69771440293, 69838582563, 69905121184, 69971056177, 70036387562, 70101115362, 70165239599, 70228760297,
  70291677479, 70353991169, 70415701392, 70476808174, 70537311541, 70597211520, 70656508138, 70715201423, 70773291403, 70830778106,
  70887661562, 70943941800, 70999618851, 71054692744, 71109163510, 71163031180, 71216295785, 71268957357, 71321015927, 71372471527,
  71423324189, 71473573945, 71523220827, 71572264867, 71620706097, 71668544548, 71715780253, 71762413244, 71808443552, 71853871208,
  71898696243, 71942918689, 71986538575, 72029555931, 72071970787, 72113783172, 72154993115, 72195600643, 72235605783, 72275008561,
  72313809003, 72352007134, 72389602978, 72426596557, 72462987893, 72498777007, 72533963919, 72568548646, 72602531206, 72635911614,
  72668689884, 72700866029, 72732440059, 72763411984, 72793781812, 72823549547, 72852715194, 72881278754, 72909240226, 72936599607,
  72963356892, 72989512073, 73015065140, 73040016081, 73064364879, 73088111515, 73111255968, 73133798213, 73155738222, 73177075963,
  73197811400, 73217944495, 73237475204, 73256403480, 73274729272, 73292452524, 73309573175, 73326091159, 73342006406, 73357318840,
  73372028378, 73386134933, 73399638412, 73412538713, 73424835729, 73436529346, 73447619440, 73458105881, 73467988529, 73477267234,
  73485941856, 73494012263, 73501478336, 73508339966, 73514597053, 73520249506, 73525297241, 73529740183, 73533578263, 73536811422,
  73539439607, 73541462773, 73542880881, 73543693901, 73543901808, 73543504585, 73542502220, 73540894709, 73538682054, 73535864263,
  73532441349, 73528413331, 73523780235, 73518542091, 73512698936, 73506250812, 73499197766, 73491539851, 73483277124, 73474409647,
  73464937486, 73454860712, 73444179400, 73432893629, 73421003481, 73408509043, 73395410405, 73381707661, 73367400909, 73352490249,
  73336975784, 73320857623, 73304135875, 73286810653, 73268882073, 73250350251, 73231215311, 73211477375, 73191136568, 73170193016,
  73148646848, 73126498194, 73103747186, 73080393957, 73056438642, 73031881377, 73006722299, 72980961545, 72954599255, 72927635567,
  72900070622, 72871904560, 72843137521, 72813769647, 72783801077, 72753231953, 72722062414, 72690292600, 72657922651, 72624952704,
  72591382898, 72557213369, 72522444253, 72487075685, 72451107797, 72414540721, 72377374587, 72339609522, 72301245653, 72262283103,
  72222721997, 72182562463, 72141804626, 72100448608, 72058494527, 72015942498, 71972792632, 71929045037, 71884699817, 71839757074,
  71794216906, 71748079406, 71701344664, 71654012763, 71606083781, 71557557792, 71508434864, 71458715060, 71408398436, 71357485043,
  71305974927, 71253868126, 71201164672, 71147864591, 71093967902, 71039474618, 70984384746, 70928698285, 70872415227, 70815535554,
  70758059240, 70699986252, 70641316548, 70582050076, 70522186776, 70461726577, 70400669399, 70339015152, 70276763736, 70213915039,
  70150468940, 70086425307, 70021783996, 69956544850, 69890707700, 69824272364, 69757238649, 69689606346, 69621375234, 69552545077,
  69483115624, 69413086610, 69342457754, 69271228758, 69199399308, 69126969073, 69053937704, 68980304834, 68906070076, 68831233025,
  68755793254, 68679750317, 68603103745, 68525853047, 68447997707, 68369537186, 68290470918, 68210798311, 68130518745, 68049631571,
  67968136109, 67886031648, 67803317444, 67719992716, 67636056647, 67551508380, 67466347017, 67380571616, 67294181187, 67207174691,
  67119551033, 67031309062, 66942447563, 66852965251, 66762860767, 66672132666, 66580779408, 66488799346, 66396190699, 66302954884,
  66209093299, 66114607685, 66019499934, 65923771370, 65827423301, 65730456990, 65632873706, 65534674701, 65435861209, 65336434444,
  65236395577, 65135745785, 65034486228, 64932618048, 64830142366, 64727060261, 64623372764, 64519080943, 64414185901, 64308688614,
  64202590010, 64095891112, 63988592893, 63880696338, 63772202552, 63663112424, 63553426795, 63443146517, 63332272479, 63220805494,
  63108746356, 62996095839, 62882854699, 62769023672, 62654603505, 62539594926, 62423998611, 62307815219, 62191045420, 62073689862,
  61955749238, 61837224158, 61718115116, 61598422650, 61478147278, 61357290048, 61235850977, 61113830554, 60991229248, 60868047507,
  60744285757, 60619944404, 60495023833, 60369524407, 60243446433, 60116790233, 59989556105, 59861744327, 59733355153, 59604388817,
  59474845492, 59344725367, 59214028607, 59082755355, 58950905729, 58818479788, 58685477604, 58551899225, 58417744676, 58283013957,
  58147707044, 58011823887, 57875364412, 57738328479, 57600715962, 57462526710, 57323760546, 57184417265, 57044496637, 56903998919,
  56762924770, 56621273778, 56479045590, 56336239736, 56192855715, 56048893088, 55904351295, 55759229743, 55613528368, 55467246512,
  55320383482, 55172938555, 55024910972, 54876299941, 54727104635, 54577324292, 54426958014, 54276004864, 54124463869, 53972334123,
  53819614575, 53666304134, 53512401778, 53357906332, 53202816919, 53047132389, 52890851435, 52733972703, 52576494793, 52418416257,
  52259735721, 52100451637, 51940562405, 51780066374, 51618961837, 51457247165, 51294920536, 51131980071, 50968423830, 50804250012,
  50639456654, 50474041421, 50308002230, 50141336854, 49974042861, 49806117985, 49637559620, 49468365382, 49298532465, 49128058203,
  48956939777, 48785174261, 48612758653, 48439689825, 48265964518, 48091579381, 47916530943, 47740815609, 47564429665, 47387369229,
  47209630418, 47031209046, 46852100763, 46672301048, 46491805196, 46310608303, 46128705261, 45946090735, 45762759153, 45578704685,
  45393921291, 45208402543, 45022141686, 44835131610, 44647364813, 44458833360, 44269528842, 44079442318, 43888564276, 43696884486,
  43504391945, 43311074757, 43116919975, 42921913411, 42726039349, 42529280193, 42331615935, 42133022499, 41934041262, 41734670484,
  41534970004, 41334967068, 41134567255, 40933768761, 40732565499, 40530959893, 40328950084, 40126534191, 39923710315, 39720472148,
  39516822141, 39312758333, 39108278743, 38903381369, 38698059665, 38492307002, 38286130422, 38079537052, 37872506281, 37665031250,
  37457128506, 37248791158, 37040021745, 36830841956, 36621216016, 36411136781, 36200606743, 35989633329, 35778204334, 35566317328,
  35353969843, 35141159401, 34927883482, 34714144641, 34499940328, 34285262790, 34070109371, 33854482659, 33638379965, 33421809210,
  33204757011, 32987204382, 32769159261, 32550618765, 32331673587, 32112149423, 31892126556, 31671601971, 31450572613, 31229035383,
  31006987140, 30784424699, 30561344831, 30337738357, 30113607862, 29888949974, 29663761272, 29438038285, 29211777491, 28984969123,
  28757615751, 28529713689, 28301259208, 28072248495, 27842671225, 27612529953, 27381820710, 27150539436, 26918682019, 26686244280,
  26453221970, 26219610769, 25985399358, 25750590205, 25515178767, 25279160420, 25042530459, 24805284097, 24567504235, 24329259246,
  24090367785, 23850839460, 23610653985, 23369805854, 23128304849, 22886129874, 22643275130, 22399829727, 22155692466, 21910857159,
  21665317523, 21419067113, 21172099366, 20924407597, 20676002095, 20426858690, 20176970251, 19926329454, 19674946845, 19422796735,
  19169871324, 18916181311, 18661699747, 18406475816, 18150462648, 17893631976, 17635974783, 17377481780, 17118143459, 16857970917,
  16596933230, 16335020103, 16072220981, 15808524970, 15543943365, 15278442138, 15012009416, 14744632993, 14476334594, 14207085050,
  13936818960, 13665576852, 13393332233, 13120047966, 12845749888, 12570377815, 12293967146, 12016443459, 11737827928, 11458091732,
  11177214018, 10895178843, 10611961900, 10327537676, 10041887235, 9754986902, 9466812135, 9177339162, 8886535623, 8594397429,
  8300869193, 8005919024, 7709513298, 7411616209, 7112189484, 6811193259, 6508583886, 6204315837, 5898339661, 5590613785,
  5281066205, 4969634965, 4656252857, 4340846155, 4023333933, 3703627490, 3381627939, 3057229330, 2730300090, 2400698657,
  2068262161, 1732799994, 1394088203, 1051852978, 705758959, 355378518, 0]

private def c171_out : List Nat :=
[0, 295322773, 590049334, 884179667, 1177713757, 1470651588, 1762993144, 2054738410, 2345887369, 2636440006,
  2926396306, 3215756253, 3504519831, 3792687024, 4080257817, 4367232195, 4653610141, 4939391641, 5224576679, 5509165239,
  5793157306, 6076552865, 6359351900, 6641554396, 6923160338, 7204169711, 7484582499, 7764398687, 8043618260, 8322241202,
  8600267499, 8877697135, 9154530095, 9430766365, 9706405929, 9981448772, 10255894879, 10529744236, 10802996827, 11075652638,
  11347711654, 11619173860, 11890039242, 12160307784, 12429979472, 12699054292, 12967532229, 13235413268, 13502697395, 13769384595,
  14035474854, 14300968158, 14565864492, 14830163842, 15093866194, 15356971533, 15619479846, 15881391118, 16142705335, 16403422484,
  16663542550, 16923065520, 17181991379, 17440320114, 17698051711, 17955186157, 18211723437, 18467663539, 18723006448, 18977752152,
  19231900637, 19485451889, 19738405895, 19990762642, 20242522117, 20493684307, 20744249199, 20994216780, 21243587036, 21492359956,
  21740535526, 21988113733, 22235094565, 22481478010, 22727264054, 22972452686, 23217043893, 23461037662, 23704433982, 23947232840,
  24189434224, 24431038122, 24672044522, 24912453413, 25152264782, 25391478618, 25630094909, 25868113643, 26105534809, 26342358395,
  26578584390, 26814212782, 27049243561, 27283676715, 27517512233, 27750750104, 27983390316, 28215432859, 28446877722, 28677724894,
  28907974365, 29137626124, 29366680160, 29595136462, 29822995020, 30050255824, 30276918863, 30502984127, 30728451605, 30953321287,
  31177593163, 31401267223, 31624343457, 31846821855, 32068702406, 32289985101, 32510669930, 32730756883, 32950245949, 33169137119,
  33387430384, 33605125733, 33822223156, 34038722644, 34254624187, 34469927775, 34684633398, 34898741046, 35112250710, 35325162380,
  35537476045, 35749191696, 35960309323, 36170828916, 36380750465, 36590073960, 36798799391, 37006926748, 37214456020, 37421387198,
  37627720271, 37833455229, 38038592062, 38243130760, 38447071312, 38650413707, 38853157936, 39055303988, 39256851852, 39457801518,
  39658152975, 39857906213, 40057061221, 40255617989, 40453576506, 40650936761, 40847698744, 41043862444, 41239427850, 41434394952,
  41628763739, 41822534200, 42015706324, 42208280101, 42400255520, 42591632570, 42782411241, 42972591522, 43162173403, 43351156873,
  43539541921, 43727328537, 43914516710, 44101106430, 44287097687, 44472490470, 44657284769, 44841480573, 45025077873, 45208076658,
  45390476918, 45572278644, 45753481825, 45934086452, 46114092515, 46293500004, 46472308910, 46650519223, 46828130934, 47005144034,
  47181558514, 47357374365, 47532591578, 47707210144, 47881230054, 48054651300, 48227473874, 48399697767, 48571322971, 48742349478,
  48912777281, 49082606372, 49251836743, 49420468387, 49588501296, 49755935464, 49922770884, 50089007549, 50254645452, 50419684587,
  50584124948, 50747966529, 50911209324, 51073853327, 51235898533, 51397344936, 51558192531, 51718441313, 51878091278, 52037142421,
  52195594737, 52353448222, 52510702873, 52667358685, 52823415655, 52978873779, 53133733054, 53287993477, 53441655045, 53594717755,
  53747181605, 53899046592, 54050312714, 54200979970, 54351048357, 54500517874, 54649388519, 54797660292, 54945333191, 55092407215,
  55238882363, 55384758635, 55530036030, 55674714548, 55818794188, 55962274951, 56105156837, 56247439846, 56389123978, 56530209234,
  56670695614, 56810583120, 56949871751, 57088561509, 57226652395, 57364144410, 57501037555, 57637331831, 57773027239, 57908123781,
  58042621458, 58176520271, 58309820221, 58442521310, 58574623539, 58706126909, 58837031421, 58967337077, 59097043878, 59226151825,
  59354660918, 59482571159, 59609882548, 59736595085, 59862708771, 59988223606, 60113139590, 60237456723, 60361175004, 60484294432,
  60606815007, 60728736727, 60850059590, 60970783594, 61090908737, 61210435016, 61329362428, 61447690969, 61565420634, 61682551419,
  61799083318, 61915016326, 62030350435, 62145085639, 62259221929, 62372759297, 62485697733, 62598037226, 62709777765, 62820919339,
  62931461935, 63041405540, 63150750140, 63259495722, 63367642272, 63475189775, 63582138216, 63688487580, 63794237852, 63899389017,
  64003941059, 64107893962, 64211247711, 64314002291, 64416157685, 64517713879, 64618670857, 64719028604, 64818787104, 64917946343,
  65016506307, 65114466981, 65211828351, 65308590404, 65404753126, 65500316505, 65595280528, 65689645183, 65783410458, 65876576342,
  65969142825, 66061109897, 66152477548, 66243245769, 66333414552, 66422983889, 66511953773, 66600324197, 66688095156, 66775266644,
  66861838656, 66947811189, 67033184239, 67117957804, 67202131882, 67285706472, 67368681574, 67451057188, 67532833315, 67614009957,
  67694587116, 67774564796, 67853943001, 67932721736, 68010901006, 68088480817, 68165461177, 68241842094, 68317623576, 68392805632,
  68467388273, 68541371509, 68614755352, 68687539815, 68759724910, 68831310651, 68902297052, 68972684129, 69042471898, 69111660375,
  69180249577, 69248239522, 69315630229, 69382421717, 69448614005, 69514207114, 69579201065, 69643595879, 69707391579, 69770588187,
  69833185727, 69895184222, 69956583696, 70017384175, 70077585684, 70137188248, 70196191894, 70254596649, 70312402539, 70369609592,
  70426217835, 70482227297, 70537638005, 70592449989, 70646663276, 70700277896, 70753293878, 70805711251, 70857530044, 70908750286,
  70959372006, 71009395234, 71058819998, 71107646328, 71155874252, 71203503799, 71250534997, 71296967874, 71342802458, 71388038776,
  71432676855, 71476716721, 71520158401, 71563001919, 71605247300, 71646894568, 71687943746, 71728394857, 71768247922, 71807502961,
  71846159995, 71884219041, 71921680118, 71958543241, 71994808425, 72030475684, 72065545031, 72100016476, 72133890028, 72167165695,
  72199843483, 72231923396, 72263405436, 72294289604, 72324575897, 72354264312, 72383354843, 72411847481, 72439742216, 72467039033,
  72493737917, 72519838849, 72545341806, 72570246764, 72594553695, 72618262568, 72641373347, 72663885995, 72685800469, 72707116723,
  72727834707, 72747954367, 72767475643, 72786398473, 72804722788, 72822448514, 72839575573, 72856103881, 72872033347, 72887363875,
  72902095362, 72916227698, 72929760766, 72942694441, 72955028591, 72966763074, 72977897738, 72988432441, 72998367050, 73007701440,
  73016435498, 73024569121, 73032102215, 73039034694, 73045366480, 73051097501, 73056227695, 73060757005, 73064685383, 73068012788,
  73070739185, 73072864546, 73074388850, 73075312082, 73075634233, 73075355301, 73074475290, 73072994209, 73070912074, 73068228905,
  73064944729, 73061059576, 73056573484, 73051486496, 73045798660, 73039510028, 73032620657, 73025130608, 73017039947, 73008348744,
  72999057073, 72989165012, 72978672642, 72967580048, 72955887319, 72943594548, 72930701829, 72917209261, 72903116946, 72888424988,
  72873133495, 72857242577, 72840752346, 72823662917, 72805974410, 72787686943, 72768800638, 72749315618, 72729232007, 72708549932,
  72687269521, 72665390903, 72642914209, 72619839571, 72596167121, 72571896992, 72547029318, 72521564234, 72495501876, 72468842378,
  72441585877, 72413732507, 72385282405, 72356235705, 72326592543, 72296353052, 72265517367, 72234085620, 72202057944, 72169434469,
  72136215326, 72102400643, 72067990548, 72032985165, 71997384619, 71961189031, 71924398522, 71887013209, 71849033210, 71810458648,
  71771289640, 71731526302, 71691168746, 71650217081, 71608671412, 71566531839, 71523798460, 71480471371, 71436550664, 71392036425,
  71346928737, 71301227676, 71254933315, 71208045720, 71160564953, 71112491070, 71063824122, 71014564152, 70964711200, 70914265297,
  70863226469, 70811594736, 70759370110, 70706552598, 70653142200, 70599138909, 70544542710, 70489353580, 70433571486, 70377196389,
  70320228241, 70262666984, 70204512552, 70145764867, 70086423845, 70026489389, 69965961393, 69904839741, 69843124305, 69780814948,
  69717911519, 69654413857, 69590321788, 69525635125, 69460353669, 69394477207, 69328005513, 69260938346, 69193275450, 69125016556,
  69056161378, 68986709615, 68916660948, 68846015043, 68774771546, 68702930087, 68630490276, 68557451704, 68483813942, 68409576540,
  68334739026, 68259300907, 68183261666, 68106620760, 68029377623, 67951531660, 67873082250, 67794028744, 67714370460, 67634106688,
  67553236682, 67471759663, 67389674813, 67306981278, 67223678160, 67139764519, 67055239367, 66970101668, 66884350332, 66797984210,
  66711002092, 66623402699, 66535184678, 66446346590, 66356886905, 66266803983, 66176096055, 66084764519, 65992810753, 65900236118,
  65807042317, 65713231202, 65618804062, 65523762168, 65428106747, 65331839035, 65234960249, 65137471588, 65039374232, 64940669318,
  64841357991, 64741441377, 64640920584, 64539796703, 64438070779, 64335743812, 64232816838, 64129290928, 64025167027, 63920446034,
  63815128940, 63709216689, 63602710235, 63495610653, 63387918802, 63279635495, 63170761555, 63061297843, 62951245143, 62840604221,
  62729375825, 62617560683, 62505159503, 62392173006, 62278601893, 62164446815, 62049708404, 61934387304, 61818484138, 61701999574,
  61584934196, 61467288473, 61349062920, 61230258031, 61110874827, 60990913304, 60870373927, 60749257142, 60627563374, 60505293027,
  60382446484, 60259024108, 60135026240, 60010453166, 59885305186, 59759582577, 59633285596, 59506414477, 59378969433, 59250950617,
  59122358198, 58993192322, 58863453111, 58733140666, 58602255025, 58470796243, 58338764349, 58206159350, 58072981229, 57939229943,
  57804905425, 57670007584, 57534536263, 57398491319, 57261872585, 57124679868, 56986912947, 56848571576, 56709655994, 56570166839,
  56430103684, 56289466162, 56148253789, 56006466052, 55864102497, 55721162550, 55577645607, 55433551587, 55288879820, 55143629602,
  54997800197, 54851390835, 54704400713, 54556828993, 54408674903, 54259937533, 54110615937, 53960709131, 53810216200, 53659136084,
  53507467682, 53355209963, 53202361744, 53048922138, 52894889987, 52740263976, 52585042744, 52429224884, 52272808942, 52115793537,
  51958177115, 51799958072, 51641134750, 51481705438, 51321668501, 51161022114, 50999764395, 50837893399, 50675407321, 50512304196,
  50348581688, 50184237711, 50019270037, 49853676233, 49687454032, 49520600829, 49353114239, 49184991458, 49016229822, 48846826512,
  48676778606, 48506083104, 48334736883, 48162736688, 47990079172, 47816760870, 47642778194, 47468127436, 47292804723, 47116806179,
  46940127628, 46762764731, 46584712977, 46405967674, 46226523933, 46046376659, 45865520533, 45683950001, 45501659251, 45318642263,
  45134892631, 44950403623, 44765168155, 44579178753, 44392427512, 44204906056, 44016605479, 43827516308, 43637628355, 43446930665,
  43255411394, 43063057652, 42869855316, 42675788743, 42480840421, 42284990440, 42088214845, 41891053180, 41693503714, 41495564707,
  41297295998, 41098724833, 40899756791, 40700390069, 40500618578, 40300444743, 40099866705, 39898882584, 39697490479, 39495684083,
  39293465847, 39090833810, 38887785991, 38684320388, 38480430455, 38276109563, 38071364754, 37866203155, 37660604155, 37454560895,
  37248089922, 37041184345, 36833846703, 36626098685, 36417904516, 36209257052, 36000158785, 35790617142, 35580619918, 35370164683,
  35159248969, 34947870298, 34736026150, 34523719080, 34310946538, 34097700771, 33883979123, 33669784182, 33455113260, 33239974276,
  33024353849, 32808232991, 32591619642, 32374510917, 32156997510, 31938905117, 31720314021, 31501221207, 31281623620, 31061518161,
  30840901689, 30619771019, 30398122922, 30175948219, 29953249495, 29730023378, 29506266447, 29281975232, 29057146209, 28831769612,
  28605848011, 28379377720, 28152355010, 27924776068, 27696630569, 27467921068, 27238643596, 27008794094, 26778368449, 26547362481,
  26315771942, 26083592512, 25850812872, 25617435490, 25383455823, 25148869247, 24913671057, 24677856466, 24441508375, 24204695157,
  23967235468, 23729138914, 23490385210, 23250968851, 23010899617, 22770156413, 22528733440, 22286719808, 22044014318, 21800610782,
  21556502917, 21311684278, 21066148302, 20819888304, 20572914573, 20325202939, 20076746272, 19827537246, 19577586408, 19326868069,
  19075374429, 18823116187, 18570066395, 18316274235, 18061692838, 17806293937, 17550068516, 17293007285, 17035100735, 16776359964,
  16516754048, 16256272692, 15994905341, 15732641101, 15469491268, 15205421812, 14940420861, 14674476209, 14407609581, 14139791809,
  13870957490, 13601147153, 13330334305, 13058481809, 12785615502, 12511675200, 12236696302, 11960604386, 11683420626, 11405116201,
  11125670258, 10845066854, 10563281683, 10280289230, 9996070560, 9710601998, 9423859002, 9135817800, 8846446032, 8555739609,
  8263643144, 7970124746, 7675150791, 7378685473, 7080690520, 6781126066, 6479948464, 6177112186, 5872567781, 5566273676,
  5258157867, 4948158398, 4636208061, 4322233130, 4006152679, 3687878007, 3367310227, 3044343389, 2718845920, 2390676258,
  2059671534, 1725641138, 1388361118, 1047557664, 702895416, 353946746, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 986 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 856 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118393620 119311400 1000000 tailC_130_1024 856 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 794712359704 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    794712359704 * 917780 ^ 300 ≤ 6 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 6 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 986, (runPrimalTours 986 130 1024 300 (gsInitList180 986)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 986) (b := 130) (epsP := 1024) (s_sub_b := 856) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118393620) (bp := 119311400) (p := 917780) (q := 1000000)
    (D := 1000000000) (A := 794712359704) (B := 6) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 986 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 816) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 986 170 44000 8 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 816) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 986 170 44000 22 u130 = c170_out := by
  have ha0 : runPrimalTours 986 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 986 170 44000 22 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 986 170 44000 t u130) (show (22 : Nat) = 14 + 8 from rfl)).trans
      ((runPrimalTours_add 986 170 44000 14 8 u130).trans
        ((congrArg (runPrimalTours 986 170 44000 8) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 986 171 44000 5 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 815) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 986 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 986 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 293764123 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 986 W14_D_FIN W14_EPS_172 (runCone 986 w14OuterCone c171_out) = 293764123 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 293764123 D24 (63413921 * 63413921) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 986 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 986 986 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 986 986 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 986, (gsSchedUQ24_180 986 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 986 w14OuterStages = (runPrimalTours 986 171 W14_EPS_172 5 (runPrimalTours 986 170 W14_EPS_172 22 (runPrimalTours 986 130 W14_EPS_PRE 300 (gsInitList180 986)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 986 w14OuterStages = (runPrimalTours 986 171 44000 5 (runPrimalTours 986 170 44000 22 (runPrimalTours 986 130 1024 300 (gsInitList180 986)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 986, (runPrimalTours 986 170 44000 22 (runPrimalTours 986 130 1024 300 (gsInitList180 986))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 22 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 986 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 986) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 986) (le_refl 986)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 986) (le_refl 986)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 293764123 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 986 W14_D_FIN W14_EPS_172
            (runCone 986 w14OuterCone (gsSchedUQ24_180 986 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 986 W14_D_FIN W14_EPS_172 (runCone 986 w14OuterCone c171_out) := hmono_n
      _ = 293764123 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((293764123 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((63413921 * 63413921 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
