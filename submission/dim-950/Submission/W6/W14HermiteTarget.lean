import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 950` Hermite Multiplier (`gamma = 45699302 / 10000 = 4569.930200`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x1 -> 170x17 -> 171x7 -> 172x1` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `282771279` (`gamma_exact = 4569.873572 <= 4569.930200`).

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
def W14_GAMMA_NUM : Nat := 45699302
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 169 1 W14_EPS_172
  , .primal 170 17 W14_EPS_172
  , .primal 171 7 W14_EPS_172
  , .primal 172 1 W14_EPS_172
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
[0, 2397067712, 4789083648, 7176047808, 9557960192, 11934820800, 14306629632, 16673386688, 19035091968, 21391745472,
  23743347200, 26089897152, 28431395328, 30767841728, 33099236352, 35425579200, 37746870272, 40063109568, 42374297088, 44680432832,
  46981516800, 49277548992, 51568529408, 53854458048, 56135334912, 58411160000, 60681933312, 62947654848, 65208324608, 67463942592,
  69714508800, 71960023232, 74200485888, 76435896768, 78666255872, 80891563200, 83111818752, 85327022528, 87537174528, 89742274752,
  91942323200, 94137319872, 96327264768, 98512157888, 100691999232, 102866788800, 105036526592, 107201212608, 109360846848, 111515429312,
  113664960000, 115809438912, 117948866048, 120083241408, 122212564992, 124336836800, 126456056832, 128570225088, 130679341568, 132783406272,
  134882419200, 136976380352, 139065289728, 141149147328, 143227953152, 145301707200, 147370409472, 149434059968, 151492658688, 153546205632,
  155594700800, 157638144192, 159676535808, 161709875648, 163738163712, 165761400000, 167779584512, 169792717248, 171800798208, 173803827392,
  175801804800, 177794730432, 179782604288, 181765426368, 183743196672, 185715915200, 187683581952, 189646196928, 191603760128, 193556271552,
  195503731200, 197446139072, 199383495168, 201315799488, 203243052032, 205165252800, 207082401792, 208994499008, 210901544448, 212803538112,
  214700480000, 216592370112, 218479208448, 220360995008, 222237729792, 224109412800, 225976044032, 227837623488, 229694151168, 231545627072,
  233392051200, 235233423552, 237069744128, 238901012928, 240727229952, 242548395200, 244364508672, 246175570368, 247981580288, 249782538432,
  251578444800, 253369299392, 255155102208, 256935853248, 258711552512, 260482200000, 262247795712, 264008339648, 265763831808, 267514272192,
  269259660800, 270999997632, 272735282688, 274465515968, 276190697472, 277910827200, 279625905152, 281335931328, 283040905728, 284740828352,
  286435699200, 288125518272, 289810285568, 291490001088, 293164664832, 294834276800, 296498836992, 298158345408, 299812802048, 301462206912,
  303106560000, 304745861312, 306380110848, 308009308608, 309633454592, 311252548800, 312866591232, 314475581888, 316079520768, 317678407872,
  319272243200, 320861026752, 322444758528, 324023438528, 325597066752, 327165643200, 328729167872, 330287640768, 331841061888, 333389431232,
  334932748800, 336471014592, 338004228608, 339532390848, 341055501312, 342573560000, 344086566912, 345594522048, 347097425408, 348595276992,
  350088076800, 351575824832, 353058521088, 354536165568, 356008758272, 357476299200, 358938788352, 360396225728, 361848611328, 363295945152,
  364738227200, 366175457472, 367607635968, 369034762688, 370456837632, 371873860800, 373285832192, 374692751808, 376094619648, 377491435712,
  378883200000, 380269912512, 381651573248, 383028182208, 384399739392, 385766244800, 387127698432, 388484100288, 389835450368, 391181748672,
  392522995200, 393859189952, 395190332928, 396516424128, 397837463552, 399153451200, 400464387072, 401770271168, 403071103488, 404366884032,
  405657612800, 406943289792, 408223915008, 409499488448, 410770010112, 412035480000, 413295898112, 414551264448, 415801579008, 417046841792,
  418287052800, 419522212032, 420752319488, 421977375168, 423197379072, 424412331200, 425622231552, 426827080128, 428026876928, 429221621952,
  430411315200, 431595956672, 432775546368, 433950084288, 435119570432, 436284004800, 437443387392, 438597718208, 439746997248, 440891224512,
  442030400000, 443164523712, 444293595648, 445417615808, 446536584192, 447650500800, 448759365632, 449863178688, 450961939968, 452055649472,
  453144307200, 454227913152, 455306467328, 456379969728, 457448420352, 458511819200, 459570166272, 460623461568, 461671705088, 462714896832,
  463753036800, 464786124992, 465814161408, 466837146048, 467855078912, 468867960000, 469875789312, 470878566848, 471876292608, 472868966592,
  473856588800, 474839159232, 475816677888, 476789144768, 477756559872, 478718923200, 479676234752, 480628494528, 481575702528, 482517858752,
  483454963200, 484387015872, 485314016768, 486235965888, 487152863232, 488064708800, 488971502592, 489873244608, 490769934848, 491661573312,
  492548160000, 493429694912, 494306178048, 495177609408, 496043988992, 496905316800, 497761592832, 498612817088, 499458989568, 500300110272,
  501136179200, 501967196352, 502793161728, 503614075328, 504429937152, 505240747200, 506046505472, 506847211968, 507642866688, 508433469632,
  509219020800, 509999520192, 510774967808, 511545363648, 512310707712, 513071000000, 513826240512, 514576429248, 515321566208, 516061651392,
  516796684800, 517526666432, 518251596288, 518971474368, 519686300672, 520396075200, 521100797952, 521800468928, 522495088128, 523184655552,
  523869171200, 524548635072, 525223047168, 525892407488, 526556716032, 527215972800, 527870177792, 528519331008, 529163432448, 529802482112,
  530436480000, 531065426112, 531689320448, 532308163008, 532921953792, 533530692800, 534134380032, 534733015488, 535326599168, 535915131072,
  536498611200, 537077039552, 537650416128, 538218740928, 538782013952, 539340235200, 539893404672, 540441522368, 540984588288, 541522602432,
  542055564800, 542583475392, 543106334208, 543624141248, 544136896512, 544644600000, 545147251712, 545644851648, 546137399808, 546624896192,
  547107340800, 547584733632, 548057074688, 548524363968, 548986601472, 549443787200, 549895921152, 550343003328, 550785033728, 551222012352,
  551653939200, 552080814272, 552502637568, 552919409088, 553331128832, 553737796800, 554139412992, 554535977408, 554927490048, 555313950912,
  555695360000, 556071717312, 556443022848, 556809276608, 557170478592, 557526628800, 557877727232, 558223773888, 558564768768, 558900711872,
  559231603200, 559557442752, 559878230528, 560193966528, 560504650752, 560810283200, 561110863872, 561406392768, 561696869888, 561982295232,
  562262668800, 562537990592, 562808260608, 563073478848, 563333645312, 563588760000, 563838822912, 564083834048, 564323793408, 564558700992,
  564788556800, 565013360832, 565233113088, 565447813568, 565657462272, 565862059200, 566061604352, 566256097728, 566445539328, 566629929152,
  566809267200, 566983553472, 567152787968, 567316970688, 567476101632, 567630180800, 567779208192, 567923183808, 568062107648, 568195979712,
  568324800000, 568448568512, 568567285248, 568680950208, 568789563392, 568893124800, 568991634432, 569085092288, 569173498368, 569256852672,
  569335155200, 569408405952, 569476604928, 569539752128, 569597847552, 569650891200, 569698883072, 569741823168, 569779711488, 569812548032,
  569840332800, 569863065792, 569880747008, 569893376448, 569900954112, 569903480000, 569900954112, 569893376448, 569880747008, 569863065792,
  569840332800, 569812548032, 569779711488, 569741823168, 569698883072, 569650891200, 569597847552, 569539752128, 569476604928, 569408405952,
  569335155200, 569256852672, 569173498368, 569085092288, 568991634432, 568893124800, 568789563392, 568680950208, 568567285248, 568448568512,
  568324800000, 568195979712, 568062107648, 567923183808, 567779208192, 567630180800, 567476101632, 567316970688, 567152787968, 566983553472,
  566809267200, 566629929152, 566445539328, 566256097728, 566061604352, 565862059200, 565657462272, 565447813568, 565233113088, 565013360832,
  564788556800, 564558700992, 564323793408, 564083834048, 563838822912, 563588760000, 563333645312, 563073478848, 562808260608, 562537990592,
  562262668800, 561982295232, 561696869888, 561406392768, 561110863872, 560810283200, 560504650752, 560193966528, 559878230528, 559557442752,
  559231603200, 558900711872, 558564768768, 558223773888, 557877727232, 557526628800, 557170478592, 556809276608, 556443022848, 556071717312,
  555695360000, 555313950912, 554927490048, 554535977408, 554139412992, 553737796800, 553331128832, 552919409088, 552502637568, 552080814272,
  551653939200, 551222012352, 550785033728, 550343003328, 549895921152, 549443787200, 548986601472, 548524363968, 548057074688, 547584733632,
  547107340800, 546624896192, 546137399808, 545644851648, 545147251712, 544644600000, 544136896512, 543624141248, 543106334208, 542583475392,
  542055564800, 541522602432, 540984588288, 540441522368, 539893404672, 539340235200, 538782013952, 538218740928, 537650416128, 537077039552,
  536498611200, 535915131072, 535326599168, 534733015488, 534134380032, 533530692800, 532921953792, 532308163008, 531689320448, 531065426112,
  530436480000, 529802482112, 529163432448, 528519331008, 527870177792, 527215972800, 526556716032, 525892407488, 525223047168, 524548635072,
  523869171200, 523184655552, 522495088128, 521800468928, 521100797952, 520396075200, 519686300672, 518971474368, 518251596288, 517526666432,
  516796684800, 516061651392, 515321566208, 514576429248, 513826240512, 513071000000, 512310707712, 511545363648, 510774967808, 509999520192,
  509219020800, 508433469632, 507642866688, 506847211968, 506046505472, 505240747200, 504429937152, 503614075328, 502793161728, 501967196352,
  501136179200, 500300110272, 499458989568, 498612817088, 497761592832, 496905316800, 496043988992, 495177609408, 494306178048, 493429694912,
  492548160000, 491661573312, 490769934848, 489873244608, 488971502592, 488064708800, 487152863232, 486235965888, 485314016768, 484387015872,
  483454963200, 482517858752, 481575702528, 480628494528, 479676234752, 478718923200, 477756559872, 476789144768, 475816677888, 474839159232,
  473856588800, 472868966592, 471876292608, 470878566848, 469875789312, 468867960000, 467855078912, 466837146048, 465814161408, 464786124992,
  463753036800, 462714896832, 461671705088, 460623461568, 459570166272, 458511819200, 457448420352, 456379969728, 455306467328, 454227913152,
  453144307200, 452055649472, 450961939968, 449863178688, 448759365632, 447650500800, 446536584192, 445417615808, 444293595648, 443164523712,
  442030400000, 440891224512, 439746997248, 438597718208, 437443387392, 436284004800, 435119570432, 433950084288, 432775546368, 431595956672,
  430411315200, 429221621952, 428026876928, 426827080128, 425622231552, 424412331200, 423197379072, 421977375168, 420752319488, 419522212032,
  418287052800, 417046841792, 415801579008, 414551264448, 413295898112, 412035480000, 410770010112, 409499488448, 408223915008, 406943289792,
  405657612800, 404366884032, 403071103488, 401770271168, 400464387072, 399153451200, 397837463552, 396516424128, 395190332928, 393859189952,
  392522995200, 391181748672, 389835450368, 388484100288, 387127698432, 385766244800, 384399739392, 383028182208, 381651573248, 380269912512,
  378883200000, 377491435712, 376094619648, 374692751808, 373285832192, 371873860800, 370456837632, 369034762688, 367607635968, 366175457472,
  364738227200, 363295945152, 361848611328, 360396225728, 358938788352, 357476299200, 356008758272, 354536165568, 353058521088, 351575824832,
  350088076800, 348595276992, 347097425408, 345594522048, 344086566912, 342573560000, 341055501312, 339532390848, 338004228608, 336471014592,
  334932748800, 333389431232, 331841061888, 330287640768, 328729167872, 327165643200, 325597066752, 324023438528, 322444758528, 320861026752,
  319272243200, 317678407872, 316079520768, 314475581888, 312866591232, 311252548800, 309633454592, 308009308608, 306380110848, 304745861312,
  303106560000, 301462206912, 299812802048, 298158345408, 296498836992, 294834276800, 293164664832, 291490001088, 289810285568, 288125518272,
  286435699200, 284740828352, 283040905728, 281335931328, 279625905152, 277910827200, 276190697472, 274465515968, 272735282688, 270999997632,
  269259660800, 267514272192, 265763831808, 264008339648, 262247795712, 260482200000, 258711552512, 256935853248, 255155102208, 253369299392,
  251578444800, 249782538432, 247981580288, 246175570368, 244364508672, 242548395200, 240727229952, 238901012928, 237069744128, 235233423552,
  233392051200, 231545627072, 229694151168, 227837623488, 225976044032, 224109412800, 222237729792, 220360995008, 218479208448, 216592370112,
  214700480000, 212803538112, 210901544448, 208994499008, 207082401792, 205165252800, 203243052032, 201315799488, 199383495168, 197446139072,
  195503731200, 193556271552, 191603760128, 189646196928, 187683581952, 185715915200, 183743196672, 181765426368, 179782604288, 177794730432,
  175801804800, 173803827392, 171800798208, 169792717248, 167779584512, 165761400000, 163738163712, 161709875648, 159676535808, 157638144192,
  155594700800, 153546205632, 151492658688, 149434059968, 147370409472, 145301707200, 143227953152, 141149147328, 139065289728, 136976380352,
  134882419200, 132783406272, 130679341568, 128570225088, 126456056832, 124336836800, 122212564992, 120083241408, 117948866048, 115809438912,
  113664960000, 111515429312, 109360846848, 107201212608, 105036526592, 102866788800, 100691999232, 98512157888, 96327264768, 94137319872,
  91942323200, 89742274752, 87537174528, 85327022528, 83111818752, 80891563200, 78666255872, 76435896768, 74200485888, 71960023232,
  69714508800, 67463942592, 65208324608, 62947654848, 60681933312, 58411160000, 56135334912, 53854458048, 51568529408, 49277548992,
  46981516800, 44680432832, 42374297088, 40063109568, 37746870272, 35425579200, 33099236352, 30767841728, 28431395328, 26089897152,
  23743347200, 21391745472, 19035091968, 16673386688, 14306629632, 11934820800, 9557960192, 7176047808, 4789083648, 2397067712,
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
[0, 342005753, 683292001, 1023858744, 1363705982, 1702833715, 2041241943, 2378930666, 2715899884, 3052149597,
  3387679805, 3722490507, 4056581704, 4389953396, 4722605583, 5054538265, 5385751442, 5716245113, 6046019279, 6375073940,
  6703409096, 7031024746, 7357920891, 7684097531, 8009554665, 8334292294, 8658310417, 8981609035, 9304188148, 9626047755,
  9947187857, 10267608453, 10587309544, 10906291129, 11224553209, 11542095783, 11858918852, 12175022415, 12490406473, 12805071025,
  13119016072, 13432241613, 13744747649, 14056534179, 14367601204, 14677948723, 14987576737, 15296485246, 15604674249, 15912143747,
  16218893739, 16524924226, 16830235207, 17134826683, 17438698654, 17741851119, 18044284079, 18345997534, 18646991484, 18947265929,
  19246820868, 19545656302, 19843772231, 20141168655, 20437845574, 20733802988, 21029040897, 21323559301, 21617358201, 21910437596,
  22202797486, 22494437871, 22785358752, 23075560128, 23365041999, 23653804366, 23941847228, 24229170586, 24515774440, 24801658789,
  25086823634, 25371268975, 25654994811, 25938001143, 26220287971, 26501855295, 26782703114, 27062831429, 27342240240, 27620929547,
  27898899350, 28176149649, 28452680444, 28728491735, 29003583522, 29277955805, 29551608584, 29824541858, 30096755628, 30368249894,
  30639024656, 30909079914, 31178415668, 31447031918, 31714928663, 31982105904, 32248563641, 32514301873, 32779320601, 33043619824,
  33307199543, 33570059757, 33832200466, 34093621670, 34354323369, 34614305564, 34873568253, 35132111437, 35389935116, 35647039290,
  35903423958, 36159089121, 36414034778, 36668260930, 36921767576, 37174554716, 37426622350, 37677970478, 37928599100, 38178508216,
  38427697825, 38676167928, 38923918524, 39170949614, 39417261197, 39662853273, 39907725842, 40151878904, 40395312459, 40638026507,
  40880021048, 41121296082, 41361851608, 41601687627, 41840804139, 42079201143, 42316878640, 42553836629, 42790075111, 43025594085,
  43260393552, 43494473511, 43727833963, 43960474907, 44192396344, 44423598273, 44654080695, 44883843610, 45112887018, 45341210918,
  45568815311, 45795700198, 46021865578, 46247311451, 46472037818, 46696044678, 46919332032, 47141899880, 47363748222, 47584877059,
  47805286390, 48024976216, 48243946537, 48462197353, 48679728665, 48896540472, 49112632775, 49328005575, 49542658871, 49756592664,
  49969806954, 50182301741, 50394077026, 50605132809, 50815469090, 51025085869, 51233983147, 51442160923, 51649619199, 51856357974,
  52062377248, 52267677022, 52472257296, 52676118070, 52879259344, 53081681119, 53283383394, 53484366170, 53684629447, 53884173224,
  54082997502, 54281102281, 54478487561, 54675153342, 54871099624, 55066326407, 55260833691, 55454621475, 55647689760, 55840038545,
  56031667830, 56222577615, 56412767900, 56602238685, 56790989969, 56979021752, 57166334034, 57352926814, 57538800092, 57723953868,
  57908388141, 58092102911, 58275098177, 58457373939, 58638930196, 58819766948, 58999884195, 59179281936, 59357960170, 59535918897,
  59713158117, 59889677828, 60065478031, 60240558724, 60414919908, 60588561581, 60761483743, 60933686394, 61105169533, 61275933159,
  61445977272, 61615301871, 61783906956, 61951792527, 62118958583, 62285405123, 62451132147, 62616139655, 62780427646, 62943996120,
  63106845076, 63268974515, 63430384435, 63591074837, 63751045721, 63910297086, 64068828932, 64226641260, 64383734069, 64540107359,
  64695761130, 64850695383, 65004910117, 65158405333, 65311181031, 65463237211, 65614573874, 65765191020, 65915088649, 66064266762,
  66212725360, 66360464443, 66507484012, 66653784068, 66799364612, 66944225644, 67088367166, 67231789178, 67374491681, 67516474677,
  67657738166, 67798282150, 67938106630, 68077211607, 68215597083, 68353263059, 68490209536, 68626436516, 68761944000, 68896731990,
  69030800487, 69164149493, 69296779010, 69428689038, 69559879580, 69690350637, 69820102210, 69949134301, 70077446912, 70205040044,
  70331913698, 70458067876, 70583502579, 70708217808, 70832213565, 70955489850, 71078046664, 71199884008, 71321001883, 71441400289,
  71561079226, 71680038695, 71798278696, 71915799229, 72032600293, 72148681888, 72264044013, 72378686668, 72492609852, 72605813563,
  72718297801, 72830062563, 72941107849, 73051433656, 73161039983, 73269926827, 73378094187, 73485542060, 73592270444, 73698279336,
  73803568733, 73908138633, 74011989033, 74115119930, 74217531321, 74319223202, 74420195571, 74520448425, 74619981760, 74718795573,
  74816889860, 74914264619, 75010919846, 75106855538, 75202071691, 75296568303, 75390345370, 75483402889, 75575740857, 75667359271,
  75758258128, 75848437425, 75937897160, 76026637330, 76114657933, 76201958966, 76288540428, 76374402316, 76459544628, 76543967363,
  76627670520, 76710654097, 76792918094, 76874462509, 76955287342, 77035392593, 77114778261, 77193444347, 77271390851, 77348617774,
  77425125116, 77500912879, 77575981064, 77650329673, 77723958708, 77796868171, 77869058065, 77940528393, 78011279157, 78081310362,
  78150622010, 78219214106, 78287086654, 78354239658, 78420673124, 78486387056, 78551381459, 78615656339, 78679211702, 78742047554,
  78804163901, 78865560750, 78926238108, 78986195981, 79045434376, 79103953301, 79161752763, 79218832770, 79275193329, 79330834448,
  79385756136, 79439958400, 79493441248, 79546204688, 79598248729, 79649573378, 79700178644, 79750064534, 79799231056, 79847678219,
  79895406029, 79942414494, 79988703621, 80034273417, 80079123889, 80123255043, 80166666885, 80209359420, 80251332653, 80292586588,
  80333121229, 80372936579, 80412032641, 80450409416, 80488066905, 80525005109, 80561224026, 80596723654, 80631503989, 80665565028,
  80698906765, 80731529192, 80763432301, 80794616081, 80825080521, 80854825607, 80883851324, 80912157655, 80939744583, 80966612089,
  80992760154, 81018188757, 81042897878, 81066887495, 81090157586, 81112708129, 81134539102, 81155650482, 81176042247, 81195714375,
  81214666843, 81232899629, 81250412712, 81267206071, 81283279685, 81298633534, 81313267598, 81327181860, 81340376301, 81352850904,
  81364605654, 81375640535, 81385955533, 81395550636, 81404425831, 81412581108, 81420016457, 81426731870, 81432727340, 81438002861,
  81442558429, 81446394041, 81449509695, 81451905391, 81453581129, 81454536913, 81454772746, 81454288634, 81453084584, 81451160605,
  81448516707, 81445152902, 81441069203, 81436265625, 81430742183, 81424498896, 81417535782, 81409852862, 81401450158, 81392327693,
  81382485491, 81371923579, 81360641983, 81348640732, 81335919855, 81322479383, 81308319348, 81293439782, 81277840718, 81261522191,
  81244484236, 81226726890, 81208250189, 81189054171, 81169138874, 81148504336, 81127150597, 81105077695, 81082285671, 81058774564,
  81034544414, 81009595261, 80983927145, 80957540106, 80930434183, 80902609415, 80874065840, 80844803496, 80814822420, 80784122649,
  80752704217, 80720567159, 80687711507, 80654137294, 80619844549, 80584833300, 80549103574, 80512655396, 80475488788, 80437603770,
  80399000359, 80359678571, 80319638418, 80278879909, 80237403051, 80195207845, 80152294291, 80108662384, 80064312115, 80019243470,
  79973456432, 79926950978, 79879727081, 79831784707, 79783123817, 79733744367, 79683646306, 79632829576, 79581294112, 79529039841,
  79476066684, 79422374553, 79367963350, 79312832970, 79256983296, 79200414202, 79143125551, 79085117194, 79026388969, 78966940702,
  78906772204, 78845883272, 78784273685, 78721943204, 78658891609, 78595118699, 78530624289, 78465408210, 78399470310, 78332810452,
  78265428520, 78197324409, 78128498028, 78058949301, 77988678166, 77917684574, 77845968490, 77773529892, 77700368770, 77626485125,
  77551878972, 77476550336, 77400499252, 77323725767, 77246229938, 77168011832, 77089071524, 77009409099, 76929024651, 76847918283,
  76766090103, 76683540230, 76600268788, 76516275909, 76431561731, 76346126399, 76259970064, 76173092881, 76085495011, 75997176620,
  75908137878, 75818378959, 75727900042, 75636701308, 75544782946, 75452145159, 75358788149, 75264712122, 75169917283, 75074403838,
  74978171993, 74881221954, 74783553927, 74685168121, 74586064744, 74486244002, 74385706098, 74284451233, 74182479605, 74079791408,
  73976386834, 73872266071, 73767429301, 73661876702, 73555608448, 73448624707, 73340925641, 73232511406, 73123382152, 73013538025,
  72902979164, 72791705701, 72679717758, 72567015448, 72453598875, 72339468135, 72224623312, 72109064481, 71992791705, 71875805035,
  71758104511, 71639690161, 71520561999, 71400720026, 71280164230, 71158894586, 71036911050, 70914213565, 70790802056, 70666676432,
  70541836584, 70416282385, 70290013690, 70163030332, 70035332125, 69906918862, 69777790314, 69647946230, 69517386334, 69386110325,
  69254117879, 69121408643, 68987982237, 68853838254, 68718976255, 68583395773, 68447096307, 68310077323, 68172338252, 68033878488,
  67894697387, 67754794263, 67614168390, 67472818996, 67330745265, 67187946331, 67044421277, 66900169132, 66755188868, 66609479395,
  66463039560, 66315868140, 66167963840, 66019325285, 65869951015, 65719839480, 65568989028, 65417397898, 65265064209, 65111985944,
  64958160933, 64803586832, 64648261086, 64492185819, 64335363198, 64177795271, 64019483924, 63860431091, 63700638667, 63540109231,
  63378844001, 63216844804, 63054113429, 62890651628, 62726461116, 62561543570, 62395900631, 62229533901, 62062444899, 61894635154,
  61726106156, 61556859357, 61386896172, 61216217978, 61044826066, 60872721737, 60699906253, 60526380838, 60352146678, 60177204870,
  60001556522, 59825202704, 59648144445, 59470382735, 59291918525, 59112752725, 58932886206, 58752319744, 58571054129, 58389090110,
  58206428394, 58023069647, 57839014493, 57654264188, 57468820506, 57282683812, 57095854541, 56908332970, 56720119330, 56531213927,
  56341616902, 56151328350, 55960349052, 55768679003, 55576318151, 55383266396, 55189523590, 54995089535, 54799963983, 54604146768,
  54407637538, 54210435891, 54012541370, 53813953604, 53614672026, 53414696014, 53214025034, 53012658347, 52810595600, 52607836082,
  52404378869, 52200222975, 51995367351, 51789810883, 51583552551, 51376591104, 51168925223, 50960553517, 50751474522, 50541686873,
  50331188954, 50119979069, 49908055443, 49695416480, 49482060374, 49267984828, 49053187876, 48837667363, 48621420864, 48404446174,
  48186740640, 47968301903, 47749127050, 47529213353, 47308557883, 47087157575, 46865009263, 46642109621, 46418455151, 46194042236,
  45968867107, 45742925834, 45516214336, 45288728313, 45060463469, 44831415114, 44601578350, 44370948058, 44139518884, 43907285222,
  43674241201, 43440380662, 43205697144, 42970183855, 42733833737, 42496639233, 42258592370, 42019684719, 41779907352, 41539250789,
  41297704941, 41055259039, 40811901586, 40567620164, 40322401367, 40076230644, 39829092098, 39580968243, 39331839638, 39081684439,
  38830477736, 38578189831, 38325426277, 38072194998, 37818482614, 37564270140, 37309565518, 37054365868, 36798761884, 36542579267,
  36285898302, 36028715978, 35771029241, 35512834997, 35254130107, 34994911390, 34735175619, 34474913620, 34214127979, 33952815329,
  33690972252, 33428595282, 33165680898, 32902219339, 32638213176, 32373658729, 32108552272, 31842889997, 31576661582, 31309869586,
  31042510045, 30774578903, 30506072052, 30236985317, 29967314454, 29697055148, 29426196084, 29154739735, 28882681563, 28610016950,
  28336741195, 28062849517, 27788424822, 27513535488, 27238000176, 26961828499, 26685000178, 26407509713, 26129366891, 25850550624,
  25571055118, 25290969491, 25010192549, 24728718112, 24446539904, 24163651488, 23880046308, 23595717686, 23310675920, 23024896848,
  22738373348, 22451098104, 22163081670, 21874298367, 21584740404, 21294418490, 21003305687, 20711451188, 20418808134, 20125348269,
  19831062588, 19535941814, 19239976450, 18943177606, 18645514370, 18346976462, 18047553340, 17747234125, 17446030127, 17143907333,
  16840853887, 16536857600, 16231940214, 15926072578, 15619189310, 15311330959, 15002471051, 14692572472, 14381661082, 14069676720,
  13756654810, 13442520956, 13127296360, 12810952230, 12493467743, 12174826990, 11855005697, 11533978386, 11211726161, 10888225387,
  10563451564, 10237380968, 9909981289, 9581248489, 9251127238, 8919585707, 8586590338, 8252105397, 7916092689, 7578512434,
  7239321078, 6898473195, 6555919446, 6211618384, 5865498147, 5517496935, 5167547720, 4815576981, 4461504028, 4105240435,
  3746687641, 3385740086, 3022266675, 2656126444, 2287157289, 1915169626, 1539940933, 1161199550, 778613698, 391762912,
  0]

private def eVec130 : List Nat :=
[0, 4101094, 8198229, 12291365, 16380459, 20465470, 24546355, 28623074, 32695585, 36763846,
  40827817, 44887456, 48942722, 52993575, 57039972, 61081873, 65119238, 69152026, 73180197, 77203709,
  81222522, 85236597, 89245892, 93250369, 97249986, 101244704, 105234484, 109219284, 113199066, 117173791,
  121143418, 125107908, 129067222, 133021321, 136970166, 140913718, 144851937, 148784786, 152712225, 156634215,
  160550719, 164461698, 168367114, 172266927, 176161102, 180049598, 183932379, 187809406, 191680642, 195546049,
  199405590, 203259228, 207106924, 210948642, 214784345, 218613995, 222437557, 226254992, 230066265, 233871338,
  237670176, 241462741, 245248998, 249028911, 252802443, 256569558, 260330221, 264084396, 267832047, 271573138,
  275307635, 279035502, 282756703, 286471204, 290178970, 293879965, 297574155, 301261506, 304941982, 308615549,
  312282174, 315941821, 319594456, 323240046, 326878557, 330509955, 334134206, 337751276, 341361133, 344963743,
  348559072, 352147088, 355727757, 359301047, 362866924, 366425357, 369976312, 373519758, 377055662, 380583991,
  384104714, 387617798, 391123213, 394620925, 398110903, 401593117, 405067534, 408534123, 411992854, 415443694,
  418886614, 422321582, 425748567, 429167540, 432578469, 435981324, 439376076, 442762693, 446141146, 449511406,
  452873442, 456227225, 459572725, 462909912, 466238759, 469559235, 472871312, 476174960, 479470151, 482756856,
  486035047, 489304696, 492565773, 495818251, 499062102, 502297298, 505523811, 508741613, 511950677, 515150976,
  518342482, 521525167, 524699006, 527863971, 531020035, 534167172, 537305355, 540434557, 543554752, 546665915,
  549768019, 552861038, 555944946, 559019718, 562085328, 565141751, 568188961, 571226933, 574255643, 577275065,
  580285175, 583285948, 586277359, 589259383, 592231998, 595195178, 598148900, 601093139, 604027873, 606953076,
  609868727, 612774800, 615671274, 618558125, 621435330, 624302866, 627160711, 630008842, 632847236, 635675871,
  638494725, 641303776, 644103002, 646892380, 649671890, 652441510, 655201219, 657950994, 660690816, 663420662,
  666140512, 668850346, 671550142, 674239880, 676919540, 679589101, 682248544, 684897849, 687536994, 690165962,
  692784732, 695393284, 697991601, 700579661, 703157447, 705724939, 708282118, 710828967, 713365465, 715891596,
  718407340, 720912681, 723407598, 725892075, 728366095, 730829639, 733282689, 735725230, 738157242, 740578711,
  742989617, 745389946, 747779679, 750158801, 752527295, 754885145, 757232334, 759568848, 761894669, 764209782,
  766514172, 768807823, 771090720, 773362848, 775624191, 777874735, 780114465, 782343366, 784561424, 786768624,
  788964953, 791150395, 793324938, 795488567, 797641269, 799783029, 801913835, 804033674, 806142531, 808240395,
  810327252, 812403089, 814467894, 816521655, 818564358, 820595993, 822616546, 824626006, 826624361, 828611599,
  830587709, 832552680, 834506499, 836449157, 838380642, 840300943, 842210049, 844107950, 845994635, 847870095,
  849734319, 851587296, 853429017, 855259473, 857078652, 858886547, 860683148, 862468445, 864242429, 866005092,
  867756424, 869496417, 871225062, 872942351, 874648276, 876342828, 878025999, 879697782, 881358168, 883007151,
  884644722, 886270874, 887885601, 889488894, 891080747, 892661154, 894230107, 895787600, 897333626, 898868180,
  900391254, 901902844, 903402943, 904891546, 906368646, 907834239, 909288318, 910730880, 912161918, 913581428,
  914989404, 916385843, 917770740, 919144090, 920505889, 921856132, 923194817, 924521938, 925837492, 927141476,
  928433886, 929714718, 930983969, 932241637, 933487718, 934722210, 935945109, 937156413, 938356120, 939544228,
  940720733, 941885635, 943038930, 944180618, 945310697, 946429165, 947536021, 948631263, 949714891, 950786903,
  951847298, 952896076, 953933236, 954958778, 955972701, 956975005, 957965690, 958944756, 959912203, 960868032,
  961812242, 962744835, 963665811, 964575171, 965472915, 966359046, 967233564, 968096470, 968947766, 969787453,
  970615534, 971432010, 972236883, 973030155, 973811829, 974581906, 975340390, 976087282, 976822586, 977546305,
  978258441, 978958998, 979647979, 980325387, 980991226, 981645499, 982288210, 982919364, 983538964, 984147014,
  984743518, 985328482, 985901909, 986463804, 987014172, 987553018, 988080346, 988596163, 989100473, 989593281,
  990074594, 990544416, 991002754, 991449613, 991885000, 992308920, 992721380, 993122387, 993511946, 993890064,
  994256748, 994612006, 994955843, 995288267, 995609285, 995918905, 996217133, 996503979, 996779448, 997043550,
  997296291, 997537680, 997767726, 997986436, 998193819, 998389883, 998574637, 998748089, 998910250, 999061126,
  999200728, 999329065, 999446146, 999551980, 999646577, 999729947, 999802099, 999863044, 999912790, 999951349,
  999978730, 999994943, 1000000000, 999993910, 999976685, 999948334, 999908869, 999858301, 999796641, 999723899,
  999640088, 999545218, 999439301, 999322349, 999194373, 999055385, 998905398, 998744422, 998572471, 998389557,
  998195692, 997990888, 997775158, 997548515, 997310972, 997062542, 996803238, 996533073, 996252060, 995960213,
  995657545, 995344070, 995019802, 994684755, 994338943, 993982379, 993615079, 993237055, 992848324, 992448899,
  992038796, 991618028, 991186611, 990744560, 990291890, 989828616, 989354754, 988870319, 988375327, 987869793,
  987353733, 986827164, 986290100, 985742559, 985184556, 984616108, 984037231, 983447942, 982848257, 982238193,
  981617768, 980986997, 980345899, 979694489, 979032787, 978360808, 977678570, 976986091, 976283389, 975570481,
  974847385, 974114119, 973370702, 972617150, 971853483, 971079719, 970295877, 969501974, 968698029, 967884061,
  967060090, 966226133, 965382209, 964528338, 963664539, 962790832, 961907234, 961013766, 960110448, 959197298,
  958274336, 957341582, 956399057, 955446779, 954484768, 953513045, 952531630, 951540543, 950539804, 949529433,
  948509452, 947479879, 946440736, 945392044, 944333823, 943266093, 942188876, 941102193, 940006064, 938900510,
  937785553, 936661213, 935527512, 934384471, 933232111, 932070454, 930899521, 929719334, 928529913, 927331281,
  926123460, 924906470, 923680334, 922445074, 921200711, 919947267, 918684764, 917413225, 916132671, 914843124,
  913544607, 912237141, 910920750, 909595454, 908261277, 906918241, 905566370, 904205685, 902836211, 901457970,
  900070986, 898675282, 897270883, 895857813, 894436095, 893005753, 891566813, 890119298, 888663233, 887198643,
  885725554, 884243988, 882753973, 881255534, 879748694, 878233481, 876709920, 875178035, 873637854, 872089402,
  870532704, 868967788, 867394678, 865813402, 864223986, 862626455, 861020837, 859407158, 857785445, 856155723,
  854518021, 852872364, 851218780, 849557296, 847887938, 846210733, 844525710, 842832893, 841132312, 839423993,
  837707963, 835984250, 834252881, 832513883, 830767283, 829013110, 827251391, 825482152, 823705422, 821921228,
  820129598, 818330558, 816524138, 814710364, 812889263, 811060864, 809225195, 807382282, 805532153, 803674837,
  801810360, 799938751, 798060036, 796174244, 794281402, 792381538, 790474680, 788560854, 786640089, 784712413,
  782777852, 780836434, 778888188, 776933139, 774971317, 773002748, 771027460, 769045480, 767056835, 765061554,
  763059663, 761051190, 759036162, 757014606, 754986550, 752952020, 750911045, 748863650, 746809864, 744749712,
  742683223, 740610423, 738531340, 736445999, 734354428, 732256654, 730152704, 728042604, 725926380, 723804060,
  721675671, 719541238, 717400788, 715254348, 713101944, 710943602, 708779349, 706609211, 704433213, 702251383,
  700063746, 697870329, 695671156, 693466255, 691255651, 689039369, 686817436, 684589878, 682356718, 680117984,
  677873701, 675623894, 673368589, 671107828, 668841652, 666570104, 664293224, 662011054, 659723635, 657431007,
  655133209, 652830283, 650522266, 648209199, 645891120, 643568068, 641240080, 638907196, 636569452, 634226886,
  631879535, 629527436, 627170626, 624809140, 622443015, 620072286, 617696989, 615317158, 612932830, 610544037,
  608150816, 605753199, 603351220, 600944914, 598534313, 596119451, 593700360, 591277072, 588849621, 586418037,
  583982353, 581542601, 579098811, 576651016, 574199244, 571743528, 569283897, 566820382, 564353012, 561881817,
  559406827, 556928071, 554445577, 551959375, 549469493, 546975959, 544478801, 541978047, 539473726, 536965864,
  534454488, 531939626, 529421305, 526899550, 524374389, 521845848, 519313952, 516778728, 514240200, 511698396,
  509153339, 506605054, 504053567, 501498903, 498941085, 496380137, 493816085, 491248952, 488678761, 486105536,
  483529300, 480950077, 478367890, 475782761, 473194712, 470603767, 468009948, 465413277, 462813775, 460211465,
  457606368, 454998506, 452387899, 449774569, 447158537, 444539824, 441918450, 439294436, 436667802, 434038568,
  431406755, 428772381, 426135467, 423496033, 420854097, 418209679, 415562798, 412913473, 410261722, 407607566,
  404951021, 402292106, 399630840, 396967241, 394301326, 391633113, 388962621, 386289866, 383614866, 380937638,
  378258200, 375576568, 372892760, 370206791, 367518679, 364828440, 362136091, 359441648, 356745126, 354046542,
  351345912, 348643252, 345940592, 343237932, 340535272, 337832612, 335129952, 332427292, 329724632, 327021972,
  324319312, 321616652, 318913992, 316211332, 313508672, 310806012, 308103352, 305400692, 302698032, 299995371,
  297292710, 294590049, 291887388, 289184727, 286482066, 283779405, 281076744, 278374083, 275671422, 272968761,
  270266100, 267563439, 264860778, 262158117, 259455456, 256752795, 254050134, 251347473, 248644812, 245942151,
  243239490, 240536829, 237834168, 235131507, 232428846, 229726185, 227023524, 224320863, 221618202, 218915541,
  216212880, 213510219, 210807558, 208104897, 205402236, 202699575, 199996914, 197294253, 194591592, 191888931,
  189186270, 186483609, 183780948, 181078287, 178375626, 175672965, 172970304, 170267643, 167564982, 164862321,
  162159660, 159456999, 156754338, 154051677, 151349016, 148646355, 145943694, 143241033, 140538372, 137835711,
  135133050, 132430389, 129727728, 127025067, 124322406, 121619745, 118917084, 116214423, 113511762, 110809101,
  108106440, 105403779, 102701118, 99998457, 97295796, 94593135, 91890474, 89187813, 86485152, 83782491,
  81079830, 78377169, 75674508, 72971847, 70269186, 67566525, 64863864, 62161203, 59458542, 56755881,
  54053220, 51350559, 48647898, 45945237, 43242576, 40539915, 37837254, 35134593, 32431932, 29729271,
  27026610, 24323949, 21621288, 18918627, 16215966, 13513305, 10810644, 8107983, 5405322, 2702661,
  0]

private def u130 : List Nat :=
[0, 342005754, 683292002, 1023858745, 1363705983, 1702833716, 2041241944, 2378930667, 2715899885, 3052149598,
  3387679806, 3722490508, 4056581705, 4389953397, 4722605584, 5054538266, 5385751443, 5716245114, 6046019280, 6375073941,
  6703409097, 7031024747, 7357920892, 7684097532, 8009554666, 8334292295, 8658310418, 8981609036, 9304188149, 9626047756,
  9947187858, 10267608454, 10587309545, 10906291130, 11224553210, 11542095784, 11858918853, 12175022416, 12490406474, 12805071026,
  13119016073, 13432241614, 13744747650, 14056534180, 14367601205, 14677948724, 14987576738, 15296485247, 15604674250, 15912143748,
  16218893740, 16524924227, 16830235208, 17134826684, 17438698655, 17741851120, 18044284080, 18345997535, 18646991485, 18947265930,
  19246820869, 19545656303, 19843772232, 20141168656, 20437845575, 20733802989, 21029040898, 21323559302, 21617358202, 21910437597,
  22202797487, 22494437872, 22785358753, 23075560129, 23365042000, 23653804367, 23941847229, 24229170587, 24515774441, 24801658790,
  25086823635, 25371268976, 25654994812, 25938001144, 26220287972, 26501855296, 26782703115, 27062831430, 27342240241, 27620929548,
  27898899351, 28176149650, 28452680445, 28728491736, 29003583523, 29277955806, 29551608585, 29824541859, 30096755629, 30368249895,
  30639024657, 30909079915, 31178415669, 31447031919, 31714928664, 31982105905, 32248563642, 32514301874, 32779320602, 33043619825,
  33307199544, 33570059758, 33832200467, 34093621671, 34354323370, 34614305565, 34873568254, 35132111438, 35389935117, 35647039291,
  35903423959, 36159089122, 36414034779, 36668260931, 36921767577, 37174554717, 37426622351, 37677970479, 37928599101, 38178508217,
  38427697826, 38676167929, 38923918525, 39170949615, 39417261198, 39662853274, 39907725843, 40151878905, 40395312460, 40638026508,
  40880021049, 41121296083, 41361851609, 41601687628, 41840804140, 42079201144, 42316878641, 42553836630, 42790075112, 43025594086,
  43260393553, 43494473512, 43727833964, 43960474908, 44192396345, 44423598274, 44654080696, 44883843611, 45112887019, 45341210919,
  45568815312, 45795700199, 46021865579, 46247311452, 46472037819, 46696044679, 46919332033, 47141899881, 47363748223, 47584877060,
  47805286391, 48024976217, 48243946538, 48462197354, 48679728666, 48896540473, 49112632776, 49328005576, 49542658872, 49756592665,
  49969806955, 50182301742, 50394077027, 50605132810, 50815469091, 51025085870, 51233983148, 51442160924, 51649619200, 51856357975,
  52062377249, 52267677023, 52472257297, 52676118071, 52879259345, 53081681120, 53283383395, 53484366171, 53684629448, 53884173225,
  54082997503, 54281102282, 54478487562, 54675153343, 54871099625, 55066326408, 55260833692, 55454621476, 55647689761, 55840038546,
  56031667831, 56222577616, 56412767901, 56602238686, 56790989970, 56979021753, 57166334035, 57352926815, 57538800093, 57723953869,
  57908388142, 58092102912, 58275098178, 58457373940, 58638930197, 58819766949, 58999884196, 59179281937, 59357960171, 59535918898,
  59713158118, 59889677829, 60065478032, 60240558725, 60414919909, 60588561582, 60761483744, 60933686395, 61105169534, 61275933160,
  61445977273, 61615301872, 61783906957, 61951792528, 62118958584, 62285405124, 62451132148, 62616139656, 62780427647, 62943996121,
  63106845077, 63268974516, 63430384436, 63591074838, 63751045722, 63910297087, 64068828933, 64226641261, 64383734070, 64540107360,
  64695761131, 64850695384, 65004910118, 65158405334, 65311181032, 65463237212, 65614573875, 65765191021, 65915088650, 66064266763,
  66212725361, 66360464444, 66507484013, 66653784069, 66799364613, 66944225645, 67088367167, 67231789179, 67374491682, 67516474678,
  67657738167, 67798282151, 67938106631, 68077211608, 68215597084, 68353263060, 68490209537, 68626436517, 68761944001, 68896731991,
  69030800488, 69164149494, 69296779011, 69428689039, 69559879581, 69690350638, 69820102211, 69949134302, 70077446913, 70205040045,
  70331913699, 70458067877, 70583502580, 70708217809, 70832213566, 70955489851, 71078046665, 71199884009, 71321001884, 71441400290,
  71561079227, 71680038696, 71798278697, 71915799230, 72032600294, 72148681889, 72264044014, 72378686669, 72492609853, 72605813564,
  72718297802, 72830062564, 72941107850, 73051433657, 73161039984, 73269926828, 73378094188, 73485542061, 73592270445, 73698279337,
  73803568734, 73908138634, 74011989034, 74115119931, 74217531322, 74319223203, 74420195572, 74520448426, 74619981761, 74718795574,
  74816889861, 74914264620, 75010919847, 75106855539, 75202071692, 75296568304, 75390345371, 75483402890, 75575740858, 75667359272,
  75758258129, 75848437426, 75937897161, 76026637331, 76114657934, 76201958967, 76288540429, 76374402317, 76459544629, 76543967364,
  76627670521, 76710654098, 76792918095, 76874462510, 76955287343, 77035392594, 77114778262, 77193444348, 77271390852, 77348617775,
  77425125117, 77500912880, 77575981065, 77650329674, 77723958709, 77796868172, 77869058066, 77940528394, 78011279158, 78081310363,
  78150622011, 78219214107, 78287086655, 78354239659, 78420673125, 78486387057, 78551381460, 78615656340, 78679211703, 78742047555,
  78804163902, 78865560751, 78926238109, 78986195982, 79045434377, 79103953302, 79161752764, 79218832771, 79275193330, 79330834449,
  79385756137, 79439958401, 79493441249, 79546204689, 79598248730, 79649573379, 79700178645, 79750064535, 79799231057, 79847678220,
  79895406030, 79942414495, 79988703622, 80034273418, 80079123890, 80123255044, 80166666886, 80209359421, 80251332654, 80292586589,
  80333121230, 80372936580, 80412032642, 80450409417, 80488066906, 80525005110, 80561224027, 80596723655, 80631503990, 80665565029,
  80698906766, 80731529193, 80763432302, 80794616082, 80825080522, 80854825608, 80883851325, 80912157656, 80939744584, 80966612090,
  80992760155, 81018188758, 81042897879, 81066887496, 81090157587, 81112708130, 81134539103, 81155650483, 81176042248, 81195714376,
  81214666844, 81232899630, 81250412713, 81267206072, 81283279686, 81298633535, 81313267599, 81327181861, 81340376302, 81352850905,
  81364605655, 81375640536, 81385955534, 81395550637, 81404425832, 81412581109, 81420016458, 81426731871, 81432727341, 81438002862,
  81442558430, 81446394042, 81449509696, 81451905392, 81453581130, 81454536914, 81454772747, 81454288635, 81453084585, 81451160606,
  81448516708, 81445152903, 81441069204, 81436265626, 81430742184, 81424498897, 81417535783, 81409852863, 81401450159, 81392327694,
  81382485492, 81371923580, 81360641984, 81348640733, 81335919856, 81322479384, 81308319349, 81293439783, 81277840719, 81261522192,
  81244484237, 81226726891, 81208250190, 81189054172, 81169138875, 81148504337, 81127150598, 81105077696, 81082285672, 81058774565,
  81034544415, 81009595262, 80983927146, 80957540107, 80930434184, 80902609416, 80874065841, 80844803497, 80814822421, 80784122650,
  80752704218, 80720567160, 80687711508, 80654137295, 80619844550, 80584833301, 80549103575, 80512655397, 80475488789, 80437603771,
  80399000360, 80359678572, 80319638419, 80278879910, 80237403052, 80195207846, 80152294292, 80108662385, 80064312116, 80019243471,
  79973456433, 79926950979, 79879727082, 79831784708, 79783123818, 79733744368, 79683646307, 79632829577, 79581294113, 79529039842,
  79476066685, 79422374554, 79367963351, 79312832971, 79256983297, 79200414203, 79143125552, 79085117195, 79026388970, 78966940703,
  78906772205, 78845883273, 78784273686, 78721943205, 78658891610, 78595118700, 78530624290, 78465408211, 78399470311, 78332810453,
  78265428521, 78197324410, 78128498029, 78058949302, 77988678167, 77917684575, 77845968491, 77773529893, 77700368771, 77626485126,
  77551878973, 77476550337, 77400499253, 77323725768, 77246229939, 77168011833, 77089071525, 77009409100, 76929024652, 76847918284,
  76766090104, 76683540231, 76600268789, 76516275910, 76431561732, 76346126400, 76259970065, 76173092882, 76085495012, 75997176621,
  75908137879, 75818378960, 75727900043, 75636701309, 75544782947, 75452145160, 75358788150, 75264712123, 75169917284, 75074403839,
  74978171994, 74881221955, 74783553928, 74685168122, 74586064745, 74486244003, 74385706099, 74284451234, 74182479606, 74079791409,
  73976386835, 73872266072, 73767429302, 73661876703, 73555608449, 73448624708, 73340925642, 73232511407, 73123382153, 73013538026,
  72902979165, 72791705702, 72679717759, 72567015449, 72453598876, 72339468136, 72224623313, 72109064482, 71992791706, 71875805036,
  71758104512, 71639690162, 71520562000, 71400720027, 71280164231, 71158894587, 71036911051, 70914213566, 70790802057, 70666676433,
  70541836585, 70416282386, 70290013691, 70163030333, 70035332126, 69906918863, 69777790315, 69647946231, 69517386335, 69386110326,
  69254117880, 69121408644, 68987982238, 68853838255, 68718976256, 68583395774, 68447096308, 68310077324, 68172338253, 68033878489,
  67894697388, 67754794264, 67614168391, 67472818997, 67330745266, 67187946332, 67044421278, 66900169133, 66755188869, 66609479396,
  66463039561, 66315868141, 66167963841, 66019325286, 65869951016, 65719839481, 65568989029, 65417397899, 65265064210, 65111985945,
  64958160934, 64803586833, 64648261087, 64492185820, 64335363199, 64177795272, 64019483925, 63860431092, 63700638668, 63540109232,
  63378844002, 63216844805, 63054113430, 62890651629, 62726461117, 62561543571, 62395900632, 62229533902, 62062444900, 61894635155,
  61726106157, 61556859358, 61386896173, 61216217979, 61044826067, 60872721738, 60699906254, 60526380839, 60352146679, 60177204871,
  60001556523, 59825202705, 59648144446, 59470382736, 59291918526, 59112752726, 58932886207, 58752319745, 58571054130, 58389090111,
  58206428395, 58023069648, 57839014494, 57654264189, 57468820507, 57282683813, 57095854542, 56908332971, 56720119331, 56531213928,
  56341616903, 56151328351, 55960349053, 55768679004, 55576318152, 55383266397, 55189523591, 54995089536, 54799963984, 54604146769,
  54407637539, 54210435892, 54012541371, 53813953605, 53614672027, 53414696015, 53214025035, 53012658348, 52810595601, 52607836083,
  52404378870, 52200222976, 51995367352, 51789810884, 51583552552, 51376591105, 51168925224, 50960553518, 50751474523, 50541686874,
  50331188955, 50119979070, 49908055444, 49695416481, 49482060375, 49267984829, 49053187877, 48837667364, 48621420865, 48404446175,
  48186740641, 47968301904, 47749127051, 47529213354, 47308557884, 47087157576, 46865009264, 46642109622, 46418455152, 46194042237,
  45968867108, 45742925835, 45516214337, 45288728314, 45060463470, 44831415115, 44601578351, 44370948059, 44139518885, 43907285223,
  43674241202, 43440380663, 43205697145, 42970183856, 42733833738, 42496639234, 42258592371, 42019684720, 41779907353, 41539250790,
  41297704942, 41055259040, 40811901587, 40567620165, 40322401368, 40076230645, 39829092099, 39580968244, 39331839639, 39081684440,
  38830477737, 38578189832, 38325426278, 38072194999, 37818482615, 37564270141, 37309565519, 37054365869, 36798761885, 36542579268,
  36285898303, 36028715979, 35771029242, 35512834998, 35254130108, 34994911391, 34735175620, 34474913621, 34214127980, 33952815330,
  33690972253, 33428595283, 33165680899, 32902219340, 32638213177, 32373658730, 32108552273, 31842889998, 31576661583, 31309869587,
  31042510046, 30774578904, 30506072053, 30236985318, 29967314455, 29697055149, 29426196085, 29154739736, 28882681564, 28610016951,
  28336741196, 28062849518, 27788424823, 27513535489, 27238000177, 26961828500, 26685000179, 26407509714, 26129366892, 25850550625,
  25571055119, 25290969492, 25010192550, 24728718113, 24446539905, 24163651489, 23880046309, 23595717687, 23310675921, 23024896849,
  22738373349, 22451098105, 22163081671, 21874298368, 21584740405, 21294418491, 21003305688, 20711451189, 20418808135, 20125348270,
  19831062589, 19535941815, 19239976451, 18943177607, 18645514371, 18346976463, 18047553341, 17747234126, 17446030128, 17143907334,
  16840853888, 16536857601, 16231940215, 15926072579, 15619189311, 15311330960, 15002471052, 14692572473, 14381661083, 14069676721,
  13756654811, 13442520957, 13127296361, 12810952231, 12493467744, 12174826991, 11855005698, 11533978387, 11211726162, 10888225388,
  10563451565, 10237380969, 9909981290, 9581248490, 9251127239, 8919585708, 8586590339, 8252105398, 7916092690, 7578512435,
  7239321079, 6898473196, 6555919447, 6211618385, 5865498148, 5517496936, 5167547721, 4815576982, 4461504029, 4105240436,
  3746687642, 3385740087, 3022266676, 2656126445, 2287157290, 1915169627, 1539940934, 1161199551, 778613699, 391762913,
  0]

private def c169_out : List Nat :=
[0, 331893908, 663128144, 993702354, 1323616186, 1652869290, 1981461319, 2309391926, 2636660768, 2963267503,
  3289211792, 3614493297, 3939111682, 4263066614, 4586357761, 4908984794, 5230947384, 5552245206, 5872877936, 6192845252,
  6512146834, 6830782364, 7148751526, 7466054005, 7782689489, 8098657667, 8413958230, 8728590871, 9042555285, 9355851169,
  9668478221, 9980436141, 10291724631, 10602343395, 10912292138, 11221570568, 11530178394, 11838115326, 12145381076, 12451975359,
  12757897891, 13063148389, 13367726572, 13671632161, 13974864878, 14277424448, 14579310596, 14880523049, 15181061537, 15480925790,
  15780115540, 16078630521, 16376470468, 16673635118, 16970124210, 17265937483, 17561074679, 17855535541, 18149319814, 18442427243,
  18734857577, 19026610564, 19317685955, 19608083501, 19897802957, 20186844077, 20475206617, 20762890335, 21049894991, 21336220345,
  21621866159, 21906832197, 22191118224, 22474724006, 22757649310, 23039893906, 23321457564, 23602340055, 23882541153, 24162060632,
  24440898268, 24719053838, 24996527120, 25273317894, 25549425941, 25824851044, 26099592986, 26373651551, 26647026526, 26919717699,
  27191724858, 27463047793, 27733686295, 28003640156, 28272909170, 28541493132, 28809391838, 29076605086, 29343132673, 29608974400,
  29874130067, 30138599476, 30402382431, 30665478736, 30927888196, 31189610618, 31450645810, 31710993581, 31970653741, 32229626101,
  32487910474, 32745506673, 33002414513, 33258633809, 33514164379, 33769006040, 34023158611, 34276621912, 34529395765, 34781479991,
  35032874414, 35283578858, 35533593148, 35782917111, 36031550575, 36279493367, 36526745318, 36773306258, 37019176018, 37264354431,
  37508841330, 37752636550, 37995739926, 38238151295, 38479870495, 38720897363, 38961231740, 39200873465, 39439822380, 39678078327,
  39915641150, 40152510692, 40388686798, 40624169315, 40858958089, 41093052968, 41326453801, 41559160437, 41791172727, 42022490522,
  42253113675, 42483042038, 42712275465, 42940813811, 43168656932, 43395804685, 43622256926, 43848013514, 44073074308, 44297439167,
  44521107952, 44744080525, 44966356748, 45187936484, 45408819596, 45629005950, 45848495411, 46067287844, 46285383117, 46502781098,
  46719481655, 46935484657, 47150789975, 47365397479, 47579307040, 47792518531, 48005031825, 48216846795, 48427963316, 48638381263,
  48848100512, 49057120939, 49265442422, 49473064839, 49679988068, 49886211989, 50091736482, 50296561428, 50500686709, 50704112206,
  50906837803, 51108863383, 51310188830, 51510814030, 51710738867, 51909963229, 52108487002, 52306310073, 52503432331, 52699853665,
  52895573965, 53090593120, 53284911022, 53478527562, 53671442633, 53863656127, 54055167938, 54245977960, 54436086088, 54625492217,
  54814196243, 55002198063, 55189497574, 55376094675, 55561989263, 55747181238, 55931670500, 56115456950, 56298540488, 56480921016,
  56662598437, 56843572653, 57023843568, 57203411087, 57382275113, 57560435553, 57737892312, 57914645297, 58090694415, 58266039574,
  58440680682, 58614617648, 58787850381, 58960378792, 59132202791, 59303322290, 59473737201, 59643447436, 59812452907, 59980753529,
  60148349215, 60315239880, 60481425440, 60646905810, 60811680906, 60975750645, 61139114945, 61301773723, 61463726898, 61624974389,
  61785516115, 61945351996, 62104481953, 62262905906, 62420623777, 62577635488, 62733940961, 62889540118, 63044432883, 63198619180,
  63352098933, 63504872066, 63656938505, 63808298174, 63958951000, 64108896909, 64258135827, 64406667680, 64554492397, 64701609904,
  64848020130, 64993723002, 65138718449, 65283006400, 65426586784, 65569459531, 65711624570, 65853081830, 65993831243, 66133872738,
  66273206247, 66411831700, 66549749029, 66686958165, 66823459041, 66959251588, 67094335739, 67228711427, 67362378585, 67495337146,
  67627587043, 67759128211, 67889960583, 68020084094, 68149498679, 68278204273, 68406200812, 68533488231, 68660066466, 68785935453,
  68911095130, 69035545433, 69159286300, 69282317668, 69404639476, 69526251662, 69647154165, 69767346924, 69886829878, 70005602968,
  70123666134, 70241019317, 70357662458, 70473595499, 70588818382, 70703331049, 70817133443, 70930225508, 71042607187, 71154278424,
  71265239165, 71375489354, 71485028937, 71593857861, 71701976072, 71809383516, 71916080142, 72022065898, 72127340732, 72231904593,
  72335757431, 72438899196, 72541329838, 72643049308, 72744057559, 72844354542, 72943940209, 73042814514, 73140977411, 73238428853,
  73335168795, 73431197193, 73526514002, 73621119178, 73715012678, 73808194458, 73900664477, 73992422692, 74083469062, 74173803547,
  74263426105, 74352336697, 74440535283, 74528021823, 74614796279, 74700858613, 74786208787, 74870846763, 74954772504, 75037985974,
  75120487135, 75202275952, 75283352389, 75363716411, 75443367982, 75522307067, 75600533632, 75678047642, 75754849063, 75830937861,
  75906314001, 75980977450, 76054928174, 76128166140, 76200691314, 76272503662, 76343603151, 76413989747, 76483663416, 76552624124,
  76620871837, 76688406520, 76755228139, 76821336659, 76886732044, 76951414259, 77015383268, 77078639034, 77141181519, 77203010685,
  77264126494, 77324528906, 77384217881, 77443193377, 77501455352, 77559003762, 77615838563, 77671959709, 77727367153, 77782060848,
  77836040747, 77889306801, 77941858962, 77993697180, 78044821407, 78095231593, 78144927688, 78193909643, 78242177408, 78289730934,
  78336570172, 78382695074, 78428105591, 78472801675, 78516783279, 78560050356, 78602602859, 78644440743, 78685563963, 78725972475,
  78765666236, 78804645203, 78842909335, 78880458592, 78917292933, 78953412320, 78988816716, 79023506084, 79057480388, 79090739595,
  79123283671, 79155112585, 79186226305, 79216624803, 79246308050, 79275276019, 79303528684, 79331066021, 79357888007, 79383994620,
  79409385840, 79434061647, 79458022025, 79481266956, 79503796426, 79525610421, 79546708929, 79567091938, 79586759439, 79605711423,
  79623947882, 79641468811, 79658274204, 79674364058, 79689738370, 79704397138, 79718340361, 79731568040, 79744080176, 79755876772,
  79766957830, 79777323355, 79786973351, 79795907823, 79804126778, 79811630223, 79818418164, 79824490610, 79829847570, 79834489051,
  79838415063, 79841625616, 79844120719, 79845900381, 79846964612, 79847313422, 79846946820, 79845864815, 79844067417, 79841554634,
  79838326474, 79834382944, 79829724051, 79824349801, 79818260199, 79811455250, 79803934956, 79795699319, 79786748339, 79777082016,
  79766700346, 79755603325, 79743790946, 79731263201, 79718020080, 79704061569, 79689387653, 79673998313, 79657893529, 79641073276,
  79623537527, 79605286251, 79586319414, 79566636978, 79546238900, 79525125134, 79503295629, 79480750328, 79457489171, 79433512091,
  79408819015, 79383409866, 79357284559, 79330443003, 79302885099, 79274610742, 79245619817, 79215912202, 79185487766, 79154346367,
  79122487854, 79089912064, 79056618823, 79022607944, 78987879226, 78952432481, 78916267535, 78879384228, 78841782412, 78803461951,
  78764422721, 78724664614, 78684187530, 78642991380, 78601076087, 78558441584, 78515087815, 78471014733, 78426222303, 78380710499,
  78334479303, 78287528707, 78239858712, 78191469328, 78142360572, 78092532471, 78041985057, 77990718371, 77938732462, 77886027384,
  77832603199, 77778459975, 77723597786, 77668016711, 77611716836, 77554698252, 77496961055, 77438505346, 77379331230, 77319438816,
  77258828217, 77197499550, 77135452936, 77072688499, 77009206366, 76945006669, 76880089552, 76814455160, 76748103638, 76681035134,
  76613249795, 76544747769, 76475529204, 76405594249, 76334943055, 76263575773, 76191492553, 76118693543, 76045178889, 75970948736,
  75896003225, 75820342497, 75743966689, 75666875936, 75589070367, 75510550111, 75431315291, 75351366026, 75270702431, 75189324617,
  75107232691, 75024426755, 74940906906, 74856673235, 74771725824, 74686064750, 74599690083, 74512601885, 74424800209, 74336285101,
  74247056597, 74157114726, 74066459505, 73975090943, 73883009037, 73790213776, 73696705137, 73602483085, 73507547572, 73411898538,
  73315535909, 73218459600, 73120669508, 73022165519, 72922947501, 72823015308, 72722368776, 72621007724, 72518931955, 72416141252,
  72312635378, 72208414078, 72103477075, 71997824070, 71891454743, 71784368749, 71676565720, 71568045263, 71458806959, 71348850359,
  71238174986, 71126780333, 71014665862, 70901831000, 70788275140, 70673997638, 70558997813, 70443274942, 70326828261, 70209656959,
  70091760177, 69973137006, 69853786482, 69733707583, 69612899225, 69491360257, 69369089456, 69246085519, 69122347058, 68997872588,
  68872660520, 68746709144, 68620016612, 68492580912, 68364403627, 68235486377, 68105830695, 67975437990, 67844309712, 67712447284,
  67579852657, 67446526740, 67312470912, 67177686525, 67042174905, 66905937352, 66768975140, 66631289517, 66492881704, 66353752860,
  66213904153, 66073336725, 65932051689, 65790050133, 65647333117, 65503901636, 65359756695, 65214899272, 65069330316, 64923050749,
  64776061425, 64628363210, 64479956940, 64330843422, 64181023434, 64030497726, 63879267017, 63727331997, 63574693284, 63421351508,
  63267307268, 63112561133, 62957113639, 62800965292, 62644117085, 62486570410, 62328325577, 62169382952, 62009742779, 61849405267,
  61688370682, 61526639164, 61364210817, 61201086273, 61037265561, 60872748673, 60707535565, 60541626153, 60375020316, 60207717895,
  60039718791, 59871022764, 59701629533, 59531538776, 59360750234, 59189263498, 59017078116, 58844193701, 58670609710, 58496325893,
  58321341726, 58145656519, 57969269534, 57792179982, 57614387023, 57435889887, 57256687626, 57076779237, 56896163660, 56714839778,
  56532806546, 56350062725, 56166607013, 55982438043, 55797554585, 55611955244, 55425638247, 55238602070, 55050845043, 54862365285,
  54673161079, 54483230364, 54292571298, 54101181612, 53909059175, 53716201699, 53522606785, 53328271955, 53133194601, 52937371981,
  52740801257, 52543479468, 52345403525, 52146570217, 51946976161, 51746617970, 51545491951, 51343594242, 51140920807, 50937467423,
  50733229664, 50528202896, 50322382255, 50115762636, 49908338673, 49700104786, 49491055004, 49281183024, 49070482185, 48858945429,
  48646565264, 48433333717, 48219242281, 48004281874, 47788442692, 47571714155, 47354084786, 47135542054, 46916072186, 46695659883,
  46474287973, 46251936898, 46028583387, 45804840334, 45580767579, 45356392368, 45131620280, 44906449512, 44680873975, 44454896094,
  44228514010, 44001725843, 43774529692, 43546919250, 43318896968, 43090460886, 42861609021, 42632339372, 42402645394, 42172520456,
  41941971602, 41711005957, 41479602911, 41247755605, 41015480587, 40782770964, 40549629276, 40316077213, 40082078999, 39847627490,
  39612725177, 39377379489, 39141578220, 38905318940, 38668599180, 38431416463, 38193768270, 37955657154, 37717080567, 37478030755,
  37238505062, 36998506076, 36758031108, 36517088078, 36275663605, 36033738701, 35791321306, 35548408536, 35305091083, 35061194644,
  34816799502, 34571902643, 34326501010, 34080591506, 33834170989, 33587236274, 33339784131, 33091805383, 32843302613, 32594272450,
  32344711473, 32094616212, 31843983143, 31592802501, 31341076854, 31088802517, 30835975761, 30582592774, 30328643229, 30074129682,
  29819048164, 29563394616, 29307164925, 29050354911, 28792960327, 28534976851, 28276393165, 28017211737, 27757428024, 27497037402,
  27236035166, 26974416530, 26712264394, 26449647130, 26186383395, 25922482795, 25657925046, 25392704641, 25126831361, 24860284112,
  24593057094, 24325239417, 24056729881, 23787522300, 23517610389, 23246987705, 22975647683, 22703583639, 22430805862, 22157290182,
  21883029469, 21608016398, 21332261515, 21055739130, 20778441444, 20500379156, 20221525318, 19941929112, 19661543669, 19380340722,
  19098311255, 18815445978, 18531735382, 18247190565, 17961780603, 17675495201, 17388323804, 17100255518, 16811301639, 16521428137,
  16230623140, 15938874443, 15646203770, 15352581952, 15057943588, 14762329206, 14465712312, 14168055771, 13869385418, 13569641070,
  13268858126, 12966962164, 12663974358, 12359865887, 12054615898, 11748208449, 11440619232, 11131822734, 10821800019, 10510527412,
  10197980370, 9884135122, 9568959309, 9252448841, 8934548330, 8615225886, 8294447885, 7972178521, 7648379522, 7323011023,
  6996029376, 6667389053, 6337040602, 6004942451, 5671022597, 5335219082, 4997464699, 4657685722, 4315801225, 3971722507,
  3625350682, 3276579798, 2925278283, 2571304576, 2214495806, 1854661365, 1491577299, 1124969800, 754503507, 379750792,
  0]

private def c170_m0 : List Nat :=
[0, 290010903, 579417553, 868219891, 1156417858, 1444011397, 1731000449, 2017384956, 2303164861, 2588340107,
  2872910636, 3156876390, 3440237313, 3722993348, 4005144438, 4286690526, 4567631556, 4847967472, 5127698218, 5406823738,
  5685343976, 5963258877, 6240568385, 6517272445, 6793371002, 7068864001, 7343751388, 7618033108, 7891709106, 8164779329,
  8437243722, 8709102232, 8980354805, 9251001388, 9521041928, 9790476371, 10059304665, 10327526757, 10595142595, 10862152126,
  11128555298, 11394352060, 11659542359, 11924126145, 12188103365, 12451473969, 12714237906, 12976395125, 13237945576, 13498889209,
  13759225973, 14018955818, 14278078695, 14536594554, 14794503346, 15051805022, 15308499533, 15564586831, 15820066867, 16074939593,
  16329204960, 16582862921, 16835913428, 17088356434, 17340191892, 17591419755, 17842039976, 18092052508, 18341457305, 18590254321,
  18838443510, 19086024827, 19332998225, 19579363660, 19825121086, 20070270459, 20314811734, 20558744866, 20802069812, 21044786527,
  21286894967, 21528395089, 21769286849, 22009570204, 22249245111, 22488311528, 22726769411, 22964618719, 23201859409, 23438491439,
  23674514767, 23909929351, 24144735150, 24378932123, 24612520229, 24845499426, 25077869675, 25309630934, 25540783163, 25771326322,
  26001260371, 26230585270, 26459300979, 26687407458, 26914904669, 27141792571, 27368071126, 27593740295, 27818800038, 28043250317,
  28267091094, 28490322330, 28712943986, 28934956024, 29156358406, 29377151094, 29597334050, 29816907236, 30035870614, 30254224147,
  30471967797, 30689101527, 30905625300, 31121539078, 31336842825, 31551536503, 31765620076, 31979093507, 32191956759, 32404209796,
  32615852581, 32826885079, 33037307253, 33247119067, 33456320486, 33664911474, 33872891995, 34080262014, 34287021495, 34493170404,
  34698708706, 34903636365, 35107953347, 35311659618, 35514755143, 35717239888, 35919113819, 36120376903, 36321029105, 36521070393,
  36720500733, 36919320092, 37117528437, 37315125735, 37512111954, 37708487062, 37904251026, 38099403815, 38293945397, 38487875741,
  38681194816, 38873902591, 39065999035, 39257484118, 39448357809, 39638620079, 39828270898, 40017310236, 40205738064, 40393554354,
  40580759076, 40767352203, 40953333706, 41138703558, 41323461731, 41507608197, 41691142930, 41874065903, 42056377090, 42238076465,
  42419164002, 42599639676, 42779503461, 42958755333, 43137395267, 43315423239, 43492839225, 43669643202, 43845835146, 44021415035,
  44196382846, 44370738556, 44544482144, 44717613589, 44890132869, 45062039963, 45233334850, 45404017511, 45574087925, 45743546074,
  45912391937, 46080625497, 46248246734, 46415255631, 46581652169, 46747436331, 46912608100, 47077167460, 47241114394, 47404448885,
  47567170918, 47729280478, 47890777549, 48051662117, 48211934167, 48371593686, 48530640659, 48689075073, 48846896915, 49004106171,
  49160702830, 49316686879, 49472058306, 49626817100, 49780963249, 49934496742, 50087417568, 50239725717, 50391421178, 50542503942,
  50692973998, 50842831338, 50992075951, 51140707829, 51288726963, 51436133345, 51582926965, 51729107816, 51874675889, 52019631177,
  52163973672, 52307703366, 52450820252, 52593324322, 52735215569, 52876493986, 53017159566, 53157212301, 53296652185, 53435479210,
  53573693370, 53711294658, 53848283066, 53984658588, 54120421217, 54255570945, 54390107765, 54524031670, 54657342652, 54790040703,
  54922125815, 55053597980, 55184457190, 55314703436, 55444336709, 55573357000, 55701764299, 55829558596, 55956739880, 56083308140,
  56209263365, 56334605543, 56459334660, 56583450704, 56706953660, 56829843514, 56952120250, 57073783853, 57194834306, 57315271592,
  57435095694, 57554306595, 57672904278, 57790888725, 57908259917, 58025017837, 58141162467, 58256693789, 58371611784, 58485916435,
  58599607724, 58712685633, 58825150145, 58937001242, 59048238908, 59158863125, 59268873878, 59378271150, 59487054925, 59595225189,
  59702781927, 59809725124, 59916054767, 60021770842, 60126873337, 60231362240, 60335237539, 60438499223, 60541147283, 60643181708,
  60744602490, 60845409621, 60945603094, 61045182902, 61144149039, 61242501500, 61340240281, 61437365378, 61533876789, 61629774512,
  61725058546, 61819728891, 61913785547, 62007228516, 62100057801, 62192273405, 62283875332, 62374863587, 62465238177, 62554999108,
  62644146388, 62732680025, 62820600030, 62907906413, 62994599185, 63080678358, 63166143946, 63250995963, 63335234424, 63418859345,
  63501870742, 63584268633, 63666053037, 63747223972, 63827781460, 63907725521, 63987056176, 64065773449, 64143877363, 64221367942,
  64298245212, 64374509198, 64450159926, 64525197424, 64599621720, 64673432843, 64746630822, 64819215687, 64891187469, 64962546200,
  65033291911, 65103424636, 65172944408, 65241851261, 65310145229, 65377826347, 65444894651, 65511350176, 65577192959, 65642423037,
  65707040447, 65771045227, 65834437414, 65897217046, 65959384162, 66020938800, 66081880999, 66142210797, 66201928233, 66261033347,
  66319526177, 66377406761, 66434675139, 66491331349, 66547375429, 66602807418, 66657627354, 66711835274, 66765431216, 66818415216,
  66870787311, 66922547537, 66973695928, 67024232520, 67074157346, 67123470439, 67172171832, 67220261556, 67267739642, 67314606119,
  67360861015, 67406504358, 67451536173, 67495956486, 67539765319, 67582962694, 67625548632, 67667523151, 67708886268, 67749637999,
  67789778356, 67829307351, 67868224994, 67906531291, 67944226247, 67981309864, 68017782143, 68053643080, 68088892670, 68123530905,
  68157557774, 68190973262, 68223777352, 68255970023, 68287551250, 68318521005, 68348879256, 68378625966, 68407761095, 68436284599,
  68464196428, 68491496528, 68518184839, 68544261297, 68569725831, 68594578366, 68618818819, 68642447101, 68665463117, 68687866763,
  68709657929, 68730836496, 68751402336, 68771355311, 68790695294, 68809422166, 68827535819, 68845036158, 68861923095, 68878196552,
  68893856459, 68908902754, 68923335382, 68937154297, 68950359460, 68962950840, 68974928413, 68986292161, 68997042075, 69007178153,
  69016700397, 69025608818, 69033903432, 69041584263, 69048651339, 69055104694, 69060944369, 69066170411, 69070782871, 69074781807,
  69078167283, 69080939367, 69083098132, 69084643656, 69085576022, 69085895317, 69085601632, 69084695062, 69083175707, 69081043671,
  69078299060, 69074941986, 69070972562, 69066390907, 69061197141, 69055391389, 69048973779, 69041944441, 69034303508, 69026051114,
  69017187401, 69007712508, 68997626578, 68986929756, 68975622188, 68963704022, 68951175408, 68938036498, 68924287445, 68909928403,
  68894959528, 68879380976, 68863192904, 68846395470, 68828988832, 68810973150, 68792348582, 68773115289, 68753273429, 68732823163,
  68711764649, 68690098046, 68667823512, 68644941205, 68621451282, 68597353898, 68572649209, 68547337368, 68521418528, 68494892839,
  68467760451, 68440021510, 68411676163, 68382724552, 68353166822, 68323003121, 68292233592, 68260858377, 68228877615, 68196291440,
  68163099983, 68129303371, 68094901728, 68059895176, 68024283833, 67988067812, 67951247222, 67913822166, 67875792742, 67837159044,
  67797921160, 67758079173, 67717633160, 67676583191, 67634929331, 67592671639, 67549810167, 67506344961, 67462276060, 67417603497,
  67372327300, 67326447487, 67279964069, 67232877050, 67185186424, 67136892178, 67087994289, 67038492726, 66988387448, 66937678405,
  66886365537, 66834448775, 66781928038, 66728803235, 66675074265, 66620741016, 66565803363, 66510261169, 66454114287, 66397362554,
  66340005797, 66282043827, 66223476444, 66164303431, 66104524558, 66044139579, 65983148233, 65921550243, 65859345315, 65796533138,
  65733113382, 65669085701, 65604449728, 65539205077, 65473351342, 65406888096, 65339814891, 65272131255, 65203836693, 65134930684,
  65065412684, 64995282120, 64924538391, 64853180869, 64781208893, 64708621773, 64635418783, 64561599163, 64487162115, 64412106802,
  64336432346, 64260137824, 64183222266, 64105684652, 64027523908, 63948738901, 63869328436, 63789291249, 63708625998, 63627331259,
  63545405512, 63462847128, 63379654346, 63295828617, 63211371373, 63126284389, 63040569590, 62954228335, 62867261964, 62779671773,
  62691459064, 62602625122, 62513171212, 62423098582, 62332408434, 62241101977, 62149180403, 62056644885, 61963496576, 61869736585,
  61775365975, 61680385845, 61584797328, 61488601429, 61391799109, 61294391418, 61196379362, 61097763953, 60998546327, 60898727402,
  60798308048, 60697289146, 60595671614, 60493456294, 60390644008, 60287235559, 60183231730, 60078633286, 59973441001, 59867655630,
  59761277878, 59654308431, 59546747985, 59438597217, 59329856846, 59220527508, 59110609724, 59000104058, 58889011055, 58777331788,
  58665066301, 58552215109, 58438778705, 58324757563, 58210152135, 58094962852, 57979190124, 57862834339, 57745895829, 57628374939,
  57510271993, 57391587292, 57272321116, 57152473721, 57032045306, 56911036082, 56789446238, 56667275940, 56544525330, 56421194490,
  56297283515, 56172792476, 56047721421, 55922070372, 55795839328, 55669028261, 55541637120, 55413665786, 55285114155, 55155982099,
  55026269461, 54895976060, 54765101685, 54633646616, 54501611532, 54368996043, 54235799816, 54102022402, 53967663322, 53832722157,
  53697198366, 53561091378, 53424401149, 53287127040, 53149268380, 53010824464, 52871794554, 52732177877, 52591973625, 52451181057,
  52309799293, 52167827416, 52025264471, 51882109572, 51738361686, 51594019741, 51449082734, 51303549508, 51157419204, 51010690692,
  50863362682, 50715433838, 50566902778, 50417768072, 50268028364, 50117682124, 49966727769, 49815163665, 49662988123, 49510199531,
  49356796085, 49202775922, 49048137119, 48892877892, 48736996295, 48580490010, 48423356970, 48265594964, 48107201577, 47948174559,
  47788511320, 47628209493, 47467266287, 47305679052, 47143444985, 46980561176, 46817024638, 46652832259, 46487980795, 46322466911,
  46156287150, 45989437933, 45821915561, 45653716168, 45484835884, 45315270538, 45145015796, 44974067151, 44802419912, 44630069191,
  44457009893, 44283236697, 44108744046, 43933526124, 43757576905, 43580889975, 43403458592, 43225275661, 43046333693, 42866624767,
  42686140488, 42504871927, 42322809586, 42139943249, 41956261926, 41771753734, 41586405739, 41400203765, 41213132110, 41025173191,
  40836307013, 40646509512, 40456324210, 40265749367, 40074844822, 39883637821, 39692033942, 39500031383, 39307624056, 39114814385,
  38921600511, 38727980553, 38533952612, 38339510379, 38144656306, 37949388433, 37753704777, 37557603337, 37361077568, 37164120840,
  36966740195, 36768942760, 36570707924, 36372028828, 36172922019, 35973380606, 35773407127, 35573023273, 35372193268, 35170909968,
  34969175865, 34766998386, 34564365326, 34361274255, 34157722705, 33953708198, 33749228214, 33544285307, 33338876929, 33132995326,
  32926637842, 32719807065, 32512500306, 32304725486, 32096469222, 31887712528, 31678463342, 31468718781, 31258569537, 31047841307,
  30836614375, 30624885725, 30412652302, 30199911007, 29986658699, 29772892193, 29558608260, 29343797721, 29128463161, 28912601208,
  28696208441, 28479281389, 28261816530, 28043804097, 27825246659, 27606140532, 27386481985, 27166267207, 26945485871, 26724140533,
  26502227225, 26279741886, 26056680404, 25833038600, 25608812225, 25383996959, 25158581483, 24932568265, 24705952762, 24478730350,
  24250896324, 24022445897, 23793461970, 23564012916, 23333917390, 23103185000, 22871795460, 22639743264, 22407038193, 22173659153,
  21939600344, 21704950876, 21469609550, 21233570178, 20996826477, 20759372002, 20521200190, 20282304355, 20042694788, 19802347318,
  19561254814, 19319409952, 19076823278, 18833469103, 18589339627, 18344445548, 18098759919, 17852331923, 17605114690, 17357079953,
  17108218695, 16858521627, 16607979241, 16356602634, 16104360882, 15851243690, 15597240503, 15342340426, 15086554756, 14829849463,
  14572212675, 14313632187, 14054129723, 13793676114, 13532205959, 13269759786, 13006311102, 12741822770, 12476320627, 12209744488,
  11942129753, 11673402001, 11403582404, 11132642143, 10860560363, 10587321123, 10312900115, 10037271826, 9760417320, 9482312922,
  9202934089, 8922257051, 8640249447, 8356907188, 8072174886, 7786020652, 7498410860, 7209309706, 6918678916, 6626478626,
  6332665188, 6037193074, 5740012833, 5441082892, 5140331247, 4837695942, 4533109769, 4226499002, 3917782715, 3606872207,
  3293668591, 2978065916, 2659932611, 2339127113, 2015486552, 1688820320, 1358904463, 1025465173, 688167089, 346582583,
  0]

private def c170_out : List Nat :=
[0, 287728093, 574854819, 861380141, 1147304023, 1432626429, 1717347323, 2001466668, 2284984429, 2567900570,
  2850215055, 3131927849, 3413038916, 3693548220, 3973455727, 4252761401, 4531465207, 4809567110, 5087067075, 5363965067,
  5640261052, 5915954995, 6191046861, 6465536616, 6739424226, 7012709657, 7285392874, 7557473844, 7828952533, 8099828907,
  8370102933, 8639774577, 8908843806, 9177310587, 9445174887, 9712436672, 9979095910, 10245152568, 10510606614, 10775458015,
  11039706739, 11303352753, 11566396026, 11828836525, 12090674219, 12351909076, 12612541065, 12872570154, 13131996312, 13390819507,
  13649039709, 13906656886, 14163671008, 14420082045, 14675889966, 14931094740, 15185696338, 15439694729, 15693089883, 15945881771,
  16198070363, 16449655630, 16700637542, 16951016070, 17200791185, 17449962858, 17698531060, 17946495762, 18193856936, 18440614554,
  18686768588, 18932319009, 19177265790, 19421608902, 19665348318, 19908484011, 20151015953, 20392944117, 20634268476, 20874989003,
  21115105671, 21354618453, 21593527323, 21831832254, 22069533220, 22306630195, 22543123153, 22779012068, 23014296914, 23248977666,
  23483054297, 23716526783, 23949395098, 24181659217, 24413319115, 24644374767, 24874826148, 25104673234, 25333915999, 25562554419,
  25790588470, 26018018127, 26244843366, 26471064163, 26696680493, 26921692333, 27146099658, 27369902444, 27593100668, 27815694306,
  28037683333, 28259067726, 28479847462, 28700022517, 28919592867, 29138558488, 29356919357, 29574675451, 29791826746, 30008373218,
  30224314845, 30439651602, 30654383467, 30868510416, 31082032426, 31294949474, 31507261537, 31718968592, 31930070615, 32140567584,
  32350459475, 32559746266, 32768427934, 32976504456, 33183975809, 33390841971, 33597102919, 33802758630, 34007809082, 34212254252,
  34416094119, 34619328659, 34821957851, 35023981673, 35225400102, 35426213117, 35626420696, 35826022817, 36025019459, 36223410600,
  36421196219, 36618376294, 36814950804, 37010919728, 37206283046, 37401040736, 37595192778, 37788739152, 37981679837, 38174014813,
  38365744060, 38556867558, 38747385287, 38937297227, 39126603360, 39315303666, 39503398126, 39690886721, 39877769432, 40064046241,
  40249717130, 40434782081, 40619241075, 40803094095, 40986341124, 41168982144, 41351017138, 41532446090, 41713268982, 41893485799,
  42073096524, 42252101141, 42430499634, 42608291988, 42785478188, 42962058219, 43138032065, 43313399713, 43488161148, 43662316356,
  43835865323, 44008808036, 44181144482, 44352874647, 44523998519, 44694516086, 44864427335, 45033732254, 45202430831, 45370523055,
  45538008915, 45704888400, 45871161500, 46036828204, 46201888502, 46366342384, 46530189840, 46693430861, 46856065439, 47018093564,
  47179515228, 47340330422, 47500539139, 47660141371, 47819137110, 47977526349, 48135309081, 48292485299, 48449054997, 48605018169,
  48760374808, 48915124909, 49069268465, 49222805472, 49375735924, 49528059817, 49679777145, 49830887904, 49981392089, 50131289697,
  50280580723, 50429265163, 50577343014, 50724814272, 50871678933, 51017936995, 51163588454, 51308633307, 51453071550, 51596903182,
  51740128199, 51882746598, 52024758377, 52166163533, 52306962064, 52447153967, 52586739239, 52725717877, 52864089879, 53001855243,
  53139013965, 53275566043, 53411511474, 53546850254, 53681582381, 53815707851, 53949226660, 54082138805, 54214444282, 54346143087,
  54477235215, 54607720661, 54737599421, 54866871488, 54995536858, 55123595523, 55251047477, 55377892713, 55504131224, 55629763001,
  55754788035, 55879206317, 56003017837, 56126222584, 56248820546, 56370811711, 56492196066, 56612973597, 56733144290, 56852708130,
  56971665103, 57090015193, 57207758385, 57324894662, 57441424009, 57557346409, 57672661845, 57787370302, 57901471762, 58014966209,
  58127853626, 58240133997, 58351807306, 58462873536, 58573332671, 58683184696, 58792429595, 58901067353, 59009097955, 59116521386,
  59223337632, 59329546679, 59435148514, 59540143124, 59644530497, 59748310621, 59851483484, 59954049076, 60056007386, 60157358405,
  60258102124, 60358238534, 60457767628, 60556689399, 60655003840, 60752710946, 60849810712, 60946303134, 61042188208, 61137465931,
  61232136302, 61326199319, 61419654982, 61512503292, 61604744250, 61696377858, 61787404118, 61877823035, 61967634612, 62056838855,
  62145435771, 62233425366, 62320807648, 62407582625, 62493750307, 62579310705, 62664263829, 62748609691, 62832348304, 62915479682,
  62998003839, 63079920790, 63161230551, 63241933138, 63322028570, 63401516864, 63480398040, 63558672117, 63636339116, 63713399058,
  63789851964, 63865697858, 63940936763, 64015568703, 64089593702, 64163011786, 64235822980, 64308027312, 64379624808, 64450615496,
  64520999405, 64590776564, 64659947002, 64728510749, 64796467835, 64863818291, 64930562149, 64996699440, 65062230197, 65127154452,
  65191472237, 65255183586, 65318288532, 65380787108, 65442679348, 65503965286, 65564644956, 65624718391, 65684185625, 65743046693,
  65801301628, 65858950463, 65915993233, 65972429971, 66028260710, 66083485482, 66138104321, 66192117258, 66245524326, 66298325555,
  66350520977, 66402110621, 66453094517, 66503472694, 66553245180, 66602412002, 66650973186, 66698928758, 66746278742, 66793023162,
  66839162040, 66884695396, 66929623251, 66973945623, 67017662528, 67060773982, 67103279999, 67145180591, 67186475769, 67227165541,
  67267249913, 67306728891, 67345602476, 67383870669, 67421533468, 67458590868, 67495042862, 67530889441, 67566130592, 67600766299,
  67634796544, 67668221306, 67701040560, 67733254277, 67764862426, 67795864971, 67826261872, 67856053086, 67885238565, 67913818256,
  67941792103, 67969160043, 67995922010, 68022077931, 68047627728, 68072571317, 68096908608, 68120639505, 68143763903, 68166281692,
  68188192753, 68209496959, 68230194174, 68250284252, 68269767058, 68288642464, 68306910354, 68324570624, 68341623178, 68358067930,
  68373904800, 68389133717, 68403754617, 68417767445, 68431172154, 68443968702, 68456157056, 68467737190, 68478709085, 68489072728,
  68498828113, 68507975240, 68516514116, 68524444753, 68531767171, 68538481394, 68544587453, 68550085383, 68554975226, 68559257030,
  68562930848, 68565996738, 68568454763, 68570304989, 68571547489, 68572182339, 68572209619, 68571629414, 68570441813, 68568646908,
  68566244795, 68563235574, 68559619348, 68555396223, 68550566309, 68545129720, 68539086572, 68532436984, 68525181077, 68517318974,
  68508850804, 68499776697, 68490096782, 68479811193, 68468920065, 68457423534, 68445321738, 68432614817, 68419302912, 68405386165,
  68390864720, 68375738721, 68360008313, 68343673642, 68326734855, 68309192098, 68291045518, 68272295263, 68252941480, 68232984316,
  68212423918, 68191260432, 68169494004, 68147124779, 68124152902, 68100578516, 68076401764, 68051622787, 68026241724, 68000258714,
  67973673894, 67946487398, 67918699359, 67890309908, 67861319176, 67831727298, 67801534406, 67770740628, 67739346090, 67707350914,
  67674755218, 67641559117, 67607762721, 67573366140, 67538369479, 67502772838, 67466576313, 67429779995, 67392383970, 67354388317,
  67315793112, 67276598425, 67236804319, 67196410853, 67155418078, 67113826041, 67071634780, 67028844329, 66985454713, 66941465953,
  66896878063, 66851691049, 66805904909, 66759519633, 66712535203, 66664951593, 66616768767, 66567986681, 66518605281, 66468624504,
  66418044277, 66366864518, 66315085133, 66262706018, 66209727059, 66156148131, 66101969096, 66047189805, 65991810097, 65935829797,
  65879248718, 65822066659, 65764283406, 65705898730, 65646912387, 65587324120, 65527133653, 65466340697, 65404944945, 65342946073,
  65280343740, 65217137584, 65153327227, 65088912270, 65023892294, 64958266859, 64892035504, 64825197745, 64757753073, 64689700956,
  64621040835, 64551772126, 64481894215, 64411406460, 64340308189, 64268598698, 64196277249, 64123343069, 64049795348, 63975633236,
  63900855841, 63825462229, 63749451417, 63672822372, 63595574008, 63517705179, 63439214678, 63360101227, 63280363473, 63199999979,
  63119009212, 63037389532, 62955139165, 62872259539, 62788752065, 62704618497, 62619860738, 62534480126, 62448477979, 62361855572,
  62274614187, 62186755088, 62098279519, 62009188707, 61919483834, 61829166089, 61738236644, 61646696651, 61554547244, 61461789511,
  61368424496, 61274453277, 61179876969, 61084696558, 60988912984, 60892527280, 60795540431, 60697953431, 60599767397, 60500983228,
  60401601776, 60301623903, 60201050509, 60099882417, 59998120431, 59895765336, 59792817898, 59689278862, 59585148986, 59480429007,
  59375119613, 59269221472, 59162735263, 59055661645, 58948001320, 58839754907, 58730922910, 58621505877, 58511504335, 58400919342,
  58289750924, 58177999580, 58065665787, 57952750003, 57839252663, 57725174182, 57610514954, 57495275351, 57379455690, 57263056301,
  57146077491, 57028519546, 56910382730, 56791667284, 56672373392, 56552501250, 56432051031, 56311022887, 56189416945, 56067233272,
  55944471948, 55821133030, 55697216551, 55572722519, 55447650918, 55322001707, 55195774819, 55068970122, 54941587499, 54813626806,
  54685087874, 54555970506, 54426274479, 54296000059, 54165147912, 54033717633, 53901708877, 53769121182, 53635954054, 53502207062,
  53367879652, 53232971240, 53097481769, 52961410588, 52824757012, 52687520323, 52549699771, 52411294571, 52272303902, 52132727011,
  51992563005, 51851810955, 51710469894, 51568538924, 51426017000, 51282903038, 51139196022, 50994894785, 50849998456, 50704505892,
  50558415792, 50411726809, 50264437549, 50116546571, 49968052507, 49818953815, 49669248903, 49518936125, 49368013781, 49216480247,
  49064333708, 48911572292, 48758194064, 48604197229, 48449579830, 48294339539, 48138474278, 47981981827, 47824859759, 47667105814,
  47508717392, 47349692115, 47190027183, 47029719935, 46868767558, 46707167132, 46544915660, 46382010020, 46218446959, 46054223131,
  45889335070, 45723779187, 45557551774, 45390648954, 45223066849, 45054801279, 44885847899, 44716202193, 44545859461, 44374814806,
  44203063124, 44030599084, 43857417121, 43683511409, 43508875914, 43333504212, 43157389554, 42980524834, 42802902555, 42624514788,
  42445353129, 42265408641, 42084671816, 41903132430, 41720779485, 41537601089, 41353584300, 41168714934, 40982977281, 40796353749,
  40608824335, 40420364967, 40231517798, 40042281088, 39852714676, 39662845808, 39472580063, 39281915638, 39090846444, 38899374906,
  38707499165, 38515217341, 38322527533, 38129423434, 37935907495, 37741977755, 37547632233, 37352868927, 37157681291, 36962062696,
  36766020184, 36569560882, 36372664179, 36175323216, 35977554540, 35779351260, 35580715915, 35381670195, 35182178323, 34982233156,
  34781837186, 34580997840, 34379702913, 34177949976, 33975736559, 33773060185, 33569918334, 33366313561, 33162243316, 32957699846,
  32752680495, 32547187851, 32341219226, 32134782539, 31927864409, 31720445848, 31512534796, 31304128368, 31095317258, 30885927162,
  30676038363, 30465647846, 30254752556, 30043349394, 29831435219, 29619006847, 29406061047, 29192588642, 28978592215, 28764068395,
  28549013761, 28333424843, 28117298117, 27900623818, 27683404514, 27465636520, 27247316107, 27028439462, 26808996260, 26588989056,
  26368413881, 26147266676, 25925543328, 25703239657, 25480351415, 25256874282, 25032796939, 24808121854, 24582844484, 24356960205,
  24130464312, 23903352018, 23675706225, 23447595304, 23218837912, 22989443655, 22759392248, 22528678186, 22297311249, 22065270343,
  21832549668, 21599238334, 21365235141, 21130533902, 20895128334, 20659011992, 20422178313, 20184620612, 19946349178, 19707339841,
  19467585471, 19227078743, 18985830202, 18743814160, 18501022817, 18257466872, 18013119377, 17768029514, 17522150414, 17275453810,
  17027930686, 16779571752, 16530367499, 16280329025, 16029425406, 15777646347, 15524981293, 15271419350, 15016971814, 14761604655,
  14505306001, 14248063646, 13989899315, 13730783840, 13470651818, 13209543779, 12947433228, 12684283029, 12420119019, 12154881014,
  11888604413, 11621214794, 11352733331, 11083131203, 10812387557, 10540486451, 10267403577, 9993113421, 9717597049, 9440830785,
  9162790086, 8883451181, 8602781711, 8320777586, 8037383418, 7752567317, 7466295659, 7178532638, 6889239982, 6598377826,
  6305902522, 6011768541, 5715926433, 5418334625, 5118921113, 4817623941, 4514375901, 4209103267, 3901725113, 3592152738,
  3280287256, 2966022715, 2649227543, 2329760179, 2007457752, 1682129653, 1353551930, 1021450773, 685490822, 345244449,
  0]

private def c171_out : List Nat :=
[0, 284459661, 568323116, 851590349, 1134261344, 1416336085, 1697814556, 1978696742, 2258982627, 2538672195,
  2817765431, 3096262319, 3374162844, 3651466990, 3928174742, 4204286084, 4479801001, 4754719478, 5029041500, 5302767051,
  5575896116, 5848428680, 6120364728, 6391704245, 6662447217, 6932593628, 7202143463, 7471096708, 7739453348, 8007213368,
  8274376754, 8540943491, 8806913565, 9072286961, 9337063665, 9601243663, 9864826940, 10127813483, 10390203277, 10651996308,
  10913192562, 11173792026, 11433794685, 11693200526, 11952009535, 12210221698, 12467837002, 12724855433, 12981276978, 13237101624,
  13492329357, 13746960164, 14000994032, 14254430948, 14507270899, 14759513872, 15011159854, 15262208832, 15512660794, 15762515727,
  16011773619, 16260434457, 16508498229, 16755964922, 17002834524, 17249107023, 17494782407, 17739860664, 17984341782, 18228225749,
  18471512554, 18714202184, 18956294628, 19197789874, 19438687911, 19678988727, 19918692311, 20157798652, 20396307738, 20634219558,
  20871534101, 21108251355, 21344371310, 21579893955, 21814819279, 22049147271, 22282877920, 22516011215, 22748547146, 22980485702,
  23211826872, 23442570646, 23672717013, 23902265962, 24131217483, 24359571566, 24587328200, 24814487374, 25041049078, 25267013302,
  25492380035, 25717149267, 25941320987, 26164895185, 26387871850, 26610250972, 26832032540, 27053216543, 27273802971, 27493791814,
  27713183060, 27931976700, 28150172722, 28367771116, 28584771871, 28801174976, 29016980420, 29232188192, 29446798282, 29660810679,
  29874225371, 30087042348, 30299261599, 30510883112, 30721906877, 30932332883, 31142161118, 31351391572, 31560024233, 31768059090,
  31975496132, 32182335348, 32388576727, 32594220257, 32799265928, 33003713728, 33207563646, 33410815671, 33613469792, 33815525998,
  34016984278, 34217844620, 34418107014, 34617771449, 34816837913, 35015306396, 35213176887, 35410449375, 35607123849, 35803200299,
  35998678714, 36193559083, 36387841396, 36581525642, 36774611811, 36967099893, 37158989877, 37350281753, 37540975512, 37731071143,
  37920568636, 38109467982, 38297769171, 38485472194, 38672577041, 38859083702, 39044992169, 39230302432, 39415014483, 39599128313,
  39782643913, 39965561275, 40147880390, 40329601250, 40510723847, 40691248173, 40871174220, 41050501980, 41229231447, 41407362612,
  41584895469, 41761830011, 41938166231, 42113904122, 42289043678, 42463584892, 42637527759, 42810872272, 42983618426, 43155766215,
  43327315634, 43498266678, 43668619342, 43838373621, 44007529510, 44176087005, 44344046101, 44511406795, 44678169083, 44844332961,
  45009898426, 45174865474, 45339234103, 45503004309, 45666176090, 45828749443, 45990724366, 46152100857, 46312878914, 46473058535,
  46632639718, 46791622462, 46950006766, 47107792629, 47264980049, 47421569026, 47577559560, 47732951649, 47887745294, 48041940494,
  48195537250, 48348535561, 48500935428, 48652736851, 48803939831, 48954544368, 49104550462, 49253958115, 49402767327, 49550978100,
  49698590434, 49845604330, 49992019790, 50137836814, 50283055404, 50427675561, 50571697286, 50715120580, 50857945444, 51000171880,
  51141799889, 51282829472, 51423260629, 51563093362, 51702327671, 51840963557, 51979001021, 52116440063, 52253280684, 52389522883,
  52525166660, 52660212015, 52794658947, 52928507456, 53061757540, 53194409198, 53326462428, 53457917228, 53588773595, 53719031527,
  53848691019, 53977752069, 54106214671, 54234078821, 54361344514, 54488011743, 54614080501, 54739550782, 54864422577, 54988695877,
  55112370672, 55235446952, 55357924705, 55479803920, 55601084584, 55721766684, 55841850207, 55961335138, 56080221464, 56198509170,
  56316198240, 56433288660, 56549780415, 56665673489, 56780967866, 56895663531, 57009760468, 57123258661, 57236158095, 57348458754,
  57460160623, 57571263686, 57681767928, 57791673335, 57900979892, 58009687584, 58117796397, 58225306318, 58332217333, 58438529429,
  58544242594, 58649356815, 58753872081, 58857788381, 58961105704, 59063824040, 59165943379, 59267463712, 59368385030, 59468707326,
  59568430592, 59667554822, 59766080009, 59864006149, 59961333236, 60058061266, 60154190237, 60249720145, 60344650988, 60438982765,
  60532715476, 60625849121, 60718383701, 60810319217, 60901655672, 60992393069, 61082531412, 61172070705, 61261010954, 61349352166,
  61437094347, 61524237504, 61610781647, 61696726784, 61782072925, 61866820081, 61950968263, 62034517483, 62117467755, 62199819091,
  62281571506, 62362725015, 62443279634, 62523235379, 62602592267, 62681350315, 62759509542, 62837069966, 62914031608, 62990394487,
  63066158624, 63141324041, 63215890759, 63289858801, 63363228189, 63435998948, 63508171101, 63579744673, 63650719689, 63721096175,
  63790874156, 63860053659, 63928634711, 63996617338, 64064001569, 64130787430, 64196974950, 64262564157, 64327555080, 64391947747,
  64455742186, 64518938427, 64581536498, 64643536428, 64704938246, 64765741981, 64825947662, 64885555317, 64944564975, 65002976664,
  65060790412, 65118006247, 65174624196, 65230644286, 65286066543, 65340890994, 65395117664, 65448746578, 65501777760, 65554211234,
  65606047022, 65657285147, 65707925629, 65757968489, 65807413747, 65856261420, 65904511525, 65952164079, 65999219095, 66045676588,
  66091536569, 66136799048, 66181464034, 66225531535, 66269001556, 66311874101, 66354149172, 66395826768, 66436906888, 66477389527,
  66517274678, 66556562333, 66595252480, 66633345105, 66670840192, 66707737721, 66744037670, 66779740014, 66814844724, 66849351769,
  66883261113, 66916572717, 66949286539, 66981402533, 67012920647, 67043840827, 67074163014, 67103887144, 67133013148, 67161540952,
  67189470477, 67216801638, 67243534344, 67269668499, 67295203999, 67320140733, 67344478585, 67368217429, 67391357132, 67413897551,
  67435838535, 67457179941, 67477921635, 67498063492, 67517605398, 67536547250, 67554888953, 67572630420, 67589771573, 67606312340,
  67622252658, 67637592470, 67652331727, 67666470386, 67680008413, 67692945779, 67705282462, 67717018447, 67728153725, 67738688293,
  67748622154, 67757955317, 67766687796, 67774819612, 67782350790, 67789281360, 67795611359, 67801340830, 67806469820, 67810998380,
  67814926566, 67818254440, 67820982066, 67823109514, 67824636857, 67825564172, 67825891539, 67825619043, 67824746773, 67823274819,
  67821203276, 67818532242, 67815261818, 67811392108, 67806923219, 67801855260, 67796188343, 67789922581, 67783058093, 67775594998,
  67767533416, 67758873470, 67749615283, 67739758981, 67729304691, 67718252542, 67706602664, 67694355187, 67681510244, 67668067966,
  67654028488, 67639391943, 67624158465, 67608328189, 67591901250, 67574877783, 67557257922, 67539041802, 67520229556, 67500821319,
  67480817223, 67460217400, 67439021982, 67417231099, 67394844880, 67371863453, 67348286944, 67324115478, 67299349178, 67273988165,
  67248032558, 67221482474, 67194338031, 67166599349, 67138266546, 67109339737, 67079819032, 67049704540, 67018996364, 66987694606,
  66955799361, 66923310724, 66890228786, 66856553633, 66822285347, 66787424004, 66751969675, 66715922425, 66679282316, 66642049403,
  66604223735, 66565805356, 66526794304, 66487190609, 66446994297, 66406205386, 66364823888, 66322849809, 66280283149, 66237123899,
  66193372044, 66149027559, 66104090411, 66058560560, 66012437957, 65965722543, 65918414251, 65870513003, 65822018713, 65772931284,
  65723250609, 65672976571, 65622109041, 65570647882, 65518592942, 65465944058, 65412701056, 65358863748, 65304431934, 65249405400,
  65193783919, 65137567249, 65080755135, 65023347305, 64965343473, 64906743337, 64847546578, 64787752859, 64727361828, 64666373112,
  64604786321, 64542601045, 64479816854, 64416433297, 64352449902, 64287866174, 64222681596, 64156895624, 64090507690, 64023517200,
  63955923532, 63887726035, 63818924027, 63749516796, 63679503596, 63608883647, 63537656131, 63465820192, 63393374932, 63320319409,
  63246652636, 63172373575, 63097481135, 63021974167, 62945851459, 62869111732, 62791753631, 62713775718, 62635176461, 62555954220,
  62476107225, 62395636871, 62314544536, 62232831579, 62150499702, 62067550755, 61983986026, 61899806784, 61815014256, 61729609676,
  61643594259, 61556969203, 61469735687, 61381894846, 61293447823, 61204395744, 61114739715, 61024480825, 60933620118, 60842158594,
  60750097287, 60657437266, 60564179476, 60470324814, 60375874269, 60280828784, 60185189312, 60088956927, 59992132487, 59894716803,
  59796710697, 59698115028, 59598930580, 59499158118, 59398798388, 59297852116, 59196320011, 59094202791, 58991501156, 58888215756,
  58784347222, 58679896197, 58574863303, 58469249206, 58363054489, 58256279622, 58148925116, 58040991465, 57932479689, 57823389783,
  57713722211, 57603477417, 57492655826, 57381257840, 57269283841, 57156734191, 57043609231, 56929909245, 56815634532, 56700785368,
  56585362009, 56469364688, 56352793616, 56235648947, 56117930848, 55999639463, 55880774914, 55761337301, 55641326661, 55520743048,
  55399586490, 55277856993, 55155554538, 55032679082, 54909230558, 54785208873, 54660613868, 54535445401, 54409703303, 54283387380,
  54156497411, 54029033148, 53900994830, 53772383093, 53643197511, 53513437714, 53383103218, 53252193509, 53120708132, 52988646513,
  52856008046, 52722792650, 52588999653, 52454628351, 52319678007, 52184147850, 52048037077, 51911344848, 51774070390, 51636212793,
  51497771110, 51358744357, 51219131617, 51078931829, 50938143892, 50796766774, 50654799291, 50512240555, 50369089408, 50225344534,
  50081004571, 49936068111, 49790533699, 49644399954, 49497665321, 49350328195, 49202386918, 49053839777, 48904685137, 48754921173,
  48604546001, 48453557676, 48301954392, 48149734183, 47996894713, 47843433895, 47689349500, 47534639094, 47379300410, 47223330842,
  47066728005, 46909489094, 46751611443, 46593092234, 46433928543, 46274117370, 46113655591, 45952539951, 45790767102, 45628333579,
  45465235792, 45301470034, 45137032430, 44971919104, 44806125878, 44639648414, 44472482200, 44304622543, 44136064553, 43966803136,
  43796832971, 43626148504, 43454743922, 43282613205, 43109749945, 42936147411, 42761798518, 42586695791, 42410831325, 42234196743,
  42056783138, 41878581037, 41699580251, 41519769825, 41339137914, 41157671628, 40975356843, 40792177915, 40608117333, 40423155185,
  40237267515, 40050993776, 39864332236, 39677281155, 39489900372, 39302217132, 39114137015, 38925658218, 38736774652, 38547488743,
  38357798631, 38167702435, 37977198256, 37786279785, 37594949474, 37403205363, 37211045469, 37018467791, 36825465784, 36632032817,
  36438175934, 36243902261, 36049191186, 35854035851, 35658452804, 35462435152, 35265985435, 35069125343, 34871819100, 34674059562,
  34475849220, 34277195503, 34078086205, 33878518896, 33678491107, 33478000361, 33277044139, 33075624994, 32873740378, 32671382537,
  32468548815, 32265241800, 32061458803, 31857207745, 31652475243, 31447242311, 31241516887, 31035296088, 30828670606, 30621466138,
  30413762967, 30205558079, 29996848417, 29787630884, 29577902338, 29367659594, 29156899423, 28945612646, 28733801847, 28521463655,
  28308594649, 28095191359, 27881250261, 27666761590, 27451727914, 27236145548, 27020010763, 26803319747, 26586062173, 26368240597,
  26149851050, 25930889473, 25711351753, 25491233710, 25270531097, 25049239593, 24827347878, 24604858421, 24381766679, 24158068028,
  23933757763, 23708831098, 23483370933, 23257445641, 23030873877, 22803665248, 22575799470, 22347271036, 22118089727, 21888234449,
  21657699402, 21426573696, 21194756132, 20962240522, 20729020583, 20495089870, 20260441820, 20025069747, 19788983942, 19552160233,
  19314591491, 19076270391, 18837207479, 18597377065, 18356771350, 18115401033, 17873239166, 17630334932, 17386641460, 17142130485,
  16896792989, 16650619683, 16403601059, 16155748214, 15907030223, 15657436792, 15406957367, 15155581052, 14903319144, 14650137613,
  14396024587, 14140967861, 13884989159, 13628059312, 13370112919, 13111190508, 12851265585, 12590301015, 12328322633, 12065270256,
  11801179283, 11535975292, 11269679457, 11002262957, 10733704939, 10463989461, 10193092215, 9920987688, 9647656944, 9373076308,
  9097221237, 8820067961, 8541584119, 8261765622, 7980557082, 7697926609, 7413840579, 7128263186, 6841156158, 6552479630,
  6262189954, 5970241602, 5676585122, 5381178942, 5083951059, 4784839515, 4483777103, 4180690097, 3875497572, 3568110825,
  3258430971, 2946352058, 2631742515, 2314460779, 1994343980, 1671201510, 1344809415, 1014893887, 681119565, 343058821,
  0]

private def c172_out : List Nat :=
[0, 284011456, 567428199, 850250209, 1132477465, 1414109946, 1695147632, 1975590503, 2255438539, 2534691719,
  2813350023, 3091413431, 3368881923, 3645755480, 3922034081, 4197717707, 4472806338, 4747299955, 5021198538, 5294502068,
  5567210525, 5839323890, 6110842144, 6381765268, 6652093243, 6921826050, 7190963671, 7459506086, 7727453277, 7994805226,
  8261561913, 8527723321, 8793289431, 9058260226, 9322635687, 9586415796, 9849600535, 10112189886, 10374183832, 10635582355,
  10896385437, 11156593061, 11416205210, 11675221866, 11933643012, 12191468631, 12448698707, 12705333222, 12961372160, 13216815504,
  13471663237, 13725915343, 13979571805, 14232632607, 14485097734, 14736967168, 14988240894, 15238918897, 15489001160, 15738487667,
  15987378403, 16235673353, 16483372501, 16730475832, 16976983330, 17222894981, 17468210769, 17712930680, 17957054699, 18200582811,
  18443515001, 18685851255, 18927591558, 19168735896, 19409284254, 19649236619, 19888592976, 20127353311, 20365517611, 20603085861,
  20840058048, 21076434158, 21312214177, 21547398092, 21781985889, 22015977555, 22249373076, 22482172439, 22714375631, 22945982639,
  23176993450, 23407408050, 23637226427, 23866448567, 24095074458, 24323104086, 24550537439, 24777374504, 25003615268, 25229259718,
  25454307841, 25678759625, 25902615057, 26125874124, 26348536813, 26570603112, 26792073007, 27012946486, 27233223536, 27452904145,
  27671988299, 27890475986, 28108367192, 28325661905, 28542360112, 28758461800, 28973966956, 29188875567, 29403187620, 29616903103,
  29830022002, 30042544304, 30254469996, 30465799065, 30676531498, 30886667282, 31096206404, 31305148851, 31513494610, 31721243668,
  31928396012, 32134951629, 32340910505, 32546272628, 32751037985, 32955206563, 33158778349, 33361753330, 33564131493, 33765912825,
  33967097313, 34167684945, 34367675708, 34567069589, 34765866575, 34964066654, 35161669814, 35358676042, 35555085325, 35750897651,
  35946113008, 36140731384, 36334752767, 36528177144, 36721004504, 36913234835, 37104868125, 37295904362, 37486343535, 37676185633,
  37865430644, 38054078557, 38242129361, 38429583044, 38616439597, 38802699008, 38988361267, 39173426363, 39357894286, 39541765026,
  39725038572, 39907714915, 40089794046, 40271275954, 40452160631, 40632448067, 40812138252, 40991231178, 41169726837, 41347625219,
  41524926317, 41701630122, 41877736626, 42053245821, 42228157700, 42402472255, 42576189478, 42749309363, 42921831903, 43093757091,
  43265084920, 43435815384, 43605948477, 43775484193, 43944422526, 44112763470, 44280507020, 44447653171, 44614201919, 44780153258,
  44945507183, 45110263691, 45274422777, 45437984437, 45600948667, 45763315463, 45925084823, 46086256742, 46246831218, 46406808248,
  46566187829, 46724969959, 46883154635, 47040741855, 47197731617, 47354123920, 47509918761, 47665116139, 47819716052, 47973718499,
  48127123479, 48279930991, 48432141035, 48583753609, 48734768713, 48885186346, 49035006507, 49184229196, 49332854413, 49480882158,
  49628312431, 49775145231, 49921380558, 50067018413, 50212058795, 50356501704, 50500347140, 50643595104, 50786245595, 50928298613,
  51069754158, 51210612230, 51350872828, 51490535952, 51629601602, 51768069777, 51905940476, 52043213698, 52179889443, 52315967709,
  52451448494, 52586331797, 52720617615, 52854305947, 52987396789, 53119890139, 53251785994, 53383084350, 53513785202, 53643888547,
  53773394379, 53902302693, 54030613483, 54158326742, 54285442463, 54411960638, 54537881259, 54663204316, 54787929800, 54912057700,
  55035588004, 55158520700, 55280855774, 55402593214, 55523733005, 55644275133, 55764219582, 55883566338, 56002315385, 56120466706,
  56238020286, 56354976108, 56471334156, 56587094413, 56702256863, 56816821489, 56930788274, 57044157201, 57156928254, 57269101416,
  57380676671, 57491654003, 57602033396, 57711814834, 57820998302, 57929583785, 58037571268, 58144960736, 58251752176, 58357945574,
  58463540916, 58568538190, 58672937384, 58776738486, 58879941484, 58982546368, 59084553128, 59185961754, 59286772237, 59386984569,
  59486598742, 59585614748, 59684032581, 59781852236, 59879073707, 59975696990, 60071722081, 60167148976, 60261977674, 60356208172,
  60449840470, 60542874568, 60635310466, 60727148165, 60818387667, 60909028975, 60999072092, 61088517023, 61177363773, 61265612347,
  61353262752, 61440314995, 61526769083, 61612625026, 61697882833, 61782542514, 61866604080, 61950067542, 62032932913, 62115200205,
  62196869433, 62277940611, 62358413753, 62438288876, 62517565996, 62596245129, 62674326294, 62751809508, 62828694791, 62904982162,
  62980671641, 63055763248, 63130257004, 63204152932, 63277451053, 63350151390, 63422253966, 63493758806, 63564665933, 63634975372,
  63704687147, 63773801284, 63842317809, 63910236748, 63977558127, 64044281973, 64110408313, 64175937173, 64240868581, 64305202564,
  64368939150, 64432078366, 64494620239, 64556564797, 64617912068, 64678662079, 64738814856, 64798370427, 64857328819, 64915690059,
  64973454172, 65030621185, 65087191123, 65143164012, 65198539876, 65253318739, 65307500624, 65361085555, 65414073553, 65466464641,
  65518258838, 65569456165, 65620056640, 65670060281, 65719467105, 65768277128, 65816490364, 65864106827, 65911126528, 65957549478,
  66003375686, 66048605160, 66093237905, 66137273926, 66180713225, 66223555803, 66265801658, 66307450787, 66348503184, 66388958842,
  66428817750, 66468079896, 66506745265, 66544813838, 66582285596, 66619160515, 66655438568, 66691119726, 66726203955, 66760691220,
  66794581481, 66827874693, 66860570810, 66892669780, 66924171547, 66955076050, 66985383225, 67015093002, 67044205307, 67072720059,
  67100637172, 67127956555, 67154678111, 67180801735, 67206327316, 67231254736, 67255583870, 67279314583, 67302446732, 67324980165,
  67346914739, 67368250319, 67388986780, 67409124006, 67428661894, 67447600348, 67465939281, 67483678612, 67500818269, 67517358188,
  67533298310, 67548638585, 67563378970, 67577519428, 67591059930, 67604000452, 67616340977, 67628081495, 67639222001, 67649762497,
  67659702990, 67669043493, 67677784024, 67685924607, 67693465271, 67700406050, 67706746985, 67712488122, 67717629510, 67722171203,
  67726113260, 67729455744, 67732198723, 67734342268, 67735886453, 67736831357, 67737177063, 67736923657, 67736071227, 67734619866,
  67732569670, 67729920738, 67726673171, 67722827074, 67718382554, 67713339720, 67707698684, 67701459562, 67694622470, 67687187527,
  67679154852, 67670524567, 67661296795, 67651471662, 67641049293, 67630029816, 67618413359, 67606200052, 67593390025, 67579983409,
  67565980335, 67551380935, 67536185342, 67520393688, 67504006105, 67487022726, 67469443683, 67451269107, 67432499130, 67413133882,
  67393173493, 67372618092, 67351467807, 67329722765, 67307383091, 67284448909, 67260920342, 67236797510, 67212080532, 67186769525,
  67160864604, 67134365884, 67107273484, 67079587519, 67051308102, 67022435341, 66992969342, 66962910207, 66932258034, 66901012918,
  66869174951, 66836744223, 66803720817, 66770104812, 66735896283, 66701095299, 66665701924, 66629716217, 66593138232, 66555968016,
  66518205611, 66479851053, 66440904371, 66401365589, 66361234724, 66320511785, 66279196778, 66237289700, 66194790542, 66151699286,
  66108015907, 66063740371, 66018872636, 65973412652, 65927360359, 65880715688, 65833478561, 65785648890, 65737226578, 65688211516,
  65638603587, 65588402661, 65537608600, 65486221252, 65434240453, 65381666029, 65328497791, 65274735539, 65220379058, 65165428122,
  65109882488, 65053741901, 64997006089, 64939674766, 64881747630, 64823224362, 64764104627, 64704388072, 64644074325, 64583162996,
  64521653676, 64459545936, 64396839326, 64333533376, 64269627591, 64205121455, 64140014426, 64074305938, 64007995398, 63941082186,
  63873565653, 63805445120, 63736719876, 63667389179, 63597452250, 63526908275, 63455756400, 63383995731, 63311625330, 63238644213,
  63165051346, 63090845642, 63016025957, 62940591085, 62864539751, 62787870606, 62710582218, 62632673062, 62554141505, 62474985784,
  62395207284, 62314807371, 62233787393, 62152149038, 62069894143, 61987023985, 61903539824, 61819442875, 61734734363, 61649415492,
  61563487451, 61476951409, 61389808493, 61302059836, 61213706554, 61124749745, 61035190489, 60945029822, 60854268735, 60762908254,
  60670949440, 60578393229, 60485240512, 60391492269, 60297149437, 60202212960, 60106683904, 60010563120, 59913851413, 59816549598,
  59718658528, 59620178980, 59521111712, 59421457464, 59321216958, 59220390895, 59118979989, 59016984933, 58914406373, 58811244934,
  58707501253, 58603175948, 58498269679, 58392783025, 58286716451, 58180070465, 58072845556, 57965042737, 57856662001, 57747703809,
  57638168601, 57528056798, 57417368798, 57306104981, 57194265705, 57081851308, 56968862072, 56855298292, 56741160242, 56626448175,
  56511162321, 56395302890, 56278870034, 56161863917, 56044284682, 55926132450, 55807407318, 55688109323, 55568238516, 55447794926,
  55326778557, 55205189390, 55083027380, 54960292460, 54836984536, 54713103451, 54588649061, 54463621198, 54338019668, 54211844250,
  54085094697, 53957771245, 53829874526, 53701404115, 53572359645, 53442740632, 53312546565, 53181776990, 53050431336, 52918508999,
  52786009898, 52652933364, 52519278696, 52385045160, 52250231990, 52114838384, 51978863508, 51842306592, 51705166729, 51567442978,
  51429134358, 51290239958, 51150758720, 51010689549, 50870031418, 50728783149, 50586943857, 50444512390, 50301487437, 50157867644,
  50013651609, 49868837885, 49723425096, 49577411696, 49430796086, 49283576617, 49135751585, 48987319361, 48838278130, 48688626016,
  48538361085, 48387481539, 48235985421, 48083870406, 47931134418, 47777775239, 47623790447, 47469177785, 47313934660, 47158058698,
  47001547108, 46844397238, 46686606283, 46528171333, 46369089403, 46209357384, 46048972037, 45887930031, 45726227916, 45563862121,
  45400828957, 45237124568, 45072745097, 44907686388, 44741944122, 44575513811, 44408390784, 44240570176, 44072046917, 43902815714,
  43732871039, 43562207109, 43390817934, 43218697138, 43045838024, 42872233542, 42697876255, 42522758298, 42346871336, 42170206508,
  41992754389, 41814504843, 41635446971, 41455568988, 41274858072, 41093300173, 40910879729, 40727579321, 40543379144, 40358255370,
  40172747231, 39986853023, 39800571014, 39613899464, 39426898212, 39239594503, 39051893917, 38863794651, 38675290616, 38486384238,
  38297073657, 38107356992, 37917232344, 37726693404, 37535742624, 37344378044, 37152597681, 36960399534, 36767777058, 36574723622,
  36381246270, 36187352128, 35993020584, 35798244780, 35603041264, 35407403143, 35211332957, 35014852396, 34817925684, 34620545677,
  34422714867, 34224440681, 34025710914, 33826523136, 33626874878, 33426763664, 33226186973, 33025147359, 32823642274, 32621663964,
  32419209773, 32216282289, 32012878823, 31809007296, 31604654325, 31399800924, 31194455031, 30988613763, 30782367812, 30575542875,
  30368219236, 30160393879, 29952063748, 29743225746, 29533876731, 29324013518, 29113632878, 28902725632, 28691294364, 28479335703,
  28266846229, 28053822470, 27840260903, 27626151763, 27411497618, 27196294783, 26980539529, 26764228044, 26547350001, 26329907956,
  26111897941, 25893315895, 25674157706, 25454419194, 25234096112, 25013184139, 24791671955, 24569562029, 24346849818, 24123530699,
  23899599966, 23675052832, 23449972198, 23224426437, 22998234204, 22771405107, 22543918860, 22315769957, 22086968179, 21857492432,
  21627336916, 21396590741, 21165152708, 20933016629, 20700176221, 20466625039, 20232356520, 19997363978, 19761657704, 19525213526,
  19288024315, 19050082746, 18811399365, 18571948483, 18331722300, 18090731514, 17848949178, 17606424475, 17363110534, 17118979090,
  16874021125, 16628227350, 16381588257, 16134114943, 15885776483, 15636562583, 15386462689, 15135465905, 14883583528, 14630781528,
  14377048033, 14122370838, 13866771667, 13610221351, 13352654489, 13094111609, 12834566218, 12573981179, 12312382329, 12049709483,
  11785998041, 11521173581, 11255257277, 10988220309, 10720041822, 10450705875, 10180188160, 9908463164, 9635511951, 9361310846,
  9085835306, 8809061561, 8530957250, 8251518284, 7970689275, 7688438333, 7404731834, 7119533972, 6832806475, 6544509478,
  6254599333, 5963030512, 5669753563, 5374726914, 5077878562, 4779146549, 4478463669, 4175756194, 3870943200, 3563935984,
  3254635661, 2942936279, 2628706267, 2311804062, 1992066794, 1669303855, 1343291291, 1013755294, 680360503, 342679290,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 950 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 820 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117605172 118516840 1000000 tailC_130_1024 820 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 741974224663 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    741974224663 * 911668 ^ 300 ≤ 1 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 950, (runPrimalTours 950 130 1024 300 (gsInitList180 950)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 950) (b := 130) (epsP := 1024) (s_sub_b := 820) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117605172) (bp := 118516840) (p := 911668) (q := 1000000)
    (D := 1000000000) (A := 741974224663) (B := 1) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 950 169 44000 1 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 781) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 950 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 780) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 950 170 44000 3 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 780) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 950 170 44000 17 c169_out = c170_out := by
  have ha0 : runPrimalTours 950 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 950 170 44000 17 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 950 170 44000 t c169_out) (show (17 : Nat) = 14 + 3 from rfl)).trans
      ((runPrimalTours_add 950 170 44000 14 3 c169_out).trans
        ((congrArg (runPrimalTours 950 170 44000 3) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 950 171 44000 7 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 779) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_all : runPrimalTours 950 172 44000 1 c171_out = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 778) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 950 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 950 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) = 282771279 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 950 W14_D_FIN W14_EPS_172 (runCone 950 w14OuterCone c172_out) = 282771279 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 282771279 D24 (45699302 * 45699302) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 950 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 950 950 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 950 950 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 950, (gsSchedUQ24_180 950 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 950 w14OuterStages = (runPrimalTours 950 172 W14_EPS_172 1 (runPrimalTours 950 171 W14_EPS_172 7 (runPrimalTours 950 170 W14_EPS_172 17 (runPrimalTours 950 169 W14_EPS_172 1 (runPrimalTours 950 130 W14_EPS_PRE 300 (gsInitList180 950)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 950 w14OuterStages = (runPrimalTours 950 172 44000 1 (runPrimalTours 950 171 44000 7 (runPrimalTours 950 170 44000 17 (runPrimalTours 950 169 44000 1 (runPrimalTours 950 130 1024 300 (gsInitList180 950)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 950, (runPrimalTours 950 169 44000 1 (runPrimalTours 950 130 1024 300 (gsInitList180 950))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h_stage0_le r hr
  have h2 : ∀ r ≤ 950, (runPrimalTours 950 170 44000 17 (runPrimalTours 950 169 44000 1 (runPrimalTours 950 130 1024 300 (gsInitList180 950)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 17 h1 r hr
  have h3 : ∀ r ≤ 950, (runPrimalTours 950 171 44000 7 (runPrimalTours 950 170 44000 17 (runPrimalTours 950 169 44000 1 (runPrimalTours 950 130 1024 300 (gsInitList180 950))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 950 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 950) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 950) (le_refl 950)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 950) (le_refl 950)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 282771279 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 950 W14_D_FIN W14_EPS_172
            (runCone 950 w14OuterCone (gsSchedUQ24_180 950 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 950 W14_D_FIN W14_EPS_172 (runCone 950 w14OuterCone c172_out) := hmono_n
      _ = 282771279 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((282771279 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((45699302 * 45699302 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
