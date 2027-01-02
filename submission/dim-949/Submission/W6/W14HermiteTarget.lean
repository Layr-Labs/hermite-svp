import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 949` Hermite Multiplier (`gamma = 45289410 / 10000 = 4528.941000`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x3 -> 170x18 -> 171x5 -> 172x1` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `282469010` (`gamma_exact = 4528.891563 <= 4528.941000`).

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
def W14_GAMMA_NUM : Nat := 45289410
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 18 W14_EPS_172
  , .primal 171 5 W14_EPS_172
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
[0, 2394541824, 4784031872, 7168470144, 9547856640, 11922191360, 14291474304, 16655705472, 19014884864, 21369012480,
  23718088320, 26062112384, 28401084672, 30735005184, 33063873920, 35387690880, 37706456064, 40020169472, 42328831104, 44632440960,
  46930999040, 49224505344, 51512959872, 53796362624, 56074713600, 58348012800, 60616260224, 62879455872, 65137599744, 67390691840,
  69638732160, 71881720704, 74119657472, 76352542464, 78580375680, 80803157120, 83020886784, 85233564672, 87441190784, 89643765120,
  91841287680, 94033758464, 96221177472, 98403544704, 100580860160, 102753123840, 104920335744, 107082495872, 109239604224, 111391660800,
  113538665600, 115680618624, 117817519872, 119949369344, 122076167040, 124197912960, 126314607104, 128426249472, 130532840064, 132634378880,
  134730865920, 136822301184, 138908684672, 140990016384, 143066296320, 145137524480, 147203700864, 149264825472, 151320898304, 153371919360,
  155417888640, 157458806144, 159494671872, 161525485824, 163551248000, 165571958400, 167587617024, 169598223872, 171603778944, 173604282240,
  175599733760, 177590133504, 179575481472, 181555777664, 183531022080, 185501214720, 187466355584, 189426444672, 191381481984, 193331467520,
  195276401280, 197216283264, 199151113472, 201080891904, 203005618560, 204925293440, 206839916544, 208749487872, 210654007424, 212553475200,
  214447891200, 216337255424, 218221567872, 220100828544, 221975037440, 223844194560, 225708299904, 227567353472, 229421355264, 231270305280,
  233114203520, 234953049984, 236786844672, 238615587584, 240439278720, 242257918080, 244071505664, 245880041472, 247683525504, 249481957760,
  251275338240, 253063666944, 254846943872, 256625169024, 258398342400, 260166464000, 261929533824, 263687551872, 265440518144, 267188432640,
  268931295360, 270669106304, 272401865472, 274129572864, 275852228480, 277569832320, 279282384384, 280989884672, 282692333184, 284389729920,
  286082074880, 287769368064, 289451609472, 291128799104, 292800936960, 294468023040, 296130057344, 297787039872, 299438970624, 301085849600,
  302727676800, 304364452224, 305996175872, 307622847744, 309244467840, 310861036160, 312472552704, 314079017472, 315680430464, 317276791680,
  318868101120, 320454358784, 322035564672, 323611718784, 325182821120, 326748871680, 328309870464, 329865817472, 331416712704, 332962556160,
  334503347840, 336039087744, 337569775872, 339095412224, 340615996800, 342131529600, 343642010624, 345147439872, 346647817344, 348143143040,
  349633416960, 351118639104, 352598809472, 354073928064, 355543994880, 357009009920, 358468973184, 359923884672, 361373744384, 362818552320,
  364258308480, 365693012864, 367122665472, 368547266304, 369966815360, 371381312640, 372790758144, 374195151872, 375594493824, 376988784000,
  378378022400, 379762209024, 381141343872, 382515426944, 383884458240, 385248437760, 386607365504, 387961241472, 389310065664, 390653838080,
  391992558720, 393326227584, 394654844672, 395978409984, 397296923520, 398610385280, 399918795264, 401222153472, 402520459904, 403813714560,
  405101917440, 406385068544, 407663167872, 408936215424, 410204211200, 411467155200, 412725047424, 413977887872, 415225676544, 416468413440,
  417706098560, 418938731904, 420166313472, 421388843264, 422606321280, 423818747520, 425026121984, 426228444672, 427425715584, 428617934720,
  429805102080, 430987217664, 432164281472, 433336293504, 434503253760, 435665162240, 436822018944, 437973823872, 439120577024, 440262278400,
  441398928000, 442530525824, 443657071872, 444778566144, 445895008640, 447006399360, 448112738304, 449214025472, 450310260864, 451401444480,
  452487576320, 453568656384, 454644684672, 455715661184, 456781585920, 457842458880, 458898280064, 459949049472, 460994767104, 462035432960,
  463071047040, 464101609344, 465127119872, 466147578624, 467162985600, 468173340800, 469178644224, 470178895872, 471174095744, 472164243840,
  473149340160, 474129384704, 475104377472, 476074318464, 477039207680, 477999045120, 478953830784, 479903564672, 480848246784, 481787877120,
  482722455680, 483651982464, 484576457472, 485495880704, 486410252160, 487319571840, 488223839744, 489123055872, 490017220224, 490906332800,
  491790393600, 492669402624, 493543359872, 494412265344, 495276119040, 496134920960, 496988671104, 497837369472, 498681016064, 499519610880,
  500353153920, 501181645184, 502005084672, 502823472384, 503636808320, 504445092480, 505248324864, 506046505472, 506839634304, 507627711360,
  508410736640, 509188710144, 509961631872, 510729501824, 511492320000, 512250086400, 513002801024, 513750463872, 514493074944, 515230634240,
  515963141760, 516690597504, 517413001472, 518130353664, 518842654080, 519549902720, 520252099584, 520949244672, 521641337984, 522328379520,
  523010369280, 523687307264, 524359193472, 525026027904, 525687810560, 526344541440, 526996220544, 527642847872, 528284423424, 528920947200,
  529552419200, 530178839424, 530800207872, 531416524544, 532027789440, 532634002560, 533235163904, 533831273472, 534422331264, 535008337280,
  535589291520, 536165193984, 536736044672, 537301843584, 537862590720, 538418286080, 538968929664, 539514521472, 540055061504, 540590549760,
  541120986240, 541646370944, 542166703872, 542681985024, 543192214400, 543697392000, 544197517824, 544692591872, 545182614144, 545667584640,
  546147503360, 546622370304, 547092185472, 547556948864, 548016660480, 548471320320, 548920928384, 549365484672, 549804989184, 550239441920,
  550668842880, 551093192064, 551512489472, 551926735104, 552335928960, 552740071040, 553139161344, 553533199872, 553922186624, 554306121600,
  554685004800, 555058836224, 555427615872, 555791343744, 556150019840, 556503644160, 556852216704, 557195737472, 557534206464, 557867623680,
  558195989120, 558519302784, 558837564672, 559150774784, 559458933120, 559762039680, 560060094464, 560353097472, 560641048704, 560923948160,
  561201795840, 561474591744, 561742335872, 562005028224, 562262668800, 562515257600, 562762794624, 563005279872, 563242713344, 563475095040,
  563702424960, 563924703104, 564141929472, 564354104064, 564561226880, 564763297920, 564960317184, 565152284672, 565339200384, 565521064320,
  565697876480, 565869636864, 566036345472, 566198002304, 566354607360, 566506160640, 566652662144, 566794111872, 566930509824, 567061856000,
  567188150400, 567309393024, 567425583872, 567536722944, 567642810240, 567743845760, 567839829504, 567930761472, 568016641664, 568097470080,
  568173246720, 568243971584, 568309644672, 568370265984, 568425835520, 568476353280, 568521819264, 568562233472, 568597595904, 568627906560,
  568653165440, 568673372544, 568688527872, 568698631424, 568703683200, 568703683200, 568698631424, 568688527872, 568673372544, 568653165440,
  568627906560, 568597595904, 568562233472, 568521819264, 568476353280, 568425835520, 568370265984, 568309644672, 568243971584, 568173246720,
  568097470080, 568016641664, 567930761472, 567839829504, 567743845760, 567642810240, 567536722944, 567425583872, 567309393024, 567188150400,
  567061856000, 566930509824, 566794111872, 566652662144, 566506160640, 566354607360, 566198002304, 566036345472, 565869636864, 565697876480,
  565521064320, 565339200384, 565152284672, 564960317184, 564763297920, 564561226880, 564354104064, 564141929472, 563924703104, 563702424960,
  563475095040, 563242713344, 563005279872, 562762794624, 562515257600, 562262668800, 562005028224, 561742335872, 561474591744, 561201795840,
  560923948160, 560641048704, 560353097472, 560060094464, 559762039680, 559458933120, 559150774784, 558837564672, 558519302784, 558195989120,
  557867623680, 557534206464, 557195737472, 556852216704, 556503644160, 556150019840, 555791343744, 555427615872, 555058836224, 554685004800,
  554306121600, 553922186624, 553533199872, 553139161344, 552740071040, 552335928960, 551926735104, 551512489472, 551093192064, 550668842880,
  550239441920, 549804989184, 549365484672, 548920928384, 548471320320, 548016660480, 547556948864, 547092185472, 546622370304, 546147503360,
  545667584640, 545182614144, 544692591872, 544197517824, 543697392000, 543192214400, 542681985024, 542166703872, 541646370944, 541120986240,
  540590549760, 540055061504, 539514521472, 538968929664, 538418286080, 537862590720, 537301843584, 536736044672, 536165193984, 535589291520,
  535008337280, 534422331264, 533831273472, 533235163904, 532634002560, 532027789440, 531416524544, 530800207872, 530178839424, 529552419200,
  528920947200, 528284423424, 527642847872, 526996220544, 526344541440, 525687810560, 525026027904, 524359193472, 523687307264, 523010369280,
  522328379520, 521641337984, 520949244672, 520252099584, 519549902720, 518842654080, 518130353664, 517413001472, 516690597504, 515963141760,
  515230634240, 514493074944, 513750463872, 513002801024, 512250086400, 511492320000, 510729501824, 509961631872, 509188710144, 508410736640,
  507627711360, 506839634304, 506046505472, 505248324864, 504445092480, 503636808320, 502823472384, 502005084672, 501181645184, 500353153920,
  499519610880, 498681016064, 497837369472, 496988671104, 496134920960, 495276119040, 494412265344, 493543359872, 492669402624, 491790393600,
  490906332800, 490017220224, 489123055872, 488223839744, 487319571840, 486410252160, 485495880704, 484576457472, 483651982464, 482722455680,
  481787877120, 480848246784, 479903564672, 478953830784, 477999045120, 477039207680, 476074318464, 475104377472, 474129384704, 473149340160,
  472164243840, 471174095744, 470178895872, 469178644224, 468173340800, 467162985600, 466147578624, 465127119872, 464101609344, 463071047040,
  462035432960, 460994767104, 459949049472, 458898280064, 457842458880, 456781585920, 455715661184, 454644684672, 453568656384, 452487576320,
  451401444480, 450310260864, 449214025472, 448112738304, 447006399360, 445895008640, 444778566144, 443657071872, 442530525824, 441398928000,
  440262278400, 439120577024, 437973823872, 436822018944, 435665162240, 434503253760, 433336293504, 432164281472, 430987217664, 429805102080,
  428617934720, 427425715584, 426228444672, 425026121984, 423818747520, 422606321280, 421388843264, 420166313472, 418938731904, 417706098560,
  416468413440, 415225676544, 413977887872, 412725047424, 411467155200, 410204211200, 408936215424, 407663167872, 406385068544, 405101917440,
  403813714560, 402520459904, 401222153472, 399918795264, 398610385280, 397296923520, 395978409984, 394654844672, 393326227584, 391992558720,
  390653838080, 389310065664, 387961241472, 386607365504, 385248437760, 383884458240, 382515426944, 381141343872, 379762209024, 378378022400,
  376988784000, 375594493824, 374195151872, 372790758144, 371381312640, 369966815360, 368547266304, 367122665472, 365693012864, 364258308480,
  362818552320, 361373744384, 359923884672, 358468973184, 357009009920, 355543994880, 354073928064, 352598809472, 351118639104, 349633416960,
  348143143040, 346647817344, 345147439872, 343642010624, 342131529600, 340615996800, 339095412224, 337569775872, 336039087744, 334503347840,
  332962556160, 331416712704, 329865817472, 328309870464, 326748871680, 325182821120, 323611718784, 322035564672, 320454358784, 318868101120,
  317276791680, 315680430464, 314079017472, 312472552704, 310861036160, 309244467840, 307622847744, 305996175872, 304364452224, 302727676800,
  301085849600, 299438970624, 297787039872, 296130057344, 294468023040, 292800936960, 291128799104, 289451609472, 287769368064, 286082074880,
  284389729920, 282692333184, 280989884672, 279282384384, 277569832320, 275852228480, 274129572864, 272401865472, 270669106304, 268931295360,
  267188432640, 265440518144, 263687551872, 261929533824, 260166464000, 258398342400, 256625169024, 254846943872, 253063666944, 251275338240,
  249481957760, 247683525504, 245880041472, 244071505664, 242257918080, 240439278720, 238615587584, 236786844672, 234953049984, 233114203520,
  231270305280, 229421355264, 227567353472, 225708299904, 223844194560, 221975037440, 220100828544, 218221567872, 216337255424, 214447891200,
  212553475200, 210654007424, 208749487872, 206839916544, 204925293440, 203005618560, 201080891904, 199151113472, 197216283264, 195276401280,
  193331467520, 191381481984, 189426444672, 187466355584, 185501214720, 183531022080, 181555777664, 179575481472, 177590133504, 175599733760,
  173604282240, 171603778944, 169598223872, 167587617024, 165571958400, 163551248000, 161525485824, 159494671872, 157458806144, 155417888640,
  153371919360, 151320898304, 149264825472, 147203700864, 145137524480, 143066296320, 140990016384, 138908684672, 136822301184, 134730865920,
  132634378880, 130532840064, 128426249472, 126314607104, 124197912960, 122076167040, 119949369344, 117817519872, 115680618624, 113538665600,
  111391660800, 109239604224, 107082495872, 104920335744, 102753123840, 100580860160, 98403544704, 96221177472, 94033758464, 91841287680,
  89643765120, 87441190784, 85233564672, 83020886784, 80803157120, 78580375680, 76352542464, 74119657472, 71881720704, 69638732160,
  67390691840, 65137599744, 62879455872, 60616260224, 58348012800, 56074713600, 53796362624, 51512959872, 49224505344, 46930999040,
  44632440960, 42328831104, 40020169472, 37706456064, 35387690880, 33063873920, 30735005184, 28401084672, 26062112384, 23718088320,
  21369012480, 19014884864, 16655705472, 14291474304, 11922191360, 9547856640, 7168470144, 4784031872, 2394541824, 0]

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
[0, 341646634, 682573763, 1022781387, 1362269505, 1701038118, 2039087226, 2376416829, 2713026927, 3048917520,
  3384088608, 3718540191, 4052272269, 4385284841, 4717577908, 5049151470, 5380005527, 5710140079, 6039555125, 6368250666,
  6696226702, 7023483232, 7350020257, 7675837777, 8000935791, 8325314300, 8648973304, 8971912802, 9294132795, 9615633282,
  9936414264, 10256475740, 10575817711, 10894440176, 11212343136, 11529526591, 11845990540, 12161734984, 12476759922, 12791065354,
  13104651281, 13417517702, 13729664618, 14041092028, 14351799933, 14661788333, 14971057227, 15279606616, 15587436499, 15894546877,
  16200937749, 16506609116, 16811560978, 17115793334, 17419306185, 17722099531, 18024173371, 18325527706, 18626162536, 18926077861,
  19225273681, 19523749996, 19821506806, 20118544111, 20414861911, 20710460206, 21005338996, 21299498281, 21592938061, 21885658336,
  22177659107, 22468940373, 22759502134, 23049344391, 23338467143, 23626870391, 23914554134, 24201518373, 24487763108, 24773288338,
  25058094064, 25342180286, 25625547004, 25908194217, 26190121926, 26471330131, 26751818832, 27031588029, 27310637722, 27588967910,
  27866578594, 28143469774, 28419641450, 28695093622, 28969826290, 29243839454, 29517133114, 29789707270, 30061561922, 30332697070,
  30603112713, 30872808852, 31141785487, 31410042618, 31677580244, 31944398366, 32210496984, 32475876097, 32740535706, 33004475810,
  33267696409, 33530197504, 33791979094, 34053041179, 34313383759, 34573006834, 34831910404, 35090094469, 35347559028, 35604304082,
  35860329630, 36115635673, 36370222210, 36624089241, 36877236767, 37129664787, 37381373301, 37632362308, 37882631809, 38132181804,
  38381012292, 38629123274, 38876514749, 39123186717, 39369139179, 39614372134, 39858885582, 40102679523, 40345753957, 40588108883,
  40829744302, 41070660214, 41310856618, 41550333515, 41789090905, 42027128787, 42264447162, 42501046029, 42736925389, 42972085241,
  43206525586, 43440246423, 43673247753, 43905529575, 44137091890, 44367934697, 44598057997, 44827461790, 45056146076, 45284110855,
  45511356127, 45737881892, 45963688151, 46188774903, 46413142149, 46636789889, 46859718123, 47081926851, 47303416073, 47524185790,
  47744236001, 47963566707, 48182177909, 48400069606, 48617241799, 48833694488, 49049427673, 49264441355, 49478735533, 49692310208,
  49905165381, 50117301051, 50328717219, 50539413885, 50749391049, 50958648712, 51167186874, 51375005535, 51582104695, 51788484355,
  51994144514, 52199085173, 52403306332, 52606807992, 52809590152, 53011652813, 53212995974, 53413619636, 53613523799, 53812708463,
  54011173628, 54208919294, 54405945461, 54602252128, 54797839296, 54992706965, 55186855135, 55380283805, 55572992976, 55764982647,
  55956252818, 56146803489, 56336634659, 56525746328, 56714138496, 56901811163, 57088764328, 57274997991, 57460512152, 57645306810,
  57829381965, 58012737616, 58195373763, 58377290406, 58558487544, 58738965176, 58918723302, 59097761922, 59276081035, 59453680640,
  59630560737, 59806721325, 59982162404, 60156883973, 60330886031, 60504168579, 60676731615, 60848575139, 61019699150, 61190103648,
  61359788633, 61528754104, 61697000060, 61864526501, 62031333426, 62197420835, 62362788728, 62527437104, 62691365963, 62854575305,
  63017065129, 63178835435, 63339886223, 63500217492, 63659829243, 63818721475, 63976894188, 64134347382, 64291081057, 64447095214,
  64602389852, 64756964972, 64910820573, 65063956656, 65216373222, 65368070270, 65519047801, 65669305816, 65818844315, 65967663299,
  66115762768, 66263142723, 66409803165, 66555744094, 66700965512, 66845467419, 66989249816, 67132312705, 67274656086, 67416279961,
  67557184330, 67697369195, 67836834558, 67975580419, 68113606780, 68250913643, 68387501009, 68523368879, 68658517255, 68792946138,
  68926655530, 69059645432, 69191915846, 69323466773, 69454298215, 69584410174, 69713802651, 69842475647, 69970429164, 70097663204,
  70224177767, 70349972855, 70475048469, 70599404611, 70723041281, 70845958480, 70968156209, 71089634469, 71210393260, 71330432583,
  71449752438, 71568352824, 71686233742, 71803395191, 71919837171, 72035559682, 72150562722, 72264846291, 72378410388, 72491255011,
  72603380159, 72714785830, 72825472023, 72935438735, 73044685965, 73153213710, 73261021968, 73368110737, 73474480014, 73580129797,
  73685060082, 73789270867, 73892762149, 73995533925, 74097586192, 74198918946, 74299532185, 74399425905, 74498600103, 74597054776,
  74694789920, 74791805532, 74888101609, 74983678148, 75078535145, 75172672597, 75266090501, 75358788854, 75450767653, 75542026895,
  75632566578, 75722386698, 75811487253, 75899868241, 75987529660, 76074471507, 76160693780, 76246196478, 76330979599, 76415043141,
  76498387104, 76581011486, 76662916286, 76744101504, 76824567140, 76904313194, 76983339665, 77061646554, 77139233862, 77216101590,
  77292249738, 77367678309, 77442387304, 77516376724, 77589646573, 77662196852, 77734027565, 77805138715, 77875530305, 77945202339,
  78014154820, 78082387753, 78149901143, 78216694994, 78282769311, 78348124100, 78412759366, 78476675115, 78539871353, 78602348086,
  78664105320, 78725143063, 78785461321, 78845060102, 78903939412, 78962099259, 79019539651, 79076260595, 79132262100, 79187544173,
  79242106822, 79295950055, 79349073881, 79401478307, 79453163341, 79504128992, 79554375267, 79603902175, 79652709723, 79700797918,
  79748166768, 79794816281, 79840746463, 79885957320, 79930448859, 79974221086, 80017274006, 80059607624, 80101221944, 80142116970,
  80182292706, 80221749153, 80260486314, 80298504189, 80335802778, 80372382080, 80408242093, 80443382814, 80477804238, 80511506360,
  80544489172, 80576752666, 80608296832, 80639121657, 80669227128, 80698613230, 80727279946, 80755227259, 80782455150, 80808963600,
  80834752589, 80859822095, 80884172097, 80907802574, 80930713503, 80952904861, 80974376627, 80995128778, 81015161291, 81034474144,
  81053067315, 81070940783, 81088094527, 81104528526, 81120242760, 81135237210, 81149511857, 81163066683, 81175901672, 81188016807,
  81199412073, 81210087457, 81220042945, 81229278525, 81237794187, 81245589921, 81252665719, 81259021574, 81264657480, 81269573433,
  81273769430, 81277245469, 81280001550, 81282037674, 81283353843, 81283950062, 81283826336, 81282982672, 81281419079, 81279135567,
  81276132147, 81272408833, 81267965640, 81262802584, 81256919682, 81250316953, 81242994418, 81234952099, 81226190019, 81216708203,
  81206506676, 81195585466, 81183944600, 81171584109, 81158504022, 81144704372, 81130185191, 81114946512, 81098988370, 81082310801,
  81064913840, 81046797524, 81027961891, 81008406979, 80988132826, 80967139472, 80945426956, 80922995317, 80899844595, 80875974831,
  80851386064, 80826078334, 80800051680, 80773306142, 80745841759, 80717658569, 80688756610, 80659135919, 80628796533, 80597738486,
  80565961813, 80533466547, 80500252719, 80466320359, 80431669495, 80396300154, 80360212361, 80323406138, 80285881505, 80247638480,
  80208677078, 80168997311, 80128599188, 80087482715, 80045647895, 80003094726, 79959823204, 79915833320, 79871125061, 79825698409,
  79779553341, 79732689829, 79685107840, 79636807336, 79587788271, 79538050595, 79487594250, 79436419171, 79384525286, 79331912515,
  79278580769, 79224529952, 79169759957, 79114270668, 79058061959, 79001133693, 78943485721, 78885117882, 78826030000, 78766221888,
  78705693341, 78644444139, 78582474043, 78519782834, 78456370309, 78392236284, 78327380590, 78261803075, 78195503602, 78128482055,
  78060738329, 77992272333, 77923083991, 77853173241, 77782540034, 77711184335, 77639106122, 77566305385, 77492782126, 77418536358,
  77343568107, 77267877408, 77191464309, 77114328866, 77036471145, 76957891222, 76878589183, 76798565121, 76717819138, 76636351344,
  76554161856, 76471250799, 76387618305, 76303264513, 76218189567, 76132393617, 76045876819, 75958639335, 75870681330, 75782002974,
  75692604441, 75602485909, 75511647560, 75420089583, 75327812181, 75234815557, 75141099915, 75046665461, 74951512401, 74855640941,
  74759051288, 74661743646, 74563718225, 74464975233, 74365514876, 74265337357, 74164442877, 74062831634, 73960503823, 73857459635,
  73753699257, 73649222872, 73544030658, 73438122789, 73331499433, 73224160752, 73116106902, 73007338034, 72897854293, 72787655818,
  72676742740, 72565115182, 72452773257, 72339717069, 72225946714, 72111462277, 71996263831, 71880351440, 71763725155, 71646385017,
  71528331053, 71409563277, 71290081689, 71169886278, 71048977019, 70927353868, 70805016768, 70681965645, 70558200406, 70433720944,
  70308527130, 70182618820, 70055995847, 69928658025, 69800605148, 69671836986, 69542353287, 69412153776, 69281238153, 69149606092,
  69017257241, 68884191221, 68750407623, 68615906009, 68480685912, 68344746831, 68208088233, 68070709548, 67932610170, 67793789454,
  67654246715, 67513981227, 67372992219, 67231278873, 67088840324, 66945675655, 66801783896, 66657164017, 66511814930, 66365735481,
  66218924447, 66071380532, 65923102362, 65774088478, 65624337328, 65473847261, 65322616517, 65170643213, 65017925333, 64864460707,
  64710246992, 64555281632, 64399566750, 64243104514, 64085896972, 63927946011, 63769253563, 63609821524, 63449652473, 63288747629,
  63127108817, 62964737827, 62801636412, 62637806285, 62473249125, 62307966571, 62141960226, 61975231610, 61807782250, 61639613637,
  61470727224, 61301124425, 61130806617, 60959775090, 60788031146, 60615576047, 60442411018, 60268537244, 60093955822, 59918667860,
  59742674427, 59565976553, 59388575228, 59210471403, 59031665988, 58852159854, 58671953778, 58491048549, 58309444915, 58127143584,
  57944145222, 57760450453, 57576060534, 57390977238, 57205200929, 57018732043, 56831570857, 56643717603, 56455172586, 56265935947,
  56076007781, 55885388868, 55694079204, 55502078737, 55309387367, 55116004946, 54921931276, 54727166109, 54531709279, 54335560435,
  54138719173, 53941185038, 53742957657, 53544036464, 53344420838, 53144110243, 52943103942, 52741401581, 52539002448, 52335905620,
  52132110112, 51927614874, 51722418792, 51516520845, 51309919784, 51102614288, 50894602967, 50685884358, 50476457095, 50266319562,
  50055470063, 49843906822, 49631628245, 49418632524, 49204917363, 48990480796, 48775320668, 48559434555, 48342820250, 48125475102,
  47907396751, 47688582284, 47469028972, 47248733888, 47027693965, 46805906039, 46583366782, 46360072697, 46136020168, 45911205424,
  45685624537, 45459273424, 45232147787, 45004243328, 44775555358, 44546078979, 44315809073, 44084740285, 43852867008, 43620183373,
  43386683220, 43152360087, 42917207183, 42681217450, 42444383332, 42206696854, 41968149589, 41728732608, 41488436430, 41247250967,
  41005165451, 40762168384, 40518247348, 40273388936, 40027578598, 39780800438, 39533036969, 39284268750, 39034473937, 38783627619,
  38531700099, 38279296931, 38026426037, 37773074038, 37519221950, 37264877714, 37010038449, 36754794851, 36498972619, 36242652040,
  35985830101, 35728503750, 35470669891, 35212325387, 34953467055, 34694091670, 34434190056, 34173764801, 33912812536, 33651329845,
  33389313260, 33126759262, 32863658088, 32600012311, 32335818250, 32071072179, 31805770289, 31539902259, 31273470648, 31006471492,
  30738900736, 30470754271, 30202027921, 29932717444, 29662818523, 29392319845, 29121223882, 28849526096, 28577221868, 28304306498,
  28030775205, 27756710895, 27482181946, 27207007020, 26931195729, 26654727794, 26377597714, 26099815277, 25821359395, 25542224275,
  25262499033, 24982082477, 24700968426, 24419150604, 24136622573, 23853377778, 23569409542, 23284728162, 22999309475, 22713146360,
  22426231501, 22138575453, 21850152535, 21560954958, 21270993430, 20980241013, 20688746900, 20396464232, 20103364753, 19809439458,
  19514679069, 19219074090, 18922635631, 18625332781, 18327155258, 18028092522, 17728133692, 17427290080, 17125527672, 16822834611,
  16519198709, 16214641708, 15909134458, 15602611576, 15295113610, 14986614088, 14677075895, 14366524890, 14054900913, 13742239388,
  13428465920, 13113601709, 12797617965, 12480493864, 12162213496, 11842752588, 11522085663, 11200193823, 10877053434, 10552639997,
  10226929787, 9899890493, 9571518079, 9241757214, 8910576069, 8577941086, 8243816531, 7908164209, 7570944340, 7232113369,
  6891625871, 6549432507, 6205491831, 5859731979, 5512091153, 5162502324, 4810891970, 4457179402, 4101276195, 3743083787,
  3382496618, 3019383593, 2653603747, 2284994978, 1913367700, 1538499392, 1160118394, 777892928, 391402527, 0]

private def eVec130 : List Nat :=
[0, 4106318, 8208664, 12306997, 16401275, 20491455, 24577496, 28659356, 32736994, 36810368,
  40879437, 44944160, 49004494, 53060400, 57111836, 61158761, 65201134, 69238914, 73272062, 77300535,
  81324294, 85343298, 89357507, 93366881, 97371379, 101370961, 105365588, 109355220, 113339816, 117319338,
  121293745, 125262998, 129227058, 133185885, 137139440, 141087685, 145030579, 148968085, 152900163, 156826774,
  160747881, 164663444, 168573425, 172477786, 176376489, 180269495, 184156766, 188038265, 191913953, 195783793,
  199647748, 203505779, 207357850, 211203922, 215043960, 218877925, 222705781, 226527491, 230343018, 234152325,
  237955376, 241752134, 245542563, 249326627, 253104289, 256875513, 260640264, 264398506, 268150202, 271895318,
  275633817, 279365665, 283090825, 286809263, 290520944, 294225833, 297923894, 301615093, 305299396, 308976768,
  312647174, 316310580, 319966952, 323616256, 327258457, 330893523, 334521418, 338142110, 341755565, 345361749,
  348960630, 352552174, 356136347, 359713118, 363282452, 366844318, 370398682, 373945513, 377484777, 381016443,
  384540479, 388056851, 391565529, 395066480, 398559673, 402045076, 405522658, 408992388, 412454233, 415908164,
  419354148, 422792156, 426222156, 429644118, 433058011, 436463805, 439861469, 443250974, 446632289, 450005384,
  453370230, 456726797, 460075055, 463414975, 466746528, 470069684, 473384414, 476690689, 479988481, 483277761,
  486558500, 489830670, 493094242, 496349188, 499595480, 502833091, 506061991, 509282154, 512493552, 515696158,
  518889943, 522074881, 525250945, 528418108, 531576342, 534725622, 537865921, 540997211, 544119467, 547232663,
  550336772, 553431768, 556517626, 559594320, 562661824, 565720113, 568769162, 571808945, 574839436, 577860613,
  580872448, 583874918, 586867999, 589851665, 592825892, 595790657, 598745935, 601691701, 604627934, 607554608,
  610471700, 613379187, 616277046, 619165253, 622043785, 624912620, 627771734, 630621105, 633460711, 636290530,
  639110538, 641920714, 644721035, 647511481, 650292029, 653062658, 655823346, 658574072, 661314815, 664045553,
  666766267, 669476934, 672177534, 674868047, 677548453, 680218731, 682878861, 685528822, 688168596, 690798162,
  693417501, 696026594, 698625420, 701213961, 703792197, 706360111, 708917682, 711464893, 714001724, 716528158,
  719044176, 721549759, 724044891, 726529552, 729003726, 731467395, 733920541, 736363146, 738795195, 741216669,
  743627551, 746027826, 748417476, 750796485, 753164835, 755522512, 757869499, 760205780, 762531339, 764846160,
  767150228, 769443528, 771726043, 773997760, 776258662, 778508735, 780747964, 782976334, 785193832, 787400442,
  789596150, 791780943, 793954806, 796117726, 798269688, 800410680, 802540687, 804659697, 806767697, 808864673,
  810950612, 813025502, 815089330, 817142084, 819183751, 821214320, 823233777, 825242112, 827239312, 829225366,
  831200262, 833163989, 835116536, 837057891, 838988043, 840906982, 842814698, 844711178, 846596414, 848470394,
  850333109, 852184548, 854024702, 855853560, 857671114, 859477354, 861272270, 863055854, 864828095, 866588986,
  868338517, 870076680, 871803466, 873518866, 875222874, 876915479, 878596675, 880266454, 881924808, 883571728,
  885207209, 886831242, 888443820, 890044937, 891634585, 893212757, 894779448, 896334650, 897878356, 899410562,
  900931260, 902440445, 903938111, 905424252, 906898862, 908361937, 909813470, 911253457, 912681893, 914098772,
  915504091, 916897843, 918280025, 919650633, 921009662, 922357108, 923692966, 925017234, 926329908, 927630983,
  928920457, 930198326, 931464586, 932719236, 933962272, 935193690, 936413490, 937621667, 938818219, 940003145,
  941176443, 942338109, 943488142, 944626542, 945753305, 946868430, 947971917, 949063764, 950143969, 951212532,
  952269453, 953314730, 954348362, 955370350, 956380694, 957379392, 958366445, 959341853, 960305616, 961257735,
  962198210, 963127042, 964044231, 964949779, 965843686, 966725953, 967596583, 968455575, 969302932, 970138656,
  970962748, 971775210, 972576044, 973365253, 974142838, 974908802, 975663148, 976405879, 977136997, 977856504,
  978564405, 979260703, 979945400, 980618501, 981280008, 981929926, 982568258, 983195009, 983810182, 984413782,
  985005813, 985586280, 986155187, 986712538, 987258340, 987792596, 988315312, 988826493, 989326145, 989814272,
  990290881, 990755977, 991209566, 991651655, 992082248, 992501353, 992908976, 993305122, 993689800, 994063015,
  994424774, 994775084, 995113953, 995441387, 995757394, 996061982, 996355157, 996636927, 996907301, 997166285,
  997413889, 997650120, 997874987, 998088497, 998290660, 998481483, 998660976, 998829148, 998986007, 999131563,
  999265824, 999388800, 999500500, 999600934, 999690112, 999768042, 999834736, 999890202, 999934452, 999967494,
  999989340, 1000000000, 999999484, 999987803, 999964968, 999930989, 999885877, 999829644, 999762300, 999683857,
  999594326, 999493719, 999382047, 999259322, 999125556, 998980761, 998824948, 998658131, 998480320, 998291529,
  998091771, 997881057, 997659400, 997426814, 997183312, 996928905, 996663609, 996387435, 996100398, 995802511,
  995493787, 995174241, 994843886, 994502736, 994150806, 993788110, 993414661, 993030475, 992635567, 992229950,
  991813639, 991386651, 990948998, 990500698, 990041764, 989572213, 989092060, 988601320, 988100009, 987588144,
  987065739, 986532811, 985989376, 985435450, 984871050, 984296192, 983710893, 983115169, 982509037, 981892514,
  981265617, 980628364, 979980770, 979322854, 978654633, 977976124, 977287345, 976588314, 975879048, 975159566,
  974429885, 973690023, 972939999, 972179831, 971409537, 970629135, 969838645, 969038084, 968227472, 967406827,
  966576169, 965735515, 964884886, 964024300, 963153777, 962273336, 961382996, 960482777, 959572699, 958652781,
  957723043, 956783504, 955834185, 954875105, 953906285, 952927745, 951939505, 950941585, 949934006, 948916787,
  947889950, 946853515, 945807503, 944751934, 943686829, 942612210, 941528096, 940434509, 939331470, 938219000,
  937097120, 935965852, 934825216, 933675235, 932515928, 931347319, 930169428, 928982277, 927785888, 926580282,
  925365481, 924141506, 922908381, 921666126, 920414764, 919154316, 917884805, 916606252, 915318680, 914022111,
  912716568, 911402072, 910078645, 908746311, 907405093, 906055011, 904696091, 903328355, 901951826, 900566529,
  899172486, 897769722, 896358260, 894938125, 893509341, 892071932, 890625924, 889171340, 887708205, 886236545,
  884756385, 883267749, 881770664, 880265154, 878751245, 877228962, 875698332, 874159380, 872612132, 871056614,
  869492853, 867920874, 866340704, 864752369, 863155896, 861551310, 859938640, 858317911, 856689150, 855052383,
  853407639, 851754944, 850094324, 848425807, 846749419, 845065189, 843373143, 841673308, 839965712, 838250382,
  836527346, 834796630, 833058262, 831312271, 829558682, 827797524, 826028824, 824252610, 822468910, 820677750,
  818879159, 817073165, 815259794, 813439075, 811611036, 809775703, 807933105, 806083270, 804226225, 802361998,
  800490616, 798612107, 796726500, 794833821, 792934099, 791027361, 789113635, 787192948, 785265328, 783330803,
  781389400, 779441148, 777486073, 775524203, 773555566, 771580189, 769598100, 767609326, 765613895, 763611835,
  761603171, 759587933, 757566147, 755537841, 753503041, 751461776, 749414072, 747359956, 745299456, 743232599,
  741159412, 739079922, 736994155, 734902139, 732803901, 730699468, 728588866, 726472121, 724349262, 722220314,
  720085304, 717944259, 715797205, 713644169, 711485177, 709320255, 707149430, 704972728, 702790175, 700601798,
  698407622, 696207673, 694001978, 691790562, 689573452, 687350672, 685122249, 682888209, 680648577, 678403378,
  676152638, 673896383, 671634655, 669367497, 667094949, 664817053, 662533850, 660245382, 657951689, 655652811,
  653348787, 651039658, 648725463, 646406240, 644082029, 641752867, 639418794, 637079845, 634736060, 632387475,
  630034128, 627676054, 625313290, 622945873, 620573838, 618197220, 615816055, 613430378, 611040224, 608645626,
  606246620, 603843239, 601435516, 599023485, 596607180, 594186633, 591761877, 589332944, 586899866, 584462675,
  582021403, 579576081, 577126741, 574673413, 572216127, 569754916, 567289807, 564820832, 562348021, 559871402,
  557391006, 554906860, 552418995, 549927438, 547432218, 544933363, 542430901, 539924861, 537415268, 534902152,
  532385538, 529865454, 527341926, 524814982, 522284646, 519750946, 517213907, 514673555, 512129915, 509583013,
  507032873, 504479521, 501922982, 499363279, 496800438, 494234481, 491665435, 489093321, 486518164, 483939987,
  481358813, 478774666, 476187567, 473597541, 471004609, 468408794, 465810118, 463208603, 460604271, 457997143,
  455387242, 452774587, 450159201, 447541105, 444920319, 442296864, 439670761, 437042030, 434410690, 431776763,
  429140269, 426501226, 423859654, 421215574, 418569004, 415919963, 413268470, 410614545, 407958206, 405299472,
  402638360, 399974890, 397309079, 394640945, 391970507, 389297782, 386622787, 383945540, 381266059, 378584360,
  375900461, 373214379, 370526129, 367835730, 365143198, 362448548, 359751798, 357052962, 354352059, 351649103,
  348944110, 346239117, 343534124, 340829131, 338124138, 335419145, 332714152, 330009159, 327304166, 324599173,
  321894180, 319189187, 316484194, 313779201, 311074208, 308369215, 305664222, 302959229, 300254236, 297549243,
  294844250, 292139257, 289434264, 286729271, 284024278, 281319285, 278614292, 275909299, 273204306, 270499313,
  267794320, 265089327, 262384334, 259679341, 256974348, 254269355, 251564362, 248859369, 246154376, 243449383,
  240744390, 238039397, 235334404, 232629411, 229924418, 227219425, 224514432, 221809439, 219104446, 216399453,
  213694460, 210989467, 208284474, 205579481, 202874488, 200169495, 197464502, 194759509, 192054516, 189349523,
  186644530, 183939537, 181234544, 178529551, 175824558, 173119565, 170414572, 167709579, 165004586, 162299593,
  159594600, 156889607, 154184614, 151479621, 148774628, 146069635, 143364642, 140659649, 137954656, 135249663,
  132544670, 129839677, 127134684, 124429691, 121724698, 119019705, 116314712, 113609719, 110904726, 108199733,
  105494740, 102789747, 100084754, 97379761, 94674768, 91969775, 89264782, 86559789, 83854796, 81149803,
  78444810, 75739817, 73034824, 70329831, 67624838, 64919845, 62214852, 59509859, 56804866, 54099873,
  51394880, 48689887, 45984894, 43279901, 40574908, 37869915, 35164922, 32459928, 29754934, 27049940,
  24344946, 21639952, 18934958, 16229964, 13524970, 10819976, 8114982, 5409988, 2704994, 0]

private def u130 : List Nat :=
[0, 341646635, 682573764, 1022781388, 1362269506, 1701038119, 2039087227, 2376416830, 2713026928, 3048917521,
  3384088609, 3718540192, 4052272270, 4385284842, 4717577909, 5049151471, 5380005528, 5710140080, 6039555126, 6368250667,
  6696226703, 7023483233, 7350020258, 7675837778, 8000935792, 8325314301, 8648973305, 8971912803, 9294132796, 9615633283,
  9936414265, 10256475741, 10575817712, 10894440177, 11212343137, 11529526592, 11845990541, 12161734985, 12476759923, 12791065355,
  13104651282, 13417517703, 13729664619, 14041092029, 14351799934, 14661788334, 14971057228, 15279606617, 15587436500, 15894546878,
  16200937750, 16506609117, 16811560979, 17115793335, 17419306186, 17722099532, 18024173372, 18325527707, 18626162537, 18926077862,
  19225273682, 19523749997, 19821506807, 20118544112, 20414861912, 20710460207, 21005338997, 21299498282, 21592938062, 21885658337,
  22177659108, 22468940374, 22759502135, 23049344392, 23338467144, 23626870392, 23914554135, 24201518374, 24487763109, 24773288339,
  25058094065, 25342180287, 25625547005, 25908194218, 26190121927, 26471330132, 26751818833, 27031588030, 27310637723, 27588967911,
  27866578595, 28143469775, 28419641451, 28695093623, 28969826291, 29243839455, 29517133115, 29789707271, 30061561923, 30332697071,
  30603112714, 30872808853, 31141785488, 31410042619, 31677580245, 31944398367, 32210496985, 32475876098, 32740535707, 33004475811,
  33267696410, 33530197505, 33791979095, 34053041180, 34313383760, 34573006835, 34831910405, 35090094470, 35347559029, 35604304083,
  35860329631, 36115635674, 36370222211, 36624089242, 36877236768, 37129664788, 37381373302, 37632362309, 37882631810, 38132181805,
  38381012293, 38629123275, 38876514750, 39123186718, 39369139180, 39614372135, 39858885583, 40102679524, 40345753958, 40588108884,
  40829744303, 41070660215, 41310856619, 41550333516, 41789090906, 42027128788, 42264447163, 42501046030, 42736925390, 42972085242,
  43206525587, 43440246424, 43673247754, 43905529576, 44137091891, 44367934698, 44598057998, 44827461791, 45056146077, 45284110856,
  45511356128, 45737881893, 45963688152, 46188774904, 46413142150, 46636789890, 46859718124, 47081926852, 47303416074, 47524185791,
  47744236002, 47963566708, 48182177910, 48400069607, 48617241800, 48833694489, 49049427674, 49264441356, 49478735534, 49692310209,
  49905165382, 50117301052, 50328717220, 50539413886, 50749391050, 50958648713, 51167186875, 51375005536, 51582104696, 51788484356,
  51994144515, 52199085174, 52403306333, 52606807993, 52809590153, 53011652814, 53212995975, 53413619637, 53613523800, 53812708464,
  54011173629, 54208919295, 54405945462, 54602252129, 54797839297, 54992706966, 55186855136, 55380283806, 55572992977, 55764982648,
  55956252819, 56146803490, 56336634660, 56525746329, 56714138497, 56901811164, 57088764329, 57274997992, 57460512153, 57645306811,
  57829381966, 58012737617, 58195373764, 58377290407, 58558487545, 58738965177, 58918723303, 59097761923, 59276081036, 59453680641,
  59630560738, 59806721326, 59982162405, 60156883974, 60330886032, 60504168580, 60676731616, 60848575140, 61019699151, 61190103649,
  61359788634, 61528754105, 61697000061, 61864526502, 62031333427, 62197420836, 62362788729, 62527437105, 62691365964, 62854575306,
  63017065130, 63178835436, 63339886224, 63500217493, 63659829244, 63818721476, 63976894189, 64134347383, 64291081058, 64447095215,
  64602389853, 64756964973, 64910820574, 65063956657, 65216373223, 65368070271, 65519047802, 65669305817, 65818844316, 65967663300,
  66115762769, 66263142724, 66409803166, 66555744095, 66700965513, 66845467420, 66989249817, 67132312706, 67274656087, 67416279962,
  67557184331, 67697369196, 67836834559, 67975580420, 68113606781, 68250913644, 68387501010, 68523368880, 68658517256, 68792946139,
  68926655531, 69059645433, 69191915847, 69323466774, 69454298216, 69584410175, 69713802652, 69842475648, 69970429165, 70097663205,
  70224177768, 70349972856, 70475048470, 70599404612, 70723041282, 70845958481, 70968156210, 71089634470, 71210393261, 71330432584,
  71449752439, 71568352825, 71686233743, 71803395192, 71919837172, 72035559683, 72150562723, 72264846292, 72378410389, 72491255012,
  72603380160, 72714785831, 72825472024, 72935438736, 73044685966, 73153213711, 73261021969, 73368110738, 73474480015, 73580129798,
  73685060083, 73789270868, 73892762150, 73995533926, 74097586193, 74198918947, 74299532186, 74399425906, 74498600104, 74597054777,
  74694789921, 74791805533, 74888101610, 74983678149, 75078535146, 75172672598, 75266090502, 75358788855, 75450767654, 75542026896,
  75632566579, 75722386699, 75811487254, 75899868242, 75987529661, 76074471508, 76160693781, 76246196479, 76330979600, 76415043142,
  76498387105, 76581011487, 76662916287, 76744101505, 76824567141, 76904313195, 76983339666, 77061646555, 77139233863, 77216101591,
  77292249739, 77367678310, 77442387305, 77516376725, 77589646574, 77662196853, 77734027566, 77805138716, 77875530306, 77945202340,
  78014154821, 78082387754, 78149901144, 78216694995, 78282769312, 78348124101, 78412759367, 78476675116, 78539871354, 78602348087,
  78664105321, 78725143064, 78785461322, 78845060103, 78903939413, 78962099260, 79019539652, 79076260596, 79132262101, 79187544174,
  79242106823, 79295950056, 79349073882, 79401478308, 79453163342, 79504128993, 79554375268, 79603902176, 79652709724, 79700797919,
  79748166769, 79794816282, 79840746464, 79885957321, 79930448860, 79974221087, 80017274007, 80059607625, 80101221945, 80142116971,
  80182292707, 80221749154, 80260486315, 80298504190, 80335802779, 80372382081, 80408242094, 80443382815, 80477804239, 80511506361,
  80544489173, 80576752667, 80608296833, 80639121658, 80669227129, 80698613231, 80727279947, 80755227260, 80782455151, 80808963601,
  80834752590, 80859822096, 80884172098, 80907802575, 80930713504, 80952904862, 80974376628, 80995128779, 81015161292, 81034474145,
  81053067316, 81070940784, 81088094528, 81104528527, 81120242761, 81135237211, 81149511858, 81163066684, 81175901673, 81188016808,
  81199412074, 81210087458, 81220042946, 81229278526, 81237794188, 81245589922, 81252665720, 81259021575, 81264657481, 81269573434,
  81273769431, 81277245470, 81280001551, 81282037675, 81283353844, 81283950063, 81283826337, 81282982673, 81281419080, 81279135568,
  81276132148, 81272408834, 81267965641, 81262802585, 81256919683, 81250316954, 81242994419, 81234952100, 81226190020, 81216708204,
  81206506677, 81195585467, 81183944601, 81171584110, 81158504023, 81144704373, 81130185192, 81114946513, 81098988371, 81082310802,
  81064913841, 81046797525, 81027961892, 81008406980, 80988132827, 80967139473, 80945426957, 80922995318, 80899844596, 80875974832,
  80851386065, 80826078335, 80800051681, 80773306143, 80745841760, 80717658570, 80688756611, 80659135920, 80628796534, 80597738487,
  80565961814, 80533466548, 80500252720, 80466320360, 80431669496, 80396300155, 80360212362, 80323406139, 80285881506, 80247638481,
  80208677079, 80168997312, 80128599189, 80087482716, 80045647896, 80003094727, 79959823205, 79915833321, 79871125062, 79825698410,
  79779553342, 79732689830, 79685107841, 79636807337, 79587788272, 79538050596, 79487594251, 79436419172, 79384525287, 79331912516,
  79278580770, 79224529953, 79169759958, 79114270669, 79058061960, 79001133694, 78943485722, 78885117883, 78826030001, 78766221889,
  78705693342, 78644444140, 78582474044, 78519782835, 78456370310, 78392236285, 78327380591, 78261803076, 78195503603, 78128482056,
  78060738330, 77992272334, 77923083992, 77853173242, 77782540035, 77711184336, 77639106123, 77566305386, 77492782127, 77418536359,
  77343568108, 77267877409, 77191464310, 77114328867, 77036471146, 76957891223, 76878589184, 76798565122, 76717819139, 76636351345,
  76554161857, 76471250800, 76387618306, 76303264514, 76218189568, 76132393618, 76045876820, 75958639336, 75870681331, 75782002975,
  75692604442, 75602485910, 75511647561, 75420089584, 75327812182, 75234815558, 75141099916, 75046665462, 74951512402, 74855640942,
  74759051289, 74661743647, 74563718226, 74464975234, 74365514877, 74265337358, 74164442878, 74062831635, 73960503824, 73857459636,
  73753699258, 73649222873, 73544030659, 73438122790, 73331499434, 73224160753, 73116106903, 73007338035, 72897854294, 72787655819,
  72676742741, 72565115183, 72452773258, 72339717070, 72225946715, 72111462278, 71996263832, 71880351441, 71763725156, 71646385018,
  71528331054, 71409563278, 71290081690, 71169886279, 71048977020, 70927353869, 70805016769, 70681965646, 70558200407, 70433720945,
  70308527131, 70182618821, 70055995848, 69928658026, 69800605149, 69671836987, 69542353288, 69412153777, 69281238154, 69149606093,
  69017257242, 68884191222, 68750407624, 68615906010, 68480685913, 68344746832, 68208088234, 68070709549, 67932610171, 67793789455,
  67654246716, 67513981228, 67372992220, 67231278874, 67088840325, 66945675656, 66801783897, 66657164018, 66511814931, 66365735482,
  66218924448, 66071380533, 65923102363, 65774088479, 65624337329, 65473847262, 65322616518, 65170643214, 65017925334, 64864460708,
  64710246993, 64555281633, 64399566751, 64243104515, 64085896973, 63927946012, 63769253564, 63609821525, 63449652474, 63288747630,
  63127108818, 62964737828, 62801636413, 62637806286, 62473249126, 62307966572, 62141960227, 61975231611, 61807782251, 61639613638,
  61470727225, 61301124426, 61130806618, 60959775091, 60788031147, 60615576048, 60442411019, 60268537245, 60093955823, 59918667861,
  59742674428, 59565976554, 59388575229, 59210471404, 59031665989, 58852159855, 58671953779, 58491048550, 58309444916, 58127143585,
  57944145223, 57760450454, 57576060535, 57390977239, 57205200930, 57018732044, 56831570858, 56643717604, 56455172587, 56265935948,
  56076007782, 55885388869, 55694079205, 55502078738, 55309387368, 55116004947, 54921931277, 54727166110, 54531709280, 54335560436,
  54138719174, 53941185039, 53742957658, 53544036465, 53344420839, 53144110244, 52943103943, 52741401582, 52539002449, 52335905621,
  52132110113, 51927614875, 51722418793, 51516520846, 51309919785, 51102614289, 50894602968, 50685884359, 50476457096, 50266319563,
  50055470064, 49843906823, 49631628246, 49418632525, 49204917364, 48990480797, 48775320669, 48559434556, 48342820251, 48125475103,
  47907396752, 47688582285, 47469028973, 47248733889, 47027693966, 46805906040, 46583366783, 46360072698, 46136020169, 45911205425,
  45685624538, 45459273425, 45232147788, 45004243329, 44775555359, 44546078980, 44315809074, 44084740286, 43852867009, 43620183374,
  43386683221, 43152360088, 42917207184, 42681217451, 42444383333, 42206696855, 41968149590, 41728732609, 41488436431, 41247250968,
  41005165452, 40762168385, 40518247349, 40273388937, 40027578599, 39780800439, 39533036970, 39284268751, 39034473938, 38783627620,
  38531700100, 38279296932, 38026426038, 37773074039, 37519221951, 37264877715, 37010038450, 36754794852, 36498972620, 36242652041,
  35985830102, 35728503751, 35470669892, 35212325388, 34953467056, 34694091671, 34434190057, 34173764802, 33912812537, 33651329846,
  33389313261, 33126759263, 32863658089, 32600012312, 32335818251, 32071072180, 31805770290, 31539902260, 31273470649, 31006471493,
  30738900737, 30470754272, 30202027922, 29932717445, 29662818524, 29392319846, 29121223883, 28849526097, 28577221869, 28304306499,
  28030775206, 27756710896, 27482181947, 27207007021, 26931195730, 26654727795, 26377597715, 26099815278, 25821359396, 25542224276,
  25262499034, 24982082478, 24700968427, 24419150605, 24136622574, 23853377779, 23569409543, 23284728163, 22999309476, 22713146361,
  22426231502, 22138575454, 21850152536, 21560954959, 21270993431, 20980241014, 20688746901, 20396464233, 20103364754, 19809439459,
  19514679070, 19219074091, 18922635632, 18625332782, 18327155259, 18028092523, 17728133693, 17427290081, 17125527673, 16822834612,
  16519198710, 16214641709, 15909134459, 15602611577, 15295113611, 14986614089, 14677075896, 14366524891, 14054900914, 13742239389,
  13428465921, 13113601710, 12797617966, 12480493865, 12162213497, 11842752589, 11522085664, 11200193824, 10877053435, 10552639998,
  10226929788, 9899890494, 9571518080, 9241757215, 8910576070, 8577941087, 8243816532, 7908164210, 7570944341, 7232113370,
  6891625872, 6549432508, 6205491832, 5859731980, 5512091154, 5162502325, 4810891971, 4457179403, 4101276196, 3743083788,
  3382496619, 3019383594, 2653603748, 2284994979, 1913367701, 1538499393, 1160118395, 777892929, 391402528, 0]

private def c169_out : List Nat :=
[0, 320097417, 639558899, 958384164, 1276572930, 1594124916, 1911039842, 2227317429, 2542957398, 2857959471,
  3172323371, 3486048821, 3799135546, 4111583270, 4423391718, 4734560617, 5045089694, 5354978676, 5664227291, 5972835268,
  6280802337, 6588128228, 6894812673, 7200855403, 7506256150, 7811014648, 8115130630, 8418603831, 8721433986, 9023620830,
  9325164101, 9626063535, 9926318871, 10225929847, 10524896203, 10823217679, 11120894015, 11417924953, 11714310235, 12010049603,
  12305142802, 12599589575, 12893389667, 13186542824, 13479048792, 13770907318, 14062118150, 14352681036, 14642595725, 14931861967,
  15220479512, 15508448111, 15795767516, 16082437479, 16368457753, 16653828093, 16938548252, 17222617986, 17506037051, 17788805203,
  18070922200, 18352387799, 18633201759, 18913363839, 19192873799, 19471731399, 19749936401, 20027488567, 20304387659, 20580633440,
  20856225675, 21131164127, 21405448563, 21679078748, 21952054448, 22224375431, 22496041465, 22767052318, 23037407759, 23307107558,
  23576151486, 23844539314, 24112270813, 24379345756, 24645763916, 24911525067, 25176628983, 25441075440, 25704864212, 25967995077,
  26230467811, 26492282191, 26753437996, 27013935005, 27273772997, 27532951752, 27791471051, 28049330676, 28306530408, 28563070030,
  28818949326, 29074168079, 29328726074, 29582623096, 29835858931, 30088433365, 30340346186, 30591597181, 30842186138, 31092112847,
  31341377097, 31589978678, 31837917381, 32085192997, 32331805319, 32577754139, 32823039251, 33067660448, 33311617526, 33554910279,
  33797538503, 34039501995, 34280800551, 34521433970, 34761402050, 35000704589, 35239341387, 35477312245, 35714616963, 35951255343,
  36187227187, 36422532297, 36657170477, 36891141531, 37124445263, 37357081478, 37589049982, 37820350582, 38050983085, 38280947298,
  38510243029, 38738870088, 38966828284, 39194117427, 39420737328, 39646687798, 39871968650, 40096579695, 40320520747, 40543791620,
  40766392129, 40988322088, 41209581314, 41430169622, 41650086829, 41869332753, 42087907212, 42305810025, 42523041011, 42739599991,
  42955486784, 43170701212, 43385243097, 43599112261, 43812308527, 44024831718, 44236681659, 44447858174, 44658361089, 44868190230,
  45077345423, 45285826496, 45493633276, 45700765591, 45907223270, 46113006142, 46318114038, 46522546787, 46726304221, 46929386172,
  47131792471, 47333522952, 47534577447, 47734955791, 47934657817, 48133683361, 48332032257, 48529704342, 48726699451, 48923017422,
  49118658092, 49313621298, 49507906879, 49701514673, 49894444520, 50086696259, 50278269731, 50469164775, 50659381233, 50848918946,
  51037777756, 51225957506, 51413458038, 51600279195, 51786420822, 51971882762, 52156664860, 52340766961, 52524188910, 52706930553,
  52888991737, 53070372308, 53251072114, 53431091003, 53610428823, 53789085422, 53967060650, 54144354356, 54320966391, 54496896605,
  54672144849, 54846710974, 55020594833, 55193796278, 55366315162, 55538151338, 55709304661, 55879774985, 56049562165, 56218666057,
  56387086516, 56554823400, 56721876565, 56888245869, 57053931170, 57218932326, 57383249197, 57546881643, 57709829524, 57872092701,
  58033671035, 58194564388, 58354772623, 58514295603, 58673133191, 58831285252, 58988751650, 59145532251, 59301626921, 59457035526,
  59611757933, 59765794010, 59919143626, 60071806649, 60223782949, 60375072395, 60525674859, 60675590211, 60824818324, 60973359069,
  61121212320, 61268377950, 61414855834, 61560645846, 61705747862, 61850161757, 61993887408, 62136924692, 62279273487, 62420933671,
  62561905123, 62702187722, 62841781348, 62980685882, 63118901204, 63256427196, 63393263741, 63529410721, 63664868019, 63799635518,
  63933713103, 64067100659, 64199798071, 64331805224, 64463122005, 64593748300, 64723683996, 64852928981, 64981483142, 65109346368,
  65236518548, 65362999570, 65488789324, 65613887700, 65738294588, 65862009878, 65985033461, 66107365227, 66229005068, 66349952875,
  66470208540, 66589771955, 66708643012, 66826821602, 66944307618, 67061100952, 67177201496, 67292609142, 67407323782, 67521345309,
  67634673614, 67747308589, 67859250125, 67970498114, 68081052447, 68190913014, 68300079706, 68408552412, 68516331022, 68623415424,
  68729805508, 68835501163, 68940502278, 69044808741, 69148420441, 69251337267, 69353559108, 69455085853, 69555917392, 69656053614,
  69755494410, 69854239669, 69952289283, 70049643143, 70146301140, 70242263167, 70337529117, 70432098883, 70525972358, 70619149438,
  70711630018, 70803413994, 70894501262, 70984891720, 71074585267, 71163581801, 71251881223, 71339483433, 71426388333, 71512595826,
  71598105815, 71682918204, 71767032899, 71850449806, 71933168832, 72015189886, 72096512876, 72177137713, 72257064309, 72336292575,
  72414822425, 72492653773, 72569786535, 72646220627, 72721955967, 72796992474, 72871330067, 72944968666, 73017908194, 73090148573,
  73161689727, 73232531581, 73302674061, 73372117093, 73440860605, 73508904525, 73576248784, 73642893311, 73708838038, 73774082897,
  73838627821, 73902472743, 73965617599, 74028062323, 74089806852, 74150851123, 74211195072, 74270838638, 74329781760, 74388024377,
  74445566428, 74502407854, 74558548595, 74613988593, 74668727789, 74722766124, 74776103541, 74828739982, 74880675389, 74931909704,
  74982442870, 75032274829, 75081405524, 75129834897, 75177562890, 75224589445, 75270914503, 75316538006, 75361459894, 75405680107,
  75449198584, 75492015264, 75534130085, 75575542984, 75616253897, 75656262759, 75695569504, 75734174064, 75772076371, 75809276354,
  75845773941, 75881569058, 75916661630, 75951051579, 75984738826, 76017723289, 76050004884, 76081583524, 76112459119, 76142631577,
  76172100803, 76200866698, 76228929159, 76256288081, 76282943353, 76308894862, 76334142489, 76358686111, 76382525600, 76405660822,
  76428091638, 76449817902, 76470839462, 76491156159, 76510767826, 76529674287, 76547875380, 76565370958, 76582160890, 76598245056,
  76613623350, 76628295676, 76642261952, 76655522105, 76668076075, 76679923813, 76691065281, 76701500450, 76711229304, 76720251836,
  76728568049, 76736177957, 76743081582, 76749278957, 76754770124, 76759555133, 76763634045, 76767006928, 76769673859, 76771634925,
  76772890221, 76773439850, 76773283923, 76772422559, 76770855884, 76768584031, 76765607141, 76761925362, 76757538848, 76752447760,
  76746652265, 76740152537, 76732948756, 76725041108, 76716429784, 76707114981, 76697096903, 76686375758, 76674951760, 76662825126,
  76649996080, 76636464852, 76622231673, 76607296781, 76591660416, 76575322823, 76558284251, 76540544952, 76522105182, 76502965200,
  76483125268, 76462585652, 76441346621, 76419408445, 76396771398, 76373435756, 76349401796, 76324669800, 76299240049, 76273112827,
  76246288419, 76218767112, 76190549194, 76161634954, 76132024682, 76101718668, 76070717204, 76039020582, 76006629093, 75973543030,
  75939762684, 75905288348, 75870120312, 75834258867, 75797704303, 75760456912, 75722516991, 75683884835, 75644560736, 75604544986,
  75563837874, 75522439685, 75480350704, 75437571211, 75394101488, 75349941811, 75305092455, 75259553690, 75213325783, 75166408995,
  75118803585, 75070509806, 75021527908, 74971858135, 74921500726, 74870455916, 74818723933, 74766305001, 74713199337, 74659407153,
  74604928656, 74549764046, 74493913518, 74437377259, 74380155447, 74322248255, 74263655847, 74204378379, 74144415999, 74083768845,
  74022437048, 73960420729, 73897719999, 73834334960, 73770265703, 73705512310, 73640074853, 73573953390, 73507147970, 73439658630,
  73371485393, 73302628271, 73233087262, 73162862351, 73091953509, 73020360693, 72948083845, 72875122891, 72801477743, 72727148295,
  72652134425, 72576435992, 72500052839, 72422984788, 72345231643, 72266793188, 72187669186, 72107859378, 72027363483, 71946181196,
  71864312187, 71781756101, 71698512556, 71614581142, 71529961421, 71444652922, 71358655145, 71271967555, 71184589582, 71096520618,
  71007760015, 70918307085, 70828161094, 70737321261, 70645786754, 70553556688, 70460630118, 70367006035, 70272683362, 70177660944,
  70081937541, 69985511817, 69888382327, 69790547492, 69692009181, 69592769605, 69492831124, 69392195526, 69290864576, 69188839994,
  69086123503, 68982716806, 68878621584, 68773839496, 68668372156, 68562221182, 68455388170, 68347874696, 68239682314, 68130812530,
  68021266803, 67911046624, 67800153517, 67688588876, 67576354046, 67463450462, 67349879509, 67235642580, 67120741187, 67005176622,
  66888950127, 66772062951, 66654516379, 66536311618, 66417449852, 66297932245, 66177759937, 66056934048, 65935455707, 65813326019,
  65690546039, 65567116799, 65443039340, 65318314681, 65192943882, 65066927917, 64940267643, 64812963959, 64685017740, 64556430394,
  64427202288, 64297334263, 64166827137, 64035681705, 63903898738, 63771478985, 63638423171, 63504731999, 63370406112, 63235446165,
  63099852789, 62963626591, 62826768154, 62689278037, 62551156738, 62412404767, 62273022608, 62133010722, 61992369544, 61851099445,
  61709200809, 61566673995, 61423519335, 61279737134, 61135327673, 60990291203, 60844627951, 60698338073, 60551421740, 60403879096,
  60255710255, 60106915304, 59957494300, 59807447790, 59656776724, 59505480972, 59353560462, 59201015002, 59047844369, 58894048399,
  58739626805, 58584579266, 58428905990, 58272606587, 58115680631, 57958127662, 57799947184, 57641138666, 57481701539, 57321635300,
  57160939306, 56999612874, 56837655282, 56675065876, 56511843854, 56347988370, 56183498649, 56018373760, 55852613069, 55686215668,
  55519180487, 55351506409, 55183192269, 55014236852, 54844639017, 54674397446, 54503510768, 54331977557, 54159796332, 53986965688,
  53813484025, 53639349684, 53464560943, 53289116218, 53113013763, 52936251455, 52758827423, 52580739651, 52401985914, 52222564154,
  52042471969, 51861707180, 51680267181, 51498149507, 51315351537, 51131870541, 50947703713, 50762848118, 50577300687, 50391058259,
  50204117550, 50016475151, 49828127532, 49639070993, 49449301832, 49258816040, 49067609444, 48875677696, 48683016262, 48489620409,
  48295485195, 48100605450, 47904975765, 47708590471, 47511443685, 47313529133, 47114840213, 46915369963, 46715111027, 46514055613,
  46312195450, 46109521731, 45906025074, 45701695375, 45496521751, 45290492421, 45083594544, 44875814031, 44667135256, 44457540701,
  44247010422, 44035520381, 43823640799, 43611431515, 43398919775, 43186011157, 42972703859, 42758991793, 42544877383, 42330358770,
  42115434073, 41900101393, 41684354421, 41468195609, 41251622997, 41034634602, 40817228423, 40599397915, 40381136447, 40162451063,
  39943348889, 39723809313, 39503825478, 39283413930, 39062567778, 38841289560, 38619600967, 38397466223, 38174878184, 37951839342,
  37728357124, 37504419325, 37280023515, 37055167226, 36829847980, 36604063257, 36377815611, 36151102494, 35923916152, 35696253929,
  35468118413, 35239506915, 35010427356, 34780866353, 34550804920, 34320250995, 34089201695, 33857747712, 33625714743, 33393183072,
  33160149683, 32926611520, 32692565486, 32458008439, 32222937194, 31987348522, 31751233244, 31514593945, 31277427252, 31039729746,
  30801497955, 30562728356, 30323411184, 30083549007, 29843138140, 29602174854, 29360655337, 29118569262, 28875919185, 28632701138,
  28388911060, 28144544839, 27899598295, 27654067181, 27407947176, 27161226960, 26913909003, 26665988760, 26417461609, 26168322844,
  25918567678, 25668279012, 25417525219, 25166124954, 24914087825, 24661393546, 24408036611, 24154026801, 23899343022, 23643979474,
  23388025267, 23131379202, 22874035091, 22615986651, 22357227437, 22097750886, 21837550312, 21576636006, 21314983796, 21052586553,
  20789436952, 20525545539, 20260886625, 19995452410, 19729253592, 19462263224, 19194530489, 18926008516, 18656669040, 18386503043,
  18115501236, 17843654111, 17570972765, 17297426273, 17023004341, 16747696415, 16471491599, 16194401190, 15916391158, 15637449631,
  15357564404, 15076757201, 14794998853, 14512223959, 14228473047, 13943719624, 13657926553, 13371119671, 13083238793, 12794319319,
  12504286828, 12213162492, 11920917492, 11627530973, 11332986994, 11037261247, 10740328219, 10442168974, 10142759837, 9842076265,
  9540094488, 9236782145, 8932135147, 8626098106, 8318639132, 8009724601, 7699318707, 7387383178, 7073878149, 6758759972,
  6441983119, 6123498138, 5803263457, 5481207073, 5157267028, 4831376116, 4503460609, 4173439583, 3841224336, 3506715981,
  3169808567, 2830370523, 2488260286, 2143314986, 1795344015, 1444123419, 1089379390, 730776567, 367887322, 0]

private def c170_m0 : List Nat :=
[0, 288100334, 575598441, 862494278, 1148787801, 1434478969, 1719567738, 2004054066, 2287937911, 2571219230,
  2853897982, 3135974124, 3417447614, 3698318410, 3978586471, 4258251755, 4537314221, 4815773828, 5093630534, 5370884298,
  5647535080, 5923582838, 6199027532, 6473869121, 6748107565, 7021742824, 7294774858, 7567203626, 7839029089, 8110251206,
  8380869939, 8650885248, 8920297093, 9189105435, 9457310236, 9724911456, 9991909057, 10258303000, 10524093246, 10789279758,
  11053862497, 11317841425, 11581216504, 11843987696, 12106154964, 12367718271, 12628677579, 12889032851, 13148784051, 13407931141,
  13666474085, 13924412846, 14181747388, 14438477675, 14694603671, 14950125340, 15205042646, 15459355554, 15713064028, 15966168033,
  16218667534, 16470562496, 16721852885, 16972538666, 17222619804, 17472096266, 17720968017, 17969235023, 18216897251, 18463954667,
  18710407237, 18956254929, 19201497709, 19446135544, 19690168402, 19933596250, 20176419055, 20418636785, 20660249408, 20901256892,
  21141659205, 21381456316, 21620648193, 21859234804, 22097216119, 22334592106, 22571362735, 22807527974, 23043087793, 23278042162,
  23512391050, 23746134427, 23979272263, 24211804527, 24443731190, 24675052223, 24905767596, 25135877279, 25365381243, 25594279459,
  25822571898, 26050258530, 26277339327, 26503814260, 26729683301, 26954946420, 27179603589, 27403654780, 27627099964, 27849939113,
  28072172199, 28293799193, 28514820068, 28735234795, 28955043347, 29174245695, 29392841812, 29610831670, 29828215241, 30044992497,
  30261163411, 30476727955, 30691686102, 30906037824, 31119783094, 31332921884, 31545454168, 31757379918, 31968699107, 32179411708,
  32389517694, 32599017038, 32807909714, 33016195694, 33223874952, 33430947462, 33637413197, 33843272130, 34048524235, 34253169486,
  34457207857, 34660639323, 34863463857, 35065681433, 35267292026, 35468295610, 35668692160, 35868481650, 36067664056, 36266239352,
  36464207514, 36661568516, 36858322335, 37054468945, 37250008323, 37444940444, 37639265285, 37832982821, 38026093029, 38218595886,
  38410491368, 38601779452, 38792460116, 38982533337, 39171999092, 39360857359, 39549108115, 39736751339, 39923787009, 40110215104,
  40296035603, 40481248484, 40665853727, 40849851311, 41033241216, 41216023422, 41398197908, 41579764656, 41760723646, 41941074858,
  42120818274, 42299953876, 42478481645, 42656401563, 42833713612, 43010417774, 43186514032, 43362002370, 43536882770, 43711155216,
  43884819692, 44057876182, 44230324670, 44402165141, 44573397580, 44744021972, 44914038303, 45083446558, 45252246724, 45420438786,
  45588022732, 45754998548, 45921366222, 46087125741, 46252277093, 46416820267, 46580755250, 46744082031, 46906800599, 47068910944,
  47230413055, 47391306922, 47551592534, 47711269883, 47870338958, 48028799751, 48186652253, 48343896455, 48500532349, 48656559927,
  48811979181, 48966790103, 49120992686, 49274586923, 49427572808, 49579950333, 49731719492, 49882880279, 50033432688, 50183376712,
  50332712347, 50481439586, 50629558425, 50777068858, 50923970881, 51070264488, 51215949675, 51361026437, 51505494770, 51649354670,
  51792606132, 51935249152, 52077283726, 52218709849, 52359527518, 52499736729, 52639337477, 52778329759, 52916713570, 53054488907,
  53191655765, 53328214140, 53464164028, 53599505424, 53734238324, 53868362723, 54001878616, 54134785998, 54267084864, 54398775208,
  54529857024, 54660330306, 54790195048, 54919451243, 55048098883, 55176137961, 55303568469, 55430390398, 55556603739, 55682208482,
  55807204617, 55931592133, 56055371019, 56178541262, 56301102849, 56423055766, 56544399998, 56665135531, 56785262350, 56904780439,
  57023689782, 57141990362, 57259682163, 57376765168, 57493239361, 57609104724, 57724361241, 57839008894, 57953047666, 58066477540,
  58179298500, 58291510528, 58403113608, 58514107724, 58624492859, 58734268998, 58843436125, 58951994225, 59059943283, 59167283284,
  59274014215, 59380136062, 59485648812, 59590552452, 59694846971, 59798532357, 59901608599, 60004075687, 60105933612, 60207182364,
  60307821935, 60407852317, 60507273504, 60606085489, 60704288266, 60801881831, 60898866180, 60995241309, 61091007217, 61186163901,
  61280711360, 61374649595, 61467978606, 61560698394, 61652808962, 61744310313, 61835202451, 61925485381, 62015159109, 62104223642,
  62192678986, 62280525150, 62367762144, 62454389977, 62540408660, 62625818204, 62710618622, 62794809928, 62878392136, 62961365260,
  63043729317, 63125484323, 63206630295, 63287167252, 63367095213, 63446414197, 63525124226, 63603225320, 63680717502, 63757600794,
  63833875220, 63909540804, 63984597571, 64059045547, 64132884758, 64206115230, 64278736992, 64350750071, 64422154497, 64492950299,
  64563137507, 64632716151, 64701686263, 64770047874, 64837801016, 64904945722, 64971482025, 65037409958, 65102729554, 65167440848,
  65231543874, 65295038667, 65357925261, 65420203691, 65481873993, 65542936201, 65603390351, 65663236478, 65722474618, 65781104805,
  65839127075, 65896541463, 65953348004, 66009546733, 66065137684, 66120120891, 66174496388, 66228264208, 66281424384, 66333976949,
  66385921934, 66437259370, 66487989288, 66538111718, 66587626689, 66636534228, 66684834363, 66732527120, 66779612524, 66826090599,
  66871961368, 66917224852, 66961881072, 67005930046, 67049371792, 67092206325, 67134433660, 67176053808, 67217066780, 67257472585,
  67297271229, 67336462717, 67375047051, 67413024230, 67450394252, 67487157113, 67523312804, 67558861315, 67593802633, 67628136741,
  67661863620, 67694983248, 67727495598, 67759400640, 67790698341, 67821388663, 67851471565, 67880947002, 67909814923, 67938075273,
  67965727993, 67992773018, 68019210278, 68045039697, 68070261193, 68094874679, 68118880060, 68142277235, 68165066095, 68187246524,
  68208818397, 68229781580, 68250135931, 68269881315, 68289017608, 68307544697, 68325462479, 68342770862, 68359469761, 68375559100,
  68391038810, 68405908830, 68420169107, 68433819597, 68446860261, 68459291068, 68471111996, 68482323027, 68492924152, 68502915368,
  68512296678, 68521068091, 68529229623, 68536781296, 68543723138, 68550055182, 68555777466, 68560890036, 68565392942, 68569286241,
  68572569993, 68575244264, 68577309124, 68578764649, 68579610918, 68579848015, 68579476027, 68578495046, 68576905168, 68574706492,
  68571899121, 68568483162, 68564458725, 68559825922, 68554584871, 68548735691, 68542278503, 68535213433, 68527540608, 68519260160,
  68510372221, 68500876925, 68490774409, 68480064810, 68468748269, 68456824928, 68444294929, 68431158418, 68417415540, 68403066442,
  68388111272, 68372550179, 68356383312, 68339610821, 68322232856, 68304249568, 68285661108, 68266467627, 68246669276, 68226266205,
  68205258564, 68183646503, 68161430170, 68138609714, 68115185282, 68091157020, 68066525072, 68041289583, 68015450694, 67989008545,
  67961963275, 67934315021, 67906063917, 67877210098, 67847753703, 67817694867, 67787033723, 67755770400, 67723905023, 67691437715,
  67658368594, 67624697775, 67590425370, 67555551489, 67520076236, 67483999710, 67447322006, 67410043213, 67372163415, 67333682692,
  67294601116, 67254918756, 67214635673, 67173751924, 67132267557, 67090182616, 67047497138, 67004211152, 66960324683, 66915837749,
  66870750359, 66825062516, 66778774213, 66731885436, 66684396162, 66636306360, 66587615989, 66538325000, 66488433333, 66437940919,
  66386847680, 66335153525, 66282858355, 66229962059, 66176464516, 66122365593, 66067665144, 66012363011, 65956459023, 65899952998,
  65842844738, 65785134033, 65726820658, 65667904373, 65608384923, 65548262039, 65487535433, 65426204803, 65364269829, 65301730173,
  65238585478, 65174835369, 65110479451, 65045517308, 64979948505, 64913772584, 64846989065, 64779597443, 64711597190, 64642987751,
  64573768544, 64503938961, 64433498363, 64362446081, 64290781415, 64218503631, 64145611960, 64072105595, 63997983690, 63923245358,
  63847889668, 63771915640, 63695322246, 63618108402, 63540272968, 63461814738, 63382732440, 63303024724, 63222690156, 63141727208,
  63060134242, 62977909489, 62895054383, 62811570342, 62727459125, 62642722643, 62557362239, 62471379238, 62384774922, 62297550578,
  62209707476, 62121246867, 62032169984, 61942478015, 61852172155, 61761253581, 61669723452, 61577582908, 61484833043, 61391474906,
  61297509582, 61202938191, 61107761724, 61011981128, 60915597441, 60818611654, 60721024767, 60622837902, 60524051963, 60424667809,
  60324686306, 60224108360, 60122934800, 60021166435, 59918804055, 59815848431, 59712300315, 59608160469, 59503429636, 59398108508,
  59292197758, 59185698071, 59078610111, 58970934585, 58862672118, 58753823218, 58644388438, 58534368311, 58423763899, 58312575233,
  58200802816, 58088447131, 57975508640, 57861987784, 57747884982, 57633200633, 57517935114, 57402088746, 57285661863, 57168654778,
  57051067781, 56932901141, 56814155103, 56694829855, 56574925598, 56454442511, 56333380749, 56211740444, 56089521666, 55966724500,
  55843349008, 55719395227, 55594863169, 55469752823, 55344064151, 55217797091, 55090951515, 54963527310, 54835524337, 54706942430,
  54577781397, 54448041019, 54317721565, 54186823705, 54055347040, 53923291227, 53790655808, 53657440295, 53523644259, 53389267150,
  53254308388, 53118767920, 52982645098, 52845939242, 52708649638, 52570775538, 52432316162, 52293270693, 52153638380, 52013418335,
  51872609633, 51731211310, 51589222471, 51446642076, 51303469043, 51159702361, 51015340865, 50870383688, 50724829691, 50578677576,
  50431926000, 50284573572, 50136618854, 49988060482, 49838896918, 49689126572, 49538747801, 49387758909, 49236158275, 49083944088,
  48931114478, 48777667514, 48623601404, 48468914195, 48313603561, 48157667428, 48001103578, 47843909588, 47686083201, 47527621820,
  47368523070, 47208784153, 47048402413, 46887375038, 46725699112, 46563371641, 46400389506, 46236749457, 46072448150, 45907482123,
  45741847790, 45575541445, 45408559214, 45240897222, 45072551291, 44903517080, 44733790076, 44563365581, 44392238700, 44220404332,
  44047857150, 43874591590, 43700601830, 43525881838, 43350425193, 43174225148, 42997274600, 42819566055, 42641091586, 42461842792,
  42281810738, 42100985920, 41919358114, 41736916326, 41553648667, 41369542197, 41184582734, 40998754571, 40812040118, 40624419374,
  40435868271, 40246929367, 40057600922, 39867942775, 39677982172, 39487624691, 39296868530, 39105707600, 38914144327, 38722176851,
  38529803291, 38337021748, 38143825913, 37950218238, 37756196763, 37561759505, 37366904463, 37171625092, 36975914761, 36779780514,
  36583229477, 36386241038, 36188808340, 35990947929, 35792652914, 35593925833, 35394788377, 35195204770, 34995167868, 34794680163,
  34593749082, 34392362420, 34190517747, 33988212595, 33785444486, 33582210900, 33378514391, 33174352411, 32969717206, 32764606120,
  32559021741, 32352961380, 32146432958, 31939423092, 31731912796, 31523910008, 31315411845, 31106508999, 30897027167, 30687046633,
  30476564381, 30265577355, 30054082458, 29842076548, 29629556440, 29416518905, 29202954764, 28988866601, 28774251045, 28559104676,
  28343424022, 28127205560, 27910439525, 27693128485, 27475268755, 27256856606, 27037888226, 26818353288, 26598254348, 26377587438,
  26156348497, 25934533413, 25712138006, 25489158029, 25265589161, 25041420082, 24816653262, 24591284156, 24365308142, 24138720514,
  23911516485, 23683778956, 23455576300, 23226727172, 22997241180, 22767098038, 22536292240, 22304833567, 22072700925, 21839888514,
  21606485444, 21372390516, 21137597542, 20902100239, 20665892162, 20428966748, 20191317311, 19952954142, 19713853069, 19474006963,
  19233408499, 18992068223, 18749960446, 18507077368, 18263429687, 18018990456, 17773808858, 17527838022, 17281049683, 17033434823,
  16784984153, 16535688165, 16285557956, 16034562601, 15782691806, 15529935017, 15276281338, 15021742066, 14766283171, 14509892781,
  14252558691, 13994302625, 13735095414, 13474871657, 13213671882, 12951469596, 12688227662, 12423971917, 12158642176, 11892273839,
  11624792485, 11356219286, 11086525423, 10815690041, 10543697199, 10270522589, 9996140698, 9720532590, 9443674590, 9165542155,
  8886111515, 8605350309, 8323254448, 8039768544, 7754860707, 7468497313, 7180642556, 6891258164, 6600304272, 6307737232,
  6013511516, 5717577672, 5419894128, 5120388881, 4818999973, 4515660198, 4210295828, 3902825939, 3593161829, 3281204611,
  2966848334, 2649961427, 2330402327, 2008008164, 1682588330, 1353918871, 1021725979, 685674293, 345336185, 0]

private def c170_out : List Nat :=
[0, 286024916, 571450241, 856275951, 1140502024, 1424128436, 1707155166, 1989582190, 2271409486, 2552637032,
  2833264805, 3113292783, 3392720943, 3671549264, 3949777723, 4227406298, 4504434967, 4780863708, 5056692499, 5331921318,
  5606550143, 5880578953, 6154007726, 6426836440, 6699065075, 6970693608, 7241722018, 7512150285, 7781978386, 8051206301,
  8319834009, 8587861489, 8855288720, 9122115681, 9388342351, 9653968710, 9918994737, 10183420412, 10447245715, 10710470625,
  10973095122, 11235119186, 11496542796, 11757365933, 12017588578, 12277210710, 12536232310, 12794653358, 13052473835, 13309693721,
  13566312997, 13822331644, 14077749643, 14332566974, 14586783619, 14840399559, 15093414776, 15345829251, 15597642965, 15848855900,
  16099468037, 16349479359, 16598889847, 16847699483, 17095908250, 17343516129, 17590523103, 17836929154, 18082734265, 18327938418,
  18572541596, 18816543782, 19059944959, 19302745109, 19544944216, 19786542263, 20027539233, 20267935109, 20507729875, 20746923515,
  20985516012, 21223507349, 21460897511, 21697686482, 21933874245, 22169460785, 22404446085, 22638830130, 22872612904, 23105794392,
  23338374578, 23570353447, 23801730983, 24032507171, 24262681995, 24492255441, 24721227493, 24949598136, 25177367355, 25404535135,
  25631101461, 25857066318, 26082429692, 26307191567, 26531351929, 26754910763, 26977868054, 27200223787, 27421977947, 27643130520,
  27863681491, 28083630845, 28302978568, 28521724644, 28739869059, 28957411798, 29174352846, 29390692189, 29606429812, 29821565700,
  30036099838, 30250032211, 30463362804, 30676091603, 30888218593, 31099743759, 31310667086, 31520988559, 31730708164, 31939825885,
  32148341708, 32356255618, 32563567600, 32770277640, 32976385722, 33181891832, 33386795955, 33591098076, 33794798181, 33997896255,
  34200392283, 34402286251, 34603578144, 34804267948, 35004355648, 35203841229, 35402724678, 35601005980, 35798685121, 35995762086,
  36192236862, 36388109434, 36583379788, 36778047911, 36972113789, 37165577408, 37358438754, 37550697814, 37742354575, 37933409023,
  38123861145, 38313710928, 38502958358, 38691603424, 38879646112, 39067086410, 39253924305, 39440159785, 39625792838, 39810823451,
  39995251613, 40179077312, 40362300537, 40544921276, 40726939518, 40908355252, 41089168466, 41269379151, 41448987295, 41627992888,
  41806395920, 41984196381, 42161394261, 42337989550, 42513982239, 42689372319, 42864159781, 43038344615, 43211926813, 43384906367,
  43557283268, 43729057509, 43900229081, 44070797977, 44240764190, 44410127712, 44578888536, 44747046656, 44914602065, 45081554757,
  45247904725, 45413651964, 45578796468, 45743338231, 45907277249, 46070613516, 46233347028, 46395477780, 46557005767, 46717930985,
  46878253431, 47037973101, 47197089991, 47355604098, 47513515418, 47670823949, 47827529688, 47983632633, 48139132781, 48294030130,
  48448324678, 48602016423, 48755105363, 48907591497, 49059474824, 49210755342, 49361433051, 49511507949, 49660980036, 49809849311,
  49958115774, 50105779424, 50252840261, 50399298285, 50545153495, 50690405892, 50835055475, 50979102245, 51122546202, 51265387345,
  51407625675, 51549261193, 51690293898, 51830723791, 51970550871, 52109775139, 52248396595, 52386415238, 52523831069, 52660644087,
  52796854292, 52932461683, 53067466260, 53201868022, 53335666967, 53468863095, 53601456404, 53733446892, 53864834556, 53995619395,
  54125801406, 54255380585, 54384356930, 54512730436, 54640501099, 54767668913, 54894233874, 55020195975, 55145555210, 55270311572,
  55394465053, 55518015644, 55640963336, 55763308119, 55885049982, 56006188913, 56126724900, 56246657930, 56365987989, 56484715064,
  56602839141, 56720360205, 56837278241, 56953593234, 57069305168, 57184414028, 57298919799, 57412822464, 57526122008, 57638818415,
  57750911669, 57862401755, 57973288656, 58083572358, 58193252845, 58302330102, 58410804114, 58518674867, 58625942346, 58732606538,
  58838667428, 58944125004, 59048979253, 59153230163, 59256877722, 59359921918, 59462362741, 59564200180, 59665434226, 59766064869,
  59866092101, 59965515914, 60064336300, 60162553253, 60260166767, 60357176836, 60453583456, 60549386623, 60644586333, 60739182584,
  60833175374, 60926564702, 61019350568, 61111532972, 61203111915, 61294087399, 61384459427, 61474228002, 61563393129, 61651954812,
  61739913058, 61827267873, 61914019264, 62000167240, 62085711809, 62170652982, 62254990768, 62338725179, 62421856228, 62504383927,
  62586308289, 62667629329, 62748347062, 62828461504, 62907972671, 62986880580, 63065185250, 63142886699, 63219984946, 63296480012,
  63372371917, 63447660682, 63522346329, 63596428881, 63669908360, 63742784791, 63815058198, 63886728606, 63957796040, 64028260526,
  64098122091, 64167380762, 64236036566, 64304089531, 64371539686, 64438387059, 64504631680, 64570273577, 64635312781, 64699749322,
  64763583229, 64826814533, 64889443265, 64951469456, 65012893136, 65073714336, 65133933087, 65193549420, 65252563365, 65310974953,
  65368784215, 65425991181, 65482595882, 65538598347, 65593998606, 65648796688, 65702992622, 65756586436, 65809578158, 65861967815,
  65913755434, 65964941041, 66015524661, 66065506319, 66114886038, 66163663840, 66211839748, 66259413782, 66306385962, 66352756306,
  66398524831, 66443691553, 66488256486, 66532219643, 66575581036, 66618340675, 66660498567, 66702054719, 66743009136, 66783361820,
  66823112771, 66862261987, 66900809465, 66938755198, 66976099178, 67012841393, 67048981829, 67084520469, 67119457293, 67153792279,
  67187525400, 67220656627, 67253185927, 67285113264, 67316438598, 67347161885, 67377283076, 67406802119, 67435718957, 67464033528,
  67491745765, 67518855597, 67545362946, 67571267730, 67596569860, 67621269241, 67645365771, 67668859342, 67691749838, 67714037135,
  67735721101, 67756801595, 67777278467, 67797151575, 67816420788, 67835085984, 67853147053, 67870603895, 67887456417, 67903704534,
  67919348170, 67934387256, 67948821731, 67962651541, 67975876640, 67988496989, 68000512556, 68011923315, 68022729248, 68032930343,
  68042526595, 68051518004, 68059904576, 68067686325, 68074863269, 68081435431, 68087402842, 68092765537, 68097523557, 68101676949,
  68105225764, 68108170059, 68110509894, 68112245334, 68113376449, 68113903314, 68113826005, 68113144605, 68111859199, 68109969877,
  68107476732, 68104379860, 68100679360, 68096375336, 68091467893, 68085957142, 68079843193, 68073126161, 68065806163, 68057883320,
  68049357754, 68040229589, 68030498950, 68020165964, 68009230761, 67997693472, 67985554230, 67972813168, 67959470421, 67945526125,
  67930980417, 67915833435, 67900085317, 67883736203, 67866786231, 67849235541, 67831084273, 67812332567, 67792980562, 67773028397,
  67752476211, 67731324143, 67709572330, 67687220909, 67664270016, 67640719785, 67616570350, 67591821844, 67566474396, 67540528136,
  67513983190, 67486839684, 67459097740, 67430757483, 67401819039, 67372282532, 67342148084, 67311415811, 67280085828, 67248158245,
  67215633170, 67182510704, 67148790950, 67114474005, 67079559961, 67044048906, 67007940923, 66971236089, 66933934477, 66896036154,
  66857541183, 66818449619, 66778761512, 66738476906, 66697595839, 66656118342, 66614044441, 66571374153, 66528107491, 66484244461,
  66439785061, 66394729281, 66349077104, 66302828503, 66255983444, 66208541883, 66160503769, 66111869039, 66062637622, 66012809438,
  65962384396, 65911362395, 65859743322, 65807527056, 65754713464, 65701302400, 65647293707, 65592687215, 65537482742, 65481680093,
  65425279059, 65368279418, 65310680933, 65252483353, 65193686411, 65134289825, 65074293298, 65013696514, 64952499142, 64890700832,
  64828301216, 64765299906, 64701696496, 64637490559, 64572681648, 64507269293, 64441253002, 64374632259, 64307406524, 64239575230,
  64171137785, 64102093568, 64032441929, 63962182187, 63891313631, 63819835515, 63747747058, 63675047442, 63601735810, 63527811263,
  63453272858, 63378119604, 63302350461, 63225964335, 63148960073, 63071336460, 62993092210, 62914225963, 62834736273, 62754621600,
  62673880296, 62592510579, 62510513866, 62427891552, 62344645379, 62260777237, 62176288450, 62091180324, 62005454121, 61919111110,
  61832152542, 61744579648, 61656393643, 61567595696, 61478186984, 61388168666, 61297541882, 61206307754, 61114467358, 61022021725,
  60928971922, 60835319052, 60741064088, 60646207960, 60550751687, 60454696243, 60358042611, 60260791896, 60162944986, 60064502722,
  59965465953, 59865835569, 59765612382, 59664797184, 59563390750, 59461393834, 59358807171, 59255631507, 59151867569, 59047516034,
  58942577558, 58837052811, 58730942441, 58624247139, 58516967515, 58409104061, 58300657316, 58191627796, 58082016549, 57971823591,
  57861049410, 57749694474, 57637759230, 57525244104, 57412149501, 57298475805, 57184223379, 57069392529, 56953983576, 56837996818,
  56721432531, 56604290969, 56486572365, 56368276892, 56249404738, 56129956067, 56009931021, 55889329718, 55768152216, 55646398586,
  55524068876, 55401163110, 55277681288, 55153623384, 55028989348, 54903779106, 54777992516, 54651629452, 54524689763, 54397173270,
  54269079769, 54140409028, 54011161304, 53881337255, 53750936469, 53619958592, 53488403153, 53356269651, 53223557646, 53090266577,
  52956395851, 52821945404, 52686914576, 52551302675, 52415108976, 52278332720, 52140973114, 52003029331, 51864500609, 51725386048,
  51585684711, 51445395625, 51304517883, 51163050433, 51020992184, 50878342113, 50735099045, 50591262102, 50446830134, 50301801833,
  50156175845, 50009950769, 49863125156, 49715697632, 49567666649, 49419030606, 49269787851, 49119936677, 48969475454, 48818402361,
  48666715517, 48514412982, 48361492954, 48207953470, 48053792195, 47899007044, 47743595791, 47587556003, 47430885413, 47273581415,
  47115641625, 46957063236, 46797843582, 46637979842, 46477469091, 46316308326, 46154494419, 45992024110, 45828894048, 45665100761,
  45500640654, 45335510013, 45169704955, 45003221596, 44836055750, 44668203067, 44499659025, 44330418919, 44160477845, 43989830694,
  43818472130, 43646396581, 43473598217, 43300070997, 43125808493, 42950803949, 42775050255, 42598539909, 42421264975, 42243217045,
  42064387176, 41884765856, 41704342854, 41523107167, 41341046900, 41158149104, 40974399591, 40789782644, 40604280668, 40417873654,
  40230537526, 40042813597, 39854700127, 39666256955, 39477511326, 39288368820, 39098827634, 38908881679, 38718533381, 38527780880,
  38336622295, 38145055726, 37953074866, 37760682166, 37567875666, 37374653383, 37181013316, 36986948920, 36792453564, 36597534292,
  36402198230, 36206424766, 36010207042, 35813561606, 35616481565, 35418969459, 35221046978, 35022678346, 34823856419, 34624583688,
  34424867582, 34224695895, 34024066197, 33822976019, 33621422884, 33419404273, 33216922739, 33013975734, 32810555504, 32606659393,
  32402289989, 32197444603, 31992131156, 31786336265, 31580040943, 31373253130, 31165969942, 30958282071, 30750015214, 30541249654,
  30331982377, 30122210326, 29911930404, 29701139469, 29489834336, 29278011775, 29065662609, 28852789421, 28639388840, 28425457445,
  28210991766, 27995988279, 27780437219, 27564341154, 27347696399, 27130499225, 26912745820, 26694425857, 26475541892, 26256089956,
  26036065990, 25815465881, 25594285449, 25372520447, 25150166554, 24927212450, 24703660604, 24479506473, 24254745433, 24029372779,
  23803383725, 23576861171, 23349873490, 23122239337, 22893968319, 22665040152, 22435449329, 22205205631, 21974287964, 21742690528,
  21510502433, 21277622480, 21044044481, 20809762153, 20574769051, 20339058611, 20102624149, 19865475954, 19627589856, 19388958725,
  19149575236, 18909449935, 18668557132, 18426889028, 18184456322, 17941232066, 17697265442, 17452509581, 17206936216, 16960536331,
  16713300636, 16465219623, 16216304389, 15966524009, 15715868189, 15464326375, 15211887671, 14958563374, 14704319454, 14449144039,
  14193024924, 13935983833, 13677991597, 13418982815, 13158998015, 12898010703, 12635983744, 12372942973, 12108828207, 11843674845,
  11577408465, 11310050241, 11041571352, 10771950945, 10501173078, 10229213443, 9956046527, 9681653394, 9406010369, 9129092909,
  8850877244, 8571331013, 8290450127, 8008179198, 7724486336, 7439337917, 7152698135, 6864528718, 6574789801, 6283437736,
  5990426995, 5695708126, 5399239557, 5100949285, 4800775352, 4498650551, 4194501156, 3888246241, 3579797105, 3269054862,
  2955913560, 2640241627, 2321897502, 2000718314, 1676513455, 1349058971, 1018081054, 683244343, 344121210, 0]

private def c171_out : List Nat :=
[0, 284126821, 567657551, 850592175, 1132930677, 1414673043, 1695819258, 1976369307, 2256323175, 2535680847,
  2814442308, 3092607543, 3370176538, 3647149278, 3923525748, 4199305933, 4474489819, 4749077392, 5023068637, 5296463539,
  5569262084, 5841464258, 6113070046, 6384079434, 6654492408, 6924308953, 7193529056, 7462152702, 7730179877, 7997610567,
  8264444759, 8530682438, 8796323591, 9061368204, 9325816263, 9589667754, 9852922664, 10115580979, 10377642686, 10639107771,
  10899976221, 11160248023, 11419923163, 11679001629, 11937483407, 12195368484, 12452656847, 12709348483, 12965443379, 13220941523,
  13475842901, 13730147501, 13983855310, 14236966316, 14489480507, 14741397869, 14992718391, 15243442060, 15493568864, 15743098791,
  15992031829, 16240367966, 16488107190, 16735249489, 16981794851, 17227743264, 17473094717, 17717849198, 17962006695, 18205567197,
  18448530693, 18690897171, 18932666620, 19173839029, 19414414386, 19654392680, 19893773900, 20132558036, 20370745076, 20608335009,
  20845327825, 21081723512, 21317522060, 21552723458, 21787327695, 22021334761, 22254744645, 22487557337, 22719772826, 22951391101,
  23182412152, 23412835969, 23642662541, 23871891858, 24100523909, 24328558684, 24555996173, 24782836365, 25009079250, 25234724817,
  25459773056, 25684223957, 25908077509, 26131333702, 26353992525, 26576053968, 26797518020, 27018384671, 27238653910, 27458325726,
  27677400109, 27895877048, 28113756532, 28331038550, 28547723092, 28763810147, 28979299703, 29194191750, 29408486277, 29622183273,
  29835282726, 30047784626, 30259688962, 30470995722, 30681704895, 30891816470, 31101330436, 31310246781, 31518565494, 31726286564,
  31933409980, 32139935730, 32345863803, 32551194187, 32755926871, 32960061844, 33163599095, 33366538612, 33568880384, 33770624399,
  33971770646, 34172319114, 34372269792, 34571622668, 34770377732, 34968534972, 35166094377, 35363055936, 35559419638, 35755185472,
  35950353427, 36144923492, 36338895656, 36532269909, 36725046240, 36917224639, 37108805095, 37299787597, 37490172136, 37679958701,
  37869147282, 38057737869, 38245730452, 38433125021, 38619921566, 38806120078, 38991720548, 39176722966, 39361127323, 39544933610,
  39728141818, 39910751938, 40092763961, 40274177879, 40454993684, 40635211367, 40814830920, 40993852335, 41172275605, 41350100721,
  41527327677, 41703956465, 41879987078, 42055419509, 42230253751, 42404489798, 42578127643, 42751167280, 42923608703, 43095451906,
  43266696883, 43437343629, 43607392138, 43776842406, 43945694427, 44113948196, 44281603709, 44448660962, 44615119950, 44780980669,
  44946243116, 45110907287, 45274973178, 45438440786, 45601310108, 45763581141, 45925253882, 46086328329, 46246804479, 46406682330,
  46565961880, 46724643127, 46882726070, 47040210707, 47197097036, 47353385056, 47509074766, 47664166166, 47818659254, 47972554030,
  48125850493, 48278548643, 48430648479, 48582150001, 48733053209, 48883358104, 49033064685, 49182172952, 49330682906, 49478594547,
  49625907875, 49772622891, 49918739595, 50064257988, 50209178070, 50353499842, 50497223304, 50640348457, 50782875301, 50924803836,
  51066134063, 51206865982, 51346999594, 51486534898, 51625471895, 51763810584, 51901550965, 52038693037, 52175236800, 52311182253,
  52446529395, 52581278225, 52715428741, 52848980941, 52981934823, 53114290384, 53246047621, 53377206532, 53507767112, 53637729358,
  53767093264, 53895858826, 54024026038, 54151594894, 54278565387, 54404937510, 54530711254, 54655886611, 54780463571, 54904442123,
  55027822256, 55150603958, 55272787216, 55394372018, 55515358349, 55635746195, 55755535542, 55874726374, 55993318676, 56111312433,
  56228707628, 56345504246, 56461702270, 56577301684, 56692302471, 56806704615, 56920508100, 57033712909, 57146319026, 57258326435,
  57369735120, 57480545064, 57590756253, 57700368670, 57809382301, 57917797131, 58025613145, 58132830330, 58239448671, 58345468155,
  58450888770, 58555710503, 58659933341, 58763557274, 58866582291, 58969008381, 59070835534, 59172063741, 59272692994, 59372723284,
  59472154604, 59570986948, 59669220309, 59766854682, 59863890062, 59960326444, 60056163826, 60151402205, 60246041578, 60340081945,
  60433523305, 60526365658, 60618609005, 60710253348, 60801298690, 60891745033, 60981592382, 61070840741, 61159490116, 61247540512,
  61334991937, 61421844399, 61508097906, 61593752467, 61678808092, 61763264792, 61847122578, 61930381463, 62013041459, 62095102580,
  62176564840, 62257428254, 62337692838, 62417358608, 62496425581, 62574893775, 62652763208, 62730033899, 62806705867, 62882779132,
  62958253715, 63033129637, 63107406920, 63181085587, 63254165660, 63326647163, 63398530120, 63469814555, 63540500493, 63610587959,
  63680076979, 63748967579, 63817259786, 63884953626, 63952049127, 64018546316, 64084445220, 64149745867, 64214448286, 64278552504,
  64342058549, 64404966450, 64467276235, 64528987933, 64590101571, 64650617178, 64710534781, 64769854409, 64828576089, 64886699849,
  64944225716, 65001153716, 65057483876, 65113216222, 65168350780, 65222887574, 65276826629, 65330167968, 65382911614, 65435057590,
  65486605917, 65537556616, 65587909706, 65637665206, 65686823134, 65735383506, 65783346338, 65830711643, 65877479435, 65923649725,
  65969222522, 66014197835, 66058575671, 66102356035, 66145538930, 66188124357, 66230112316, 66271502804, 66312295816, 66352491345,
  66392089382, 66431089915, 66469492929, 66507298408, 66544506331, 66581116676, 66617129417, 66652544525, 66687361968, 66721581710,
  66755203712, 66788227930, 66820654318, 66852482825, 66883713395, 66914345969, 66944380483, 66973816867, 67002655047, 67030894943,
  67058536470, 67085579537, 67112024046, 67137869894, 67163116970, 67187765156, 67211814327, 67235264348, 67258115077, 67280366362,
  67302018060, 67323070036, 67343522165, 67363374333, 67382626436, 67401278379, 67419330075, 67436781444, 67453632415, 67469882924,
  67485532914, 67500582335, 67515031146, 67528879310, 67542126799, 67554773590, 67566819668, 67578265024, 67589109654, 67599353560,
  67608996752, 67618039244, 67626481055, 67634322211, 67641562742, 67648202684, 67654242080, 67659680976, 67664519423, 67668757478,
  67672395201, 67675432657, 67677869915, 67679707048, 67680944132, 67681581248, 67681618481, 67681055918, 67679893650, 67678131772,
  67675770381, 67672809578, 67669249466, 67665090153, 67660331747, 67654974360, 67649018105, 67642463101, 67635309466, 67627557321,
  67619206787, 67610257988, 67600711050, 67590566100, 67579823266, 67568482678, 67556544466, 67544008762, 67530875699, 67517145409,
  67502818026, 67487893685, 67472372520, 67456254665, 67439540255, 67422229425, 67404322309, 67385819041, 67366719754, 67347024581,
  67326733654, 67305847105, 67284365063, 67262287657, 67239615015, 67216347264, 67192484527, 67168026928, 67142974587, 67117327624,
  67091086155, 67064250298, 67036820174, 67008795900, 66980177590, 66950965356, 66921159305, 66890759541, 66859766165, 66828179272,
  66795998958, 66763225313, 66729858424, 66695898371, 66661345231, 66626199075, 66590459968, 66554127972, 66517203141, 66479685525,
  66441575167, 66402872105, 66363576370, 66323687987, 66283206975, 66242133344, 66200467102, 66158208247, 66115356771, 66071912659,
  66027875885, 65983246418, 65938024216, 65892209231, 65845801404, 65798800667, 65751206943, 65703020145, 65654240176, 65604866930,
  65554900289, 65504340125, 65453186299, 65401438660, 65349097046, 65296161282, 65242631180, 65188506540, 65133787148, 65078472777,
  65022563186, 64966058118, 64908957302, 64851260452, 64792967266, 64734077424, 64674590591, 64614506413, 64553824519, 64492544517,
  64430665998, 64368188532, 64305111668, 64241434934, 64177157835, 64112279853, 64046800445, 63980719043, 63914035052, 63846747851,
  63778856788, 63710361183, 63641260322, 63571553461, 63501239818, 63430318576, 63358788878, 63286649827, 63213900481, 63140539853,
  63066566904, 62991980544, 62916779624, 62840962932, 62764529189, 62687477040, 62609805047, 62531511677, 62452595291, 62373054119,
  62292889556, 62212102981, 62130695752, 62048669572, 61966026291, 61882767197, 61798893559, 61714406605, 61629307568, 61543597664,
  61457278090, 61370350026, 61282814608, 61194672979, 61105926264, 61016575570, 60926621986, 60836066557, 60744910281, 60653154193,
  60560799364, 60467846737, 60374297210, 60280151772, 60185411367, 60090076947, 59994149587, 59897630144, 59800519431, 59702818268,
  59604527516, 59505647959, 59406180361, 59306125468, 59205484008, 59104256688, 59002444228, 58900047327, 58797066636, 58693502786,
  58589356419, 58484628158, 58379318669, 58273428536, 58166958227, 58059908255, 57952279114, 57844071823, 57735286378, 57625923244,
  57515982864, 57405465663, 57294372043, 57182702388, 57070457058, 56957636395, 56844240683, 56730270221, 56615725286, 56500606133,
  56384912995, 56268646084, 56151805554, 56034391572, 55916404282, 55797843807, 55678710246, 55559003637, 55438724032, 55317871462,
  55196445931, 55074447422, 54951875891, 54828731270, 54705013468, 54580722326, 54455857701, 54330419425, 54204407304, 54077821116,
  53950660615, 53822926038, 53694618023, 53565736143, 53436280029, 53306249197, 53175643132, 53044461380, 52912703367, 52780368487,
  52647456660, 52513967213, 52379899442, 52245252611, 52110025949, 51974218652, 51837829881, 51700858863, 51563304688, 51425166409,
  51286443042, 51147133671, 51007237234, 50866752631, 50725678829, 50584014646, 50441759192, 50298911310, 50155469684, 50011432952,
  49866799707, 49721568493, 49575737930, 49429306462, 49282272485, 49134634340, 48986390316, 48837538777, 48688077897, 48538005793,
  48387320521, 48236020274, 48084103087, 47931566623, 47778408795, 47624627375, 47470219929, 47315184190, 47159517552, 47003217630,
  46846281618, 46688706852, 46530490513, 46371629678, 46212121347, 46051962395, 45891149567, 45729679516, 45567548777, 45404753760,
  45241290758, 45077155896, 44912345298, 44746854787, 44580680023, 44413816496, 44246259513, 44078004183, 43909045412, 43739377881,
  43568996034, 43397894059, 43226065936, 43053505257, 42880205291, 42706158953, 42531358768, 42355796831, 42179464766, 42002353666,
  41824454057, 41645755751, 41466247792, 41285918336, 41104754493, 40922742138, 40739865629, 40556107453, 40371447700, 40185862413,
  39999891057, 39813531900, 39626783202, 39439704802, 39252323945, 39064546211, 38876369797, 38687788614, 38498805088, 38309417359,
  38119623546, 37929421749, 37738805661, 37547777733, 37356336005, 37164478494, 36972203199, 36779503575, 36586372991, 36392818491,
  36198847201, 36004438509, 35809585557, 35614304893, 35418589624, 35222442290, 35025884581, 34828880721, 34631423566, 34433515607,
  34235164273, 34036357358, 33837092432, 33637367026, 33437178663, 33236524824, 33035408062, 32833825829, 32631770371, 32429239032,
  32226234400, 32022753786, 31818805111, 31614374992, 31409444442, 31204021401, 30998102985, 30791779886, 30584877801, 30377477013,
  30169574508, 29961167229, 29752252079, 29542825916, 29332885555, 29122427766, 28911443372, 28699934956, 28487899147, 28275332524,
  28062231617, 27848592902, 27634406614, 27419675321, 27204395338, 26988562936, 26772174303, 26555219112, 26337699919, 26119612755,
  25900953561, 25681718224, 25461902564, 25241502334, 25020513213, 24798923881, 24576736807, 24353947448, 24130551180, 23906543298,
  23681919016, 23456761234, 23231138325, 23004868944, 22777962698, 22550399303, 22322173252, 22093294326, 21863741431, 21633508767,
  21402685444, 21171170263, 20938957036, 20706039480, 20472411150, 20238065482, 20002995792, 19767212370, 19530691044, 19293424685,
  19055405968, 18816645439, 18577117408, 18336814076, 18095746142, 17853886658, 17611284806, 17367893717, 17123685124, 16878650011,
  16632779088, 16386062847, 16138512385, 15890096777, 15640805729, 15390628687, 15139554755, 14887595230, 14634716082, 14380905439,
  14126151096, 13870474777, 13613847313, 13356203303, 13097583275, 12837960735, 12577298548, 12315622549, 12052872555, 11789083965,
  11524182357, 11258188905, 10991074788, 10722819153, 10453406058, 10182811195, 9911009051, 9637980690, 9363702437, 9088149749,
  8811298856, 8533117397, 8253601283, 7972695126, 7690367036, 7406583389, 7121308379, 6834503734, 6546129589, 6256142296,
  5964496327, 5671142230, 5376038433, 5079112933, 4780303772, 4479543743, 4176759120, 3871868977, 3564784613, 3255407142,
  2943630612, 2629323451, 2312344098, 1992529682, 1669689595, 1343599883, 1013986738, 680514799, 342756438, 0]

private def c172_out : List Nat :=
[0, 283691011, 566787388, 849289111, 1131196159, 1412508512, 1693226150, 1973349054, 2252877203, 2531810578,
  2810149159, 3087892926, 3365041860, 3641595941, 3917555149, 4192919466, 4467688872, 4741863348, 5015442874, 5288427432,
  5560817003, 5832611568, 6103811108, 6374415604, 6644425038, 6913839391, 7182658644, 7450882779, 7718511778, 7985545623,
  8251984295, 8517827777, 8783076050, 9047729097, 9311786900, 9575249441, 9838116702, 10100388666, 10362065315, 10623146632,
  10883632600, 11143523202, 11402818420, 11661518238, 11919622638, 12177131604, 12434045119, 12690363166, 12946085729, 13201212792,
  13455744338, 13709680350, 13963020813, 14215765711, 14467915027, 14719468746, 14970426852, 15220789329, 15470556162, 15719727335,
  15968302832, 16216282639, 16463666740, 16710455120, 16956647764, 17202244657, 17447245784, 17691651130, 17935460681, 18178674422,
  18421292338, 18663314415, 18904740639, 19145570995, 19385805469, 19625444047, 19864486716, 20102933461, 20340784268, 20578039123,
  20814698013, 21050760924, 21286227843, 21521098756, 21755373649, 21989052509, 22222135323, 22454622078, 22686512760, 22917807356,
  23148505853, 23378608238, 23608114498, 23837024619, 24065338589, 24293056395, 24520178024, 24746703463, 24972632699, 25197965720,
  25422702512, 25646843063, 25870387359, 26093335388, 26315687137, 26537442593, 26758601743, 26979164574, 27199131073, 27418501227,
  27637275024, 27855452450, 28073033492, 28290018137, 28506406372, 28722198184, 28937393560, 29151992487, 29365994952, 29579400941,
  29792210442, 30004423441, 30216039925, 30427059881, 30637483295, 30847310155, 31056540447, 31265174158, 31473211274, 31680651783,
  31887495671, 32093742925, 32299393532, 32504447478, 32708904751, 32912765337, 33116029223, 33318696396, 33520766843, 33722240551,
  33923117507, 34123397698, 34323081111, 34522167733, 34720657551, 34918550553, 35115846725, 35312546056, 35508648532, 35704154141,
  35899062871, 36093374709, 36287089643, 36480207661, 36672728750, 36864652899, 37055980096, 37246710329, 37436843586, 37626379855,
  37815319126, 38003661386, 38191406625, 38378554831, 38565105994, 38751060102, 38936417145, 39121177112, 39305339993, 39488905777,
  39671874454, 39854246014, 40036020448, 40217197745, 40397777896, 40577760892, 40757146723, 40935935381, 41114126856, 41291721140,
  41468718224, 41645118100, 41820920760, 41996126195, 42170734398, 42344745361, 42518159077, 42690975539, 42863194739, 43034816671,
  43205841327, 43376268702, 43546098789, 43715331582, 43883967075, 44052005262, 44219446138, 44386289697, 44552535934, 44718184845,
  44883236424, 45047690667, 45211547570, 45374807128, 45537469338, 45699534195, 45861001696, 46021871838, 46182144617, 46341820030,
  46500898075, 46659378748, 46817262047, 46974547970, 47131236514, 47287327677, 47442821458, 47597717854, 47752016864, 47905718486,
  48058822719, 48211329562, 48363239013, 48514551072, 48665265737, 48815383008, 48964902884, 49113825364, 49262150447, 49409878133,
  49557008422, 49703541313, 49849476806, 49994814900, 50139555595, 50283698890, 50427244785, 50570193279, 50712544372, 50854298064,
  50995454354, 51136013241, 51275974725, 51415338804, 51554105478, 51692274745, 51829846604, 51966821054, 52103198093, 52238977719,
  52374159930, 52508744723, 52642732096, 52776122045, 52908914568, 53041109661, 53172707319, 53303707538, 53434110314, 53563915640,
  53693123511, 53821733921, 53949746863, 54077162329, 54203980311, 54330200799, 54455823785, 54580849258, 54705277206, 54829107618,
  54952340481, 55074975781, 55197013505, 55318453638, 55439296166, 55559541072, 55679188342, 55798237959, 55916689906, 56034544168,
  56151800727, 56268459567, 56384520670, 56499984020, 56614849599, 56729117390, 56842787376, 56955859540, 57068333866, 57180210336,
  57291488934, 57402169644, 57512252450, 57621737335, 57730624285, 57838913284, 57946604317, 58053697370, 58160192429, 58266089480,
  58371388510, 58476089507, 58580192458, 58683697351, 58786604176, 58888912922, 58990623579, 59091736138, 59192250589, 59292166925,
  59391485138, 59490205221, 59588327168, 59685850974, 59782776633, 59879104142, 59974833496, 60069964693, 60164497732, 60258432610,
  60351769327, 60444507884, 60536648281, 60628190519, 60719134601, 60809480530, 60899228310, 60988377946, 61076929443, 61164882807,
  61252238045, 61338995164, 61425154173, 61510715080, 61595677896, 61680042631, 61763809296, 61846977903, 61929548465, 62011520995,
  62092895507, 62173672016, 62253850537, 62333431086, 62412413680, 62490798336, 62568585072, 62645773906, 62722364858, 62798357947,
  62873753193, 62948550617, 63022750241, 63096352086, 63169356175, 63241762530, 63313571175, 63384782134, 63455395431, 63525411091,
  63594829139, 63663649600, 63731872500, 63799497865, 63866525721, 63932956095, 63998789013, 64064024502, 64128662589, 64192703302,
  64256146667, 64318992712, 64381241464, 64442892950, 64503947196, 64564404230, 64624264079, 64683526769, 64742192326, 64800260777,
  64857732147, 64914606461, 64970883745, 65026564022, 65081647316, 65136133651, 65190023049, 65243315532, 65296011122, 65348109838,
  65399611700, 65450516727, 65500824936, 65550536344, 65599650966, 65648168816, 65696089907, 65743414251, 65790141859, 65836272739,
  65881806898, 65926744342, 65971085075, 66014829099, 66057976415, 66100527021, 66142480913, 66183838085, 66224598529, 66264762235,
  66304329190, 66343299379, 66381672783, 66419449382, 66456629152, 66493212066, 66529198095, 66564587205, 66599379360, 66633574519,
  66667172639, 66700173672, 66732577566, 66764384265, 66795593709, 66826205832, 66856220565, 66885637832, 66914457553, 66942679642,
  66970304008, 66997330552, 67023759170, 67049589751, 67074822177, 67099456322, 67123492051, 67146929221, 67169767680, 67192007284,
  67213647899, 67234689398, 67255131666, 67274974600, 67294218103, 67312862088, 67330906475, 67348351191, 67365196170, 67381441356,
  67397086697, 67412132150, 67426577678, 67440423251, 67453668846, 67466314446, 67478360040, 67489805623, 67500651196, 67510896767,
  67520542348, 67529587958, 67538033620, 67545879363, 67553125221, 67559771235, 67565817450, 67571263915, 67576110684, 67580357817,
  67584005376, 67587053428, 67589502044, 67591351300, 67592601273, 67593252046, 67593303705, 67592756338, 67591610038, 67589864901,
  67587521025, 67584578511, 67581037465, 67576897993, 67572160204, 67566824209, 67560890125, 67554358068, 67547228156, 67539500509,
  67531175248, 67522252497, 67512732380, 67502615023, 67491900554, 67480589101, 67468680794, 67456175762, 67443074136, 67429376048,
  67415081630, 67400191013, 67384704330, 67368621713, 67351943295, 67334669207, 67316799582, 67298334550, 67279274241, 67259618786,
  67239368313, 67218522950, 67197082824, 67175048060, 67152418782, 67129195113, 67105377173, 67080965081, 67055958953, 67030358905,
  67004165051, 66977377510, 66949996397, 66922021825, 66893453903, 66864292736, 66834538426, 66804191071, 66773250765, 66741717602,
  66709591669, 66676873051, 66643561827, 66609658072, 66575161854, 66540073238, 66504392282, 66468119040, 66431253560, 66393795883,
  66355746045, 66317104075, 66277869997, 66238043827, 66197625576, 66156615248, 66115012841, 66072818346, 66030031745, 65986653012,
  65942682114, 65898119008, 65852963644, 65807215963, 65760875895, 65713943363, 65666418278, 65618300543, 65569590050, 65520286681,
  65470390307, 65419900788, 65368817973, 65317141699, 65264871790, 65212008058, 65158550303, 65104498310, 65049851853, 64994610689,
  64938774562, 64882343201, 64825316320, 64767693617, 64709474773, 64650659452, 64591247301, 64531237949, 64470631006, 64409426063,
  64347622690, 64285220438, 64222218835, 64158617388, 64094415580, 64029612870, 63964208692, 63898202452, 63831593530, 63764381277,
  63696565014, 63628144031, 63559117585, 63489484897, 63419245153, 63348397500, 63276941043, 63204874844, 63132197919, 63058909234,
  62985007702, 62910492179, 62835361459, 62759614267, 62683249255, 62606264990, 62528659946, 62450432491, 62371580863, 62292106446,
  62212010606, 62131294691, 62049960389, 61968009538, 61885443414, 61802263277, 61718470343, 61634065836, 61549050961, 61463426906,
  61377194841, 61290355892, 61202911193, 61114861860, 61026208992, 60936953668, 60847096923, 60756639749, 60665583172, 60573928254,
  60481675930, 60388827091, 60295382718, 60201343747, 60106711122, 60011485910, 59915668961, 59819261081, 59722263084, 59624675823,
  59526500076, 59427736601, 59328386138, 59228449408, 59127927114, 59026819968, 58925128665, 58822853849, 58719996147, 58616556195,
  58512534611, 58407932056, 58302749108, 58196986232, 58090643936, 57983722710, 57876223566, 57768146498, 57659491966, 57550260411,
  57440452253, 57330067892, 57219107706, 57107572054, 56995461273, 56882775646, 56769515468, 56655681013, 56541272533, 56426290260,
  56310734403, 56194605114, 56077902557, 55960626875, 55842778189, 55724356597, 55605362135, 55485794855, 55365654785, 55244941929,
  55123656268, 55001797758, 54879366331, 54756361894, 54632784289, 54508633373, 54383908978, 54258610909, 54132738946, 54006292842,
  53879272833, 53751679551, 53623512571, 53494771525, 53365455931, 53235565276, 53105099108, 52974056854, 52842437912, 52710242200,
  52577469049, 52444117758, 52310187594, 52175677789, 52040587543, 51904916021, 51768662453, 51631825933, 51494405519, 51356400231,
  51217809157, 51078631240, 50938865384, 50798510563, 50657565598, 50516029605, 50373901431, 50231179766, 50087863256, 49943950499,
  49799440048, 49654330527, 49508620389, 49362308036, 49215391819, 49067870034, 48919741053, 48771003059, 48621654177, 48471692473,
  48321116149, 48169923249, 48018111447, 47865678667, 47712622691, 47558941097, 47404631629, 47249691693, 47094118915, 46937910505,
  46781063810, 46623576025, 46465444241, 46306665472, 46147236610, 45987154415, 45826415556, 45665016584, 45502953928, 45340223898,
  45176822639, 45012746294, 44847990706, 44682551557, 44516424358, 44349604440, 44182086936, 44013866777, 43844938670, 43675297087,
  43504936245, 43333850153, 43162032437, 42989476398, 42816174987, 42642120767, 42467305873, 42291721970, 42115360198, 41938211131,
  41760264633, 41581509804, 41401934861, 41221526982, 41040272115, 40858154700, 40675157317, 40491260161, 40306439404, 40121234283,
  39935643092, 39749664100, 39563295567, 39376597332, 39189596641, 39002199073, 38814402824, 38626201807, 38437598446, 38248590882,
  38059177234, 37869355603, 37679119681, 37488471919, 37297410356, 37105933011, 36914037882, 36721718423, 36528968005, 36335793670,
  36142202545, 35948174019, 35753701233, 35558800734, 35363465631, 35167698463, 34971520919, 34774897224, 34577820234, 34380292441,
  34182321272, 33983894522, 33785009761, 33585664521, 33385856324, 33185582650, 32984846054, 32783643986, 32581968693, 32379817519,
  32177193052, 31974092603, 31770524093, 31566474139, 31361923755, 31156880879, 30951342628, 30745399695, 30538877776, 30331857154,
  30124334814, 29916307701, 29707772716, 29498726718, 29289166522, 29079088899, 28868484670, 28657356420, 28445700777, 28233514320,
  28020793578, 27807535029, 27593728906, 27379377779, 27164477962, 26949025726, 26733017258, 26516442233, 26299303206, 26081596208,
  25863317179, 25644462007, 25425026513, 25205006448, 24984397492, 24763188326, 24541381418, 24318972225, 24095956123, 23872328407,
  23648084290, 23423306673, 23198063929, 22972174714, 22745648634, 22518465404, 22290619518, 22062120758, 21832948028, 21603095529,
  21372652371, 21141517355, 20909684293, 20677146902, 20443898737, 20209933235, 19975243711, 19739840454, 19503699294, 19266813100,
  19029174548, 18790794184, 18551646319, 18311723153, 18071035385, 17829556066, 17587334380, 17344323457, 17100495030, 16855840082,
  16610349324, 16364013248, 16116842951, 15868807509, 15619896627, 15370099750, 15119405984, 14867826624, 14615327642, 14361897165,
  14107522987, 13852226833, 13595979534, 13338715689, 13080475826, 12821233452, 12560951430, 12299655597, 12037285769, 11773877345,
  11509355903, 11243742617, 10977008666, 10709133197, 10440100267, 10169885569, 9898463590, 9625815394, 9351917306, 9076744784,
  8800274056, 8522472762, 8243336813, 7962810822, 7680862898, 7397459417, 7112564573, 6826140094, 6538146114, 6248538986,
  5957273182, 5664299251, 5369575620, 5073030285, 4774601290, 4474221427, 4171816970, 3867306993, 3560602795, 3251605489,
  2940209125, 2626282130, 2309682942, 1990248691, 1667788769, 1342079223, 1012846243, 679754469, 342376273, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 949 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 819 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117582081 118493570 1000000 tailC_130_1024 819 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 740533730205 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    740533730205 * 911489 ^ 300 ≤ 1 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 949, (runPrimalTours 949 130 1024 300 (gsInitList180 949)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 949) (b := 130) (epsP := 1024) (s_sub_b := 819) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117582081) (bp := 118493570) (p := 911489) (q := 1000000)
    (D := 1000000000) (A := 740533730205) (B := 1) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 949 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 780) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 949 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 779) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 949 170 44000 4 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 779) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 949 170 44000 18 c169_out = c170_out := by
  have ha0 : runPrimalTours 949 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 949 170 44000 18 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 949 170 44000 t c169_out) (show (18 : Nat) = 14 + 4 from rfl)).trans
      ((runPrimalTours_add 949 170 44000 14 4 c169_out).trans
        ((congrArg (runPrimalTours 949 170 44000 4) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 949 171 44000 5 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 778) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_all : runPrimalTours 949 172 44000 1 c171_out = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 777) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 949 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 949 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) = 282469010 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 949 W14_D_FIN W14_EPS_172 (runCone 949 w14OuterCone c172_out) = 282469010 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 282469010 D24 (45289410 * 45289410) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 949 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 949 949 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 949 949 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 949, (gsSchedUQ24_180 949 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 949 w14OuterStages = (runPrimalTours 949 172 W14_EPS_172 1 (runPrimalTours 949 171 W14_EPS_172 5 (runPrimalTours 949 170 W14_EPS_172 18 (runPrimalTours 949 169 W14_EPS_172 3 (runPrimalTours 949 130 W14_EPS_PRE 300 (gsInitList180 949)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 949 w14OuterStages = (runPrimalTours 949 172 44000 1 (runPrimalTours 949 171 44000 5 (runPrimalTours 949 170 44000 18 (runPrimalTours 949 169 44000 3 (runPrimalTours 949 130 1024 300 (gsInitList180 949)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 949, (runPrimalTours 949 169 44000 3 (runPrimalTours 949 130 1024 300 (gsInitList180 949))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 949, (runPrimalTours 949 170 44000 18 (runPrimalTours 949 169 44000 3 (runPrimalTours 949 130 1024 300 (gsInitList180 949)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 18 h1 r hr
  have h3 : ∀ r ≤ 949, (runPrimalTours 949 171 44000 5 (runPrimalTours 949 170 44000 18 (runPrimalTours 949 169 44000 3 (runPrimalTours 949 130 1024 300 (gsInitList180 949))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 949 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 949) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 949) (le_refl 949)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 949) (le_refl 949)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 282469010 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 949 W14_D_FIN W14_EPS_172
            (runCone 949 w14OuterCone (gsSchedUQ24_180 949 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 949 W14_D_FIN W14_EPS_172 (runCone 949 w14OuterCone c172_out) := hmono_n
      _ = 282469010 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((282469010 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((45289410 * 45289410 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
