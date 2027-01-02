import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 928` Hermite Multiplier (`gamma = 37454350 / 10000 = 3745.435000`)

Certifies the complete Wave-16 outer schedule (`130x250 -> 170x19 -> 171x5 -> 172x2` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `276095691` (`gamma_exact = 3745.434060 <= 3745.435000`).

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
def W14_GAMMA_NUM : Nat := 37454350
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 250 W14_EPS_PRE
  , .primal 170 19 W14_EPS_172
  , .primal 171 5 W14_EPS_172
  , .primal 172 2 W14_EPS_172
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
[0, 2341498176, 4677944576, 7009339200, 9335682048, 11656973120, 13973212416, 16284399936, 18590535680, 20891619648,
  23187651840, 25478632256, 27764560896, 30045437760, 32321262848, 34592036160, 36857757696, 39118427456, 41374045440, 43624611648,
  45870126080, 48110588736, 50345999616, 52576358720, 54801666048, 57021921600, 59237125376, 61447277376, 63652377600, 65852426048,
  68047422720, 70237367616, 72422260736, 74602102080, 76776891648, 78946629440, 81111315456, 83270949696, 85425532160, 87575062848,
  89719541760, 91858968896, 93993344256, 96122667840, 98246939648, 100366159680, 102480327936, 104589444416, 106693509120, 108792522048,
  110886483200, 112975392576, 115059250176, 117138056000, 119211810048, 121280512320, 123344162816, 125402761536, 127456308480, 129504803648,
  131548247040, 133586638656, 135619978496, 137648266560, 139671502848, 141689687360, 143702820096, 145710901056, 147713930240, 149711907648,
  151704833280, 153692707136, 155675529216, 157653299520, 159626018048, 161593684800, 163556299776, 165513862976, 167466374400, 169413834048,
  171356241920, 173293598016, 175225902336, 177153154880, 179075355648, 180992504640, 182904601856, 184811647296, 186713640960, 188610582848,
  190502472960, 192389311296, 194271097856, 196147832640, 198019515648, 199886146880, 201747726336, 203604254016, 205455729920, 207302154048,
  209143526400, 210979846976, 212811115776, 214637332800, 216458498048, 218274611520, 220085673216, 221891683136, 223692641280, 225488547648,
  227279402240, 229065205056, 230845956096, 232621655360, 234392302848, 236157898560, 237918442496, 239673934656, 241424375040, 243169763648,
  244910100480, 246645385536, 248375618816, 250100800320, 251820930048, 253536008000, 255246034176, 256951008576, 258650931200, 260345802048,
  262035621120, 263720388416, 265400103936, 267074767680, 268744379648, 270408939840, 272068448256, 273722904896, 275372309760, 277016662848,
  278655964160, 280290213696, 281919411456, 283543557440, 285162651648, 286776694080, 288385684736, 289989623616, 291588510720, 293182346048,
  294771129600, 296354861376, 297933541376, 299507169600, 301075746048, 302639270720, 304197743616, 305751164736, 307299534080, 308842851648,
  310381117440, 311914331456, 313442493696, 314965604160, 316483662848, 317996669760, 319504624896, 321007528256, 322505379840, 323998179648,
  325485927680, 326968623936, 328446268416, 329918861120, 331386402048, 332848891200, 334306328576, 335758714176, 337206048000, 338648330048,
  340085560320, 341517738816, 342944865536, 344366940480, 345783963648, 347195935040, 348602854656, 350004722496, 351401538560, 352793302848,
  354180015360, 355561676096, 356938285056, 358309842240, 359676347648, 361037801280, 362394203136, 363745553216, 365091851520, 366433098048,
  367769292800, 369100435776, 370426526976, 371747566400, 373063554048, 374374489920, 375680374016, 376981206336, 378276986880, 379567715648,
  380853392640, 382134017856, 383409591296, 384680112960, 385945582848, 387206000960, 388461367296, 389711681856, 390956944640, 392197155648,
  393432314880, 394662422336, 395887478016, 397107481920, 398322434048, 399532334400, 400737182976, 401936979776, 403131724800, 404321418048,
  405506059520, 406685649216, 407860187136, 409029673280, 410194107648, 411353490240, 412507821056, 413657100096, 414801327360, 415940502848,
  417074626560, 418203698496, 419327718656, 420446687040, 421560603648, 422669468480, 423773281536, 424872042816, 425965752320, 427054410048,
  428138016000, 429216570176, 430290072576, 431358523200, 432421922048, 433480269120, 434533564416, 435581807936, 436624999680, 437663139648,
  438696227840, 439724264256, 440747248896, 441765181760, 442778062848, 443785892160, 444788669696, 445786395456, 446779069440, 447766691648,
  448749262080, 449726780736, 450699247616, 451666662720, 452629026048, 453586337600, 454538597376, 455485805376, 456427961600, 457365066048,
  458297118720, 459224119616, 460146068736, 461062966080, 461974811648, 462881605440, 463783347456, 464680037696, 465571676160, 466458262848,
  467339797760, 468216280896, 469087712256, 469954091840, 470815419648, 471671695680, 472522919936, 473369092416, 474210213120, 475046282048,
  475877299200, 476703264576, 477524178176, 478340040000, 479150850048, 479956608320, 480757314816, 481552969536, 482343572480, 483129123648,
  483909623040, 484685070656, 485455466496, 486220810560, 486981102848, 487736343360, 488486532096, 489231669056, 489971754240, 490706787648,
  491436769280, 492161699136, 492881577216, 493596403520, 494306178048, 495010900800, 495710571776, 496405190976, 497094758400, 497779274048,
  498458737920, 499133150016, 499802510336, 500466818880, 501126075648, 501780280640, 502429433856, 503073535296, 503712584960, 504346582848,
  504975528960, 505599423296, 506218265856, 506832056640, 507440795648, 508044482880, 508643118336, 509236702016, 509825233920, 510408714048,
  510987142400, 511560518976, 512128843776, 512692116800, 513250338048, 513803507520, 514351625216, 514894691136, 515432705280, 515965667648,
  516493578240, 517016437056, 517534244096, 518046999360, 518554702848, 519057354560, 519554954496, 520047502656, 520534999040, 521017443648,
  521494836480, 521967177536, 522434466816, 522896704320, 523353890048, 523806024000, 524253106176, 524695136576, 525132115200, 525564042048,
  525990917120, 526412740416, 526829511936, 527241231680, 527647899648, 528049515840, 528446080256, 528837592896, 529224053760, 529605462848,
  529981820160, 530353125696, 530719379456, 531080581440, 531436731648, 531787830080, 532133876736, 532474871616, 532810814720, 533141706048,
  533467545600, 533788333376, 534104069376, 534414753600, 534720386048, 535020966720, 535316495616, 535606972736, 535892398080, 536172771648,
  536448093440, 536718363456, 536983581696, 537243748160, 537498862848, 537748925760, 537993936896, 538233896256, 538468803840, 538698659648,
  538923463680, 539143215936, 539357916416, 539567565120, 539772162048, 539971707200, 540166200576, 540355642176, 540540032000, 540719370048,
  540893656320, 541062890816, 541227073536, 541386204480, 541540283648, 541689311040, 541833286656, 541972210496, 542106082560, 542234902848,
  542358671360, 542477388096, 542591053056, 542699666240, 542803227648, 542901737280, 542995195136, 543083601216, 543166955520, 543245258048,
  543318508800, 543386707776, 543449854976, 543507950400, 543560994048, 543608985920, 543651926016, 543689814336, 543722650880, 543750435648,
  543773168640, 543790849856, 543803479296, 543811056960, 543813582848, 543811056960, 543803479296, 543790849856, 543773168640, 543750435648,
  543722650880, 543689814336, 543651926016, 543608985920, 543560994048, 543507950400, 543449854976, 543386707776, 543318508800, 543245258048,
  543166955520, 543083601216, 542995195136, 542901737280, 542803227648, 542699666240, 542591053056, 542477388096, 542358671360, 542234902848,
  542106082560, 541972210496, 541833286656, 541689311040, 541540283648, 541386204480, 541227073536, 541062890816, 540893656320, 540719370048,
  540540032000, 540355642176, 540166200576, 539971707200, 539772162048, 539567565120, 539357916416, 539143215936, 538923463680, 538698659648,
  538468803840, 538233896256, 537993936896, 537748925760, 537498862848, 537243748160, 536983581696, 536718363456, 536448093440, 536172771648,
  535892398080, 535606972736, 535316495616, 535020966720, 534720386048, 534414753600, 534104069376, 533788333376, 533467545600, 533141706048,
  532810814720, 532474871616, 532133876736, 531787830080, 531436731648, 531080581440, 530719379456, 530353125696, 529981820160, 529605462848,
  529224053760, 528837592896, 528446080256, 528049515840, 527647899648, 527241231680, 526829511936, 526412740416, 525990917120, 525564042048,
  525132115200, 524695136576, 524253106176, 523806024000, 523353890048, 522896704320, 522434466816, 521967177536, 521494836480, 521017443648,
  520534999040, 520047502656, 519554954496, 519057354560, 518554702848, 518046999360, 517534244096, 517016437056, 516493578240, 515965667648,
  515432705280, 514894691136, 514351625216, 513803507520, 513250338048, 512692116800, 512128843776, 511560518976, 510987142400, 510408714048,
  509825233920, 509236702016, 508643118336, 508044482880, 507440795648, 506832056640, 506218265856, 505599423296, 504975528960, 504346582848,
  503712584960, 503073535296, 502429433856, 501780280640, 501126075648, 500466818880, 499802510336, 499133150016, 498458737920, 497779274048,
  497094758400, 496405190976, 495710571776, 495010900800, 494306178048, 493596403520, 492881577216, 492161699136, 491436769280, 490706787648,
  489971754240, 489231669056, 488486532096, 487736343360, 486981102848, 486220810560, 485455466496, 484685070656, 483909623040, 483129123648,
  482343572480, 481552969536, 480757314816, 479956608320, 479150850048, 478340040000, 477524178176, 476703264576, 475877299200, 475046282048,
  474210213120, 473369092416, 472522919936, 471671695680, 470815419648, 469954091840, 469087712256, 468216280896, 467339797760, 466458262848,
  465571676160, 464680037696, 463783347456, 462881605440, 461974811648, 461062966080, 460146068736, 459224119616, 458297118720, 457365066048,
  456427961600, 455485805376, 454538597376, 453586337600, 452629026048, 451666662720, 450699247616, 449726780736, 448749262080, 447766691648,
  446779069440, 445786395456, 444788669696, 443785892160, 442778062848, 441765181760, 440747248896, 439724264256, 438696227840, 437663139648,
  436624999680, 435581807936, 434533564416, 433480269120, 432421922048, 431358523200, 430290072576, 429216570176, 428138016000, 427054410048,
  425965752320, 424872042816, 423773281536, 422669468480, 421560603648, 420446687040, 419327718656, 418203698496, 417074626560, 415940502848,
  414801327360, 413657100096, 412507821056, 411353490240, 410194107648, 409029673280, 407860187136, 406685649216, 405506059520, 404321418048,
  403131724800, 401936979776, 400737182976, 399532334400, 398322434048, 397107481920, 395887478016, 394662422336, 393432314880, 392197155648,
  390956944640, 389711681856, 388461367296, 387206000960, 385945582848, 384680112960, 383409591296, 382134017856, 380853392640, 379567715648,
  378276986880, 376981206336, 375680374016, 374374489920, 373063554048, 371747566400, 370426526976, 369100435776, 367769292800, 366433098048,
  365091851520, 363745553216, 362394203136, 361037801280, 359676347648, 358309842240, 356938285056, 355561676096, 354180015360, 352793302848,
  351401538560, 350004722496, 348602854656, 347195935040, 345783963648, 344366940480, 342944865536, 341517738816, 340085560320, 338648330048,
  337206048000, 335758714176, 334306328576, 332848891200, 331386402048, 329918861120, 328446268416, 326968623936, 325485927680, 323998179648,
  322505379840, 321007528256, 319504624896, 317996669760, 316483662848, 314965604160, 313442493696, 311914331456, 310381117440, 308842851648,
  307299534080, 305751164736, 304197743616, 302639270720, 301075746048, 299507169600, 297933541376, 296354861376, 294771129600, 293182346048,
  291588510720, 289989623616, 288385684736, 286776694080, 285162651648, 283543557440, 281919411456, 280290213696, 278655964160, 277016662848,
  275372309760, 273722904896, 272068448256, 270408939840, 268744379648, 267074767680, 265400103936, 263720388416, 262035621120, 260345802048,
  258650931200, 256951008576, 255246034176, 253536008000, 251820930048, 250100800320, 248375618816, 246645385536, 244910100480, 243169763648,
  241424375040, 239673934656, 237918442496, 236157898560, 234392302848, 232621655360, 230845956096, 229065205056, 227279402240, 225488547648,
  223692641280, 221891683136, 220085673216, 218274611520, 216458498048, 214637332800, 212811115776, 210979846976, 209143526400, 207302154048,
  205455729920, 203604254016, 201747726336, 199886146880, 198019515648, 196147832640, 194271097856, 192389311296, 190502472960, 188610582848,
  186713640960, 184811647296, 182904601856, 180992504640, 179075355648, 177153154880, 175225902336, 173293598016, 171356241920, 169413834048,
  167466374400, 165513862976, 163556299776, 161593684800, 159626018048, 157653299520, 155675529216, 153692707136, 151704833280, 149711907648,
  147713930240, 145710901056, 143702820096, 141689687360, 139671502848, 137648266560, 135619978496, 133586638656, 131548247040, 129504803648,
  127456308480, 125402761536, 123344162816, 121280512320, 119211810048, 117138056000, 115059250176, 112975392576, 110886483200, 108792522048,
  106693509120, 104589444416, 102480327936, 100366159680, 98246939648, 96122667840, 93993344256, 91858968896, 89719541760, 87575062848,
  85425532160, 83270949696, 81111315456, 78946629440, 76776891648, 74602102080, 72422260736, 70237367616, 68047422720, 65852426048,
  63652377600, 61447277376, 59237125376, 57021921600, 54801666048, 52576358720, 50345999616, 48110588736, 45870126080, 43624611648,
  41374045440, 39118427456, 36857757696, 34592036160, 32321262848, 30045437760, 27764560896, 25478632256, 23187651840, 20891619648,
  18590535680, 16284399936, 13973212416, 11656973120, 9335682048, 7009339200, 4677944576, 2341498176, 0]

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
[0, 334105434, 667491362, 1000157785, 1332104703, 1663332115, 1993840022, 2323628423, 2652697319, 2981046709,
  3308676594, 3635586974, 3961777848, 4287249217, 4612001080, 4936033438, 5259346290, 5581939637, 5903813478, 6224967814,
  6545402644, 6865117969, 7184113788, 7502390102, 7819946910, 8136784213, 8452902010, 8768300302, 9082979088, 9396938369,
  9710178145, 10022698415, 10334499180, 10645580440, 10955942194, 11265584443, 11574507187, 11882710426, 12190194159, 12496958387,
  12803003110, 13108328328, 13412934041, 13716820249, 14019986952, 14322434150, 14624161844, 14925170033, 15225458717, 15525027896,
  15823877571, 16122007741, 16419418407, 16716109568, 17012081224, 17307333376, 17601866024, 17895679167, 18188772806, 18481146941,
  18772801571, 19063736697, 19353952319, 19643448437, 19932225051, 20220282160, 20507619765, 20794237866, 21080136463, 21365315556,
  21649775145, 21933515230, 22216535811, 22498836888, 22780418461, 23061280530, 23341423094, 23620846154, 23899549710, 24177533762,
  24454798310, 24731343354, 25007168893, 25282274928, 25556661459, 25830328485, 26103276007, 26375504024, 26647012537, 26917801545,
  27187871048, 27457221046, 27725851540, 27993762529, 28260954013, 28527425991, 28793178464, 29058211432, 29322524895, 29586118852,
  29848993303, 30111148249, 30372583689, 30633299623, 30893296051, 31152572973, 31411130389, 31668968299, 31926086702, 32182485599,
  32438164989, 32693124873, 32947365250, 33200886120, 33453687483, 33705769339, 33957131688, 34207774530, 34457697865, 34706901693,
  34955386013, 35203150826, 35450196132, 35696521930, 35942128221, 36187015004, 36431182280, 36674630048, 36917358309, 37159367062,
  37400656308, 37641226046, 37881076277, 38120207000, 38358618216, 38596309925, 38833282127, 39069534821, 39305068008, 39539881689,
  39773975863, 40007350530, 40240005691, 40471941345, 40703157493, 40933654135, 41163431271, 41392488902, 41620827027, 41848445647,
  42075344762, 42301524372, 42526984478, 42751725080, 42975746178, 43199047772, 43421629862, 43643492449, 43864635533, 44085059114,
  44304763193, 44523747770, 44742012845, 44959558418, 45176384490, 45392491061, 45607878131, 45822545700, 46036493768, 46249722336,
  46462231404, 46674020972, 46885091040, 47095441609, 47305072678, 47513984248, 47722176319, 47929648891, 48136401963, 48342435536,
  48547749610, 48752344185, 48956219261, 49159374838, 49361810916, 49563527494, 49764524573, 49964802152, 50164360231, 50363198810,
  50561317889, 50758717468, 50955397546, 51151358123, 51346599199, 51541120773, 51734922845, 51928005415, 52120368482, 52312012046,
  52502936106, 52693140662, 52882625713, 53071391259, 53259437300, 53446763835, 53633370863, 53819258384, 54004426398, 54188874903,
  54372603900, 54555613387, 54737903365, 54919473832, 55100324788, 55280456233, 55459868166, 55638560586, 55816533493, 55993786886,
  56170320765, 56346135130, 56521229980, 56695605314, 56869261132, 57042197434, 57214414219, 57385911487, 57556689237, 57726747470,
  57896086185, 58064705381, 58232605059, 58399785218, 58566245859, 58731986981, 58897008584, 59061310668, 59224893233, 59387756280,
  59549899808, 59711323818, 59872028310, 60032013284, 60191278741, 60349824681, 60507651104, 60664758012, 60821145404, 60976813281,
  61131761644, 61285990494, 61439499832, 61592289658, 61744359974, 61895710780, 62046342077, 62196253867, 62345446150, 62493918928,
  62641672202, 62788705973, 62935020243, 63080615013, 63225490284, 63369646058, 63513082336, 63655799120, 63797796411, 63939074211,
  64079632522, 64219471345, 64358590681, 64496990532, 64634670899, 64771631784, 64907873189, 65043395115, 65178197563, 65312280535,
  65445644032, 65578288055, 65710212606, 65841417685, 65971903293, 66101669431, 66230716100, 66359043300, 66486651031, 66613539294,
  66739708089, 66865157416, 66989887274, 67113897663, 67237188583, 67359760032, 67481612010, 67602744515, 67723157547, 67842851103,
  67961825183, 68080079784, 68197614905, 68314430543, 68430526697, 68545903364, 68660560542, 68774498228, 68887716419, 69000215113,
  69111994307, 69223053998, 69333394183, 69443014858, 69551916021, 69660097669, 69767559798, 69874302405, 69980325486, 70085629039,
  70190213060, 70294077546, 70397222493, 70499647899, 70601353760, 70702340073, 70802606835, 70902154043, 71000981694, 71099089785,
  71196478314, 71293147278, 71389096675, 71484326502, 71578836758, 71672627440, 71765698546, 71858050075, 71949682026, 72040594397,
  72130787188, 72220260397, 72309014024, 72397048069, 72484362531, 72570957411, 72656832709, 72741988426, 72826424562, 72910141119,
  72993138098, 73075415501, 73156973330, 73237811587, 73317930275, 73397329397, 73476008955, 73553968954, 73631209396, 73707730286,
  73783531628, 73858613426, 73932975686, 74006618412, 74079541609, 74151745283, 74223229440, 74293994086, 74364039227, 74433364870,
  74501971022, 74569857689, 74637024878, 74703472597, 74769200853, 74834209654, 74898499007, 74962068920, 75024919402, 75087050460,
  75148462102, 75209154336, 75269127171, 75328380614, 75386914674, 75444729358, 75501824674, 75558200631, 75613857235, 75668794494,
  75723012415, 75776511005, 75829290271, 75881350219, 75932690855, 75983312184, 76033214211, 76082396940, 76130860375, 76178604519,
  76225629375, 76271934944, 76317521227, 76362388225, 76406535936, 76449964358, 76492673487, 76534663320, 76575933851, 76616485072,
  76656316975, 76695429549, 76733822783, 76771496663, 76808451174, 76844686299, 76880202021, 76914998321, 76949075180, 76982432577,
  77015070492, 77046988903, 77078187788, 77108667125, 77138426892, 77167467066, 77195787625, 77223388547, 77250269809, 77276431389,
  77301873266, 77326595419, 77350597827, 77373880470, 77396443328, 77418286384, 77439409619, 77459813016, 77479496560, 77498460235,
  77516704027, 77534227924, 77551031913, 77567115984, 77582480127, 77597124334, 77611048598, 77624252913, 77636737275, 77648501681,
  77659546129, 77669870619, 77679475151, 77688359729, 77696524356, 77703969038, 77710693782, 77716698597, 77721983493, 77726548482,
  77730393577, 77733518793, 77735924145, 77737609652, 77738575332, 77738821206, 77738347296, 77737153625, 77735240217, 77732607099,
  77729254297, 77725181840, 77720389757, 77714878079, 77708646838, 77701696066, 77694025796, 77685636063, 77676526902, 77666698350,
  77656150443, 77644883219, 77632896716, 77620190972, 77606766027, 77592621919, 77577758689, 77562176376, 77545875020, 77528854661,
  77511115339, 77492657094, 77473479965, 77453583991, 77432969210, 77411635660, 77389583378, 77366812401, 77343322763, 77319114499,
  77294187641, 77268542222, 77242178271, 77215095816, 77187294884, 77158775500, 77129537686, 77099581462, 77068906845, 77037513851,
  77005402492, 76972572778, 76939024714, 76904758302, 76869773542, 76834070429, 76797648954, 76760509103, 76722650859, 76684074199,
  76644779096, 76604765516, 76564033420, 76522582764, 76480413497, 76437525561, 76393918891, 76349593414, 76304549051, 76258785714,
  76212303305, 76165101719, 76117180839, 76068540539, 76019180682, 75969101119, 75918301688, 75866782215, 75814542511, 75761582373,
  75707901580, 75653499893, 75598377092, 75542532976, 75485967360, 75428680075, 75370670969, 75311939905, 75252486767, 75192311450,
  75131413863, 75069793930, 75007451589, 74944386791, 74880599501, 74816089697, 74750857369, 74684902518, 74618225159, 74550825317,
  74482703027, 74413858336, 74344291301, 74274001989, 74202990475, 74131256844, 74058801190, 73985623616, 73911724230, 73837103151,
  73761760503, 73685696418, 73608911034, 73531404496, 73453176955, 73374228566, 73294559490, 73214169893, 73133059945, 73051229820,
  72968679697, 72885409757, 72801420189, 72716711196, 72631282980, 72545135747, 72458269702, 72370685051, 72282382000, 72193360755,
  72103621522, 72013164510, 71921989927, 71830097979, 71737488869, 71644162798, 71550119964, 71455360562, 71359884782, 71263692813,
  71166784837, 71069161032, 70970821572, 70871766625, 70771996353, 70671510912, 70570310452, 70468395119, 70365765052, 70262420383,
  70158361234, 70053587718, 69948099939, 69841897993, 69734981964, 69627351927, 69519007945, 69409950069, 69300178339, 69189692783,
  69078493415, 68966580236, 68853953234, 68740612384, 68626557642, 68511788951, 68396306236, 68280109406, 68163198352, 68045572947,
  67927233046, 67808178482, 67688409069, 67567924600, 67446724846, 67324809556, 67202178454, 67078831240, 66954767588, 66829987146,
  66704489534, 66578274345, 66451341140, 66323689452, 66195318780, 66066228590, 65936418313, 65805887343, 65674635036, 65542660706,
  65409963627, 65276543027, 65142398090, 65007527950, 64871931690, 64735608339, 64598556869, 64460776190, 64322265149, 64183022523,
  64043047017, 63902337256, 63760891780, 63618709039, 63475787381, 63332125045, 63187720150, 63042570679, 62896674462, 62750029155,
  62602632203, 62454485730, 62305591903, 62155952770, 62005570217, 61854446178, 61702582548, 61549981906, 61396645470, 61242575067,
  61087772486, 60932239479, 60775977761, 60618989009, 60461274864, 60302836928, 60143676721, 59983795770, 59823195566, 59661877561,
  59499843170, 59337093770, 59173630652, 59009455117, 58844568427, 58678971806, 58512666440, 58345653426, 58177933872, 58009508848,
  57840379383, 57670546467, 57500011051, 57328774045, 57156836320, 56984198652, 56810861831, 56636826606, 56462093684, 56286663731,
  56110537371, 55933715861, 55756200973, 55577993073, 55399092596, 55219499819, 55039214973, 54858238364, 54676570133, 54494210375,
  54311159871, 54127418616, 53942986558, 53757863597, 53572049585, 53385544324, 53198347566, 53010459145, 52821878710, 52632605857,
  52442640130, 52251981158, 52060628374, 51868581156, 51675838970, 51482401077, 51288267124, 51093436400, 50897907981, 50701680881,
  50504754051, 50307126377, 50108796839, 49909764186, 49710027099, 49509584187, 49308433986, 49106575132, 48904006007, 48700724917,
  48496730085, 48292019916, 48086592604, 47880445852, 47673577694, 47465985975, 47257668271, 47048622375, 46838845635, 46628335693,
  46417089634, 46205104731, 45992378056, 45778906542, 45564687024, 45349716176, 45133990500, 44917506379, 44700260044, 44482247565,
  44263464861, 44043907632, 43823571582, 43602452021, 43380544051, 43157842553, 42934342173, 42710037305, 42484922078, 42258990333,
  42032235609, 41804651114, 41576229790, 41346964080, 41116846011, 40885867155, 40654018583, 40421290814, 40187673760, 39953156652,
  39717727993, 39481375365, 39244085362, 39005843433, 38766633681, 38526438621, 38285238810, 38043012405, 37799734496, 37555375385,
  37310540626, 37065238141, 36819454551, 36573170871, 36326395044, 36079124188, 35831448999, 35583195176, 35334443005, 35085189475,
  34835431532, 34585166082, 34334389986, 34083100063, 33831293086, 33578959881, 33326103034, 33072719178, 32818804895, 32564356719,
  32309371129, 32053838364, 31797760996, 31541135343, 31283957680, 31026224199, 30767924578, 30509061376, 30249630629, 29989628281,
  29729050224, 29467892283, 29206150215, 28943819703, 28680889433, 28417361878, 28153232501, 27888496682, 27623149721, 27357186837,
  27090690936, 26823730396, 26556123878, 26287880995, 26018981468, 25749419797, 25479205769, 25208318296, 24936751584, 24664594751,
  24391746603, 24118200960, 23843951546, 23568991924, 23293315538, 23016915710, 22739802738, 22461952460, 22183357754, 21904011304,
  21623923664, 21343069155, 21061439987, 20779046867, 20495862858, 20211937153, 19927222893, 19641691823, 19355334937, 19068142957,
  18780106387, 18491236337, 18201501895, 17910892781, 17619398453, 17327008032, 17033732829, 16739538829, 16444414177, 16148346684,
  15851358092, 15553419251, 15254464778, 14954535221, 14653604108, 14351634323, 14048651727, 13744596159, 13439503043, 13133297983,
  12826002181, 12517586845, 12208031152, 11897319193, 11585426694, 11272328178, 10958004747, 10642432767, 10325587739, 10007445937,
  9687975052, 9367171046, 9044978589, 8721365853, 8396299278, 8069743131, 7741659217, 7412007757, 7080745195, 6747826106,
  6413201151, 6076828884, 5738637441, 5398565023, 5056544603, 4712502658, 4366358499, 4018023700, 3667399701, 3314380940,
  2958836323, 2600624886, 2239584525, 1875525656, 1508225757, 1137413168, 762756110, 383834118, 0]

private def eVec130 : List Nat :=
[0, 4219014, 8433759, 12644189, 16850261, 21051928, 25249147, 29441873, 33630061, 37813667,
  41992646, 46166955, 50336549, 54501385, 58661417, 62816604, 66966900, 71112262, 75252647, 79388011,
  83518311, 87643504, 91763547, 95878396, 99988009, 104092343, 108191355, 112285003, 116373245, 120456037,
  124533337, 128605105, 132671296, 136731870, 140786785, 144835998, 148879469, 152917156, 156949017, 160975011,
  164995097, 169009233, 173017380, 177019496, 181015539, 185005471, 188989249, 192966835, 196938186, 200903264,
  204862029, 208814439, 212760456, 216700039, 220633150, 224559748, 228479795, 232393250, 236300075, 240200231,
  244093679, 247980380, 251860295, 255733386, 259599615, 263458942, 267311331, 271156742, 274995139, 278826482,
  282650734, 286467859, 290277817, 294080572, 297876087, 301664325, 305445248, 309218819, 312985003, 316743761,
  320495059, 324238859, 327975125, 331703821, 335424911, 339138359, 342844129, 346542186, 350232495, 353915019,
  357589724, 361256574, 364915535, 368566571, 372209649, 375844732, 379471788, 383090780, 386701676, 390304441,
  393899041, 397485442, 401063611, 404633514, 408195117, 411748388, 415293292, 418829798, 422357871, 425877480,
  429388591, 432891172, 436385191, 439870615, 443347412, 446815550, 450274998, 453725723, 457167695, 460600881,
  464025250, 467440771, 470847412, 474245144, 477633935, 481013755, 484384572, 487746358, 491099080, 494442710,
  497777217, 501102571, 504418743, 507725703, 511023422, 514311871, 517591019, 520860839, 524121301, 527372377,
  530614038, 533846255, 537069001, 540282246, 543485964, 546680125, 549864703, 553039669, 556204997, 559360659,
  562506627, 565642874, 568769374, 571886101, 574993026, 578090124, 581177368, 584254732, 587322191, 590379717,
  593427286, 596464871, 599492447, 602509989, 605517472, 608514870, 611502159, 614479313, 617446308, 620403120,
  623349724, 626286096, 629212211, 632128047, 635033578, 637928783, 640813636, 643688114, 646552195, 649405856,
  652249072, 655081823, 657904084, 660715834, 663517049, 666307709, 669087791, 671857272, 674616132, 677364348,
  680101899, 682828764, 685544922, 688250351, 690945031, 693628940, 696302059, 698964367, 701615844, 704256468,
  706886222, 709505083, 712113034, 714710053, 717296123, 719871223, 722435334, 724988438, 727530516, 730061548,
  732581517, 735090404, 737588191, 740074859, 742550391, 745014769, 747467975, 749909992, 752340803, 754760389,
  757168735, 759565823, 761951637, 764326160, 766689375, 769041266, 771381817, 773711012, 776028836, 778335271,
  780630304, 782913918, 785186098, 787446829, 789696096, 791933885, 794160180, 796374967, 798578232, 800769960,
  802950138, 805118751, 807275786, 809421229, 811555067, 813677286, 815787873, 817886815, 819974100, 822049713,
  824113644, 826165879, 828206407, 830235214, 832252290, 834257622, 836251198, 838233007, 840203039, 842161280,
  844107721, 846042350, 847965157, 849876131, 851775261, 853662538, 855537950, 857401489, 859253143, 861092904,
  862920761, 864736706, 866540728, 868332819, 870112971, 871881173, 873637417, 875381695, 877113998, 878834318,
  880542647, 882238977, 883923299, 885595608, 887255894, 888904151, 890540371, 892164547, 893776672, 895376740,
  896964744, 898540676, 900104532, 901656305, 903195988, 904723576, 906239063, 907742444, 909233712, 910712863,
  912179892, 913634792, 915077561, 916508192, 917926681, 919333023, 920727216, 922109253, 923479132, 924836848,
  926182397, 927515777, 928836983, 930146013, 931442863, 932727530, 934000011, 935260304, 936508406, 937744315,
  938968029, 940179544, 941378860, 942565975, 943740886, 944903593, 946054093, 947192386, 948318471, 949432346,
  950534011, 951623465, 952700708, 953765739, 954818558, 955859165, 956887559, 957903742, 958907714, 959899474,
  960879024, 961846364, 962801495, 963744419, 964675137, 965593649, 966499957, 967394064, 968275970, 969145678,
  970003190, 970848508, 971681634, 972502571, 973311321, 974107887, 974892272, 975664480, 976424513, 977172374,
  977908067, 978631597, 979342965, 980042177, 980729236, 981404147, 982066914, 982717540, 983356032, 983982393,
  984596629, 985198744, 985788744, 986366633, 986932417, 987486103, 988027694, 988557198, 989074620, 989579966,
  990073242, 990554456, 991023612, 991480718, 991925781, 992358808, 992779804, 993188779, 993585738, 993970689,
  994343641, 994704599, 995053573, 995390570, 995715599, 996028666, 996329782, 996618953, 996896189, 997161499,
  997414890, 997656373, 997885955, 998103648, 998309458, 998503397, 998685473, 998855697, 999014078, 999160625,
  999295350, 999418262, 999529371, 999628689, 999716224, 999791989, 999855994, 999908249, 999948766, 999977556,
  999994630, 1000000000, 999993677, 999975672, 999945998, 999904667, 999851689, 999787079, 999710847, 999623007,
  999523570, 999412550, 999289959, 999155811, 999010117, 998852893, 998684150, 998503902, 998312163, 998108947,
  997894267, 997668137, 997430571, 997181585, 996921191, 996649404, 996366240, 996071712, 995765836, 995448626,
  995120098, 994780267, 994429148, 994066757, 993693109, 993308220, 992912106, 992504783, 992086267, 991656574,
  991215720, 990763722, 990300597, 989826361, 989341031, 988844624, 988337157, 987818647, 987289111, 986748567,
  986197032, 985634525, 985061062, 984476661, 983881341, 983275120, 982658015, 982030045, 981391228, 980741584,
  980081130, 979409885, 978727868, 978035098, 977331594, 976617376, 975892461, 975156871, 974410623, 973653738,
  972886236, 972108135, 971319456, 970520220, 969710444, 968890151, 968059360, 967218092, 966366366, 965504203,
  964631625, 963748651, 962855302, 961951599, 961037563, 960113215, 959178577, 958233668, 957278511, 956313127,
  955337537, 954351763, 953355826, 952349748, 951333551, 950307256, 949270885, 948224461, 947168005, 946101539,
  945025086, 943938668, 942842306, 941736024, 940619844, 939493788, 938357879, 937212139, 936056591, 934891259,
  933716163, 932531329, 931336778, 930132533, 928918618, 927695056, 926461869, 925219081, 923966715, 922704794,
  921433343, 920152383, 918861940, 917562036, 916252695, 914933943, 913605802, 912268299, 910921456, 909565301,
  908199856, 906825149, 905441203, 904048045, 902645701, 901234196, 899813556, 898383807, 896944976, 895497090,
  894040174, 892574255, 891099361, 889615518, 888122752, 886621093, 885110566, 883591198, 882063019, 880526054,
  878980332, 877425880, 875862727, 874290900, 872710428, 871121338, 869523658, 867917417, 866302644, 864679366,
  863047613, 861407412, 859758792, 858101783, 856436412, 854762708, 853080701, 851390420, 849691892, 847985147,
  846270215, 844547123, 842815902, 841076580, 839329187, 837573752, 835810304, 834038871, 832259485, 830472173,
  828676965, 826873891, 825062979, 823244260, 821417762, 819583515, 817741548, 815891891, 814034573, 812169624,
  810297072, 808416948, 806529281, 804634099, 802731433, 800821312, 798903766, 796978823, 795046512, 793106865,
  791159909, 789205673, 787244188, 785275483, 783299586, 781316528, 779326336, 777329041, 775324672, 773313257,
  771294825, 769269407, 767237030, 765197724, 763151518, 761098440, 759038521, 756971787, 754898269, 752817995,
  750730993, 748637293, 746536923, 744429912, 742316288, 740196079, 738069315, 735936023, 733796233, 731649971,
  729497268, 727338149, 725172645, 723000783, 720822591, 718638097, 716447329, 714250315, 712047083, 709837660,
  707622074, 705400353, 703172524, 700938616, 698698655, 696452668, 694200684, 691942729, 689678831, 687409016,
  685133313, 682851765, 680564418, 678271318, 675972507, 673668030, 671357930, 669042251, 666721036, 664394327,
  662062167, 659724597, 657381659, 655033394, 652679843, 650321048, 647957048, 645587883, 643213593, 640834218,
  638449796, 636060366, 633665968, 631266639, 628862417, 626453339, 624039444, 621620768, 619197347, 616769220,
  614336420, 611898986, 609456951, 607010352, 604559224, 602103601, 599643519, 597179011, 594710111, 592236854,
  589759272, 587277400, 584791269, 582300913, 579806365, 577307656, 574804819, 572297885, 569786885, 567271852,
  564752816, 562229808, 559702859, 557171998, 554637256, 552098663, 549556248, 547010041, 544460070, 541906366,
  539348956, 536787870, 534223134, 531654779, 529082830, 526507316, 523928265, 521345704, 518759658, 516170157,
  513577225, 510980890, 508381177, 505778112, 503171722, 500562032, 497949067, 495332852, 492713413, 490090774,
  487464960, 484835996, 482203905, 479568711, 476930439, 474289112, 471644753, 468997387, 466347035, 463693722,
  461037469, 458378300, 455716237, 453051301, 450383516, 447712904, 445039485, 442363281, 439684315, 437002606,
  434318177, 431631048, 428941240, 426248773, 423553669, 420855946, 418155627, 415452729, 412747274, 410039281,
  407328769, 404615758, 401900267, 399182315, 396461921, 393739104, 391013882, 388286274, 385556299, 382823974,
  380089318, 377352348, 374613083, 371871540, 369127736, 366381689, 363633416, 360882934, 358130261, 355375413,
  352620565, 349865717, 347110869, 344356021, 341601173, 338846325, 336091477, 333336629, 330581781, 327826933,
  325072085, 322317237, 319562389, 316807541, 314052693, 311297845, 308542997, 305788149, 303033301, 300278453,
  297523605, 294768757, 292013909, 289259061, 286504213, 283749365, 280994517, 278239669, 275484821, 272729973,
  269975125, 267220277, 264465429, 261710581, 258955733, 256200885, 253446037, 250691189, 247936341, 245181493,
  242426645, 239671797, 236916949, 234162101, 231407253, 228652405, 225897557, 223142709, 220387861, 217633013,
  214878165, 212123317, 209368469, 206613621, 203858773, 201103925, 198349077, 195594229, 192839381, 190084533,
  187329685, 184574837, 181819989, 179065141, 176310293, 173555445, 170800597, 168045749, 165290901, 162536053,
  159781205, 157026357, 154271509, 151516661, 148761813, 146006965, 143252117, 140497269, 137742421, 134987573,
  132232725, 129477877, 126723029, 123968181, 121213333, 118458485, 115703637, 112948789, 110193941, 107439093,
  104684245, 101929397, 99174549, 96419701, 93664853, 90910005, 88155157, 85400309, 82645461, 79890613,
  77135765, 74380917, 71626069, 68871221, 66116373, 63361525, 60606677, 57851829, 55096980, 52342131,
  49587282, 46832433, 44077584, 41322735, 38567886, 35813037, 33058188, 30303339, 27548490, 24793641,
  22038792, 19283943, 16529094, 13774245, 11019396, 8264547, 5509698, 2754849, 0]

private def u130 : List Nat :=
[0, 334105435, 667491363, 1000157786, 1332104704, 1663332116, 1993840023, 2323628424, 2652697320, 2981046710,
  3308676595, 3635586976, 3961777850, 4287249219, 4612001082, 4936033440, 5259346292, 5581939639, 5903813480, 6224967816,
  6545402646, 6865117971, 7184113791, 7502390105, 7819946913, 8136784216, 8452902013, 8768300305, 9082979091, 9396938372,
  9710178148, 10022698418, 10334499183, 10645580444, 10955942198, 11265584447, 11574507191, 11882710430, 12190194163, 12496958391,
  12803003114, 13108328332, 13412934045, 13716820253, 14019986956, 14322434155, 14624161849, 14925170038, 15225458722, 15525027901,
  15823877576, 16122007746, 16419418412, 16716109573, 17012081229, 17307333381, 17601866030, 17895679173, 18188772812, 18481146947,
  18772801577, 19063736703, 19353952325, 19643448443, 19932225057, 20220282166, 20507619771, 20794237872, 21080136470, 21365315563,
  21649775152, 21933515237, 22216535818, 22498836895, 22780418468, 23061280537, 23341423101, 23620846161, 23899549717, 24177533769,
  24454798318, 24731343362, 25007168901, 25282274936, 25556661467, 25830328493, 26103276015, 26375504032, 26647012545, 26917801553,
  27187871056, 27457221054, 27725851549, 27993762538, 28260954022, 28527426000, 28793178473, 29058211441, 29322524904, 29586118861,
  29848993312, 30111148258, 30372583698, 30633299632, 30893296060, 31152572983, 31411130399, 31668968309, 31926086712, 32182485609,
  32438164999, 32693124883, 32947365260, 33200886130, 33453687493, 33705769349, 33957131698, 34207774540, 34457697876, 34706901704,
  34955386024, 35203150837, 35450196143, 35696521941, 35942128232, 36187015015, 36431182291, 36674630059, 36917358320, 37159367073,
  37400656319, 37641226058, 37881076289, 38120207012, 38358618228, 38596309937, 38833282139, 39069534833, 39305068020, 39539881701,
  39773975875, 40007350542, 40240005703, 40471941357, 40703157505, 40933654148, 41163431284, 41392488915, 41620827040, 41848445660,
  42075344775, 42301524385, 42526984491, 42751725093, 42975746191, 43199047785, 43421629875, 43643492462, 43864635546, 44085059127,
  44304763207, 44523747784, 44742012859, 44959558432, 45176384504, 45392491075, 45607878145, 45822545714, 46036493782, 46249722350,
  46462231418, 46674020986, 46885091054, 47095441623, 47305072692, 47513984263, 47722176334, 47929648906, 48136401978, 48342435551,
  48547749625, 48752344200, 48956219276, 49159374853, 49361810931, 49563527509, 49764524588, 49964802167, 50164360246, 50363198825,
  50561317904, 50758717484, 50955397562, 51151358139, 51346599215, 51541120789, 51734922861, 51928005431, 52120368498, 52312012062,
  52502936122, 52693140678, 52882625729, 53071391275, 53259437316, 53446763851, 53633370879, 53819258400, 54004426415, 54188874920,
  54372603917, 54555613404, 54737903382, 54919473849, 55100324805, 55280456250, 55459868183, 55638560603, 55816533510, 55993786903,
  56170320782, 56346135147, 56521229997, 56695605331, 56869261149, 57042197451, 57214414236, 57385911505, 57556689255, 57726747488,
  57896086203, 58064705399, 58232605077, 58399785236, 58566245877, 58731986999, 58897008602, 59061310686, 59224893251, 59387756298,
  59549899826, 59711323836, 59872028328, 60032013302, 60191278759, 60349824699, 60507651122, 60664758030, 60821145423, 60976813300,
  61131761663, 61285990513, 61439499851, 61592289677, 61744359993, 61895710799, 62046342096, 62196253886, 62345446169, 62493918947,
  62641672221, 62788705992, 62935020262, 63080615032, 63225490303, 63369646077, 63513082355, 63655799139, 63797796430, 63939074230,
  64079632541, 64219471365, 64358590701, 64496990552, 64634670919, 64771631804, 64907873209, 65043395135, 65178197583, 65312280555,
  65445644052, 65578288075, 65710212626, 65841417705, 65971903313, 66101669451, 66230716120, 66359043320, 66486651051, 66613539314,
  66739708109, 66865157436, 66989887294, 67113897683, 67237188603, 67359760052, 67481612030, 67602744535, 67723157568, 67842851124,
  67961825204, 68080079805, 68197614926, 68314430564, 68430526718, 68545903385, 68660560563, 68774498249, 68887716440, 69000215134,
  69111994328, 69223054019, 69333394204, 69443014879, 69551916042, 69660097690, 69767559819, 69874302426, 69980325507, 70085629060,
  70190213081, 70294077567, 70397222514, 70499647920, 70601353781, 70702340094, 70802606856, 70902154064, 71000981715, 71099089806,
  71196478335, 71293147299, 71389096696, 71484326523, 71578836780, 71672627462, 71765698568, 71858050097, 71949682048, 72040594419,
  72130787210, 72220260419, 72309014046, 72397048091, 72484362553, 72570957433, 72656832731, 72741988448, 72826424584, 72910141141,
  72993138120, 73075415523, 73156973352, 73237811609, 73317930297, 73397329419, 73476008977, 73553968976, 73631209418, 73707730308,
  73783531650, 73858613448, 73932975708, 74006618434, 74079541631, 74151745305, 74223229462, 74293994108, 74364039249, 74433364892,
  74501971044, 74569857711, 74637024900, 74703472619, 74769200875, 74834209676, 74898499029, 74962068942, 75024919424, 75087050482,
  75148462124, 75209154358, 75269127193, 75328380636, 75386914696, 75444729380, 75501824696, 75558200653, 75613857257, 75668794516,
  75723012437, 75776511027, 75829290293, 75881350241, 75932690877, 75983312206, 76033214233, 76082396962, 76130860397, 76178604541,
  76225629397, 76271934966, 76317521249, 76362388247, 76406535958, 76449964380, 76492673509, 76534663342, 76575933873, 76616485094,
  76656316997, 76695429571, 76733822805, 76771496685, 76808451196, 76844686321, 76880202043, 76914998343, 76949075202, 76982432599,
  77015070514, 77046988925, 77078187810, 77108667147, 77138426914, 77167467088, 77195787647, 77223388569, 77250269831, 77276431411,
  77301873288, 77326595441, 77350597849, 77373880492, 77396443350, 77418286406, 77439409641, 77459813038, 77479496582, 77498460257,
  77516704049, 77534227946, 77551031935, 77567116006, 77582480149, 77597124356, 77611048620, 77624252935, 77636737297, 77648501703,
  77659546151, 77669870641, 77679475173, 77688359751, 77696524378, 77703969060, 77710693804, 77716698619, 77721983515, 77726548504,
  77730393599, 77733518815, 77735924167, 77737609674, 77738575354, 77738821228, 77738347318, 77737153647, 77735240239, 77732607121,
  77729254319, 77725181862, 77720389779, 77714878101, 77708646860, 77701696088, 77694025818, 77685636085, 77676526924, 77666698372,
  77656150465, 77644883241, 77632896738, 77620190994, 77606766049, 77592621941, 77577758711, 77562176398, 77545875042, 77528854683,
  77511115361, 77492657116, 77473479987, 77453584013, 77432969232, 77411635682, 77389583400, 77366812423, 77343322785, 77319114521,
  77294187663, 77268542244, 77242178293, 77215095838, 77187294906, 77158775522, 77129537708, 77099581484, 77068906867, 77037513873,
  77005402514, 76972572799, 76939024735, 76904758323, 76869773563, 76834070450, 76797648975, 76760509124, 76722650880, 76684074220,
  76644779117, 76604765537, 76564033441, 76522582785, 76480413518, 76437525582, 76393918912, 76349593435, 76304549072, 76258785735,
  76212303326, 76165101740, 76117180860, 76068540560, 76019180703, 75969101140, 75918301709, 75866782236, 75814542532, 75761582394,
  75707901601, 75653499914, 75598377113, 75542532997, 75485967381, 75428680096, 75370670990, 75311939926, 75252486788, 75192311471,
  75131413883, 75069793950, 75007451609, 74944386811, 74880599521, 74816089717, 74750857389, 74684902538, 74618225179, 74550825337,
  74482703047, 74413858356, 74344291321, 74274002009, 74202990495, 74131256864, 74058801210, 73985623636, 73911724250, 73837103171,
  73761760523, 73685696438, 73608911054, 73531404516, 73453176975, 73374228586, 73294559510, 73214169913, 73133059965, 73051229840,
  72968679716, 72885409776, 72801420208, 72716711215, 72631282999, 72545135766, 72458269721, 72370685070, 72282382019, 72193360774,
  72103621541, 72013164529, 71921989946, 71830097998, 71737488888, 71644162817, 71550119983, 71455360581, 71359884801, 71263692832,
  71166784856, 71069161051, 70970821591, 70871766644, 70771996372, 70671510931, 70570310470, 70468395137, 70365765070, 70262420401,
  70158361252, 70053587736, 69948099957, 69841898011, 69734981982, 69627351945, 69519007963, 69409950087, 69300178357, 69189692801,
  69078493433, 68966580254, 68853953252, 68740612402, 68626557660, 68511788969, 68396306254, 68280109424, 68163198370, 68045572965,
  67927233063, 67808178499, 67688409086, 67567924617, 67446724863, 67324809573, 67202178471, 67078831257, 66954767605, 66829987163,
  66704489551, 66578274362, 66451341157, 66323689469, 66195318797, 66066228607, 65936418330, 65805887360, 65674635053, 65542660723,
  65409963644, 65276543044, 65142398106, 65007527966, 64871931706, 64735608355, 64598556885, 64460776206, 64322265165, 64183022539,
  64043047033, 63902337272, 63760891796, 63618709055, 63475787397, 63332125061, 63187720166, 63042570695, 62896674478, 62750029171,
  62602632219, 62454485746, 62305591918, 62155952785, 62005570232, 61854446193, 61702582563, 61549981921, 61396645485, 61242575082,
  61087772501, 60932239494, 60775977776, 60618989024, 60461274879, 60302836943, 60143676736, 59983795785, 59823195581, 59661877576,
  59499843185, 59337093784, 59173630666, 59009455131, 58844568441, 58678971820, 58512666454, 58345653440, 58177933886, 58009508862,
  57840379397, 57670546481, 57500011065, 57328774059, 57156836334, 56984198666, 56810861845, 56636826620, 56462093698, 56286663745,
  56110537384, 55933715874, 55756200986, 55577993086, 55399092609, 55219499832, 55039214986, 54858238377, 54676570146, 54494210388,
  54311159884, 54127418629, 53942986571, 53757863610, 53572049598, 53385544337, 53198347579, 53010459158, 52821878722, 52632605869,
  52442640142, 52251981170, 52060628386, 51868581168, 51675838982, 51482401089, 51288267136, 51093436412, 50897907993, 50701680893,
  50504754063, 50307126389, 50108796851, 49909764198, 49710027111, 49509584199, 49308433997, 49106575143, 48904006018, 48700724928,
  48496730096, 48292019927, 48086592615, 47880445863, 47673577705, 47465985986, 47257668282, 47048622386, 46838845646, 46628335704,
  46417089645, 46205104742, 45992378067, 45778906552, 45564687034, 45349716186, 45133990510, 44917506389, 44700260054, 44482247575,
  44263464871, 44043907642, 43823571592, 43602452031, 43380544061, 43157842563, 42934342183, 42710037315, 42484922088, 42258990343,
  42032235618, 41804651123, 41576229799, 41346964089, 41116846020, 40885867164, 40654018592, 40421290823, 40187673769, 39953156661,
  39717728002, 39481375374, 39244085371, 39005843442, 38766633690, 38526438630, 38285238818, 38043012413, 37799734504, 37555375393,
  37310540634, 37065238149, 36819454559, 36573170879, 36326395052, 36079124196, 35831449007, 35583195184, 35334443013, 35085189483,
  34835431540, 34585166090, 34334389994, 34083100070, 33831293093, 33578959888, 33326103041, 33072719185, 32818804902, 32564356726,
  32309371136, 32053838371, 31797761003, 31541135350, 31283957687, 31026224206, 30767924585, 30509061383, 30249630636, 29989628288,
  29729050230, 29467892289, 29206150221, 28943819709, 28680889439, 28417361884, 28153232507, 27888496688, 27623149727, 27357186843,
  27090690942, 26823730402, 26556123884, 26287881001, 26018981474, 25749419803, 25479205774, 25208318301, 24936751589, 24664594756,
  24391746608, 24118200965, 23843951551, 23568991929, 23293315543, 23016915715, 22739802743, 22461952465, 22183357759, 21904011309,
  21623923669, 21343069160, 21061439992, 20779046871, 20495862862, 20211937157, 19927222897, 19641691827, 19355334941, 19068142961,
  18780106391, 18491236341, 18201501899, 17910892785, 17619398457, 17327008036, 17033732833, 16739538833, 16444414181, 16148346687,
  15851358095, 15553419254, 15254464781, 14954535224, 14653604111, 14351634326, 14048651730, 13744596162, 13439503046, 13133297986,
  12826002184, 12517586848, 12208031155, 11897319196, 11585426697, 11272328181, 10958004749, 10642432769, 10325587741, 10007445939,
  9687975054, 9367171048, 9044978591, 8721365855, 8396299280, 8069743133, 7741659219, 7412007759, 7080745197, 6747826108,
  6413201153, 6076828886, 5738637442, 5398565024, 5056544604, 4712502659, 4366358500, 4018023701, 3667399702, 3314380941,
  2958836324, 2600624887, 2239584526, 1875525657, 1508225758, 1137413169, 762756111, 383834119, 0]

private def c170_m0 : List Nat :=
[0, 283654469, 566704061, 849148714, 1130988365, 1412222951, 1692852411, 1972876682, 2252295703, 2531109412,
  2809317748, 3086920650, 3363918057, 3640309908, 3916096142, 4191276699, 4465851519, 4739820542, 5013183708, 5285940958,
  5558092232, 5829637471, 6100576616, 6370909609, 6640636391, 6909756904, 7178271089, 7446178889, 7713480246, 7980175103,
  8246263403, 8511745088, 8776620102, 9040888388, 9304549890, 9567604552, 9830052318, 10091893132, 10353126939, 10613753683,
  10873773310, 11133185765, 11391990993, 11650188940, 11907779552, 12164762775, 12421138555, 12676906839, 12932067574, 13186620707,
  13440566185, 13693903956, 13946633967, 14198756166, 14450270502, 14701176923, 14951475377, 15201165814, 15450248182, 15698722431,
  15946588510, 16193846369, 16440495957, 16686537225, 16931970124, 17176794604, 17421010615, 17664618109, 17907617037, 18150007350,
  18391789000, 18632961939, 18873526119, 19113481492, 19352828011, 19591565628, 19829694296, 20067213968, 20304124597, 20540426136,
  20776118539, 21011201760, 21245675752, 21479540470, 21712795867, 21945441898, 22177478518, 22408905681, 22639723341, 22869931454,
  23099529975, 23328518859, 23556898061, 23784667536, 24011827240, 24238377129, 24464317159, 24689647286, 24914367465, 25138477653,
  25361977806, 25584867881, 25807147834, 26028817623, 26249877204, 26470326533, 26690165569, 26909394268, 27128012588, 27346020486,
  27563417920, 27780204848, 27996381229, 28211947020, 28426902179, 28641246665, 28854980437, 29068103454, 29280615674, 29492517057,
  29703807562, 29914487149, 30124555777, 30334013406, 30542859997, 30751095509, 30958719904, 31165733141, 31372135182, 31577925988,
  31783105520, 31987673740, 32191630610, 32394976091, 32597710146, 32799832738, 33001343829, 33202243382, 33402531360, 33602207727,
  33801272446, 33999725482, 34197566799, 34394796361, 34591414133, 34787420080, 34982814168, 35177596362, 35371766628, 35565324933,
  35758271243, 35950605525, 36142327746, 36333437873, 36523935874, 36713821718, 36903095372, 37091756806, 37279805988, 37467242888,
  37654067476, 37840279721, 38025879594, 38210867066, 38395242108, 38579004691, 38762154787, 38944692369, 39126617408, 39307929878,
  39488629751, 39668717001, 39848191602, 40027053529, 40205302756, 40382939257, 40559963009, 40736373987, 40912172167, 41087357525,
  41261930038, 41435889684, 41609236439, 41781970282, 41954091191, 42125599145, 42296494123, 42466776104, 42636445067, 42805500993,
  42973943862, 43141773655, 43308990353, 43475593938, 43641584391, 43806961695, 43971725832, 44135876785, 44299414537, 44462339071,
  44624650371, 44786348422, 44947433208, 45107904713, 45267762923, 45427007823, 45585639398, 45743657634, 45901062518, 46057854036,
  46214032175, 46369596921, 46524548262, 46678886185, 46832610677, 46985721727, 47138219323, 47290103452, 47441374103, 47592031265,
  47742074926, 47891505075, 48040321702, 48188524795, 48336114343, 48483090336, 48629452763, 48775201613, 48920336876, 49064858541,
  49208766597, 49352061034, 49494741842, 49636809009, 49778262525, 49919102379, 50059328560, 50198941057, 50337939858, 50476324952,
  50614096327, 50751253971, 50887797872, 51023728017, 51159044393, 51293746987, 51427835785, 51561310773, 51694171936, 51826419258,
  51958052724, 52089072318, 52219478022, 52349269818, 52478447688, 52607011613, 52734961574, 52862297551, 52989019525, 53115127475,
  53240621380, 53365501220, 53489766974, 53613418621, 53736456141, 53858879512, 53980688714, 54101883726, 54222464528, 54342431099,
  54461783419, 54580521468, 54698645226, 54816154674, 54933049794, 55049330566, 55164996972, 55280048995, 55394486618, 55508309823,
  55621518595, 55734112918, 55846092777, 55957458157, 56068209045, 56178345427, 56287867292, 56396774627, 56505067421, 56612745664,
  56719809347, 56826258461, 56932092997, 57037312949, 57141918310, 57245909075, 57349285239, 57452046798, 57554193749, 57655726090,
  57756643819, 57856946937, 57956635444, 58055709341, 58154168631, 58252013317, 58349243403, 58445858895, 58541859798, 58637246120,
  58732017868, 58826175051, 58919717679, 59012645762, 59104959312, 59196658342, 59287742865, 59378212895, 59468068448, 59557309539,
  59645936186, 59733948406, 59821346218, 59908129642, 59994298698, 60079853408, 60164793793, 60249119877, 60332831683, 60415929236,
  60498412561, 60580281684, 60661536631, 60742177431, 60822204111, 60901616701, 60980415230, 61058599729, 61136170229, 61213126761,
  61289469358, 61365198052, 61440312877, 61514813868, 61588701058, 61661974483, 61734634178, 61806680179, 61878112522, 61948931244,
  62019136382, 62088727973, 62157706055, 62226070665, 62293821841, 62360959621, 62427484044, 62493395147, 62558692969, 62623377547,
  62687448920, 62750907126, 62813752203, 62875984188, 62937603119, 62998609033, 63059001967, 63118781957, 63177949038, 63236503246,
  63294444616, 63351773183, 63408488979, 63464592038, 63520082391, 63574960069, 63629225103, 63682877521, 63735917352, 63788344623,
  63840159359, 63891361585, 63941951324, 63991928598, 64041293426, 64090045827, 64138185818, 64185713414, 64232628629, 64278931473,
  64324621956, 64369700084, 64414165862, 64458019293, 64501260377, 64543889111, 64585905489, 64627309503, 64668101142, 64708280392,
  64747847236, 64786801652, 64825143616, 64862873100, 64899990072, 64936494496, 64972386332, 65007665535, 65042332056, 65076385841,
  65109826831, 65142654962, 65174870163, 65206472359, 65237461468, 65267837401, 65297600063, 65326749351, 65355285155, 65383207357,
  65410515828, 65437210432, 65463291042, 65488757539, 65513609816, 65537847778, 65561471339, 65584480420, 65606874952, 65628654874,
  65649820131, 65670370679, 65690306479, 65709627500, 65728333719, 65746425120, 65763901694, 65780763439, 65797010360, 65812642468,
  65827659779, 65842062318, 65855850115, 65869023205, 65881581630, 65893525437, 65904854678, 65915569414, 65925669708, 65935155631,
  65944027256, 65952284662, 65959927934, 65966957159, 65973372430, 65979173844, 65984361502, 65988935508, 65992895970, 65996243001,
  65998976717, 66001097236, 66002604681, 66003499178, 66003780857, 66003449848, 66002506286, 66000950307, 65998782054, 65996001668,
  65992609293, 65988605075, 65983989162, 65978761704, 65972922853, 65966472762, 65959411585, 65951739478, 65943456598, 65934563104,
  65925059154, 65914944907, 65904220524, 65892886166, 65880941993, 65868388167, 65855224849, 65841452200, 65827070381, 65812079552,
  65796479873, 65780271504, 65763454604, 65746029330, 65727995839, 65709354286, 65690104826, 65670247611, 65649782792, 65628710519,
  65607030938, 65584744195, 65561850436, 65538349811, 65514242466, 65489528544, 65464208185, 65438281525, 65411748698, 65384609833,
  65356865056, 65328514490, 65299558256, 65269996469, 65239829239, 65209056672, 65177678868, 65145695922, 65113107925, 65079914961,
  65046117109, 65011714442, 64976707027, 64941094925, 64904878190, 64868056869, 64830631004, 64792600630, 64753965777, 64714726465,
  64674882708, 64634434510, 64593381869, 64551724773, 64509463202, 64466597127, 64423126509, 64379051299, 64334371440, 64289086865,
  64243197495, 64196703241, 64149604005, 64101899676, 64053590132, 64004675239, 63955154850, 63905028806, 63854296935, 63802959050,
  63751014953, 63698464431, 63645307254, 63591543180, 63537171949, 63482193286, 63426606899, 63370412480, 63313609701, 63256198218,
  63198177666, 63139547662, 63080307801, 63020457659, 62959996790, 62898924724, 62837240968, 62774945004, 62712036289, 62648514253,
  62584378297, 62519627795, 62454262089, 62388280490, 62321682275, 62254466685, 62186632926, 62118180162, 62049107517, 61979414071,
  61909098856, 61838160854, 61766598993, 61694412143, 61621599110, 61548158632, 61474089371, 61399389903, 61324058711, 61248094169,
  61171494518, 61094261213, 61016395689, 60937899726, 60858775254, 60779023635, 60698646213, 60617644288, 60536019167, 60453772138,
  60370904471, 60287417417, 60203312182, 60118589980, 60033252006, 59947299436, 59860733428, 59773555095, 59685765503, 59597365754,
  59508356986, 59418740209, 59328516385, 59237686570, 59146251771, 59054213006, 58961571414, 58868327916, 58774483386, 58680038708,
  58584994804, 58489352520, 58393112681, 58296276093, 58198843543, 58100815799, 58002193639, 57902977821, 57803169054, 57702768027,
  57601775439, 57500191970, 57398018343, 57295255197, 57191903056, 57087962488, 56983434040, 56878318790, 56772616783, 56666328538,
  56559454552, 56451995301, 56343951241, 56235322805, 56126110407, 56016314438, 55905935232, 55794973139, 55683428484, 55571301572,
  55458592685, 55345302083, 55231429967, 55116976552, 55001942029, 54886326568, 54770130313, 54653353348, 54535995772, 54418057659,
  54299539059, 54180439997, 54060760475, 53940500468, 53819659926, 53698238734, 53576236792, 53453653972, 53330490122, 53206745062,
  53082418584, 52957510971, 52832022905, 52705953998, 52579303920, 52452072224, 52324258433, 52195862131, 52066882780, 51937319812,
  51807173184, 51676442261, 51545126373, 51413224818, 51280736860, 51147661729, 51013998620, 50879746793, 50744905370, 50609473438,
  50473450044, 50336834304, 50199625187, 50061821623, 49923422612, 49784427000, 49644833929, 49504642271, 49363850739, 49222457999,
  49080462672, 48937863329, 48794658617, 48650847007, 48506426919, 48361396722, 48215754728, 48069499326, 47922628716, 47775141037,
  47627034367, 47478306924, 47328956765, 47178981574, 47028379285, 46877147690, 46725284376, 46572787095, 46419653258, 46265880501,
  46111466035, 45956407212, 45800701230, 45644345181, 45487336080, 45329670818, 45171346152, 45012358748, 44852705153, 44692381788,
  44531384957, 44369710795, 44207355435, 44044314707, 43880584278, 43716159644, 43551036115, 43385208805, 43218672621, 43051422244,
  42883452118, 42714756429, 42545329153, 42375163877, 42204253862, 42032592014, 41860170845, 41686982437, 41513018395, 41338269794,
  41162727136, 40986380206, 40809218016, 40631228685, 40452399281, 40272715630, 40092162030, 39910720901, 39728372248, 39545092010,
  39361423971, 39177366391, 38992979109, 38808289371, 38623202756, 38437717461, 38251827397, 38065534989, 37878838378, 37691735684,
  37504225006, 37316300037, 37127963228, 36939212618, 36750046226, 36560462050, 36370453544, 36180014079, 35989150697, 35797870525,
  35606152952, 35413991119, 35221401573, 35028377423, 34834921208, 34641054617, 34446741875, 34251975838, 34056758998, 33861098782,
  33664982985, 33468409177, 33271374890, 33073877646, 32875914925, 32677489282, 32478598167, 32279233827, 32079393606, 31879080092,
  31678290597, 31477033040, 31275294040, 31073054609, 30870322687, 30667095389, 30463463409, 30259252443, 30054542774, 29849331387,
  29643615227, 29437391195, 29230656150, 29023406907, 28815640237, 28607346961, 28398529664, 28189184974, 27979309470, 27768899682,
  27557952086, 27346456916, 27134416742, 26921827878, 26708686595, 26494989080, 26280725008, 26065896934, 25850500889, 25634532814,
  25417988596, 25200864055, 24983154943, 24764856940, 24545958727, 24326462772, 24106364532, 23885659383, 23664342620, 23442409456,
  23219942792, 22997011001, 22773432739, 22549217612, 22324345335, 22098810403, 21872622596, 21645760820, 21418219274, 21190087070,
  20961263007, 20731740898, 20501514460, 20270577248, 20038922699, 19806544128, 19573451824, 19339621617, 19105046377, 18869718779,
  18633649368, 18396812456, 18159200243, 17920823428, 17681655063, 17441744330, 17201044360, 16959526886, 16717182892, 16474003088,
  16229977965, 15985118621, 15739394132, 15492794203, 15245308279, 14996925466, 14747657060, 14497469031, 14246349507, 13994286282,
  13741301081, 13487364736, 13232411844, 12976482934, 12719551513, 12461580444, 12202595564, 11942536689, 11681439218, 11419228729,
  11155926396, 10891503398, 10625938882, 10359216906, 10091313162, 9822202136, 9551864894, 9280277760, 9007416191, 8733256416,
  8457766076, 8180941080, 7902726042, 7623089071, 7341996543, 7059412652, 6775299126, 6489616099, 6202319924, 5913365073,
  5622702095, 5330289417, 5036055035, 4739936993, 4441868083, 4141774579, 3839575555, 3535182310, 3228495957, 2919410546,
  2607794504, 2293506269, 1976382972, 1656234003, 1332835410, 1005913383, 675132562, 340065319, 0]

private def c170_out : List Nat :=
[0, 280146727, 559693230, 838639482, 1116985456, 1394731124, 1671876460, 1948421436, 2224366025, 2499710201,
  2774453937, 3048597206, 3322139981, 3595082236, 3867423945, 4139165081, 4410305618, 4680845530, 4950784791, 5220123375,
  5488861257, 5756998411, 6024534811, 6291470431, 6557805247, 6823539233, 7088672363, 7353204613, 7617135958, 7880466373,
  8143195833, 8405324314, 8666851791, 8927778240, 9188103636, 9447827956, 9706951175, 9965473269, 10223394215, 10480713989,
  10737432567, 10993549925, 11249066041, 11503980891, 11758294452, 12012006701, 12265117615, 12517627171, 12769535346, 13020842118,
  13271547464, 13521651362, 13771153790, 14020054726, 14268354148, 14516052033, 14763148360, 15009643108, 15255536254, 15500827778,
  15745517657, 15989605871, 16233092399, 16475977219, 16718260310, 16959941652, 17201021224, 17441499005, 17681374974, 17920649111,
  18159321396, 18397391808, 18634860328, 18871726935, 19107991608, 19343654328, 19578715075, 19813173829, 20047030571, 20280285280,
  20512937937, 20744988522, 20976437016, 21207283399, 21437527652, 21667169755, 21896209689, 22124647434, 22352482971, 22579716280,
  22806347342, 23032376138, 23257802649, 23482626855, 23706848737, 23930468275, 24153485451, 24375900245, 24597712637, 24818922609,
  25039530141, 25259535214, 25478937809, 25697737907, 25915935488, 26133530533, 26350523023, 26566912939, 26782700262, 26997884973,
  27212467052, 27426446481, 27639823240, 27852597311, 28064768675, 28276337312, 28487303204, 28697666332, 28907426678, 29116584222,
  29325138946, 29533090831, 29740439859, 29947186011, 30153329269, 30358869614, 30563807028, 30768141493, 30971872991, 31175001504,
  31377527013, 31579449501, 31780768951, 31981485344, 32181598663, 32381108891, 32580016010, 32778320004, 32976020855, 33173118546,
  33369613060, 33565504381, 33760792492, 33955477377, 34149559020, 34343037404, 34535912514, 34728184334, 34919852848, 35110918041,
  35301379898, 35491238403, 35680493542, 35869145300, 36057193662, 36244638614, 36431480142, 36617718232, 36803352870, 36988384043,
  37172811737, 37356635939, 37539856636, 37722473816, 37904487465, 38085897572, 38266704125, 38446907111, 38626506519, 38805502338,
  38983894556, 39161683163, 39338868147, 39515449499, 39691427208, 39866801264, 40041571657, 40215738378, 40389301417, 40562260765,
  40734616414, 40906368354, 41077516578, 41248061077, 41418001844, 41587338871, 41756072150, 41924201674, 42091727436, 42258649430,
  42424967649, 42590682087, 42755792737, 42920299594, 43084202653, 43247501907, 43410197352, 43572288983, 43733776795, 43894660783,
  44054940943, 44214617271, 44373689763, 44532158414, 44690023222, 44847284182, 45003941292, 45159994548, 45315443947, 45470289486,
  45624531163, 45778168975, 45931202919, 46083632993, 46235459194, 46386681521, 46537299971, 46687314541, 46836725230, 46985532036,
  47133734957, 47281333991, 47428329135, 47574720388, 47720507748, 47865691213, 48010270780, 48154246448, 48297618214, 48440386075,
  48582550030, 48724110075, 48865066208, 49005418425, 49145166724, 49284311101, 49422851552, 49560788073, 49698120660, 49834849309,
  49970974015, 50106494772, 50241411574, 50375724416, 50509433291, 50642538191, 50775039109, 50906936037, 51038228966, 51168917886,
  51299002788, 51428483660, 51557360490, 51685633266, 51813301975, 51940366603, 52066827135, 52192683557, 52317935854, 52442584009,
  52566628007, 52690067831, 52812903465, 52935134892, 53056762095, 53177785058, 53298203763, 53418018193, 53537228331, 53655834159,
  53773835661, 53891232820, 54008025620, 54124214043, 54239798074, 54354777697, 54469152896, 54582923655, 54696089960, 54808651796,
  54920609149, 55031962005, 55142710350, 55252854172, 55362393458, 55471328197, 55579658378, 55687383989, 55794505021, 55901021464,
  56006933310, 56112240550, 56216943177, 56321041184, 56424534564, 56527423313, 56629707425, 56731386897, 56832461725, 56932931907,
  57032797441, 57132058326, 57230714562, 57328766149, 57426213089, 57523055383, 57619293035, 57714926049, 57809954429, 57904378180,
  57998197308, 58091411821, 58184021726, 58276027032, 58367427748, 58458223884, 58548415451, 58638002460, 58726984925, 58815362858,
  58903136274, 58990305187, 59076869613, 59162829568, 59248185069, 59332936134, 59417082782, 59500625031, 59583562902, 59665896415,
  59747625591, 59828750452, 59909271020, 59989187318, 60068499371, 60147207202, 60225310836, 60302810299, 60379705617, 60455996816,
  60531683924, 60606766968, 60681245976, 60755120977, 60828391999, 60901059072, 60973122225, 61044581488, 61115436892, 61185688466,
  61255336242, 61324380250, 61392820521, 61460657087, 61527889978, 61594519226, 61660544862, 61725966917, 61790785422, 61855000408,
  61918611905, 61981619945, 62044024557, 62105825772, 62167023619, 62227618128, 62287609328, 62346997246, 62405781911, 62463963350,
  62521541589, 62578516654, 62634888570, 62690657361, 62745823051, 62800385661, 62854345213, 62907701728, 62960455224, 63012605719,
  63064153230, 63115097772, 63165439358, 63215178001, 63264313711, 63312846497, 63360776366, 63408103324, 63454827373, 63500948515,
  63546466749, 63591382072, 63635694478, 63679403960, 63722510507, 63765014106, 63806914740, 63848212391, 63888907038, 63928998655,
  63968487213, 64007372681, 64045655023, 64083334201, 64120410171, 64156882886, 64192752294, 64228018339, 64262680961, 64296740094,
  64330195668, 64363047606, 64395295827, 64426940243, 64457980760, 64488417278, 64518249690, 64547477880, 64576101726, 64604121098,
  64631535855, 64658345849, 64684550939, 64710150994, 64735145894, 64759535532, 64783319807, 64806498629, 64829071914, 64851039587,
  64872401580, 64893157834, 64913308297, 64932852924, 64951791677, 64970124526, 64987851447, 65004972423, 65021487444, 65037396506,
  65052699610, 65067396766, 65081487988, 65094973295, 65107852714, 65120126276, 65131794018, 65142855983, 65153312220, 65163162782,
  65172407726, 65181047116, 65189081018, 65196509504, 65203332650, 65209550536, 65215163245, 65220170865, 65224573487, 65228371206,
  65231564121, 65234152333, 65236135946, 65237515070, 65238289815, 65238460295, 65238026627, 65236988929, 65235347325, 65233101939,
  65230252896, 65226800324, 65222744353, 65218085114, 65212822741, 65206957368, 65200489131, 65193418167, 65185744614, 65177468611,
  65168590298, 65159109816, 65149027307, 65138342911, 65127056771, 65115169029, 65102679826, 65089589305, 65075897607, 65061604873,
  65046711243, 65031216858, 65015121857, 64998426378, 64981130558, 64963234532, 64944738436, 64925642402, 64905946561, 64885651043,
  64864755975, 64843261483, 64821167692, 64798474733, 64775182731, 64751291810, 64726802090, 64701713687, 64676026714, 64649741280,
  64622857491, 64595375450, 64567295258, 64538617009, 64509340793, 64479466696, 64448994798, 64417925174, 64386257894, 64353993022,
  64321130616, 64287670729, 64253613407, 64218958691, 64183706614, 64147857205, 64111410483, 64074366464, 64036725156, 63998486560,
  63959650668, 63920217465, 63880186927, 63839559023, 63798333712, 63756510944, 63714090660, 63671072791, 63627457259, 63583243976,
  63538432843, 63493023750, 63447016578, 63400411197, 63353207463, 63305405222, 63257004307, 63208004538, 63158405723, 63108207655,
  63057410114, 63006012867, 62954015664, 62901418242, 62848220321, 62794421605, 62740021783, 62685020524, 62629417482, 62573212291,
  62516404567, 62458993905, 62400979881, 62342362051, 62283139947, 62223313079, 62162880935, 62101842976, 62040198639, 61977947333,
  61915088440, 61851621312, 61787545272, 61722859610, 61657563584, 61591656415, 61525137287, 61458005346, 61390259695, 61321899394,
  61252923454, 61183330838, 61113120454, 61042291152, 60970841719, 60898770872, 60826077253, 60752759419, 60678815833, 60604244848,
  60529044686, 60453216766, 60376762491, 60299683605, 60221982003, 60143659013, 60064715946, 59985154068, 59904974653, 59824178955,
  59742768211, 59660743639, 59578106412, 59494857712, 59410998702, 59326530526, 59241454309, 59155771133, 59069482032, 58982588078,
  58895090376, 58806989905, 58718287598, 58628984479, 58539081525, 58448579723, 58357480182, 58265783794, 58173491403, 58080603863,
  57987122067, 57893046831, 57798378951, 57703119205, 57607268351, 57510827128, 57413796286, 57316176555, 57217968615, 57119173128,
  57019790765, 56919822178, 56819268063, 56718129032, 56616405582, 56514098254, 56411207568, 56307734575, 56203679295, 56099042219,
  55993823819, 55888024545, 55781644826, 55674685071, 55567145667, 55459026980, 55350329319, 55241053009, 55131198350, 55020765622,
  54909755083, 54798166968, 54686001454, 54573258731, 54459938967, 54346042306, 54231568871, 54116518721, 54000891931, 53884688552,
  53767908611, 53650552111, 53532619029, 53414109318, 53295022907, 53175359656, 53055119443, 52934302119, 52812907509, 52690935411,
  52568385596, 52445258324, 52321554255, 52197272980, 52072414148, 51946977291, 51820961911, 51694367570, 51567193710, 51439439741,
  51311105601, 51182190633, 51052694147, 50922615421, 50791953699, 50660708191, 50528878072, 50396462582, 50263460824, 50129871864,
  49995694730, 49860928519, 49725572181, 49589624627, 49453084837, 49315951639, 49178224156, 49039901242, 48900981590, 48761463849,
  48621346620, 48480628458, 48339307989, 48197383668, 48054853898, 47911717028, 47767971353, 47623615245, 47478646885, 47333064396,
  47186865839, 47040049414, 46892613161, 46744554747, 46595872089, 46446562963, 46296624938, 46146055750, 45994852794, 45843013689,
  45690535630, 45537415953, 45383651839, 45229240365, 45074178530, 44918463208, 44762091142, 44605058982, 44447363258, 44289000377,
  44129966627, 43970258127, 43809870996, 43648801048, 43487043937, 43324595142, 43161449959, 42997603486, 42833050617, 42667786018,
  42501804118, 42335099089, 42167664892, 41999495101, 41830582962, 41660921367, 41490502814, 41319319371, 41147362630, 40974623651,
  40801092924, 40626760219, 40451614535, 40275643978, 40098835602, 39921175220, 39742647117, 39563233699, 39382914959, 39201666823,
  39020030886, 38838005408, 38655650228, 38472992592, 38289938078, 38106484884, 37922626922, 37738366616, 37553702107, 37368631514,
  37183152938, 36997260070, 36810955362, 36624236854, 36437102563, 36249550488, 36061574084, 35873166721, 35684335441, 35495087371,
  35305401900, 35115272169, 34924714725, 34733722677, 34542298563, 34350464074, 34158183434, 33965449499, 33772264761, 33578636647,
  33384552952, 33190011246, 32995009061, 32799543919, 32603613300, 32407219758, 32210360745, 32013028507, 31815220388, 31616938976,
  31418181582, 31218956127, 31019249228, 30819041899, 30618342078, 30417146882, 30215547003, 30013368138, 29810690571, 29607511286,
  29403827228, 29199635298, 28994932355, 28789715214, 28583980646, 28377719472, 28170934277, 27963621689, 27755778287, 27547400600,
  27338485106, 27129022038, 26919013965, 26708457203, 26497348021, 26285682608, 26073450637, 25860654664, 25647290721, 25433354747,
  25218842630, 25003750191, 24788073181, 24571807280, 24354941169, 24137477316, 23919411178, 23700738131, 23481453470, 23261552408,
  23041117846, 22820218157, 22598671996, 22376488971, 22153648796, 21930145965, 21705990259, 21481160584, 21255651140, 21029551037,
  20802759076, 20575269069, 20347074733, 20118169623, 19888547176, 19658200706, 19427140504, 19195342399, 18962799260, 18729503763,
  18495466454, 18260661644, 18025081533, 17788736820, 17551600556, 17313721925, 17075054057, 16835568685, 16595256792, 16354109089,
  16112116068, 15869288826, 15625596439, 15381028612, 15135574790, 14889224078, 14641987773, 14393831846, 14144744424, 13894713301,
  13643760202, 13391855958, 13138935168, 12885038360, 12630139041, 12374200074, 12117247296, 11859220522, 11600155152, 11339976765,
  11078706533, 10816315637, 10552783222, 10288093347, 10022221704, 9755142780, 9486837639, 9217282606, 8946453139, 8674325466,
  8400867227, 8126074333, 7849891396, 7572286527, 7293226100, 7012674311, 6730592886, 6446941961, 6161677888, 5874755139,
  5586124263, 5295743687, 5003541407, 4709455467, 4413418659, 4115357257, 3815190335, 3512829192, 3208174941, 2901121631,
  2591537691, 2279281558, 1964190362, 1646073495, 1324707003, 999817078, 671068359, 338033218, 0]

private def c171_out : List Nat :=
[0, 278001750, 555407180, 832216274, 1108429015, 1384045387, 1659065374, 1933488959, 2207316126, 2480546858,
  2753181140, 3025218955, 3296660287, 3567505120, 3837753438, 4107405226, 4376460467, 4644919146, 4912781246, 5180046753,
  5446715650, 5712787923, 5978263555, 6243142532, 6507424838, 6771110457, 7034199375, 7296691577, 7558587047, 7819885770,
  8080587732, 8340692918, 8600201313, 8859112902, 9117427671, 9375145605, 9632266689, 9888790910, 10144718253, 10400048703,
  10654782247, 10908918870, 11162458558, 11415401298, 11667747075, 11919495876, 12170647687, 12421202494, 12671160283, 12920521041,
  13169284754, 13417451410, 13665020994, 13911993494, 14158368896, 14404147187, 14649328353, 14893912382, 15137899261, 15381288977,
  15624081517, 15866276868, 16107875017, 16348875952, 16589279660, 16829086128, 17068295344, 17306907295, 17544921969, 17782339353,
  18019159434, 18255382201, 18491007641, 18726035741, 18960466489, 19194299873, 19427535880, 19660174498, 19892215715, 20123659518,
  20354505895, 20584754834, 20814406322, 21043460347, 21271916896, 21499775957, 21727037517, 21953701564, 22179768086, 22405237069,
  22630108501, 22854382370, 23078058663, 23301137367, 23523618469, 23745501957, 23966787818, 24187476039, 24407566607, 24627059509,
  24845954732, 25064252263, 25281952090, 25499054199, 25715558577, 25931465212, 26146774090, 26361485198, 26575598523, 26789114052,
  27002031772, 27214351670, 27426073733, 27637197947, 27847724300, 28057652778, 28266983369, 28475716059, 28683850835, 28891387685,
  29098326595, 29304667553, 29510410545, 29715555559, 29920102582, 30124051601, 30327402603, 30530155576, 30732310507, 30933867383,
  31134826192, 31335186922, 31534949560, 31734114094, 31932680512, 32130648802, 32328018952, 32524790950, 32720964784, 32916540442,
  33111517913, 33305897185, 33499678247, 33692861088, 33885445697, 34077432062, 34268820173, 34459610019, 34649801589, 34839394873,
  35028389861, 35216786543, 35404584908, 35591784947, 35778386650, 35964390007, 36149795009, 36334601647, 36518809911, 36702419793,
  36885431284, 37067844376, 37249659060, 37430875328, 37611493172, 37791512584, 37970933556, 38149756082, 38327980153, 38505605763,
  38682632905, 38859061572, 39034891758, 39210123456, 39384756660, 39558791365, 39732227564, 39905065253, 40077304425, 40248945076,
  40419987201, 40590430795, 40760275853, 40929522371, 41098170345, 41266219771, 41433670645, 41600522963, 41766776722, 41932431919,
  42097488550, 42261946613, 42425806105, 42589067023, 42751729365, 42913793129, 43075258312, 43236124913, 43396392929, 43556062359,
  43715133202, 43873605456, 44031479119, 44188754191, 44345430670, 44501508555, 44656987846, 44811868541, 44966150640, 45119834142,
  45272919046, 45425405352, 45577293059, 45728582167, 45879272675, 46029364582, 46178857888, 46327752593, 46476048696, 46623746196,
  46770845092, 46917345384, 47063247071, 47208550151, 47353254624, 47497360488, 47640867742, 47783776385, 47926086414, 48067797828,
  48208910624, 48349424799, 48489340351, 48628657277, 48767375574, 48905495237, 49043016263, 49179938646, 49316262382, 49451987466,
  49587113891, 49721641651, 49855570739, 49988901147, 50121632867, 50253765890, 50385300206, 50516235805, 50646572675, 50776310804,
  50905450180, 51033990789, 51161932617, 51289275650, 51416019872, 51542165268, 51667711822, 51792659519, 51917008341, 52040758273,
  52163909297, 52286461396, 52408414554, 52529768753, 52650523976, 52770680206, 52890237426, 53009195619, 53127554768, 53245314857,
  53362475869, 53479037787, 53595000596, 53710364280, 53825128823, 53939294210, 54052860427, 54165827459, 54278195292, 54389963913,
  54501133309, 54611703467, 54721674376, 54831046024, 54939818400, 55047991493, 55155565294, 55262539794, 55368914984, 55474690856,
  55579867403, 55684444618, 55788422495, 55891801029, 55994580216, 56096760051, 56198340532, 56299321656, 56399703421, 56499485826,
  56598668871, 56697252557, 56795236885, 56892621857, 56989407476, 57085593745, 57181180669, 57276168253, 57370556502, 57464345423,
  57557535024, 57650125313, 57742116298, 57833507989, 57924300397, 58014493532, 58104087407, 58193082034, 58281477426, 58369273597,
  58456470562, 58543068336, 58629066935, 58714466376, 58799266676, 58883467854, 58967069928, 59050072917, 59132476841, 59214281720,
  59295487576, 59376094429, 59456102303, 59535511220, 59614321203, 59692532275, 59770144462, 59847157787, 59923572276, 59999387955,
  60074604849, 60149222985, 60223242389, 60296663089, 60369485111, 60441708483, 60513333233, 60584359389, 60654786978, 60724616029,
  60793846570, 60862478629, 60930512234, 60997947414, 61064784196, 61131022608, 61196662679, 61261704435, 61326147905, 61389993115,
  61453240092, 61515888862, 61577939451, 61639391885, 61700246189, 61760502387, 61820160503, 61879220559, 61937682579, 61995546583,
  62052812592, 62109480626, 62165550704, 62221022843, 62275897060, 62330173370, 62383851787, 62436932324, 62489414993, 62541299803,
  62592586763, 62643275880, 62693367159, 62742860603, 62791756214, 62840053991, 62887753932, 62934856031, 62981360282, 63027266676,
  63072575201, 63117285843, 63161398585, 63204913407, 63247830286, 63290149197, 63331870111, 63372992996, 63413517816, 63453444532,
  63492773102, 63531503478, 63569635610, 63607169443, 63644104917, 63680441968, 63716180527, 63751320520, 63785861867, 63819804484,
  63853148279, 63885893156, 63918039011, 63949585733, 63980533205, 64010881301, 64040629888, 64069778824, 64098327956, 64126277142,
  64153626247, 64180375147, 64206523727, 64232071884, 64257019524, 64281366560, 64305112912, 64328258510, 64350803289, 64372747193,
  64394090173, 64414832187, 64434973200, 64454513183, 64473452115, 64491789980, 64509526770, 64526662481, 64543197117, 64559130686,
  64574463204, 64589194690, 64603325170, 64616854675, 64629783242, 64642110913, 64653837736, 64664963762, 64675489048, 64685413655,
  64694737648, 64703461097, 64711584075, 64719106660, 64726028932, 64732350977, 64738072882, 64743194740, 64747716645, 64751638695,
  64754960992, 64757683640, 64759806746, 64761330420, 64762254774, 64762579921, 64762305982, 64761433075, 64759961320, 64757890841,
  64755221762, 64751954208, 64748088308, 64743624191, 64738561987, 64732901827, 64726643843, 64719788168, 64712334936, 64704284282,
  64695636341, 64686391247, 64676549136, 64666110143, 64655074403, 64643442051, 64631213222, 64618388050, 64604966668, 64590949209,
  64576335805, 64561126586, 64545321683, 64528921223, 64511925334, 64494334141, 64476147767, 64457366334, 64437989962, 64418018768,
  64397452870, 64376292390, 64354537446, 64332188153, 64309244623, 64285706965, 64261575283, 64236849678, 64211530247, 64185617086,
  64159110286, 64132009934, 64104316112, 64076028896, 64047148359, 64017674567, 63987607581, 63956947458, 63925694248, 63893847994,
  63861408735, 63828376504, 63794751325, 63760533218, 63725722195, 63690318264, 63654321424, 63617731668, 63580548980, 63542773337,
  63504404707, 63465443051, 63425888319, 63385740454, 63344999389, 63303665048, 63261737345, 63219216183, 63176101457, 63132393049,
  63088090833, 63043194671, 62997704412, 62951619894, 62904940944, 62857667375, 62809798987, 62761335567, 62712276889, 62662622712,
  62612372780, 62561526824, 62510084558, 62458045680, 62405409872, 62352176799, 62298346108, 62243917428, 62188890369, 62133264522,
  62077039458, 62020214727, 61962789858, 61904764356, 61846137704, 61786909361, 61727078759, 61666645304, 61605608375, 61543967321,
  61481721462, 61418870087, 61355412451, 61291347773, 61226675237, 61161393988, 61095503128, 61029001717, 60961888767, 60894163242,
  60825824051, 60756870047, 60687300019, 60617112687, 60546306698, 60474880615, 60402832906, 60330161932, 60256865923, 60182946277,
  60108404374, 60033241574, 59957459580, 59881060244, 59804044855, 59726414685, 59648170962, 59569314921, 59489847779, 59409770735,
  59329084970, 59247791620, 59165891831, 59083386729, 59000277422, 58916565001, 58832250511, 58747334953, 58661819362, 58575704811,
  58488992244, 58401682560, 58313776750, 58225275759, 58136180540, 58046492168, 57956211504, 57865339360, 57773876558, 57681823960,
  57589182351, 57495952497, 57402135146, 57307731025, 57212740844, 57117165323, 57021005163, 56924261015, 56826933512, 56729023297,
  56630530994, 56531457270, 56431802710, 56331567784, 56230753006, 56129358870, 56027386398, 55924835586, 55821706899, 55718000783,
  55613717663, 55508857942, 55403422005, 55297410214, 55190822911, 55083660382, 54975922926, 54867610821, 54758724324, 54649263669,
  54539229069, 54428620678, 54317438664, 54205683173, 54093354329, 53980452231, 53866976919, 53752928446, 53638306843, 53523112116,
  53407344247, 53291003195, 53174088893, 53056601249, 52938540107, 52819905324, 52700696733, 52580914141, 52460557328, 52339626046,
  52218120536, 52096041435, 51973388318, 51850160816, 51726358446, 51601980694, 51477027108, 51351497113, 51225390105, 51098706004,
  50971444139, 50843603806, 50715184270, 50586184761, 50456604476, 50326442577, 50195698291, 50064370709, 49932458885, 49799961836,
  49666878647, 49533208256, 49398949564, 49264101540, 49128663001, 48992633059, 48856010557, 48718794180, 48580982567, 48442574312,
  48303567960, 48163962130, 48023755269, 47882945772, 47741531981, 47599512186, 47456884752, 47313647854, 47169799609, 47025338074,
  46880261443, 46734567751, 46588254662, 46441320091, 46293761809, 46145577384, 45996764548, 45847320696, 45697243445, 45546529990,
  45395177666, 45243183655, 45090545035, 44937258806, 44783321845, 44628730897, 44473482616, 44317573536, 44161000069, 44003758509,
  43845844981, 43687255610, 43527986219, 43368032470, 43207389853, 43046053674, 42884019045, 42721280872, 42557833835, 42393672380,
  42228790695, 42063182761, 41896842171, 41729762194, 41561935745, 41393355350, 41224013106, 41053900635, 40883009032, 40711328824,
  40538849823, 40365561074, 40191450733, 40016505911, 39840712484, 39664054809, 39486515375, 39308074271, 39128707542, 38948954744,
  38768814145, 38588284005, 38407424163, 38226261864, 38044702688, 37862744832, 37680382207, 37497617239, 37314448068, 37130872813,
  36946889575, 36762492045, 36577682675, 36392459505, 36206820552, 36020763815, 35834282749, 35647370723, 35460034781, 35272282049,
  35084091915, 34895457521, 34706395415, 34516898704, 34326969928, 34136630777, 33945845475, 33754606878, 33562917477, 33370784701,
  33178196344, 32985149976, 32791643128, 32597673323, 32403238042, 32208339838, 32012976163, 31817139263, 31620826482, 31424040408,
  31226778352, 31029048235, 30830836674, 30632124683, 30432920200, 30233220342, 30033115801, 29832432274, 29631250044, 29429566097,
  29227377376, 29024680784, 28821473179, 28617751376, 28413512146, 28208746310, 28003456452, 27797639201, 27591291137, 27384408788,
  27176988631, 26969020901, 26760508166, 26551446741, 26341832897, 26131662822, 25920926189, 25709625554, 25497756948, 25285316312,
  25072299533, 24858702431, 24644520759, 24429750196, 24214379422, 23998410906, 23781840105, 23564662395, 23346873071, 23128467347,
  22909528123, 22690123772, 22470072949, 22249385261, 22028040424, 21806032931, 21583372563, 21360038226, 21136024120, 20911419355,
  20686122732, 20460128063, 20233429065, 20006019293, 19777892184, 19549041052, 19319476188, 19089173420, 18858125619, 18626325460,
  18393783489, 18160474016, 17926389243, 17691539867, 17455898941, 17219515648, 16982343117, 16744353083, 16505536528, 16265884163,
  16025386480, 15784054576, 15541857526, 15298785036, 15054826552, 14809971178, 14564230211, 14317569621, 14069977536, 13821441751,
  13571983990, 13321575084, 13070149632, 12817748162, 12564344180, 12309900551, 12054443110, 11797911674, 11540341642, 11281658592,
  11021883698, 10760988139, 10498951062, 10235756525, 9971380220, 9705796634, 9438986831, 9170927136, 8901593006, 8630960671,
  8358997770, 8085700214, 7811012615, 7534903083, 7257337994, 6978281542, 6697695455, 6415539868, 6131771133, 5846343722,
  5559208183, 5270322944, 4979616002, 4687025399, 4392483929, 4095917864, 3797246280, 3496380474, 3193221561, 2887663589,
  2579574987, 2268814192, 1955218334, 1638596805, 1318725651, 995331064, 668077683, 336537880, 0]

private def c172_out : List Nat :=
[0, 277190643, 553787049, 829789199, 1105197075, 1380010658, 1654229930, 1927854872, 2200885466, 2473321694,
  2745163538, 3016410980, 3287064003, 3557122588, 3826586717, 4095456373, 4363731538, 4631412194, 4898498324, 5164989911,
  5430886937, 5696189385, 5960897238, 6225010479, 6488529091, 6751453056, 7013782358, 7275516981, 7536656907, 7797202120,
  8057152604, 8316508342, 8575269317, 8833435514, 9091006916, 9347983507, 9604365271, 9860152192, 10115344254, 10369941442,
  10623943740, 10877351132, 11130163603, 11382381137, 11634003719, 11885031334, 12135463966, 12385301601, 12634544223, 12883191817,
  13131244369, 13378701863, 13625564285, 13871831621, 14117503855, 14362580973, 14607062961, 14850949805, 15094241489, 15336938000,
  15579039324, 15820545446, 16061456353, 16301772030, 16541492463, 16780617639, 17019147543, 17257082162, 17494421482, 17731165489,
  17967314169, 18202867509, 18437825495, 18672188114, 18905955351, 19139127194, 19371703628, 19603684640, 19835070217, 20065860345,
  20296055010, 20525654198, 20754657896, 20983066091, 21210878769, 21438095916, 21664717518, 21890743561, 22116174032, 22341008917,
  22565248203, 22788891875, 23011939920, 23234392324, 23456249073, 23677510153, 23898175550, 24118245250, 24337719239, 24556597503,
  24774880028, 24992566801, 25209657807, 25426153032, 25642052462, 25857356083, 26072063881, 26286175842, 26499691952, 26712612196,
  26924936561, 27136665033, 27347797597, 27558334240, 27768274948, 27977619707, 28186368502, 28394521320, 28602078147, 28809038970,
  29015403774, 29221172546, 29426345272, 29630921938, 29834902531, 30038287037, 30241075442, 30443267734, 30644863899, 30845863923,
  31046267794, 31246075498, 31445287023, 31643902355, 31841921482, 32039344391, 32236171069, 32432401504, 32628035684, 32823073596,
  33017515228, 33211360568, 33404609604, 33597262324, 33789318716, 33980778769, 34171642472, 34361909813, 34551580782, 34740655367,
  34929133557, 35117015342, 35304300711, 35490989654, 35677082161, 35862578222, 36047477827, 36231780966, 36415487630, 36598597809,
  36781111494, 36963028677, 37144349348, 37325073499, 37505201121, 37684732206, 37863666747, 38042004735, 38219746162, 38396891021,
  38573439305, 38749391007, 38924746120, 39099504637, 39273666551, 39447231856, 39620200546, 39792572615, 39964348058, 40135526868,
  40306109041, 40476094571, 40645483453, 40814275683, 40982471255, 41150070166, 41317072410, 41483477984, 41649286884, 41814499106,
  41979114647, 42143133503, 42306555671, 42469381148, 42631609931, 42793242017, 42954277403, 43114716086, 43274558065, 43433803337,
  43592451899, 43750503750, 43907958888, 44064817310, 44221079015, 44376744002, 44531812268, 44686283812, 44840158632, 44993436727,
  45146118096, 45298202737, 45449690648, 45600581828, 45750876276, 45900573990, 46049674969, 46198179211, 46346086714, 46493397477,
  46640111498, 46786228775, 46931749306, 47076673088, 47221000120, 47364730398, 47507863920, 47650400684, 47792340686, 47933683922,
  48074430389, 48214580082, 48354132998, 48493089131, 48631448477, 48769211030, 48906376784, 49042945733, 49178917870, 49314293187,
  49449071677, 49583253330, 49716838138, 49849826091, 49982217178, 50114011388, 50245208708, 50375809126, 50505812627, 50635219198,
  50764028823, 50892241488, 51019857176, 51146875871, 51273297556, 51399122214, 51524349828, 51648980380, 51773013853, 51896450229,
  52019289490, 52141531618, 52263176594, 52384224401, 52504675021, 52624528435, 52743784626, 52862443576, 52980505268, 53097969684,
  53214836807, 53331106621, 53446779109, 53561854255, 53676332043, 53790212457, 53903495483, 54016181106, 54128269312, 54239760087,
  54350653418, 54460949293, 54570647699, 54679748625, 54788252060, 54896157993, 55003466414, 55110177315, 55216290687, 55321806521,
  55426724811, 55531045550, 55634768732, 55737894352, 55840422405, 55942352887, 56043685795, 56144421127, 56244558882, 56344099058,
  56443041655, 56541386673, 56639134114, 56736283980, 56832836273, 56928790997, 57024148156, 57118907756, 57213069801, 57306634299,
  57399601256, 57491970681, 57583742582, 57674916968, 57765493850, 57855473238, 57944855143, 58033639578, 58121826556, 58209416090,
  58296408195, 58382802885, 58468600176, 58553800083, 58638402624, 58722407816, 58805815676, 58888626223, 58970839476, 59052455455,
  59133474180, 59213895671, 59293719950, 59372947038, 59451576958, 59529609732, 59607045383, 59683883935, 59760125411, 59835769836,
  59910817234, 59985267630, 60059121049, 60132377516, 60205037057, 60277099697, 60348565462, 60419434378, 60489706471, 60559381767,
  60628460292, 60696942072, 60764827132, 60832115498, 60898807196, 60964902251, 61030400688, 61095302532, 61159607807, 61223316538,
  61286428748, 61348944460, 61410863697, 61472186481, 61532912833, 61593042774, 61652576324, 61711513502, 61769854326, 61827598814,
  61884746983, 61941298847, 61997254421, 62052613718, 62107376750, 62161543527, 62215114059, 62268088353, 62320466416, 62372248252,
  62423433864, 62474023253, 62524016418, 62573413357, 62622214065, 62670418535, 62718026758, 62765038722, 62811454414, 62857273817,
  62902496913, 62947123679, 62991154092, 63034588123, 63077425742, 63119666914, 63161311603, 63202359767, 63242811361, 63282666338,
  63321924644, 63360586223, 63398651013, 63436118949, 63472989960, 63509263970, 63544940899, 63580020660, 63614503160, 63648388302,
  63681675980, 63714366083, 63746458492, 63777953081, 63808849715, 63839148250, 63868848534, 63897950423, 63926453783, 63954358487,
  63981664419, 64008371474, 64034479557, 64059988578, 64084898457, 64109209121, 64132920503, 64156032546, 64178545197, 64200458412,
  64221772154, 64242486391, 64262601099, 64282116260, 64301031862, 64319347899, 64337064371, 64354181284, 64370698649, 64386616483,
  64401934809, 64416653654, 64430773051, 64444293039, 64457213662, 64469534968, 64481257009, 64492379843, 64502903531, 64512828138,
  64522153734, 64530880392, 64539008189, 64546537205, 64553467525, 64559799236, 64565532429, 64570667197, 64575203637, 64579141849,
  64582481936, 64585224003, 64587368157, 64588914508, 64589863170, 64590214258, 64589967887, 64589124176, 64587683245, 64585645214,
  64583010207, 64579778348, 64575949762, 64571524576, 64566502918, 64560884915, 64554670697, 64547860393, 64540454133, 64532452047,
  64523854266, 64514660920, 64504872140, 64494488056, 64483508797, 64471934493, 64459765272, 64447001263, 64433642592, 64419689386,
  64405141769, 64389999866, 64374263798, 64357933686, 64341009649, 64323491803, 64305380264, 64286675145, 64267376560, 64247484625,
  64226999454, 64205921157, 64184249842, 64161985613, 64139128570, 64115678810, 64091636426, 64067001508, 64041774144, 64015954417,
  63989542404, 63962538179, 63934941809, 63906753356, 63877972879, 63848600429, 63818636053, 63788079791, 63756931678, 63725191743,
  63692860007, 63659936487, 63626421191, 63592314123, 63557615280, 63522324652, 63486442220, 63449967958, 63412901831, 63375243797,
  63336993804, 63298151793, 63258717693, 63218691426, 63178072904, 63136862029, 63095058693, 63052662777, 63009674152, 62966092679,
  62921918206, 62877150569, 62831789594, 62785835092, 62739286863, 62692144693, 62644408355, 62596077608, 62547152196, 62497631849,
  62447516280, 62396805189, 62345498258, 62293595151, 62241095517, 62187998986, 62134305169, 62080013657, 62025124023, 61969635819,
  61913548575, 61856861800, 61799574978, 61741687570, 61683199012, 61624108713, 61564416055, 61504120392, 61443221047, 61381717313,
  61319608450, 61256893683, 61193572201, 61129643154, 61065105651, 60999958758, 60934201496, 60867832835, 60800851693, 60733256932,
  60665047350, 60596221679, 60526778576, 60456716615, 60386034278, 60314729940, 60242801847, 60170251391, 60097079946, 60023288868,
  59948879494, 59873853502, 59798212719, 59721958411, 59645091828, 59567614176, 59489526669, 59410830502, 59331526853, 59251616882,
  59171101706, 59089982448, 59008260215, 58925936096, 58843011160, 58759486434, 58675362899, 58590641572, 58505323506, 58419409627,
  58332900816, 58245798045, 58158102240, 58069814338, 57980935395, 57891466253, 57801407709, 57710760568, 57619525674, 57527703796,
  57435295684, 57342302069, 57248723663, 57154561160, 57059815265, 56964486663, 56868575991, 56772083866, 56675010917, 56577357753,
  56479125026, 56380313307, 56280923053, 56180954764, 56080408921, 55979286528, 55877587572, 55775312505, 55672461759, 55569035747,
  55465034861, 55360459472, 55255309930, 55149586566, 55043289654, 54936419482, 54828976316, 54720960402, 54612371963, 54503211202,
  54393478262, 54283173301, 54172296454, 54060847835, 53948827535, 53836235583, 53723072023, 53609336877, 53495030142, 53380151792,
  53264701776, 53148680019, 53032086421, 52914920817, 52797183058, 52678872969, 52559990348, 52440534968, 52320506576, 52199905401,
  52078732069, 51956986148, 51834667265, 51711774930, 51588308624, 51464267889, 51339652145, 51214460784, 51088693719, 50962350274,
  50835429741, 50707931381, 50579854421, 50451198054, 50321961440, 50192143802, 50061744229, 49930761772, 49799195446, 49667044332,
  49534307368, 49400983453, 49267071554, 49132570487, 48997479362, 48861797021, 48725522148, 48588653383, 48451189319, 48313128502,
  48174469552, 48035210917, 47895350993, 47754888125, 47613820604, 47472146797, 47329864882, 47186972979, 47043469147, 46899351584,
  46754618329, 46609267050, 46463295667, 46316701956, 46169483491, 46021638010, 45873162914, 45724055825, 45574313947, 45423934622,
  45272915041, 45121252290, 44968943379, 44815985193, 44662374489, 44508107930, 44353182064, 44197593314, 44041337986, 43884412220,
  43726812154, 43568533626, 43409572315, 43249923727, 43089583188, 42928545827, 42766806570, 42604360120, 42441200944, 42277323256,
  42112721060, 41947387977, 41781317305, 41614501990, 41446934590, 41278607237, 41109511592, 40939638789, 40768979399, 40597523283,
  40425259536, 40252176371, 40078260961, 39903499251, 39727875677, 39551372814, 39373970854, 39195645965, 39016936712, 38837841389,
  38658358265, 38478485600, 38298283233, 38117778410, 37936876710, 37755576330, 37573871181, 37391763688, 37209251992, 37026334213,
  36843008450, 36659268396, 36475116502, 36290550807, 36105569330, 35920170069, 35734346478, 35548091928, 35361413461, 35174318204,
  34986785546, 34798808628, 34610403997, 34421564762, 34232293462, 34042611786, 33852483959, 33661902837, 33470870912, 33279395611,
  33087464729, 32895075836, 32702226464, 32508914135, 32315136329, 32120895601, 31926189401, 31731009976, 31535354670, 31339226071,
  31142621491, 30945548849, 30747994764, 30549940248, 30351393241, 30152350858, 29952903793, 29752877742, 29552352988, 29351326516,
  29149795271, 28947756154, 28745206024, 28542141696, 28338559941, 28134451580, 27929819198, 27724659423, 27518968834, 27312743961,
  27105981280, 26898671025, 26690815766, 26482411817, 26273455449, 26063942849, 25853863692, 25643220533, 25432009403, 25220226242,
  25007866938, 24794927312, 24581403115, 24367290027, 24152576729, 23937265689, 23721352364, 23504832130, 23287700282, 23069952033,
  22851670284, 22632923408, 22413530061, 22193499849, 21972812487, 21751462469, 21529459577, 21306782715, 21083426084, 20859478794,
  20634839646, 20409502452, 20183460929, 19956708632, 19729238998, 19501045342, 19272137953, 19042492661, 18812102336, 18580959652,
  18349075156, 18116423159, 17882995861, 17648803961, 17413820511, 17178094693, 16941579638, 16704247079, 16466087999, 16227093110,
  15987252902, 15746578473, 15505038899, 15262623885, 15019322876, 14775124978, 14530041487, 14284038373, 14037103764, 13789225454,
  13540425168, 13290673737, 13039905760, 12788161765, 12535415259, 12281629105, 12026829140, 11770955180, 11514042624, 11256017050,
  10996899632, 10736661549, 10475281948, 10212744886, 9949026056, 9684099945, 9417947617, 9150545397, 8881868743, 8611893883,
  8340588457, 8067948376, 7793918253, 7518466197, 7241558584, 6963159608, 6683230997, 6401732885, 6118621625, 5833851689,
  5547373626, 5259145863, 4969096396, 4677163269, 4383279274, 4087370685, 3789356576, 3489148246, 3186646808, 2881746312,
  2574315185, 2264211865, 1951273483, 1635309429, 1316095751, 993358639, 666762733, 335880405, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 928 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 798 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117080013 117987610 1000000 tailC_130_1024 798 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 710624813920 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    710624813920 * 907597 ^ 250 ≤ 22 * 1000000 ^ 250 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 22 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 928, (runPrimalTours 928 130 1024 250 (gsInitList180 928)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 928) (b := 130) (epsP := 1024) (s_sub_b := 798) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117080013) (bp := 117987610) (p := 907597) (q := 1000000)
    (D := 1000000000) (A := 710624813920) (B := 22) (t := 250)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 928 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 758) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 928 170 44000 5 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 758) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 928 170 44000 19 u130 = c170_out := by
  have ha0 : runPrimalTours 928 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 928 170 44000 19 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 928 170 44000 t u130) (show (19 : Nat) = 14 + 5 from rfl)).trans
      ((runPrimalTours_add 928 170 44000 14 5 u130).trans
        ((congrArg (runPrimalTours 928 170 44000 5) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 928 171 44000 5 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 757) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_all : runPrimalTours 928 172 44000 2 c171_out = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 756) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 928 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 928 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) = 276095691 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 928 W14_D_FIN W14_EPS_172 (runCone 928 w14OuterCone c172_out) = 276095691 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 276095691 D24 (37454350 * 37454350) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 928 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 928 928 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 928 928 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 928, (gsSchedUQ24_180 928 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 928 w14OuterStages = (runPrimalTours 928 172 W14_EPS_172 2 (runPrimalTours 928 171 W14_EPS_172 5 (runPrimalTours 928 170 W14_EPS_172 19 (runPrimalTours 928 130 W14_EPS_PRE 250 (gsInitList180 928))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 928 w14OuterStages = (runPrimalTours 928 172 44000 2 (runPrimalTours 928 171 44000 5 (runPrimalTours 928 170 44000 19 (runPrimalTours 928 130 1024 250 (gsInitList180 928))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 928, (runPrimalTours 928 170 44000 19 (runPrimalTours 928 130 1024 250 (gsInitList180 928))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 19 h_stage0_le r hr
  have h2 : ∀ r ≤ 928, (runPrimalTours 928 171 44000 5 (runPrimalTours 928 170 44000 19 (runPrimalTours 928 130 1024 250 (gsInitList180 928)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 928 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 928) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 928) (le_refl 928)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 928) (le_refl 928)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 276095691 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 928 W14_D_FIN W14_EPS_172
            (runCone 928 w14OuterCone (gsSchedUQ24_180 928 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 928 W14_D_FIN W14_EPS_172 (runCone 928 w14OuterCone c172_out) := hmono_n
      _ = 276095691 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((276095691 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((37454350 * 37454350 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
