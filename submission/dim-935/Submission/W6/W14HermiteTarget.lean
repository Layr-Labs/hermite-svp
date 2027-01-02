import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 935` Hermite Multiplier (`gamma = 39893137 / 10000 = 3989.313700`)

Certifies the complete Wave-16 outer schedule (`130x250 -> 170x20 -> 171x6 -> 172x1` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `278212322` (`gamma_exact = 3989.309002 <= 3989.313700`).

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
def W14_GAMMA_NUM : Nat := 39893137
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 250 W14_EPS_PRE
  , .primal 170 20 W14_EPS_172
  , .primal 171 6 W14_EPS_172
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
[0, 2359179392, 4713307008, 7062382848, 9406406912, 11745379200, 14079299712, 16408168448, 18731985408, 21050750592,
  23364464000, 25673125632, 27976735488, 30275293568, 32568799872, 34857254400, 37140657152, 39419008128, 41692307328, 43960554752,
  46223750400, 48481894272, 50734986368, 52983026688, 55226015232, 57463952000, 59696836992, 61924670208, 64147451648, 66365181312,
  68577859200, 70785485312, 72988059648, 75185582208, 77378052992, 79565472000, 81747839232, 83925154688, 86097418368, 88264630272,
  90426790400, 92583898752, 94735955328, 96882960128, 99024913152, 101161814400, 103293663872, 105420461568, 107542207488, 109658901632,
  111770544000, 113877134592, 115978673408, 118075160448, 120166595712, 122252979200, 124334310912, 126410590848, 128481819008, 130547995392,
  132609120000, 134665192832, 136716213888, 138762183168, 140803100672, 142838966400, 144869780352, 146895542528, 148916252928, 150931911552,
  152942518400, 154948073472, 156948576768, 158944028288, 160934428032, 162919776000, 164900072192, 166875316608, 168845509248, 170810650112,
  172770739200, 174725776512, 176675762048, 178620695808, 180560577792, 182495408000, 184425186432, 186349913088, 188269587968, 190184211072,
  192093782400, 193998301952, 195897769728, 197792185728, 199681549952, 201565862400, 203445123072, 205319331968, 207188489088, 209052594432,
  210911648000, 212765649792, 214614599808, 216458498048, 218297344512, 220131139200, 221959882112, 223783573248, 225602212608, 227415800192,
  229224336000, 231027820032, 232826252288, 234619632768, 236407961472, 238191238400, 239969463552, 241742636928, 243510758528, 245273828352,
  247031846400, 248784812672, 250532727168, 252275589888, 254013400832, 255746160000, 257473867392, 259196523008, 260914126848, 262626678912,
  264334179200, 266036627712, 267734024448, 269426369408, 271113662592, 272795904000, 274473093632, 276145231488, 277812317568, 279474351872,
  281131334400, 282783265152, 284430144128, 286071971328, 287708746752, 289340470400, 290967142272, 292588762368, 294205330688, 295816847232,
  297423312000, 299024724992, 300621086208, 302212395648, 303798653312, 305379859200, 306956013312, 308527115648, 310093166208, 311654164992,
  313210112000, 314761007232, 316306850688, 317847642368, 319383382272, 320914070400, 322439706752, 323960291328, 325475824128, 326986305152,
  328491734400, 329992111872, 331487437568, 332977711488, 334462933632, 335943104000, 337418222592, 338888289408, 340353304448, 341813267712,
  343268179200, 344718038912, 346162846848, 347602603008, 349037307392, 350466960000, 351891560832, 353311109888, 354725607168, 356135052672,
  357539446400, 358938788352, 360333078528, 361722316928, 363106503552, 364485638400, 365859721472, 367228752768, 368592732288, 369951660032,
  371305536000, 372654360192, 373998132608, 375336853248, 376670522112, 377999139200, 379322704512, 380641218048, 381954679808, 383263089792,
  384566448000, 385864754432, 387158009088, 388446211968, 389729363072, 391007462400, 392280509952, 393548505728, 394811449728, 396069341952,
  397322182400, 398569971072, 399812707968, 401050393088, 402283026432, 403510608000, 404733137792, 405950615808, 407163042048, 408370416512,
  409572739200, 410770010112, 411962229248, 413149396608, 414331512192, 415508576000, 416680588032, 417847548288, 419009456768, 420166313472,
  421318118400, 422464871552, 423606572928, 424743222528, 425874820352, 427001366400, 428122860672, 429239303168, 430350693888, 431457032832,
  432558320000, 433654555392, 434745739008, 435831870848, 436912950912, 437988979200, 439059955712, 440125880448, 441186753408, 442242574592,
  443293344000, 444339061632, 445379727488, 446415341568, 447445903872, 448471414400, 449491873152, 450507280128, 451517635328, 452522938752,
  453523190400, 454518390272, 455508538368, 456493634688, 457473679232, 458448672000, 459418612992, 460383502208, 461343339648, 462298125312,
  463247859200, 464192541312, 465132171648, 466066750208, 466996276992, 467920752000, 468840175232, 469754546688, 470663866368, 471568134272,
  472467350400, 473361514752, 474250627328, 475134688128, 476013697152, 476887654400, 477756559872, 478620413568, 479479215488, 480332965632,
  481181664000, 482025310592, 482863905408, 483697448448, 484525939712, 485349379200, 486167766912, 486981102848, 487789387008, 488592619392,
  489390800000, 490183928832, 490972005888, 491755031168, 492533004672, 493305926400, 494073796352, 494836614528, 495594380928, 496347095552,
  497094758400, 497837369472, 498574928768, 499307436288, 500034892032, 500757296000, 501474648192, 502186948608, 502894197248, 503596394112,
  504293539200, 504985632512, 505672674048, 506354663808, 507031601792, 507703488000, 508370322432, 509032105088, 509688835968, 510340515072,
  510987142400, 511628717952, 512265241728, 512896713728, 513523133952, 514144502400, 514760819072, 515372083968, 515978297088, 516579458432,
  517175568000, 517766625792, 518352631808, 518933586048, 519509488512, 520080339200, 520646138112, 521206885248, 521762580608, 522313224192,
  522858816000, 523399356032, 523934844288, 524465280768, 524990665472, 525510998400, 526026279552, 526536508928, 527041686528, 527541812352,
  528036886400, 528526908672, 529011879168, 529491797888, 529966664832, 530436480000, 530901243392, 531360955008, 531815614848, 532265222912,
  532709779200, 533149283712, 533583736448, 534013137408, 534437486592, 534856784000, 535271029632, 535680223488, 536084365568, 536483455872,
  536877494400, 537266481152, 537650416128, 538029299328, 538403130752, 538771910400, 539135638272, 539494314368, 539847938688, 540196511232,
  540540032000, 540878500992, 541211918208, 541540283648, 541863597312, 542181859200, 542495069312, 542803227648, 543106334208, 543404388992,
  543697392000, 543985343232, 544268242688, 544546090368, 544818886272, 545086630400, 545349322752, 545606963328, 545859552128, 546107089152,
  546349574400, 546587007872, 546819389568, 547046719488, 547268997632, 547486224000, 547698398592, 547905521408, 548107592448, 548304611712,
  548496579200, 548683494912, 548865358848, 549042171008, 549213931392, 549380640000, 549542296832, 549698901888, 549850455168, 549996956672,
  550138406400, 550274804352, 550406150528, 550532444928, 550653687552, 550769878400, 550881017472, 550987104768, 551088140288, 551184124032,
  551275056000, 551360936192, 551441764608, 551517541248, 551588266112, 551653939200, 551714560512, 551770130048, 551820647808, 551866113792,
  551906528000, 551941890432, 551972201088, 551997459968, 552017667072, 552032822400, 552042925952, 552047977728, 552047977728, 552042925952,
  552032822400, 552017667072, 551997459968, 551972201088, 551941890432, 551906528000, 551866113792, 551820647808, 551770130048, 551714560512,
  551653939200, 551588266112, 551517541248, 551441764608, 551360936192, 551275056000, 551184124032, 551088140288, 550987104768, 550881017472,
  550769878400, 550653687552, 550532444928, 550406150528, 550274804352, 550138406400, 549996956672, 549850455168, 549698901888, 549542296832,
  549380640000, 549213931392, 549042171008, 548865358848, 548683494912, 548496579200, 548304611712, 548107592448, 547905521408, 547698398592,
  547486224000, 547268997632, 547046719488, 546819389568, 546587007872, 546349574400, 546107089152, 545859552128, 545606963328, 545349322752,
  545086630400, 544818886272, 544546090368, 544268242688, 543985343232, 543697392000, 543404388992, 543106334208, 542803227648, 542495069312,
  542181859200, 541863597312, 541540283648, 541211918208, 540878500992, 540540032000, 540196511232, 539847938688, 539494314368, 539135638272,
  538771910400, 538403130752, 538029299328, 537650416128, 537266481152, 536877494400, 536483455872, 536084365568, 535680223488, 535271029632,
  534856784000, 534437486592, 534013137408, 533583736448, 533149283712, 532709779200, 532265222912, 531815614848, 531360955008, 530901243392,
  530436480000, 529966664832, 529491797888, 529011879168, 528526908672, 528036886400, 527541812352, 527041686528, 526536508928, 526026279552,
  525510998400, 524990665472, 524465280768, 523934844288, 523399356032, 522858816000, 522313224192, 521762580608, 521206885248, 520646138112,
  520080339200, 519509488512, 518933586048, 518352631808, 517766625792, 517175568000, 516579458432, 515978297088, 515372083968, 514760819072,
  514144502400, 513523133952, 512896713728, 512265241728, 511628717952, 510987142400, 510340515072, 509688835968, 509032105088, 508370322432,
  507703488000, 507031601792, 506354663808, 505672674048, 504985632512, 504293539200, 503596394112, 502894197248, 502186948608, 501474648192,
  500757296000, 500034892032, 499307436288, 498574928768, 497837369472, 497094758400, 496347095552, 495594380928, 494836614528, 494073796352,
  493305926400, 492533004672, 491755031168, 490972005888, 490183928832, 489390800000, 488592619392, 487789387008, 486981102848, 486167766912,
  485349379200, 484525939712, 483697448448, 482863905408, 482025310592, 481181664000, 480332965632, 479479215488, 478620413568, 477756559872,
  476887654400, 476013697152, 475134688128, 474250627328, 473361514752, 472467350400, 471568134272, 470663866368, 469754546688, 468840175232,
  467920752000, 466996276992, 466066750208, 465132171648, 464192541312, 463247859200, 462298125312, 461343339648, 460383502208, 459418612992,
  458448672000, 457473679232, 456493634688, 455508538368, 454518390272, 453523190400, 452522938752, 451517635328, 450507280128, 449491873152,
  448471414400, 447445903872, 446415341568, 445379727488, 444339061632, 443293344000, 442242574592, 441186753408, 440125880448, 439059955712,
  437988979200, 436912950912, 435831870848, 434745739008, 433654555392, 432558320000, 431457032832, 430350693888, 429239303168, 428122860672,
  427001366400, 425874820352, 424743222528, 423606572928, 422464871552, 421318118400, 420166313472, 419009456768, 417847548288, 416680588032,
  415508576000, 414331512192, 413149396608, 411962229248, 410770010112, 409572739200, 408370416512, 407163042048, 405950615808, 404733137792,
  403510608000, 402283026432, 401050393088, 399812707968, 398569971072, 397322182400, 396069341952, 394811449728, 393548505728, 392280509952,
  391007462400, 389729363072, 388446211968, 387158009088, 385864754432, 384566448000, 383263089792, 381954679808, 380641218048, 379322704512,
  377999139200, 376670522112, 375336853248, 373998132608, 372654360192, 371305536000, 369951660032, 368592732288, 367228752768, 365859721472,
  364485638400, 363106503552, 361722316928, 360333078528, 358938788352, 357539446400, 356135052672, 354725607168, 353311109888, 351891560832,
  350466960000, 349037307392, 347602603008, 346162846848, 344718038912, 343268179200, 341813267712, 340353304448, 338888289408, 337418222592,
  335943104000, 334462933632, 332977711488, 331487437568, 329992111872, 328491734400, 326986305152, 325475824128, 323960291328, 322439706752,
  320914070400, 319383382272, 317847642368, 316306850688, 314761007232, 313210112000, 311654164992, 310093166208, 308527115648, 306956013312,
  305379859200, 303798653312, 302212395648, 300621086208, 299024724992, 297423312000, 295816847232, 294205330688, 292588762368, 290967142272,
  289340470400, 287708746752, 286071971328, 284430144128, 282783265152, 281131334400, 279474351872, 277812317568, 276145231488, 274473093632,
  272795904000, 271113662592, 269426369408, 267734024448, 266036627712, 264334179200, 262626678912, 260914126848, 259196523008, 257473867392,
  255746160000, 254013400832, 252275589888, 250532727168, 248784812672, 247031846400, 245273828352, 243510758528, 241742636928, 239969463552,
  238191238400, 236407961472, 234619632768, 232826252288, 231027820032, 229224336000, 227415800192, 225602212608, 223783573248, 221959882112,
  220131139200, 218297344512, 216458498048, 214614599808, 212765649792, 210911648000, 209052594432, 207188489088, 205319331968, 203445123072,
  201565862400, 199681549952, 197792185728, 195897769728, 193998301952, 192093782400, 190184211072, 188269587968, 186349913088, 184425186432,
  182495408000, 180560577792, 178620695808, 176675762048, 174725776512, 172770739200, 170810650112, 168845509248, 166875316608, 164900072192,
  162919776000, 160934428032, 158944028288, 156948576768, 154948073472, 152942518400, 150931911552, 148916252928, 146895542528, 144869780352,
  142838966400, 140803100672, 138762183168, 136716213888, 134665192832, 132609120000, 130547995392, 128481819008, 126410590848, 124334310912,
  122252979200, 120166595712, 118075160448, 115978673408, 113877134592, 111770544000, 109658901632, 107542207488, 105420461568, 103293663872,
  101161814400, 99024913152, 96882960128, 94735955328, 92583898752, 90426790400, 88264630272, 86097418368, 83925154688, 81747839232,
  79565472000, 77378052992, 75185582208, 72988059648, 70785485312, 68577859200, 66365181312, 64147451648, 61924670208, 59696836992,
  57463952000, 55226015232, 52983026688, 50734986368, 48481894272, 46223750400, 43960554752, 41692307328, 39419008128, 37140657152,
  34857254400, 32568799872, 30275293568, 27976735488, 25673125632, 23364464000, 21050750592, 18731985408, 16408168448, 14079299712,
  11745379200, 9406406912, 7062382848, 4713307008, 2359179392, 0]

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
[0, 336619100, 672518695, 1007698784, 1342159368, 1675900447, 2008922021, 2341224089, 2672806652, 3003669710,
  3333813262, 3663237309, 3991941850, 4319926886, 4647192417, 4973738442, 5299564962, 5624671976, 5949059485, 6272727488,
  6595675986, 6917904978, 7239414465, 7560204446, 7880274922, 8199625892, 8518257357, 8836169316, 9153361770, 9469834718,
  9785588161, 10100622098, 10414936530, 10728531456, 11041406877, 11353562793, 11664999203, 11975716108, 12285713507, 12594991401,
  12903549790, 13211388673, 13518508051, 13824907924, 14130588292, 14435549155, 14739790513, 15043312365, 15346114712, 15648197554,
  15949560891, 16250204724, 16550129052, 16849333875, 17147819193, 17445585006, 17742631315, 18038958119, 18334565418, 18629453213,
  18923621503, 19217070289, 19509799570, 19801809347, 20093099619, 20383670387, 20673521651, 20962653411, 21251065666, 21538758417,
  21825731664, 22111985407, 22397519646, 22682334380, 22966429610, 23249805336, 23532461558, 23814398276, 24095615490, 24376113200,
  24655891406, 24934950108, 25213289306, 25490909000, 25767809190, 26043989875, 26319451056, 26594192733, 26868214906, 27141517574,
  27414100738, 27685964398, 27957108553, 28227533204, 28497238350, 28766223992, 29034490129, 29302036761, 29568863889, 29834971512,
  30100359630, 30365028243, 30628977351, 30892206953, 31154717050, 31416507642, 31677578728, 31937930309, 32197562384, 32456474953,
  32714668016, 32972141573, 33228895624, 33484930169, 33740245208, 33994840741, 34248716767, 34501873287, 34754310300, 35006027806,
  35257025805, 35507304298, 35756863284, 36005702763, 36253822734, 36501223198, 36747904155, 36993865605, 37239107547, 37483629982,
  37727432909, 37970516329, 38212880241, 38454524646, 38695449543, 38935654933, 39175140815, 39413907190, 39651954057, 39889281417,
  40125889270, 40361777615, 40596946453, 40831395784, 41065125608, 41298135925, 41530426735, 41761998038, 41992849834, 42222982124,
  42452394908, 42681088185, 42909061956, 43136316222, 43362850982, 43588666236, 43813761985, 44038138229, 44261794969, 44484732204,
  44706949935, 44928448162, 45149226885, 45369286104, 45588625820, 45807246033, 46025146744, 46242327952, 46458789658, 46674531862,
  46889554564, 47103857765, 47317441465, 47530305664, 47742450362, 47953875560, 48164581257, 48374567454, 48583834151, 48792381349,
  49000209047, 49207317246, 49413705945, 49619375145, 49824324846, 50028555048, 50232065751, 50434856954, 50636928658, 50838280863,
  51038913569, 51238826776, 51438020483, 51636494691, 51834249399, 52031284608, 52227600317, 52423196525, 52618073233, 52812230440,
  53005668146, 53198386351, 53390385054, 53581664255, 53772223954, 53962064150, 54151184843, 54339586032, 54527267717, 54714229898,
  54900472574, 55085995744, 55270799408, 55454883565, 55638248215, 55820893358, 56002818993, 56184025119, 56364511736, 56544278843,
  56723326439, 56901654524, 57079263098, 57256152160, 57432321709, 57607771745, 57782502268, 57956513276, 58129804770, 58302376749,
  58474229212, 58645362159, 58815775590, 58985469504, 59154443901, 59322698781, 59490234143, 59657049987, 59823146312, 59988523119,
  60153180407, 60317118177, 60480336428, 60642835160, 60804614373, 60965674068, 61126014244, 61285634901, 61444536040, 61602717661,
  61760179764, 61916922350, 62072945419, 62228248972, 62382833009, 62536697530, 62689842537, 62842268030, 62993974009, 63144960476,
  63295227431, 63444774876, 63593602811, 63741711238, 63889100157, 64035769570, 64181719477, 64326949880, 64471460781, 64615252180,
  64758324079, 64900676480, 65042309383, 65183222791, 65323416704, 65462891125, 65601646054, 65739681494, 65876997446, 66013593911,
  66149470891, 66284628388, 66419066403, 66552784937, 66685783992, 66818063570, 66949623671, 67080464297, 67210585449, 67339987129,
  67468669337, 67596632074, 67723875341, 67850399139, 67976203468, 68101288329, 68225653721, 68349299645, 68472226101, 68594433088,
  68715920606, 68836688655, 68956737233, 69076066340, 69194675975, 69312566136, 69429736822, 69546188031, 69661919761, 69776932011,
  69891224779, 70004798062, 70117651858, 70229786165, 70341200980, 70451896300, 70561872123, 70671128446, 70779665266, 70887482580,
  70994580385, 71100958677, 71206617454, 71311556712, 71415776448, 71519276659, 71622057341, 71724118491, 71825460106, 71926082182,
  72025984717, 72125167707, 72223631149, 72321375040, 72418399377, 72514704157, 72610289378, 72705155036, 72799301129, 72892727655,
  72985434611, 73077421996, 73168689807, 73259238043, 73349066702, 73438175782, 73526565282, 73614235202, 73701185540, 73787416296,
  73872927470, 73957719061, 74041791070, 74125143497, 74207776343, 74289689608, 74370883294, 74451357403, 74531111935, 74610146893,
  74688462280, 74766058097, 74842934348, 74919091036, 74994528164, 75069245736, 75143243755, 75216522226, 75289081154, 75360920543,
  75432040398, 75502440725, 75572121529, 75641082816, 75709324591, 75776846862, 75843649634, 75909732915, 75975096711, 76039741030,
  76103665878, 76166871263, 76229357193, 76291123675, 76352170718, 76412498329, 76472106516, 76530995287, 76589164651, 76646614615,
  76703345187, 76759356376, 76814648189, 76869220635, 76923073721, 76976207454, 77028621842, 77080316893, 77131292613, 77181549008,
  77231086085, 77279903850, 77328002308, 77375381464, 77422041322, 77467981886, 77513203159, 77557705144, 77601487843, 77644551256,
  77686895383, 77728520223, 77769425774, 77809612033, 77849078995, 77887826655, 77925855005, 77963164037, 77999753741, 78035624104,
  78070775113, 78105206753, 78138919007, 78171911858, 78204185287, 78235739275, 78266573802, 78296688846, 78326084386, 78354760401,
  78382716868, 78409953764, 78436471068, 78462268756, 78487346807, 78511705198, 78535343907, 78558262913, 78580462195, 78601941732,
  78622701504, 78642741492, 78662061677, 78680662041, 78698542567, 78715703240, 78732144044, 78747864965, 78762865991, 78777147109,
  78790708309, 78803549581, 78815670917, 78827072310, 78837753754, 78847715245, 78856956780, 78865478357, 78873279976, 78880361638,
  78886723345, 78892365101, 78897286913, 78901488787, 78904970732, 78907732758, 78909774876, 78911097100, 78911699445, 78911581926,
  78910744562, 78909187371, 78906910374, 78903913593, 78900197051, 78895760773, 78890604784, 78884729112, 78878133784, 78870818831,
  78862784282, 78854030170, 78844556527, 78834363386, 78823450782, 78811818751, 78799467328, 78786396550, 78772606455, 78758097081,
  78742868466, 78726920650, 78710253672, 78692867571, 78674762387, 78655938161, 78636394932, 78616132740, 78595151624, 78573451624,
  78551032779, 78527895127, 78504038706, 78479463553, 78454169705, 78428157196, 78401426061, 78373976333, 78345808043, 78316921221,
  78287315895, 78256992092, 78225949837, 78194189152, 78161710057, 78128512570, 78094596705, 78059962476, 78024609891, 77988538956,
  77951749674, 77914242043, 77876016059, 77837071713, 77797408992, 77757027877, 77715928347, 77674110373, 77631573922, 77588318956,
  77544345429, 77499653291, 77454242484, 77408112943, 77361264596, 77313697363, 77265411155, 77216405876, 77166681419, 77116237668,
  77065074497, 77013191769, 76960589335, 76907267033, 76853224689, 76798462115, 76742979106, 76686775442, 76629850884, 76572205213,
  76513838226, 76454749739, 76394939583, 76334407606, 76273153671, 76211177662, 76148479474, 76085059016, 76020916212, 75956051000,
  75890463331, 75824153170, 75757120495, 75689365296, 75620887575, 75551687345, 75481764632, 75411119471, 75339751910, 75267662005,
  75194849822, 75121315437, 75047058936, 74972080412, 74896379967, 74819957711, 74742813761, 74664948242, 74586361286, 74507053032,
  74427023623, 74346273211, 74264801951, 74182610005, 74099697537, 74016064718, 73931711723, 73846638729, 73760845918, 73674333479,
  73587101615, 73499150528, 73410480424, 73321091508, 73230983986, 73140158064, 73048613949, 72956351845, 72863371962, 72769674508,
  72675259689, 72580127708, 72484278766, 72387713061, 72290430788, 72192432138, 72093717298, 71994286451, 71894139775, 71793277444,
  71691699626, 71589406483, 71486398171, 71382674841, 71278236637, 71173083700, 71067216160, 70960634140, 70853337753, 70745327103,
  70636602286, 70527163387, 70417010479, 70306143626, 70194562879, 70082268279, 69969259852, 69855537614, 69741101564, 69625951691,
  69510087970, 69393510357, 69276218795, 69158213210, 69039493509, 68920059585, 68799911309, 68679048537, 68557471102, 68435178818,
  68312171478, 68188448853, 68064010692, 67938856719, 67812986634, 67686400111, 67559096798, 67431076316, 67302338256, 67172882180,
  67042707621, 66911814078, 66780201018, 66647867871, 66514814030, 66381038852, 66246541651, 66111321701, 65975378231, 65838710423,
  65701317412, 65563198281, 65424352059, 65284777718, 65144474169, 65003440257, 64861674761, 64719176384, 64575943752, 64431975406,
  64287269794, 64141825265, 63995640059, 63848712293, 63701039951, 63552620863, 63403452685, 63253532863, 63102863519, 62951446821,
  62799284817, 62646379394, 62492732484, 62338345983, 62183222470, 62027363163, 61870769889, 61713444437, 61555388559, 61396603970,
  61237092348, 61076855332, 60915894525, 60754211447, 60591807625, 60428684550, 60264843675, 60100286414, 59935014144, 59769028155,
  59602329749, 59434920188, 59266800697, 59097972461, 58928436576, 58758194152, 58587246257, 58415593921, 58243238134, 58070179847,
  57896419970, 57721959374, 57546798835, 57370939143, 57194381047, 57017125254, 56839172430, 56660523199, 56481178818, 56301141060,
  56120410289, 55938986941, 55756871293, 55574063576, 55390564097, 55206372996, 55021490368, 54835916993, 54649652867, 54462697938,
  54275052106, 54086715223, 53897687091, 53707967462, 53517556170, 53326452864, 53134657140, 52942168542, 52748986699, 52555111044,
  52360540955, 52165275898, 51969315135, 51772658312, 51575304717, 51377253427, 51178503456, 50979053756, 50778903211, 50578050802,
  50376495278, 50174235320, 49971269537, 49767596466, 49563214741, 49358122745, 49152318784, 48945801081, 48738568042, 48530617859,
  48321948236, 48112557207, 47902442617, 47691602042, 47480033275, 47267733665, 47054700852, 46840931923, 46626424149, 46411174603,
  46195180218, 45978437830, 45760944111, 45542695564, 45323688573, 45103919367, 44883384018, 44662078443, 44439998344, 44217139423,
  43993496991, 43769066150, 43543841782, 43317818532, 43090990793, 42863352696, 42634898081, 42405620486, 42175513120, 41944568925,
  41712780344, 41480139404, 41246637677, 41012266234, 40777015594, 40540875669, 40303835691, 40065884161, 39827008663, 39587195789,
  39346430989, 39104698367, 38861980436, 38618257755, 38373508479, 38127707699, 37880825717, 37633468087, 37385642731, 37137336270,
  36888529719, 36639231021, 36389437294, 36139239234, 35888462540, 35637187499, 35385411098, 35133130285, 34880341964, 34627042998,
  34373230204, 34118900357, 33864044281, 33608664564, 33352757837, 33096320684, 32839349637, 32581841176, 32323785540, 32065185301,
  31806036777, 31546336244, 31286079892, 31025257400, 30763871327, 30501917709, 30239392490, 29976291562, 29712610750, 29448345811,
  29183492428, 28918039287, 28651988862, 28385336614, 28118077924, 27850208092, 27581722337, 27312703565, 27043220154, 26773090766,
  26502325013, 26230902616, 25958818074, 25686081175, 25412670831, 25138581249, 24863901545, 24588530527, 24312462014, 24035689730,
  23758207237, 23480007980, 23201085281, 22921449438, 22641076289, 22359958712, 22078089391, 21795478880, 21512101500, 21227949461,
  20943033471, 20657326592, 20370878016, 20083640885, 19795586944, 19506707187, 19216992336, 18926432895, 18635039974, 18342782662,
  18049650677, 17755633479, 17460720187, 17164922113, 16868205242, 16570557719, 16271967355, 15972455892, 15671994180, 15370516836,
  15068064408, 14764610424, 14460117769, 14154612302, 13848033863, 13540417876, 13231689946, 12921871273, 12610933066, 12298854503,
  11985619673, 11671204303, 11355582916, 11038736614, 10720641763, 10401273864, 10080609192, 9758615436, 9435288560, 9110573233,
  8784437626, 8456848180, 8127769162, 7797162378, 7464988047, 7131202614, 6795760654, 6458612828, 6119717690, 5779003376,
  5436408087, 5091864796, 4745299980, 4396632950, 4045775280, 3692628410, 3337086778, 2979019291, 2618284983, 2254721751,
  1888140011, 1518317241, 1144981781, 767801852, 386356989, 0]

private def eVec130 : List Nat :=
[0, 4180784, 8357402, 12529809, 16697961, 20861815, 25021326, 29176452, 33327149, 37473373,
  41615082, 45752231, 49884778, 54012679, 58135893, 62254375, 66368084, 70476976, 74581009, 78680141,
  82774329, 86863531, 90947705, 95026808, 99100799, 103169637, 107233278, 111291682, 115344808, 119392612,
  123435055, 127472095, 131503691, 135529802, 139550386, 143565404, 147574813, 151578575, 155576648, 159568991,
  163555565, 167536330, 171511244, 175480269, 179443364, 183400489, 187351606, 191296674, 195235653, 199168505,
  203095191, 207015671, 210929906, 214837857, 218739486, 222634754, 226523622, 230406051, 234282005, 238151443,
  242014329, 245870624, 249720290, 253563290, 257399585, 261229139, 265051913, 268867871, 272676976, 276479189,
  280274475, 284062796, 287844116, 291618398, 295385606, 299145702, 302898652, 306644418, 310382965, 314114257,
  317838258, 321554932, 325264243, 328966157, 332660638, 336347651, 340027161, 343699132, 347363530, 351020321,
  354669469, 358310940, 361944700, 365570715, 369188950, 372799372, 376401946, 379996639, 383583417, 387162247,
  390733096, 394295930, 397850716, 401397421, 404936013, 408466458, 411988723, 415502778, 419008588, 422506122,
  425995348, 429476234, 432948748, 436412858, 439868533, 443315740, 446754450, 450184630, 453606250, 457019278,
  460423685, 463819438, 467206508, 470584864, 473954475, 477315313, 480667346, 484010545, 487344879, 490670320,
  493986838, 497294403, 500592987, 503882559, 507163092, 510434555, 513696922, 516950162, 520194247, 523429150,
  526654842, 529871294, 533078480, 536276370, 539464939, 542644157, 545813998, 548974435, 552125439, 555266986,
  558399046, 561521595, 564634604, 567738049, 570831902, 573916138, 576990729, 580055652, 583110879, 586156385,
  589192144, 592218132, 595234324, 598240693, 601237215, 604223866, 607200620, 610167453, 613124342, 616071261,
  619008186, 621935094, 624851960, 627758762, 630655475, 633542076, 636418542, 639284850, 642140976, 644986899,
  647822594, 650648041, 653463215, 656268095, 659062659, 661846885, 664620751, 667384235, 670137316, 672879971,
  675612181, 678333924, 681045178, 683745923, 686436138, 689115803, 691784896, 694443399, 697091290, 699728550,
  702355158, 704971095, 707576342, 710170879, 712754686, 715327744, 717890035, 720441540, 722982239, 725512115,
  728031148, 730539320, 733036614, 735523011, 737998493, 740463043, 742916643, 745359276, 747790923, 750211569,
  752621195, 755019786, 757407324, 759783793, 762149177, 764503458, 766846622, 769178651, 771499530, 773809243,
  776107776, 778395111, 780671234, 782936131, 785189785, 787432182, 789663307, 791883145, 794091683, 796288906,
  798474800, 800649351, 802812544, 804964367, 807104805, 809233846, 811351476, 813457681, 815552450, 817635768,
  819707624, 821768004, 823816897, 825854291, 827880172, 829894529, 831897350, 833888624, 835868340, 837836484,
  839793047, 841738018, 843671384, 845593136, 847503263, 849401755, 851288600, 853163789, 855027311, 856879157,
  858719318, 860547782, 862364541, 864169585, 865962905, 867744493, 869514338, 871272433, 873018768, 874753336,
  876476127, 878187134, 879886348, 881573762, 883249368, 884913157, 886565123, 888205259, 889833556, 891450009,
  893054609, 894647351, 896228227, 897797231, 899354357, 900899598, 902432949, 903954403, 905463955, 906961598,
  908447329, 909921140, 911383027, 912832985, 914271009, 915697094, 917111235, 918513428, 919903669, 921281952,
  922648275, 924002633, 925345023, 926675440, 927993881, 929300343, 930594822, 931877316, 933147821, 934406334,
  935652854, 936887377, 938109900, 939320423, 940518942, 941705455, 942879961, 944042459, 945192945, 946331420,
  947457881, 948572328, 949674760, 950765175, 951843573, 952909953, 953964316, 955006660, 956036986, 957055293,
  958061582, 959055852, 960038105, 961008341, 961966560, 962912763, 963846951, 964769126, 965679289, 966577440,
  967463581, 968337715, 969199843, 970049966, 970888087, 971714208, 972528331, 973330459, 974120595, 974898741,
  975664899, 976419074, 977161268, 977891485, 978609727, 979315999, 980010304, 980692646, 981363029, 982021457,
  982667935, 983302466, 983925055, 984535707, 985134426, 985721218, 986296088, 986859040, 987410080, 987949214,
  988476447, 988991784, 989495232, 989986796, 990466483, 990934298, 991390249, 991834341, 992266581, 992686977,
  993095534, 993492259, 993877161, 994250246, 994611521, 994960995, 995298674, 995624566, 995938680, 996241022,
  996531603, 996810428, 997077508, 997332850, 997576464, 997808357, 998028539, 998237018, 998433805, 998618907,
  998792335, 998954097, 999104204, 999242665, 999369490, 999484689, 999588272, 999680249, 999760630, 999829426,
  999886647, 999932305, 999966408, 999988970, 1000000000, 999999510, 999987510, 999964013, 999929030, 999882572,
  999824651, 999755279, 999674468, 999582230, 999478577, 999363521, 999237076, 999099253, 998950065, 998789526,
  998617647, 998434443, 998239926, 998034109, 997817007, 997588632, 997348999, 997098121, 996836012, 996562687,
  996278159, 995982442, 995675552, 995357503, 995028309, 994687985, 994336546, 993974008, 993600385, 993215693,
  992819947, 992413162, 991995355, 991566541, 991126736, 990675955, 990214216, 989741534, 989257926, 988763408,
  988257997, 987741709, 987214561, 986676570, 986127754, 985568129, 984997713, 984416522, 983824575, 983221889,
  982608482, 981984371, 981349575, 980704111, 980047997, 979381253, 978703896, 978015944, 977317416, 976608332,
  975888708, 975158565, 974417922, 973666796, 972905208, 972133177, 971350722, 970557862, 969754617, 968941006,
  968117050, 967282768, 966438180, 965583305, 964718165, 963842778, 962957166, 962061348, 961155346, 960239179,
  959312868, 958376434, 957429897, 956473279, 955506599, 954529880, 953543142, 952546407, 951539695, 950523027,
  949496426, 948459913, 947413508, 946357234, 945291113, 944215165, 943129413, 942033879, 940928584, 939813551,
  938688801, 937554357, 936410240, 935256474, 934093079, 932920080, 931737497, 930545354, 929343673, 928132477,
  926911787, 925681628, 924442021, 923192990, 921934557, 920666745, 919389577, 918103076, 916807265, 915502168,
  914187807, 912864207, 911531391, 910189383, 908838207, 907477889, 906108451, 904729919, 903342317, 901945672,
  900540007, 899125348, 897701720, 896269150, 894827662, 893377282, 891918038, 890449953, 888973056, 887487372,
  885992927, 884489749, 882977863, 881457297, 879928078, 878390232, 876843786, 875288769, 873725206, 872153126,
  870572556, 868983523, 867386054, 865780179, 864165924, 862543317, 860912386, 859273159, 857625664, 855969929,
  854305983, 852633853, 850953567, 849265155, 847568644, 845864062, 844151439, 842430802, 840702180, 838965602,
  837221096, 835468690, 833708414, 831940297, 830164365, 828380650, 826589178, 824789980, 822983083, 821168517,
  819346309, 817516490, 815679088, 813834132, 811981649, 810121671, 808254224, 806379339, 804497043, 802607366,
  800710336, 798805982, 796894334, 794975419, 793049267, 791115907, 789175367, 787227675, 785272861, 783310954,
  781341981, 779365972, 777382956, 775392960, 773396014, 771392146, 769381384, 767363758, 765339295, 763308024,
  761269974, 759225172, 757173648, 755115429, 753050544, 750979020, 748900887, 746816172, 744724904, 742627109,
  740522818, 738412056, 736294853, 734171237, 732041234, 729904873, 727762182, 725613188, 723457919, 721296402,
  719128665, 716954736, 714774642, 712588410, 710396067, 708197641, 705993160, 703782649, 701566136, 699343649,
  697115214, 694880858, 692640608, 690394490, 688142532, 685884760, 683621201, 681351880, 679076843, 676796134,
  674509795, 672217871, 669920404, 667617437, 665309012, 662995171, 660675956, 658351409, 656021570, 653686479,
  651346178, 649000706, 646650104, 644294410, 641933664, 639567905, 637197171, 634821500, 632440931, 630055502,
  627665248, 625270209, 622870419, 620465917, 618056738, 615642919, 613224494, 610801500, 608373971, 605941943,
  603505449, 601064525, 598619205, 596169521, 593715509, 591257200, 588794629, 586327828, 583856829, 581381665,
  578902368, 576418969, 573931501, 571439994, 568944479, 566444988, 563941551, 561434198, 558922960, 556407866,
  553888946, 551366229, 548839745, 546309523, 543775591, 541237978, 538696712, 536151821, 533603333, 531051277,
  528495678, 525936565, 523373965, 520807904, 518238410, 515665507, 513089224, 510509585, 507926616, 505340343,
  502750793, 500157988, 497561956, 494962720, 492360305, 489754736, 487146037, 484534232, 481919345, 479301399,
  476680419, 474056427, 471429447, 468799501, 466166613, 463530805, 460892099, 458250518, 455606085, 452958820,
  450308746, 447655884, 445000256, 442341882, 439680785, 437016985, 434350503, 431681360, 429009575, 426335170,
  423658164, 420978577, 418296430, 415611742, 412924533, 410234821, 407542626, 404847968, 402150865, 399451337,
  396749400, 394045075, 391338380, 388629333, 385917951, 383204253, 380488257, 377769981, 375049441, 372326655,
  369601642, 366874417, 364144997, 361413401, 358679643, 355943742, 353205714, 350467686, 347729658, 344991630,
  342253602, 339515574, 336777546, 334039518, 331301490, 328563462, 325825434, 323087406, 320349378, 317611350,
  314873322, 312135294, 309397266, 306659238, 303921210, 301183182, 298445154, 295707126, 292969098, 290231070,
  287493042, 284755014, 282016986, 279278958, 276540929, 273802900, 271064871, 268326842, 265588813, 262850784,
  260112755, 257374726, 254636697, 251898668, 249160639, 246422610, 243684581, 240946552, 238208523, 235470494,
  232732465, 229994436, 227256407, 224518378, 221780349, 219042320, 216304291, 213566262, 210828233, 208090204,
  205352175, 202614146, 199876117, 197138088, 194400059, 191662030, 188924001, 186185972, 183447943, 180709914,
  177971885, 175233856, 172495827, 169757798, 167019769, 164281740, 161543711, 158805682, 156067653, 153329624,
  150591595, 147853566, 145115537, 142377508, 139639479, 136901450, 134163421, 131425392, 128687363, 125949334,
  123211305, 120473276, 117735247, 114997218, 112259189, 109521160, 106783131, 104045102, 101307073, 98569044,
  95831015, 93092986, 90354957, 87616928, 84878899, 82140870, 79402841, 76664812, 73926783, 71188754,
  68450725, 65712696, 62974667, 60236638, 57498609, 54760580, 52022551, 49284522, 46546493, 43808464,
  41070435, 38332406, 35594377, 32856348, 30118319, 27380290, 24642261, 21904232, 19166203, 16428174,
  13690145, 10952116, 8214087, 5476058, 2738029, 0]

private def u130 : List Nat :=
[0, 336619101, 672518696, 1007698785, 1342159369, 1675900448, 2008922022, 2341224090, 2672806654, 3003669712,
  3333813264, 3663237311, 3991941852, 4319926888, 4647192419, 4973738444, 5299564965, 5624671979, 5949059488, 6272727491,
  6595675989, 6917904981, 7239414468, 7560204449, 7880274926, 8199625896, 8518257361, 8836169320, 9153361774, 9469834722,
  9785588165, 10100622102, 10414936535, 10728531461, 11041406882, 11353562798, 11664999208, 11975716113, 12285713512, 12594991406,
  12903549796, 13211388679, 13518508057, 13824907930, 14130588298, 14435549161, 14739790519, 15043312371, 15346114719, 15648197561,
  15949560898, 16250204731, 16550129059, 16849333882, 17147819200, 17445585013, 17742631323, 18038958127, 18334565426, 18629453221,
  18923621511, 19217070297, 19509799578, 19801809355, 20093099627, 20383670396, 20673521660, 20962653420, 21251065675, 21538758426,
  21825731673, 22111985416, 22397519655, 22682334390, 22966429620, 23249805346, 23532461568, 23814398286, 24095615500, 24376113210,
  24655891416, 24934950118, 25213289317, 25490909011, 25767809201, 26043989886, 26319451067, 26594192744, 26868214917, 27141517585,
  27414100749, 27685964410, 27957108565, 28227533216, 28497238362, 28766224004, 29034490141, 29302036773, 29568863901, 29834971525,
  30100359643, 30365028256, 30628977364, 30892206966, 31154717063, 31416507655, 31677578741, 31937930322, 32197562397, 32456474967,
  32714668030, 32972141587, 33228895638, 33484930183, 33740245222, 33994840755, 34248716781, 34501873301, 34754310315, 35006027821,
  35257025820, 35507304313, 35756863299, 36005702778, 36253822749, 36501223213, 36747904170, 36993865621, 37239107563, 37483629998,
  37727432925, 37970516345, 38212880257, 38454524662, 38695449559, 38935654949, 39175140831, 39413907207, 39651954074, 39889281434,
  40125889287, 40361777632, 40596946470, 40831395801, 41065125625, 41298135942, 41530426752, 41761998056, 41992849852, 42222982142,
  42452394926, 42681088203, 42909061974, 43136316240, 43362851000, 43588666254, 43813762003, 44038138247, 44261794988, 44484732223,
  44706949954, 44928448181, 45149226904, 45369286123, 45588625839, 45807246052, 46025146763, 46242327971, 46458789678, 46674531882,
  46889554584, 47103857785, 47317441485, 47530305684, 47742450382, 47953875580, 48164581277, 48374567474, 48583834171, 48792381369,
  49000209068, 49207317267, 49413705966, 49619375166, 49824324867, 50028555069, 50232065772, 50434856975, 50636928679, 50838280884,
  51038913590, 51238826798, 51438020505, 51636494713, 51834249421, 52031284630, 52227600339, 52423196547, 52618073255, 52812230462,
  53005668168, 53198386373, 53390385076, 53581664278, 53772223977, 53962064173, 54151184866, 54339586055, 54527267740, 54714229921,
  54900472597, 55085995767, 55270799431, 55454883588, 55638248238, 55820893381, 56002819017, 56184025143, 56364511760, 56544278867,
  56723326463, 56901654548, 57079263122, 57256152184, 57432321733, 57607771769, 57782502292, 57956513300, 58129804794, 58302376773,
  58474229237, 58645362184, 58815775615, 58985469529, 59154443926, 59322698806, 59490234168, 59657050012, 59823146337, 59988523144,
  60153180432, 60317118202, 60480336453, 60642835185, 60804614399, 60965674094, 61126014270, 61285634927, 61444536066, 61602717687,
  61760179790, 61916922376, 62072945445, 62228248998, 62382833035, 62536697556, 62689842563, 62842268056, 62993974035, 63144960502,
  63295227458, 63444774903, 63593602838, 63741711265, 63889100184, 64035769597, 64181719504, 64326949907, 64471460808, 64615252207,
  64758324106, 64900676507, 65042309410, 65183222818, 65323416731, 65462891152, 65601646081, 65739681522, 65876997474, 66013593939,
  66149470919, 66284628416, 66419066431, 66552784965, 66685784020, 66818063598, 66949623699, 67080464325, 67210585477, 67339987157,
  67468669365, 67596632102, 67723875369, 67850399167, 67976203496, 68101288357, 68225653749, 68349299674, 68472226130, 68594433117,
  68715920635, 68836688684, 68956737262, 69076066369, 69194676004, 69312566165, 69429736851, 69546188060, 69661919790, 69776932040,
  69891224808, 70004798091, 70117651887, 70229786194, 70341201009, 70451896329, 70561872152, 70671128475, 70779665295, 70887482609,
  70994580415, 71100958707, 71206617484, 71311556742, 71415776478, 71519276689, 71622057371, 71724118521, 71825460136, 71926082212,
  72025984747, 72125167737, 72223631179, 72321375070, 72418399407, 72514704187, 72610289408, 72705155066, 72799301159, 72892727685,
  72985434641, 73077422026, 73168689837, 73259238073, 73349066732, 73438175812, 73526565312, 73614235232, 73701185570, 73787416326,
  73872927500, 73957719092, 74041791101, 74125143528, 74207776374, 74289689639, 74370883325, 74451357434, 74531111966, 74610146924,
  74688462311, 74766058128, 74842934379, 74919091067, 74994528195, 75069245767, 75143243786, 75216522257, 75289081185, 75360920574,
  75432040429, 75502440756, 75572121560, 75641082847, 75709324622, 75776846893, 75843649665, 75909732946, 75975096742, 76039741061,
  76103665909, 76166871294, 76229357224, 76291123706, 76352170749, 76412498360, 76472106547, 76530995318, 76589164682, 76646614646,
  76703345218, 76759356407, 76814648220, 76869220666, 76923073752, 76976207485, 77028621873, 77080316924, 77131292644, 77181549039,
  77231086116, 77279903881, 77328002339, 77375381495, 77422041353, 77467981917, 77513203190, 77557705175, 77601487874, 77644551287,
  77686895414, 77728520254, 77769425805, 77809612064, 77849079026, 77887826686, 77925855036, 77963164068, 77999753772, 78035624135,
  78070775144, 78105206784, 78138919038, 78171911889, 78204185318, 78235739306, 78266573833, 78296688877, 78326084417, 78354760432,
  78382716899, 78409953795, 78436471099, 78462268787, 78487346838, 78511705229, 78535343938, 78558262944, 78580462226, 78601941763,
  78622701535, 78642741523, 78662061708, 78680662072, 78698542598, 78715703271, 78732144075, 78747864996, 78762866022, 78777147140,
  78790708340, 78803549612, 78815670948, 78827072341, 78837753785, 78847715276, 78856956811, 78865478388, 78873280007, 78880361669,
  78886723376, 78892365132, 78897286944, 78901488818, 78904970763, 78907732789, 78909774907, 78911097131, 78911699476, 78911581957,
  78910744593, 78909187402, 78906910405, 78903913624, 78900197082, 78895760804, 78890604815, 78884729143, 78878133815, 78870818862,
  78862784313, 78854030201, 78844556558, 78834363417, 78823450813, 78811818782, 78799467359, 78786396581, 78772606486, 78758097112,
  78742868497, 78726920681, 78710253703, 78692867602, 78674762418, 78655938192, 78636394963, 78616132771, 78595151655, 78573451655,
  78551032810, 78527895157, 78504038736, 78479463583, 78454169735, 78428157226, 78401426091, 78373976363, 78345808073, 78316921251,
  78287315925, 78256992122, 78225949867, 78194189182, 78161710087, 78128512600, 78094596735, 78059962506, 78024609921, 77988538986,
  77951749704, 77914242073, 77876016089, 77837071743, 77797409022, 77757027907, 77715928377, 77674110403, 77631573952, 77588318986,
  77544345459, 77499653321, 77454242514, 77408112972, 77361264625, 77313697392, 77265411184, 77216405905, 77166681448, 77116237697,
  77065074526, 77013191798, 76960589364, 76907267062, 76853224718, 76798462144, 76742979135, 76686775471, 76629850913, 76572205242,
  76513838255, 76454749768, 76394939612, 76334407635, 76273153700, 76211177691, 76148479503, 76085059045, 76020916241, 75956051028,
  75890463359, 75824153198, 75757120523, 75689365324, 75620887603, 75551687373, 75481764660, 75411119499, 75339751938, 75267662033,
  75194849850, 75121315465, 75047058964, 74972080440, 74896379995, 74819957739, 74742813789, 74664948270, 74586361314, 74507053060,
  74427023650, 74346273238, 74264801978, 74182610032, 74099697564, 74016064745, 73931711750, 73846638756, 73760845945, 73674333506,
  73587101642, 73499150555, 73410480451, 73321091535, 73230984013, 73140158091, 73048613976, 72956351872, 72863371989, 72769674535,
  72675259715, 72580127734, 72484278792, 72387713087, 72290430814, 72192432164, 72093717324, 71994286477, 71894139801, 71793277470,
  71691699652, 71589406509, 71486398197, 71382674867, 71278236663, 71173083726, 71067216186, 70960634165, 70853337778, 70745327128,
  70636602311, 70527163412, 70417010504, 70306143651, 70194562904, 70082268304, 69969259877, 69855537639, 69741101589, 69625951716,
  69510087995, 69393510382, 69276218820, 69158213235, 69039493533, 68920059609, 68799911333, 68679048561, 68557471126, 68435178842,
  68312171502, 68188448877, 68064010716, 67938856743, 67812986658, 67686400135, 67559096822, 67431076340, 67302338280, 67172882204,
  67042707644, 66911814101, 66780201041, 66647867894, 66514814053, 66381038875, 66246541674, 66111321724, 65975378254, 65838710446,
  65701317435, 65563198304, 65424352082, 65284777741, 65144474192, 65003440279, 64861674783, 64719176406, 64575943774, 64431975428,
  64287269816, 64141825287, 63995640081, 63848712315, 63701039973, 63552620885, 63403452707, 63253532885, 63102863541, 62951446842,
  62799284838, 62646379415, 62492732505, 62338346004, 62183222491, 62027363184, 61870769910, 61713444458, 61555388580, 61396603991,
  61237092369, 61076855353, 60915894546, 60754211467, 60591807645, 60428684570, 60264843695, 60100286434, 59935014164, 59769028175,
  59602329769, 59434920208, 59266800717, 59097972481, 58928436596, 58758194172, 58587246277, 58415593940, 58243238153, 58070179866,
  57896419989, 57721959393, 57546798854, 57370939162, 57194381066, 57017125273, 56839172449, 56660523218, 56481178837, 56301141079,
  56120410307, 55938986959, 55756871311, 55574063594, 55390564115, 55206373014, 55021490386, 54835917011, 54649652885, 54462697956,
  54275052124, 54086715241, 53897687109, 53707967479, 53517556187, 53326452881, 53134657157, 52942168559, 52748986716, 52555111061,
  52360540972, 52165275915, 51969315152, 51772658329, 51575304734, 51377253443, 51178503472, 50979053772, 50778903227, 50578050818,
  50376495294, 50174235336, 49971269553, 49767596482, 49563214757, 49358122761, 49152318800, 48945801097, 48738568057, 48530617874,
  48321948251, 48112557222, 47902442632, 47691602057, 47480033290, 47267733680, 47054700867, 46840931938, 46626424164, 46411174618,
  46195180232, 45978437844, 45760944125, 45542695578, 45323688587, 45103919381, 44883384032, 44662078457, 44439998358, 44217139437,
  43993497005, 43769066164, 43543841795, 43317818545, 43090990806, 42863352709, 42634898094, 42405620499, 42175513133, 41944568938,
  41712780357, 41480139417, 41246637690, 41012266247, 40777015606, 40540875681, 40303835703, 40065884173, 39827008675, 39587195801,
  39346431001, 39104698379, 38861980448, 38618257767, 38373508491, 38127707711, 37880825728, 37633468098, 37385642742, 37137336281,
  36888529730, 36639231032, 36389437305, 36139239245, 35888462551, 35637187510, 35385411109, 35133130296, 34880341974, 34627043008,
  34373230214, 34118900367, 33864044291, 33608664574, 33352757847, 33096320694, 32839349647, 32581841186, 32323785550, 32065185310,
  31806036786, 31546336253, 31286079901, 31025257409, 30763871336, 30501917718, 30239392499, 29976291571, 29712610759, 29448345820,
  29183492437, 28918039295, 28651988870, 28385336622, 28118077932, 27850208100, 27581722345, 27312703573, 27043220162, 26773090774,
  26502325021, 26230902624, 25958818082, 25686081182, 25412670838, 25138581256, 24863901552, 24588530534, 24312462021, 24035689737,
  23758207244, 23480007987, 23201085288, 22921449445, 22641076296, 22359958718, 22078089397, 21795478886, 21512101506, 21227949467,
  20943033477, 20657326598, 20370878022, 20083640891, 19795586950, 19506707193, 19216992342, 18926432900, 18635039979, 18342782667,
  18049650682, 17755633484, 17460720192, 17164922118, 16868205247, 16570557724, 16271967360, 15972455897, 15671994184, 15370516840,
  15068064412, 14764610428, 14460117773, 14154612306, 13848033867, 13540417880, 13231689950, 12921871277, 12610933070, 12298854507,
  11985619676, 11671204306, 11355582919, 11038736617, 10720641766, 10401273867, 10080609195, 9758615439, 9435288563, 9110573236,
  8784437629, 8456848183, 8127769164, 7797162380, 7464988049, 7131202616, 6795760656, 6458612830, 6119717692, 5779003378,
  5436408089, 5091864798, 4745299982, 4396632952, 4045775281, 3692628411, 3337086779, 2979019292, 2618284984, 2254721752,
  1888140012, 1518317242, 1144981782, 767801853, 386356990, 0]

private def c170_m0 : List Nat :=
[0, 285989663, 571374246, 856153684, 1140327914, 1423896871, 1706860491, 1989218710, 2270971465, 2552118693,
  2832660330, 3112596314, 3391926582, 3670651071, 3948769719, 4226282463, 4503189242, 4779489994, 5055184657, 5330273170,
  5604755472, 5878631502, 6151901199, 6424564503, 6696621353, 6968071689, 7238915452, 7509152581, 7778783017, 8047806701,
  8316223574, 8584033577, 8851236651, 9117832738, 9383821780, 9649203719, 9913978497, 10178146057, 10441706341, 10704659292,
  10967004854, 11228742970, 11489873583, 11750396637, 12010312077, 12269619847, 12528319891, 12786412154, 13043896581, 13300773117,
  13557041707, 13812702298, 14067754835, 14322199264, 14576035532, 14829263586, 15081883372, 15333894837, 15585297929, 15836092595,
  16086278783, 16335856440, 16584825515, 16833185957, 17080937714, 17328080735, 17574614969, 17820540366, 18065856875, 18310564446,
  18554663029, 18798152574, 19041033032, 19283304353, 19524966488, 19766019389, 20006463006, 20246297292, 20485522197, 20724137674,
  20962143675, 21199540153, 21436327059, 21672504347, 21908071969, 22143029879, 22377378030, 22611116375, 22844244868, 23076763463,
  23308672113, 23539970773, 23770659397, 24000737940, 24230206356, 24459064600, 24687312627, 24914950391, 25141977848, 25368394953,
  25594201662, 25819397930, 26043983713, 26267958967, 26491323648, 26714077711, 26936221113, 27157753811, 27378675761, 27598986919,
  27818687243, 28037776689, 28256255214, 28474122776, 28691379332, 28908024839, 29124059255, 29339482538, 29554294646, 29768495537,
  29982085169, 30195063501, 30407430491, 30619186098, 30830330281, 31040862999, 31250784211, 31460093877, 31668791957, 31876878410,
  32084353196, 32291216276, 32497467610, 32703107159, 32908134883, 33112550744, 33316354703, 33519546721, 33722126760, 33924094782,
  34125450749, 34326194624, 34526326369, 34725845948, 34924753323, 35123048458, 35320731316, 35517801862, 35714260059, 35910105873,
  36105339267, 36299960207, 36493968659, 36687364587, 36880147958, 37072318738, 37263876893, 37454822391, 37645155198, 37834875282,
  38023982610, 38212477150, 38400358871, 38587627742, 38774283731, 38960326808, 39145756942, 39330574104, 39514778263, 39698369391,
  39881347458, 40063712436, 40245464297, 40426603012, 40607128554, 40787040896, 40966340011, 41145025873, 41323098455, 41500557732,
  41677403678, 41853636268, 42029255477, 42204261281, 42378653656, 42552432579, 42725598026, 42898149975, 43070088403, 43241413287,
  43412124607, 43582222340, 43751706466, 43920576964, 44088833814, 44256476996, 44423506491, 44589922279, 44755724341, 44920912659,
  45085487215, 45249447991, 45412794969, 45575528133, 45737647466, 45899152951, 46060044572, 46220322314, 46379986161, 46539036097,
  46697472109, 46855294181, 47012502299, 47169096450, 47325076619, 47480442794, 47635194961, 47789333107, 47942857220, 48095767287,
  48248063296, 48399745235, 48550813093, 48701266858, 48851106519, 49000332064, 49148943483, 49296940765, 49444323899, 49591092875,
  49737247682, 49882788310, 50027714749, 50172026988, 50315725017, 50458808827, 50601278407, 50743133747, 50884374837, 51025001668,
  51165014228, 51304412508, 51443196497, 51581366185, 51718921561, 51855862615, 51992189335, 52127901711, 52262999730, 52397483382,
  52531352654, 52664607533, 52797248007, 52929274063, 53060685687, 53191482864, 53321665580, 53451233820, 53580187568, 53708526808,
  53836251522, 53963361692, 54089857300, 54215738328, 54341004756, 54465656565, 54589693736, 54713116248, 54835924082, 54958117217,
  55079695633, 55200659310, 55321008228, 55440742367, 55559861706, 55678366226, 55796255907, 55913530729, 56030190673, 56146235721,
  56261665853, 56376481051, 56490681298, 56604266575, 56717236866, 56829592154, 56941332424, 57052457659, 57162967845, 57272862967,
  57382143012, 57490807967, 57598857819, 57706292556, 57813112168, 57919316644, 58024905974, 58129880150, 58234239163, 58337983007,
  58441111675, 58543625161, 58645523460, 58746806569, 58847474484, 58947527203, 59046964724, 59145787048, 59243994174, 59341586104,
  59438562840, 59534924386, 59630670745, 59725801922, 59820317923, 59914218755, 60007504426, 60100174944, 60192230319, 60283670561,
  60374495682, 60464705694, 60554300611, 60643280447, 60731645216, 60819394935, 60906529621, 60993049291, 61078953964, 61164243660,
  61248918399, 61332978202, 61416423092, 61499253091, 61581468223, 61663068513, 61744053986, 61824424668, 61904180586, 61983321767,
  62061848240, 62139760034, 62217057179, 62293739705, 62369807644, 62445261027, 62520099887, 62594324257, 62667934171, 62740929663,
  62813310769, 62885077523, 62956229961, 63026768120, 63096692037, 63166001748, 63234697291, 63302778704, 63370246025, 63437099293,
  63503338546, 63568963823, 63633975162, 63698372603, 63762156185, 63825325946, 63887881926, 63949824164, 64011152699, 64071867569,
  64131968813, 64191456470, 64250330577, 64308591172, 64366238292, 64423271974, 64479692254, 64535499168, 64590692751, 64645273038,
  64699240062, 64752593856, 64805334452, 64857461881, 64908976173, 64959877357, 65010165461, 65059840512, 65108902535, 65157351554,
  65205187591, 65252410668, 65299020804, 65345018017, 65390402323, 65435173736, 65479332268, 65522877929, 65565810727, 65608130668,
  65649837755, 65690931989, 65731413369, 65771281890, 65810537544, 65849180322, 65887210210, 65924627191, 65961431246, 65997622351,
  66033200479, 66068165599, 66102517676, 66136256671, 66169382540, 66201895235, 66233794703, 66265080886, 66295753720, 66325813137,
  66355259061, 66384091412, 66412310102, 66439915036, 66466906113, 66493283224, 66519046251, 66544195068, 66568729538, 66592649535,
  66615954942, 66638645652, 66660721572, 66682182616, 66703028708, 66723259778, 66742875766, 66761876620, 66780262295, 66798032753,
  66815187966, 66831727911, 66847652573, 66862961944, 66877656023, 66891734815, 66905198333, 66918046595, 66930279626, 66941897457,
  66952900125, 66963287672, 66973060146, 66982217601, 66990760098, 66998687703, 67006000486, 67012698522, 67018781892, 67024250680,
  67029104976, 67033344874, 67036970471, 67039981869, 67042379174, 67044162495, 67045331946, 67045887644, 67045829708, 67045158263,
  67043873435, 67041975355, 67039464155, 67036339971, 67032602940, 67028253206, 67023290911, 67017716200, 67011529221, 67004730123,
  66997319056, 66989296174, 66980661631, 66971415582, 66961558185, 66951089598, 66940009979, 66928319489, 66916018289, 66903106540,
  66889584403, 66875452041, 66860709616, 66845357291, 66829395228, 66812823589, 66795642535, 66777852228, 66759452828, 66740444495,
  66720827388, 66700601665, 66679767483, 66658324997, 66636274360, 66613615725, 66590349242, 66566475059, 66541993323, 66516904182,
  66491207786, 66464904282, 66437993814, 66410476524, 66382352550, 66353622026, 66324285082, 66294341845, 66263792440, 66232636988,
  66200875606, 66168508405, 66135535492, 66101956969, 66067772932, 66032983472, 65997588675, 65961588621, 65924983384, 65887773032,
  65849957627, 65811537225, 65772511874, 65732881617, 65692646490, 65651806524, 65610361740, 65568312153, 65525657770, 65482398588,
  65438534596, 65394065776, 65348992100, 65303313530, 65257030020, 65210141512, 65162647940, 65114549227, 65065845286, 65016536018,
  64966621314, 64916101053, 64864975102, 64813243316, 64760905537, 64707961593, 64654411300, 64600254460, 64545490860, 64490120273,
  64434142457, 64377557153, 64320364088, 64262562971, 64204153494, 64145135332, 64085508140, 64025271556, 63964425197, 63902968659,
  63840901520, 63778223333, 63714933631, 63651031922, 63586517689, 63521390389, 63455649454, 63389294287, 63322324261, 63254738720,
  63186536976, 63117718307, 63048281957, 62978227130, 62907552993, 62836258671, 62764343244, 62691805746, 62618645159, 62544860413,
  62470450379, 62395413864, 62319749607, 62243456271, 62166532434, 62088976579, 62010787081, 61931962182, 61852503339, 61772411989,
  61691689913, 61610339043, 61528360743, 61445756358, 61362527190, 61278674548, 61194199721, 61109103981, 61023388580, 60937054726,
  60850103635, 60762536503, 60674354509, 60585558811, 60496150524, 60406130716, 60315500490, 60224260986, 60132413214, 60039958140,
  59946896819, 59853230262, 59758959487, 59664085634, 59568609626, 59472532339, 59375854658, 59278577507, 59180701732, 59082228161,
  58983157601, 58883490840, 58783228648, 58682371804, 58580921068, 58478877149, 58376240738, 58273012536, 58169193224, 58064783526,
  57959784082, 57854195418, 57748018104, 57641252687, 57533900247, 57425960831, 57317434958, 57208323127, 57098625815, 56988343479,
  56877476554, 56766025454, 56653990572, 56541372244, 56428170820, 56314386627, 56200019971, 56085071136, 55969540382, 55853427912,
  55736733941, 55619458662, 55501602246, 55383164839, 55264146525, 55144547404, 55024367552, 54903607020, 54782265835, 54660343998,
  54537841487, 54414758253, 54291094181, 54166849172, 54042023101, 53916615815, 53790627136, 53664056857, 53536905262, 53409173034,
  53280859786, 53151965189, 53022488798, 52892430136, 52761788789, 52630564219, 52498755859, 52366363668, 52233387011, 52099825219,
  51965677592, 51830943394, 51695621857, 51559712176, 51423213612, 51286125289, 51148446294, 51010175675, 50871312549, 50731855887,
  50591804619, 50451157746, 50309914115, 50168072869, 50025632881, 49882592864, 49738951486, 49594707368, 49449859083, 49304405278,
  49158344425, 49011674946, 48864395209, 48716503528, 48567998293, 48418877704, 48269139901, 48118782964, 47967805112, 47816204401,
  47663978516, 47511125394, 47357642826, 47203528400, 47048779869, 46893394645, 46737370365, 46580704240, 46423393623, 46265435713,
  46106827603, 45947566309, 45787648722, 45627071601, 45465831612, 45303925302, 45141349094, 44978099292, 44814172032, 44649563447,
  44484269369, 44318285466, 44151607233, 43984229982, 43816148827, 43647358677, 43477854213, 43307629879, 43136679863, 42964998140,
  42792578299, 42619413602, 42445496954, 42270820869, 42095377430, 41919158242, 41742154380, 41564356348, 41385753931, 41206336142,
  41026091101, 40845005876, 40663066293, 40480256652, 40296559373, 40111954462, 39926417858, 39740493453, 39554179507, 39367535859,
  39180589755, 38993246774, 38805505113, 38617358683, 38428809909, 38239856932, 38050497872, 37860730828, 37670549493, 37479956318,
  37288949342, 37097526584, 36905686042, 36713421170, 36520725339, 36327605591, 36134069053, 35940095114, 35745676915, 35550831003,
  35355550487, 35159837906, 34963714949, 34767145841, 34570123438, 34372650232, 34174733650, 33976361487, 33777531313, 33578240660,
  33378487050, 33178267963, 32977585954, 32776438473, 32574817767, 32372721180, 32170151300, 31967105439, 31763591516, 31559596150,
  31355100353, 31150112065, 30944628401, 30738740055, 30532272723, 30325306688, 30117838935, 29909866409, 29701386011, 29492394600,
  29282888991, 29072865955, 28862316314, 28651242651, 28439641595, 28227509725, 28014843571, 27801639609, 27587888074, 27373591534,
  27158746304, 26943348655, 26727394774, 26510874336, 26293789896, 26076137485, 25857913044, 25639112460, 25419731553, 25199766075,
  24979211706, 24758057127, 24536304806, 24313950200, 24090988685, 23867415556, 23643226026, 23418502996, 23193314839, 22967480211,
  22741008718, 22513880075, 22286088777, 22057644604, 21828526462, 21598728550, 21368339980, 21137259551, 20905481076, 20672998272,
  20439804694, 20205893779, 19971258842, 19735910172, 19499823599, 19262991993, 19025408029, 18787082252, 18547988974, 18308120395,
  18067487214, 17826062483, 17583895384, 17340939048, 17097165208, 16852564848, 16607128678, 16360847189, 16113731479, 15865750624,
  15616894329, 15367152039, 15116512860, 14864988088, 14612543693, 14359167803, 14104848212, 13849606645, 13593413934, 13336204676,
  13078019401, 12818831614, 12558604179, 12297362933, 12035047692, 11771693855, 11507227000, 11241668301, 10974988937, 10707168055,
  10438189713, 10168029603, 9896662211, 9624068603, 9350225103, 9075107168, 8798691027, 8520944321, 8241862959, 7961391555,
  7679498218, 7396149324, 7111309067, 6824939175, 6536999783, 6247447243, 5956236026, 5663316682, 5368647638, 5072156890,
  4773782482, 4473457206, 4171107336, 3866651946, 3560002335, 3251059617, 2939717840, 2625845432, 2309300831, 1989921168,
  1667515833, 1341860874, 1012682481, 679645294, 342321685, 0]

private def c170_out : List Nat :=
[0, 281943956, 563288117, 844032459, 1124176958, 1403721589, 1682666329, 1961011154, 2238756039, 2515900961,
  2792445896, 3068390821, 3343735712, 3618480545, 3892625297, 4166169945, 4439114465, 4711458835, 4983203031, 5254347030,
  5524890809, 5794834345, 6064177616, 6332920599, 6601063271, 6868605610, 7135547594, 7401889200, 7667630406, 7932771190,
  8197311530, 8461251404, 8724590790, 8987329667, 9249468013, 9511005806, 9771943025, 10032279649, 10292015656, 10551151025,
  10809685735, 11067619766, 11324953096, 11581685705, 11837817572, 12093348677, 12348278999, 12602608518, 12856337214, 13109465066,
  13361992055, 13613918161, 13865243363, 14115967643, 14366090980, 14615613356, 14864534750, 15112855144, 15360574518, 15607692854,
  15854210132, 16100126334, 16345441440, 16590155432, 16834268292, 17077780001, 17320690541, 17562999893, 17804708039, 18045814961,
  18286320642, 18526225063, 18765528206, 19004230054, 19242330589, 19479829793, 19716727649, 19953024140, 20188719248, 20423812956,
  20658305246, 20892196102, 21125485506, 21358173442, 21590259892, 21821744840, 22052628269, 22282910162, 22512590502, 22741669272,
  22970146456, 23198022037, 23425295998, 23651968323, 23878038995, 24103507998, 24328375315, 24552640929, 24776304824, 24999366983,
  25221827389, 25443686026, 25664942878, 25885597927, 26105651158, 26325102553, 26543952096, 26762199770, 26979845559, 27196889447,
  27413331416, 27629171450, 27844409533, 28059045647, 28273079777, 28486511905, 28699342016, 28911570092, 29123196117, 29334220075,
  29544641949, 29754461723, 29963679380, 30172294904, 30380308278, 30587719486, 30794528512, 31000735339, 31206339951, 31411342332,
  31615742466, 31819540337, 32022735929, 32225329226, 32427320212, 32628708872, 32829495189, 33029679148, 33229260734, 33428239931,
  33626616723, 33824391095, 34021563033, 34218132521, 34414099544, 34609464087, 34804226135, 34998385674, 35191942689, 35384897166,
  35577249091, 35768998450, 35960145228, 36150689412, 36340630988, 36529969943, 36718706263, 36906839935, 37094370946, 37281299284,
  37467624935, 37653347887, 37838468128, 38022985645, 38206900426, 38390212460, 38572921735, 38755028240, 38936531963, 39117432893,
  39297731020, 39477426332, 39656518820, 39835008473, 40012895281, 40190179234, 40366860323, 40542938539, 40718413872, 40893286313,
  41067555854, 41241222486, 41414286200, 41586746989, 41758604845, 41929859760, 42100511727, 42270560739, 42440006789, 42608849870,
  42777089975, 42944727099, 43111761235, 43278192378, 43444020522, 43609245661, 43773867790, 43937886905, 44101303001, 44264116073,
  44426326117, 44587933128, 44748937103, 44909338039, 45069135931, 45228330777, 45386922573, 45544911316, 45702297003, 45859079632,
  46015259201, 46170835707, 46325809148, 46480179522, 46633946827, 46787111062, 46939672224, 47091630313, 47242985327, 47393737265,
  47543886125, 47693431907, 47842374609, 47990714231, 48138450772, 48285584230, 48432114605, 48578041896, 48723366103, 48868087224,
  49012205259, 49155720206, 49298632065, 49440940835, 49582646515, 49723749103, 49864248598, 50004144999, 50143438304, 50282128511,
  50420215619, 50557699625, 50694580526, 50830858320, 50966533004, 51101604575, 51236073029, 51369938362, 51503200570, 51635859648,
  51767915590, 51899368391, 52030218045, 52160464545, 52290107884, 52419148053, 52547585044, 52675418848, 52802649454, 52929276851,
  53055301028, 53180721972, 53305539670, 53429754109, 53553365274, 53676373151, 53798777725, 53920578981, 54041776903, 54162371475,
  54282362681, 54401750505, 54520534930, 54638715940, 54756293518, 54873267648, 54989638314, 55105405499, 55220569187, 55335129362,
  55449086008, 55562439109, 55675188650, 55787334615, 55898876990, 56009815760, 56120150911, 56229882429, 56339010301, 56447534514,
  56555455056, 56662771914, 56769485078, 56875594536, 56981100278, 57086002295, 57190300577, 57293995116, 57397085904, 57499572934,
  57601456199, 57702735694, 57803411413, 57903483351, 58002951505, 58101815872, 58200076450, 58297733237, 58394786233, 58491235437,
  58587080850, 58682322473, 58776960309, 58870994361, 58964424633, 59057251129, 59149473855, 59241092817, 59332108023, 59422519479,
  59512327195, 59601531180, 59690131444, 59778127998, 59865520854, 59952310024, 60038495521, 60124077360, 60209055555, 60293430122,
  60377201077, 60460368437, 60542932219, 60624892442, 60706249125, 60787002288, 60867151951, 60946698135, 61025640862, 61103980154,
  61181716034, 61258848525, 61335377652, 61411303439, 61486625912, 61561345096, 61635461018, 61708973705, 61781883183, 61854189481,
  61925892627, 61996992649, 62067489576, 62137383438, 62206674264, 62275362084, 62343446928, 62410928827, 62477807810, 62544083909,
  62609757154, 62674827576, 62739295206, 62803160074, 62866422211, 62929081648, 62991138415, 63052592543, 63113444061, 63173693000,
  63233339389, 63292383257, 63350824633, 63408663545, 63465900021, 63522534089, 63578565775, 63633995105, 63688822104, 63743046796,
  63796669205, 63849689354, 63902107265, 63953922958, 64005136453, 64055747768, 64105756920, 64155163925, 64203968798, 64252171552,
  64299772198, 64346770746, 64393167204, 64438961579, 64484153875, 64528744095, 64572732239, 64616118306, 64658902291, 64701084189,
  64742663991, 64783641685, 64824017258, 64863790693, 64902961970, 64941531066, 64979497956, 65016862610, 65053624996, 65089785078,
  65125342815, 65160298164, 65194651076, 65228401499, 65261549376, 65294094646, 65326037242, 65357377093, 65388114122, 65418248246,
  65447779376, 65476707418, 65505032271, 65532753826, 65559871967, 65586386571, 65612297506, 65637604632, 65662307798, 65686406863,
  65709901695, 65732792173, 65755078188, 65776759640, 65797836436, 65818308492, 65838175731, 65857438085, 65876095494, 65894147904,
  65911595269, 65928437550, 65944674715, 65960306740, 65975333606, 65989755302, 66003571822, 66016783168, 66029389347, 66041390372,
  66052786261, 66063577039, 66073762736, 66083343388, 66092319037, 66100689730, 66108455519, 66115616460, 66122172614, 66128124047,
  66133470830, 66138213037, 66142350746, 66145884039, 66148813003, 66151137727, 66152858305, 66153974834, 66154487413, 66154396147,
  66153701142, 66152402508, 66150500357, 66147994804, 66144885966, 66141173965, 66136858924, 66131940966, 66126420218, 66120296808,
  66113570866, 66106242523, 66098311912, 66089779168, 66080644426, 66070907823, 66060569497, 66049629585, 66038088227, 66025945562,
  66013201731, 65999856873, 65985911129, 65971364639, 65956217544, 65940469983, 65924122096, 65907174021, 65889625897, 65871477862,
  65852730051, 65833382601, 65813435645, 65792889316, 65771743746, 65749999063, 65727655396, 65704712870, 65681171609, 65657031737,
  65632293382, 65606956669, 65581021719, 65554488651, 65527357579, 65499628614, 65471301864, 65442377432, 65412855421, 65382735928,
  65352019047, 65320704866, 65288793469, 65256284934, 65223179334, 65189476737, 65155177206, 65120280798, 65084787563, 65048697546,
  65012010785, 64974727313, 64936847155, 64898370330, 64859296851, 64819626725, 64779359951, 64738496520, 64697036415, 64654979610,
  64612326071, 64569075756, 64525228614, 64480784583, 64435743593, 64390105564, 64343870406, 64297038018, 64249608289, 64201581098,
  64152956313, 64103733789, 64053913369, 64003494884, 63952478153, 63900862982, 63848649162, 63795836472, 63742424676, 63688413523,
  63633802748, 63578592069, 63522781189, 63466369794, 63409357553, 63351744117, 63293529118, 63234712171, 63175292869, 63115270786,
  63054645475, 62993416468, 62931583273, 62869145375, 62806102234, 62742453285, 62678197935, 62613335565, 62547865526, 62481787137,
  62415099688, 62347802434, 62279894595, 62211375353, 62142243852, 62072499194, 62002140436, 61931166589, 61859576613, 61787369414,
  61714543841, 61641098678, 61567032641, 61492344371, 61417032422, 61341095256, 61264531224, 61187338546, 61109518639, 61031072902,
  60952003076, 60872311053, 60791998158, 60711065699, 60629514939, 60547347148, 60464563579, 60381165464, 60297154019, 60212530415,
  60127295830, 60041451424, 59954998338, 59867937695, 59780270573, 59691998005, 59603121058, 59513640836, 59423558314, 59332874422,
  59241590182, 59149706569, 59057224567, 58964145281, 58870469601, 58776198369, 58681332436, 58585872692, 58489819950, 58393175004,
  58295938629, 58198111581, 58099694597, 58000688423, 57901093787, 57800911367, 57700141822, 57598785821, 57496844013, 57394317092,
  57291205667, 57187510233, 57083231328, 56978369470, 56872925708, 56766900059, 56660293013, 56553105038, 56445336582, 56336988072,
  56228059915, 56118552495, 56008466176, 55897801266, 55786558086, 55674736935, 55562338090, 55449361807, 55335808318, 55221677799,
  55106970437, 54991686398, 54875825825, 54759388837, 54642375493, 54524785865, 54406620001, 54287877927, 54168559643, 54048665125,
  53928194323, 53807147164, 53685523507, 53563323227, 53440546174, 53317192170, 53193261011, 53068752466, 52943666794, 52818004653,
  52691765632, 52564949377, 52437555419, 52309583258, 52181032454, 52051902447, 51922192645, 51791902985, 51661032807, 51529581420,
  51397548100, 51264932090, 51131732597, 50997948794, 50863579920, 50728625076, 50593083326, 50456953697, 50320235284, 50182927035,
  50045027860, 49906536737, 49767452491, 49627774245, 49487500850, 49346630998, 49205163336, 49063096464, 48920428935, 48777159374,
  48633286234, 48488807915, 48343722766, 48198029080, 48051725228, 47904809389, 47757279684, 47609134172, 47460371053, 47310988365,
  47160983772, 47010355192, 46859100397, 46707216956, 46554702604, 46401554733, 46247770961, 46093348482, 45938284630, 45782576585,
  45626221423, 45469216141, 45311557612, 45153242576, 44994267683, 44834629462, 44674324318, 44513348537, 44351698238, 44189369537,
  44026358249, 43862660024, 43698270341, 43533184494, 43367397581, 43200904494, 43033699897, 42865778219, 42697133630, 42527760090,
  42357651171, 42186800119, 42015199823, 41842842781, 41669721060, 41495826250, 41321149410, 41145681028, 40969410874, 40792327945,
  40614420346, 40435675130, 40256078109, 40075613567, 39894263908, 39712009124, 39528825140, 39345253355, 39161292029, 38977001001,
  38792407517, 38607417155, 38422028113, 38236234303, 38050038149, 37863437792, 37676431351, 37489016927, 37301188211, 37112947655,
  36924293299, 36735223160, 36545735237, 36355822985, 36165479774, 35974712646, 35783528728, 35591907409, 35399841830, 35207348538,
  35014420642, 34821060680, 34627290343, 34433073855, 34238404072, 34043283486, 33847719524, 33651699981, 33455222427, 33258284394,
  33060883404, 32863016937, 32664687547, 32465892686, 32266624600, 32066880633, 31866663373, 31665970131, 31464808828, 31263166081,
  31061022904, 30858387235, 30655256191, 30451720464, 30247605751, 30042992336, 29837877203, 29632257297, 29426129519, 29219490728,
  29012337739, 28804667323, 28596470301, 28387749258, 28178500822, 27968721572, 27758408037, 27547556695, 27336157779, 27124213858,
  26911721248, 26698676218, 26485074957, 26270907138, 26056175317, 25840875526, 25625003704, 25408555739, 25191527452, 24973914594,
  24755712845, 24536910885, 24317511184, 24097509198, 23876900303, 23655679794, 23433842884, 23211472474, 22988636937, 22765154928,
  22541036055, 22316260032, 22090821353, 21864729799, 21637964276, 21410518984, 21182483033, 20953755224, 20724329369, 20494199185,
  20263358227, 20031799932, 19799517614, 19566521564, 19332787611, 19098308624, 18863077279, 18627104122, 18390363464, 18152847505,
  17914566943, 17675494831, 17435680352, 17195076636, 16953655416, 16711407675, 16468324124, 16224395255, 15979632165, 15734003930,
  15487500255, 15240110585, 14991824025, 14742651872, 14492560096, 14241536825, 13989569854, 13736680907, 13482840815, 13227984177,
  12972151521, 12715316354, 12457441539, 12198552913, 11938590291, 11677589073, 11415474838, 11152268758, 10887942014, 10622473751,
  10355848028, 10088040537, 9819025765, 9548784776, 9277293895, 9004528579, 8730465058, 8455070971, 8178342229, 7900223444,
  7620682727, 7339686452, 7057198815, 6773181542, 6487594769, 6200394848, 5911536251, 5620969527, 5328653103, 5034514975,
  4738493187, 4440520531, 4140523281, 3838420511, 3534123520, 3227533421, 2918544263, 2607024475, 2292832494, 1975805450,
  1655752735, 1332450395, 1005624622, 674940055, 339969066, 0]

private def c171_out : List Nat :=
[0, 279742704, 558889520, 837440434, 1115395432, 1392754502, 1669517630, 1945684802, 2221256006, 2496231228,
  2770610455, 3044393674, 3317580872, 3590172036, 3862167153, 4133566210, 4404369194, 4674576093, 4944186893, 5213201582,
  5481620147, 5749442576, 6016668856, 6283298975, 6549332920, 6814770679, 7079612239, 7343857588, 7607506714, 7870559605,
  8133016249, 8394876634, 8656140748, 8916808578, 9176880114, 9436355343, 9695234253, 9953516833, 10211203071, 10468292956,
  10724786477, 10980683621, 11235984378, 11490688736, 11744796684, 11998308211, 12251223306, 12503541958, 12755264156, 13006389889,
  13256919146, 13506851916, 13756188189, 14004927954, 14253071201, 14500617919, 14747568097, 14993921725, 15239678793, 15484839291,
  15729403208, 15973370534, 16216741259, 16459515373, 16701692866, 16943273729, 17184257951, 17424645522, 17664436433, 17903630673,
  18142228233, 18380229104, 18617633275, 18854440738, 19090651482, 19326265498, 19561282777, 19795703309, 20029527084, 20262754093,
  20495384327, 20727417776, 20958854430, 21189694281, 21419937319, 21649583534, 21878632917, 22107085458, 22334941148, 22562199978,
  22788861938, 23014927018, 23240395209, 23465266501, 23689540884, 23913218349, 24136298885, 24358782484, 24580669135, 24801958828,
  25022651554, 25242747302, 25462246063, 25681147826, 25899452582, 26117160320, 26334271030, 26550784702, 26766701326, 26982020891,
  27196743387, 27410868804, 27624397132, 27837328360, 28049662478, 28261399475, 28472539341, 28683082066, 28893027639, 29102376049,
  29311127287, 29519281341, 29726838202, 29933797859, 30140160301, 30345925518, 30551093499, 30755664235, 30959637714, 31163013927,
  31365792863, 31567974512, 31769558863, 31970545907, 32170935633, 32370728031, 32569923091, 32768520803, 32966521158, 33163924145,
  33360729754, 33556937976, 33752548801, 33947562220, 34141978223, 34335796801, 34529017945, 34721641645, 34913667892, 35105096677,
  35295927992, 35486161827, 35675798174, 35864837025, 36053278371, 36241122203, 36428368514, 36615017296, 36801068540, 36986522240,
  37171378387, 37355636974, 37539297994, 37722361439, 37904827303, 38086695579, 38267966260, 38448639339, 38628714810, 38808192667,
  38987072904, 39165355516, 39343040496, 39520127839, 39696617540, 39872509594, 40047803995, 40222500739, 40396599821, 40570101237,
  40743004983, 40915311054, 41087019447, 41258130158, 41428643184, 41598558521, 41767876166, 41936596116, 42104718369, 42272242921,
  42439169771, 42605498916, 42771230354, 42936364083, 43100900102, 43264838409, 43428179003, 43590921882, 43753067045, 43914614492,
  44075564222, 44235916234, 44395670528, 44554827103, 44713385959, 44871347097, 45028710516, 45185476217, 45341644199, 45497214464,
  45652187012, 45806561843, 45960338958, 46113518358, 46266100044, 46418084017, 46569470277, 46720258826, 46870449665, 47020042794,
  47169038215, 47317435929, 47465235937, 47612438240, 47759042839, 47905049735, 48050458929, 48195270422, 48339484215, 48483100308,
  48626118701, 48768539395, 48910362391, 49051587688, 49192215286, 49332245185, 49471677384, 49610511882, 49748748679, 49886387772,
  50023429161, 50159872843, 50295718815, 50430967075, 50565617620, 50699670446, 50833125549, 50965982924, 51098242566, 51229904469,
  51360968627, 51491435033, 51621303679, 51750574557, 51879247657, 52007322970, 52134800484, 52261680188, 52387962069, 52513646115,
  52638732312, 52763220647, 52887111105, 53010403671, 53133098331, 53255195069, 53376693870, 53497594718, 53617897597, 53737602491,
  53856709383, 53975218258, 54093129100, 54210441892, 54327156619, 54443273265, 54558791814, 54673712250, 54788034558, 54901758723,
  55014884730, 55127412564, 55239342212, 55350673659, 55461406892, 55571541897, 55681078663, 55790017176, 55898357426, 56006099400,
  56113243089, 56219788482, 56325735569, 56431084341, 56535834790, 56639986908, 56743540688, 56846496123, 56948853207, 57050611935,
  57151772302, 57252334304, 57352297938, 57451663201, 57550430091, 57648598607, 57746168749, 57843140517, 57939513912, 58035288936,
  58130465592, 58225043882, 58319023811, 58412405383, 58505188604, 58597373480, 58688960018, 58779948226, 58870338112, 58960129686,
  59049322957, 59137917936, 59225914634, 59313313064, 59400113238, 59486315170, 59571918874, 59656924365, 59741331659, 59825140771,
  59908351719, 59990964520, 60072979193, 60154395756, 60235214228, 60315434629, 60395056980, 60474081302, 60552507617, 60630335947,
  60707566314, 60784198742, 60860233255, 60935669877, 61010508633, 61084749547, 61158392646, 61231437955, 61303885500, 61375735308,
  61446987406, 61517641821, 61587698580, 61657157711, 61726019241, 61794283199, 61861949612, 61929018508, 61995489916, 62061363863,
  62126640377, 62191319486, 62255401218, 62318885600, 62381772660, 62444062424, 62505754920, 62566850174, 62627348212, 62687249059,
  62746552741, 62805259282, 62863368706, 62920881037, 62977796297, 63034114508, 63089835691, 63144959866, 63199487053, 63253417270,
  63306750534, 63359486861, 63411626266, 63463168762, 63514114362, 63564463077, 63614214916, 63663369887, 63711927997, 63759889250,
  63807253648, 63854021193, 63900191883, 63945765715, 63990742684, 64035122782, 64078906000, 64122092325, 64164681742, 64206674233,
  64248069778, 64288868354, 64329069934, 64368674489, 64407681986, 64446092389, 64483905658, 64521121749, 64557740615, 64593762204,
  64629186460, 64664013323, 64698242728, 64731874605, 64764908879, 64797345470, 64829184292, 64860425253, 64891068255, 64921113194,
  64950559959, 64979408431, 65007658483, 65035309981, 65062362782, 65088816733, 65114671690, 65139927518, 65164584091, 65188641294,
  65212099022, 65234957180, 65257215680, 65278874442, 65299933393, 65320392469, 65340251612, 65359510771, 65378169904, 65396228974,
  65413687951, 65430546812, 65446805541, 65462464127, 65477522566, 65491980860, 65505839017, 65519097050, 65531754978, 65543812825,
  65555270621, 65566128401, 65576386206, 65586044082, 65595102079, 65603560252, 65611418661, 65618677370, 65625336447, 65631395963,
  65636855995, 65641716621, 65645977925, 65649639994, 65652702918, 65655166790, 65657031707, 65658297768, 65658965076, 65659033737,
  65658503858, 65657375550, 65655648925, 65653324101, 65650401195, 65646880326, 65642761615, 65638045185, 65632731160, 65626819665,
  65620310829, 65613204779, 65605501645, 65597201558, 65588304648, 65578811048, 65568720890, 65558034308, 65546751434, 65534872402,
  65522397345, 65509326397, 65495659691, 65481397359, 65466539534, 65451086347, 65435037929, 65418394410, 65401155919, 65383322584,
  65364894531, 65345871885, 65326254769, 65306043305, 65285237613, 65263837810, 65241844012, 65219256335, 65196074899, 65172299820,
  65147931211, 65122969182, 65097413839, 65071265285, 65044523619, 65017188936, 64989261330, 64960740890, 64931627700, 64901921841,
  64871623387, 64840732409, 64809248971, 64777173132, 64744504946, 64711244461, 64677391720, 64642946758, 64607909606, 64572280287,
  64536058818, 64499245210, 64461839467, 64423841588, 64385251563, 64346069374, 64306294996, 64265928395, 64224969530, 64183418349,
  64141274793, 64098538793, 64055210270, 64011289136, 63966775293, 63921668633, 63875969036, 63829676374, 63782790507, 63735311282,
  63687238535, 63638572091, 63589311760, 63539457341, 63489008618, 63437965363, 63386327334, 63334094272, 63281265906, 63227841948,
  63173822094, 63119206024, 63063993401, 63008183869, 62951777056, 62894772570, 62837169999, 62778968912, 62720168857, 62660769361,
  62600769927, 62540170036, 62478969144, 62417166682, 62354762054, 62291754636, 62228143776, 62163928792, 62099108969, 62033683561,
  61967651786, 61901012825, 61833765820, 61765909873, 61697444040, 61628367332, 61558678711, 61488377083, 61417461299, 61345930146,
  61273782344, 61201016536, 61127631283, 61053625051, 60978996199, 60903742955, 60827866714, 60751368850, 60674250721, 60596514026,
  60518160614, 60439191770, 60359608762, 60279412814, 60198605158, 60117187008, 60035159558, 59952523987, 59869281427, 59785433020,
  59700979889, 59615923139, 59530263856, 59444003083, 59357141817, 59269681090, 59181621971, 59092965401, 59003712276, 58913863584,
  58823420266, 58732383272, 58640753675, 58548532330, 58455720048, 58362317648, 58268325988, 58173745850, 58078577997, 57982823173,
  57886482103, 57789555493, 57692044061, 57593948504, 57495269471, 57396007591, 57296163505, 57195737834, 57094731242, 56993144311,
  56890977508, 56788231344, 56684906310, 56581003424, 56476522680, 56371464541, 56265829450, 56159617829, 56052830079, 55945466581,
  55837527695, 55729013760, 55619925059, 55510261889, 55400024525, 55289213221, 55177828208, 55065869697, 54953337839, 54840232801,
  54726554725, 54612303732, 54497479919, 54382083323, 54266113996, 54149571965, 54032457234, 53914769783, 53796509568, 53677676519,
  53558270543, 53438291480, 53317739186, 53196613491, 53074914199, 52952641088, 52829793909, 52706372899, 52582378693, 52457810863,
  52332669040, 52206952737, 52080661438, 51953794688, 51826351911, 51698332500, 51569736373, 51440562857, 51310811246, 51180480802,
  51049570753, 50918080294, 50786008585, 50653354852, 50520118183, 50386297629, 50251892206, 50116900996, 49981322936, 49845156924,
  49708401927, 49571056761, 49433120535, 49294592091, 49155470111, 49015753232, 48875440046, 48734529096, 48593019000, 48450908202,
  48308195096, 48164878022, 48020955268, 47876425196, 47731285981, 47585535737, 47439172518, 47292194518, 47144599770, 46996385935,
  46847550927, 46698092515, 46548008265, 46397295909, 46245952838, 46093976668, 45941364592, 45788113943, 45634221903, 45479685546,
  45324501872, 45168667755, 45012179939, 44855035076, 44697229699, 44538760218, 44379622925, 44219813944, 44059329398, 43898165108,
  43736316735, 43573779766, 43410549508, 43246621069, 43081989354, 42916649042, 42750594577, 42583820146, 42416319728, 42248086914,
  42079114973, 41909396818, 41738924973, 41567691532, 41395688118, 41222905824, 41049335175, 40874965982, 40699787288, 40523787247,
  40346952969, 40169270329, 39990723683, 39811295518, 39630965922, 39449710938, 39268069884, 39086041029, 38903622633, 38720874535,
  38537823981, 38354376550, 38170530439, 37986279559, 37801626335, 37616568908, 37431105398, 37245233904, 37058948119, 36872250494,
  36685139068, 36497611860, 36309666868, 36121297546, 35932497265, 35743273067, 35553632079, 35363553690, 35173031041, 34982080679,
  34790695713, 34598878682, 34406651276, 34213977719, 34020850866, 33827273210, 33633252178, 33438775565, 33243840942, 33048445839,
  32852587779, 32656264242, 32459477783, 32262225853, 32064500698, 31866299662, 31667625332, 31468475021, 31268856648, 31068756832,
  30868156585, 30667063847, 30465475733, 30263482937, 30060911155, 29857840670, 29654268468, 29450191492, 29245606644, 29040510784,
  28834900726, 28628773240, 28422119149, 28214941036, 28007235530, 27798999210, 27590228606, 27380920194, 27171064209, 26960663219,
  26749713539, 26538211440, 26326153109, 26113528221, 25900339331, 25686582470, 25472253579, 25257348545, 25041863188, 24825793260,
  24609134441, 24391875412, 24174018641, 23955559585, 23736493620, 23516816041, 23296522061, 23075694582, 22854401975, 22632462897,
  22409886954, 22186653862, 21962758114, 21738209491, 21512986899, 21287084538, 21060591518, 20833406639, 20605523715, 20376936461,
  20147638433, 19917623068, 19686883681, 19455430561, 19223239538, 18990303482, 18756615068, 18522184842, 18286987114, 18051014085,
  17814276454, 17576747273, 17338475724, 17099414938, 16859536648, 16618831838, 16377291218, 16134905279, 15891685119, 15647599814,
  15402639069, 15156792329, 14910048700, 14662419478, 14413870633, 14164390293, 13913966253, 13662620237, 13410323076, 13157009369,
  12902719644, 12647427407, 12391095523, 12133749827, 11875330136, 11615871849, 11355300544, 11093637395, 10830853581, 10566928249,
  10301845457, 10035580897, 9768109055, 9499410997, 9229463047, 8958240662, 8685720071, 8411868915, 8136683104, 7860107250,
  7582109463, 7302656119, 7021711412, 6739237070, 6455193228, 6169536238, 5882220572, 5593196778, 5302423284, 5009828086,
  4715349228, 4418919502, 4120465182, 3819905342, 3517151281, 3212104113, 2904657886, 2594681028, 2282031978, 1966547865,
  1648038081, 1326278672, 1000995829, 671854193, 338426135, 0]

private def c172_out : List Nat :=
[0, 279332154, 558069861, 836213103, 1113761862, 1390716119, 1667075855, 1942841052, 2218011693, 2492587759,
  2766569232, 3039956094, 3312748327, 3584945913, 3856548835, 4127557075, 4397970616, 4667789440, 4937013530, 5205642869,
  5473677439, 5741117223, 6007962205, 6274212367, 6539867693, 6804928166, 7069393769, 7333264486, 7596540300, 7859221195,
  8121307155, 8382798163, 8643694203, 8903995260, 9163701317, 9422812359, 9681328370, 9939249334, 10196575236, 10453306060,
  10709441791, 10964982414, 11219927914, 11474278275, 11728033483, 11981193522, 12233758378, 12485728037, 12737102483, 12987881702,
  13238065680, 13487654402, 13736647855, 13985046023, 14232848893, 14480056451, 14726668683, 14972685576, 15218107115, 15462933287,
  15707164078, 15950799475, 16193839465, 16436284034, 16678133169, 16919386856, 17160045083, 17400107836, 17639575103, 17878446871,
  18116723127, 18354403858, 18591489051, 18827978694, 19063872774, 19299171278, 19533874195, 19767981511, 20001493214, 20234409292,
  20466729732, 20698454522, 20929583650, 21160117104, 21390054871, 21619396939, 21848143295, 22076293927, 22303848823, 22530807971,
  22757171359, 22982938974, 23208110804, 23432686836, 23656667058, 23880051458, 24102840023, 24325032741, 24546629600, 24767630587,
  24988035690, 25207844896, 25427058192, 25645675567, 25863697007, 26081122500, 26297952033, 26514185594, 26729823170, 26944864749,
  27159310318, 27373159864, 27586413374, 27799070836, 28011132238, 28222597566, 28433466808, 28643739951, 28853416983, 29062497891,
  29270982662, 29478871284, 29686163744, 29892860029, 30098960127, 30304464026, 30509371713, 30713683175, 30917398400, 31120517376,
  31323040091, 31524966532, 31726296687, 31927030544, 32127168091, 32326709316, 32525654207, 32724002752, 32921754939, 33118910757,
  33315470194, 33511433238, 33706799878, 33901570103, 34095743902, 34289321263, 34482302176, 34674686629, 34866474612, 35057666114,
  35248261125, 35438259634, 35627661631, 35816467105, 36004676047, 36192288447, 36379304295, 36565723582, 36751546298, 36936772434,
  37121401981, 37305434930, 37488871272, 37671710998, 37853954100, 38035600570, 38216650400, 38397103581, 38576960106, 38756219968,
  38934883159, 39112949671, 39290419498, 39467292632, 39643569068, 39819248798, 39994331816, 40168818116, 40342707693, 40516000540,
  40688696652, 40860796024, 41032298650, 41203204526, 41373513646, 41543226006, 41712341602, 41880860429, 42048782484, 42216107762,
  42382836260, 42548967975, 42714502903, 42879441041, 43043782386, 43207526936, 43370674687, 43533225638, 43695179786, 43856537129,
  44017297665, 44177461392, 44337028309, 44495998414, 44654371705, 44812148182, 44969327843, 45125910687, 45281896714, 45437285922,
  45592078311, 45746273880, 45899872629, 46052874558, 46205279666, 46357087952, 46508299417, 46658914060, 46808931881, 46958352880,
  47107177056, 47255404410, 47403034941, 47550068649, 47696505533, 47842345594, 47987588831, 48132235243, 48276284830, 48419737591,
  48562593526, 48704852633, 48846514911, 48987580359, 49128048975, 49267920758, 49407195706, 49545873816, 49683955086, 49821439513,
  49958327093, 50094617823, 50230311700, 50365408718, 50499908874, 50633812161, 50767118574, 50899828107, 51031940753, 51163456504,
  51294375352, 51424697289, 51554422305, 51683550389, 51812081531, 51940015718, 52067352938, 52194093177, 52320236422, 52445782658,
  52570731870, 52695084043, 52818839162, 52941997210, 53064558171, 53186522028, 53307888765, 53428658365, 53548830810, 53668406084,
  53787384170, 53905765050, 54023548707, 54140735125, 54257324286, 54373316174, 54488710772, 54603508064, 54717708034, 54831310665,
  54944315943, 55056723851, 55168534376, 55279747502, 55390363216, 55500381503, 55609802351, 55718625747, 55826851678, 55934480133,
  56041511101, 56147944571, 56253780533, 56359018977, 56463659895, 56567703278, 56671149118, 56773997408, 56876248142, 56977901315,
  57078956921, 57179414956, 57279275416, 57378538298, 57477203600, 57575271321, 57672741460, 57769614016, 57865888991, 57961566385,
  58056646201, 58151128442, 58245013111, 58338300213, 58430989753, 58523081736, 58614576170, 58705473061, 58795772418, 58885474249,
  58974578564, 59063085373, 59150994687, 59238306517, 59325020876, 59411137777, 59496657234, 59581579261, 59665903873, 59749631086,
  59832760916, 59915293380, 59997228496, 60078566282, 60159306756, 60239449938, 60318995847, 60397944504, 60476295930, 60554050147,
  60631207176, 60707767040, 60783729762, 60859095366, 60933863875, 61008035314, 61081609707, 61154587079, 61226967456, 61298750863,
  61369937325, 61440526869, 61510519522, 61579915309, 61648714258, 61716916394, 61784521745, 61851530337, 61917942197, 61983757352,
  62048975828, 62113597651, 62177622848, 62241051445, 62303883468, 62366118942, 62427757892, 62488800343, 62549246320, 62609095846,
  62668348945, 62727005639, 62785065950, 62842529900, 62899397509, 62955668797, 63011343783, 63066422485, 63120904920, 63174791104,
  63228081052, 63280774777, 63332872292, 63384373608, 63435278734, 63485587679, 63535300450, 63584417051, 63632937486, 63680861757,
  63728189863, 63774921802, 63821057570, 63866597160, 63911540564, 63955887770, 63999638765, 64042793533, 64085352055, 64127314310,
  64168680274, 64209449919, 64249623214, 64289200126, 64328180617, 64366564647, 64404352171, 64441543141, 64478137504, 64514135203,
  64549536178, 64584340362, 64618547685, 64652158071, 64685171439, 64717587702, 64749406768, 64780628539, 64811252909, 64841279766,
  64870708991, 64899540458, 64927774031, 64955409567, 64982446912, 65008885922, 65034726462, 65059968405, 65084611635, 65108656048,
  65132101546, 65154948041, 65177195452, 65198843706, 65219892737, 65240342486, 65260192902, 65279443940, 65298095563, 65316147739,
  65333600445, 65350453662, 65366707380, 65382361592, 65397416298, 65411871505, 65425727225, 65438983475, 65451640278, 65463697662,
  65475155660, 65486014311, 65496273660, 65505933755, 65514994650, 65523456402, 65531319073, 65538582730, 65545247442, 65551313283,
  65556780331, 65561648667, 65565918375, 65569589544, 65572662265, 65575136633, 65577012745, 65578290701, 65578970606, 65579052565,
  65578536686, 65577423079, 65575711860, 65573403144, 65570497047, 65566993689, 65562893190, 65558195672, 65552901259, 65547010075,
  65540522248, 65533437904, 65525757171, 65517480179, 65508607057, 65499137936, 65489072946, 65478412219, 65467155885, 65455304076,
  65442856923, 65429814557, 65416177108, 65401944706, 65387117481, 65371695561, 65355679074, 65339068147, 65321862905, 65304063473,
  65285669973, 65266682527, 65247101254, 65226926271, 65206157694, 65184795637, 65162840214, 65140291542, 65117149736, 65093414906,
  65069087161, 65044166604, 65018653337, 64992547457, 64965849056, 64938558226, 64910675055, 64882199626, 64853132017, 64823472300,
  64793220544, 64762376812, 64730941161, 64698913644, 64666294307, 64633083190, 64599280328, 64564885750, 64529899478, 64494321527,
  64458151906, 64421390619, 64384037662, 64346093025, 64307556689, 64268428627, 64228708804, 64188397177, 64147493695, 64105998296,
  64063910911, 64021231460, 63977959854, 63934095994, 63889639772, 63844591067, 63798949750, 63752715680, 63705888705, 63658468660,
  63610455368, 63561848641, 63512648276, 63462854058, 63412465759, 63361483136, 63309905931, 63257733873, 63204966673, 63151604029,
  63097645620, 63043091110, 62987940145, 62932192352, 62875847340, 62818904698, 62761363996, 62703224783, 62644486587, 62585148913,
  62525211244, 62464673036, 62403533722, 62341792708, 62279449373, 62216503066, 62152953107, 62088798785, 62024039356, 61958674040,
  61892702021, 61826122445, 61758934416, 61691136996, 61622729198, 61553709989, 61484078280, 61413832925, 61342972718, 61271496382,
  61199402568, 61126689842, 61053356677, 60979401440, 60904822367, 60829620841, 60753798226, 60677355868, 60600295453, 60522618817,
  60444327234, 60365421962, 60285904215, 60205775216, 60125036168, 60043688257, 59961732650, 59879170472, 59796002856, 59712230915,
  59627855746, 59542878427, 59457299992, 59371121430, 59284343765, 59196968058, 59108995242, 59020426206, 58931261930, 58841503347,
  58751151401, 58660207156, 58568671462, 58476545121, 58383828947, 58290523791, 58196630429, 58102149618, 58007082096, 57911428583,
  57815189779, 57718366395, 57620959124, 57522968610, 57424395477, 57325240360, 57225503875, 57125186682, 57024289357, 56922812364,
  56820756210, 56718121382, 56614908891, 56511118730, 56406751358, 56301807213, 56196286715, 56090190261, 55983518229, 55876270976,
  55768448838, 55660052096, 55551081043, 55441535953, 55331417077, 55220724644, 55109458862, 54997619881, 54885207866, 54772222957,
  54658665274, 54544534913, 54429831909, 54314556313, 54198708151, 54082287427, 53965294120, 53847728184, 53729589551, 53610878126,
  53491593750, 53371736278, 53251305541, 53130301344, 53008723464, 52886571654, 52763846148, 52640547577, 52516675515, 52392229593,
  52267209327, 52141614204, 52015443770, 51888697451, 51761374643, 51633475264, 51504998644, 51375944080, 51246310838, 51116098150,
  50985305213, 50853931192, 50721975316, 50589436678, 50456314334, 50322607303, 50188314672, 50053435384, 49917968342, 49781912517,
  49645266731, 49508030097, 49370201462, 49231779515, 49092762901, 48953150217, 48812940014, 48672130916, 48530721375, 48388709792,
  48246094516, 48102873843, 47959046143, 47814609599, 47669562336, 47523902417, 47377628044, 47230737259, 47083227736, 46935097398,
  46786344026, 46636965197, 46486958654, 46336321802, 46185052267, 46033147257, 45880604118, 45727420045, 45573592128, 45419117380,
  45263992691, 45108214821, 44951780438, 44794686093, 44636928213, 44478503108, 44319406921, 44159635794, 43999185570, 43838051930,
  43676230385, 43513716263, 43350504698, 43186590620, 43021968734, 42856633512, 42690579171, 42523799718, 42356288778, 42188039653,
  42019045292, 41849298256, 41678790681, 41507514231, 41335460044, 41162618694, 40988980045, 40814533196, 40639266363, 40463166722,
  40286220222, 40108411301, 39929722539, 39750134130, 39569622246, 39388725997, 39207443678, 39025773558, 38843713897, 38661324534,
  38478632715, 38295544019, 38112056643, 37928164498, 37743870009, 37559171317, 37374066542, 37188553783, 37002626733, 36816287843,
  36629535152, 36442366679, 36254780422, 36066769835, 35878328289, 35689462826, 35500180573, 35310460919, 35120297005, 34929705378,
  34738679147, 34547220851, 34355352180, 34163037357, 33970269239, 33777050318, 33583388021, 33389270143, 33194694255, 32999657887,
  32804158562, 32608193760, 32411766036, 32214872841, 32017506421, 31819664120, 31621348525, 31422556949, 31223297311, 31023556230,
  30823314718, 30622580715, 30421351336, 30219717275, 30017504228, 29814792478, 29611579011, 29407860770, 29203634657, 28998897531,
  28793646208, 28587877457, 28381582101, 28174762723, 27967415952, 27759538367, 27551126498, 27342176821, 27132679571, 26922637316,
  26712046371, 26500903007, 26289203411, 26076937258, 25864107103, 25650708977, 25436738821, 25222192522, 25007065900, 24791354707,
  24575054623, 24358154329, 24140656293, 23922555972, 23703848742, 23484529898, 23264594653, 23044125909, 22823192037, 22601611694,
  22379394486, 22156520129, 21932983116, 21708793228, 21483929371, 21258385745, 21032251460, 20805425316, 20577901126, 20349672607,
  20120733314, 19891076684, 19660696032, 19429601647, 19197769359, 18965192038, 18731862359, 18497790867, 18262951874, 18027337580,
  17790958684, 17553788238, 17315875424, 17077173373, 16837653818, 16597307743, 16356125858, 16114098654, 15871237229, 15627510659,
  15382908649, 15137420644, 14891035750, 14643765263, 14395575153, 14146453548, 13896388243, 13645400961, 13393462535, 13140507563,
  12886576573, 12631643071, 12375669921, 12118682960, 11860622004, 11601522452, 11341309882, 11080005468, 10817580389, 10554013792,
  10289289735, 10023383910, 9756270803, 9487931480, 9218342265, 8947478615, 8675316759, 8401824338, 8126997262, 7850780143,
  7573141091, 7294046482, 7013460510, 6731344903, 6447659796, 6162361541, 5875404609, 5586739550, 5296324791, 5004088328,
  4709968205, 4413897214, 4115801629, 3815600524, 3513205198, 3208516765, 2901429273, 2591811150, 2279520835, 1964395457,
  1646244408, 1324843734, 999919626, 671136724, 338067400, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 935 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 805 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117250938 118159860 1000000 tailC_130_1024 805 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 720526482006 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    720526482006 * 908922 ^ 250 ≤ 31 * 1000000 ^ 250 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 31 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 935, (runPrimalTours 935 130 1024 250 (gsInitList180 935)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 935) (b := 130) (epsP := 1024) (s_sub_b := 805) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117250938) (bp := 118159860) (p := 908922) (q := 1000000)
    (D := 1000000000) (A := 720526482006) (B := 31) (t := 250)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 935 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 765) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 935 170 44000 6 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 765) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 935 170 44000 20 u130 = c170_out := by
  have ha0 : runPrimalTours 935 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 935 170 44000 20 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 935 170 44000 t u130) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 935 170 44000 14 6 u130).trans
        ((congrArg (runPrimalTours 935 170 44000 6) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 935 171 44000 6 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 764) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_all : runPrimalTours 935 172 44000 1 c171_out = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 763) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 935 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 935 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) = 278212322 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 935 W14_D_FIN W14_EPS_172 (runCone 935 w14OuterCone c172_out) = 278212322 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 278212322 D24 (39893137 * 39893137) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 935 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 935 935 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 935 935 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 935, (gsSchedUQ24_180 935 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 935 w14OuterStages = (runPrimalTours 935 172 W14_EPS_172 1 (runPrimalTours 935 171 W14_EPS_172 6 (runPrimalTours 935 170 W14_EPS_172 20 (runPrimalTours 935 130 W14_EPS_PRE 250 (gsInitList180 935))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 935 w14OuterStages = (runPrimalTours 935 172 44000 1 (runPrimalTours 935 171 44000 6 (runPrimalTours 935 170 44000 20 (runPrimalTours 935 130 1024 250 (gsInitList180 935))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 935, (runPrimalTours 935 170 44000 20 (runPrimalTours 935 130 1024 250 (gsInitList180 935))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h_stage0_le r hr
  have h2 : ∀ r ≤ 935, (runPrimalTours 935 171 44000 6 (runPrimalTours 935 170 44000 20 (runPrimalTours 935 130 1024 250 (gsInitList180 935)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 935 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 935) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 935) (le_refl 935)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 935) (le_refl 935)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 278212322 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 935 W14_D_FIN W14_EPS_172
            (runCone 935 w14OuterCone (gsSchedUQ24_180 935 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 935 W14_D_FIN W14_EPS_172 (runCone 935 w14OuterCone c172_out) := hmono_n
      _ = 278212322 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((278212322 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((39893137 * 39893137 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
