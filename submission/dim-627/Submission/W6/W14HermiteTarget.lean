import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 627` Hermite Multiplier (`gamma = 2600141 / 10000 = 260.014100`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 169x3 -> 170x5 -> 171x4 -> 172x17` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `186587325` (`gamma_exact = 260.014036 <= 260.014100`).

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
def W14_GAMMA_NUM : Nat := 2600141
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 5 W14_EPS_172
  , .primal 171 4 W14_EPS_172
  , .primal 172 17 W14_EPS_172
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
[0, 1581205888, 3157360000, 4728462336, 6294512896, 7855511680, 9411458688, 10962353920, 12508197376, 14048989056,
  15584728960, 17115417088, 18641053440, 20161638016, 21677170816, 23187651840, 24693081088, 26193458560, 27688784256, 29179058176,
  30664280320, 32144450688, 33619569280, 35089636096, 36554651136, 38014614400, 39469525888, 40919385600, 42364193536, 43803949696,
  45238654080, 46668306688, 48092907520, 49512456576, 50926953856, 52336399360, 53740793088, 55140135040, 56534425216, 57923663616,
  59307850240, 60686985088, 62061068160, 63430099456, 64794078976, 66153006720, 67506882688, 68855706880, 70199479296, 71538199936,
  72871868800, 74200485888, 75524051200, 76842564736, 78156026496, 79464436480, 80767794688, 82066101120, 83359355776, 84647558656,
  85930709760, 87208809088, 88481856640, 89749852416, 91012796416, 92270688640, 93523529088, 94771317760, 96014054656, 97251739776,
  98484373120, 99711954688, 100934484480, 102151962496, 103364388736, 104571763200, 105774085888, 106971356800, 108163575936, 109350743296,
  110532858880, 111709922688, 112881934720, 114048894976, 115210803456, 116367660160, 117519465088, 118666218240, 119807919616, 120944569216,
  122076167040, 123202713088, 124324207360, 125440649856, 126552040576, 127658379520, 128759666688, 129855902080, 130947085696, 132033217536,
  133114297600, 134190325888, 135261302400, 136327227136, 137388100096, 138443921280, 139494690688, 140540408320, 141581074176, 142616688256,
  143647250560, 144672761088, 145693219840, 146708626816, 147718982016, 148724285440, 149724537088, 150719736960, 151709885056, 152694981376,
  153675025920, 154650018688, 155619959680, 156584848896, 157544686336, 158499472000, 159449205888, 160393888000, 161333518336, 162268096896,
  163197623680, 164122098688, 165041521920, 165955893376, 166865213056, 167769480960, 168668697088, 169562861440, 170451974016, 171336034816,
  172215043840, 173089001088, 173957906560, 174821760256, 175680562176, 176534312320, 177383010688, 178226657280, 179065252096, 179898795136,
  180727286400, 181550725888, 182369113600, 183182449536, 183990733696, 184793966080, 185592146688, 186385275520, 187173352576, 187956377856,
  188734351360, 189507273088, 190275143040, 191037961216, 191795727616, 192548442240, 193296105088, 194038716160, 194776275456, 195508782976,
  196236238720, 196958642688, 197675994880, 198388295296, 199095543936, 199797740800, 200494885888, 201186979200, 201874020736, 202556010496,
  203232948480, 203904834688, 204571669120, 205233451776, 205890182656, 206541861760, 207188489088, 207830064640, 208466588416, 209098060416,
  209724480640, 210345849088, 210962165760, 211573430656, 212179643776, 212780805120, 213376914688, 213967972480, 214553978496, 215134932736,
  215710835200, 216281685888, 216847484800, 217408231936, 217963927296, 218514570880, 219060162688, 219600702720, 220136190976, 220666627456,
  221192012160, 221712345088, 222227626240, 222737855616, 223243033216, 223743159040, 224238233088, 224728255360, 225213225856, 225693144576,
  226168011520, 226637826688, 227102590080, 227562301696, 228016961536, 228466569600, 228911125888, 229350630400, 229785083136, 230214484096,
  230638833280, 231058130688, 231472376320, 231881570176, 232285712256, 232684802560, 233078841088, 233467827840, 233851762816, 234230646016,
  234604477440, 234973257088, 235336984960, 235695661056, 236049285376, 236397857920, 236741378688, 237079847680, 237413264896, 237741630336,
  238064944000, 238383205888, 238696416000, 239004574336, 239307680896, 239605735680, 239898738688, 240186689920, 240469589376, 240747437056,
  241020232960, 241287977088, 241550669440, 241808310016, 242060898816, 242308435840, 242550921088, 242788354560, 243020736256, 243248066176,
  243470344320, 243687570688, 243899745280, 244106868096, 244308939136, 244505958400, 244697925888, 244884841600, 245066705536, 245243517696,
  245415278080, 245581986688, 245743643520, 245900248576, 246051801856, 246198303360, 246339753088, 246476151040, 246607497216, 246733791616,
  246855034240, 246971225088, 247082364160, 247188451456, 247289486976, 247385470720, 247476402688, 247562282880, 247643111296, 247718887936,
  247789612800, 247855285888, 247915907200, 247971476736, 248021994496, 248067460480, 248107874688, 248143237120, 248173547776, 248198806656,
  248219013760, 248234169088, 248244272640, 248249324416, 248249324416, 248244272640, 248234169088, 248219013760, 248198806656, 248173547776,
  248143237120, 248107874688, 248067460480, 248021994496, 247971476736, 247915907200, 247855285888, 247789612800, 247718887936, 247643111296,
  247562282880, 247476402688, 247385470720, 247289486976, 247188451456, 247082364160, 246971225088, 246855034240, 246733791616, 246607497216,
  246476151040, 246339753088, 246198303360, 246051801856, 245900248576, 245743643520, 245581986688, 245415278080, 245243517696, 245066705536,
  244884841600, 244697925888, 244505958400, 244308939136, 244106868096, 243899745280, 243687570688, 243470344320, 243248066176, 243020736256,
  242788354560, 242550921088, 242308435840, 242060898816, 241808310016, 241550669440, 241287977088, 241020232960, 240747437056, 240469589376,
  240186689920, 239898738688, 239605735680, 239307680896, 239004574336, 238696416000, 238383205888, 238064944000, 237741630336, 237413264896,
  237079847680, 236741378688, 236397857920, 236049285376, 235695661056, 235336984960, 234973257088, 234604477440, 234230646016, 233851762816,
  233467827840, 233078841088, 232684802560, 232285712256, 231881570176, 231472376320, 231058130688, 230638833280, 230214484096, 229785083136,
  229350630400, 228911125888, 228466569600, 228016961536, 227562301696, 227102590080, 226637826688, 226168011520, 225693144576, 225213225856,
  224728255360, 224238233088, 223743159040, 223243033216, 222737855616, 222227626240, 221712345088, 221192012160, 220666627456, 220136190976,
  219600702720, 219060162688, 218514570880, 217963927296, 217408231936, 216847484800, 216281685888, 215710835200, 215134932736, 214553978496,
  213967972480, 213376914688, 212780805120, 212179643776, 211573430656, 210962165760, 210345849088, 209724480640, 209098060416, 208466588416,
  207830064640, 207188489088, 206541861760, 205890182656, 205233451776, 204571669120, 203904834688, 203232948480, 202556010496, 201874020736,
  201186979200, 200494885888, 199797740800, 199095543936, 198388295296, 197675994880, 196958642688, 196236238720, 195508782976, 194776275456,
  194038716160, 193296105088, 192548442240, 191795727616, 191037961216, 190275143040, 189507273088, 188734351360, 187956377856, 187173352576,
  186385275520, 185592146688, 184793966080, 183990733696, 183182449536, 182369113600, 181550725888, 180727286400, 179898795136, 179065252096,
  178226657280, 177383010688, 176534312320, 175680562176, 174821760256, 173957906560, 173089001088, 172215043840, 171336034816, 170451974016,
  169562861440, 168668697088, 167769480960, 166865213056, 165955893376, 165041521920, 164122098688, 163197623680, 162268096896, 161333518336,
  160393888000, 159449205888, 158499472000, 157544686336, 156584848896, 155619959680, 154650018688, 153675025920, 152694981376, 151709885056,
  150719736960, 149724537088, 148724285440, 147718982016, 146708626816, 145693219840, 144672761088, 143647250560, 142616688256, 141581074176,
  140540408320, 139494690688, 138443921280, 137388100096, 136327227136, 135261302400, 134190325888, 133114297600, 132033217536, 130947085696,
  129855902080, 128759666688, 127658379520, 126552040576, 125440649856, 124324207360, 123202713088, 122076167040, 120944569216, 119807919616,
  118666218240, 117519465088, 116367660160, 115210803456, 114048894976, 112881934720, 111709922688, 110532858880, 109350743296, 108163575936,
  106971356800, 105774085888, 104571763200, 103364388736, 102151962496, 100934484480, 99711954688, 98484373120, 97251739776, 96014054656,
  94771317760, 93523529088, 92270688640, 91012796416, 89749852416, 88481856640, 87208809088, 85930709760, 84647558656, 83359355776,
  82066101120, 80767794688, 79464436480, 78156026496, 76842564736, 75524051200, 74200485888, 72871868800, 71538199936, 70199479296,
  68855706880, 67506882688, 66153006720, 64794078976, 63430099456, 62061068160, 60686985088, 59307850240, 57923663616, 56534425216,
  55140135040, 53740793088, 52336399360, 50926953856, 49512456576, 48092907520, 46668306688, 45238654080, 43803949696, 42364193536,
  40919385600, 39469525888, 38014614400, 36554651136, 35089636096, 33619569280, 32144450688, 30664280320, 29179058176, 27688784256,
  26193458560, 24693081088, 23187651840, 21677170816, 20161638016, 18641053440, 17115417088, 15584728960, 14048989056, 12508197376,
  10962353920, 9411458688, 7855511680, 6294512896, 4728462336, 3157360000, 1581205888, 0]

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
[0, 226115790, 451512098, 676188921, 900146257, 1123384104, 1345902459, 1567701320, 1788780683, 2009140546,
  2228780906, 2447701760, 2665903105, 2883384938, 3100147255, 3316190053, 3531513329, 3746117080, 3960001302, 4173165992,
  4385611147, 4597336764, 4808342839, 5018629369, 5228196351, 5437043782, 5645171659, 5852579980, 6059268741, 6265237940,
  6470487574, 6675017640, 6878828137, 7081919062, 7284290413, 7485942189, 7686874388, 7887087009, 8086580050, 8285353510,
  8483407389, 8680741686, 8877356400, 9073251532, 9268427081, 9462883048, 9656619434, 9849636240, 10041933467, 10233511116,
  10424369189, 10614507688, 10803926615, 10992625973, 11180605764, 11367865992, 11554406660, 11740227772, 11925329332, 12109711343,
  12293373811, 12476316740, 12658540135, 12840044002, 13020828346, 13200893173, 13380238489, 13558864300, 13736770613, 13913957434,
  14090424770, 14266172629, 14441201018, 14615509944, 14789099414, 14961969437, 15134120020, 15305551171, 15476262898, 15646255210,
  15815528114, 15984081618, 16151915731, 16319030460, 16485425814, 16651101800, 16816058426, 16980295700, 17143813629, 17306612220,
  17468691480, 17630051416, 17790692033, 17950613338, 18109815336, 18268298032, 18426061430, 18583105535, 18739430349, 18895035874,
  19049922113, 19204089066, 19357536733, 19510265113, 19662274204, 19813564003, 19964134505, 20113985705, 20263117596, 20411530168,
  20559223412, 20706197316, 20852451865, 20997987045, 21142802840, 21286899231, 21430276201, 21572933729, 21714871796, 21856090381,
  21996589462, 22136369017, 22275429024, 22413769461, 22551390305, 22688291534, 22824473125, 22959935056, 23094677306, 23228699852,
  23362002674, 23494585751, 23626449063, 23757592591, 23888016316, 24017720220, 24146704287, 24274968500, 24402512845, 24529337307,
  24655441873, 24780826532, 24905491272, 25029436085, 25152660961, 25275165894, 25396950879, 25518015911, 25638360986, 25757986103,
  25876891262, 25995076464, 26112541711, 26229287008, 26345312360, 26460617774, 26575203259, 26689068825, 26802214484, 26914640249,
  27026346134, 27137332156, 27247598332, 27357144682, 27465971225, 27574077984, 27681464982, 27788132244, 27894079795, 27999307663,
  28103815876, 28207604463, 28310673455, 28413022883, 28514652780, 28615563180, 28715754117, 28815225626, 28913977743, 29012010506,
  29109323951, 29205918117, 29301793043, 29396948767, 29491385329, 29585102768, 29678101125, 29770380439, 29861940750, 29952782098,
  30042904523, 30132308063, 30220992758, 30308958647, 30396205767, 30482734155, 30568543847, 30653634879, 30738007284, 30821661096,
  30904596346, 30986813064, 31068311279, 31149091017, 31229152302, 31308495157, 31387119602, 31465025655, 31542213331, 31618682642,
  31694433597, 31769466202, 31843780460, 31917376370, 31990253927, 32062413121, 32133853940, 32204576366, 32274580376, 32343865942,
  32412433032, 32480281606, 32547411620, 32613823022, 32679515755, 32744489754, 32808744947, 32872281254, 32935098586, 32997196847,
  33058575930, 33119235720, 33179176090, 33238396902, 33296898008, 33354679247, 33411740444, 33468081410, 33523701941, 33578601817,
  33632780800, 33686238669, 33738975222, 33790990275, 33842283659, 33892855222, 33942704827, 33991832359, 34040237711, 34087920794,
  34134881530, 34181119858, 34226635729, 34271429109, 34315499974, 34358848315, 34401474134, 34443377445, 34484558272, 34525016652,
  34564752631, 34603766266, 34642057623, 34679626779, 34716473818, 34752598834, 34788001929, 34822683213, 34856642803, 34889880825,
  34922397410, 34954192696, 34985266828, 35015619956, 35045252237, 35074163831, 35102354904, 35129825626, 35156576171, 35182606717,
  35207917446, 35232508548, 35256380224, 35279532678, 35301966114, 35323680738, 35344676756, 35364954375, 35384513800, 35403355236,
  35421478893, 35438884979, 35455573700, 35471545259, 35486799858, 35501337694, 35515158961, 35528263851, 35540652551, 35552325245,
  35563282110, 35573523320, 35583049042, 35591859439, 35599954668, 35607334878, 35614000215, 35619950818, 35625186818, 35629708338,
  35633515491, 35636608382, 35638987105, 35640651746, 35641602379, 35641839066, 35641361859, 35640170799, 35638265913, 35635647215,
  35632314706, 35628268374, 35623508193, 35618034121, 35611846099, 35604944054, 35597327894, 35588997510, 35579952775, 35570193543,
  35559719648, 35548530905, 35536627106, 35524008022, 35510673401, 35496622968, 35481856423, 35466373440, 35450173667, 35433256725,
  35415622205, 35397269670, 35378198651, 35358408649, 35337899129, 35316669522, 35294719222, 35272047584, 35248653924, 35224537514,
  35199697584, 35174133316, 35147843845, 35120828255, 35093085574, 35064614773, 35035414764, 35005484393, 34974822437, 34943427600,
  34911298508, 34878433702, 34844831630, 34810490642, 34775408976, 34739584750, 34703015948, 34665700401, 34627635764, 34588819482,
  34549253678, 34508940520, 34467882057, 34426080174, 34383536804, 34340253843, 34296233870, 34251478104, 34205988370, 34159766459,
  34112814122, 34065133074, 34016724992, 33967591516, 33917734249, 33867154711, 33815854430, 33763834895, 33711097560, 33657643839,
  33603475109, 33548592661, 33492997795, 33436691774, 33379675823, 33321951127, 33263518783, 33204379899, 33144535544, 33083986748,
  33022734501, 32960779754, 32898123418, 32834766362, 32770709364, 32705953213, 32640498657, 32574346405, 32507497121, 32439951430,
  32371710589, 32302776371, 32233149140, 32162829333, 32091817225, 32020113049, 31947717110, 31874629549, 31800850461, 31726380626,
  31651220040, 31575368651, 31498826359, 31421593016, 31343668424, 31265052335, 31185744583, 31105744817, 31025052634, 30943667577,
  30861589274, 30778817159, 30695350611, 30611189094, 30526331871, 30440778588, 30354528533, 30267580783, 30179934353, 30091588193,
  30002541189, 29912792320, 29822340337, 29731183919, 29639321676, 29546752145, 29453473960, 29359485505, 29264785084, 29169370921,
  29073241422, 28976394779, 28878828697, 28780541208, 28681530158, 28581793123, 28481327897, 28380131827, 28278202554, 28175537165,
  28072132932, 27967986926, 27863096081, 27757457233, 27651067054, 27543922047, 27436018596, 27327352931, 27217921122, 27107719087,
  26996742528, 26884987147, 26772448256, 26659120956, 26545000128, 26430080418, 26314356219, 26197821662, 26080470587, 25962296532,
  25843292706, 25723452051, 25602767011, 25481229611, 25358831424, 25235563521, 25111416421, 24986380036, 24860443598, 24733595609,
  24605823651, 24477114317, 24347453058, 24216823976, 24085209585, 23952590444, 23818944709, 23684247469, 23548469027, 23412214937,
  23275493121, 23138290200, 23000587190, 22862392032, 22723701845, 22584607325, 22444934171, 22304762670, 22164089809, 22022912536,
  21881227755, 21739032329, 21596323075, 21453096768, 21309344232, 21165068055, 21020264869, 20874931256, 20729063749, 20582658829,
  20435706733, 20288210034, 20140165051, 19991568058, 19842415247, 19692696295, 19542413763, 19391563685, 19240142007, 19088144620,
  18935567349, 18782405950, 18628656108, 18474306508, 18319359623, 18163810915, 18007655765, 17850889473, 17693507258, 17535592026,
  17377212155, 17218186307, 17058524094, 16898205237, 16737224236, 16575590877, 16413284073, 16250298031, 16086721867, 15922454389,
  15757489416, 15591820672, 15425441719, 15258346002, 15090526844, 14921994542, 14752724933, 14582710896, 14411945115, 14240438145,
  14068164305, 13895115806, 13721303356, 13546700017, 13371354982, 13195221392, 13018270991, 12840494774, 12661883463, 12482427562,
  12302138181, 12120984409, 11938955964, 11756042306, 11572232554, 11387538020, 11201924690, 11015380707, 10827893883, 10639485960,
  10450127788, 10259753984, 10068405096, 9876054652, 9682665537, 9488263610, 9292788711, 9096276264, 8898651874, 8699936742,
  8500102076, 8299127053, 8096995763, 7893683933, 7689166086, 7483423325, 7276432015, 7068167656, 6858606524, 6647716308,
  6435492972, 6221881185, 6006849118, 5790363213, 5572387736, 5352884492, 5131813701, 4909131808, 4684793388, 4458749102,
  4230957504, 4001346730, 3769854982, 3536415231, 3300953955, 3063390465, 2823636336, 2581593006, 2337154915, 2090190968,
  1840560200, 1588100509, 1332622309, 1073903079, 811671159, 545594771, 275253448, 0]

private def eVec130 : List Nat :=
[0, 6903952, 13792422, 20665263, 27522331, 34363480, 41188567, 47997449, 54789983, 61566028,
  68325443, 75068087, 81793821, 88502506, 95194005, 101868181, 108524896, 115164015, 121785404, 128388929,
  134974455, 141541851, 148090984, 154621723, 161133939, 167627502, 174102283, 180558154, 186994989, 193412659,
  199811042, 206190010, 212549441, 218889211, 225209198, 231509280, 237789337, 244049248, 250288895, 256508158,
  262706920, 268885065, 275042477, 281179039, 287294639, 293389162, 299462495, 305514528, 311545148, 317554245,
  323541709, 329507433, 335451309, 341373228, 347273085, 353150775, 359006193, 364839234, 370649798, 376437780,
  382203080, 387945597, 393665233, 399361887, 405035462, 410685860, 416312986, 421916744, 427497039, 433053777,
  438586865, 444096211, 449581724, 455043313, 460480888, 465894361, 471283642, 476648646, 481989285, 487305474,
  492597129, 497864164, 503106498, 508324047, 513516730, 518684467, 523827177, 528944783, 534037204, 539104365,
  544146188, 549162598, 554153520, 559118880, 564058604, 568972620, 573860856, 578723242, 583559707, 588370182,
  593154599, 597912890, 602644988, 607350828, 612030344, 616683472, 621310148, 625910309, 630483894, 635030841,
  639551090, 644044582, 648511257, 652951057, 657363926, 661749808, 666108645, 670440385, 674744972, 679022355,
  683272480, 687495296, 691690753, 695858801, 699999390, 704112474, 708198005, 712255936, 716286222, 720288818,
  724263681, 728210767, 732130034, 736021441, 739884948, 743720514, 747528102, 751307674, 755059192, 758782619,
  762477922, 766145065, 769784015, 773394739, 776977205, 780531382, 784057240, 787554749, 791023881, 794464608,
  797876903, 801260740, 804616095, 807942942, 811241258, 814511021, 817752209, 820964800, 824148775, 827304114,
  830430798, 833528810, 836598133, 839638750, 842650647, 845633809, 848588223, 851513874, 854410753, 857278846,
  860118143, 862928636, 865710314, 868463171, 871187197, 873882388, 876548737, 879186238, 881794889, 884374684,
  886925623, 889447701, 891940919, 894405276, 896840772, 899247408, 901625185, 903974107, 906294176, 908585396,
  910847772, 913081310, 915286014, 917461893, 919608953, 921727203, 923816651, 925877307, 927909181, 929912285,
  931886629, 933832226, 935749089, 937637231, 939496667, 941327412, 943129481, 944902889, 946647655, 948363796,
  950051329, 951710274, 953340649, 954942475, 956515772, 958060561, 959576865, 961064705, 962524105, 963955088,
  965357677, 966731899, 968077778, 969395340, 970684612, 971945620, 973178392, 974382957, 975559342, 976707577,
  977827691, 978919716, 979983681, 981019619, 982027560, 983007537, 983959584, 984883733, 985780018, 986648473,
  987489134, 988302036, 989087217, 989844714, 990574567, 991276815, 991951501, 992598665, 993218352, 993810606,
  994375471, 994912995, 995423222, 995906203, 996361984, 996790616, 997192150, 997566636, 997914126, 998234674,
  998528333, 998795158, 999035203, 999248525, 999435180, 999595225, 999728720, 999835722, 999916290, 999970485,
  999998368, 1000000000, 999975442, 999924758, 999848011, 999745263, 999616580, 999462026, 999281666, 999075567,
  998843794, 998586416, 998303498, 997995109, 997661318, 997302192, 996917802, 996508217, 996073506, 995613741,
  995128992, 994619331, 994084830, 993525559, 992941593, 992333002, 991699862, 991042244, 990360223, 989653874,
  988923269, 988168484, 987389594, 986586674, 985759799, 984909046, 984034490, 983136208, 982214276, 981268770,
  980299768, 979307347, 978291585, 977252558, 976190344, 975105022, 973996670, 972865365, 971711186, 970534212,
  969334521, 968112193, 966867306, 965599939, 964310172, 962998084, 961663754, 960307262, 958928687, 957528110,
  956105609, 954661266, 953195159, 951707369, 950197976, 948667060, 947114701, 945540980, 943945976, 942329770,
  940692442, 939034072, 937354741, 935654529, 933933517, 932191784, 930429411, 928646479, 926843067, 925019257,
  923175127, 921310759, 919426233, 917521628, 915597025, 913652504, 911688146, 909704029, 907700234, 905676841,
  903633930, 901571580, 899489871, 897388882, 895268694, 893129385, 890971035, 888793723, 886597528, 884382529,
  882148871, 879896698, 877626152, 875337373, 873030504, 870705682, 868363045, 866002732, 863624877, 861229615,
  858817081, 856387408, 853940727, 851477169, 848996864, 846499941, 843986527, 841456749, 838910734, 836348606,
  833770490, 831176507, 828566781, 825941431, 823300580, 820644345, 817972845, 815286197, 812584519, 809867925,
  807136530, 804390449, 801629794, 798854677, 796065209, 793261502, 790443664, 787611804, 784766030, 781906449,
  779033167, 776146290, 773245922, 770332167, 767405128, 764464908, 761511606, 758545325, 755566164, 752574222,
  749569598, 746552388, 743522691, 740480601, 737426214, 734359625, 731280927, 728190214, 725087579, 721973112,
  718846905, 715709049, 712559632, 709398744, 706226473, 703042907, 699848132, 696642234, 693425300, 690197414,
  686958660, 683709123, 680448884, 677178026, 673896631, 670604781, 667302554, 663990032, 660667293, 657334417,
  653991480, 650638560, 647275735, 643903080, 640520671, 637128583, 633726891, 630315668, 626894987, 623464922,
  620025544, 616576926, 613119138, 609652251, 606176334, 602691458, 599197691, 595695102, 592183758, 588663727,
  585135075, 581597870, 578052176, 574498059, 570935584, 567364816, 563785817, 560198651, 556603381, 553000070,
  549388779, 545769570, 542142503, 538507639, 534865038, 531214760, 527556863, 523891406, 520218447, 516538045,
  512850255, 509155136, 505452744, 501743133, 498026361, 494302481, 490571550, 486833620, 483088746, 479343872,
  475598998, 471854124, 468109250, 464364376, 460619502, 456874628, 453129754, 449384880, 445640006, 441895132,
  438150258, 434405384, 430660510, 426915636, 423170762, 419425888, 415681014, 411936140, 408191266, 404446392,
  400701518, 396956644, 393211770, 389466896, 385722022, 381977148, 378232274, 374487400, 370742526, 366997652,
  363252778, 359507904, 355763030, 352018156, 348273282, 344528408, 340783534, 337038660, 333293786, 329548912,
  325804038, 322059164, 318314290, 314569416, 310824542, 307079668, 303334794, 299589920, 295845046, 292100172,
  288355298, 284610424, 280865550, 277120676, 273375802, 269630928, 265886054, 262141180, 258396306, 254651432,
  250906558, 247161684, 243416810, 239671936, 235927062, 232182188, 228437314, 224692440, 220947566, 217202692,
  213457818, 209712944, 205968070, 202223196, 198478322, 194733448, 190988574, 187243700, 183498826, 179753952,
  176009078, 172264204, 168519330, 164774456, 161029582, 157284708, 153539834, 149794960, 146050086, 142305212,
  138560338, 134815464, 131070590, 127325716, 123580842, 119835968, 116091094, 112346220, 108601346, 104856472,
  101111598, 97366724, 93621850, 89876976, 86132102, 82387228, 78642354, 74897480, 71152606, 67407732,
  63662858, 59917984, 56173110, 52428236, 48683362, 44938488, 41193614, 37448740, 33703866, 29958992,
  26214118, 22469244, 18724370, 14979496, 11234622, 7489748, 3744874, 0]

private def u130 : List Nat :=
[0, 226115791, 451512099, 676188922, 900146258, 1123384105, 1345902460, 1567701321, 1788780684, 2009140547,
  2228780907, 2447701761, 2665903106, 2883384939, 3100147256, 3316190054, 3531513330, 3746117081, 3960001303, 4173165993,
  4385611148, 4597336765, 4808342840, 5018629370, 5228196352, 5437043783, 5645171660, 5852579981, 6059268742, 6265237941,
  6470487575, 6675017641, 6878828138, 7081919063, 7284290414, 7485942190, 7686874389, 7887087010, 8086580051, 8285353511,
  8483407390, 8680741687, 8877356401, 9073251533, 9268427082, 9462883049, 9656619435, 9849636241, 10041933468, 10233511117,
  10424369190, 10614507689, 10803926617, 10992625975, 11180605766, 11367865994, 11554406662, 11740227774, 11925329334, 12109711345,
  12293373813, 12476316742, 12658540137, 12840044004, 13020828348, 13200893175, 13380238491, 13558864302, 13736770615, 13913957436,
  14090424772, 14266172631, 14441201020, 14615509946, 14789099416, 14961969439, 15134120022, 15305551173, 15476262900, 15646255212,
  15815528116, 15984081620, 16151915733, 16319030462, 16485425816, 16651101802, 16816058428, 16980295702, 17143813631, 17306612222,
  17468691482, 17630051418, 17790692035, 17950613340, 18109815338, 18268298034, 18426061432, 18583105537, 18739430351, 18895035876,
  19049922115, 19204089068, 19357536735, 19510265115, 19662274206, 19813564005, 19964134507, 20113985707, 20263117598, 20411530170,
  20559223414, 20706197318, 20852451867, 20997987047, 21142802842, 21286899233, 21430276203, 21572933732, 21714871799, 21856090384,
  21996589465, 22136369020, 22275429027, 22413769464, 22551390308, 22688291537, 22824473128, 22959935059, 23094677309, 23228699855,
  23362002677, 23494585754, 23626449066, 23757592594, 23888016319, 24017720223, 24146704290, 24274968503, 24402512848, 24529337310,
  24655441876, 24780826535, 24905491275, 25029436088, 25152660964, 25275165897, 25396950882, 25518015914, 25638360989, 25757986106,
  25876891265, 25995076467, 26112541714, 26229287011, 26345312363, 26460617777, 26575203262, 26689068828, 26802214487, 26914640252,
  27026346137, 27137332159, 27247598335, 27357144685, 27465971228, 27574077987, 27681464985, 27788132247, 27894079798, 27999307666,
  28103815879, 28207604466, 28310673458, 28413022886, 28514652783, 28615563183, 28715754120, 28815225629, 28913977746, 29012010509,
  29109323954, 29205918120, 29301793046, 29396948770, 29491385332, 29585102771, 29678101128, 29770380442, 29861940753, 29952782101,
  30042904526, 30132308066, 30220992761, 30308958650, 30396205770, 30482734158, 30568543850, 30653634882, 30738007287, 30821661099,
  30904596349, 30986813067, 31068311282, 31149091020, 31229152305, 31308495160, 31387119605, 31465025658, 31542213334, 31618682645,
  31694433600, 31769466205, 31843780463, 31917376373, 31990253930, 32062413124, 32133853943, 32204576369, 32274580379, 32343865945,
  32412433035, 32480281609, 32547411623, 32613823025, 32679515758, 32744489757, 32808744950, 32872281257, 32935098589, 32997196850,
  33058575933, 33119235723, 33179176093, 33238396905, 33296898011, 33354679250, 33411740447, 33468081413, 33523701944, 33578601820,
  33632780803, 33686238672, 33738975225, 33790990278, 33842283662, 33892855225, 33942704830, 33991832362, 34040237714, 34087920797,
  34134881533, 34181119861, 34226635732, 34271429112, 34315499977, 34358848318, 34401474137, 34443377448, 34484558275, 34525016655,
  34564752634, 34603766269, 34642057626, 34679626782, 34716473821, 34752598837, 34788001932, 34822683216, 34856642806, 34889880828,
  34922397413, 34954192699, 34985266831, 35015619959, 35045252240, 35074163834, 35102354907, 35129825629, 35156576174, 35182606720,
  35207917449, 35232508551, 35256380227, 35279532681, 35301966117, 35323680741, 35344676759, 35364954378, 35384513803, 35403355239,
  35421478896, 35438884982, 35455573703, 35471545262, 35486799861, 35501337697, 35515158964, 35528263854, 35540652554, 35552325248,
  35563282113, 35573523323, 35583049045, 35591859442, 35599954671, 35607334881, 35614000218, 35619950821, 35625186821, 35629708341,
  35633515494, 35636608385, 35638987108, 35640651749, 35641602382, 35641839069, 35641361862, 35640170802, 35638265916, 35635647218,
  35632314709, 35628268377, 35623508196, 35618034124, 35611846102, 35604944057, 35597327897, 35588997513, 35579952778, 35570193546,
  35559719651, 35548530908, 35536627109, 35524008025, 35510673404, 35496622971, 35481856426, 35466373443, 35450173670, 35433256728,
  35415622208, 35397269673, 35378198654, 35358408652, 35337899132, 35316669525, 35294719225, 35272047587, 35248653927, 35224537517,
  35199697587, 35174133319, 35147843848, 35120828258, 35093085577, 35064614776, 35035414767, 35005484396, 34974822440, 34943427603,
  34911298511, 34878433705, 34844831633, 34810490645, 34775408979, 34739584753, 34703015951, 34665700404, 34627635767, 34588819485,
  34549253681, 34508940523, 34467882060, 34426080177, 34383536807, 34340253846, 34296233873, 34251478107, 34205988373, 34159766462,
  34112814125, 34065133077, 34016724995, 33967591519, 33917734252, 33867154714, 33815854433, 33763834898, 33711097563, 33657643842,
  33603475112, 33548592664, 33492997798, 33436691777, 33379675826, 33321951130, 33263518786, 33204379902, 33144535547, 33083986751,
  33022734504, 32960779757, 32898123421, 32834766365, 32770709367, 32705953216, 32640498660, 32574346408, 32507497124, 32439951433,
  32371710592, 32302776374, 32233149143, 32162829336, 32091817228, 32020113052, 31947717113, 31874629552, 31800850464, 31726380629,
  31651220043, 31575368654, 31498826362, 31421593019, 31343668427, 31265052338, 31185744586, 31105744820, 31025052637, 30943667580,
  30861589277, 30778817162, 30695350614, 30611189097, 30526331874, 30440778591, 30354528536, 30267580786, 30179934356, 30091588196,
  30002541192, 29912792323, 29822340340, 29731183922, 29639321679, 29546752148, 29453473963, 29359485507, 29264785086, 29169370923,
  29073241424, 28976394781, 28878828699, 28780541210, 28681530160, 28581793125, 28481327899, 28380131829, 28278202556, 28175537167,
  28072132934, 27967986928, 27863096083, 27757457235, 27651067056, 27543922049, 27436018598, 27327352933, 27217921124, 27107719089,
  26996742530, 26884987149, 26772448258, 26659120958, 26545000130, 26430080420, 26314356221, 26197821664, 26080470589, 25962296534,
  25843292708, 25723452053, 25602767013, 25481229613, 25358831426, 25235563523, 25111416423, 24986380038, 24860443600, 24733595611,
  24605823653, 24477114319, 24347453060, 24216823978, 24085209587, 23952590446, 23818944711, 23684247471, 23548469029, 23412214939,
  23275493123, 23138290202, 23000587192, 22862392034, 22723701847, 22584607327, 22444934173, 22304762672, 22164089811, 22022912538,
  21881227757, 21739032331, 21596323077, 21453096770, 21309344234, 21165068057, 21020264871, 20874931258, 20729063751, 20582658831,
  20435706735, 20288210036, 20140165053, 19991568060, 19842415249, 19692696297, 19542413765, 19391563687, 19240142009, 19088144622,
  18935567351, 18782405952, 18628656110, 18474306510, 18319359625, 18163810917, 18007655767, 17850889475, 17693507259, 17535592027,
  17377212156, 17218186308, 17058524095, 16898205238, 16737224237, 16575590878, 16413284074, 16250298032, 16086721868, 15922454390,
  15757489417, 15591820673, 15425441720, 15258346003, 15090526845, 14921994543, 14752724934, 14582710897, 14411945116, 14240438146,
  14068164306, 13895115807, 13721303357, 13546700018, 13371354983, 13195221393, 13018270992, 12840494775, 12661883464, 12482427563,
  12302138182, 12120984410, 11938955965, 11756042307, 11572232555, 11387538021, 11201924691, 11015380708, 10827893884, 10639485961,
  10450127789, 10259753985, 10068405097, 9876054653, 9682665538, 9488263611, 9292788712, 9096276265, 8898651875, 8699936743,
  8500102077, 8299127054, 8096995764, 7893683934, 7689166087, 7483423326, 7276432016, 7068167657, 6858606525, 6647716309,
  6435492973, 6221881186, 6006849119, 5790363214, 5572387737, 5352884493, 5131813702, 4909131809, 4684793389, 4458749103,
  4230957505, 4001346731, 3769854983, 3536415232, 3300953956, 3063390466, 2823636337, 2581593007, 2337154916, 2090190969,
  1840560201, 1588100510, 1332622310, 1073903080, 811671160, 545594772, 275253449, 0]

private def c169_out : List Nat :=
[0, 204568360, 408500806, 611797046, 814456789, 1016479744, 1217865621, 1418614130, 1618724981, 1818197887,
  2017032559, 2215228711, 2412786056, 2609704309, 2805983186, 3001622403, 3196621678, 3390980729, 3584699275, 3777777037,
  3970213737, 4162009097, 4353162841, 4543674694, 4733544382, 4922771632, 5111356173, 5299297735, 5486596048, 5673250845,
  5859261859, 6044628825, 6229351480, 6413429560, 6596862805, 6779650954, 6961793750, 7143290935, 7324142253, 7504347450,
  7683906273, 7862818471, 8041083794, 8218701993, 8395672821, 8571996032, 8747671381, 8922698626, 9097077524, 9270807835,
  9443889321, 9616321743, 9788104865, 9959238452, 10129722270, 10299556087, 10468739671, 10637272792, 10805155221, 10972386730,
  11138967093, 11304896084, 11470173478, 11634799053, 11798772586, 11962093855, 12124762640, 12286778722, 12448141882, 12608851903,
  12768908567, 12928311658, 13087060961, 13245156261, 13402597344, 13559383996, 13715516005, 13870993157, 14025815240, 14179982043,
  14333493354, 14486348962, 14638548655, 14790092222, 14940979453, 15091210136, 15240784060, 15389701014, 15537960786, 15685563165,
  15832507937, 15978794890, 16124423811, 16269394485, 16413706697, 16557360231, 16700354871, 16842690398, 16984366593, 17125383235,
  17265740102, 17405436971, 17544473616, 17682849809, 17820565322, 17957619922, 18094013376, 18229745447, 18364815896, 18499224482,
  18632970958, 18766055077, 18898476586, 19030235230, 19161330748, 19291762876, 19421531345, 19550635882, 19679076207, 19806852034,
  19933963073, 20060409025, 20186189584, 20311304437, 20435753284, 20559535840, 20682651836, 20805101016, 20926883136, 21047997965,
  21168445282, 21288224880, 21407336563, 21525780145, 21643555453, 21760662324, 21877100606, 21992870158, 22107970849, 22222402558,
  22336165175, 22449258598, 22561682736, 22673437507, 22784522839, 22894938667, 23004684937, 23113761603, 23222168629, 23329905987,
  23436973658, 23543371629, 23649099896, 23754158462, 23858547339, 23962266544, 24065316103, 24167696048, 24269406417, 24370447256,
  24470818617, 24570520558, 24669553143, 24767916443, 24865610534, 24962635497, 25058991420, 25154678396, 25249696521, 25344045901,
  25437726642, 25530738857, 25623082662, 25714758178, 25805765530, 25896104847, 25985776262, 26074779911, 26163115934, 26250784474,
  26337785678, 26424119695, 26509786678, 26594786782, 26679120164, 26762786984, 26845787405, 26928121590, 27009789706, 27090791920,
  27171128402, 27250799322, 27329804852, 27408145165, 27485820435, 27562830837, 27639176546, 27714857737, 27789874587, 27864227271,
  27937915965, 28010940844, 28083302084, 28154999862, 28226034361, 28296405762, 28366114244, 28435159985, 28503543161, 28571263946,
  28638322511, 28704719026, 28770453659, 28835526577, 28899937943, 28963687916, 29026776653, 29089204306, 29150971023, 29212076949,
  29272522224, 29332306983, 29391431358, 29449895475, 29507699455, 29564843413, 29621327461, 29677151703, 29732316240, 29786821166,
  29840666570, 29893852534, 29946379131, 29998246429, 30049454487, 30100003358, 30149893085, 30199123704, 30247695241, 30295607715,
  30342861134, 30389455499, 30435390798, 30480667012, 30525284112, 30569242055, 30612540789, 30655180251, 30697160364, 30738481040,
  30779142178, 30819143664, 30858485370, 30897167155, 30935188863, 30972550323, 31009251348, 31045291736, 31080671267, 31115389706,
  31149446797, 31182842268, 31215575828, 31247647164, 31279055945, 31309801818, 31339884407, 31369303313, 31398058113, 31426148358,
  31453573574, 31480333258, 31506426878, 31531853873, 31556613651, 31580705585, 31604129013, 31626883237, 31648967519, 31670381080,
  31691123097, 31711192698, 31730588964, 31749310919, 31767357530, 31784727700, 31801420263, 31817433977, 31832767515, 31847419453,
  31861388260, 31874672270, 31887273230, 31899193230, 31910434511, 31920998740, 31930887565, 31940102586, 31948645410, 31956517623,
  31963720790, 31970256456, 31976126119, 31981331283, 31985873431, 31989754027, 31992974512, 31995536282, 31997440685, 31998689102,
  31999282948, 31999223509, 31998512021, 31997149811, 31995138159, 31992478350, 31989171792, 31985219672, 31980623127, 31975383303,
  31969501383, 31962978470, 31955815647, 31948013976, 31939574498, 31930498232, 31920786208, 31910439432, 31899458861, 31887845429,
  31875600080, 31862723737, 31849217364, 31835081840, 31820317927, 31804926429, 31788908128, 31772264339, 31754995337, 31737101870,
  31718584665, 31699444425, 31679681832, 31659297545, 31638292200, 31616666410, 31594420731, 31571555729, 31548071949, 31523969911,
  31499250112, 31473913025, 31447959063, 31421388650, 31394202188, 31366400054, 31337982599, 31308950111, 31279302893, 31249041221,
  31218165346, 31186675494, 31154571863, 31121854627, 31088523931, 31054579855, 31020022490, 30984851902, 30949068128, 30912671177,
  30875661031, 30838038161, 30799803440, 30760956663, 30721497684, 30681426236, 30640742023, 30599444807, 30557534228, 30515009892,
  30471871937, 30428119899, 30383753282, 30338771554, 30293174150, 30246960467, 30200129869, 30152681782, 30104615494, 30055930255,
  30006625275, 29956699831, 29906153054, 29854984033, 29803191925, 29750775733, 29697734758, 29644068026, 29589774403, 29534852708,
  29479301711, 29423120135, 29366306774, 29308860247, 29250779121, 29192061908, 29132707065, 29072713125, 29012078428, 28950801254,
  28888879820, 28826312483, 28763097436, 28699232498, 28634715738, 28569545082, 28503718246, 28437233115, 28370087229, 28302278352,
  28233803822, 28164661116, 28094847557, 28024360360, 27953196662, 27881353474, 27808827672, 27735616040, 27661715240, 27587121809,
  27511832164, 27435842551, 27359149215, 27281748095, 27203634964, 27124805424, 27045254888, 26964978572, 26883971483, 26802228401,
  26719743865, 26636512156, 26552527341, 26467783098, 26382272774, 26295989359, 26208925447, 26121073198, 26032424293, 25942969877,
  25852700521, 25761606073, 25669675604, 25576897284, 25483258228, 25388744299, 25293339826, 25197027246, 25099786568, 25001593709,
  24903011309, 24804099207, 24704884649, 24605273214, 24505263099, 24404848215, 24304030987, 24202809556, 24101182042, 23999146544,
  23896696755, 23793835126, 23690559696, 23586868484, 23482759488, 23378226162, 23273261877, 23167873675, 23062068683, 22955826290,
  22849139637, 22742025271, 22634476301, 22526495266, 22418103856, 22309266294, 22199975437, 22090233777, 21980048741, 21869408124,
  21758309497, 21646750390, 21534728326, 21422240785, 21309290322, 21195874388, 21081985229, 20967620189, 20852781855, 20737467540,
  20621685163, 20505421343, 20388657092, 20271400350, 20153648232, 20035491432, 19916755646, 19797521157, 19677784951, 19557543971,
  19436795119, 19315535254, 19193761192, 19071469702, 18948651607, 18825309490, 18701439980, 18577039656, 18452105048, 18326632632,
  18200612643, 18074047649, 17946933965, 17819267862, 17691045527, 17562256635, 17432903741, 17302982876, 17172489981, 17041420943,
  16909771582, 16777537650, 16644714827, 16511291794, 16377271019, 16242647959, 16107417990, 15971576407, 15835118423, 15698126940,
  15560670329, 15422567247, 15283827300, 15144430204, 15004370452, 14863657825, 14722271229, 14580204864, 14437547840, 14294198957,
  14150152029, 14005400771, 13859938739, 13713759370, 13566855979, 13419238855, 13270883828, 13121783768, 12971931350, 12821337119,
  12669975387, 12517838354, 12364936719, 12211243534, 12056807981, 11901583191, 11745540897, 11588672083, 11430967459, 11272417516,
  11113033352, 10952784043, 10791659294, 10629648550, 10466740917, 10302947691, 10138234842, 9972590498, 9806002454, 9638492433,
  9470031268, 9300553557, 9130099828, 8958643587, 8786147698, 8612637998, 8438054303, 8262432012, 8085696703, 7907869550,
  7728921732, 7548832396, 7367585600, 7185157036, 7001521190, 6816659128, 6630547174, 6443160785, 6254476190, 6064461030,
  5873111215, 5680371357, 5486209566, 5290592218, 5093483507, 4894845161, 4694637315, 4492816321, 4289336650, 4084148852,
  3877211354, 3668452152, 3457809290, 3245215560, 3030597236, 2813873392, 2594955327, 2373744155, 2150133924, 1923993062,
  1695180008, 1463531891, 1228858103, 990934690, 749487843, 504182202, 254590139, 0]

private def c170_out : List Nat :=
[0, 190895567, 381185820, 570870710, 759950188, 948424205, 1136292715, 1323555673, 1510213033, 1696264753,
  1881710789, 2066551101, 2250785648, 2434414391, 2617437292, 2799854314, 2981665422, 3162870580, 3343469755, 3523462914,
  3702850026, 3881631060, 4059805986, 4237374776, 4414337403, 4590693840, 4766444062, 4941588044, 5116125762, 5290057195,
  5463382320, 5636101117, 5808213566, 5979719648, 6150619345, 6320912641, 6490599519, 6659679963, 6828153960, 6996021495,
  7163282556, 7329937130, 7495985206, 7661426773, 7826261821, 7990490341, 8154112323, 8317127760, 8479536643, 8641338966,
  8802534721, 8963123903, 9123106505, 9282482522, 9441251948, 9599414779, 9756971009, 9913920634, 10070263650, 10226000052,
  10381129837, 10535653000, 10689569536, 10842879442, 10995582713, 11147679345, 11299169332, 11450052670, 11600329353, 11749999376,
  11899062732, 12047519414, 12195369416, 12342612729, 12489249344, 12635279253, 12780702445, 12925518909, 13069728633, 13213331603,
  13356327806, 13498717226, 13640499847, 13781675650, 13922244617, 14062206726, 14201561954, 14340310278, 14478451671, 14615986106,
  14752913553, 14889233979, 15024947351, 15160053632, 15294552783, 15428444763, 15561729527, 15694407029, 15826477219, 15957940045,
  16088795450, 16219043374, 16348683755, 16477716527, 16606141618, 16733958955, 16861168458, 16987770044, 17113763626, 17239149111,
  17363926401, 17488095392, 17611655976, 17734608037, 17856951455, 17978686101, 18099811840, 18220328530, 18340236020, 18459534150,
  18578222751, 18696301665, 18813770741, 18930629842, 19046878841, 19162517621, 19277546074, 19391964100, 19505771607, 19618968512,
  19731554739, 19843530220, 19954894896, 20065648715, 20175791631, 20285323607, 20394244613, 20502554625, 20610253625, 20717341603,
  20823818556, 20929684486, 21034939401, 21139583315, 21243616249, 21347038229, 21449849288, 21552049464, 21653638800, 21754617345,
  21854985152, 21954742279, 22053888790, 22152424751, 22250350234, 22347665315, 22444370074, 22540464595, 22635948965, 22730823276,
  22825087624, 22918742107, 23011786827, 23104221890, 23196047404, 23287263480, 23377870231, 23467867777, 23557256237, 23646035732,
  23734206386, 23821768324, 23908721675, 23995066568, 24080803135, 24165931509, 24250451824, 24334364216, 24417668821, 24500365778,
  24582455225, 24663937302, 24744812149, 24825079907, 24904740716, 24983794718, 25062242054, 25140082865, 25217317292, 25293945475,
  25369967554, 25445383669, 25520193958, 25594398559, 25667997609, 25740991244, 25813379597, 25885162800, 25956340985, 26026914281,
  26096882815, 26166246715, 26235006113, 26303161137, 26370711913, 26437658564, 26504001209, 26569739964, 26634874941, 26699406249,
  26763333995, 26826658282, 26889379209, 26951496870, 27013011354, 27073922746, 27134231124, 27193936563, 27253039132, 27311538893,
  27369435904, 27426730216, 27483421875, 27539510919, 27594997382, 27649881289, 27704162660, 27757841510, 27810917845, 27863391664,
  27915262957, 27966531707, 28017197887, 28067261464, 28116722394, 28165580624, 28213836092, 28261488727, 28308538447, 28354985161,
  28400828765, 28446069148, 28490706186, 28534739743, 28578169672, 28620995814, 28663217996, 28704836033, 28745849727, 28786258866,
  28826063224, 28865262559, 28903856616, 28941845123, 28979227794, 29016004324, 29052174392, 29087737659, 29122693769, 29157042345,
  29190782992, 29223915294, 29256438815, 29288353097, 29319657660, 29350351999, 29380435585, 29409907863, 29438768253, 29467016145,
  29494650901, 29521671853, 29548078301, 29573869512, 29599044716, 29623603108, 29647543843, 29670866033, 29693568748, 29715651010,
  29737111791, 29757950009, 29778164524, 29797754133, 29816717563, 29835053466, 29852760410, 29869836867, 29886281201, 29902091644,
  29917269644, 29931816629, 29945734372, 29959024796, 29971689255, 29983729087, 29995145585, 30005940049, 30016113760, 30025667982,
  30034603958, 30042922888, 30050625979, 30057714419, 30064189379, 30070052009, 30075303416, 30079944659, 30083976835, 30087401074,
  30090218380, 30092429709, 30094036110, 30095038585, 30095438145, 30095235922, 30094432832, 30093029743, 30091027533, 30088427118,
  30085229336, 30081435008, 30077044934, 30072059895, 30066480652, 30060307978, 30053542626, 30046185298, 30038236678, 30029697459,
  30020568315, 30010849964, 30000543039, 29989648059, 29978165586, 29966096162, 29953440859, 29940199717, 29926373249, 29911961947,
  29896966282, 29881386704, 29865223641, 29848477502, 29831148672, 29813237481, 29794744273, 29775669368, 29756013066, 29735775645,
  29714957359, 29693558403, 29671578988, 29649019300, 29625879504, 29602159740, 29577860086, 29552980636, 29527521460, 29501482603,
  29474864086, 29447665905, 29419888031, 29391530409, 29362592920, 29333075458, 29302977892, 29272300065, 29241041792, 29209202861,
  29176783550, 29143784537, 29110205429, 29076045893, 29041305476, 29005983698, 28970080138, 28933594254, 28896525473, 28858873749,
  28820638441, 28781818877, 28742414349, 28702424118, 28661847409, 28620683414, 28578931388, 28536590450, 28493659681, 28450138126,
  28406024896, 28361318957, 28316019235, 28270124724, 28223634268, 28176547005, 28128861803, 28080577371, 28031692372, 27982205422,
  27932115089, 27881420016, 27830118670, 27778209469, 27725690776, 27672560900, 27618818228, 27564460954, 27509487215, 27453895086,
  27397682780, 27340848351, 27283389479, 27225304096, 27166589990, 27107244744, 27047266106, 26986651485, 26925398513, 26863504397,
  26800966487, 26737781977, 26673947956, 26609461436, 26544319303, 26478518313, 26412055128, 26344926291, 26277128221, 26208657218,
  26139509414, 26069680939, 25999167620, 25927965122, 25856068936, 25783474370, 25710176534, 25636170333, 25561450445, 25486011311,
  25409847114, 25332951826, 25255319032, 25176941991, 25097813604, 25017926382, 24937272403, 24855843270, 24773630054, 24690623255,
  24606812656, 24522187265, 24436735199, 24350443523, 24263298060, 24175283106, 24086381077, 23996571977, 23905831741, 23814703704,
  23723186126, 23631338846, 23539189110, 23446642496, 23353697202, 23260347140, 23166594734, 23072438125, 22977875432, 22882904756,
  22787519788, 22691722980, 22595512372, 22498885981, 22401841806, 22304373302, 22206473838, 22108150458, 22009410288, 21910232716,
  21810610885, 21710561341, 21610077193, 21509160979, 21407834390, 21306061650, 21203835615, 21101158777, 20998038563, 20894462768,
  20790428962, 20685934677, 20580977435, 20475554716, 20369669074, 20263317961, 20156493623, 20049193404, 19941419892, 19833170398,
  19724452843, 19615253844, 19505554415, 19395362494, 19284675198, 19173583219, 19061912254, 18949742587, 18837071202, 18723895044,
  18610211014, 18496015971, 18381306730, 18266080062, 18150326788, 18034049493, 17917244804, 17799909302, 17682039515, 17563631920,
  17444676752, 17325176579, 17205127716, 17084526434, 16963368921, 16841644850, 16719356777, 16596500734, 16473072660, 16349068443,
  16224483903, 16099314793, 15973556792, 15847198580, 15720242627, 15592684389, 15464519242, 15335742481, 15206349319, 15076422657,
  14946030868, 14814992607, 14683317482, 14550985207, 14417990276, 14284342470, 14150020695, 14015019151, 13879426948, 13743142887,
  13606160780, 13468474344, 13330077134, 13190962587, 13051124017, 12910571715, 12769281509, 12627246270, 12484458673, 12340929264,
  12196632354, 12051560143, 11905723329, 11759094965, 11611724234, 11463564265, 11314586793, 11164782800, 11014142997, 10862657876,
  10710338534, 10557154046, 10403094119, 10248148197, 10092305385, 9935576980, 9777928952, 9619349429, 9459826206, 9299381007,
  9137984663, 8975571773, 8812182865, 8647791446, 8482360379, 8315915501, 8148396627, 7979839157, 7810168670, 7639406338,
  7467523342, 7294498827, 7120316852, 6944953109, 6768382085, 6590584844, 6411537711, 6231216143, 6049596370, 5866646031,
  5682361037, 5496686000, 5309589030, 5121036503, 4930992614, 4739419089, 4546276064, 4351519891, 4155105042, 3956982065,
  3757109389, 3555415009, 3351836968, 3146308060, 2938754557, 2729095535, 2517242292, 2303095941, 2086550531, 1867474491,
  1645726258, 1421142962, 1193533995, 962675403, 728293378, 490052559, 247525318, 0]

private def c171_out : List Nat :=
[0, 188188422, 375779797, 562774112, 749171356, 934971517, 1120174586, 1304780554, 1488789412, 1672201153,
  1855015770, 2037233257, 2218853609, 2399876822, 2580302892, 2760131816, 2939363592, 3117998220, 3296035698, 3473476027,
  3650319209, 3826565244, 4002214136, 4177265888, 4351720503, 4525577986, 4698838343, 4871501579, 5043567701, 5215036716,
  5385908632, 5556183457, 5725861201, 5894941873, 6063425483, 6231312043, 6398601563, 6565294055, 6731389532, 6896888006,
  7061789490, 7226093998, 7389801544, 7552912142, 7715425806, 7877342551, 8038662392, 8199385345, 8359511424, 8519040645,
  8677973024, 8836308577, 8994047319, 9151189265, 9307734431, 9463682833, 9619034486, 9773789405, 9927947605, 10081509101,
  10234473906, 10386842035, 10538613502, 10689788319, 10840366499, 10990348053, 11139732993, 11288521330, 11436713074, 11584308233,
  11731306816, 11877708830, 12023514281, 12168723174, 12313335514, 12457351303, 12600770543, 12743593235, 12885819377, 13027448967,
  13168482000, 13308918471, 13448758372, 13588001694, 13726648425, 13864698553, 14002152062, 14139008934, 14275269150, 14410932687,
  14545999521, 14680469624, 14814342967, 14947619516, 15080299236, 15212382087, 15343868028, 15474757013, 15605048992, 15734743913,
  15863841720, 15992342351, 16120245742, 16247551823, 16374260521, 16500371757, 16625885447, 16750801503, 16875119829, 16998840326,
  17121962887, 17244487399, 17366413742, 17487741790, 17608471408, 17728602453, 17848134774, 17967068209, 18085402607, 18203137825,
  18320273730, 18436810198, 18552747117, 18668084384, 18782821904, 18896959590, 19010497361, 19123435146, 19235772880, 19347510505,
  19458647972, 19569185237, 19679122264, 19788459023, 19897195491, 20005331651, 20112867493, 20219803012, 20326138209, 20431873092,
  20537007674, 20641541972, 20745476011, 20848809819, 20951543432, 21053676890, 21155210238, 21256143525, 21356476806, 21456210139,
  21555343586, 21653877214, 21751811094, 21849145300, 21945879910, 22042015006, 22137550673, 22232486999, 22326824076, 22420561999,
  22513700867, 22606240780, 22698181841, 22789524157, 22880267835, 22970412989, 23059959731, 23148908176, 23237258441, 23325010645,
  23412164908, 23498721351, 23584680098, 23670041274, 23754805005, 23838971417, 23922540637, 24005512794, 24087888017, 24169666436,
  24250848180, 24331433379, 24411422163, 24490814662, 24569611006, 24647811325, 24725415747, 24802424401, 24878837415, 24954654916,
  25029877029, 25104503880, 25178535592, 25251972287, 25324814086, 25397061107, 25468713468, 25539771284, 25610234667, 25680103732,
  25749378595, 25818059370, 25886146168, 25953639096, 26020538259, 26086843757, 26152555686, 26217674140, 26282199210, 26346130983,
  26409469542, 26472214964, 26534367323, 26595926686, 26656893116, 26717266671, 26777047403, 26836235358, 26894830576, 26952833092,
  27010242934, 27067060124, 27123284677, 27178916602, 27233955903, 27288402576, 27342256610, 27395517986, 27448186678, 27500262650,
  27551745858, 27602636251, 27652933768, 27702638338, 27751749882, 27800268310, 27848193523, 27895525412, 27942263857, 27988408727,
  28033959882, 28078917168, 28123280420, 28167049461, 28210224102, 28252804140, 28294789358, 28336179528, 28376974406, 28417173734,
  28456777238, 28495784630, 28534195606, 28572009845, 28609227009, 28645846743, 28681868672, 28717292405, 28752117529, 28786343612,
  28819970203, 28852996827, 28885422987, 28917248164, 28948471813, 28979093365, 29009112223, 29038527764, 29067339335, 29095546253,
  29123147804, 29150143241, 29176531781, 29202312606, 29227484857, 29252047636, 29276000000, 29299340959, 29322069474, 29344184453,
  29365684745, 29386569138, 29406836351, 29426485028, 29445513729, 29463920921, 29481704962, 29498864082, 29515399677, 29531313125,
  29546605787, 29561279365, 29575335711, 29588776113, 29601601842, 29613814126, 29625414199, 29636403277, 29646782559, 29656553224,
  29665716410, 29674273260, 29682224900, 29689572438, 29696316964, 29702459522, 29708001113, 29712942772, 29717285570, 29721030451,
  29724178314, 29726730149, 29728686900, 29730049520, 29730819084, 29730996451, 29730582433, 29729577852, 29727983569, 29725800368,
  29723029015, 29719670257, 29715724821, 29711193416, 29706076762, 29700375559, 29694090458, 29687222091, 29679771101, 29671738111,
  29663123788, 29653928716, 29644153365, 29633798248, 29622863858, 29611351217, 29599260320, 29586591633, 29573345600, 29559522646,
  29545123174, 29530147568, 29514596190, 29498469381, 29481767427, 29464490626, 29446639256, 29428213573, 29409213811, 29389640182,
  29369492840, 29348771953, 29327477666, 29305610102, 29283169360, 29260155479, 29236568513, 29212408492, 29187675421, 29162369283,
  29136490035, 29110037610, 29083011916, 29055412795, 29027240106, 28998493680, 28969173323, 28939278816, 28908809911, 28877766847,
  28846150261, 28813959728, 28781194879, 28747855230, 28713940267, 28679449536, 28644382463, 28608738444, 28572517398, 28535718654,
  28498341507, 28460385222, 28421849028, 28382732122, 28343033666, 28302752887, 28261888875, 28220440684, 28178407331, 28135787899,
  28092581327, 28048786515, 28004402432, 27959427894, 27913862014, 27867703634, 27820951438, 27773604065, 27725660109, 27677118114,
  27627976700, 27578234312, 27527889345, 27476940142, 27425384992, 27373222259, 27320450118, 27267066686, 27213070019, 27158458312,
  27103229599, 27047381543, 26990912059, 26933818918, 26876099687, 26817752099, 26758773548, 26699161650, 26638913600, 26578026733,
  26516498231, 26454325171, 26391504554, 26328033255, 26263908020, 26199125502, 26133682235, 26067574631, 26000798983, 25933351416,
  25865228055, 25796424722, 25726937079, 25656760616, 25585890639, 25514322259, 25442050381, 25369069687, 25295374621, 25220959372,
  25145817919, 25069943856, 24993330451, 24915970620, 24837856888, 24758981351, 24679335632, 24598910825, 24517697456, 24435685339,
  24352863517, 24269220146, 24184742336, 24099415964, 24013225387, 23926153092, 23838179170, 23749279664, 23659994088, 23570320711,
  23480257793, 23389865173, 23299170097, 23208078144, 23116587511, 23024692109, 22932394363, 22839692414, 22746584382, 22653068366,
  22559138059, 22464795912, 22370039964, 22274868234, 22179278720, 22083264876, 21986820073, 21889951354, 21792665844, 21694942933,
  21596775762, 21498180879, 21399151391, 21299689838, 21199817910, 21099499831, 20998728457, 20897506279, 20795840726, 20693719592,
  20591140447, 20488100822, 20384598240, 20280630181, 20176199200, 20071302748, 19965933071, 19860087513, 19753768662, 19646973829,
  19539710934, 19431966596, 19323721827, 19214984567, 19105751932, 18996114614, 18885898310, 18775183303, 18663966579, 18552245081,
  18440015712, 18327275330, 18214020750, 18100248742, 17985950129, 17871127494, 17755777466, 17639896624, 17523481498, 17406528564,
  17289028057, 17170982545, 17052388343, 16933241722, 16813538870, 16693269460, 16572436048, 16451034665, 16329061252, 16206511696,
  16083381817, 15959667368, 15835364027, 15710460476, 15584959183, 15458855605, 15332145118, 15204823017, 15076884516, 14948412515,
  14819475386, 14689891786, 14559671321, 14428793707, 14297253437, 14165060292, 14032193178, 13898646295, 13764508753, 13629679352,
  13494151906, 13357920130, 13220977581, 13083317694, 12944933785, 12805836143, 12666000598, 12525420020, 12384087084, 12242012336,
  12099170086, 11955552535, 11811170382, 11665996679, 11520080608, 11373375300, 11225852488, 11077503156, 10928318014, 10778287553,
  10627422871, 10475693044, 10323087777, 10169596515, 10015208364, 9859934620, 9703741253, 9546616391, 9388547829, 9229557291,
  9069615608, 8908657379, 8746723132, 8583786373, 8419809967, 8254819749, 8088755536, 7921652727, 7753436900, 7584129229,
  7413700893, 7242131039, 7069403725, 6895494643, 6720378280, 6544035700, 6366443228, 6187576321, 6007411208, 5825915530,
  5643085197, 5458864821, 5273222512, 5086124646, 4897535417, 4707416553, 4515728189, 4322426677, 4127466489, 3930798173,
  3732380157, 3532140438, 3330017058, 3125942810, 2919843968, 2711639606, 2501241023, 2288549333, 2073458584, 1855837204,
  1635543632, 1412414997, 1186260691, 956856760, 723929395, 487143237, 246070657, 0]

private def c172_m0 : List Nat :=
[0, 186595515, 372598907, 558010181, 742829344, 927056402, 1110691363, 1293734234, 1476185025, 1658043745,
  1839310404, 2019985014, 2200067585, 2379558130, 2558456661, 2736763192, 2914477737, 3091600311, 3268130929, 3444069607,
  3619416361, 3794171208, 3968334166, 4141905253, 4314884487, 4487271888, 4659067475, 4830271268, 5000883288, 5170903557,
  5340332095, 5509168925, 5677414069, 5845067550, 6012129392, 6178599617, 6344478250, 6509765315, 6674460836, 6838564838,
  7002077346, 7164998384, 7327327978, 7489066154, 7650212936, 7810768350, 7970732421, 8130105175, 8288886637, 8447076832,
  8604675785, 8761683522, 8918100066, 9073925442, 9229159675, 9383802788, 9537854804, 9691315746, 9844185637, 9996464498,
  10148152351, 10299249217, 10449755115, 10599670065, 10748994085, 10897727193, 11045869405, 11193420737, 11340381204, 11486750820,
  11632529597, 11777717546, 11922314677, 12066320998, 12209736517, 12352561239, 12494795169, 12636438309, 12777490659, 12917952218,
  13057822984, 13197102951, 13335792112, 13473890458, 13611397977, 13748314656, 13884640478, 14020375424, 14155519472, 14290072598,
  14424034775, 14557405972, 14690186156, 14822375289, 14953973332, 15084980241, 15215395968, 15345220461, 15474453665, 15603095520,
  15731145962, 15858604922, 15985472326, 16111748096, 16237432147, 16362524390, 16487024729, 16610933062, 16734249282, 16856973273,
  16979104914, 17100644075, 17221590618, 17341944396, 17461705253, 17580873042, 17699447625, 17817428872, 17934816661, 18051610882,
  18167811434, 18283418225, 18398431170, 18512850193, 18626675223, 18739906198, 18852543062, 18964585767, 19076034271, 19186888538,
  19297148540, 19406814255, 19515885666, 19624362763, 19732245541, 19839534002, 19946228152, 20052328004, 20157833576, 20262744890,
  20367061974, 20470784862, 20573913592, 20676448207, 20778388755, 20879735289, 20980487864, 21080646542, 21180211386, 21279182465,
  21377559851, 21475343618, 21572533846, 21669130617, 21765134016, 21860544132, 21955361056, 22049584882, 22143215708, 22236253634,
  22328698761, 22420551194, 22511811039, 22602478408, 22692553411, 22782036161, 22870926772, 22959225360, 23046932042, 23134046937,
  23220570165, 23306501847, 23391842105, 23476591061, 23560748839, 23644315563, 23727291358, 23809676349, 23891470661, 23972674418,
  24053287746, 24133310769, 24212743612, 24291586399, 24369839254, 24447502299, 24524575655, 24601059444, 24676953785, 24752258797,
  24826974598, 24901101302, 24974639024, 25047587875, 25119947966, 25191719405, 25262902298, 25333496751, 25403502874, 25472920773,
  25541750552, 25609992310, 25677646143, 25744712145, 25811190404, 25877081005, 25942384031, 26007099562, 26071227672, 26134768431,
  26197721904, 26260088150, 26321867223, 26383059173, 26443664043, 26503681871, 26563112689, 26621956524, 26680213395, 26737883315,
  26794966291, 26851462323, 26907371406, 26962693528, 27017428669, 27071576802, 27125137891, 27178111892, 27230498754, 27282298416,
  27333510808, 27384135851, 27434173457, 27483623529, 27532485958, 27580760627, 27628447408, 27675546161, 27722056738, 27767978977,
  27813312704, 27858057735, 27902213872, 27945780904, 27988758607, 28031146744, 28072945064, 28114153300, 28154771173, 28194798386,
  28234234627, 28273079568, 28311332865, 28348994154, 28386063055, 28422539169, 28458422077, 28493711341, 28528406503, 28562507082,
  28596012576, 28628922459, 28661236181, 28692953167, 28724072816, 28754594499, 28784517559, 28813841309, 28842565030, 28870687972,
  28898209349, 28925128339, 28951444081, 28977155674, 29002262173, 29026762586, 29050655874, 29073940944, 29096616646, 29118681768,
  29140135030, 29160975079, 29181200478, 29200809697, 29219801100, 29238172923, 29255926533, 29273063279, 29289584494, 29305491491,
  29320785924, 29335469597, 29349543752, 29363009616, 29375868372, 29388121211, 29399769305, 29410813809, 29421255860, 29431096553,
  29440336989, 29448978252, 29457021409, 29464467508, 29471317553, 29477572504, 29483233356, 29488301140, 29492776762, 29496661081,
  29499955048, 29502659568, 29504775557, 29506304050, 29507245870, 29507601791, 29507372599, 29506559119, 29505162098, 29503182266,
  29500620335, 29497476997, 29493752926, 29489448807, 29484565307, 29479103042, 29473062611, 29466444623, 29459249669, 29451478382,
  29443131314, 29434208903, 29424711630, 29414639958, 29403994874, 29392776345, 29380984805, 29368620669, 29355684332, 29342176167,
  29328096528, 29313445748, 29298224139, 29282431958, 29266069476, 29249136943, 29231634587, 29213562614, 29194921209, 29175710499,
  29155930626, 29135581708, 29114663842, 29093177103, 29071121503, 29048497071, 29025303812, 29001541707, 28977210714, 28952310766,
  28926841773, 28900803619, 28874196123, 28847019121, 28819272422, 28790955810, 28762069042, 28732611849, 28702584446, 28671987444,
  28640820396, 28609082913, 28576774492, 28543894599, 28510442761, 28476418384, 28441820845, 28406650043, 28370905288, 28334585858,
  28297691000, 28260219927, 28222171818, 28183545819, 28144341140, 28104556855, 28064192003, 28023245585, 27981716669, 27939604179,
  27896907001, 27853624089, 27809754246, 27765296568, 27720249885, 27674612868, 27628384143, 27581562292, 27534145849, 27486133420,
  27437523440, 27388314294, 27338504314, 27288091779, 27237075043, 27185452272, 27133221575, 27080380999, 27026928729, 26972862792,
  26918180846, 26862880797, 26806960411, 26750417250, 26693249040, 26635453171, 26577027254, 26517968481, 26458274184, 26397941541,
  26336967628, 26275349443, 26213083862, 26150167629, 26086597398, 26022369704, 25957480961, 25891927464, 25825705342, 25758810723,
  25691239434, 25622987144, 25554049348, 25484421362, 25414098305, 25343075093, 25271346418, 25198906738, 25125750256, 25051870967,
  24977262482, 24901918089, 24825830724, 24748992936, 24671396846, 24593034106, 24513895841, 24433972612, 24353254270, 24271729901,
  24189387709, 24106214858, 24022197283, 23937319411, 23851563809, 23764910659, 23677336120, 23589377217, 23501032244, 23412299470,
  23323177155, 23233725138, 23143970665, 23053819315, 22963269285, 22872314486, 22780957343, 22689195997, 22597028568, 22504453155,
  22411463451, 22318061907, 22224246562, 22130015435, 22035366524, 21940293283, 21844789083, 21748860966, 21652516059, 21555733751,
  21458507183, 21360852902, 21262764017, 21164243067, 21065311741, 20965934264, 20866103492, 20765821917, 20665096966, 20563916434,
  20462277891, 20360178869, 20257616890, 20154589434, 20051099056, 19947143206, 19842714131, 19737809175, 19632430926, 19526576695,
  19420254403, 19313450667, 19206146501, 19098349843, 18990057810, 18881361095, 18772085394, 18662310990, 18552034868, 18441253973,
  18329965206, 18218165426, 18105851448, 17993020043, 17879662032, 17765780000, 17651370575, 17536430336, 17420955813, 17304943482,
  17188383577, 17071278668, 16953625069, 16835419051, 16716656801, 16597327994, 16477435185, 16356974405, 16235941594, 16114332640,
  15992143364, 15869369517, 15746006779, 15622043831, 15497483141, 15372320166, 15246550282, 15120168784, 14993170885, 14865639486,
  14737642960, 14608999963, 14479720101, 14349783089, 14219183421, 14087930879, 13956004367, 13823398086, 13690201146, 13556312348,
  13421725504, 13286434331, 13150432384, 13013713100, 12876269794, 12738112755, 12599217813, 12459577837, 12319185503, 12178051357,
  12036149710, 11893472762, 11750031212, 11605798112, 11460822644, 11315057939, 11168475730, 11021067000, 10872822460, 10723732602,
  10573808523, 10423019299, 10271354635, 10118803976, 9965356428, 9811023287, 9655770523, 9499586264, 9342458304, 9184408368,
  9025407287, 8865389660, 8704396015, 8542399859, 8379364055, 8215314440, 8050190830, 7884028624, 7716753400, 7548386332,
  7378898599, 7208269348, 7036482636, 6863514156, 6689338395, 6513936417, 6337284547, 6159358243, 5980133733, 5799578657,
  5617688926, 5434409153, 5249707447, 5063550184, 4875901558, 4686723297, 4495975535, 4303614625, 4109595039, 3913867326,
  3716389913, 3517090796, 3315908019, 3112774374, 2907616135, 2700352376, 2490894396, 2279143308, 2064993162, 1848312385,
  1628959415, 1406771383, 1181557679, 953094351, 721107589, 485262033, 245130055, 0]

private def c172_out : List Nat :=
[0, 186589307, 372586510, 557991614, 742804625, 927025550, 1110654397, 1293691174, 1476135890, 1657988554,
  1839249177, 2019917770, 2199994344, 2379478912, 2558371486, 2736672080, 2914380709, 3091497387, 3268022129, 3443954951,
  3619295870, 3794044903, 3968202067, 4141767381, 4314740863, 4487122533, 4658912410, 4830110515, 5000716868, 5170731490,
  5340154404, 5508985631, 5677225194, 5844873116, 6011929420, 6178394129, 6344267268, 6509548861, 6674238932, 6838337506,
  7001844608, 7164760263, 7327084497, 7488817334, 7649958801, 7810508922, 7970467723, 8129835230, 8288611468, 8446796462,
  8604390237, 8761392818, 8917804230, 9073624497, 9228853644, 9383491694, 9537538671, 9690994598, 9843859497, 9996133390,
  10147816299, 10298908244, 10449409245, 10599319322, 10748638493, 10897366776, 11045504187, 11193050743, 11340006458, 11486371345,
  11632145417, 11777328686, 11921921161, 12065922851, 12209333764, 12352153905, 12494383278, 12636021885, 12777069727, 12917526803,
  13057393110, 13196668644, 13335353397, 13473447359, 13610950520, 13747862865, 13884184378, 14019915040, 14155054830, 14289603723,
  14423561692, 14556928706, 14689704732, 14821889734, 14953483671, 15084486499, 15214898170, 15344718633, 15473947833, 15602585709,
  15730632198, 15858087230, 15984950732, 16111222625, 16236902825, 16361991243, 16486487783, 16610392343, 16733704816, 16856425086,
  16978553032, 17100088523, 17221031422, 17341381582, 17461138848, 17580303072, 17698874116, 17816851850, 17934236152, 18051026912,
  18167224029, 18282827411, 18397836974, 18512252640, 18626074340, 18739302011, 18851935598, 18963975052, 19075420331, 19186271400,
  19296528230, 19406190798, 19515259089, 19623733092, 19731612803, 19838898223, 19945589359, 20051686223, 20157188833, 20262097211,
  20366411386, 20470131390, 20573257263, 20675789048, 20777726792, 20879070548, 20979820372, 21079976324, 21179538469, 21278506875,
  21376881614, 21474662761, 21571850395, 21668444598, 21764445456, 21859853056, 21954667491, 22048888854, 22142517243, 22235552758,
  22327995500, 22419845574, 22511103087, 22601768149, 22691840872, 22781321367, 22870209749, 22958506134, 23046210639, 23133323383,
  23219844486, 23305774069, 23391112253, 23475859162, 23560014919, 23643579648, 23726553473, 23808936520, 23890728913, 23971930777,
  24052542238, 24132563420, 24211994447, 24290835444, 24369086534, 24446747839, 24523819481, 24600301581, 24676194259, 24751497633,
  24826211821, 24900336938, 24973873098, 25046820412, 25119178991, 25190948943, 25262130374, 25332723391, 25402728103, 25472144616,
  25540973033, 25609213454, 25676865976, 25743930691, 25810407688, 25876297051, 25941598865, 26006313208, 26070440155, 26133979775,
  26196932133, 26259297289, 26321075297, 26382266206, 26442870060, 26502886896, 26562316746, 26621159637, 26679415588, 26737084612,
  26794166716, 26850661901, 26906570161, 26961891484, 27016625850, 27070773231, 27124333592, 27177306889, 27229693071, 27281492076,
  27332703835, 27383328269, 27433365289, 27482814798, 27531676689, 27579950843, 27627637131, 27674735415, 27721245546, 27767167362,
  27812500690, 27857245345, 27901401128, 27944967830, 27987945226, 28030333079, 28072131137, 28113339135, 28153956791, 28193983810,
  28233419880, 28272264673, 28310517844, 28348179030, 28385247850, 28421723906, 28457606778, 28492896028, 28527591198, 28561691807,
  28595197353, 28628107311, 28660421130, 28692138235, 28723258024, 28753779869, 28783703113, 28813027068, 28841751017, 28869874208,
  28897395856, 28924315138, 28950631194, 28976343122, 29001449977, 29025950768, 29049844455, 29073129945, 29095806088, 29117871672,
  29139325417, 29160165970, 29180391894, 29200001659, 29218993629, 29237366039, 29255120256, 29272257631, 29288779494, 29304687160,
  29319982282, 29334666664, 29348741549, 29362208162, 29375067687, 29387321314, 29398970215, 29410015546, 29420458443, 29430300001,
  29439541321, 29448183487, 29456227566, 29463674605, 29470525609, 29476781537, 29482443385, 29487512183, 29491988837, 29495874206,
  29499169241, 29501874847, 29503991940, 29505521555, 29506464513, 29506821590, 29506593572, 29505781282, 29504385469, 29502406862,
  29499846172, 29496704092, 29492981296, 29488678469, 29483796277, 29478335337, 29472296247, 29465679616, 29458486035, 29450716138,
  29442370475, 29433449485, 29423953649, 29413883430, 29403239814, 29392022768, 29380232727, 29367870105, 29354935297, 29341428677,
  29327350598, 29312701392, 29297481373, 29281690797, 29265329934, 29248399034, 29230898326, 29212828015, 29194188287, 29174979268,
  29155201100, 29134853902, 29113937770, 29092452778, 29070398939, 29047776282, 29024584812, 29000824509, 28976495332, 28951597214,
  28926130063, 28900093765, 28873488139, 28846313019, 28818568215, 28790253511, 28761368664, 28731913405, 28701887949, 28671292907,
  28640127831, 28608392333, 28576085909, 28543208026, 28509758210, 28475735868, 28441140376, 28405971633, 28370228949, 28333911602,
  28297018839, 28259549873, 28221503883, 28182880014, 28143677477, 28103895346, 28063532659, 28022588417, 27981061688, 27938951397,
  27896256429, 27852975738, 27809108127, 27764652692, 27719608263, 27673973511, 27627747063, 27580927499, 27533513353, 27485503232,
  27436895571, 27387688754, 27337881114, 27287470929, 27236456553, 27184836153, 27132607837, 27079769652, 27026319783, 26972256257,
  26917576732, 26862279115, 26806361170, 26749820460, 26692654711, 26634861313, 26576437876, 26517381593, 26457689795, 26397359661,
  26336388266, 26274772609, 26212509565, 26149595878, 26086028202, 26021803073, 25956916904, 25891365990, 25825146460, 25758254441,
  25690685762, 25622436090, 25553500922, 25483875572, 25413555160, 25342534602, 25270808589, 25198371580, 25125217777, 25051341176,
  24976735387, 24901393698, 24825309045, 24748473977, 24670880616, 24592520613, 24513385093, 24433464617, 24352749036, 24271227437,
  24188888022, 24105717956, 24021703174, 23936828103, 23851075309, 23764424975, 23676853260, 23588897180, 23500555031, 23411825081,
  23322705590, 23233256397, 23143504748, 23053356221, 22962809014, 22871857039, 22780502720, 22688744198, 22596579592, 22504007003,
  22411020122, 22317621401, 22223808880, 22129580576, 22034934488, 21939864071, 21844362695, 21748437402, 21652095319, 21555315835,
  21458092091, 21360440634, 21262354573, 21163836446, 21064907944, 20965533291, 20865705343, 20765426592, 20664704465, 20563526757,
  20461891038, 20359794840, 20257235685, 20154211053, 20050723498, 19946770472, 19842344221, 19737442089, 19632066664, 19526215257,
  19419895789, 19313094877, 19205793535, 19097999701, 18989710492, 18881016600, 18771743722, 18661972142, 18551698844, 18440920773,
  18329634830, 18217837874, 18105526720, 17992698139, 17879342952, 17765463744, 17651057142, 17536119727, 17420648027, 17304638520,
  17188081439, 17070979353, 16953328577, 16835125382, 16716365956, 16597039972, 16477149986, 16356692030, 16235662043, 16114055913,
  15991869461, 15869098438, 15745738524, 15621778399, 15497220533, 15372060382, 15246293322, 15119914648, 14992919573, 14865390998,
  14737397296, 14608757122, 14479480084, 14349545896, 14218949052, 14087699333, 13955775645, 13823172188, 13689978072, 13556092098,
  13421508078, 13286219729, 13150220606, 13013504146, 12876063663, 12737909448, 12599017329, 12459380177, 12318990667, 12177859345,
  12035960522, 11893286398, 11749847671, 11605617394, 11460644750, 11314882868, 11168303483, 11020897577, 10872655861, 10723568827,
  10573647572, 10422861172, 10271199332, 10118651497, 9965206772, 9810876454, 9655626513, 9499445077, 9342319941, 9184272829,
  9025274572, 8865259769, 8704268948, 8542275616, 8379242636, 8215195845, 8050075058, 7883915675, 7716643275, 7548279030,
  7378794121, 7208167693, 7036383805, 6863418149, 6689245212, 6513846058, 6337197012, 6159273531, 5980051845, 5799499593,
  5617612686, 5434335736, 5249636854, 5063482414, 4875836612, 4686661174, 4495916236, 4303558150, 4109541388, 3913816498,
  3716341909, 3517045616, 3315865662, 3112734841, 2907579426, 2700318491, 2490863335, 2279115071, 2064967748, 1848289795,
  1628939649, 1406754440, 1181543560, 953083055, 721099117, 485256385, 245127231, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 627 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 497 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 104101968 104908960 1000000 tailC_130_1024 497 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 348730675585 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    348730675585 * 806992 ^ 120 ≤ 3 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 3 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 627, (runPrimalTours 627 130 1024 120 (gsInitList180 627)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 627) (b := 130) (epsP := 1024) (s_sub_b := 497) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 104101968) (bp := 104908960) (p := 806992) (q := 1000000)
    (D := 1000000000) (A := 348730675585) (B := 3) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 627 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 458) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 627 170 44000 5 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 457) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 627 171 44000 4 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 456) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 627 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 455) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 627 172 44000 3 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 455) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 627 172 44000 17 c171_out = c172_out := by
  have ha0 : runPrimalTours 627 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 627 172 44000 17 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 627 172 44000 t c171_out) (show (17 : Nat) = 14 + 3 from rfl)).trans
      ((runPrimalTours_add 627 172 44000 14 3 c171_out).trans
        ((congrArg (runPrimalTours 627 172 44000 3) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 627 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 627 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 186587325 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 627 W14_D_FIN W14_EPS_172 (runCone 627 w14OuterCone c172_out) = 186587325 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 186587325 D24 (2600141 * 2600141) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 627 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 627 627 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 627 627 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 627, (gsSchedUQ24_180 627 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 627 w14OuterStages = (runPrimalTours 627 172 W14_EPS_172 17 (runPrimalTours 627 171 W14_EPS_172 4 (runPrimalTours 627 170 W14_EPS_172 5 (runPrimalTours 627 169 W14_EPS_172 3 (runPrimalTours 627 130 W14_EPS_PRE 120 (gsInitList180 627)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 627 w14OuterStages = (runPrimalTours 627 172 44000 17 (runPrimalTours 627 171 44000 4 (runPrimalTours 627 170 44000 5 (runPrimalTours 627 169 44000 3 (runPrimalTours 627 130 1024 120 (gsInitList180 627)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 627, (runPrimalTours 627 169 44000 3 (runPrimalTours 627 130 1024 120 (gsInitList180 627))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 627, (runPrimalTours 627 170 44000 5 (runPrimalTours 627 169 44000 3 (runPrimalTours 627 130 1024 120 (gsInitList180 627)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h1 r hr
  have h3 : ∀ r ≤ 627, (runPrimalTours 627 171 44000 4 (runPrimalTours 627 170 44000 5 (runPrimalTours 627 169 44000 3 (runPrimalTours 627 130 1024 120 (gsInitList180 627))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 17 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 627 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 627) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 627) (le_refl 627)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 627) (le_refl 627)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 186587325 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 627 W14_D_FIN W14_EPS_172
            (runCone 627 w14OuterCone (gsSchedUQ24_180 627 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 627 W14_D_FIN W14_EPS_172 (runCone 627 w14OuterCone c172_out) := hmono_n
      _ = 186587325 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((186587325 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2600141 * 2600141 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
