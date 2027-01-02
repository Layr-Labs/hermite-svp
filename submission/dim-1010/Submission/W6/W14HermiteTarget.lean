import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 1010` Hermite Multiplier (`gamma = 79003607 / 10000 = 7900.360700`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x3 -> 170x17 -> 171x6` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `301138966` (`gamma_exact = 7900.177829 <= 7900.360700`).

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
def W14_GAMMA_NUM : Nat := 79003607
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 17 W14_EPS_172
  , .primal 171 6 W14_EPS_172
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
[0, 2548620992, 5092190208, 7630707648, 10164173312, 12692587200, 15215949312, 17734259648, 20247518208, 22755724992,
  25258880000, 27756983232, 30250034688, 32738034368, 35220982272, 37698878400, 40171722752, 42639515328, 45102256128, 47559945152,
  50012582400, 52460167872, 54902701568, 57340183488, 59772613632, 62199992000, 64622318592, 67039593408, 69451816448, 71858987712,
  74261107200, 76658174912, 79050190848, 81437155008, 83819067392, 86195928000, 88567736832, 90934493888, 93296199168, 95652852672,
  98004454400, 100351004352, 102692502528, 105028948928, 107360343552, 109686686400, 112007977472, 114324216768, 116635404288, 118941540032,
  121242624000, 123538656192, 125829636608, 128115565248, 130396442112, 132672267200, 134943040512, 137208762048, 139469431808, 141725049792,
  143975616000, 146221130432, 148461593088, 150697003968, 152927363072, 155152670400, 157372925952, 159588129728, 161798281728, 164003381952,
  166203430400, 168398427072, 170588371968, 172773265088, 174953106432, 177127896000, 179297633792, 181462319808, 183621954048, 185776536512,
  187926067200, 190070546112, 192209973248, 194344348608, 196473672192, 198597944000, 200717164032, 202831332288, 204940448768, 207044513472,
  209143526400, 211237487552, 213326396928, 215410254528, 217489060352, 219562814400, 221631516672, 223695167168, 225753765888, 227807312832,
  229855808000, 231899251392, 233937643008, 235970982848, 237999270912, 240022507200, 242040691712, 244053824448, 246061905408, 248064934592,
  250062912000, 252055837632, 254043711488, 256026533568, 258004303872, 259977022400, 261944689152, 263907304128, 265864867328, 267817378752,
  269764838400, 271707246272, 273644602368, 275576906688, 277504159232, 279426360000, 281343508992, 283255606208, 285162651648, 287064645312,
  288961587200, 290853477312, 292740315648, 294622102208, 296498836992, 298370520000, 300237151232, 302098730688, 303955258368, 305806734272,
  307653158400, 309494530752, 311330851328, 313162120128, 314988337152, 316809502400, 318625615872, 320436677568, 322242687488, 324043645632,
  325839552000, 327630406592, 329416209408, 331196960448, 332972659712, 334743307200, 336508902912, 338269446848, 340024939008, 341775379392,
  343520768000, 345261104832, 346996389888, 348726623168, 350451804672, 352171934400, 353887012352, 355597038528, 357302012928, 359001935552,
  360696806400, 362386625472, 364071392768, 365751108288, 367425772032, 369095384000, 370759944192, 372419452608, 374073909248, 375723314112,
  377367667200, 379006968512, 380641218048, 382270415808, 383894561792, 385513656000, 387127698432, 388736689088, 390340627968, 391939515072,
  393533350400, 395122133952, 396705865728, 398284545728, 399858173952, 401426750400, 402990275072, 404548747968, 406102169088, 407650538432,
  409193856000, 410732121792, 412265335808, 413793498048, 415316608512, 416834667200, 418347674112, 419855629248, 421358532608, 422856384192,
  424349184000, 425836932032, 427319628288, 428797272768, 430269865472, 431737406400, 433199895552, 434657332928, 436109718528, 437557052352,
  438999334400, 440436564672, 441868743168, 443295869888, 444717944832, 446134968000, 447546939392, 448953859008, 450355726848, 451752542912,
  453144307200, 454531019712, 455912680448, 457289289408, 458660846592, 460027352000, 461388805632, 462745207488, 464096557568, 465442855872,
  466784102400, 468120297152, 469451440128, 470777531328, 472098570752, 473414558400, 474725494272, 476031378368, 477332210688, 478627991232,
  479918720000, 481204396992, 482485022208, 483760595648, 485031117312, 486296587200, 487557005312, 488812371648, 490062686208, 491307948992,
  492548160000, 493783319232, 495013426688, 496238482368, 497458486272, 498673438400, 499883338752, 501088187328, 502287984128, 503482729152,
  504672422400, 505857063872, 507036653568, 508211191488, 509380677632, 510545112000, 511704494592, 512858825408, 514008104448, 515152331712,
  516291507200, 517425630912, 518554702848, 519678723008, 520797691392, 521911608000, 523020472832, 524124285888, 525223047168, 526316756672,
  527405414400, 528489020352, 529567574528, 530641076928, 531709527552, 532772926400, 533831273472, 534884568768, 535932812288, 536976004032,
  538014144000, 539047232192, 540075268608, 541098253248, 542116186112, 543129067200, 544136896512, 545139674048, 546137399808, 547130073792,
  548117696000, 549100266432, 550077785088, 551050251968, 552017667072, 552980030400, 553937341952, 554889601728, 555836809728, 556778965952,
  557716070400, 558648123072, 559575123968, 560497073088, 561413970432, 562325816000, 563232609792, 564134351808, 565031042048, 565922680512,
  566809267200, 567690802112, 568567285248, 569438716608, 570305096192, 571166424000, 572022700032, 572873924288, 573720096768, 574561217472,
  575397286400, 576228303552, 577054268928, 577875182528, 578691044352, 579501854400, 580307612672, 581108319168, 581903973888, 582694576832,
  583480128000, 584260627392, 585036075008, 585806470848, 586571814912, 587332107200, 588087347712, 588837536448, 589582673408, 590322758592,
  591057792000, 591787773632, 592512703488, 593232581568, 593947407872, 594657182400, 595361905152, 596061576128, 596756195328, 597445762752,
  598130278400, 598809742272, 599484154368, 600153514688, 600817823232, 601477080000, 602131284992, 602780438208, 603424539648, 604063589312,
  604697587200, 605326533312, 605950427648, 606569270208, 607183060992, 607791800000, 608395487232, 608994122688, 609587706368, 610176238272,
  610759718400, 611338146752, 611911523328, 612479848128, 613043121152, 613601342400, 614154511872, 614702629568, 615245695488, 615783709632,
  616316672000, 616844582592, 617367441408, 617885248448, 618398003712, 618905707200, 619408358912, 619905958848, 620398507008, 620886003392,
  621368448000, 621845840832, 622318181888, 622785471168, 623247708672, 623704894400, 624157028352, 624604110528, 625046140928, 625483119552,
  625915046400, 626341921472, 626763744768, 627180516288, 627592236032, 627998904000, 628400520192, 628797084608, 629188597248, 629575058112,
  629956467200, 630332824512, 630704130048, 631070383808, 631431585792, 631787736000, 632138834432, 632484881088, 632825875968, 633161819072,
  633492710400, 633818549952, 634139337728, 634455073728, 634765757952, 635071390400, 635371971072, 635667499968, 635957977088, 636243402432,
  636523776000, 636799097792, 637069367808, 637334586048, 637594752512, 637849867200, 638099930112, 638344941248, 638584900608, 638819808192,
  639049664000, 639274468032, 639494220288, 639708920768, 639918569472, 640123166400, 640322711552, 640517204928, 640706646528, 640891036352,
  641070374400, 641244660672, 641413895168, 641578077888, 641737208832, 641891288000, 642040315392, 642184291008, 642323214848, 642457086912,
  642585907200, 642709675712, 642828392448, 642942057408, 643050670592, 643154232000, 643252741632, 643346199488, 643434605568, 643517959872,
  643596262400, 643669513152, 643737712128, 643800859328, 643858954752, 643911998400, 643959990272, 644002930368, 644040818688, 644073655232,
  644101440000, 644124172992, 644141854208, 644154483648, 644162061312, 644164587200, 644162061312, 644154483648, 644141854208, 644124172992,
  644101440000, 644073655232, 644040818688, 644002930368, 643959990272, 643911998400, 643858954752, 643800859328, 643737712128, 643669513152,
  643596262400, 643517959872, 643434605568, 643346199488, 643252741632, 643154232000, 643050670592, 642942057408, 642828392448, 642709675712,
  642585907200, 642457086912, 642323214848, 642184291008, 642040315392, 641891288000, 641737208832, 641578077888, 641413895168, 641244660672,
  641070374400, 640891036352, 640706646528, 640517204928, 640322711552, 640123166400, 639918569472, 639708920768, 639494220288, 639274468032,
  639049664000, 638819808192, 638584900608, 638344941248, 638099930112, 637849867200, 637594752512, 637334586048, 637069367808, 636799097792,
  636523776000, 636243402432, 635957977088, 635667499968, 635371971072, 635071390400, 634765757952, 634455073728, 634139337728, 633818549952,
  633492710400, 633161819072, 632825875968, 632484881088, 632138834432, 631787736000, 631431585792, 631070383808, 630704130048, 630332824512,
  629956467200, 629575058112, 629188597248, 628797084608, 628400520192, 627998904000, 627592236032, 627180516288, 626763744768, 626341921472,
  625915046400, 625483119552, 625046140928, 624604110528, 624157028352, 623704894400, 623247708672, 622785471168, 622318181888, 621845840832,
  621368448000, 620886003392, 620398507008, 619905958848, 619408358912, 618905707200, 618398003712, 617885248448, 617367441408, 616844582592,
  616316672000, 615783709632, 615245695488, 614702629568, 614154511872, 613601342400, 613043121152, 612479848128, 611911523328, 611338146752,
  610759718400, 610176238272, 609587706368, 608994122688, 608395487232, 607791800000, 607183060992, 606569270208, 605950427648, 605326533312,
  604697587200, 604063589312, 603424539648, 602780438208, 602131284992, 601477080000, 600817823232, 600153514688, 599484154368, 598809742272,
  598130278400, 597445762752, 596756195328, 596061576128, 595361905152, 594657182400, 593947407872, 593232581568, 592512703488, 591787773632,
  591057792000, 590322758592, 589582673408, 588837536448, 588087347712, 587332107200, 586571814912, 585806470848, 585036075008, 584260627392,
  583480128000, 582694576832, 581903973888, 581108319168, 580307612672, 579501854400, 578691044352, 577875182528, 577054268928, 576228303552,
  575397286400, 574561217472, 573720096768, 572873924288, 572022700032, 571166424000, 570305096192, 569438716608, 568567285248, 567690802112,
  566809267200, 565922680512, 565031042048, 564134351808, 563232609792, 562325816000, 561413970432, 560497073088, 559575123968, 558648123072,
  557716070400, 556778965952, 555836809728, 554889601728, 553937341952, 552980030400, 552017667072, 551050251968, 550077785088, 549100266432,
  548117696000, 547130073792, 546137399808, 545139674048, 544136896512, 543129067200, 542116186112, 541098253248, 540075268608, 539047232192,
  538014144000, 536976004032, 535932812288, 534884568768, 533831273472, 532772926400, 531709527552, 530641076928, 529567574528, 528489020352,
  527405414400, 526316756672, 525223047168, 524124285888, 523020472832, 521911608000, 520797691392, 519678723008, 518554702848, 517425630912,
  516291507200, 515152331712, 514008104448, 512858825408, 511704494592, 510545112000, 509380677632, 508211191488, 507036653568, 505857063872,
  504672422400, 503482729152, 502287984128, 501088187328, 499883338752, 498673438400, 497458486272, 496238482368, 495013426688, 493783319232,
  492548160000, 491307948992, 490062686208, 488812371648, 487557005312, 486296587200, 485031117312, 483760595648, 482485022208, 481204396992,
  479918720000, 478627991232, 477332210688, 476031378368, 474725494272, 473414558400, 472098570752, 470777531328, 469451440128, 468120297152,
  466784102400, 465442855872, 464096557568, 462745207488, 461388805632, 460027352000, 458660846592, 457289289408, 455912680448, 454531019712,
  453144307200, 451752542912, 450355726848, 448953859008, 447546939392, 446134968000, 444717944832, 443295869888, 441868743168, 440436564672,
  438999334400, 437557052352, 436109718528, 434657332928, 433199895552, 431737406400, 430269865472, 428797272768, 427319628288, 425836932032,
  424349184000, 422856384192, 421358532608, 419855629248, 418347674112, 416834667200, 415316608512, 413793498048, 412265335808, 410732121792,
  409193856000, 407650538432, 406102169088, 404548747968, 402990275072, 401426750400, 399858173952, 398284545728, 396705865728, 395122133952,
  393533350400, 391939515072, 390340627968, 388736689088, 387127698432, 385513656000, 383894561792, 382270415808, 380641218048, 379006968512,
  377367667200, 375723314112, 374073909248, 372419452608, 370759944192, 369095384000, 367425772032, 365751108288, 364071392768, 362386625472,
  360696806400, 359001935552, 357302012928, 355597038528, 353887012352, 352171934400, 350451804672, 348726623168, 346996389888, 345261104832,
  343520768000, 341775379392, 340024939008, 338269446848, 336508902912, 334743307200, 332972659712, 331196960448, 329416209408, 327630406592,
  325839552000, 324043645632, 322242687488, 320436677568, 318625615872, 316809502400, 314988337152, 313162120128, 311330851328, 309494530752,
  307653158400, 305806734272, 303955258368, 302098730688, 300237151232, 298370520000, 296498836992, 294622102208, 292740315648, 290853477312,
  288961587200, 287064645312, 285162651648, 283255606208, 281343508992, 279426360000, 277504159232, 275576906688, 273644602368, 271707246272,
  269764838400, 267817378752, 265864867328, 263907304128, 261944689152, 259977022400, 258004303872, 256026533568, 254043711488, 252055837632,
  250062912000, 248064934592, 246061905408, 244053824448, 242040691712, 240022507200, 237999270912, 235970982848, 233937643008, 231899251392,
  229855808000, 227807312832, 225753765888, 223695167168, 221631516672, 219562814400, 217489060352, 215410254528, 213326396928, 211237487552,
  209143526400, 207044513472, 204940448768, 202831332288, 200717164032, 198597944000, 196473672192, 194344348608, 192209973248, 190070546112,
  187926067200, 185776536512, 183621954048, 181462319808, 179297633792, 177127896000, 174953106432, 172773265088, 170588371968, 168398427072,
  166203430400, 164003381952, 161798281728, 159588129728, 157372925952, 155152670400, 152927363072, 150697003968, 148461593088, 146221130432,
  143975616000, 141725049792, 139469431808, 137208762048, 134943040512, 132672267200, 130396442112, 128115565248, 125829636608, 123538656192,
  121242624000, 118941540032, 116635404288, 114324216768, 112007977472, 109686686400, 107360343552, 105028948928, 102692502528, 100351004352,
  98004454400, 95652852672, 93296199168, 90934493888, 88567736832, 86195928000, 83819067392, 81437155008, 79050190848, 76658174912,
  74261107200, 71858987712, 69451816448, 67039593408, 64622318592, 62199992000, 59772613632, 57340183488, 54902701568, 52460167872,
  50012582400, 47559945152, 45102256128, 42639515328, 40171722752, 37698878400, 35220982272, 32738034368, 30250034688, 27756983232,
  25258880000, 22755724992, 20247518208, 17734259648, 15215949312, 12692587200, 10164173312, 7630707648, 5092190208, 2548620992,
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

private def sStar130 : List Nat :=
[0, 363555221, 726390937, 1088507148, 1449903854, 1810581055, 2170538751, 2529776942, 2888295628, 3246094809,
  3603174484, 3959534654, 4315175319, 4670096479, 5024298134, 5377780284, 5730542929, 6082586069, 6433909704, 6784513834,
  7134398459, 7483563579, 7832009194, 8179735304, 8526741909, 8873029009, 9218596604, 9563444694, 9907573279, 10250982359,
  10593671934, 10935642004, 11276892569, 11617423629, 11957235184, 12296327234, 12634699779, 12972352819, 13309286355, 13645500386,
  13980994912, 14315769933, 14649825449, 14983161460, 15315777966, 15647674967, 15978852463, 16309310454, 16639048940, 16968067922,
  17296367399, 17623947371, 17950807838, 18276948800, 18602370257, 18927072209, 19251054656, 19574317598, 19896861035, 20218684967,
  20539789394, 20860174316, 21179839733, 21498785645, 21817012052, 22134518954, 22451306351, 22767374243, 23082722630, 23397351512,
  23711260889, 24024450761, 24336921127, 24648671988, 24959703344, 25270015195, 25579607541, 25888480381, 26196633716, 26504067546,
  26810781871, 27116776690, 27422052004, 27726607813, 28030444116, 28333560914, 28635958207, 28937635994, 29238594276, 29538833052,
  29838352323, 30137152088, 30435232348, 30732593103, 31029234352, 31325156096, 31620358334, 31914841067, 32208604294, 32501648016,
  32793972232, 33085576943, 33376462148, 33666627848, 33956074042, 34244800731, 34532807914, 34820095592, 35106663764, 35392512431,
  35677641592, 35962051248, 36245741399, 36528712044, 36810963184, 37092494819, 37373306948, 37653399572, 37932772691, 38211426305,
  38489360413, 38766575016, 39043070114, 39318845707, 39593901795, 39868238378, 40141855456, 40414753029, 40686931098, 40958389662,
  41229128721, 41499148275, 41768448325, 42037028870, 42304889910, 42572031446, 42838453477, 43104156004, 43369139027, 43633402545,
  43896946559, 44159771069, 44421876074, 44683261575, 44943927572, 45203874065, 45463101054, 45721608538, 45979396518, 46236464994,
  46492813966, 46748443434, 47003353398, 47257543858, 47511014814, 47763766266, 48015798214, 48267110658, 48517703597, 48767577032,
  49016730963, 49265165390, 49512880313, 49759875732, 50006151646, 50251708056, 50496544962, 50740662363, 50984060260, 51226738652,
  51468697540, 51709936923, 51950456801, 52190257174, 52429338043, 52667699407, 52905341266, 53142263619, 53378466467, 53613949810,
  53848713648, 54082757980, 54316082806, 54548688127, 54780573942, 55011740251, 55242187054, 55471914351, 55700922142, 55929210427,
  56156779205, 56383628477, 56609758242, 56835168501, 57059859253, 57283830498, 57507082236, 57729614467, 57951427191, 58172520408,
  58392894118, 58612548321, 58831483016, 59049698204, 59267193885, 59483970058, 59700026724, 59915363882, 60129981533, 60343879676,
  60557058312, 60769517440, 60981257061, 61192277174, 61402577780, 61612158878, 61821020469, 62029162553, 62236585130, 62443288199,
  62649271761, 62854535817, 63059080366, 63262905408, 63466010944, 63668396973, 63870063496, 64071010513, 64271238024, 64470746030,
  64669534530, 64867603525, 65064953015, 65261583000, 65457493481, 65652684458, 65847155931, 66040907900, 66233940365, 66426253327,
  66617846786, 66808720742, 66998875196, 67188310148, 67377025598, 67565021546, 67752297993, 67938854938, 68124692383, 68309810327,
  68494208770, 68677887713, 68860847156, 69043087099, 69224607542, 69405408486, 69585489930, 69764851875, 69943494321, 70121417267,
  70298620714, 70475104662, 70650869111, 70825914061, 71000239512, 71173845464, 71346731917, 71518898870, 71690346324, 71861074278,
  72031082732, 72200371686, 72368941140, 72536791094, 72703921547, 72870332499, 73036023950, 73200995899, 73365248346, 73528781291,
  73691594733, 73853688672, 74015063107, 74175718038, 74335653464, 74494869385, 74653365801, 74811142711, 74968200114, 75124538010,
  75280156399, 75435055279, 75589234651, 75742694513, 75895434866, 76047455708, 76198757039, 76349338859, 76499201167, 76648343962,
  76796767244, 76944471012, 77091455266, 77237720006, 77383265231, 77528090940, 77672197133, 77815583810, 77958250970, 78100198613,
  78241426738, 78381935346, 78521724436, 78660794007, 78799144060, 78936774594, 79073685610, 79209877107, 79345349085, 79480101544,
  79614134484, 79747447906, 79880041809, 80011916194, 80143071061, 80273506410, 80403222242, 80532218557, 80660495355, 80788052638,
  80914890405, 81041008657, 81166407395, 81291086620, 81415046333, 81538286534, 81660807225, 81782608406, 81903690078, 82024052243,
  82143694901, 82262618054, 82380821703, 82498305849, 82615070494, 82731115639, 82846441285, 82961047434, 83074934087, 83188101246,
  83300548912, 83412277087, 83523285773, 83633574971, 83743144682, 83851994908, 83960125650, 84067536910, 84174228690, 84280200991,
  84385453814, 84489987161, 84593801033, 84696895431, 84799270357, 84900925811, 85001861794, 85102078307, 85201575351, 85300352926,
  85398411032, 85495749670, 85592368840, 85688268542, 85783448775, 85877909539, 85971650833, 86064672657, 86156975010, 86248557890,
  86339421297, 86429565228, 86518989683, 86607694659, 86695680155, 86782946168, 86869492697, 86955319739, 87040427292, 87124815353,
  87208483919, 87291432988, 87373662557, 87455172623, 87535963183, 87616034233, 87695385771, 87774017794, 87851930298, 87929123280,
  88005596736, 88081350664, 88156385060, 88230699921, 88304295243, 88377171024, 88449327260, 88520763948, 88591481085, 88661478668,
  88730756694, 88799315160, 88867154064, 88934273403, 89000673175, 89066353377, 89131314008, 89195555065, 89259076546, 89321878450,
  89383960776, 89445323522, 89505966688, 89565890272, 89625094274, 89683578694, 89741343531, 89798388786, 89854714459, 89910320551,
  89965207062, 90019373994, 90072821348, 90125549126, 90177557330, 90228845962, 90279415025, 90329264522, 90378394455, 90426804829,
  90474495646, 90521466911, 90567718628, 90613250801, 90658063436, 90702156537, 90745530109, 90788184158, 90830118690, 90871333711,
  90911829227, 90951605245, 90990661772, 91028998814, 91066616378, 91103514472, 91139693103, 91175152279, 91209892007, 91243912295,
  91277213152, 91309794585, 91341656602, 91372799211, 91403222421, 91432926239, 91461910674, 91490175733, 91517721424, 91544547756,
  91570654735, 91596042369, 91620710665, 91644659630, 91667889271, 91690399594, 91712190605, 91733262309, 91753614711, 91773247815,
  91792161625, 91810356144, 91827831375, 91844587319, 91860623977, 91875941350, 91890539436, 91904418233, 91917577737, 91930017945,
  91941738851, 91952740447, 91963022725, 91972585674, 91981429283, 91989553538, 91996958424, 92003643924, 92009610021, 92014856696,
  92019383930, 92023191702, 92026279992, 92028648778, 92030298038, 92031227750, 92031437892, 92030928441, 92029699375, 92027750672,
  92025082309, 92021694264, 92017586516, 92012759044, 92007211827, 92000944845, 91993958078, 91986251509, 91977825119, 91968678891,
  91958812810, 91948226860, 91936921027, 91924895299, 91912149663, 91898684109, 91884498627, 91869593209, 91853967848, 91837622538,
  91820557275, 91802772056, 91784266879, 91765041744, 91745096651, 91724431604, 91703046606, 91680941663, 91658116782, 91634571972,
  91610307243, 91585322607, 91559618077, 91533193668, 91506049395, 91478185277, 91449601332, 91420297581, 91390274046, 91359530750,
  91328067717, 91295884974, 91262982547, 91229360465, 91195018757, 91159957454, 91124176588, 91087676191, 91050456296, 91012516938,
  90973858152, 90934479975, 90894382443, 90853565594, 90812029466, 90769774097, 90726799527, 90683105794, 90638692939, 90593561001,
  90547710020, 90501140036, 90453851089, 90405843219, 90357116465, 90307670866, 90257506460, 90206623285, 90155021378, 90102700776,
  90049661513, 89995903624, 89941427141, 89886232097, 89830318521, 89773686441, 89716335884, 89658266875, 89599479436, 89539973587,
  89479749345, 89418806726, 89357145742, 89294766403, 89231668714, 89167852677, 89103318292, 89038065554, 88972094454, 88905404978,
  88837997109, 88769870824, 88701026096, 88631462891, 88561181170, 88490180889, 88418461997, 88346024436, 88272868141, 88198993039,
  88124399051, 88049086089, 87973054055, 87896302844, 87818832339, 87740642414, 87661732932, 87582103744, 87501754688, 87420685590,
  87338896261, 87256386498, 87173156080, 87089204768, 87004532342, 86919138601, 86833023360, 86746186450, 86658627719, 86570347030,
  86481344267, 86391619325, 86301172113, 86210002555, 86118110589, 86025496166, 85932159251, 85838099822, 85743317869, 85647813393,
  85551586409, 85454636942, 85356965027, 85258570711, 85159454051, 85059615114, 84959053975, 84857770719, 84755765440, 84653038241,
  84549589230, 84445418526, 84340526253, 84234912543, 84128577534, 84021521371, 83913744205, 83805246191, 83696027490, 83586088268,
  83475428695, 83364048945, 83251949197, 83139129632, 83025590439, 82911331821, 82796353980, 82680657122, 82564241452, 82447107176,
  82329254500, 82210683630, 82091394772, 81971388135, 81850663927, 81729222354, 81607063619, 81484187923, 81360595464, 81236286437,
  81111261032, 80985519438, 80859061837, 80731888407, 80603999322, 80475394750, 80346074853, 80216039787, 80085289702, 79953824744,
  79821645052, 79688750758, 79555141984, 79420818843, 79285781439, 79150029868, 79013564214, 78876384552, 78738490945, 78599883444,
  78460562089, 78320526908, 78179777915, 78038315111, 77896138484, 77753248009, 77609643642, 77465325326, 77320292986, 77174546531,
  77028085852, 76880910822, 76733021296, 76584417107, 76435098069, 76285063975, 76134314596, 75982849681, 75830668954, 75677772115,
  75524158838, 75369828771, 75214781534, 75059016720, 74902533890, 74745332577, 74587412280, 74428772465, 74269412563, 74109331968,
  73948530036, 73787006081, 73624759377, 73461789152, 73298094590, 73133674825, 72968528940, 72802655964, 72636054869, 72468724565,
  72300663899, 72131871648, 71962346517, 71792087131, 71621092030, 71449359664, 71276888381, 71103676420, 70929721900, 70755022804,
  70579576962, 70403382030, 70226435453, 70048739355, 69870295903, 69691107145, 69511174967, 69330501303, 69149088048, 68966937781,
  68784051720, 68600431692, 68416079486, 68230996854, 68045185511, 67858647134, 67671383364, 67483395803, 67294685971, 67105255395,
  66915105566, 66724237936, 66532653920, 66340354895, 66147342152, 65953616992, 65759180677, 65564034431, 65368179440, 65171616801,
  64974347622, 64776372973, 64577693883, 64378311342, 64178226301, 63977439670, 63775952320, 63573765027, 63370878581, 63167293731,
  62963011184, 62758031606, 62552355621, 62345984486, 62138919973, 61931162448, 61722712346, 61513569944, 61303735473, 61093209239,
  60881991383, 60670082000, 60457481871, 60244190991, 60030209308, 59815536722, 59600173085, 59384118199, 59167371816, 58949933770,
  58731803710, 58512981232, 58293465880, 58073257283, 57852354874, 57630758031, 57408466220, 57185478702, 56961795124, 56737414775,
  56512336731, 56286560006, 56060083551, 55832906252, 55605027089, 55376444811, 55147158099, 54917165562, 54686465736, 54455057257,
  54222938507, 53990107792, 53756563335, 53522303541, 53287326604, 53051630227, 52815212444, 52578071100, 52340203771, 52101608250,
  51862281885, 51622222318, 51381426634, 51139892106, 50897615806, 50654594667, 50410825524, 50166305051, 49921029750, 49674996004,
  49428200044, 49180637940, 48932305611, 48683198757, 48433313082, 48182643896, 47931186301, 47678935178, 47425885173, 47172030680,
  46917365828, 46661884458, 46405580109, 46148445989, 45890475040, 45631659705, 45371992011, 45111463530, 44850065333, 44587787939,
  44324621260, 44060554527, 43795576243, 43529673990, 43262834362, 42995042808, 42726283431, 42456538746, 42185789310, 41914013280,
  41641185746, 41367277010, 41092892626, 40818040516, 40542707301, 40266873996, 39990548544, 39713728063, 39436503249, 39158699801,
  38880398005, 38601594850, 38322287282, 38042472207, 37762146486, 37481306938, 37199950336, 36918067506, 36635661034, 36352727553,
  36069263645, 35785265844, 35500730629, 35215648239, 34930021246, 34643845968, 34357118680, 34069835574, 33781986328, 33493573501,
  33204593129, 32915041156, 32624913474, 32334205908, 32042914215, 31751034078, 31458554183, 31165477003, 30871798001, 30577512557,
  30282615971, 29987103462, 29691057936, 29394547771, 29097391628, 28799599120, 28501149968, 28202038672, 27902275019, 27601837921,
  27300721584, 26999015126, 26696617353, 26393522085, 26089723046, 25785213799, 25479987788, 25174038335, 24867375738, 24559975835,
  24251831504, 23942935429, 23633298164, 23322894030, 23011715237, 22699772492, 22387038858, 22073563528, 21759299643, 21444218948,
  21128312437, 20811570832, 20493984637, 20175564962, 19856280895, 19536122156, 19215078203, 18893138157, 18570313329, 18246569704,
  17921895427, 17596278309, 17269740092, 16942251626, 16613747528, 16284268346, 15953787608, 15622268198, 15289735977, 14956130784,
  14621488043, 14285733358, 13948887931, 13610922970, 13271817652, 12931556068, 12590113944, 12247465803, 11903592747, 11558471142,
  11212076489, 10864385062, 10515364552, 10165010921, 9813268839, 9460106478, 9105490278, 8749384506, 8391750967, 8032549882,
  7671737695, 7309268981, 6945094401, 6579172509, 6211431441, 5841809398, 5470239353, 5096647783, 4720953999, 4343069575,
  3962895951, 3580327565, 3195233323, 2807472261, 2416882275, 2023273781, 1626424257, 1226062043, 821855360, 413383743,
  0]

private def eVec130 : List Nat :=
[0, 3810097, 7616945, 11420508, 15220753, 19017643, 22811146, 26601227, 30387850, 34170982,
  37950589, 41726636, 45499089, 49267914, 53033078, 56794545, 60552282, 64306256, 68056433, 71802779,
  75545260, 79283842, 83018493, 86749179, 90475866, 94198522, 97917112, 101631605, 105341966, 109048163,
  112750163, 116447932, 120141439, 123830650, 127515533, 131196055, 134872184, 138543887, 142211131, 145873885,
  149532116, 153185792, 156834881, 160479351, 164119170, 167754305, 171384726, 175010401, 178631297, 182247384,
  185858629, 189465002, 193066470, 196663004, 200254570, 203841139, 207422679, 210999159, 214570549, 218136817,
  221697932, 225253865, 228804584, 232350059, 235890259, 239425154, 242954714, 246478909, 249997708, 253511081,
  257018999, 260521430, 264018347, 267509718, 270995515, 274475707, 277950265, 281419159, 284882361, 288339841,
  291791570, 295237519, 298677658, 302111959, 305540393, 308962931, 312379544, 315790204, 319194883, 322593551,
  325986181, 329372744, 332753212, 336127556, 339495750, 342857764, 346213572, 349563144, 352906455, 356243475,
  359574178, 362898535, 366216521, 369528106, 372833265, 376131970, 379424194, 382709910, 385989091, 389261711,
  392527743, 395787161, 399039937, 402286046, 405525460, 408758155, 411984104, 415203280, 418415658, 421621212,
  424819916, 428011745, 431196672, 434374673, 437545722, 440709793, 443866862, 447016903, 450159891, 453295801,
  456424608, 459546288, 462660816, 465768167, 468868317, 471961240, 475046914, 478125314, 481196415, 484260193,
  487316625, 490365687, 493407354, 496441604, 499468412, 502487755, 505499610, 508503953, 511500762, 514490012,
  517471682, 520445747, 523412186, 526370975, 529322092, 532265514, 535201219, 538129184, 541049387, 543961806,
  546866419, 549763204, 552652139, 555533202, 558406372, 561271626, 564128943, 566978303, 569819683, 572653062,
  575478420, 578295735, 581104986, 583906153, 586699214, 589484149, 592260938, 595029560, 597789995, 600542222,
  603286221, 606021973, 608749457, 611468653, 614179542, 616882104, 619576320, 622262169, 624939633, 627608693,
  630269328, 632921521, 635565252, 638200502, 640827252, 643445485, 646055180, 648656321, 651248887, 653832862,
  656408227, 658974963, 661533054, 664082480, 666623225, 669155270, 671678599, 674193193, 676699034, 679196107,
  681684394, 684163877, 686634540, 689096365, 691549337, 693993438, 696428652, 698854962, 701272352, 703680806,
  706080308, 708470841, 710852389, 713224938, 715588470, 717942970, 720288424, 722624814, 724952127, 727270346,
  729579457, 731879445, 734170294, 736451990, 738724518, 740987863, 743242012, 745486949, 747722660, 749949131,
  752166348, 754374297, 756572964, 758762335, 760942396, 763113135, 765274536, 767426588, 769569276, 771702588,
  773826511, 775941031, 778046135, 780141811, 782228047, 784304829, 786372145, 788429983, 790478330, 792517175,
  794546505, 796566309, 798576574, 800577289, 802568442, 804550021, 806522016, 808484415, 810437207, 812380380,
  814313924, 816237827, 818152080, 820056670, 821951588, 823836824, 825712366, 827578204, 829434329, 831280730,
  833117397, 834944320, 836761490, 838568897, 840366532, 842154384, 843932445, 845700705, 847459156, 849207788,
  850946592, 852675559, 854394682, 856103950, 857803356, 859492891, 861172548, 862842317, 864502190, 866152160,
  867792219, 869422359, 871042572, 872652851, 874253189, 875843577, 877424009, 878994477, 880554975, 882105495,
  883646031, 885176576, 886697123, 888207666, 889708198, 891198713, 892679206, 894149668, 895610096, 897060482,
  898500821, 899931108, 901351336, 902761501, 904161596, 905551617, 906931558, 908301414, 909661181, 911010853,
  912350426, 913679895, 914999256, 916308503, 917607633, 918896642, 920175525, 921444278, 922702897, 923951379,
  925189720, 926417916, 927635963, 928843859, 930041600, 931229182, 932406603, 933573859, 934730948, 935877867,
  937014612, 938141183, 939257575, 940363787, 941459817, 942545661, 943621319, 944686788, 945742065, 946787151,
  947822042, 948846737, 949861235, 950865534, 951859633, 952843530, 953817226, 954780718, 955734006, 956677089,
  957609967, 958532639, 959445103, 960347361, 961239412, 962121255, 962992891, 963854319, 964705539, 965546553,
  966377359, 967197960, 968008354, 968808543, 969598528, 970378308, 971147886, 971907262, 972656438, 973395414,
  974124192, 974842773, 975551158, 976249351, 976937351, 977615161, 978282783, 978940219, 979587471, 980224541,
  980851431, 981468144, 982074683, 982671050, 983257247, 983833277, 984399144, 984954851, 985500399, 986035794,
  986561037, 987076132, 987581084, 988075894, 988560568, 989035108, 989499519, 989953805, 990397969, 990832017,
  991255951, 991669777, 992073499, 992467121, 992850649, 993224086, 993587438, 993940710, 994283906, 994617033,
  994940094, 995253096, 995556044, 995848942, 996131798, 996404617, 996667404, 996920165, 997162906, 997395634,
  997618355, 997831074, 998033798, 998226534, 998409289, 998582068, 998744878, 998897728, 999040622, 999173569,
  999296575, 999409648, 999512795, 999606023, 999689340, 999762754, 999826271, 999879900, 999923649, 999957525,
  999981537, 999995693, 1000000000, 999994468, 999979104, 999953917, 999918915, 999874108, 999819504, 999755111,
  999680939, 999596996, 999503293, 999399837, 999286638, 999163706, 999031049, 998888678, 998736601, 998574830,
  998403372, 998222239, 998031440, 997830985, 997620884, 997401148, 997171786, 996932810, 996684228, 996426053,
  996158294, 995880962, 995594068, 995297623, 994991637, 994676122, 994351088, 994016547, 993672510, 993318988,
  992955993, 992583536, 992201629, 991810283, 991409510, 990999322, 990579730, 990150747, 989712385, 989264656,
  988807572, 988341145, 987865388, 987380313, 986885933, 986382260, 985869308, 985347088, 984815615, 984274900,
  983724958, 983165801, 982597442, 982019894, 981433173, 980837289, 980232258, 979618093, 978994808, 978362416,
  977720932, 977070369, 976410742, 975742064, 975064351, 974377616, 973681874, 972977139, 972263426, 971540750,
  970809125, 970068566, 969319088, 968560707, 967793436, 967017292, 966232290, 965438444, 964635771, 963824285,
  963004002, 962174939, 961337110, 960490531, 959635218, 958771188, 957898456, 957017037, 956126949, 955228208,
  954320829, 953404830, 952480225, 951547033, 950605270, 949654952, 948696095, 947728717, 946752835, 945768465,
  944775625, 943774331, 942764600, 941746450, 940719897, 939684960, 938641655, 937590000, 936530013, 935461710,
  934385109, 933300229, 932207086, 931105698, 929996084, 928878261, 927752247, 926618060, 925475718, 924325238,
  923166641, 921999942, 920825161, 919642316, 918451425, 917252507, 916045580, 914830662, 913607772, 912376929,
  911138151, 909891457, 908636865, 907374394, 906104064, 904825892, 903539898, 902246101, 900944519, 899635171,
  898318077, 896993256, 895660726, 894320507, 892972618, 891617078, 890253907, 888883123, 887504746, 886118796,
  884725291, 883324251, 881915695, 880499643, 879076115, 877645130, 876206707, 874760868, 873307633, 871847020,
  870379052, 868903747, 867421128, 865931215, 864434028, 862929589, 861417919, 859899038, 858372969, 856839732,
  855299349, 853751842, 852197232, 850635541, 849066791, 847491004, 845908202, 844318407, 842721641, 841117926,
  839507285, 837889740, 836265313, 834634027, 832995905, 831350969, 829699241, 828040745, 826375504, 824703540,
  823024875, 821339534, 819647539, 817948912, 816243678, 814531858, 812813477, 811088558, 809357122, 807619195,
  805874799, 804123957, 802366692, 800603029, 798832990, 797056599, 795273878, 793484852, 791689544, 789887977,
  788080175, 786266161, 784445959, 782619592, 780787083, 778948457, 777103735, 775252943, 773396104, 771533240,
  769664376, 767789534, 765908739, 764022014, 762129381, 760230866, 758326490, 756416278, 754500253, 752578438,
  750650857, 748717533, 746778489, 744833748, 742883335, 740927272, 738965582, 736998288, 735025415, 733046985,
  731063020, 729073546, 727078583, 725078156, 723072287, 721061000, 719044318, 717022262, 714994858, 712962126,
  710924090, 708880773, 706832198, 704778387, 702719363, 700655148, 698585766, 696511238, 694431588, 692346838,
  690257010, 688162126, 686062210, 683957283, 681847367, 679732485, 677612659, 675487912, 673358264, 671223738,
  669084357, 666940142, 664791114, 662637297, 660478711, 658315378, 656147320, 653974559, 651797116, 649615012,
  647428270, 645236910, 643040954, 640840438, 638635395, 636425862, 634211872, 631993460, 629770661, 627543507,
  625312032, 623076269, 620836252, 618592013, 616343585, 614091000, 611834289, 609573485, 607308619, 605039723,
  602766826, 600489961, 598209157, 595924446, 593635856, 591343418, 589047161, 586747115, 584443309, 582135772,
  579824532, 577509619, 575191060, 572868883, 570543116, 568213787, 565880923, 563544551, 561204699, 558861393,
  556514659, 554164525, 551811016, 549454158, 547093977, 544730498, 542363747, 539993749, 537620530, 535244113,
  532864523, 530481785, 528095924, 525706962, 523314924, 520919834, 518521714, 516120589, 513716482, 511309415,
  508899411, 506486492, 504070682, 501652003, 499230475, 496806122, 494378966, 491949027, 489516327, 487080887,
  484642729, 482201873, 479758340, 477312151, 474863326, 472411885, 469957849, 467501237, 465042069, 462580366,
  460116146, 457649428, 455180233, 452708578, 450234484, 447757968, 445279050, 442797748, 440314079, 437828064,
  435339718, 432849061, 430356110, 427860883, 425363397, 422863670, 420361719, 417857561, 415351213, 412842692,
  410332014, 407819196, 405304255, 402787207, 400268068, 397746855, 395223582, 392698267, 390170924, 387641570,
  385110220, 382576888, 380041592, 377504344, 374965161, 372424058, 369881049, 367336149, 364789372, 362240733,
  359690246, 357137925, 354583785, 352027839, 349470102, 346910587, 344349308, 341786278, 339221511, 336655020,
  334086819, 331516921, 328947023, 326377125, 323807227, 321237329, 318667431, 316097533, 313527635, 310957737,
  308387839, 305817941, 303248043, 300678145, 298108247, 295538349, 292968451, 290398553, 287828655, 285258757,
  282688859, 280118961, 277549063, 274979165, 272409267, 269839369, 267269471, 264699573, 262129675, 259559777,
  256989879, 254419981, 251850083, 249280185, 246710287, 244140389, 241570491, 239000593, 236430695, 233860797,
  231290899, 228721001, 226151103, 223581205, 221011307, 218441409, 215871511, 213301613, 210731715, 208161817,
  205591919, 203022021, 200452122, 197882223, 195312324, 192742425, 190172526, 187602627, 185032728, 182462829,
  179892930, 177323031, 174753132, 172183233, 169613334, 167043435, 164473536, 161903637, 159333738, 156763839,
  154193940, 151624041, 149054142, 146484243, 143914344, 141344445, 138774546, 136204647, 133634748, 131064849,
  128494950, 125925051, 123355152, 120785253, 118215354, 115645455, 113075556, 110505657, 107935758, 105365859,
  102795960, 100226061, 97656162, 95086263, 92516364, 89946465, 87376566, 84806667, 82236768, 79666869,
  77096970, 74527071, 71957172, 69387273, 66817374, 64247475, 61677576, 59107677, 56537778, 53967879,
  51397980, 48828081, 46258182, 43688283, 41118384, 38548485, 35978586, 33408687, 30838788, 28268889,
  25698990, 23129091, 20559192, 17989293, 15419394, 12849495, 10279596, 7709697, 5139798, 2569899,
  0]

private def u130 : List Nat :=
[0, 363555222, 726390938, 1088507149, 1449903855, 1810581056, 2170538752, 2529776943, 2888295629, 3246094810,
  3603174485, 3959534655, 4315175320, 4670096480, 5024298136, 5377780286, 5730542931, 6082586071, 6433909706, 6784513836,
  7134398461, 7483563581, 7832009196, 8179735306, 8526741911, 8873029011, 9218596606, 9563444696, 9907573282, 10250982362,
  10593671937, 10935642007, 11276892572, 11617423632, 11957235187, 12296327237, 12634699782, 12972352822, 13309286358, 13645500389,
  13980994915, 14315769936, 14649825452, 14983161464, 15315777970, 15647674971, 15978852467, 16309310458, 16639048944, 16968067926,
  17296367403, 17623947375, 17950807842, 18276948804, 18602370261, 18927072213, 19251054660, 19574317603, 19896861040, 20218684972,
  20539789399, 20860174321, 21179839738, 21498785650, 21817012057, 22134518959, 22451306356, 22767374248, 23082722635, 23397351517,
  23711260894, 24024450766, 24336921133, 24648671994, 24959703350, 25270015201, 25579607547, 25888480387, 26196633722, 26504067552,
  26810781877, 27116776696, 27422052010, 27726607819, 28030444122, 28333560920, 28635958213, 28937636001, 29238594283, 29538833059,
  29838352330, 30137152095, 30435232355, 30732593110, 31029234359, 31325156103, 31620358341, 31914841074, 32208604301, 32501648023,
  32793972239, 33085576950, 33376462155, 33666627856, 33956074050, 34244800739, 34532807922, 34820095600, 35106663772, 35392512439,
  35677641600, 35962051256, 36245741407, 36528712052, 36810963192, 37092494827, 37373306956, 37653399580, 37932772699, 38211426314,
  38489360422, 38766575025, 39043070123, 39318845716, 39593901804, 39868238387, 40141855465, 40414753038, 40686931107, 40958389671,
  41229128730, 41499148284, 41768448334, 42037028879, 42304889919, 42572031455, 42838453487, 43104156014, 43369139037, 43633402555,
  43896946569, 44159771079, 44421876084, 44683261585, 44943927582, 45203874075, 45463101064, 45721608548, 45979396528, 46236465004,
  46492813976, 46748443444, 47003353408, 47257543869, 47511014825, 47763766277, 48015798225, 48267110669, 48517703608, 48767577043,
  49016730974, 49265165401, 49512880324, 49759875743, 50006151657, 50251708067, 50496544973, 50740662374, 50984060271, 51226738663,
  51468697551, 51709936934, 51950456813, 52190257186, 52429338055, 52667699419, 52905341278, 53142263631, 53378466479, 53613949822,
  53848713660, 54082757992, 54316082818, 54548688139, 54780573954, 55011740263, 55242187066, 55471914363, 55700922154, 55929210439,
  56156779217, 56383628490, 56609758255, 56835168514, 57059859266, 57283830511, 57507082249, 57729614480, 57951427204, 58172520421,
  58392894131, 58612548334, 58831483029, 59049698217, 59267193898, 59483970071, 59700026737, 59915363895, 60129981546, 60343879689,
  60557058325, 60769517453, 60981257075, 61192277188, 61402577794, 61612158892, 61821020483, 62029162567, 62236585144, 62443288213,
  62649271775, 62854535831, 63059080380, 63262905422, 63466010958, 63668396987, 63870063510, 64071010527, 64271238038, 64470746044,
  64669534544, 64867603539, 65064953029, 65261583014, 65457493496, 65652684473, 65847155946, 66040907915, 66233940380, 66426253342,
  66617846801, 66808720757, 66998875211, 67188310163, 67377025613, 67565021561, 67752298008, 67938854953, 68124692398, 68309810342,
  68494208785, 68677887728, 68860847171, 69043087114, 69224607557, 69405408501, 69585489945, 69764851890, 69943494337, 70121417283,
  70298620730, 70475104678, 70650869127, 70825914077, 71000239528, 71173845480, 71346731933, 71518898886, 71690346340, 71861074294,
  72031082748, 72200371702, 72368941156, 72536791110, 72703921563, 72870332515, 73036023966, 73200995915, 73365248362, 73528781307,
  73691594749, 73853688688, 74015063123, 74175718054, 74335653480, 74494869402, 74653365818, 74811142728, 74968200131, 75124538027,
  75280156416, 75435055296, 75589234668, 75742694530, 75895434883, 76047455725, 76198757056, 76349338876, 76499201184, 76648343979,
  76796767261, 76944471029, 77091455283, 77237720023, 77383265248, 77528090957, 77672197150, 77815583827, 77958250987, 78100198630,
  78241426755, 78381935363, 78521724453, 78660794024, 78799144077, 78936774611, 79073685627, 79209877124, 79345349103, 79480101562,
  79614134502, 79747447924, 79880041827, 80011916212, 80143071079, 80273506428, 80403222260, 80532218575, 80660495373, 80788052656,
  80914890423, 81041008675, 81166407413, 81291086638, 81415046351, 81538286552, 81660807243, 81782608424, 81903690096, 82024052261,
  82143694919, 82262618072, 82380821721, 82498305867, 82615070512, 82731115657, 82846441303, 82961047452, 83074934105, 83188101264,
  83300548930, 83412277105, 83523285791, 83633574989, 83743144700, 83851994926, 83960125668, 84067536928, 84174228708, 84280201009,
  84385453833, 84489987180, 84593801052, 84696895450, 84799270376, 84900925830, 85001861813, 85102078326, 85201575370, 85300352945,
  85398411051, 85495749689, 85592368859, 85688268561, 85783448794, 85877909558, 85971650852, 86064672676, 86156975029, 86248557909,
  86339421316, 86429565247, 86518989702, 86607694678, 86695680174, 86782946187, 86869492716, 86955319758, 87040427311, 87124815372,
  87208483938, 87291433007, 87373662576, 87455172642, 87535963202, 87616034252, 87695385790, 87774017813, 87851930317, 87929123299,
  88005596755, 88081350683, 88156385079, 88230699940, 88304295262, 88377171043, 88449327279, 88520763967, 88591481104, 88661478687,
  88730756713, 88799315179, 88867154083, 88934273422, 89000673194, 89066353396, 89131314027, 89195555084, 89259076565, 89321878469,
  89383960795, 89445323541, 89505966707, 89565890291, 89625094293, 89683578713, 89741343550, 89798388805, 89854714478, 89910320570,
  89965207081, 90019374013, 90072821367, 90125549145, 90177557349, 90228845981, 90279415044, 90329264541, 90378394474, 90426804848,
  90474495665, 90521466930, 90567718647, 90613250820, 90658063455, 90702156556, 90745530128, 90788184177, 90830118709, 90871333730,
  90911829246, 90951605264, 90990661791, 91028998833, 91066616397, 91103514491, 91139693122, 91175152298, 91209892026, 91243912314,
  91277213171, 91309794604, 91341656621, 91372799230, 91403222440, 91432926258, 91461910693, 91490175752, 91517721443, 91544547775,
  91570654754, 91596042388, 91620710684, 91644659649, 91667889290, 91690399613, 91712190624, 91733262328, 91753614730, 91773247834,
  91792161644, 91810356163, 91827831394, 91844587338, 91860623996, 91875941369, 91890539455, 91904418252, 91917577756, 91930017964,
  91941738870, 91952740466, 91963022744, 91972585693, 91981429302, 91989553557, 91996958443, 92003643943, 92009610040, 92014856715,
  92019383949, 92023191721, 92026280011, 92028648797, 92030298057, 92031227769, 92031437911, 92030928460, 92029699394, 92027750691,
  92025082328, 92021694283, 92017586535, 92012759063, 92007211846, 92000944864, 91993958097, 91986251528, 91977825138, 91968678910,
  91958812829, 91948226879, 91936921046, 91924895318, 91912149682, 91898684128, 91884498646, 91869593228, 91853967867, 91837622557,
  91820557294, 91802772075, 91784266898, 91765041763, 91745096670, 91724431623, 91703046625, 91680941682, 91658116801, 91634571991,
  91610307262, 91585322626, 91559618096, 91533193687, 91506049414, 91478185296, 91449601351, 91420297600, 91390274065, 91359530769,
  91328067736, 91295884993, 91262982566, 91229360484, 91195018776, 91159957473, 91124176607, 91087676210, 91050456315, 91012516957,
  90973858171, 90934479994, 90894382462, 90853565613, 90812029485, 90769774116, 90726799546, 90683105813, 90638692957, 90593561019,
  90547710038, 90501140054, 90453851107, 90405843237, 90357116483, 90307670884, 90257506478, 90206623303, 90155021396, 90102700794,
  90049661531, 89995903642, 89941427159, 89886232115, 89830318539, 89773686459, 89716335902, 89658266893, 89599479454, 89539973605,
  89479749363, 89418806744, 89357145760, 89294766421, 89231668732, 89167852695, 89103318310, 89038065572, 88972094472, 88905404996,
  88837997127, 88769870842, 88701026114, 88631462909, 88561181188, 88490180907, 88418462015, 88346024454, 88272868159, 88198993057,
  88124399069, 88049086107, 87973054073, 87896302861, 87818832356, 87740642431, 87661732949, 87582103761, 87501754705, 87420685607,
  87338896278, 87256386515, 87173156097, 87089204785, 87004532359, 86919138618, 86833023377, 86746186467, 86658627736, 86570347047,
  86481344284, 86391619342, 86301172130, 86210002572, 86118110606, 86025496183, 85932159268, 85838099839, 85743317886, 85647813410,
  85551586426, 85454636959, 85356965044, 85258570728, 85159454068, 85059615131, 84959053992, 84857770736, 84755765457, 84653038257,
  84549589246, 84445418542, 84340526269, 84234912559, 84128577550, 84021521387, 83913744221, 83805246207, 83696027506, 83586088284,
  83475428711, 83364048961, 83251949213, 83139129648, 83025590455, 82911331837, 82796353996, 82680657138, 82564241468, 82447107192,
  82329254516, 82210683646, 82091394788, 81971388151, 81850663943, 81729222370, 81607063635, 81484187939, 81360595480, 81236286453,
  81111261047, 80985519453, 80859061852, 80731888422, 80603999337, 80475394765, 80346074868, 80216039802, 80085289717, 79953824759,
  79821645067, 79688750773, 79555141999, 79420818858, 79285781454, 79150029883, 79013564229, 78876384567, 78738490960, 78599883459,
  78460562104, 78320526923, 78179777930, 78038315126, 77896138499, 77753248024, 77609643657, 77465325341, 77320293000, 77174546545,
  77028085866, 76880910836, 76733021310, 76584417121, 76435098083, 76285063989, 76134314610, 75982849695, 75830668968, 75677772129,
  75524158852, 75369828785, 75214781548, 75059016734, 74902533904, 74745332591, 74587412294, 74428772479, 74269412577, 74109331982,
  73948530050, 73787006095, 73624759391, 73461789165, 73298094603, 73133674838, 72968528953, 72802655977, 72636054882, 72468724578,
  72300663912, 72131871661, 71962346530, 71792087144, 71621092043, 71449359677, 71276888394, 71103676433, 70929721913, 70755022817,
  70579576975, 70403382043, 70226435466, 70048739368, 69870295916, 69691107158, 69511174980, 69330501316, 69149088060, 68966937793,
  68784051732, 68600431704, 68416079498, 68230996866, 68045185523, 67858647146, 67671383376, 67483395815, 67294685983, 67105255407,
  66915105578, 66724237948, 66532653932, 66340354907, 66147342164, 65953617004, 65759180689, 65564034443, 65368179452, 65171616813,
  64974347634, 64776372984, 64577693894, 64378311353, 64178226312, 63977439681, 63775952331, 63573765038, 63370878592, 63167293742,
  62963011195, 62758031617, 62552355632, 62345984497, 62138919984, 61931162459, 61722712357, 61513569955, 61303735484, 61093209250,
  60881991394, 60670082011, 60457481882, 60244191001, 60030209318, 59815536732, 59600173095, 59384118209, 59167371826, 58949933780,
  58731803720, 58512981242, 58293465890, 58073257293, 57852354884, 57630758041, 57408466230, 57185478712, 56961795134, 56737414785,
  56512336741, 56286560016, 56060083561, 55832906262, 55605027099, 55376444820, 55147158108, 54917165571, 54686465745, 54455057266,
  54222938516, 53990107801, 53756563344, 53522303550, 53287326613, 53051630236, 52815212453, 52578071109, 52340203780, 52101608259,
  51862281894, 51622222327, 51381426643, 51139892115, 50897615815, 50654594676, 50410825532, 50166305059, 49921029758, 49674996012,
  49428200052, 49180637948, 48932305619, 48683198765, 48433313090, 48182643904, 47931186309, 47678935186, 47425885181, 47172030688,
  46917365836, 46661884466, 46405580117, 46148445997, 45890475048, 45631659713, 45371992019, 45111463537, 44850065340, 44587787946,
  44324621267, 44060554534, 43795576250, 43529673997, 43262834369, 42995042815, 42726283438, 42456538753, 42185789317, 41914013287,
  41641185753, 41367277017, 41092892633, 40818040523, 40542707308, 40266874003, 39990548551, 39713728070, 39436503255, 39158699807,
  38880398011, 38601594856, 38322287288, 38042472213, 37762146492, 37481306944, 37199950342, 36918067512, 36635661040, 36352727559,
  36069263651, 35785265850, 35500730635, 35215648245, 34930021252, 34643845974, 34357118686, 34069835580, 33781986333, 33493573506,
  33204593134, 32915041161, 32624913479, 32334205913, 32042914220, 31751034083, 31458554188, 31165477008, 30871798006, 30577512562,
  30282615976, 29987103467, 29691057941, 29394547776, 29097391633, 28799599125, 28501149973, 28202038677, 27902275024, 27601837925,
  27300721588, 26999015130, 26696617357, 26393522089, 26089723050, 25785213803, 25479987792, 25174038339, 24867375742, 24559975839,
  24251831508, 23942935433, 23633298168, 23322894034, 23011715241, 22699772496, 22387038862, 22073563532, 21759299647, 21444218951,
  21128312440, 20811570835, 20493984640, 20175564965, 19856280898, 19536122159, 19215078206, 18893138160, 18570313332, 18246569707,
  17921895430, 17596278312, 17269740095, 16942251629, 16613747531, 16284268349, 15953787611, 15622268201, 15289735980, 14956130787,
  14621488045, 14285733360, 13948887933, 13610922972, 13271817654, 12931556070, 12590113946, 12247465805, 11903592749, 11558471144,
  11212076491, 10864385064, 10515364554, 10165010923, 9813268841, 9460106480, 9105490280, 8749384508, 8391750969, 8032549884,
  7671737696, 7309268982, 6945094402, 6579172510, 6211431442, 5841809399, 5470239354, 5096647784, 4720954000, 4343069576,
  3962895952, 3580327566, 3195233324, 2807472262, 2416882276, 2023273782, 1626424258, 1226062044, 821855361, 413383744,
  0]

private def c169_out : List Nat :=
[0, 342005993, 683376051, 1024109892, 1364207234, 1703667796, 2042491299, 2380677463, 2718226010, 3055136661,
  3391409140, 3727043169, 4062038473, 4396394777, 4730111807, 5063189288, 5395626948, 5727424514, 6058581714, 6389098277,
  6718973934, 7048208414, 7376801449, 7704752770, 8032062110, 8358729202, 8684753779, 9010135577, 9334874330, 9658969775,
  9982421648, 10305229686, 10627393627, 10948913210, 11269788174, 11590018260, 11909603208, 12228542759, 12546836656, 12864484641,
  13181486458, 13497841851, 13813550564, 14128612344, 14443026936, 14756794087, 15069913545, 15382385058, 15694208375, 16005383246,
  16315909421, 16625786651, 16935014687, 17243593282, 17551522189, 17858801161, 18165429953, 18471408320, 18776736017, 19081412801,
  19385438429, 19688812658, 19991535247, 20293605955, 20595024542, 20895790768, 21195904394, 21495365182, 21794172895, 22092327295,
  22389828146, 22686675213, 22982868260, 23278407054, 23573291360, 23867520946, 24161095580, 24454015030, 24746279065, 25037887454,
  25328839968, 25619136379, 25908776457, 26197759976, 26486086708, 26773756427, 27060768907, 27347123923, 27632821251, 27917860667,
  28202241948, 28485964872, 28769029217, 29051434762, 29333181287, 29614268571, 29894696396, 30174464543, 30453572795, 30732020934,
  31009808743, 31286936007, 31563402511, 31839208040, 32114352380, 32388835317, 32662656639, 32935816134, 33208313591, 33480148799,
  33751321548, 34021831628, 34291678830, 34560862947, 34829383770, 35097241093, 35364434710, 35630964415, 35896830002, 36162031268,
  36426568008, 36690440020, 36953647101, 37216189049, 37478065662, 37739276740, 37999822083, 38259701492, 38518914767, 38777461711,
  39035342126, 39292555814, 39549102580, 39804982227, 40060194561, 40314739387, 40568616511, 40821825739, 41074366879, 41326239738,
  41577444125, 41827979849, 42077846719, 42327044546, 42575573140, 42823432312, 43070621875, 43317141641, 43562991423, 43808171035,
  44052680291, 44296519006, 44539686995, 44782184074, 45024010060, 45265164770, 45505648021, 45745459632, 45984599422, 46223067210,
  46460862816, 46697986060, 46934436764, 47170214749, 47405319838, 47639751853, 47873510617, 48106595955, 48339007691, 48570745650,
  48801809657, 49032199539, 49261915123, 49490956235, 49719322704, 49947014358, 50174031025, 50400372536, 50626038720, 50851029408,
  51075344431, 51298983621, 51521946810, 51744233831, 51965844517, 52186778702, 52407036220, 52626616907, 52845520598, 53063747130,
  53281296338, 53498168061, 53714362136, 53929878401, 54144716695, 54358876858, 54572358729, 54785162149, 54997286959, 55208733001,
  55419500117, 55629588150, 55838996943, 56047726339, 56255776183, 56463146320, 56669836596, 56875846856, 57081176947, 57285826716,
  57489796011, 57693084680, 57895692571, 58097619534, 58298865419, 58499430075, 58699313354, 58898515107, 59097035186, 59294873444,
  59492029733, 59688503907, 59884295821, 60079405328, 60273832284, 60467576544, 60660637965, 60853016403, 61044711716, 61235723761,
  61426052396, 61615697480, 61804658872, 61992936432, 62180530020, 62367439497, 62553664724, 62739205563, 62924061876, 63108233525,
  63291720374, 63474522287, 63656639127, 63838070759, 64018817048, 64198877859, 64378253058, 64556942511, 64734946085, 64912263648,
  65088895067, 65264840209, 65440098943, 65614671138, 65788556663, 65961755388, 66134267182, 66306091916, 66477229460, 66647679686,
  66817442465, 66986517669, 67154905170, 67322604840, 67489616552, 67655940180, 67821575598, 67986522679, 68150781298, 68314351330,
  68477232649, 68639425132, 68800928654, 68961743092, 69121868322, 69281304222, 69440050669, 69598107540, 69755474714, 69912152070,
  70068139487, 70223436844, 70378044021, 70531960899, 70685187358, 70837723279, 70989568544, 71140723034, 71291186632, 71440959221,
  71590040684, 71738430905, 71886129768, 72033137158, 72179452959, 72325077057, 72470009338, 72614249689, 72757797996, 72900654147,
  73042818029, 73184289531, 73325068542, 73465154951, 73604548647, 73743249521, 73881257464, 74018572367, 74155194121, 74291122619,
  74426357754, 74560899419, 74694747508, 74827901915, 74960362534, 75092129262, 75223201994, 75353580626, 75483265055, 75612255179,
  75740550895, 75868152102, 75995058699, 76121270585, 76246787661, 76371609826, 76495736982, 76619169030, 76741905873, 76863947412,
  76985293551, 77105944193, 77225899243, 77345158604, 77463722182, 77581589882, 77698761610, 77815237273, 77931016777, 78046100029,
  78160486938, 78274177411, 78387171357, 78499468685, 78611069305, 78721973126, 78832180059, 78941690014, 79050502902, 79158618634,
  79266037122, 79372758278, 79478782014, 79584108243, 79688736878, 79792667831, 79895901016, 79998436347, 80100273737, 80201413100,
  80301854350, 80401597402, 80500642169, 80598988566, 80696636507, 80793585907, 80889836680, 80985388741, 81080242003, 81174396381,
  81267851789, 81360608141, 81452665350, 81544023330, 81634681993, 81724641252, 81813901020, 81902461207, 81990321725, 82077482485,
  82163943398, 82249704373, 82334765321, 82419126151, 82502786773, 82585747097, 82668007033, 82749566491, 82830425380, 82910583611,
  82990041094, 83068797740, 83146853459, 83224208163, 83300861763, 83376814172, 83452065301, 83526615064, 83600463374, 83673610146,
  83746055293, 83817798731, 83888840376, 83959180145, 84028817955, 84097753723, 84165987369, 84233518812, 84300347972, 84366474770,
  84431899128, 84496620969, 84560640217, 84623956796, 84686570631, 84748481649, 84809689776, 84870194941, 84929997073, 84989096102,
  85047491959, 85105184576, 85162173887, 85218459825, 85274042325, 85328921323, 85383096756, 85436568561, 85489336678, 85541401047,
  85592761609, 85643418305, 85693371078, 85742619872, 85791164632, 85839005302, 85886141830, 85932574162, 85978302247, 86023326033,
  86067645470, 86111260509, 86154171100, 86196377196, 86237878749, 86278675712, 86318768040, 86358155687, 86396838608, 86434816758,
  86472090094, 86508658572, 86544522150, 86579680784, 86614134433, 86647883055, 86680926607, 86713265049, 86744898339, 86775826436,
  86806049298, 86835566884, 86864379153, 86892486064, 86919887575, 86946583644, 86972574229, 86997859287, 87022438776, 87046312651,
  87069480869, 87091943385, 87113700153, 87134751126, 87155096257, 87174735498, 87193668799, 87211896110, 87229417378, 87246232550,
  87262341570, 87277744382, 87292440928, 87306431147, 87319714976, 87332292351, 87344163205, 87355327469, 87365785071, 87375535936,
  87384579986, 87392917141, 87400547316, 87407470424, 87413686373, 87419195068, 87423996409, 87428090292, 87431476609, 87434155245,
  87436126081, 87437388991, 87437943845, 87437790504, 87436928823, 87435358649, 87433079821, 87430092190, 87426395623, 87421990002,
  87416875222, 87411051189, 87404517823, 87397275053, 87389322822, 87380661082, 87371289798, 87361208945, 87350418508, 87338918484,
  87326708879, 87313789710, 87300161004, 87285822796, 87270775132, 87255018067, 87238551666, 87221376001, 87203491153, 87184897213,
  87165594280, 87145582461, 87124861873, 87103432640, 87081294893, 87058448771, 87034894420, 87010631994, 86985661652, 86959983562,
  86933597896, 86906504835, 86878704564, 86850197276, 86820983169, 86791062446, 86760435318, 86729101999, 86697062710, 86664317677,
  86630867129, 86596711302, 86561850438, 86526284781, 86490014579, 86453040085, 86415361555, 86376979250, 86337893434, 86298104375,
  86257612343, 86216417613, 86174520461, 86131921167, 86088620014, 86044617287, 85999913273, 85954508261, 85908402543, 85861596413,
  85814090165, 85765884096, 85716978504, 85667373688, 85617069947, 85566067583, 85514366898, 85461968194, 85408871773, 85355077939,
  85300586994, 85245399241, 85189514982, 85132934519, 85075658154, 85017686187, 84959018921, 84899656663, 84839599719, 84778848392,
  84717402983, 84655263792, 84592431115, 84528905247, 84464686478, 84399775100, 84334171401, 84267875664, 84200888171, 84133209197,
  84064839015, 83995777893, 83926026095, 83855583880, 83784451502, 83712629210, 83640117248, 83566915856, 83493025266, 83418445705,
  83343177395, 83267220552, 83190575387, 83113242104, 83035220899, 82956511960, 82877115469, 82797031600, 82716260518, 82634802381,
  82552657336, 82469825523, 82386307072, 82302102104, 82217210730, 82131633051, 82045369157, 81958419129, 81870783035, 81782460933,
  81693452868, 81603758872, 81513378966, 81422313158, 81330561441, 81238123795, 81145000186, 81051190564, 80956694865, 80861513008,
  80765644897, 80669090417, 80571849438, 80473921809, 80375307363, 80276005911, 80176017245, 80075341137, 79973977337, 79871925572,
  79769185545, 79665756934, 79561639393, 79456832548, 79351335997, 79245149310, 79138272025, 79030703650, 78922443657, 78813491484,
  78703846532, 78593508161, 78482475690, 78370748393, 78258325497, 78145206179, 78031389560, 77916874704, 77801660610, 77685746207,
  77569130349, 77451811804, 77333789243, 77215061229, 77095626190, 76975486005, 76854642895, 76733099230, 76610856807, 76487917402,
  76364282744, 76239954565, 76114934578, 75989224474, 75862825922, 75735740544, 75607969967, 75479515797, 75350379619, 75220562996,
  75090067444, 74958894430, 74827045454, 74694522050, 74561325621, 74427457520, 74292919190, 74157712026, 74021837429, 73885296920,
  73748091799, 73610223317, 73471692731, 73332501336, 73192650346, 73052140954, 72910974330, 72769151625, 72626673966, 72483542490,
  72339758311, 72195322491, 72050236070, 71904500097, 71758115600, 71611083646, 71463405217, 71315081178, 71166112434, 71016499870,
  70866244900, 70715347899, 70563809716, 70411631176, 70258813081, 70105356210, 69951261319, 69796529141, 69641160386, 69485155704,
  69328515757, 69171241183, 69013332597, 68854790588, 68695615723, 68535808506, 68375369454, 68214299059, 68052597788, 67890266083,
  67727304321, 67563712894, 67399492167, 67234642478, 67069164140, 66903057439, 66736322634, 66568959957, 66400969572, 66232351656,
  66063106358, 65893233800, 65722734074, 65551607244, 65379853864, 65207474889, 65034470195, 64860839717, 64686583268, 64511700632,
  64336191651, 64160056043, 63983293494, 63805904218, 63627887830, 63449243910, 63269972004, 63090071622, 62909542238, 62728383290,
  62546594280, 62364174569, 62181123481, 61997440301, 61813124379, 61628174917, 61442591077, 61256372089, 61069517026, 60882025260,
  60693895889, 60505127847, 60315720024, 60125671259, 59934980343, 59743646140, 59551667336, 59359042566, 59165770410, 58971849391,
  58777278108, 58582054968, 58386178316, 58189646435, 57992457746, 57794610508, 57596102603, 57396932164, 57197097180, 56996595431,
  56795424864, 56593583081, 56391067908, 56187876744, 55984007129, 55779456446, 55574221970, 55368300898, 55161690301, 54954387114,
  54746388180, 54537690221, 54328289831, 54118183485, 53907367487, 53695838139, 53483591437, 53270623212, 53056929120, 52842504632,
  52627345019, 52411445343, 52194800439, 51977404901, 51759253063, 51540339048, 51320656586, 51100199078, 50878959567, 50656930700,
  50434104689, 50210473268, 49986027633, 49760758407, 49534655489, 49307708000, 49079904162, 48851231139, 48621674845, 48391219658,
  48159848064, 47927540122, 47694271799, 47460613935, 47226626368, 46992336345, 46757649445, 46522563865, 46287073516, 46051180823,
  45814883927, 45578180948, 45341069985, 45103544731, 44865607637, 44627256743, 44388490066, 44149305605, 43909696815, 43669657065,
  43429193399, 43188312943, 42946995085, 42705232967, 42463043137, 42220418702, 41977362202, 41733895327, 41489982301, 41245615980,
  41000798855, 40755538355, 40509822274, 40263648182, 40017013610, 39769916081, 39522353076, 39274327148, 39025835749, 38776871125,
  38527430620, 38277516822, 38027127042, 37776269200, 37524929915, 37273090199, 37020757992, 36767930410, 36514698145, 36260886894,
  36006576940, 35751765269, 35496448824, 35240624508, 34984289179, 34727439652, 34470072697, 34212179137, 33953761555, 33694816580,
  33435340791, 33175330718, 32914782837, 32653687383, 32392046924, 32129857775, 31867116207, 31603818408, 31339954051, 31075525692,
  30810529362, 30544961002, 30278816499, 30012091673, 29744782277, 29476883989, 29208385491, 28939289251, 28669590726, 28399285292,
  28128368244, 27856834796, 27584767848, 27312235772, 27039057225, 26765241813, 26490769252, 26215634035, 25939845943, 25663383882,
  25386242052, 25108509563, 24830085216, 24550962823, 24271136100, 23990598604, 23709343770, 23427364914, 23144672325, 22861241833,
  22577066308, 22292138425, 22006468730, 21720031533, 21432819035, 21144841935, 20856073285, 20566562267, 20276262012, 19985144253,
  19693199974, 19400419885, 19106794477, 18812334849, 18517010075, 18220809861, 17923723652, 17625740554, 17326871863, 17027083549,
  16726363740, 16424700231, 16122114746, 15818578116, 15514024940, 15208495746, 14901964040, 14594392687, 14285807522, 13976148362,
  13665450606, 13353639832, 13040737214, 12726713931, 12411549130, 12095226869, 11777722840, 11459011530, 11139074003, 10817886584,
  10495424730, 10171664670, 9846574045, 9520148765, 9192333442, 8863096186, 8532403373, 8200219197, 7866505386, 7531222075,
  7194325616, 6855770481, 6515507218, 6173494255, 5829659589, 5483941262, 5136272067, 4786578278, 4434778969, 4080785439,
  3724498802, 3365813106, 3004596779, 2640708260, 2273984678, 1904235425, 1531236547, 1154714236, 774333131, 389665604,
  0]

private def c170_m0 : List Nat :=
[0, 308151136, 615698581, 922642281, 1228982181, 1534718226, 1839850363, 2144378537, 2448302694, 2751622781,
  3054338744, 3356450529, 3657958083, 3958861352, 4259160283, 4558854824, 4857944921, 5156430521, 5454311572, 5751588022,
  6048259818, 6344326907, 6639789238, 6934646758, 7228899416, 7522547160, 7815589938, 8108027699, 8399860391, 8691087963,
  8981710364, 9271727543, 9561139449, 9849946032, 10138147241, 10425743025, 10712733334, 10999118118, 11284897327, 11570070911,
  11854638820, 12138601004, 12421957414, 12704708001, 12986852715, 13268391507, 13549324328, 13829651130, 14109371863, 14388486479,
  14666994930, 14944897167, 15222193142, 15498882807, 15774966114, 16050443016, 16325313464, 16599577412, 16873234812, 17146285616,
  17418729778, 17690567251, 17961797988, 18232421942, 18502439067, 18771849317, 19040652645, 19308849005, 19576438352, 19843420640,
  20109795823, 20375563856, 20640724693, 20905278289, 21169224600, 21432563581, 21695295186, 21957419372, 22218936094, 22479845308,
  22740146970, 22999841036, 23258927462, 23517406205, 23775277222, 24032540469, 24289195903, 24545243482, 24800683162, 25055514902,
  25309738658, 25563354389, 25816362053, 26068761607, 26320553011, 26571736222, 26822311200, 27072277903, 27321636290, 27570386320,
  27818527953, 28066061149, 28312985867, 28559302067, 28805009709, 29050108754, 29294599162, 29538480894, 29781753911, 30024418174,
  30266473644, 30507920282, 30748758050, 30988986910, 31228606824, 31467617754, 31706019663, 31943812513, 32180996267, 32417570887,
  32653536337, 32888892581, 33123639582, 33357777304, 33591305710, 33824224765, 34056534433, 34288234679, 34519325467, 34749806762,
  34979678530, 35208940736, 35437593345, 35665636323, 35893069636, 36119893249, 36346107130, 36571711244, 36796705558, 37021090040,
  37244864656, 37468029373, 37690584159, 37912528981, 38133863807, 38354588605, 38574703344, 38794207991, 39013102515, 39231386885,
  39449061069, 39666125037, 39882578757, 40098422199, 40313655333, 40528278128, 40742290554, 40955692581, 41168484179, 41380665319,
  41592235970, 41803196104, 42013545691, 42223284702, 42432413108, 42640930879, 42848837988, 43056134405, 43262820102, 43468895050,
  43674359221, 43879212587, 44083455119, 44287086789, 44490107570, 44692517433, 44894316351, 45095504296, 45296081240, 45496047156,
  45695402016, 45894145793, 46092278460, 46289799989, 46486710354, 46683009527, 46878697482, 47073774192, 47268239630, 47462093769,
  47655336583, 47847968045, 48039988130, 48231396810, 48422194060, 48612379854, 48801954166, 48990916971, 49179268242, 49367007954,
  49554136082, 49740652601, 49926557485, 50111850709, 50296532249, 50480602080, 50664060177, 50846906516, 51029141073, 51210763823,
  51391774743, 51572173809, 51751960997, 51931136284, 52109699647, 52287651063, 52464990509, 52641717962, 52817833400, 52993336800,
  53168228140, 53342507399, 53516174555, 53689229586, 53861672471, 54033503190, 54204721721, 54375328044, 54545322139, 54714703985,
  54883473563, 55051630853, 55219175836, 55386108493, 55552428805, 55718136754, 55883232321, 56047715488, 56211586238, 56374844553,
  56537490415, 56699523808, 56860944716, 57021753121, 57181949008, 57341532361, 57500503165, 57658861404, 57816607064, 57973740130,
  58130260588, 58286168423, 58441463622, 58596146172, 58750216059, 58903673271, 59056517796, 59208749621, 59360368734, 59511375124,
  59661768780, 59811549691, 59960717846, 60109273236, 60257215850, 60404545678, 60551262712, 60697366942, 60842858359, 60987736956,
  61132002724, 61275655655, 61418695742, 61561122978, 61702937356, 61844138870, 61984727513, 62124703279, 62264066163, 62402816159,
  62540953262, 62678477467, 62815388769, 62951687165, 63087372650, 63222445220, 63356904872, 63490751602, 63623985408, 63756606286,
  63888614234, 64020009250, 64150791331, 64280960475, 64410516680, 64539459945, 64667790268, 64795507648, 64922612084, 65049103574,
  65174982118, 65300247714, 65424900362, 65548940062, 65672366813, 65795180614, 65917381465, 66038969365, 66159944314, 66280306312,
  66400055358, 66519191452, 66637714593, 66755624780, 66872922013, 66989606291, 67105677613, 67221135978, 67335981385, 67450213832,
  67563833318, 67676839840, 67789233397, 67901013985, 68012181602, 68122736245, 68232677910, 68342006593, 68450722289, 68558824994,
  68666314701, 68773191405, 68879455099, 68985105775, 69090143424, 69194568038, 69298379608, 69401578123, 69504163573, 69606135946,
  69707495231, 69808241417, 69908374492, 70007894443, 70106801258, 70205094924, 70302775429, 70399842761, 70496296906, 70592137853,
  70687365588, 70781980099, 70875981374, 70969369402, 71062144170, 71154305667, 71245853881, 71336788802, 71427110419, 71516818722,
  71605913701, 71694395347, 71782263651, 71869518605, 71956160202, 72042188434, 72127603294, 72212404777, 72296592877, 72380167590,
  72463128911, 72545476837, 72627211365, 72708332494, 72788840222, 72868734549, 72948015475, 73026683001, 73104737129, 73182177861,
  73259005201, 73335219153, 73410819723, 73485806916, 73560180739, 73633941200, 73707088307, 73779622070, 73851542498, 73922849603,
  73993543397, 74063623892, 74133091102, 74201945042, 74270185727, 74337813174, 74404827399, 74471228421, 74537016258, 74602190930,
  74666752458, 74730700863, 74794036167, 74856758394, 74918867567, 74980363711, 75041246852, 75101517015, 75161174228, 75220218519,
  75278649916, 75336468448, 75393674146, 75450267040, 75506247161, 75561614542, 75616369215, 75670511214, 75724040573, 75776957327,
  75829261511, 75880953162, 75932032315, 75982499008, 76032353278, 76081595164, 76130224704, 76178241937, 76225646902, 76272439639,
  76318620189, 76364188591, 76409144887, 76453489117, 76497221322, 76540341544, 76582849824, 76624746203, 76666030724, 76706703427,
  76746764354, 76786213547, 76825051047, 76863276895, 76900891133, 76937893801, 76974284939, 77010064588, 77045232787, 77079789575,
  77113734992, 77147069075, 77179791862, 77211903390, 77243403696, 77274292814, 77304570779, 77334237625, 77363293385, 77391738090,
  77419571770, 77446794455, 77473406173, 77499406951, 77524796814, 77549575786, 77573743890, 77597301146, 77620247572, 77642583186,
  77664308004, 77685422038, 77705925299, 77725817797, 77745099538, 77763770526, 77781830762, 77799280246, 77816118974, 77832346940,
  77847964134, 77862970543, 77877366151, 77891150939, 77904324884, 77916887960, 77928840135, 77940181375, 77950911642, 77961030892,
  77970539076, 77979436142, 77987722033, 77995396684, 78002460027, 78008911988, 78014752485, 78019981431, 78024598731, 78028604283,
  78031997978, 78034779699, 78036949318, 78038506700, 78039451717, 78039784252, 78039504199, 78038611463, 78037105957, 78034987605,
  78032256337, 78028912091, 78024954815, 78020384462, 78015200995, 78009404383, 78002994603, 77995971639, 77988335481, 77980086128,
  77971223583, 77961747857, 77951658968, 77940956938, 77929641797, 77917713581, 77905172329, 77892018089, 77878250913, 77863870859,
  77848877992, 77833272380, 77817054096, 77800223218, 77782779830, 77764724018, 77746055875, 77726775495, 77706882979, 77686378429,
  77665261953, 77643533662, 77621193671, 77598242097, 77574679061, 77550504688, 77525719105, 77500322443, 77474314834, 77447696413,
  77420467321, 77392627697, 77364177684, 77335117426, 77305447070, 77275166763, 77244276656, 77212776899, 77180667646, 77147949050,
  77114621266, 77080684451, 77046138761, 77010984353, 76975221386, 76938850019, 76901870410, 76864282718, 76826087103, 76787283723,
  76747872737, 76707854303, 76667228578, 76625995720, 76584155885, 76541709229, 76498655906, 76454996069, 76410729869, 76365857457,
  76320378981, 76274294588, 76227604423, 76180308628, 76132407347, 76083900726, 76034788909, 75985072037, 75934750248, 75883823674,
  75832292447, 75780156693, 75727416534, 75674072092, 75620123484, 75565570823, 75510414216, 75454653766, 75398289570, 75341321720,
  75283750304, 75225575404, 75166797095, 75107415448, 75047430526, 74986842387, 74925651082, 74863856656, 74801459147, 74738458588,
  74674855004, 74610648414, 74545838827, 74480426246, 74414410664, 74347792067, 74280570431, 74212745724, 74144317904, 74075286920,
  74005652710, 73935415204, 73864574321, 73793129968, 73721082043, 73648430433, 73575175012, 73501315642, 73426852174, 73351784445,
  73276112280, 73199835489, 73122953871, 73045467208, 72967375268, 72888677804, 72809374554, 72729465240, 72648949567, 72567827222,
  72486097875, 72403761177, 72320816761, 72237264240, 72153103206, 72068333231, 71982953865, 71896964636, 71810365046, 71723154575,
  71635332676, 71546898775, 71457852271, 71368192533, 71277918900, 71187030680, 71095527146, 71003407536, 70910671052, 70817316855,
  70723344065, 70628751758, 70533538963, 70437704659, 70341247770, 70244167162, 70146461639, 70048129934, 69949170706, 69849582528,
  69749363879, 69648513129, 69547028516, 69444911487, 69342163471, 69238786240, 69134781717, 69030151256, 68924896195, 68819017826,
  68712517450, 68605396347, 68497655781, 68389296995, 68280321189, 68170729569, 68060523325, 67949703625, 67838271621, 67726228418,
  67613575077, 67500312693, 67386442397, 67271965192, 67156882035, 67041193974, 66924902011, 66808007157, 66690510544, 66572413088,
  66453715657, 66334419128, 66214524417, 66094032362, 65972943784, 65851259483, 65728980239, 65606106815, 65482639982, 65358580493,
  65233929050, 65108686337, 64982853047, 64856429854, 64729417475, 64601816544, 64473627579, 64344851142, 64215487775, 64085538550,
  63955003508, 63823883161, 63692178000, 63559888497, 63427015101, 63293558241, 63159518324, 63024895736, 62889690808, 62753903882,
  62617535279, 62480585299, 62343054219, 62204942293, 62066249717, 61926976701, 61787123431, 61646690071, 61505676762, 61364083582,
  61221910625, 61079157960, 60935825632, 60791913662, 60647422046, 60502350755, 60356699735, 60210468866, 60063658042, 59916267131,
  59768295976, 59619744393, 59470612170, 59320899584, 59170607313, 59019734964, 58868282203, 58716248579, 58563633610, 58410436876,
  58256657834, 58102295911, 57947351062, 57791822645, 57635709988, 57479012383, 57321729091, 57163859337, 57005402312, 56846357272,
  56686723336, 56526499585, 56365685063, 56204278881, 56042280005, 55879687361, 55716499944, 55552716596, 55388336456, 55223358392,
  55057781113, 54891603281, 54724823512, 54557440375, 54389452512, 54220858391, 54051656428, 53881844987, 53711422378, 53540386986,
  53368737007, 53196470576, 53023585768, 52850080798, 52675953718, 52501202209, 52325824202, 52149817485, 51973179641, 51795908419,
  51618001227, 51439455696, 51260269035, 51080438592, 50899961562, 50718835033, 50537056018, 50354621403, 50171527943, 49987772300,
  49803351018, 49618260515, 49432497091, 49246056878, 49058936006, 48871130302, 48682635430, 48493446882, 48303559966, 48112969792,
  47921671265, 47729659062, 47536927624, 47343471134, 47149283565, 46954358502, 46758689202, 46562268568, 46365089110, 46167142906,
  45968421559, 45768916140, 45568617149, 45367514368, 45165596806, 44962852579, 44759268752, 44554831149, 44349524065, 44143329917,
  43936228708, 43728196373, 43519776237, 43310966560, 43101827181, 42892385346, 42682546634, 42472309242, 42261667081, 42050622576,
  41839173868, 41627319077, 41415056302, 41202379236, 40989290330, 40775787623, 40561869134, 40347532861, 40132772258, 39917580696,
  39701965217, 39485932948, 39269463278, 39052549348, 38835207705, 38617431458, 38399223146, 38180604459, 37961539621, 37742021487,
  37522052550, 37301640237, 37080772343, 36859446439, 36637660055, 36415410714, 36192695896, 35969518156, 35745874945, 35521758509,
  35297166192, 35072100581, 34846558989, 34620549335, 34394058238, 34167066710, 33939582691, 33711603296, 33483219219, 33254256156,
  33024794390, 32794830907, 32564362650, 32333386521, 32101899380, 31869898041, 31637379274, 31404333902, 31170764508, 30936667721,
  30702040120, 30466878235, 30231178542, 29994931276, 29758139005, 29520798044, 29282904664, 29044455052, 28805438883, 28565858712,
  28325710570, 28084990398, 27843694083, 27601817445, 27359356236, 27116306136, 26872655826, 26628407774, 26383557437, 26138100191,
  25892031331, 25645346070, 25398127310, 25150443422, 24902113063, 24653145839, 24403521466, 24153234437, 23902294533, 23650680660,
  23398387018, 23145502717, 22891926557, 22637652352, 22382673817, 22126984508, 21870577862, 21613447194, 21355602793, 21097020489,
  20837693152, 20577613457, 20316791950, 20055202941, 19792838631, 19529709719, 19265789257, 19001126427, 18735674360, 18469404789,
  18202308698, 17934376797, 17665599577, 17395988136, 17125511550, 16854159524, 16581921503, 16308786593, 16034766090, 15759825964,
  15483954343, 15207139022, 14929401725, 14650713283, 14371008295, 14090327289, 13808643771, 13525920606, 13242183629, 12957372657,
  12671523089, 12384560503, 12096506073, 11807330978, 11517014365, 11225540292, 10932884451, 10639021328, 10343931989, 10047592758,
  9749979092, 9451067220, 9150824783, 8849247691, 8546280556, 8241891488, 7936046863, 7628710875, 7319845252, 7009410129,
  6697361858, 6383654911, 6068239836, 5751075061, 5432088582, 5111218443, 4788397436, 4463551835, 4136600714, 3807455372,
  3476016923, 3142179415, 2805811276, 2466770945, 2124895551, 1779994486, 1431843796, 1080169672, 724636755, 364817416,
  0]

private def c170_out : List Nat :=
[0, 305980568, 611359868, 916137865, 1220314523, 1523889806, 1826863679, 2129236106, 2431007052, 2732176482,
  3032744361, 3332710654, 3632075325, 3930838340, 4228999664, 4526559262, 4823517099, 5119873141, 5415627353, 5710779701,
  6005330151, 6299278668, 6592625218, 6885369767, 7177512281, 7469052726, 7759991069, 8050327275, 8340061311, 8629193143,
  8917722738, 9205650062, 9492975082, 9779697765, 10065818077, 10351335986, 10636251458, 10920564461, 11204274961, 11487382926,
  11769888323, 12051791120, 12333091284, 12613788782, 12893883583, 13173375653, 13452264961, 13730551475, 14008235163, 14285315992,
  14561793931, 14837668948, 15112941012, 15387610090, 15661676152, 15935139166, 16207999100, 16480255924, 16751909606, 17022960115,
  17293407421, 17563251492, 17832492298, 18101129808, 18369163991, 18636594817, 18903422255, 19169646276, 19435266849, 19700283944,
  19964697531, 20228507580, 20491714061, 20754316944, 21016316200, 21277711800, 21538503714, 21798691912, 22058276366, 22317257046,
  22575633924, 22833406971, 23090576157, 23347141455, 23603102835, 23858460270, 24113213731, 24367363189, 24620908617, 24873849987,
  25126187271, 25377920441, 25629049469, 25879574329, 26129494992, 26378811432, 26627523621, 26875631532, 27123135138, 27370034413,
  27616329330, 27862019862, 28107105984, 28351587668, 28595464889, 28838737621, 29081405837, 29323469512, 29564928621, 29805783138,
  30046033037, 30285678294, 30524718883, 30763154779, 31000985958, 31238212395, 31474834065, 31710850944, 31946263008, 32181070232,
  32415272593, 32648870066, 32881862628, 33114250255, 33346032924, 33577210612, 33807783295, 34037750951, 34267113556, 34495871088,
  34724023524, 34951570841, 35178513018, 35404850032, 35630581860, 35855708481, 36080229874, 36304146016, 36527456886, 36750162462,
  36972262724, 37193757650, 37414647219, 37634931410, 37854610202, 38073683575, 38292151508, 38510013981, 38727270973, 38943922465,
  39159968436, 39375408866, 39590243735, 39804473024, 40018096713, 40231114783, 40443527214, 40655333987, 40866535082, 41077130481,
  41287120164, 41496504112, 41705282307, 41913454729, 42121021360, 42327982181, 42534337174, 42740086320, 42945229600, 43149766996,
  43353698489, 43557024061, 43759743694, 43961857369, 44163365068, 44364266773, 44564562465, 44764252126, 44963335738, 45161813283,
  45359684743, 45556950100, 45753609336, 45949662432, 46145109371, 46339950135, 46534184706, 46727813066, 46920835197, 47113251081,
  47305060700, 47496264037, 47686861074, 47876851794, 48066236179, 48255014211, 48443185873, 48630751147, 48817710016, 49004062463,
  49189808471, 49374948022, 49559481099, 49743407686, 49926727765, 50109441319, 50291548332, 50473048787, 50653942668, 50834229958,
  51013910640, 51192984699, 51371452118, 51549312881, 51726566972, 51903214376, 52079255077, 52254689059, 52429516307, 52603736805,
  52777350539, 52950357493, 53122757653, 53294551004, 53465737531, 53636317220, 53806290057, 53975656028, 54144415119, 54312567316,
  54480112606, 54647050976, 54813382412, 54979106902, 55144224433, 55308734992, 55472638567, 55635935146, 55798624717, 55960707268,
  56122182788, 56283051266, 56443312690, 56602967050, 56762014335, 56920454535, 57078287640, 57235513640, 57392132525, 57548144286,
  57703548914, 57858346399, 58012536733, 58166119908, 58319095915, 58471464747, 58623226396, 58774380854, 58924928114, 59074868170,
  59224201014, 59372926640, 59521045042, 59668556214, 59815460151, 59961756847, 60107446297, 60252528496, 60397003439, 60540871122,
  60684131541, 60826784692, 60968830571, 61110269175, 61251100501, 61391324545, 61530941305, 61669950779, 61808352964, 61946147858,
  62083335460, 62219915768, 62355888780, 62491254495, 62626012912, 62760164031, 62893707851, 63026644371, 63158973591, 63290695511,
  63421810131, 63552317452, 63682217474, 63811510197, 63940195622, 64068273749, 64195744580, 64322608115, 64448864356, 64574513303,
  64699554958, 64823989322, 64947816397, 65071036183, 65193648682, 65315653896, 65437051826, 65557842472, 65678025837, 65797601921,
  65916570726, 66034932252, 66152686501, 66269833473, 66386373169, 66502305589, 66617630734, 66732348604, 66846459198, 66959962517,
  67072858559, 67185147323, 67296828809, 67407903014, 67518369936, 67628229573, 67737481922, 67846126979, 67954164740, 68061595201,
  68168418356, 68274634200, 68380242726, 68485243927, 68589637795, 68693424321, 68796603496, 68899175309, 69001139751, 69102496809,
  69203246473, 69303388731, 69402923570, 69501850978, 69600170942, 69697883450, 69794988488, 69891486043, 69987376102, 70082658652,
  70177333680, 70271401173, 70364861117, 70457713500, 70549958309, 70641595532, 70732625156, 70823047170, 70912861562, 71002068320,
  71090667434, 71178658893, 71266042687, 71352818806, 71438987241, 71524547983, 71609501024, 71693846357, 71777583974, 71860713870,
  71943236038, 72025150473, 72106457170, 72187156125, 72267247335, 72346730798, 72425606512, 72503874475, 72581534687, 72658587148,
  72735031860, 72810868824, 72886098043, 72960719520, 73034733260, 73108139267, 73180937547, 73253128107, 73324710954, 73395686096,
  73466053542, 73535813302, 73604965387, 73673509808, 73741446577, 73808775708, 73875497214, 73941611110, 74007117411, 74072016134,
  74136307296, 74199990914, 74263067007, 74325535595, 74387396698, 74448650336, 74509296532, 74569335308, 74628766687, 74687590692,
  74745807349, 74803416682, 74860418718, 74916813482, 74972601003, 75027781307, 75082354424, 75136320382, 75189679211, 75242430942,
  75294575605, 75346113232, 75397043854, 75447367504, 75497084215, 75546194020, 75594696953, 75642593048, 75689882340, 75736564863,
  75782640652, 75828109743, 75872972171, 75917227972, 75960877182, 76003919837, 76046355973, 76088185626, 76129408832, 76170025628,
  76210036049, 76249440132, 76288237912, 76326429425, 76364014706, 76400993790, 76437366712, 76473133506, 76508294206, 76542848846,
  76576797458, 76610140074, 76642876727, 76675007447, 76706532264, 76737451207, 76767764305, 76797471585, 76826573074, 76855068797,
  76882958778, 76910243040, 76936921605, 76962994493, 76988461723, 77013323312, 77037579276, 77061229629, 77084274383, 77106713549,
  77128547136, 77149775149, 77170397593, 77190414470, 77209825780, 77228631520, 77246831685, 77264426267, 77281415255, 77297798636,
  77313576393, 77328748506, 77343314952, 77357275704, 77370630733, 77383380004, 77395523480, 77407061118, 77417992873, 77428318694,
  77438038525, 77447152306, 77455659972, 77463561452, 77470856669, 77477545542, 77483627981, 77489103892, 77493973172, 77498235713,
  77501891396, 77504940097, 77507381681, 77509216004, 77510442931, 77511062337, 77511074107, 77510478139, 77509274339, 77507462620,
  77505042905, 77502015125, 77498379217, 77494135127, 77489282809, 77483822224, 77477753339, 77471076129, 77463790577, 77455896671,
  77447394407, 77438283786, 77428564816, 77418237511, 77407301892, 77395757984, 77383605819, 77370845434, 77357476872, 77343500182,
  77328915418, 77313722639, 77297921909, 77281513296, 77264496874, 77246872720, 77228640915, 77209801545, 77190354700, 77170300473,
  77149638962, 77128370268, 77106494494, 77084011748, 77060922142, 77037225789, 77012922807, 76988013315, 76962497436, 76936375295,
  76909647021, 76882312744, 76854372596, 76825826710, 76796675222, 76766918270, 76736555993, 76705588532, 76674016028, 76641838625,
  76609056467, 76575669699, 76541678468, 76507082920, 76471883202, 76436079462, 76399671848, 76362660508, 76325045590, 76286827242,
  76248005612, 76208580847, 76168553094, 76127922498, 76086689205, 76044853359, 76002415104, 75959374581, 75915731931, 75871487293,
  75826640804, 75781192599, 75735142813, 75688491576, 75641239021, 75593385284, 75544930496, 75495874788, 75446218285, 75395961110,
  75345103382, 75293645216, 75241586723, 75188928014, 75135669194, 75081810365, 75027351622, 74972293057, 74916634757, 74860376802,
  74803519268, 74746062225, 74688005738, 74629349865, 74570094659, 74510240167, 74449786428, 74388733476, 74327081337, 74264830032,
  74201979576, 74138529975, 74074481228, 74009833326, 73944586251, 73878739977, 73812294469, 73745249684, 73677605568, 73609362058,
  73540519083, 73471076560, 73401034396, 73330392487, 73259150720, 73187308971, 73114867102, 73041824965, 72968182398, 72893939227,
  72819095266, 72743650314, 72667604158, 72590956569, 72513707304, 72435856105, 72357402698, 72278346793, 72198688085, 72118426249,
  72037560944, 71956091810, 71874018469, 71791340522, 71708057550, 71624169114, 71539674753, 71454573983, 71368866296, 71282551160,
  71195628017, 71108096283, 71019955345, 70931204561, 70841843258, 70751870733, 70661286249, 70570089033, 70478278275, 70385853125,
  70292812693, 70199156044, 70104882195, 70009990114, 69914478715, 69818346853, 69721593321, 69624216841, 69526216061, 69427589543,
  69328335755, 69228453056, 69127939674, 69026797037, 68925026555, 68822629982, 68719609222, 68615965612, 68511700471, 68406815073,
  68301310701, 68195188617, 68088450067, 67981096277, 67873128429, 67764547713, 67655355299, 67545552341, 67435139971, 67324119279,
  67212491308, 67100257137, 66987417879, 66873974521, 66759928004, 66645279359, 66530029572, 66414179637, 66297730671, 66180683573,
  66063039195, 65944798399, 65825962085, 65706531076, 65586506176, 65465888169, 65344677822, 65222875881, 65100483102, 64977500223,
  64853927932, 64729766896, 64605017794, 64479681286, 64353758074, 64227248777, 64100153899, 63972473987, 63844209569, 63715361703,
  63585930414, 63455916202, 63325319544, 63194140896, 63062380695, 62930039356, 62797117272, 62663614816, 62529532304, 62394870066,
  62259628410, 62123807622, 61987407965, 61850429681, 61712872952, 61574737976, 61436024926, 61296733953, 61156865185, 61016418687,
  60875394541, 60733792803, 60591613507, 60448856660, 60305522246, 60161610224, 60017120528, 59872053025, 59726407598, 59580184103,
  59433382371, 59286002205, 59138043383, 58989506169, 58840391230, 58690698162, 58540426619, 58389576139, 58238146229, 58086136456,
  57933546268, 57780375080, 57626622835, 57472288881, 57317372534, 57161873077, 57005789758, 56849121793, 56691868362, 56534028710,
  56375601945, 56216587138, 56056983322, 55896789599, 55736004924, 55574628212, 55412658449, 55250094466, 55086935393, 54923180087,
  54758827247, 54593875525, 54428323528, 54262169815, 54095413018, 53928051595, 53760083954, 53591508448, 53422323378, 53252527119,
  53082117858, 52911093721, 52739452774, 52567193221, 52394313107, 52220810102, 52046682129, 51871926967, 51696542190, 51520525538,
  51343874410, 51166586429, 50988658794, 50810088845, 50630873768, 50451010644, 50270496475, 50089328140, 49907502386, 49725015866,
  49541865115, 49358046543, 49173556443, 48988390937, 48802546148, 48616017895, 48428801834, 48240893449, 48052288039, 47862980707,
  47672966349, 47482239635, 47290794999, 47098626616, 46905728451, 46712094081, 46517716756, 46322589370, 46126704427, 45930053997,
  45732629676, 45534422527, 45335423044, 45135621000, 44935005398, 44733564347, 44531284905, 44328152887, 44124152583, 43919266401,
  43713474339, 43506752324, 43299642508, 43092143151, 42884314092, 42676182577, 42467654185, 42258727113, 42049395272, 41839661087,
  41629522699, 41418978228, 41208025773, 40996659027, 40784880441, 40572688054, 40360079885, 40147053932, 39933603649, 39719722407,
  39505417248, 39290695299, 39075535949, 38859932339, 38643901016, 38427435089, 38210537097, 37993228729, 37775474210, 37557266396,
  37338607779, 37119505786, 36899948212, 36679932627, 36459456563, 36238517542, 36017113044, 35795245624, 35572912732, 35350106615,
  35126824617, 34903069326, 34678838054, 34454138720, 34228957943, 34003276735, 33777103036, 33550433961, 33323360204, 33095707461,
  32867556015, 32638902851, 32409744914, 32180079105, 31949902283, 31719211263, 31488002816, 31256267763, 31024008689, 30791222222,
  30557904941, 30324053376, 30089664003, 29854727056, 29619245105, 29383214464, 29146631404, 28909492112, 28671786263, 28433516412,
  28194678590, 27955268738, 27715282743, 27474716425, 27233565536, 26991825756, 26749485766, 26506548034, 26263008017, 26018861091,
  25774102551, 25528727610, 25282819169, 25036445601, 24789425562, 24541768658, 24293454604, 24044477895, 23794848311, 23544544758,
  23293561435, 23041987454, 22789721614, 22536757728, 22283089513, 22028710524, 21773614198, 21517793850, 21261259769, 21003987785,
  20745970768, 20487201393, 20227690205, 19967411516, 19706357526, 19444538934, 19181928792, 18918576282, 18654434535, 18389475284,
  18123689513, 17857067932, 17589601032, 17321299911, 17052133645, 16782091939, 16511164238, 16239339648, 15966629465, 15692999659,
  15418438358, 15142933356, 14866506378, 14589128256, 14310733587, 14031362900, 13750989702, 13469576856, 13187150199, 12903649547,
  12619110299, 12333458033, 12046713923, 11758849148, 11469842855, 11179679102, 10888333581, 10595780778, 10302001758, 10006972847,
  9710669501, 9413067949, 9114135832, 8813869059, 8512212244, 8209133496, 7904599191, 7598573523, 7291018220, 6981893416,
  6671155464, 6358758836, 6044654081, 5728799626, 5411123467, 5091563648, 4770052961, 4446517680, 4120876879, 3793041857,
  3462913727, 3130386539, 2795328720, 2457598708, 2117033634, 1773442888, 1426602518, 1076238714, 722016116, 363507096,
  0]

private def c171_out : List Nat :=
[0, 302924068, 605251441, 906982100, 1208116025, 1508653196, 1808593594, 2107937200, 2406683995, 2704833959,
  3002387073, 3299343318, 3595702675, 3891465124, 4186630647, 4481199224, 4775170837, 5068545466, 5361323093, 5653503699,
  5945087265, 6236073772, 6526463201, 6816255533, 7105450750, 7394048833, 7682049763, 7969453522, 8256260091, 8542469452,
  8828081586, 9113096474, 9397514098, 9681334440, 9964557482, 10247183205, 10529211590, 10810642620, 11091476276, 11371712540,
  11651351394, 11930392819, 12208836798, 12486683312, 12763932344, 13040583875, 13316637888, 13592094364, 13866953286, 14141214636,
  14414878396, 14687944549, 14960413076, 15232283960, 15503557184, 15774232729, 16044310579, 16313790715, 16582673121, 16850957778,
  17118644670, 17385733779, 17652225088, 17918118579, 18183414236, 18448112041, 18712211977, 18975714027, 19238618174, 19500924402,
  19762632693, 20023743030, 20284255397, 20544169777, 20803486153, 21062204509, 21320324828, 21577847093, 21834771288, 22091097397,
  22346825403, 22601955291, 22856487043, 23110420644, 23363756078, 23616493328, 23868632379, 24120173215, 24371115820, 24621460178,
  24871206274, 25120354092, 25368903616, 25616854831, 25864207721, 26110962271, 26357118466, 26602676291, 26847635730, 27091996769,
  27335759393, 27578923586, 27821489334, 28063456622, 28304825436, 28545595761, 28785767582, 29025340885, 29264315656, 29502691880,
  29740469543, 29977648631, 30214229130, 30450211027, 30685594307, 30920378956, 31154564961, 31388152309, 31621140985, 31853530977,
  32085322271, 32316514854, 32547108712, 32777103833, 33006500203, 33235297810, 33463496640, 33691096681, 33918097920, 34144500345,
  34370303943, 34595508702, 34820114609, 35044121652, 35267529819, 35490339098, 35712549476, 35934160942, 36155173484, 36375587089,
  36595401747, 36814617445, 37033234172, 37251251916, 37468670666, 37685490410, 37901711137, 38117332835, 38332355493, 38546779100,
  38760603645, 38973829117, 39186455504, 39398482796, 39609910981, 39820740049, 40030969988, 40240600788, 40449632437, 40658064925,
  40865898241, 41073132374, 41279767313, 41485803047, 41691239566, 41896076858, 42100314912, 42303953718, 42506993265, 42709433541,
  42911274536, 43112516238, 43313158637, 43513201722, 43712645481, 43911489903, 44109734978, 44307380694, 44504427040, 44700874005,
  44896721577, 45091969746, 45286618500, 45480667828, 45674117718, 45866968160, 46059219142, 46250870653, 46441922681, 46632375215,
  46822228244, 47011481757, 47200135742, 47388190188, 47575645084, 47762500418, 47948756180, 48134412358, 48319468940, 48503925916,
  48687783274, 48871041004, 49053699094, 49235757533, 49417216310, 49598075415, 49778334836, 49957994563, 50137054584, 50315514889,
  50493375468, 50670636310, 50847297404, 51023358740, 51198820308, 51373682097, 51547944097, 51721606298, 51894668691, 52067131265,
  52238994011, 52410256919, 52580919979, 52750983182, 52920446519, 53089309981, 53257573559, 53425237243, 53592301025, 53758764897,
  53924628850, 54089892876, 54254556966, 54418621113, 54582085308, 54744949544, 54907213814, 55068878110, 55229942425, 55390406752,
  55550271084, 55709535415, 55868199738, 56026264046, 56183728334, 56340592596, 56496856825, 56652521017, 56807585166, 56962049267,
  57115913314, 57269177304, 57421841231, 57573905091, 57725368880, 57876232594, 58026496229, 58176159782, 58325223249, 58473686627,
  58621549914, 58768813106, 58915476201, 59061539196, 59207002089, 59351864879, 59496127563, 59639790140, 59782852609, 59925314968,
  60067177216, 60208439352, 60349101376, 60489163287, 60628625085, 60767486770, 60905748342, 61043409801, 61180471147, 61316932381,
  61452793504, 61588054516, 61722715418, 61856776212, 61990236898, 62123097478, 62255357953, 62387018324, 62518078594, 62648538763,
  62778398834, 62907658809, 63036318689, 63164378476, 63291838172, 63418697780, 63544957301, 63670616737, 63795676090, 63920135362,
  64043994556, 64167253673, 64289912715, 64411971684, 64533430581, 64654289408, 64774548167, 64894206858, 65013265483, 65131724043,
  65249582539, 65366840972, 65483499341, 65599557647, 65715015890, 65829874069, 65944132184, 66057790233, 66170848215, 66283306127,
  66395163968, 66506421734, 66617079423, 66727137030, 66836594551, 66945451981, 67053709315, 67161366546, 67268423667, 67374880670,
  67480737547, 67585994288, 67690650883, 67794707321, 67898163591, 68001019681, 68103275579, 68204931272, 68305986747, 68406441990,
  68506296988, 68605551727, 68704206193, 68802260371, 68899714247, 68996567807, 69092821037, 69188473921, 69283526446, 69377978597,
  69471830361, 69565081723, 69657732669, 69749783186, 69841233261, 69932082880, 70022332031, 70111980701, 70201028879, 70289476552,
  70377323710, 70464570342, 70551216437, 70637261986, 70722706980, 70807551410, 70891795267, 70975438544, 71058481234, 71140923331,
  71222764828, 71304005721, 71384646005, 71464685676, 71544124731, 71622963167, 71701200983, 71778838177, 71855874749, 71932310700,
  72008146030, 72083380741, 72158014836, 72232048318, 72305481191, 72378313460, 72450545130, 72522176208, 72593206701, 72663636616,
  72733465963, 72802694750, 72871322988, 72939350687, 73006777859, 73073604517, 73139830673, 73205456342, 73270481538, 73334906276,
  73398730572, 73461954443, 73524577907, 73586600982, 73648023686, 73708846039, 73769068061, 73828689772, 73887711194, 73946132349,
  74003953260, 74061173950, 74117794442, 74173814761, 74229234932, 74284054980, 74338274931, 74391894812, 74444914650, 74497334472,
  74549154306, 74600374180, 74650994123, 74701014164, 74750434333, 74799254659, 74847475172, 74895095902, 74942116880, 74988538136,
  75034359701, 75079581606, 75124203882, 75168226560, 75211649670, 75254473244, 75296697312, 75338321905, 75379347053, 75419772787,
  75459599137, 75498826132, 75537453802, 75575482177, 75612911284, 75649741152, 75685971809, 75721603282, 75756635597, 75791068780,
  75824902856, 75858137848, 75890773781, 75922810676, 75954248556, 75985087440, 76015327348, 76044968297, 76074010305, 76102453387,
  76130297557, 76157542828, 76184189211, 76210236716, 76235685350, 76260535119, 76284786027, 76308438077, 76331491268, 76353945599,
  76375801065, 76397057660, 76417715374, 76437774196, 76457234112, 76476095104, 76494357153, 76512020236, 76529084326, 76545549394,
  76561415407, 76576682329, 76591350119, 76605418733, 76618888123, 76631758237, 76644029018, 76655700404, 76666772328, 76677244720,
  76687117502, 76696390592, 76705063901, 76713137336, 76720610795, 76727484170, 76733757346, 76739430201, 76744502603, 76748974413,
  76752845481, 76756115667, 76758784840, 76760852877, 76762319666, 76763185107, 76763449107, 76763111583, 76762172458, 76760631663,
  76758489138, 76755744828, 76752398687, 76748450675, 76743900760, 76738748916, 76732995123, 76726639369, 76719681648, 76712121959,
  76703960308, 76695196707, 76685831173, 76675863729, 76665294403, 76654123229, 76642350245, 76629975497, 76616999035, 76603420913,
  76589241191, 76574459932, 76559077204, 76543093079, 76526507633, 76509320945, 76491533100, 76473144185, 76454154291, 76434563512,
  76414371945, 76393579691, 76372186854, 76350193541, 76327599862, 76304405929, 76280611857, 76256217762, 76231223766, 76205629990,
  76179436558, 76152643595, 76125251228, 76097259586, 76068668798, 76039478997, 76009690315, 75979302886, 75948316845, 75916732327,
  75884549469, 75851768407, 75818389279, 75784412223, 75749837376, 75714664876, 75678894861, 75642527469, 75605562836, 75568001099,
  75529842394, 75491086856, 75451734620, 75411785818, 75371240583, 75330099046, 75288361337, 75246027583, 75203097909, 75159572440,
  75115451299, 75070734605, 75025422479, 74979515045, 74933012423, 74885914731, 74838222084, 74789934592, 74741052362, 74691575498,
  74641504099, 74590838263, 74539578084, 74487723651, 74435275049, 74382232357, 74328595649, 74274364994, 74219540456, 74164122093,
  74108109958, 74051504097, 73994304551, 73936511355, 73878124536, 73819144116, 73759570110, 73699402527, 73638641369, 73577286631,
  73515338301, 73452796357, 73389660769, 73325931501, 73261608505, 73196691727, 73131181102, 73065076555, 72998378003, 72931085353,
  72863198500, 72794717330, 72725641718, 72655971529, 72585706614, 72514846814, 72443391957, 72371341859, 72298696322, 72225455136,
  72151618076, 72077184904, 72002155367, 71926529197, 71850306110, 71773485807, 71696067972, 71618052273, 71539438358, 71460225859,
  71380414388, 71300003538, 71218992882, 71137381972, 71055170339, 70972357492, 70888942915, 70804926068, 70720306386, 70635083278,
  70549256124, 70462824276, 70375787056, 70288143755, 70199893629, 70111035901, 70021569756, 69931494341, 69840808761, 69749512077,
  69657603304, 69565081407, 69471945298, 69378193831, 69283825798, 69188839922, 69093234851, 68997009149, 68900161287, 68802689628,
  68704592405, 68605871018, 68506526850, 68406561264, 68305975967, 68204772813, 68102953095, 68000518087, 67897469021, 67793807134,
  67689533646, 67584649759, 67479156657, 67373055480, 67266347376, 67159033473, 67051114883, 66942592699, 66833467970, 66723741698,
  66613414923, 66502488719, 66390964033, 66278841767, 66166122915, 66052808424, 65938899250, 65824396471, 65709300950, 65593613502,
  65477334952, 65360466165, 65243007927, 65124961008, 65006326157, 64887104105, 64767295563, 64646901255, 64525921884, 64404358103,
  64282210548, 64159479865, 64036166680, 63912271662, 63787795399, 63662738363, 63537101070, 63410884017, 63284088228, 63156713701,
  63028760904, 62900230285, 62771122271, 62641437269, 62511175664, 62380337822, 62248924086, 62116934745, 61984370100, 61851230431,
  61717515997, 61583227035, 61448363759, 61312926326, 61176914906, 61040329647, 60903170675, 60765438091, 60627131937, 60488252269,
  60348799120, 60208772497, 60068172386, 59926998746, 59785251512, 59642930596, 59500035842, 59356567110, 59212524235, 59067907025,
  58922715262, 58776948701, 58630607584, 58483692551, 58336203178, 58188139098, 58039499830, 57890284862, 57740493743, 57590125901,
  57439180734, 57287658163, 57135557519, 56982878100, 56829619172, 56675779968, 56521359686, 56366357490, 56210772609, 56054604136,
  55897851126, 55740512598, 55582587638, 55424075187, 55264974147, 55105283488, 54945002030, 54784128886, 54622662901, 54460602761,
  54297947108, 54134694536, 53970843592, 53806392897, 53641340899, 53475685995, 53309426530, 53142560794, 52975087154, 52807003786,
  52638308809, 52469000281, 52299076398, 52128535197, 51957374343, 51785591752, 51613185197, 51440152247, 51266490637, 51092197762,
  50917271240, 50741708268, 50565506183, 50388662169, 50211173304, 50033036590, 49854248905, 49674806996, 49494707518, 49313947007,
  49132521876, 48950428420, 48767662765, 48584221038, 48400099064, 48215292505, 48029796853, 47843607416, 47656719306, 47469127430,
  47280826471, 47091810875, 46902074832, 46711612324, 46520416945, 46328481966, 46135800303, 45942364483, 45748166604, 45553198290,
  45357450636, 45160914171, 44963578708, 44765433294, 44566466085, 44366664193, 44166013496, 43964498353, 43762101253, 43558802286,
  43354577499, 43149966642, 42944967984, 42739579785, 42533861884, 42327841527, 42121424293, 41914608378, 41707387695, 41499764668,
  41291737438, 41083304125, 40874462828, 40665207240, 40455539812, 40245458583, 40034961572, 39824046777, 39612707652, 39400937568,
  39188743567, 38976132776, 38763084584, 38549592132, 38335671967, 38121317198, 37906530364, 37691333154, 37475689793, 37259593137,
  37043045678, 36826054843, 36608608427, 36390704000, 36172339094, 35953511231, 35734217891, 35514461629, 35294239895, 35073544936,
  34852374096, 34630729963, 34408609848, 34186021672, 33962952052, 33739382002, 33515319460, 33290761543, 33065798944, 32840257359,
  32614217071, 32387675065, 32160628286, 31933073635, 31705007971, 31476428109, 31247330820, 31017706925, 30787559009, 30556883700,
  30325677577, 30093937170, 29861658955, 29628833166, 29395462373, 29161542890, 28927070988, 28692042854, 28456448163, 28220289470,
  27983562806, 27746264111, 27508389273, 27269934113, 27030894382, 26791265760, 26551036928, 26310210354, 26068781495, 25826745727,
  25584098345, 25340834562, 25097037279, 24852774869, 24607865988, 24362320242, 24116117346, 23869251794, 23621733368, 23373540972,
  23124668807, 22875205983, 22625051301, 22374198573, 22122641516, 21870373685, 21617388517, 21363679327, 21109256404, 20854095578,
  20598189718, 20341531500, 20084131470, 19825963939, 19567021107, 19307313673, 19046814689, 18785573337, 18523542748, 18260694655,
  17997020041, 17732509617, 17467153875, 17200963912, 16933908804, 16665978256, 16397161713, 16127448281, 15856849255, 15585330607,
  15312880464, 15039486620, 14765170800, 14489903835, 14213620324, 13936360795, 13658098755, 13378797067, 13098481568, 12817092074,
  12534663984, 12251122876, 11966489924, 11680736307, 11393841172, 11105788576, 10816554212, 10526112567, 10234444705, 9941526951,
  9647334763, 9351844369, 9055023409, 8756867794, 8457322137, 8156354547, 7853931400, 7550016890, 7244572745, 6937559099,
  6628932305, 6318646835, 6006653238, 5692909941, 5377344940, 5059896279, 4740496750, 4419072627, 4095542984, 3769819120,
  3441802148, 3111386118, 2778439457, 2442820603, 2104366687, 1762887099, 1418157887, 1069905241, 717793801, 361395939,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 1010 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 880 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118875177 119796690 1000000 tailC_130_1024 880 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 830864267040 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    830864267040 * 921513 ^ 300 ≤ 19 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 19 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 1010, (runPrimalTours 1010 130 1024 300 (gsInitList180 1010)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 1010) (b := 130) (epsP := 1024) (s_sub_b := 880) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118875177) (bp := 119796690) (p := 921513) (q := 1000000)
    (D := 1000000000) (A := 830864267040) (B := 19) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 1010 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 841) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 1010 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 840) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 1010 170 44000 3 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 840) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 1010 170 44000 17 c169_out = c170_out := by
  have ha0 : runPrimalTours 1010 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 1010 170 44000 17 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 1010 170 44000 t c169_out) (show (17 : Nat) = 14 + 3 from rfl)).trans
      ((runPrimalTours_add 1010 170 44000 14 3 c169_out).trans
        ((congrArg (runPrimalTours 1010 170 44000 3) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 1010 171 44000 6 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 839) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 1010 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 1010 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 301138966 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 1010 W14_D_FIN W14_EPS_172 (runCone 1010 w14OuterCone c171_out) = 301138966 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 301138966 D24 (79003607 * 79003607) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 1010 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 1010 1010 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 1010 1010 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 1010, (gsSchedUQ24_180 1010 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 1010 w14OuterStages = (runPrimalTours 1010 171 W14_EPS_172 6 (runPrimalTours 1010 170 W14_EPS_172 17 (runPrimalTours 1010 169 W14_EPS_172 3 (runPrimalTours 1010 130 W14_EPS_PRE 300 (gsInitList180 1010))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 1010 w14OuterStages = (runPrimalTours 1010 171 44000 6 (runPrimalTours 1010 170 44000 17 (runPrimalTours 1010 169 44000 3 (runPrimalTours 1010 130 1024 300 (gsInitList180 1010))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 1010, (runPrimalTours 1010 169 44000 3 (runPrimalTours 1010 130 1024 300 (gsInitList180 1010))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 1010, (runPrimalTours 1010 170 44000 17 (runPrimalTours 1010 169 44000 3 (runPrimalTours 1010 130 1024 300 (gsInitList180 1010)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 17 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 1010 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 1010) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 1010) (le_refl 1010)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 1010) (le_refl 1010)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 301138966 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 1010 W14_D_FIN W14_EPS_172
            (runCone 1010 w14OuterCone (gsSchedUQ24_180 1010 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 1010 W14_D_FIN W14_EPS_172 (runCone 1010 w14OuterCone c171_out) := hmono_n
      _ = 301138966 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((301138966 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((79003607 * 79003607 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
