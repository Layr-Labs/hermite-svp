import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 641` Hermite Multiplier (`gamma = 2939671 / 10000 = 293.967100`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 170x9 -> 171x2 -> 172x17` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `190705532` (`gamma_exact = 293.967068 <= 293.967100`).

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
def W14_GAMMA_NUM : Nat := 2939671
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 170 9 W14_EPS_172
  , .primal 171 2 W14_EPS_172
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
[0, 1616568320, 3228084864, 4834549632, 6435962624, 8032323840, 9623633280, 11209890944, 12791096832, 14367250944,
  15938353280, 17504403840, 19065402624, 20621349632, 22172244864, 23718088320, 25258880000, 26794619904, 28325308032, 29850944384,
  31371528960, 32887061760, 34397542784, 35902972032, 37403349504, 38898675200, 40388949120, 41874171264, 43354341632, 44829460224,
  46299527040, 47764542080, 49224505344, 50679416832, 52129276544, 53574084480, 55013840640, 56448545024, 57878197632, 59302798464,
  60722347520, 62136844800, 63546290304, 64950684032, 66350025984, 67744316160, 69133554560, 70517741184, 71896876032, 73270959104,
  74639990400, 76003969920, 77362897664, 78716773632, 80065597824, 81409370240, 82748090880, 84081759744, 85410376832, 86733942144,
  88052455680, 89365917440, 90674327424, 91977685632, 93275992064, 94569246720, 95857449600, 97140600704, 98418700032, 99691747584,
  100959743360, 102222687360, 103480579584, 104733420032, 105981208704, 107223945600, 108461630720, 109694264064, 110921845632, 112144375424,
  113361853440, 114574279680, 115781654144, 116983976832, 118181247744, 119373466880, 120560634240, 121742749824, 122919813632, 124091825664,
  125258785920, 126420694400, 127577551104, 128729356032, 129876109184, 131017810560, 132154460160, 133286057984, 134412604032, 135534098304,
  136650540800, 137761931520, 138868270464, 139969557632, 141065793024, 142156976640, 143243108480, 144324188544, 145400216832, 146471193344,
  147537118080, 148597991040, 149653812224, 150704581632, 151750299264, 152790965120, 153826579200, 154857141504, 155882652032, 156903110784,
  157918517760, 158928872960, 159934176384, 160934428032, 161929627904, 162919776000, 163904872320, 164884916864, 165859909632, 166829850624,
  167794739840, 168754577280, 169709362944, 170659096832, 171603778944, 172543409280, 173477987840, 174407514624, 175331989632, 176251412864,
  177165784320, 178075104000, 178979371904, 179878588032, 180772752384, 181661864960, 182545925760, 183424934784, 184298892032, 185167797504,
  186031651200, 186890453120, 187744203264, 188592901632, 189436548224, 190275143040, 191108686080, 191937177344, 192760616832, 193579004544,
  194392340480, 195200624640, 196003857024, 196802037632, 197595166464, 198383243520, 199166268800, 199944242304, 200717164032, 201485033984,
  202247852160, 203005618560, 203758333184, 204505996032, 205248607104, 205986166400, 206718673920, 207446129664, 208168533632, 208885885824,
  209598186240, 210305434880, 211007631744, 211704776832, 212396870144, 213083911680, 213765901440, 214442839424, 215114725632, 215781560064,
  216443342720, 217100073600, 217751752704, 218398380032, 219039955584, 219676479360, 220307951360, 220934371584, 221555740032, 222172056704,
  222783321600, 223389534720, 223990696064, 224586805632, 225177863424, 225763869440, 226344823680, 226920726144, 227491576832, 228057375744,
  228618122880, 229173818240, 229724461824, 230270053632, 230810593664, 231346081920, 231876518400, 232401903104, 232922236032, 233437517184,
  233947746560, 234452924160, 234953049984, 235448124032, 235938146304, 236423116800, 236903035520, 237377902464, 237847717632, 238312481024,
  238772192640, 239226852480, 239676460544, 240121016832, 240560521344, 240994974080, 241424375040, 241848724224, 242268021632, 242682267264,
  243091461120, 243495603200, 243894693504, 244288732032, 244677718784, 245061653760, 245440536960, 245814368384, 246183148032, 246546875904,
  246905552000, 247259176320, 247607748864, 247951269632, 248289738624, 248623155840, 248951521280, 249274834944, 249593096832, 249906306944,
  250214465280, 250517571840, 250815626624, 251108629632, 251396580864, 251679480320, 251957328000, 252230123904, 252497868032, 252760560384,
  253018200960, 253270789760, 253518326784, 253760812032, 253998245504, 254230627200, 254457957120, 254680235264, 254897461632, 255109636224,
  255316759040, 255518830080, 255715849344, 255907816832, 256094732544, 256276596480, 256453408640, 256625169024, 256791877632, 256953534464,
  257110139520, 257261692800, 257408194304, 257549644032, 257686041984, 257817388160, 257943682560, 258064925184, 258181116032, 258292255104,
  258398342400, 258499377920, 258595361664, 258686293632, 258772173824, 258853002240, 258928778880, 258999503744, 259065176832, 259125798144,
  259181367680, 259231885440, 259277351424, 259317765632, 259353128064, 259383438720, 259408697600, 259428904704, 259444060032, 259454163584,
  259459215360, 259459215360, 259454163584, 259444060032, 259428904704, 259408697600, 259383438720, 259353128064, 259317765632, 259277351424,
  259231885440, 259181367680, 259125798144, 259065176832, 258999503744, 258928778880, 258853002240, 258772173824, 258686293632, 258595361664,
  258499377920, 258398342400, 258292255104, 258181116032, 258064925184, 257943682560, 257817388160, 257686041984, 257549644032, 257408194304,
  257261692800, 257110139520, 256953534464, 256791877632, 256625169024, 256453408640, 256276596480, 256094732544, 255907816832, 255715849344,
  255518830080, 255316759040, 255109636224, 254897461632, 254680235264, 254457957120, 254230627200, 253998245504, 253760812032, 253518326784,
  253270789760, 253018200960, 252760560384, 252497868032, 252230123904, 251957328000, 251679480320, 251396580864, 251108629632, 250815626624,
  250517571840, 250214465280, 249906306944, 249593096832, 249274834944, 248951521280, 248623155840, 248289738624, 247951269632, 247607748864,
  247259176320, 246905552000, 246546875904, 246183148032, 245814368384, 245440536960, 245061653760, 244677718784, 244288732032, 243894693504,
  243495603200, 243091461120, 242682267264, 242268021632, 241848724224, 241424375040, 240994974080, 240560521344, 240121016832, 239676460544,
  239226852480, 238772192640, 238312481024, 237847717632, 237377902464, 236903035520, 236423116800, 235938146304, 235448124032, 234953049984,
  234452924160, 233947746560, 233437517184, 232922236032, 232401903104, 231876518400, 231346081920, 230810593664, 230270053632, 229724461824,
  229173818240, 228618122880, 228057375744, 227491576832, 226920726144, 226344823680, 225763869440, 225177863424, 224586805632, 223990696064,
  223389534720, 222783321600, 222172056704, 221555740032, 220934371584, 220307951360, 219676479360, 219039955584, 218398380032, 217751752704,
  217100073600, 216443342720, 215781560064, 215114725632, 214442839424, 213765901440, 213083911680, 212396870144, 211704776832, 211007631744,
  210305434880, 209598186240, 208885885824, 208168533632, 207446129664, 206718673920, 205986166400, 205248607104, 204505996032, 203758333184,
  203005618560, 202247852160, 201485033984, 200717164032, 199944242304, 199166268800, 198383243520, 197595166464, 196802037632, 196003857024,
  195200624640, 194392340480, 193579004544, 192760616832, 191937177344, 191108686080, 190275143040, 189436548224, 188592901632, 187744203264,
  186890453120, 186031651200, 185167797504, 184298892032, 183424934784, 182545925760, 181661864960, 180772752384, 179878588032, 178979371904,
  178075104000, 177165784320, 176251412864, 175331989632, 174407514624, 173477987840, 172543409280, 171603778944, 170659096832, 169709362944,
  168754577280, 167794739840, 166829850624, 165859909632, 164884916864, 163904872320, 162919776000, 161929627904, 160934428032, 159934176384,
  158928872960, 157918517760, 156903110784, 155882652032, 154857141504, 153826579200, 152790965120, 151750299264, 150704581632, 149653812224,
  148597991040, 147537118080, 146471193344, 145400216832, 144324188544, 143243108480, 142156976640, 141065793024, 139969557632, 138868270464,
  137761931520, 136650540800, 135534098304, 134412604032, 133286057984, 132154460160, 131017810560, 129876109184, 128729356032, 127577551104,
  126420694400, 125258785920, 124091825664, 122919813632, 121742749824, 120560634240, 119373466880, 118181247744, 116983976832, 115781654144,
  114574279680, 113361853440, 112144375424, 110921845632, 109694264064, 108461630720, 107223945600, 105981208704, 104733420032, 103480579584,
  102222687360, 100959743360, 99691747584, 98418700032, 97140600704, 95857449600, 94569246720, 93275992064, 91977685632, 90674327424,
  89365917440, 88052455680, 86733942144, 85410376832, 84081759744, 82748090880, 81409370240, 80065597824, 78716773632, 77362897664,
  76003969920, 74639990400, 73270959104, 71896876032, 70517741184, 69133554560, 67744316160, 66350025984, 64950684032, 63546290304,
  62136844800, 60722347520, 59302798464, 57878197632, 56448545024, 55013840640, 53574084480, 52129276544, 50679416832, 49224505344,
  47764542080, 46299527040, 44829460224, 43354341632, 41874171264, 40388949120, 38898675200, 37403349504, 35902972032, 34397542784,
  32887061760, 31371528960, 29850944384, 28325308032, 26794619904, 25258880000, 23718088320, 22172244864, 20621349632, 19065402624,
  17504403840, 15938353280, 14367250944, 12791096832, 11209890944, 9623633280, 8032323840, 6435962624, 4834549632, 3228084864,
  1616568320, 0]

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
[0, 231131980, 461544492, 691237536, 920211111, 1148465218, 1375999856, 1602815024, 1828910722, 2054286948,
  2278943702, 2502880982, 2726098787, 2948597115, 3170375965, 3391435334, 3611775221, 3831395623, 4050296538, 4268477964,
  4485939898, 4702682338, 4918705280, 5134008722, 5348592661, 5562457094, 5775602018, 5988027430, 6199733326, 6410719703,
  6620986558, 6830533888, 7039361689, 7247469958, 7454858692, 7661527888, 7867477542, 8072707651, 8277218212, 8481009222,
  8684080678, 8886432578, 9088064918, 9288977696, 9489170909, 9688644554, 9887398630, 10085433134, 10282748064, 10479343419,
  10675219197, 10870375397, 11064812017, 11258529056, 11451526514, 11643804390, 11835362683, 12026201394, 12216320522, 12405720068,
  12594400033, 12782360418, 12969601224, 13156122452, 13341924104, 13527006182, 13711368688, 13895011625, 14077934995, 14260138802,
  14441623049, 14622387740, 14802432879, 14981758469, 15160364516, 15338251024, 15515417998, 15691865444, 15867593367, 16042601773,
  16216890668, 16390460058, 16563309950, 16735440350, 16906851265, 17077542703, 17247514671, 17416767176, 17585300225, 17753113827,
  17920207989, 18086582719, 18252238025, 18417173916, 18581390399, 18744887482, 18907665174, 19069723482, 19231062415, 19391681980,
  19551582185, 19710763038, 19869224546, 20026966716, 20183989555, 20340293070, 20495877266, 20650742150, 20804887727, 20958314002,
  21111020979, 21263008663, 21414277056, 21564826160, 21714655978, 21863766510, 22012157756, 22159829715, 22306782385, 22453015763,
  22598529844, 22743324623, 22887400093, 23030756244, 23173393067, 23315310550, 23456508678, 23596987437, 23736746811, 23875786781,
  24014107330, 24151708437, 24288590083, 24424752247, 24560194907, 24694918041, 24828921627, 24962205643, 25094770066, 25226614874,
  25357740044, 25488145554, 25617831383, 25746797508, 25875043909, 26002570565, 26129377456, 26255464563, 26380831867, 26505479350,
  26629406996, 26752614788, 26875102712, 26996870753, 27117918898, 27238247136, 27357855455, 27476743847, 27594912302, 27712360814,
  27829089378, 27945097989, 28060386643, 28174955339, 28288804077, 28401932858, 28514341684, 28626030560, 28736999491, 28847248484,
  28956777548, 29065586693, 29173675931, 29281045275, 29387694739, 29493624340, 29598834095, 29703324024, 29807094146, 29910144484,
  30012475061, 30114085902, 30214977032, 30315148479, 30414600271, 30513332437, 30611345008, 30708638015, 30805211491, 30901065470,
  30996199986, 31090615074, 31184310770, 31277287112, 31369544136, 31461081881, 31551900386, 31641999689, 31731379830, 31820040848,
  31907982784, 31995205677, 32081709567, 32167494494, 32252560498, 32336907617, 32420535891, 32503445359, 32585636058, 32667108025,
  32747861296, 32827895907, 32907211891, 32985809282, 33063688111, 33140848408, 33217290202, 33293013519, 33368018383, 33442304817,
  33515872841, 33588722473, 33660853728, 33732266618, 33802961152, 33872937336, 33942195173, 34010734662, 34078555798, 34145658571,
  34212042969, 34277708974, 34342656563, 34406885708, 34470396377, 34533188530, 34595262123, 34656617104, 34717253416, 34777170994,
  34836369766, 34894849652, 34952610563, 35009652403, 35065975065, 35121578434, 35176462383, 35230626774, 35284071459, 35336796277,
  35388801053, 35440085598, 35490649708, 35540493163, 35589615725, 35638017173, 35685697305, 35732655937, 35778892900, 35824408042,
  35869201226, 35913272337, 35956621268, 35999247930, 36041152245, 36082334152, 36122793602, 36162530561, 36201545005, 36239836925,
  36277406323, 36314253213, 36350377619, 36385779578, 36420459136, 36454416350, 36487651286, 36520164021, 36551954639, 36583023234,
  36613369908, 36642994771, 36671897940, 36700079541, 36727539705, 36754278570, 36780296281, 36805592988, 36830168848, 36854024021,
  36877158673, 36899572974, 36921267098, 36942241223, 36962495531, 36982030212, 37000845467, 37018941500, 37036318515, 37052976718,
  37068916315, 37084137513, 37098640517, 37112425532, 37125492768, 37137842433, 37149474733, 37160389871, 37170588049, 37180069464,
  37188834310, 37196882779, 37204215058, 37210831331, 37216731775, 37221916564, 37226385865, 37230139841, 37233178649, 37235502438,
  37237111354, 37238005536, 37238185115, 37237650214, 37236400946, 37234437416, 37231759718, 37228367938, 37224262150, 37219442416,
  37213908788, 37207661307, 37200700000, 37193024881, 37184635951, 37175533198, 37165716596, 37155186103, 37143941660, 37131983194,
  37119310613, 37105923808, 37091822652, 37077006999, 37061476683, 37045231519, 37028271299, 37010595794, 36992204752, 36973097898,
  36953274932, 36932735528, 36911479334, 36889505971, 36866815030, 36843406074, 36819278634, 36794432211, 36768866270, 36742580242,
  36715573521, 36687845462, 36659395381, 36630222550, 36600326199, 36569705510, 36538359618, 36506287607, 36473488505, 36439961283,
  36405704853, 36370718061, 36334999684, 36298548426, 36261362913, 36223441686, 36184783193, 36145385784, 36105247697, 36064367050,
  36022741827, 35980369859, 35937248801, 35893376098, 35848753873, 35803384294, 35757269410, 35710411106, 35662811315, 35614471933,
  35565395539, 35515583352, 35465037197, 35413758865, 35361750107, 35309012638, 35255548135, 35201358238, 35146444550, 35090808591,
  35034451889, 34977375933, 34919582177, 34861072035, 34801846884, 34741908015, 34681256728, 34619894286, 34557821914, 34495040797,
  34431552032, 34367356727, 34302455951, 34236850734, 34170542066, 34103530898, 34035818141, 33967404664, 33898291245, 33828478673,
  33757967696, 33686759023, 33614853318, 33542251206, 33468953944, 33394963305, 33320279653, 33244903425, 33168834896, 33092074299,
  33014621939, 32936477957, 32857642448, 32778116192, 32697899185, 32616991375, 32535392662, 32453102898, 32370121885, 32286449375,
  32202085202, 32117029015, 32031280411, 31944838933, 31857704209, 31769875673, 31681352704, 31592134766, 31502221122, 31411611418,
  31320304942, 31228300771, 31135597920, 31042195339, 30948091914, 30853286624, 30757778220, 30661565381, 30564646717, 30467020765,
  30368686159, 30269641283, 30169884441, 30069413857, 29968227937, 29866324873, 29763702370, 29660358460, 29556290989, 29451497533,
  29345975886, 29239723395, 29132737701, 29025015891, 28916555237, 28807352810, 28697405544, 28586710275, 28475263675, 28363062247,
  28250102375, 28136380289, 28021892059, 27906633603, 27790600623, 27673788821, 27556193509, 27437809788, 27318632539, 27198656408,
  27077875788, 26956284810, 26833877314, 26710646838, 26586586591, 26461689515, 26335948054, 26209354233, 26081899625, 25953575301,
  25824371780, 25694278974, 25563286115, 25431381705, 25298553326, 25164787571, 25030069891, 24894384388, 24757713576, 24620038014,
  24481335858, 24341582197, 24200747335, 24059436824, 23917658587, 23775399245, 23632639814, 23489388235, 23345641627, 23201490686,
  23056761111, 22911533189, 22765803907, 22619570213, 22472829011, 22325577164, 22177811489, 22029528761, 21880719804, 21731387206,
  21581527599, 21431137565, 21280213637, 21128752296, 20976743779, 20824190659, 20671089255, 20517435841, 20363226609, 20208451236,
  20053112283, 19897205784, 19740727685, 19583673877, 19426040185, 19267822365, 19109016102, 18949610081, 18789606775, 18629001646,
  18467790075, 18305967362, 18143528726, 17980557073, 17817120781, 17653038512, 17488319878, 17322944600, 17156907178, 16990217398,
  16822854173, 16654811710, 16486179125, 16316855226, 16146833832, 15976108667, 15804673293, 15632521155, 15459645576, 15286056853,
  15111730823, 14936660365, 14760838163, 14584274772, 14406944511, 14228839591, 14049970720, 13870310960, 13689909504, 13508719493,
  13326712671, 13143880033, 12960212301, 12775699979, 12590354177, 12404143984, 12217059118, 12029089039, 11840222866, 11650471911,
  11459802160, 11268201756, 11075658511, 10882194167, 10687779574, 10492349349, 10295944040, 10098537175, 9900091639, 9700633291,
  9500101971, 9298533103, 9095852292, 8892080739, 8687189652, 8481158208, 8273970497, 8065602246, 7856027978, 7645228796,
  7433181065, 7219860285, 7005242732, 6789296095, 6572016338, 6353348130, 6133259642, 5911717316, 5688685418, 5464125753,
  5237998541, 5010260227, 4780865386, 4549764679, 4316916660, 4082249465, 3845701296, 3607205124, 3366687428, 3124067517,
  2879256967, 2632157216, 2382662704, 2130642336, 1875955147, 1618439035, 1357904414, 1094128763, 826840422, 555707613,
  280309869, 0]

private def eVec130 : List Nat :=
[0, 6708192, 13402004, 20081299, 26745942, 33395795, 40030725, 46650598, 53255278, 59844634,
  66418533, 72976844, 79519435, 86046176, 92556938, 99051591, 105530007, 111992059, 118437619, 124866561,
  131278760, 137674091, 144052429, 150413651, 156757635, 163084257, 169393396, 175684932, 181958745, 188214714,
  194452722, 200672651, 206874383, 213057801, 219222790, 225369235, 231497021, 237606034, 243696161, 249767291,
  255819311, 261852110, 267865579, 273859608, 279834088, 285788912, 291723972, 297639161, 303534373, 309409505,
  315264451, 321099107, 326913371, 332707141, 338480315, 344232793, 349964474, 355675260, 361365052, 367033752,
  372681263, 378307490, 383912336, 389495707, 395057508, 400597647, 406116032, 411612569, 417087169, 422539741,
  427970195, 433378443, 438764397, 444127969, 449469073, 454787623, 460083534, 465356722, 470607103, 475834594,
  481039114, 486220581, 491378915, 496514035, 501625863, 506714321, 511779331, 516820816, 521838700, 526832909,
  531803366, 536750000, 541672735, 546571502, 551446226, 556296839, 561123270, 565925450, 570703310, 575456782,
  580185799, 584890295, 589570205, 594225463, 598856006, 603461770, 608042692, 612598711, 617129766, 621635796,
  626116741, 630572543, 635003144, 639408485, 643788511, 648143165, 652472392, 656776137, 661054347, 665306969,
  669533950, 673735239, 677910785, 682060537, 686184446, 690282464, 694354542, 698400634, 702420691, 706414670,
  710382524, 714324209, 718239682, 722128900, 725991820, 729828402, 733638604, 737422387, 741179712, 744910540,
  748614834, 752292557, 755943672, 759568145, 763165940, 766737025, 770281366, 773798931, 777289688, 780753607,
  784190657, 787600810, 790984037, 794340310, 797669602, 800971888, 804247141, 807495338, 810716455, 813910467,
  817077354, 820217093, 823329664, 826415046, 829473220, 832504169, 835507873, 838484316, 841433481, 844355354,
  847249918, 850117161, 852957069, 855769629, 858554829, 861312658, 864043106, 866746164, 869421822, 872070072,
  874690906, 877284318, 879850302, 882388853, 884899965, 887383636, 889839861, 892268638, 894669965, 897043842,
  899390268, 901709242, 904000767, 906264843, 908501474, 910710661, 912892409, 915046721, 917173604, 919273062,
  921345102, 923389731, 925406956, 927396786, 929359229, 931294295, 933201995, 935082338, 936935337, 938761004,
  940559351, 942330391, 944074138, 945790607, 947479813, 949141772, 950776500, 952384013, 953964330, 955517468,
  957043446, 958542283, 960013998, 961458613, 962876149, 964266626, 965630066, 966966492, 968275928, 969558397,
  970813923, 972042530, 973244245, 974419093, 975567099, 976688291, 977782697, 978850343, 979891259, 980905473,
  981893014, 982853913, 983788199, 984695903, 985577056, 986431691, 987259839, 988061533, 988836806, 989585691,
  990308224, 991004437, 991674366, 992318046, 992935513, 993526804, 994091956, 994631008, 995144001, 995630973,
  996091967, 996527026, 996936192, 997319511, 997677025, 998008783, 998314830, 998595213, 998849982, 999079184,
  999282871, 999461092, 999613898, 999741343, 999843478, 999920357, 999972033, 999998563, 1000000000, 999976401,
  999927824, 999854324, 999755960, 999632790, 999484873, 999312269, 999115038, 998893241, 998646939, 998376193,
  998081065, 997761619, 997417918, 997050024, 996658003, 996241918, 995801835, 995337820, 994849937, 994338253,
  993802834, 993243749, 992661063, 992054845, 991425163, 990772085, 990095680, 989396017, 988673166, 987927196,
  987158176, 986366179, 985551273, 984713530, 983853022, 982969818, 982063992, 981135615, 980184758, 979211495,
  978215898, 977198039, 976157992, 975095830, 974011626, 972905453, 971777385, 970627497, 969455862, 968262554,
  967047647, 965811217, 964553338, 963274083, 961973529, 960651750, 959308822, 957944818, 956559816, 955153889,
  953727113, 952279565, 950811319, 949322451, 947813036, 946283151, 944732872, 943162274, 941571432, 939960424,
  938329325, 936678211, 935007157, 933316241, 931605537, 929875123, 928125073, 926355465, 924566374, 922757876,
  920930046, 919082962, 917216699, 915331333, 913426940, 911503595, 909561375, 907600355, 905620611, 903622218,
  901605253, 899569790, 897515906, 895443675, 893353173, 891244476, 889117658, 886972794, 884809960, 882629231,
  880430681, 878214385, 875980418, 873728854, 871459830, 869173478, 866869932, 864549325, 862211788, 859857451,
  857486443, 855098893, 852694927, 850274673, 847838255, 845385798, 842917424, 840433258, 837933419, 835418029,
  832887207, 830341071, 827779741, 825203332, 822611960, 820005742, 817384790, 814749218, 812099139, 809434664,
  806755904, 804062969, 801355968, 798635009, 795900199, 793151646, 790389454, 787613729, 784824574, 782022094,
  779206390, 776377564, 773535718, 770680951, 767813363, 764933052, 762040116, 759134653, 756216759, 753286529,
  750344058, 747389440, 744422770, 741444138, 738453639, 735451362, 732437399, 729411839, 726374772, 723326286,
  720266468, 717195407, 714113188, 711019898, 707915621, 704800443, 701674446, 698537714, 695390330, 692232376,
  689063933, 685885081, 682695901, 679496472, 676286874, 673067183, 669837478, 666597837, 663348334, 660089047,
  656820050, 653541419, 650253226, 646955547, 643648453, 640332017, 637006312, 633671408, 630327376, 626974286,
  623612208, 620241212, 616861365, 613472736, 610075392, 606669401, 603254829, 599831742, 596400205, 592960284,
  589512042, 586055545, 582590855, 579118035, 575637149, 572148257, 568651423, 565146705, 561634167, 558113867,
  554585865, 551050220, 547506992, 543956239, 540398018, 536832387, 533259403, 529679122, 526091601, 522496895,
  518895060, 515286151, 511670221, 508047325, 504417516, 500780849, 497137374, 493487145, 489830214, 486166633,
  482496451, 478819721, 475136493, 471453265, 467770037, 464086809, 460403581, 456720353, 453037125, 449353897,
  445670669, 441987441, 438304213, 434620985, 430937757, 427254529, 423571301, 419888073, 416204845, 412521617,
  408838389, 405155161, 401471933, 397788705, 394105477, 390422249, 386739021, 383055793, 379372565, 375689337,
  372006109, 368322881, 364639653, 360956425, 357273197, 353589969, 349906741, 346223513, 342540285, 338857057,
  335173829, 331490601, 327807373, 324124145, 320440917, 316757689, 313074461, 309391233, 305708005, 302024777,
  298341549, 294658320, 290975091, 287291862, 283608633, 279925404, 276242175, 272558946, 268875717, 265192488,
  261509259, 257826030, 254142801, 250459572, 246776343, 243093114, 239409885, 235726656, 232043427, 228360198,
  224676969, 220993740, 217310511, 213627282, 209944053, 206260824, 202577595, 198894366, 195211137, 191527908,
  187844679, 184161450, 180478221, 176794992, 173111763, 169428534, 165745305, 162062076, 158378847, 154695618,
  151012389, 147329160, 143645931, 139962702, 136279473, 132596244, 128913015, 125229786, 121546557, 117863328,
  114180099, 110496870, 106813641, 103130412, 99447183, 95763954, 92080725, 88397496, 84714267, 81031038,
  77347809, 73664580, 69981351, 66298122, 62614893, 58931664, 55248435, 51565206, 47881977, 44198748,
  40515519, 36832290, 33149061, 29465832, 25782603, 22099374, 18416145, 14732916, 11049687, 7366458,
  3683229, 0]

private def u130 : List Nat :=
[0, 231131981, 461544493, 691237537, 920211112, 1148465219, 1375999857, 1602815025, 1828910723, 2054286949,
  2278943703, 2502880983, 2726098788, 2948597116, 3170375966, 3391435335, 3611775222, 3831395624, 4050296539, 4268477965,
  4485939900, 4702682340, 4918705282, 5134008724, 5348592663, 5562457096, 5775602020, 5988027432, 6199733328, 6410719705,
  6620986560, 6830533890, 7039361691, 7247469960, 7454858694, 7661527890, 7867477544, 8072707653, 8277218214, 8481009224,
  8684080681, 8886432581, 9088064921, 9288977699, 9489170912, 9688644557, 9887398633, 10085433137, 10282748067, 10479343422,
  10675219200, 10870375400, 11064812020, 11258529059, 11451526517, 11643804393, 11835362686, 12026201397, 12216320525, 12405720071,
  12594400036, 12782360422, 12969601228, 13156122456, 13341924108, 13527006186, 13711368692, 13895011629, 14077934999, 14260138806,
  14441623053, 14622387744, 14802432883, 14981758473, 15160364520, 15338251028, 15515418002, 15691865448, 15867593371, 16042601777,
  16216890672, 16390460062, 16563309954, 16735440354, 16906851270, 17077542708, 17247514676, 17416767181, 17585300230, 17753113832,
  17920207994, 18086582724, 18252238030, 18417173921, 18581390404, 18744887487, 18907665179, 19069723487, 19231062420, 19391681985,
  19551582190, 19710763043, 19869224551, 20026966721, 20183989560, 20340293075, 20495877271, 20650742155, 20804887732, 20958314007,
  21111020985, 21263008669, 21414277062, 21564826166, 21714655984, 21863766516, 22012157762, 22159829721, 22306782391, 22453015769,
  22598529850, 22743324629, 22887400099, 23030756250, 23173393073, 23315310556, 23456508684, 23596987443, 23736746817, 23875786787,
  24014107336, 24151708443, 24288590089, 24424752253, 24560194913, 24694918047, 24828921633, 24962205649, 25094770072, 25226614880,
  25357740050, 25488145561, 25617831390, 25746797515, 25875043916, 26002570572, 26129377463, 26255464570, 26380831874, 26505479357,
  26629407003, 26752614795, 26875102719, 26996870760, 27117918905, 27238247143, 27357855462, 27476743854, 27594912309, 27712360821,
  27829089385, 27945097996, 28060386650, 28174955346, 28288804084, 28401932865, 28514341691, 28626030567, 28736999498, 28847248491,
  28956777555, 29065586700, 29173675938, 29281045282, 29387694746, 29493624347, 29598834102, 29703324031, 29807094153, 29910144491,
  30012475068, 30114085910, 30214977040, 30315148487, 30414600279, 30513332445, 30611345016, 30708638023, 30805211499, 30901065478,
  30996199994, 31090615082, 31184310778, 31277287120, 31369544144, 31461081889, 31551900394, 31641999697, 31731379838, 31820040856,
  31907982792, 31995205685, 32081709575, 32167494502, 32252560506, 32336907625, 32420535899, 32503445367, 32585636066, 32667108033,
  32747861304, 32827895915, 32907211899, 32985809290, 33063688119, 33140848416, 33217290210, 33293013527, 33368018391, 33442304825,
  33515872849, 33588722481, 33660853736, 33732266626, 33802961160, 33872937344, 33942195181, 34010734670, 34078555806, 34145658579,
  34212042977, 34277708982, 34342656571, 34406885716, 34470396385, 34533188538, 34595262131, 34656617112, 34717253424, 34777171002,
  34836369774, 34894849660, 34952610571, 35009652411, 35065975073, 35121578442, 35176462391, 35230626782, 35284071467, 35336796285,
  35388801061, 35440085606, 35490649716, 35540493171, 35589615733, 35638017181, 35685697313, 35732655945, 35778892908, 35824408050,
  35869201234, 35913272345, 35956621276, 35999247938, 36041152253, 36082334160, 36122793610, 36162530569, 36201545013, 36239836933,
  36277406331, 36314253221, 36350377627, 36385779586, 36420459144, 36454416358, 36487651294, 36520164029, 36551954647, 36583023242,
  36613369916, 36642994779, 36671897948, 36700079549, 36727539713, 36754278578, 36780296289, 36805592996, 36830168856, 36854024029,
  36877158681, 36899572982, 36921267106, 36942241231, 36962495539, 36982030220, 37000845475, 37018941508, 37036318523, 37052976726,
  37068916323, 37084137521, 37098640525, 37112425540, 37125492776, 37137842441, 37149474741, 37160389879, 37170588057, 37180069472,
  37188834318, 37196882787, 37204215066, 37210831339, 37216731783, 37221916572, 37226385873, 37230139849, 37233178657, 37235502446,
  37237111362, 37238005544, 37238185123, 37237650222, 37236400954, 37234437424, 37231759726, 37228367946, 37224262158, 37219442424,
  37213908796, 37207661315, 37200700008, 37193024889, 37184635959, 37175533206, 37165716604, 37155186111, 37143941668, 37131983202,
  37119310621, 37105923816, 37091822660, 37077007007, 37061476691, 37045231527, 37028271307, 37010595802, 36992204760, 36973097906,
  36953274940, 36932735536, 36911479342, 36889505979, 36866815038, 36843406082, 36819278642, 36794432219, 36768866278, 36742580250,
  36715573529, 36687845470, 36659395389, 36630222558, 36600326207, 36569705518, 36538359626, 36506287615, 36473488513, 36439961291,
  36405704861, 36370718069, 36334999692, 36298548434, 36261362921, 36223441694, 36184783201, 36145385792, 36105247705, 36064367058,
  36022741835, 35980369867, 35937248809, 35893376105, 35848753880, 35803384301, 35757269417, 35710411113, 35662811322, 35614471940,
  35565395546, 35515583359, 35465037204, 35413758872, 35361750114, 35309012645, 35255548142, 35201358245, 35146444557, 35090808598,
  35034451896, 34977375940, 34919582184, 34861072042, 34801846891, 34741908022, 34681256735, 34619894293, 34557821921, 34495040804,
  34431552039, 34367356734, 34302455958, 34236850741, 34170542073, 34103530905, 34035818148, 33967404671, 33898291252, 33828478680,
  33757967703, 33686759030, 33614853325, 33542251213, 33468953951, 33394963312, 33320279660, 33244903432, 33168834903, 33092074306,
  33014621946, 32936477963, 32857642454, 32778116198, 32697899191, 32616991381, 32535392668, 32453102904, 32370121891, 32286449381,
  32202085208, 32117029021, 32031280417, 31944838939, 31857704215, 31769875679, 31681352710, 31592134772, 31502221128, 31411611424,
  31320304948, 31228300777, 31135597926, 31042195345, 30948091920, 30853286630, 30757778226, 30661565387, 30564646723, 30467020771,
  30368686165, 30269641289, 30169884447, 30069413863, 29968227943, 29866324879, 29763702376, 29660358466, 29556290995, 29451497539,
  29345975891, 29239723400, 29132737706, 29025015896, 28916555242, 28807352815, 28697405549, 28586710280, 28475263680, 28363062252,
  28250102380, 28136380294, 28021892064, 27906633608, 27790600628, 27673788826, 27556193514, 27437809793, 27318632544, 27198656413,
  27077875793, 26956284815, 26833877319, 26710646843, 26586586596, 26461689520, 26335948059, 26209354238, 26081899630, 25953575306,
  25824371785, 25694278979, 25563286120, 25431381710, 25298553331, 25164787576, 25030069895, 24894384392, 24757713580, 24620038018,
  24481335862, 24341582201, 24200747339, 24059436828, 23917658591, 23775399249, 23632639818, 23489388239, 23345641631, 23201490690,
  23056761115, 22911533193, 22765803911, 22619570217, 22472829015, 22325577168, 22177811493, 22029528765, 21880719808, 21731387210,
  21581527603, 21431137569, 21280213641, 21128752300, 20976743783, 20824190663, 20671089259, 20517435845, 20363226613, 20208451240,
  20053112286, 19897205787, 19740727688, 19583673880, 19426040188, 19267822368, 19109016105, 18949610084, 18789606778, 18629001649,
  18467790078, 18305967365, 18143528729, 17980557076, 17817120784, 17653038515, 17488319881, 17322944603, 17156907181, 16990217401,
  16822854176, 16654811713, 16486179128, 16316855229, 16146833835, 15976108670, 15804673296, 15632521158, 15459645579, 15286056856,
  15111730826, 14936660368, 14760838166, 14584274775, 14406944513, 14228839593, 14049970722, 13870310962, 13689909506, 13508719495,
  13326712673, 13143880035, 12960212303, 12775699981, 12590354179, 12404143986, 12217059120, 12029089041, 11840222868, 11650471913,
  11459802162, 11268201758, 11075658513, 10882194169, 10687779576, 10492349351, 10295944042, 10098537177, 9900091641, 9700633293,
  9500101973, 9298533105, 9095852294, 8892080741, 8687189654, 8481158210, 8273970499, 8065602248, 7856027979, 7645228797,
  7433181066, 7219860286, 7005242733, 6789296096, 6572016339, 6353348131, 6133259643, 5911717317, 5688685419, 5464125754,
  5237998542, 5010260228, 4780865387, 4549764680, 4316916661, 4082249466, 3845701297, 3607205125, 3366687429, 3124067518,
  2879256968, 2632157217, 2382662705, 2130642337, 1875955148, 1618439036, 1357904415, 1094128764, 826840423, 555707614,
  280309870, 0]

private def c170_out : List Nat :=
[0, 194396085, 388189127, 581379080, 773965899, 965949539, 1157329956, 1348107108, 1538280952, 1727851448,
  1916818555, 2105182234, 2292942447, 2480099156, 2666652325, 2852601919, 3037947903, 3222690244, 3406828908, 3590363865,
  3773295084, 3955622535, 4137346190, 4318466021, 4498982001, 4678894105, 4858202308, 5036906586, 5215006917, 5392503278,
  5569395650, 5745684012, 5921368345, 6096448632, 6270924856, 6444797000, 6618065050, 6790728991, 6962788810, 7134244495,
  7305096035, 7475343418, 7644986635, 7814025677, 7982460536, 8150291205, 8317517677, 8484139947, 8650158009, 8815571860,
  8980381496, 9144586915, 9308188115, 9471185095, 9633577854, 9795366393, 9956550712, 10117130812, 10277106696, 10436478365,
  10595245823, 10753409073, 10910968119, 11067922965, 11224273616, 11380020076, 11535162351, 11689700446, 11843634367, 11996964120,
  12149689710, 12301811144, 12453328427, 12604241566, 12754550567, 12904255435, 13053356177, 13201852798, 13349745304, 13497033700,
  13643717991, 13789798181, 13935274275, 14080146276, 14224414187, 14368078010, 14511137747, 14653593399, 14795444966, 14936692448,
  15077335843, 15217375149, 15356810362, 15495641477, 15633868488, 15771491388, 15908510169, 16044924820, 16180735330, 16315941686,
  16450543872, 16584541872, 16717935668, 16850725239, 16982910562, 17114491613, 17245468364, 17375840786, 17505608848, 17634772514,
  17763331747, 17891286507, 18018636751, 18145382432, 18271523500, 18397059903, 18521991583, 18646318480, 18770040530, 18893157664,
  19015669809, 19137576887, 19258878816, 19379575509, 19499666874, 19619152813, 19738033222, 19856307991, 19973977004, 20091040138,
  20207497263, 20323348241, 20438592926, 20553231163, 20667262788, 20780687646, 20893505592, 21005716492, 21117320224, 21228316674,
  21338705738, 21448487319, 21557661329, 21666227687, 21774186322, 21881537168, 21988280169, 22094415275, 22199942444, 22304861641,
  22409172837, 22512876011, 22615971148, 22718458239, 22820337283, 22921608283, 23022271249, 23122326197, 23221773149, 23320612132,
  23418843180, 23516466332, 23613481632, 23709889130, 23805688879, 23900880938, 23995465371, 24089442244, 24182811630, 24275573605,
  24367728248, 24459275644, 24550215880, 24640549047, 24730275239, 24819394555, 24907907097, 24995812969, 25083112279, 25169805137,
  25255891655, 25341371952, 25426246145, 25510514355, 25594176704, 25677233316, 25759684318, 25841529837, 25922770004, 26003404949,
  26083434805, 26162859706, 26241679787, 26319895183, 26397506031, 26474512469, 26550914634, 26626712664, 26701906698, 26776496874,
  26850483331, 26923866207, 26996645640, 27068821768, 27140394728, 27211364657, 27281731690, 27351495961, 27420657605, 27489216753,
  27557173536, 27624528083, 27691280522, 27757430978, 27822979575, 27887926438, 27952271694, 28016015468, 28079157883, 28141699057,
  28203639105, 28264978140, 28325716270, 28385853599, 28445390230, 28504326263, 28562661792, 28620396907, 28677531692, 28734066228,
  28790000589, 28845334845, 28900069060, 28954203293, 29007737597, 29060672018, 29113006597, 29164741368, 29215876359, 29266411592,
  29316347082, 29365682838, 29414418861, 29462555146, 29510091677, 29557028432, 29603365381, 29649102484, 29694239692, 29738776947,
  29782714182, 29826051320, 29868788275, 29910924950, 29952461236, 29993397016, 30033732161, 30073466530, 30112599970, 30151132316,
  30189063390, 30226393002, 30263120948, 30299247010, 30334770957, 30369692541, 30404011501, 30437727561, 30470840427, 30503349789,
  30535255321, 30566556678, 30597253497, 30627345396, 30656831974, 30685712810, 30713987461, 30741655463, 30768716330, 30795169552,
  30821014593, 30846250893, 30870877865, 30894894894, 30918301335, 30941096514, 30963279725, 30984850229, 31005807251, 31026149978,
  31045877559, 31064989101, 31083483668, 31101360275, 31118617887, 31135255417, 31151271718, 31166665581, 31181435727, 31195580802,
  31209099367, 31221989888, 31234250723, 31245880097, 31256879444, 31267250178, 31276994058, 31286112992, 31294608321, 31302481369,
  31309733415, 31316365745, 31322379627, 31327776310, 31332557025, 31336722958, 31340275303, 31343215235, 31345543911, 31347262469,
  31348372002, 31348873557, 31348768217, 31348057100, 31346741197, 31344821452, 31342298901, 31339174533, 31335449347, 31331124463,
  31326200785, 31320679168, 31314560478, 31307845619, 31300535418, 31292630682, 31284132201, 31275040743, 31265357059, 31255081909,
  31244216035, 31232760127, 31220714857, 31208080908, 31194858943, 31181049667, 31166653703, 31151671559, 31136103785, 31119950913,
  31103214003, 31085893086, 31067988663, 31049501216, 31030431204, 31010779067, 30990545224, 30969730071, 30948333984, 30926357283,
  30903800301, 30880663349, 30856946716, 30832650669, 30807775452, 30782321252, 30756288269, 30729676679, 30702486637, 30674718273,
  30646371656, 30617446871, 30587943977, 30557863010, 30527203981, 30495966877, 30464151660, 30431758267, 30398786568, 30365236448,
  30331107767, 30296400359, 30261114030, 30225248559, 30188804215, 30151781667, 30114180514, 30076000413, 30037240903, 29997901495,
  29957981760, 29917481147, 29876399075, 29834735489, 29792489740, 29749661146, 29706248993, 29662252532, 29617670981, 29572503523,
  29526749406, 29480407740, 29433477599, 29385958018, 29337848102, 29289146808, 29239853054, 29189965828, 29139483965, 29088406595,
  29036732579, 28984460618, 28931589367, 28878117435, 28824043383, 28769365846, 28714083284, 28658194107, 28601696671, 28544589279,
  28486870309, 28428537949, 28369590328, 28310025514, 28249841714, 28189036974, 28127608967, 28065555619, 28002874710, 27939563816,
  27875620680, 27811042703, 27745827510, 27679972302, 27613474422, 27546331057, 27478539290, 27410096126, 27340998446, 27271242998,
  27200826438, 27129745303, 27057996005, 26985574838, 26912477928, 26838701398, 26764241070, 26689092602, 26613251479, 26536713003,
  26459472278, 26381524203, 26302863450, 26223484454, 26143381392, 26062548231, 25980978550, 25898665600, 25815602279, 25731781091,
  25647194108, 25561832928, 25475688617, 25388751668, 25301011859, 25212458193, 25123078781, 25032860682, 24941789714, 24849850168,
  24757024454, 24663292571, 24568630449, 24473580526, 24378141062, 24282371896, 24186300274, 24089831774, 23992964594, 23895692646,
  23798018354, 23699939859, 23601455280, 23502562718, 23403255865, 23303537172, 23203404678, 23102856401, 23001890340, 22900499950,
  22798678601, 22696433335, 22593771279, 22490671822, 22387128105, 22283156675, 22178750641, 22073912542, 21968664067, 21862969441,
  21756821520, 21650222796, 21543180696, 21435683015, 21327727323, 21219311152, 21110432024, 21001087419, 20891279892, 20781006893,
  20670260669, 20559038564, 20447343166, 20335171786, 20222532345, 20109411460, 19995790145, 19881676338, 19767067156, 19652053291,
  19536460440, 19420368887, 19303775616, 19186677572, 19069071656, 18950954727, 18832323600, 18713175046, 18593499886, 18473300705,
  18352574131, 18231316743, 18109525070, 17987195590, 17864318536, 17740896477, 17616925729, 17492402561, 17367323162, 17241677206,
  17115467247, 16988689318, 16861339358, 16733413255, 16604906830, 16475815834, 16346135947, 16215855850, 16084978011, 15953497887,
  15821410854, 15688712207, 15555397159, 15421548611, 15287234936, 15152274789, 15016677778, 14880423617, 14743506800, 14605937108,
  14467693447, 14328770017, 14189255928, 14049049981, 13908145988, 13766537666, 13624218570, 13481182137, 13337421682, 13192947494,
  13047735403, 12901778278, 12755068795, 12607617500, 12459398704, 12310404607, 12160645908, 12010095658, 11858803041, 11706721187,
  11553821829, 11400095950, 11245534261, 11090127254, 10933886026, 10776779653, 10618797840, 10459930032, 10300165334, 10139515043,
  9977945130, 9815443722, 9651998613, 9487631528, 9322313298, 9155978522, 8988667728, 8820354423, 8651001470, 8480634706,
  8309193947, 8136714591, 7963122218, 7788438001, 7612633119, 7435686718, 7257582857, 7078297228, 6897804318, 6716085191,
  6533116172, 6348872719, 6163331060, 5976458835, 5788251955, 5598655032, 5407636177, 5215161764, 5021195989, 4825700578,
  4628635667, 4429957608, 4229620873, 4027576011, 3823781449, 3618165183, 3410665257, 3201214463, 2989739075, 2776158167,
  2560383038, 2342314801, 2121847505, 1898849579, 1673179460, 1444674278, 1213143425, 978362947, 740059036, 497896331,
  251447204, 0]

private def c171_out : List Nat :=
[0, 192957422, 385316438, 577077016, 768239124, 958802732, 1148767810, 1338134329, 1526902261, 1715071579,
  1902642255, 2089614264, 2275987581, 2461762182, 2646938044, 2831515144, 3015493460, 3198872971, 3381653658, 3563835502,
  3745418484, 3926402587, 4106787794, 4286574090, 4465761460, 4644349890, 4822339366, 4999729877, 5176521411, 5352713958,
  5528307508, 5703302052, 5877697582, 6051494090, 6224691571, 6397290018, 6569289427, 6740689793, 6911491113, 7081693385,
  7251296606, 7420300776, 7588705894, 7756511960, 7923718975, 8090326941, 8256335859, 8421745733, 8586556567, 8750768364,
  8914381130, 9077394870, 9239809589, 9401625294, 9562841992, 9723459691, 9883478398, 10042898121, 10201718870, 10359940653,
  10517563479, 10674587358, 10831012300, 10986838314, 11142065411, 11296693601, 11450722895, 11604153303, 11756984836, 11909217504,
  12060851318, 12211886288, 12362322425, 12512159738, 12661398237, 12810037932, 12958078832, 13105520946, 13252364282, 13398608849,
  13544254653, 13689301702, 13833750002, 13977599558, 14120850375, 14263502457, 14405555806, 14547010425, 14687866315, 14828123477,
  14967781908, 15106841607, 15245302570, 15383164792, 15520428266, 15657092984, 15793158937, 15928626113, 16063494500, 16197764082,
  16331434843, 16464506763, 16596979822, 16728853996, 16860129260, 16990805585, 17120882940, 17250361293, 17379240607, 17507520842,
  17635201957, 17762283906, 17888766640, 18014650107, 18139934251, 18264619012, 18388704327, 18512190127, 18635076341, 18757362891,
  18879049695, 19000136667, 19120623715, 19240510742, 19359797644, 19478484312, 19596570630, 19714056476, 19830941719, 19947226222,
  20062909840, 20177992418, 20292473793, 20406353810, 20519632323, 20632309197, 20744384310, 20855857548, 20966728804, 21076997981,
  21186664988, 21295729743, 21404192172, 21512052207, 21619309789, 21725964865, 21832017389, 21937467323, 22042314635, 22146559299,
  22250201296, 22353240613, 22455677244, 22557511188, 22658742450, 22759371040, 22859396975, 22958820277, 23057640973, 23155859098,
  23253474689, 23350487789, 23446898445, 23542706710, 23637912640, 23732516296, 23826517743, 23919917049, 24012714287, 24104909534,
  24196502869, 24287494375, 24377884140, 24467672253, 24556858808, 24645443902, 24733427633, 24820810103, 24907591416, 24993771681,
  25079351007, 25164329505, 25248707289, 25332484473, 25415661175, 25498237513, 25580213608, 25661589581, 25742365555, 25822541654,
  25902118003, 25981094728, 26059471956, 26137249813, 26214428428, 26291007928, 26366988442, 26442370097, 26517153022, 26591337345,
  26664923193, 26737910694, 26810299974, 26882091159, 26953284373, 27023879741, 27093877385, 27163277427, 27232079986, 27300285181,
  27367893128, 27434903942, 27501317736, 27567134624, 27632354722, 27696978144, 27761005001, 27824435400, 27887269446, 27949507240,
  28011148878, 28072194454, 28132644061, 28192497786, 28251755712, 28310417918, 28368484478, 28425955461, 28482830931, 28539110946,
  28594795559, 28649884819, 28704378766, 28758277437, 28811580862, 28864289064, 28916402060, 28967919860, 29018842470, 29069169888,
  29118902105, 29168039105, 29216580862, 29264527343, 29311878507, 29358634304, 29404794676, 29450359554, 29495328861, 29539702511,
  29583480407, 29626662442, 29669248498, 29711238448, 29752632154, 29793429465, 29833630219, 29873234243, 29912241349, 29950651338,
  29988463996, 30025679098, 30062296403, 30098315656, 30133736588, 30168558913, 30202782330, 30236406522, 30269431154, 30301855875,
  30333680314, 30364904082, 30395526771, 30425547953, 30454967179, 30483783979, 30511997860, 30539608306, 30566614776, 30593016705,
  30618813501, 30644004543, 30668589183, 30692566742, 30715936511, 30738697746, 30760849669, 30782391466, 30803322282, 30823641223,
  30843347350, 30862439678, 30880917172, 30898778745, 30916023250, 30932649480, 30948656158, 30964041932, 30978805367, 30992944935,
  31006458999, 31019345792, 31031606725, 31043243189, 31054256559, 31064648550, 31074421028, 31083575294, 31092112633, 31100034284,
  31107341496, 31114035498, 31120117501, 31125588699, 31130450240, 31134703282, 31138348963, 31141388403, 31143822704, 31145652924,
  31146880075, 31147505205, 31147529397, 31146953607, 31145778746, 31144005817, 31141635775, 31138669585, 31135108334, 31130952892,
  31126204084, 31120862743, 31114929741, 31108405874, 31101291920, 31093588636, 31085296761, 31076417015, 31066950128, 31056896813,
  31046257731, 31035033525, 31023224849, 31010832337, 30997856666, 30984298432, 30970158114, 30955436236, 30940133303, 30924250346,
  30907787371, 30890744853, 30873123247, 30854922989, 30836144492, 30816788149, 30796854332, 30776343393, 30755255627, 30733591343,
  30711350828, 30688534347, 30665142145, 30641174443, 30616631404, 30591513206, 30565820004, 30539551929, 30512709091, 30485291538,
  30457299332, 30428732512, 30399591094, 30369875068, 30339584401, 30308719035, 30277278887, 30245263809, 30212673667, 30179508301,
  30145767527, 30111451132, 30076558879, 30041091014, 30005048184, 29968429971, 29931236016, 29893465842, 29855118944, 29816194876,
  29776693072, 29736612936, 29695954396, 29654716788, 29612899416, 29570501552, 29527522434, 29483961266, 29439817218, 29395089525,
  29349777284, 29303879558, 29257395370, 29210323812, 29162663830, 29114414332, 29065574293, 29016142538, 28966118186, 28915500088,
  28864286934, 28812477371, 28760069999, 28707063371, 28653456113, 28599246677, 28544433466, 28489014829, 28432989062, 28376354536,
  28319109434, 28261251879, 28202779933, 28143691798, 28083985515, 28023658754, 27962709436, 27901135340, 27838934039, 27776103272,
  27712640439, 27648543163, 27583808646, 27518434229, 27452417100, 27385754343, 27318442964, 27250479846, 27181861739, 27112585304,
  27042647080, 26972043485, 26900770819, 26828825213, 26756202797, 26682899400, 26608910689, 26534232160, 26458859126, 26382786702,
  26306009801, 26228523108, 26150321074, 26071397894, 25991747553, 25911363649, 25830239458, 25748367899, 25665741504, 25582352374,
  25498192137, 25413251893, 25327522174, 25240992798, 25153652814, 25065490383, 24976492621, 24886645409, 24795933110, 24704338217,
  24611840824, 24518416981, 24424607068, 24330409354, 24235822099, 24140905142, 24045685729, 23950069439, 23854054469, 23757634730,
  23660812647, 23563586361, 23465953992, 23367913639, 23269458995, 23170592511, 23071312226, 22971616159, 22871502308, 22770964127,
  22669994987, 22568601930, 22466792083, 22364544835, 22261853327, 22158734106, 22055180281, 21951194391, 21846798126, 21741955709,
  21636659997, 21530913482, 21424723591, 21318078119, 21210974637, 21103410675, 20995383756, 20886891360, 20777936042, 20668515252,
  20558621237, 20448251342, 20337408153, 20226088983, 20114301751, 20002033076, 19889263970, 19776002373, 19662245400, 19548083745,
  19433343104, 19318103760, 19202362698, 19086116863, 18969363156, 18852098436, 18734319519, 18616023174, 18497200224, 18377853252,
  18257978887, 18137573708, 18016634245, 17895156974, 17773132130, 17650562281, 17527443742, 17403772784, 17279545594, 17154751847,
  17029394098, 16903468378, 16776970628, 16649896735, 16522242519, 16394003732, 16265176054, 16135748166, 16005722536, 15875094621,
  15743859797, 15612013359, 15479550520, 15346554182, 15213092716, 15078984779, 14944239977, 14808838026, 14672773419, 14536055937,
  14398664486, 14260593266, 14121931387, 13982577649, 13842525865, 13701769752, 13560302865, 13418118641, 13275210395, 13131588416,
  12987228534, 12842123619, 12696266346, 12549667260, 12402300673, 12254158785, 12105252295, 11955554255, 11805113847, 11653884202,
  11501837053, 11348963384, 11195253905, 11040699107, 10885310088, 10729055924, 10571926320, 10413910721, 10254998233, 10095200152,
  9934482448, 9772833249, 9610240350, 9446725474, 9282259454, 9116776887, 8950318303, 8782857207, 8614356463, 8444841908,
  8274253358, 8102626212, 7929886048, 7756054040, 7581101367, 7405007176, 7227755525, 7049322106, 6869681405, 6688814488,
  6506697679, 6323306435, 6138616985, 5952596970, 5765242300, 5576497587, 5386330941, 5194708738, 5001595172, 4806951971,
  4610739270, 4412913421, 4213428895, 4012236242, 3809293889, 3604529832, 3397882115, 3189283530, 2978660351, 2765931652,
  2551008732, 2333792705, 2114177619, 1892031902, 1667213993, 1439561021, 1208882378, 974954110, 737502408, 496191912,
  250594994, 0]

private def c172_m0 : List Nat :=
[0, 190719681, 380847214, 570382595, 759325820, 947676887, 1135435794, 1322602539, 1509177121, 1695159540,
  1880549796, 2065347891, 2249553826, 2433167604, 2616189229, 2798618704, 2980456034, 3161701224, 3342354280, 3522415209,
  3701884018, 3880760715, 4059045309, 4236737810, 4413838227, 4590346571, 4766262854, 4941587088, 5116319285, 5290459459,
  5464007623, 5636963793, 5809327983, 5981100210, 6152280489, 6322868838, 6492865274, 6662269815, 6831082479, 6999303286,
  7166932255, 7333969407, 7500414762, 7666268341, 7831530165, 7996200256, 8160278637, 8323765331, 8486660361, 8648963750,
  8810675522, 8971795701, 9132324311, 9292261377, 9451606924, 9610360977, 9768523561, 9926094701, 10083074423, 10239462751,
  10395259712, 10550465330, 10705079631, 10859102639, 11012534380, 11165374879, 11317624160, 11469282248, 11620349166, 11770824938,
  11920709588, 12070003138, 12218705611, 12366817029, 12514337413, 12661266784, 12807605161, 12953352564, 13098509011, 13243074520,
  13387049107, 13530432788, 13673225577, 13815427489, 13957038535, 14098058727, 14238488075, 14378326587, 14517574270, 14656231130,
  14794297171, 14931772395, 15068656803, 15204950394, 15340653164, 15475765109, 15610286221, 15744216492, 15877555909, 16010304459,
  16142462125, 16274028888, 16405004727, 16535389617, 16665183531, 16794386438, 16922998305, 17051019094, 17178448766, 17305287277,
  17431534579, 17557190620, 17682255345, 17806728694, 17930610603, 18053901002, 18176599818, 18298706973, 18420222382, 18541145955,
  18661477597, 18781217207, 18900364676, 19018919889, 19136882724, 19254253052, 19371030734, 19487215624, 19602807566, 19717806413,
  19832212027, 19946024277, 20059243042, 20171868211, 20283899684, 20395337369, 20506181181, 20616431043, 20726086885, 20835148644,
  20943616265, 21051489700, 21158768906, 21265453848, 21371544498, 21477040833, 21581942837, 21686250499, 21789963815, 21893082787,
  21995607421, 22097537730, 22198873731, 22299615447, 22399762906, 22499316141, 22598275191, 22696640099, 22794410913, 22891587685,
  22988170472, 23084159334, 23179554335, 23274355544, 23368563032, 23462176875, 23555197152, 23647623945, 23739457339, 23830697423,
  23921344288, 24011398028, 24100858741, 24189726527, 24278001488, 24365683728, 24452773353, 24539270475, 24625175205, 24710487655,
  24795207939, 24879336173, 24962872475, 25045816963, 25128169757, 25209930979, 25291100750, 25371679193, 25451666432, 25531062591,
  25609867794, 25688082166, 25765705833, 25842738919, 25919181550, 25995033850, 26070295944, 26144967956, 26219050009, 26292542226,
  26365444729, 26437757639, 26509481075, 26580615156, 26651160000, 26721115722, 26790482435, 26859260252, 26927449284, 26995049638,
  27062061420, 27128484737, 27194319698, 27259566410, 27324224976, 27388295496, 27451778066, 27514672779, 27576979724, 27638698986,
  27699830649, 27760374791, 27820331488, 27879700808, 27938482817, 27996677574, 28054285134, 28111305546, 28167738854, 28223585095,
  28278844301, 28333516499, 28387601708, 28441099942, 28494011208, 28546335506, 28598072830, 28649223169, 28699786503, 28749762805,
  28799152039, 28847954161, 28896169120, 28943796855, 28990837296, 29037290365, 29083155973, 29128434022, 29173124406, 29217227006,
  29260741693, 29303668330, 29346006767, 29387756842, 29428918383, 29469491204, 29509475107, 29548869882, 29587675305, 29625891139,
  29663517133, 29700553021, 29736998522, 29772853340, 29808117164, 29842789666, 29876870500, 29910359304, 29943255698, 29975559282,
  30007269638, 30038386327, 30068908891, 30098836850, 30128169702, 30156906921, 30185047957, 30212592235, 30239539154, 30265888085,
  30291638371, 30316789325, 30341340229, 30365290332, 30388638848, 30411384956, 30433527794, 30455066461, 30476000013, 30496327458,
  30516047757, 30535159817, 30553662487, 30571554556, 30588834744, 30605501698, 30621553981, 30636990063, 30651808309, 30666006953,
  30679587364, 30692550891, 30704898866, 30716632603, 30727753756, 30738264128, 30748164963, 30757457487, 30766142883, 30774222342,
  30781697037, 30788568123, 30794836737, 30800503973, 30805570934, 30810038703, 30813908347, 30817180914, 30819857408, 30821938790,
  30823426055, 30824320234, 30824622232, 30824332909, 30823453216, 30821984059, 30819926353, 30817281133, 30814049222, 30810231395,
  30805828438, 30800841175, 30795270354, 30789116706, 30782380941, 30775063753, 30767165815, 30758687813, 30749630412, 30739994230,
  30729779866, 30718987929, 30707619010, 30695673742, 30683152676, 30670056251, 30656384949, 30642139232, 30627320087, 30611927482,
  30595961851, 30579423608, 30562313149, 30544630847, 30526377056, 30507552109, 30488156318, 30468189941, 30447653248, 30426546489,
  30404869892, 30382623663, 30359807988, 30336422994, 30312468822, 30287945592, 30262853400, 30237192320, 30210962366, 30184163566,
  30156795925, 30128859425, 30100354023, 30071279653, 30041636224, 30011423621, 29980641663, 29949290185, 29917368997, 29884877883,
  29851816600, 29818184879, 29783982936, 29749211381, 29713869767, 29677957706, 29641474694, 29604420198, 29566793744, 29528594739,
  29489822560, 29450477106, 29410557687, 29370063581, 29328994035, 29287348262, 29245125442, 29202324720, 29158945306, 29114986275,
  29070446665, 29025325477, 28979621780, 28933334498, 28886462516, 28839004789, 28790960120, 28742327605, 28693106074, 28643294198,
  28592890604, 28541893872, 28490302537, 28438115206, 28385330313, 28331946243, 28277961329, 28223373849, 28168182158, 28112384422,
  28055978749, 27998963187, 27941335922, 27883094979, 27824238017, 27764762943, 27704667521, 27643949314, 27582606049, 27520635115,
  27458034124, 27394800267, 27330930876, 27266423130, 27201274104, 27135480797, 27069040084, 27001948710, 26934203329, 26865800476,
  26796736565, 26727007891, 26656610583, 26585540768, 26513794275, 26441366772, 26368253755, 26294450538, 26219952242, 26144753782,
  26068849851, 25992234906, 25914903151, 25836848580, 25758064804, 25678545112, 25598282440, 25517269336, 25435497922, 25352959850,
  25269646245, 25185547668, 25100653970, 25014954237, 24928436673, 24841088442, 24752895480, 24663842213, 24573911208, 24483082647,
  24391332690, 24299198368, 24206677977, 24113769785, 24020472052, 23926844617, 23832914725, 23738587956, 23643862507, 23548732289,
  23453199728, 23357262963, 23260920115, 23164169283, 23067004160, 22969427197, 22871436434, 22773029888, 22674205558, 22574956899,
  22475277280, 22375173745, 22274653420, 22173695693, 22072293706, 21970464007, 21868199703, 21765503334, 21662396590, 21558843695,
  21454837505, 21350380511, 21245480142, 21140124192, 21034310231, 20928035790, 20821298392, 20714095518, 20606429721, 20498298453,
  20389693960, 20280613586, 20171059919, 20061030270, 19950532560, 19839553406, 19728073821, 19616101745, 19503634294, 19390762160,
  19277311040, 19163361217, 19048909677, 18933953363, 18818489178, 18702513980, 18586024584, 18469017760, 18351484331, 18233426880,
  18114842036, 17995726378, 17876076436, 17755888686, 17635153363, 17513873035, 17392044017, 17269662580, 17146724912, 17023220686,
  16899152458, 16774516259, 16649308030, 16523523658, 16397158963, 16270209698, 16142671541, 16014533174, 15885797065, 15756458671,
  15626513368, 15495956451, 15364783134, 15233076317, 15100904373, 14968085957, 14834630676, 14700518246, 14565743160, 14430315199,
  14294213269, 14157431570, 14020059212, 13881994996, 13743232734, 13603766142, 13463588777, 13322694074, 13181075349, 13038742891,
  12895672530, 12751857136, 12607289384, 12461979820, 12315902754, 12169050387, 12021433418, 11873024899, 11723874012, 11573933888,
  11423176260, 11271592112, 11119172154, 10965906878, 10811807381, 10656842738, 10501002655, 10344276577, 10186653610, 10028145050,
  9868716867, 9708357189, 9547053811, 9384828457, 9221651958, 9057458913, 8892289850, 8726118275, 8558907053, 8390682019,
  8221382990, 8051045365, 7879594722, 7707052235, 7533389083, 7358584413, 7182622283, 7005478385, 6827127206, 6647549810,
  6466722522, 6284620799, 6101220871, 5916490377, 5730425228, 5542970036, 5354092911, 5163760229, 4971936184, 4778582504,
  4583659324, 4387122996, 4188927992, 3989024860, 3787372028, 3583897493, 3378539297, 3171230233, 2961896575, 2750457397,
  2536823998, 2320897492, 2102571927, 1881715731, 1658187343, 1431823892, 1202434770, 969796023, 733633843, 493612869,
  249305473, 0]

private def c172_out : List Nat :=
[0, 190709089, 380826060, 570350910, 759283635, 947624233, 1135372702, 1322529040, 1509093247, 1695065323,
  1880445268, 2065233084, 2249428772, 2433032336, 2616043779, 2798463105, 2980290319, 3161525426, 3342168432, 3522219344,
  3701678170, 3880544918, 4058819597, 4236502216, 4413592786, 4590091318, 4765997823, 4941312313, 5116034801, 5290165301,
  5463703827, 5636650394, 5809005016, 5980767710, 6151938493, 6322517381, 6492504392, 6661899544, 6830702856, 6998914347,
  7166534037, 7333561946, 7499998094, 7665842503, 7831095195, 7995756192, 8159825516, 8323303190, 8486189237, 8648483681,
  8810186546, 8971297856, 9131817635, 9291745908, 9451082700, 9609828037, 9767981943, 9925544444, 10082515565, 10238895332,
  10394683770, 10549880904, 10704486760, 10858501363, 11011924738, 11164756910, 11316997904, 11468647744, 11619706455, 11770174060,
  11920050582, 12069336045, 12218030471, 12366133882, 12513646299, 12660567743, 12806898234, 12952637791, 13097786433, 13242344177,
  13386311041, 13529687039, 13672472187, 13814666498, 13956269985, 14097282659, 14237704530, 14377535607, 14516775896, 14655425404,
  14793484134, 14930952089, 15067829270, 15204115676, 15339811303, 15474916147, 15609430200, 15743353453, 15876685895, 16009427512,
  16141578287, 16273138202, 16404107235, 16534485361, 16664272554, 16793468782, 16922074013, 17050088209, 17177511331, 17304343334,
  17430584171, 17556233790, 17681292136, 17805759149, 17929634765, 18052918914, 18175611524, 18297712515, 18419221803, 18540139299,
  18660464907, 18780198526, 18899340047, 19017889356, 19135846331, 19253210842, 19369982751, 19486161911, 19601748167, 19716741371,
  19831141385, 19944948079, 20058161332, 20170781033, 20282807081, 20394239385, 20505077859, 20615322427, 20724973019, 20834029572,
  20942492031, 21050360347, 21157634478, 21264314389, 21370400051, 21475891442, 21580788546, 21685091352, 21788799856, 21891914059,
  21994433968, 22096359596, 22197690960, 22298428083, 22398570993, 22498119722, 22597074310, 22695434800, 22793201240, 22890373681,
  22986952181, 23082936799, 23178327601, 23273124654, 23367328030, 23460937804, 23553954055, 23646376866, 23738206322, 23829442511,
  23920085524, 24010135456, 24099592404, 24188456468, 24276727750, 24364406355, 24451492388, 24537985962, 24623887186, 24709196173,
  24793913038, 24878037896, 24961570864, 25044512062, 25126861609, 25208619626, 25289786235, 25370361559, 25450345722, 25529738847,
  25608541059, 25686752483, 25764373244, 25841403467, 25917843277, 25993692799, 26068952157, 26143621475, 26217700876, 26291190483,
  26364090418, 26436400802, 26508121754, 26579253394, 26649795838, 26719749201, 26789113598, 26857889141, 26926075939, 26993674101,
  27060683733, 27127104941, 27192937835, 27258182521, 27322839102, 27386907678, 27450388345, 27513281196, 27575586320, 27637303802,
  27698433725, 27758976168, 27818931206, 27878298909, 27937079341, 27995272562, 28052878626, 28109897582, 28166329474, 28222174339,
  28277432210, 28332103112, 28386187065, 28439684083, 28492594172, 28544917333, 28596653560, 28647802841, 28698365157, 28748340480,
  28797728774, 28846529995, 28894744092, 28942371004, 28989410661, 29035862985, 29081727886, 29127005268, 29171695023, 29215797032,
  29259311167, 29302237290, 29344575251, 29386324889, 29427486030, 29468058490, 29508042070, 29547436560, 29586241735, 29624457359,
  29662083180, 29699118933, 29735564336, 29771419094, 29806682895, 29841355410, 29875436295, 29908925187, 29941821705, 29974125450,
  30005836004, 30036952928, 30067475764, 30097404031, 30126737227, 30155474826, 30183616278, 30211161008, 30238108415, 30264457870,
  30290208716, 30315360265, 30339911800, 30363862569, 30387211787, 30409958632, 30432102243, 30453641718, 30474576113, 30494904436,
  30514625648, 30533738655, 30552242307, 30570135393, 30587416632, 30604084671, 30620138073, 30635575309, 30650394743, 30664594609,
  30678176275, 30691141091, 30703490388, 30715225481, 30726348023, 30736859817, 30746762107, 30756056118, 30764743034, 30772824045,
  30780300323, 30787173024, 30793443284, 30799112198, 30804180867, 30808650376, 30812521790, 30815796158, 30818474484, 30820557728,
  30822046885, 30822942986, 30823246935, 30822959593, 30822081911, 30820614794, 30818559157, 30815916035, 30812686251, 30808870580,
  30804469807, 30799484756, 30793916175, 30787764794, 30781031325, 30773716460, 30765820873, 30757345248, 30748290252, 30738656502,
  30728444596, 30717655144, 30706288736, 30694346006, 30681827505, 30668733671, 30655064985, 30640821910, 30626005432, 30610615519,
  30594652606, 30578117106, 30561009414, 30543329905, 30525078931, 30506256826, 30486863901, 30466900414, 30446366636, 30425262815,
  30403589180, 30381345938, 30358533273, 30335151312, 30311200197, 30286680046, 30261590957, 30235933003, 30209706197, 30182910568,
  30155546120, 30127612835, 30099110671, 30070039561, 30040399414, 30010190114, 29979411482, 29948063351, 29916145532, 29883657808,
  29850599936, 29816971648, 29782773158, 29748005077, 29712666958, 29676758412, 29640278936, 29603227996, 29565605118, 29527409710,
  29488641148, 29449299330, 29409383567, 29368893137, 29327827286, 29286185228, 29243966142, 29201169173, 29157793531, 29113838291,
  29069302491, 29024185132, 28978485282, 28932201866, 28885333769, 28837879945, 28789839197, 28741210621, 28691993047, 28642185146,
  28591785545, 28540792824, 28489205517, 28437022231, 28384241401, 28330861412, 28276880596, 28222297231, 28167109672, 28111316085,
  28054914578, 27997903198, 27940280131, 27882043404, 27823190674, 27763719848, 27703628691, 27642914765, 27581575796, 27519609175,
  27457012512, 27393782999, 27329917967, 27265414596, 27200269961, 27134481060, 27068044769, 27000957832, 26933216903, 26864818517,
  26795759087, 26726034909, 26655642112, 26584576823, 26512834871, 26440411923, 26367303475, 26293504842, 26219011144, 26143817297,
  26067917992, 25991307688, 25913980587, 25835930684, 25757151590, 25677636594, 25597378631, 25516370250, 25434603572, 25352070250,
  25268761408, 25184667607, 25099778698, 25014083768, 24927571020, 24840227617, 24752039496, 24662991083, 24573064944, 24482241262,
  24390496197, 24298366767, 24205851267, 24112947966, 24019655124, 23926032580, 23832107580, 23737785703, 23643065146, 23547939820,
  23452412150, 23356480277, 23260142321, 23163396381, 23066236150, 22968664079, 22870678207, 22772276553, 22673457115, 22574213347,
  22474538620, 22374439976, 22273924542, 22172971707, 22071574612, 21969749804, 21867490392, 21764798915, 21661697063, 21558149059,
  21454147760, 21349695658, 21244800180, 21139449121, 21033640052, 20927370503, 20820637997, 20713440014, 20605779109, 20497652733,
  20389053132, 20279977650, 20170428874, 20060404117, 19949911298, 19838937036, 19727462343, 19615495159, 19503032599, 19390165357,
  19276719129, 19162774198, 19048327550, 18933376128, 18817916834, 18701946527, 18585462023, 18468460091, 18350931554, 18232878995,
  18114299043, 17995188277, 17875543227, 17755360369, 17634629938, 17513354502, 17391530376, 17269153831, 17146221054, 17022721720,
  16898658384, 16774027077, 16648823740, 16523044260, 16396684457, 16269740083, 16142206818, 16014073343, 15885342126, 15756008624,
  15626068213, 15495516188, 15364347762, 15232645837, 15100478784, 14967665260, 14834214871, 14700107333, 14565337139, 14429914070,
  14293817032, 14157040225, 14019672759, 13881613434, 13742856063, 13603394363, 13463221889, 13322332078, 13180718245, 13038390679,
  12895325210, 12751514708, 12606951848, 12461647175, 12315575001, 12168727526, 12021115449, 11872711822, 11723565827, 11573630595,
  11422877859, 11271298603, 11118883537, 10965623152, 10811528546, 10656568795, 10500733604, 10344012418, 10186394343, 10027890675,
  9868467384, 9708112598, 9546814112, 9384593649, 9221422042, 9057233889, 8892069718, 8725903035, 8558696704, 8390476562,
  8221182425, 8050849692, 7879403941, 7706866346, 7533208086, 7358408308, 7182451070, 7005312064, 6826965776, 6647393272,
  6466570876, 6284474045, 6101079008, 5916353406, 5730293149, 5542842849, 5353970616, 5163642826, 4971823673, 4778474885,
  4583556597, 4387025161, 4188835048, 3988936808, 3787288868, 3583819224, 3378465920, 3171161748, 2961832982, 2750398696,
  2536770189, 2320848575, 2102527902, 1881676598, 1658153102, 1431794543, 1202410313, 969776458, 733619169, 493603086,
  249300581, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 641 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 511 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 105086496 105901120 1000000 tailC_130_1024 511 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 362795376286 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    362795376286 * 814624 ^ 120 ≤ 8 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 8 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 641, (runPrimalTours 641 130 1024 120 (gsInitList180 641)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 641) (b := 130) (epsP := 1024) (s_sub_b := 511) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 105086496) (bp := 105901120) (p := 814624) (q := 1000000)
    (D := 1000000000) (A := 362795376286) (B := 8) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 641 170 44000 9 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 471) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 641 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 470) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 641 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 469) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 641 172 44000 3 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 469) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 641 172 44000 17 c171_out = c172_out := by
  have ha0 : runPrimalTours 641 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 641 172 44000 17 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 641 172 44000 t c171_out) (show (17 : Nat) = 14 + 3 from rfl)).trans
      ((runPrimalTours_add 641 172 44000 14 3 c171_out).trans
        ((congrArg (runPrimalTours 641 172 44000 3) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 641 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 641 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 190705532 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 641 W14_D_FIN W14_EPS_172 (runCone 641 w14OuterCone c172_out) = 190705532 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 190705532 D24 (2939671 * 2939671) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 641 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 641 641 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 641 641 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 641, (gsSchedUQ24_180 641 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 641 w14OuterStages = (runPrimalTours 641 172 W14_EPS_172 17 (runPrimalTours 641 171 W14_EPS_172 2 (runPrimalTours 641 170 W14_EPS_172 9 (runPrimalTours 641 130 W14_EPS_PRE 120 (gsInitList180 641))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 641 w14OuterStages = (runPrimalTours 641 172 44000 17 (runPrimalTours 641 171 44000 2 (runPrimalTours 641 170 44000 9 (runPrimalTours 641 130 1024 120 (gsInitList180 641))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 641, (runPrimalTours 641 170 44000 9 (runPrimalTours 641 130 1024 120 (gsInitList180 641))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 9 h_stage0_le r hr
  have h2 : ∀ r ≤ 641, (runPrimalTours 641 171 44000 2 (runPrimalTours 641 170 44000 9 (runPrimalTours 641 130 1024 120 (gsInitList180 641)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 17 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 641 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 641) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 641) (le_refl 641)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 641) (le_refl 641)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 190705532 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 641 W14_D_FIN W14_EPS_172
            (runCone 641 w14OuterCone (gsSchedUQ24_180 641 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 641 W14_D_FIN W14_EPS_172 (runCone 641 w14OuterCone c172_out) := hmono_n
      _ = 190705532 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((190705532 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2939671 * 2939671 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
