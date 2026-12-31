import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 632` Hermite Multiplier (`gamma = 2716632 / 10000 = 271.663200`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 169x1 -> 170x8 -> 171x1 -> 172x18` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `188057918` (`gamma_exact = 271.663101 <= 271.663200`).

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
def W14_GAMMA_NUM : Nat := 2716632
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 169 1 W14_EPS_172
  , .primal 170 8 W14_EPS_172
  , .primal 171 1 W14_EPS_172
  , .primal 172 18 W14_EPS_172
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
[0, 1593835328, 3182618880, 4766350656, 6345030656, 7918658880, 9487235328, 11050760000, 12609232896, 14162654016,
  15711023360, 17254340928, 18792606720, 20325820736, 21853982976, 23377093440, 24895152128, 26408159040, 27916114176, 29419017536,
  30916869120, 32409668928, 33897416960, 35380113216, 36857757696, 38330350400, 39797891328, 41260380480, 42717817856, 44170203456,
  45617537280, 47059819328, 48497049600, 49929228096, 51356354816, 52778429760, 54195452928, 55607424320, 57014343936, 58416211776,
  59813027840, 61204792128, 62591504640, 63973165376, 65349774336, 66721331520, 68087836928, 69449290560, 70805692416, 72157042496,
  73503340800, 74844587328, 76180782080, 77511925056, 78838016256, 80159055680, 81475043328, 82785979200, 84091863296, 85392695616,
  86688476160, 87979204928, 89264881920, 90545507136, 91821080576, 93091602240, 94357072128, 95617490240, 96872856576, 98123171136,
  99368433920, 100608644928, 101843804160, 103073911616, 104298967296, 105518971200, 106733923328, 107943823680, 109148672256, 110348469056,
  111543214080, 112732907328, 113917548800, 115097138496, 116271676416, 117441162560, 118605596928, 119764979520, 120919310336, 122068589376,
  123212816640, 124351992128, 125486115840, 126615187776, 127739207936, 128858176320, 129972092928, 131080957760, 132184770816, 133283532096,
  134377241600, 135465899328, 136549505280, 137628059456, 138701561856, 139770012480, 140833411328, 141891758400, 142945053696, 143993297216,
  145036488960, 146074628928, 147107717120, 148135753536, 149158738176, 150176671040, 151189552128, 152197381440, 153200158976, 154197884736,
  155190558720, 156178180928, 157160751360, 158138270016, 159110736896, 160078152000, 161040515328, 161997826880, 162950086656, 163897294656,
  164839450880, 165776555328, 166708608000, 167635608896, 168557558016, 169474455360, 170386300928, 171293094720, 172194836736, 173091526976,
  173983165440, 174869752128, 175751287040, 176627770176, 177499201536, 178365581120, 179226908928, 180083184960, 180934409216, 181780581696,
  182621702400, 183457771328, 184288788480, 185114753856, 185935667456, 186751529280, 187562339328, 188368097600, 189168804096, 189964458816,
  190755061760, 191540612928, 192321112320, 193096559936, 193866955776, 194632299840, 195392592128, 196147832640, 196898021376, 197643158336,
  198383243520, 199118276928, 199848258560, 200573188416, 201293066496, 202007892800, 202717667328, 203422390080, 204122061056, 204816680256,
  205506247680, 206190763328, 206870227200, 207544639296, 208213999616, 208878308160, 209537564928, 210191769920, 210840923136, 211485024576,
  212124074240, 212758072128, 213387018240, 214010912576, 214629755136, 215243545920, 215852284928, 216455972160, 217054607616, 217648191296,
  218236723200, 218820203328, 219398631680, 219972008256, 220540333056, 221103606080, 221661827328, 222214996800, 222763114496, 223306180416,
  223844194560, 224377156928, 224905067520, 225427926336, 225945733376, 226458488640, 226966192128, 227468843840, 227966443776, 228458991936,
  228946488320, 229428932928, 229906325760, 230378666816, 230845956096, 231308193600, 231765379328, 232217513280, 232664595456, 233106625856,
  233543604480, 233975531328, 234402406400, 234824229696, 235241001216, 235652720960, 236059388928, 236461005120, 236857569536, 237249082176,
  237635543040, 238016952128, 238393309440, 238764614976, 239130868736, 239492070720, 239848220928, 240199319360, 240545366016, 240886360896,
  241222304000, 241553195328, 241879034880, 242199822656, 242515558656, 242826242880, 243131875328, 243432456000, 243727984896, 244018462016,
  244303887360, 244584260928, 244859582720, 245129852736, 245395070976, 245655237440, 245910352128, 246160415040, 246405426176, 246645385536,
  246880293120, 247110148928, 247334952960, 247554705216, 247769405696, 247979054400, 248183651328, 248383196480, 248577689856, 248767131456,
  248951521280, 249130859328, 249305145600, 249474380096, 249638562816, 249797693760, 249951772928, 250100800320, 250244775936, 250383699776,
  250517571840, 250646392128, 250770160640, 250888877376, 251002542336, 251111155520, 251214716928, 251313226560, 251406684416, 251495090496,
  251578444800, 251656747328, 251729998080, 251798197056, 251861344256, 251919439680, 251972483328, 252020475200, 252063415296, 252101303616,
  252134140160, 252161924928, 252184657920, 252202339136, 252214968576, 252222546240, 252225072128, 252222546240, 252214968576, 252202339136,
  252184657920, 252161924928, 252134140160, 252101303616, 252063415296, 252020475200, 251972483328, 251919439680, 251861344256, 251798197056,
  251729998080, 251656747328, 251578444800, 251495090496, 251406684416, 251313226560, 251214716928, 251111155520, 251002542336, 250888877376,
  250770160640, 250646392128, 250517571840, 250383699776, 250244775936, 250100800320, 249951772928, 249797693760, 249638562816, 249474380096,
  249305145600, 249130859328, 248951521280, 248767131456, 248577689856, 248383196480, 248183651328, 247979054400, 247769405696, 247554705216,
  247334952960, 247110148928, 246880293120, 246645385536, 246405426176, 246160415040, 245910352128, 245655237440, 245395070976, 245129852736,
  244859582720, 244584260928, 244303887360, 244018462016, 243727984896, 243432456000, 243131875328, 242826242880, 242515558656, 242199822656,
  241879034880, 241553195328, 241222304000, 240886360896, 240545366016, 240199319360, 239848220928, 239492070720, 239130868736, 238764614976,
  238393309440, 238016952128, 237635543040, 237249082176, 236857569536, 236461005120, 236059388928, 235652720960, 235241001216, 234824229696,
  234402406400, 233975531328, 233543604480, 233106625856, 232664595456, 232217513280, 231765379328, 231308193600, 230845956096, 230378666816,
  229906325760, 229428932928, 228946488320, 228458991936, 227966443776, 227468843840, 226966192128, 226458488640, 225945733376, 225427926336,
  224905067520, 224377156928, 223844194560, 223306180416, 222763114496, 222214996800, 221661827328, 221103606080, 220540333056, 219972008256,
  219398631680, 218820203328, 218236723200, 217648191296, 217054607616, 216455972160, 215852284928, 215243545920, 214629755136, 214010912576,
  213387018240, 212758072128, 212124074240, 211485024576, 210840923136, 210191769920, 209537564928, 208878308160, 208213999616, 207544639296,
  206870227200, 206190763328, 205506247680, 204816680256, 204122061056, 203422390080, 202717667328, 202007892800, 201293066496, 200573188416,
  199848258560, 199118276928, 198383243520, 197643158336, 196898021376, 196147832640, 195392592128, 194632299840, 193866955776, 193096559936,
  192321112320, 191540612928, 190755061760, 189964458816, 189168804096, 188368097600, 187562339328, 186751529280, 185935667456, 185114753856,
  184288788480, 183457771328, 182621702400, 181780581696, 180934409216, 180083184960, 179226908928, 178365581120, 177499201536, 176627770176,
  175751287040, 174869752128, 173983165440, 173091526976, 172194836736, 171293094720, 170386300928, 169474455360, 168557558016, 167635608896,
  166708608000, 165776555328, 164839450880, 163897294656, 162950086656, 161997826880, 161040515328, 160078152000, 159110736896, 158138270016,
  157160751360, 156178180928, 155190558720, 154197884736, 153200158976, 152197381440, 151189552128, 150176671040, 149158738176, 148135753536,
  147107717120, 146074628928, 145036488960, 143993297216, 142945053696, 141891758400, 140833411328, 139770012480, 138701561856, 137628059456,
  136549505280, 135465899328, 134377241600, 133283532096, 132184770816, 131080957760, 129972092928, 128858176320, 127739207936, 126615187776,
  125486115840, 124351992128, 123212816640, 122068589376, 120919310336, 119764979520, 118605596928, 117441162560, 116271676416, 115097138496,
  113917548800, 112732907328, 111543214080, 110348469056, 109148672256, 107943823680, 106733923328, 105518971200, 104298967296, 103073911616,
  101843804160, 100608644928, 99368433920, 98123171136, 96872856576, 95617490240, 94357072128, 93091602240, 91821080576, 90545507136,
  89264881920, 87979204928, 86688476160, 85392695616, 84091863296, 82785979200, 81475043328, 80159055680, 78838016256, 77511925056,
  76180782080, 74844587328, 73503340800, 72157042496, 70805692416, 69449290560, 68087836928, 66721331520, 65349774336, 63973165376,
  62591504640, 61204792128, 59813027840, 58416211776, 57014343936, 55607424320, 54195452928, 52778429760, 51356354816, 49929228096,
  48497049600, 47059819328, 45617537280, 44170203456, 42717817856, 41260380480, 39797891328, 38330350400, 36857757696, 35380113216,
  33897416960, 32409668928, 30916869120, 29419017536, 27916114176, 26408159040, 24895152128, 23377093440, 21853982976, 20325820736,
  18792606720, 17254340928, 15711023360, 14162654016, 12609232896, 11050760000, 9487235328, 7918658880, 6345030656, 4766350656,
  3182618880, 1593835328, 0]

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
[0, 227907208, 455094942, 681563201, 907311983, 1132341287, 1356651110, 1580241451, 1803112307, 2025263677,
  2246695557, 2467407945, 2687400839, 2906674236, 3125228132, 3343062525, 3560177412, 3776572790, 3992248656, 4207205006,
  4421441837, 4634959146, 4847756930, 5059835185, 5271193908, 5481833096, 5691752746, 5900952854, 6109433417, 6317194432,
  6524235896, 6730557806, 6936160160, 7141042954, 7345206186, 7548649853, 7751373952, 7953378482, 8154663440, 8355228825,
  8555074634, 8754200866, 8952607520, 9150294594, 9347262087, 9543509999, 9739038329, 9933847076, 10127936241, 10321305823,
  10513955824, 10705886243, 10897097082, 11087588342, 11277360024, 11466412130, 11654744662, 11842357622, 12029251013, 12215424837,
  12400879098, 12585613799, 12769628944, 12952924537, 13135500582, 13317357083, 13498494045, 13678911473, 13858609373, 14037587750,
  14215846610, 14393385959, 14570205803, 14746306149, 14921687003, 15096348372, 15270290264, 15443512686, 15616015645, 15787799148,
  15958863204, 16129207820, 16298833004, 16467738764, 16635925109, 16803392046, 16970139583, 17136167729, 17301476491, 17466065878,
  17629935897, 17793086556, 17955517863, 18117229825, 18278222449, 18438495742, 18598049711, 18756884361, 18914999699, 19072395730,
  19229072459, 19385029890, 19540268028, 19694786875, 19848586433, 20001666705, 20154027691, 20305669391, 20456591804, 20606794928,
  20756278760, 20905043295, 21053088528, 21200414452, 21347021057, 21492908334, 21638076271, 21782524853, 21926254066, 22069263894,
  22211554319, 22353125322, 22493976883, 22634108983, 22773521601, 22912214715, 23050188303, 23187442343, 23323976813, 23459791690,
  23594886952, 23729262576, 23862918540, 23995854823, 24128071402, 24259568257, 24390345367, 24520402712, 24649740273, 24778358031,
  24906255968, 25033434068, 25159892314, 25285630692, 25410649187, 25534947786, 25658526478, 25781385251, 25903524097, 26024943007,
  26145641973, 26265620991, 26384880056, 26503419164, 26621238314, 26738337506, 26854716741, 26970376021, 27085315351, 27199534736,
  27313034183, 27425813701, 27537873300, 27649212992, 27759832790, 27869732708, 27978912763, 28087372972, 28195113355, 28302133932,
  28408434724, 28514015755, 28618877050, 28723018634, 28826440535, 28929142781, 29031125401, 29132388426, 29232931887, 29332755817,
  29431860250, 29530245220, 29627910762, 29724856912, 29821083708, 29916591186, 30011379385, 30105448344, 30198798101, 30291428696,
  30383340168, 30474532558, 30565005905, 30654760249, 30743795630, 30832112088, 30919709661, 31006588389, 31092748311, 31178189464,
  31262911885, 31346915610, 31430200675, 31512767113, 31594614958, 31675744241, 31756154992, 31835847240, 31914821011, 31993076329,
  32070613217, 32147431695, 32223531781, 32298913490, 32373576834, 32447521822, 32520748460, 32593256751, 32665046694, 32736118284,
  32806471511, 32876106363, 32945022822, 33013220865, 33080700464, 33147461587, 33213504194, 33278828241, 33343433676, 33407320442,
  33470488474, 33532937700, 33594668040, 33655679405, 33715971699, 33775544815, 33834398638, 33892533041, 33949947886, 34006643025,
  34062618297, 34117873527, 34172408526, 34226223090, 34279316999, 34331690015, 34383341917, 34434272503, 34484481589, 34533969006,
  34582734602, 34630778240, 34678099805, 34724699191, 34770576307, 34815731077, 34860163438, 34903873343, 34946860756, 34989125654,
  35030668028, 35071487880, 35111585224, 35150960084, 35189612497, 35227542509, 35264750177, 35301235567, 35336998756, 35372039828,
  35406358877, 35439956005, 35472831322, 35504984946, 35536417001, 35567127619, 35597116938, 35626385103, 35654932264, 35682758578,
  35709864205, 35736249311, 35761914066, 35786858644, 35811083223, 35834587985, 35857373120, 35879438829, 35900785316, 35921412785,
  35941321443, 35960511494, 35978983146, 35996736604, 36013772073, 36030089763, 36045689882, 36060572636, 36074738229, 36088186861,
  36100918730, 36112934030, 36124232953, 36134815686, 36144682413, 36153833311, 36162268554, 36169988309, 36176992739, 36183282001,
  36188856244, 36193715614, 36197860250, 36201290283, 36204005836, 36206007022, 36207293946, 36207866702, 36207725376, 36206870042,
  36205300762, 36203017589, 36200020562, 36196309709, 36191885044, 36186746568, 36180894269, 36174328121, 36167048082, 36159054093,
  36150346081, 36140923954, 36130787603, 36119936901, 36108371702, 36096091840, 36083097130, 36069387364, 36054962313, 36039821725,
  36023965325, 36007392813, 35990103863, 35972098123, 35953375214, 35933934727, 35913776225, 35892899239, 35871303270, 35848987783,
  35825952209, 35802195942, 35777718337, 35752518710, 35726596333, 35699950436, 35672580201, 35644484763, 35615663206, 35586114558,
  35555837790, 35524831814, 35493095476, 35460627553, 35427426749, 35393491690, 35358820917, 35323412878, 35287265923, 35250378290,
  35212748098, 35174373329, 35135251815, 35095381211, 35054758962, 35013387191, 34971268066, 34928403636, 34884795786, 34840446449,
  34795357521, 34749531581, 34702969848, 34655674147, 34607646269, 34558887965, 34509400950, 34459186901, 34408247458, 34356584224,
  34304198719, 34251092471, 34197266970, 34142723668, 34087463980, 34031489283, 33974800868, 33917400035, 33859288047, 33800466129,
  33740935466, 33680697155, 33619752304, 33558101982, 33495747219, 33432689005, 33368928291, 33304465988, 33239302965, 33173440000,
  33106877882, 33039617359, 32971659140, 32903003889, 32833652231, 32763605423, 32692865238, 32621432040, 32549306266, 32476488191,
  32402978048, 32328776142, 32253882614, 32178297559, 32102021757, 32025055204, 31947397848, 31869049589, 31790010279, 31710279720,
  31629857665, 31548743946, 31466938213, 31384440063, 31301249039, 31217364769, 31132786687, 31047514172, 30961546688, 30874883498,
  30787524248, 30699468226, 30610714509, 30521262112, 30431109985, 30340257014, 30248702178, 30156444228, 30063481843, 29969813633,
  29875438135, 29780353983, 29684559561, 29588053173, 29490833043, 29392897577, 29294244967, 29194872918, 29094779462, 28993962445,
  28892419443, 28790148250, 28687146213, 28583410973, 28478939617, 28373729417, 28267777444, 28161080632, 28053635817, 27945439671,
  27836488697, 27726779279, 27616307647, 27505069871, 27393061869, 27280279343, 27166717995, 27052373137, 26937239870, 26821313075,
  26704587398, 26587057232, 26468716708, 26349559666, 26229579644, 26108769851, 25987123229, 25864632222, 25741288855, 25617084701,
  25492010831, 25366057764, 25239215412, 25111473007, 24982819051, 24853241126, 24722725825, 24591258599, 24458823550, 24325403192,
  24190978084, 24055526382, 23919023175, 23781438767, 23643378710, 23504850927, 23365842039, 23226333062, 23086331937, 22945835783,
  22804935296, 22663456175, 22521478707, 22378999879, 22236016639, 22092525892, 21948524499, 21804009278, 21658977004, 21513418501,
  21367336357, 21220727204, 21073587624, 20925914150, 20777703263, 20628945200, 20479642534, 20329791584, 20179388624, 20028429846,
  19876904927, 19724816428, 19572160383, 19418932738, 19265129384, 19110746146, 18955778780, 18800222971, 18644067404, 18487314552,
  18329959877, 18171998760, 18013426501, 17854238319, 17694517120, 17534331282, 17373499467, 17212031287, 17049906463, 16887119495,
  16723680169, 16559567398, 16394775389, 16229393258, 16063319813, 15896548873, 15729074162, 15560889242, 15391987558, 15222362433,
  15052024164, 14880948588, 14709128584, 14536556836, 14363243899, 14189164092, 14014309626, 13838691209, 13662281903, 13485130901,
  13307191344, 13128434976, 12948852792, 12768435514, 12587173646, 12405078298, 12222118559, 12038284147, 11853564522, 11667948803,
  11481448302, 11294029005, 11105679055, 10916386264, 10726172374, 10535008235, 10342828464, 10149673609, 9955517198, 9760322116,
  9564114222, 9366833356, 9168514942, 8969084585, 8768563486, 8566922853, 8364141863, 8160204606, 7955086809, 7748762995,
  7541214267, 7332416990, 7122346664, 6910979565, 6698283382, 6484254079, 6268836325, 6051998291, 5833706419, 5613924975,
  5392615764, 5169739006, 4945251147, 4719106760, 4491256507, 4261658942, 4030242201, 3796944486, 3561698768, 3324431526,
  3085062069, 2843501973, 2599652676, 2353408618, 2104638704, 1853201969, 1598936311, 1341652144, 1081126947, 817089060,
  549206705, 277059415, 0]

private def eVec130 : List Nat :=
[0, 6832767, 13650459, 20452931, 27240044, 34011654, 40767621, 47507806, 54232070, 60940273,
  67632278, 74307948, 80967147, 87609739, 94235588, 100844562, 107436526, 114011348, 120568896, 127109038,
  133631643, 140136583, 146623729, 153092951, 159544122, 165977115, 172391805, 178788066, 185165774, 191524804,
  197865033, 204186340, 210488603, 216771700, 223035513, 229279921, 235504806, 241710050, 247895538, 254061151,
  260206775, 266332296, 272437599, 278522571, 284587100, 290631074, 296654383, 302656917, 308638566, 314599222,
  320538778, 326457126, 332354160, 338229776, 344083869, 349916335, 355727070, 361515974, 367282945, 373027882,
  378750685, 384451255, 390129495, 395785307, 401418595, 407029262, 412617214, 418182356, 423724595, 429243839,
  434739996, 440212975, 445662685, 451089038, 456491944, 461871316, 467227066, 472559110, 477867360, 483151734,
  488412146, 493648514, 498860756, 504048790, 509212535, 514351912, 519466843, 524557247, 529623049, 534664172,
  539680539, 544672075, 549638707, 554580361, 559496964, 564388445, 569254731, 574095754, 578911443, 583701730,
  588466547, 593205826, 597919502, 602607508, 607269781, 611906255, 616516868, 621101557, 625660260, 630192917,
  634699468, 639179853, 643634013, 648061891, 652463430, 656838573, 661187265, 665509452, 669805079, 674074092,
  678316441, 682532072, 686720936, 690882982, 695018162, 699126425, 703207726, 707262017, 711289252, 715289386,
  719262375, 723208174, 727126742, 731018036, 734882015, 738718638, 742527867, 746309663, 750063987, 753790802,
  757490073, 761161764, 764805840, 768422268, 772011014, 775572047, 779105334, 782610847, 786088554, 789538427,
  792960438, 796354560, 799720767, 803059031, 806369330, 809651639, 812905934, 816132193, 819330396, 822500520,
  825642545, 828756454, 831842227, 834899847, 837929297, 840930560, 843903623, 846848469, 849765086, 852653461,
  855513582, 858345437, 861149015, 863924308, 866671305, 869389999, 872080382, 874742448, 877376190, 879981603,
  882558683, 885107426, 887627829, 890119889, 892583606, 895018977, 897426004, 899804686, 902155026, 904477025,
  906770685, 909036011, 911273007, 913481677, 915662027, 917814063, 919937792, 922033222, 924100362, 926139219,
  928149804, 930132127, 932086199, 934012032, 935909638, 937779029, 939620220, 941433225, 943218058, 944974735,
  946703272, 948403686, 950075994, 951720215, 953336366, 954924466, 956484537, 958016597, 959520669, 960996773,
  962444932, 963865168, 965257505, 966621966, 967958576, 969267361, 970548344, 971801554, 973027015, 974224756,
  975394804, 976537187, 977651934, 978739075, 979798639, 980830656, 981835158, 982812175, 983761740, 984683885,
  985578642, 986446045, 987286129, 988098926, 988884472, 989642802, 990373952, 991077960, 991754864, 992404703,
  993027518, 993623350, 994192241, 994734236, 995249377, 995737710, 996199281, 996634137, 997042326, 997423896,
  997778897, 998107378, 998409392, 998684989, 998934223, 999157146, 999353813, 999524279, 999668598, 999786829,
  999879026, 999945248, 999985553, 1000000000, 999988648, 999951558, 999888790, 999800405, 999686466, 999547034,
  999382174, 999191947, 998976419, 998735654, 998469716, 998178673, 997862588, 997521530, 997155565, 996764761,
  996349184, 995908905, 995443990, 994954511, 994440535, 993902133, 993339375, 992752331, 992141074, 991505673,
  990846201, 990162730, 989455331, 988724078, 987969044, 987190301, 986387923, 985561984, 984712558, 983839719,
  982943542, 982024101, 981081472, 980115729, 979126948, 978115205, 977080576, 976023136, 974942961, 973840129,
  972714715, 971566797, 970396451, 969203755, 967988785, 966751618, 965492333, 964211006, 962907716, 961582540,
  960235556, 958866842, 957476477, 956064537, 954631102, 953176250, 951700059, 950202607, 948683974, 947144237,
  945583475, 944001767, 942399192, 940775827, 939131753, 937467047, 935781789, 934076057, 932349929, 930603485,
  928836804, 927049964, 925243043, 923416121, 921569277, 919702588, 917816134, 915909993, 913984243, 912038964,
  910074234, 908090130, 906086732, 904064118, 902022366, 899961554, 897881760, 895783062, 893665539, 891529268,
  889374326, 887200793, 885008744, 882798258, 880569412, 878322348, 876057205, 873774122, 871473238, 869154689,
  866818612, 864465141, 862094410, 859706552, 857301698, 854879979, 852441526, 849986466, 847514927, 845027037,
  842522921, 840002703, 837466508, 834914459, 832346677, 829763284, 827164399, 824550142, 821920631, 819275984,
  816616316, 813941744, 811252381, 808548343, 805829741, 803096688, 800349294, 797587671, 794811927, 792022172,
  789218512, 786401056, 783569908, 780725175, 777866961, 774995370, 772110504, 769212466, 766301356, 763377277,
  760440326, 757490604, 754528208, 751553236, 748565785, 745565951, 742553829, 739529513, 736493098, 733444676,
  730384340, 727312181, 724228291, 721132759, 718025675, 714907129, 711777207, 708635998, 705483589, 702320065,
  699145513, 695960016, 692763660, 689556527, 686338701, 683110264, 679871297, 676621882, 673362099, 670092027,
  666811746, 663521334, 660220870, 656910430, 653590091, 650259930, 646920022, 643570441, 640211264, 636842562,
  633464410, 630076879, 626680043, 623273973, 619858740, 616434415, 613001066, 609558765, 606107579, 602647576,
  599178826, 595701395, 592215349, 588720756, 585217680, 581706188, 578186343, 574658211, 571121854, 567577336,
  564024721, 560464069, 556895444, 553318905, 549734515, 546142334, 542542421, 538934836, 535319638, 531696886,
  528066637, 524428950, 520783881, 517131487, 513471826, 509804952, 506130920, 502449788, 498761607, 495066434,
  491364322, 487655324, 483939492, 480216881, 476494270, 472771659, 469049048, 465326437, 461603826, 457881215,
  454158604, 450435993, 446713382, 442990771, 439268160, 435545549, 431822938, 428100327, 424377716, 420655105,
  416932494, 413209883, 409487272, 405764661, 402042050, 398319439, 394596828, 390874217, 387151606, 383428995,
  379706384, 375983773, 372261162, 368538551, 364815940, 361093329, 357370718, 353648107, 349925496, 346202885,
  342480274, 338757663, 335035052, 331312441, 327589830, 323867219, 320144608, 316421997, 312699386, 308976775,
  305254164, 301531553, 297808942, 294086331, 290363720, 286641109, 282918498, 279195887, 275473276, 271750665,
  268028054, 264305443, 260582832, 256860221, 253137610, 249414999, 245692388, 241969777, 238247166, 234524555,
  230801944, 227079332, 223356720, 219634108, 215911496, 212188884, 208466272, 204743660, 201021048, 197298436,
  193575824, 189853212, 186130600, 182407988, 178685376, 174962764, 171240152, 167517540, 163794928, 160072316,
  156349704, 152627092, 148904480, 145181868, 141459256, 137736644, 134014032, 130291420, 126568808, 122846196,
  119123584, 115400972, 111678360, 107955748, 104233136, 100510524, 96787912, 93065300, 89342688, 85620076,
  81897464, 78174852, 74452240, 70729628, 67007016, 63284404, 59561792, 55839180, 52116568, 48393956,
  44671344, 40948732, 37226120, 33503508, 29780896, 26058284, 22335672, 18613060, 14890448, 11167836,
  7445224, 3722612, 0]

private def u130 : List Nat :=
[0, 227907209, 455094943, 681563202, 907311984, 1132341288, 1356651111, 1580241452, 1803112308, 2025263678,
  2246695558, 2467407946, 2687400840, 2906674237, 3125228133, 3343062526, 3560177413, 3776572791, 3992248657, 4207205007,
  4421441838, 4634959147, 4847756931, 5059835186, 5271193909, 5481833097, 5691752747, 5900952855, 6109433418, 6317194433,
  6524235897, 6730557807, 6936160161, 7141042955, 7345206187, 7548649854, 7751373953, 7953378483, 8154663441, 8355228827,
  8555074636, 8754200868, 8952607522, 9150294596, 9347262089, 9543510001, 9739038331, 9933847078, 10127936243, 10321305825,
  10513955826, 10705886245, 10897097084, 11087588344, 11277360026, 11466412132, 11654744664, 11842357624, 12029251015, 12215424839,
  12400879100, 12585613801, 12769628946, 12952924539, 13135500584, 13317357085, 13498494047, 13678911475, 13858609375, 14037587752,
  14215846612, 14393385961, 14570205805, 14746306151, 14921687005, 15096348374, 15270290266, 15443512688, 15616015647, 15787799150,
  15958863206, 16129207822, 16298833006, 16467738767, 16635925112, 16803392049, 16970139586, 17136167732, 17301476494, 17466065881,
  17629935900, 17793086559, 17955517866, 18117229828, 18278222452, 18438495745, 18598049714, 18756884364, 18914999702, 19072395733,
  19229072462, 19385029893, 19540268031, 19694786878, 19848586436, 20001666708, 20154027694, 20305669394, 20456591807, 20606794931,
  20756278763, 20905043298, 21053088531, 21200414455, 21347021060, 21492908337, 21638076274, 21782524856, 21926254069, 22069263897,
  22211554322, 22353125325, 22493976886, 22634108986, 22773521604, 22912214718, 23050188306, 23187442346, 23323976816, 23459791693,
  23594886955, 23729262579, 23862918543, 23995854826, 24128071405, 24259568260, 24390345370, 24520402715, 24649740277, 24778358035,
  24906255972, 25033434072, 25159892318, 25285630696, 25410649191, 25534947790, 25658526482, 25781385255, 25903524101, 26024943011,
  26145641977, 26265620995, 26384880060, 26503419168, 26621238318, 26738337510, 26854716745, 26970376025, 27085315355, 27199534740,
  27313034187, 27425813705, 27537873304, 27649212996, 27759832794, 27869732712, 27978912767, 28087372976, 28195113359, 28302133936,
  28408434728, 28514015759, 28618877054, 28723018638, 28826440539, 28929142785, 29031125405, 29132388430, 29232931891, 29332755821,
  29431860254, 29530245224, 29627910766, 29724856916, 29821083712, 29916591190, 30011379389, 30105448348, 30198798105, 30291428700,
  30383340172, 30474532562, 30565005909, 30654760253, 30743795634, 30832112092, 30919709665, 31006588393, 31092748315, 31178189468,
  31262911889, 31346915614, 31430200679, 31512767117, 31594614962, 31675744245, 31756154996, 31835847244, 31914821015, 31993076333,
  32070613221, 32147431699, 32223531785, 32298913494, 32373576838, 32447521826, 32520748464, 32593256755, 32665046698, 32736118288,
  32806471515, 32876106367, 32945022826, 33013220869, 33080700468, 33147461591, 33213504198, 33278828245, 33343433680, 33407320446,
  33470488478, 33532937704, 33594668044, 33655679409, 33715971703, 33775544819, 33834398642, 33892533045, 33949947890, 34006643029,
  34062618301, 34117873531, 34172408530, 34226223094, 34279317003, 34331690019, 34383341921, 34434272507, 34484481593, 34533969010,
  34582734606, 34630778244, 34678099809, 34724699195, 34770576311, 34815731081, 34860163442, 34903873347, 34946860760, 34989125658,
  35030668032, 35071487884, 35111585228, 35150960088, 35189612501, 35227542513, 35264750181, 35301235571, 35336998760, 35372039832,
  35406358881, 35439956009, 35472831326, 35504984950, 35536417005, 35567127623, 35597116942, 35626385107, 35654932268, 35682758582,
  35709864209, 35736249315, 35761914070, 35786858648, 35811083227, 35834587989, 35857373124, 35879438833, 35900785320, 35921412789,
  35941321447, 35960511498, 35978983150, 35996736608, 36013772077, 36030089767, 36045689886, 36060572640, 36074738233, 36088186865,
  36100918734, 36112934034, 36124232957, 36134815690, 36144682417, 36153833315, 36162268558, 36169988313, 36176992743, 36183282005,
  36188856248, 36193715618, 36197860254, 36201290287, 36204005840, 36206007026, 36207293950, 36207866706, 36207725380, 36206870046,
  36205300766, 36203017593, 36200020566, 36196309713, 36191885048, 36186746572, 36180894273, 36174328125, 36167048086, 36159054097,
  36150346085, 36140923958, 36130787607, 36119936905, 36108371706, 36096091844, 36083097134, 36069387368, 36054962317, 36039821729,
  36023965329, 36007392817, 35990103867, 35972098127, 35953375218, 35933934731, 35913776229, 35892899243, 35871303274, 35848987787,
  35825952213, 35802195946, 35777718341, 35752518714, 35726596337, 35699950440, 35672580205, 35644484767, 35615663210, 35586114562,
  35555837794, 35524831818, 35493095480, 35460627557, 35427426753, 35393491694, 35358820921, 35323412882, 35287265927, 35250378294,
  35212748102, 35174373333, 35135251819, 35095381215, 35054758966, 35013387195, 34971268070, 34928403640, 34884795790, 34840446453,
  34795357525, 34749531585, 34702969852, 34655674151, 34607646273, 34558887969, 34509400954, 34459186905, 34408247462, 34356584228,
  34304198723, 34251092475, 34197266974, 34142723672, 34087463984, 34031489287, 33974800872, 33917400039, 33859288051, 33800466133,
  33740935470, 33680697159, 33619752308, 33558101986, 33495747223, 33432689009, 33368928295, 33304465992, 33239302969, 33173440004,
  33106877886, 33039617363, 32971659144, 32903003893, 32833652235, 32763605427, 32692865242, 32621432044, 32549306270, 32476488195,
  32402978052, 32328776146, 32253882618, 32178297563, 32102021760, 32025055207, 31947397851, 31869049592, 31790010282, 31710279723,
  31629857668, 31548743949, 31466938216, 31384440066, 31301249042, 31217364772, 31132786690, 31047514175, 30961546691, 30874883501,
  30787524251, 30699468229, 30610714512, 30521262115, 30431109988, 30340257017, 30248702181, 30156444231, 30063481846, 29969813636,
  29875438138, 29780353986, 29684559564, 29588053176, 29490833046, 29392897580, 29294244970, 29194872921, 29094779465, 28993962448,
  28892419446, 28790148253, 28687146216, 28583410976, 28478939620, 28373729420, 28267777447, 28161080635, 28053635820, 27945439674,
  27836488700, 27726779282, 27616307650, 27505069874, 27393061872, 27280279346, 27166717998, 27052373140, 26937239873, 26821313078,
  26704587401, 26587057235, 26468716711, 26349559669, 26229579647, 26108769854, 25987123232, 25864632225, 25741288858, 25617084704,
  25492010834, 25366057767, 25239215415, 25111473010, 24982819054, 24853241129, 24722725828, 24591258602, 24458823552, 24325403194,
  24190978086, 24055526384, 23919023177, 23781438769, 23643378712, 23504850929, 23365842041, 23226333064, 23086331939, 22945835785,
  22804935298, 22663456177, 22521478709, 22378999881, 22236016641, 22092525894, 21948524501, 21804009280, 21658977006, 21513418503,
  21367336359, 21220727206, 21073587626, 20925914152, 20777703265, 20628945202, 20479642536, 20329791586, 20179388626, 20028429848,
  19876904929, 19724816430, 19572160385, 19418932740, 19265129386, 19110746148, 18955778782, 18800222973, 18644067406, 18487314554,
  18329959879, 18171998762, 18013426503, 17854238321, 17694517122, 17534331284, 17373499469, 17212031289, 17049906465, 16887119497,
  16723680171, 16559567400, 16394775391, 16229393260, 16063319815, 15896548875, 15729074164, 15560889244, 15391987560, 15222362435,
  15052024166, 14880948590, 14709128586, 14536556838, 14363243901, 14189164093, 14014309627, 13838691210, 13662281904, 13485130902,
  13307191345, 13128434977, 12948852793, 12768435515, 12587173647, 12405078299, 12222118560, 12038284148, 11853564523, 11667948804,
  11481448303, 11294029006, 11105679056, 10916386265, 10726172375, 10535008236, 10342828465, 10149673610, 9955517199, 9760322117,
  9564114223, 9366833357, 9168514943, 8969084586, 8768563487, 8566922854, 8364141864, 8160204607, 7955086810, 7748762996,
  7541214268, 7332416991, 7122346665, 6910979566, 6698283383, 6484254080, 6268836326, 6051998292, 5833706420, 5613924976,
  5392615765, 5169739007, 4945251148, 4719106761, 4491256508, 4261658943, 4030242202, 3796944487, 3561698769, 3324431527,
  3085062070, 2843501974, 2599652677, 2353408619, 2104638705, 1853201970, 1598936312, 1341652145, 1081126948, 817089061,
  549206706, 277059416, 0]

private def c169_out : List Nat :=
[0, 217794837, 434929946, 651404971, 867219560, 1082373362, 1296866028, 1510697213, 1723866572, 1936373763,
  2148218447, 2359400286, 2569918945, 2779774091, 2988965394, 3197492524, 3405355155, 3612552963, 3819085625, 4024952821,
  4230154234, 4434689547, 4638558447, 4841760622, 5044295762, 5246163561, 5447363712, 5647895912, 5847759860, 6046955256,
  6245481803, 6443339206, 6640527171, 6837045407, 7032893624, 7228071535, 7422578854, 7616415297, 7809580582, 8002074429,
  8193896559, 8385046696, 8575524566, 8765329895, 8954462412, 9142921847, 9330707932, 9517820402, 9704258991, 9890023436,
  10075113476, 10259528850, 10443269300, 10626334569, 10808724402, 10990438544, 11171476742, 11351838744, 11531524300, 11710533160,
  11888865077, 12066519804, 12243497095, 12419796705, 12595418390, 12770361908, 12944627016, 13118213473, 13291121039, 13463349474,
  13634898538, 13805767993, 13975957601, 14145467124, 14314296324, 14482444964, 14649912807, 14816699616, 14982805153, 15148229181,
  15312971464, 15477031766, 15640409851, 15803105483, 15965118428, 16126448453, 16287095325, 16447058811, 16606338681, 16764934705,
  16922846655, 17080074303, 17236617422, 17392475788, 17547649178, 17702137370, 17855940143, 18009057278, 18161488558, 18313233768,
  18464292694, 18614665124, 18764350847, 18913349655, 19061661342, 19209285703, 19356222536, 19502471640, 19648032816, 19792905868,
  19937090601, 20080586823, 20223394343, 20365512973, 20506942527, 20647682820, 20787733671, 20927094900, 21065766330, 21203747785,
  21341039093, 21477640082, 21613550584, 21748770432, 21883299463, 22017137514, 22150284425, 22282740039, 22414504201, 22545576757,
  22675957555, 22805646447, 22934643286, 23062947926, 23190560225, 23317480041, 23443707235, 23569241670, 23694083210, 23818231722,
  23941687074, 24064449135, 24186517777, 24307892873, 24428574298, 24548561928, 24667855640, 24786455314, 24904360829, 25021572068,
  25138088913, 25253911248, 25369038958, 25483471929, 25597210048, 25710253203, 25822601282, 25934254174, 26045211769, 26155473957,
  26265040629, 26373911676, 26482086989, 26589566459, 26696349977, 26802437435, 26907828723, 27012523732, 27116522352, 27219824473,
  27322429984, 27424338772, 27525550725, 27626065728, 27725883666, 27825004423, 27923427880, 28021153917, 28118182413, 28214513243,
  28310146281, 28405081399, 28499318466, 28592857347, 28685697906, 28777840002, 28869283492, 28960028228, 29050074059, 29139420829,
  29228068378, 29316016542, 29403265150, 29489814026, 29575662990, 29660811854, 29745260424, 29829008499, 29912055871, 29994402323,
  30076047631, 30156991561, 30237233869, 30316774300, 30395612590, 30473748460, 30551181620, 30627911792, 30703938714, 30779262136,
  30853881823, 30927797551, 31001009110, 31073516305, 31145318950, 31216416871, 31286809906, 31356497903, 31425480723, 31493758236,
  31561330323, 31628196875, 31694357794, 31759812990, 31824562383, 31888605902, 31951943485, 32014575078, 32076500636, 32137720120,
  32198233501, 32258040756, 32317141869, 32375536832, 32433225642, 32490208304, 32546484827, 32602055227, 32656919526, 32711077750,
  32764529932, 32817276107, 32869316315, 32920650602, 32971279016, 33021201610, 33070418439, 33118929566, 33166735064, 33213835007,
  33260229473, 33305918539, 33350902284, 33395180789, 33438754134, 33481622400, 33523785671, 33565244032, 33605997566, 33646046356,
  33685390483, 33724030026, 33761965062, 33799195668, 33835721917, 33871543879, 33906661622, 33941075211, 33974784708, 34007790169,
  34040091648, 34071689194, 34102582854, 34132772670, 34162258678, 34191040908, 34219119385, 34246494125, 34273165140, 34299132433,
  34324396000, 34348955829, 34372811899, 34395964180, 34418412635, 34440157215, 34461197862, 34481534508, 34501167076, 34520095474,
  34538319601, 34555839342, 34572654570, 34588765145, 34604170911, 34618871701, 34632867330, 34646157600, 34658742294, 34670621180,
  34681794009, 34692260513, 34702020404, 34711073376, 34719419102, 34727057234, 34733987400, 34740209207, 34745722238, 34750526051,
  34754620177, 34758004120, 34760677355, 34762639327, 34763889450, 34764427105, 34764251638, 34763362358, 34761758537, 34759439408,
  34756404159, 34752651934, 34748181830, 34742992891, 34737084110, 34730454420, 34723102693, 34715027734, 34706228276, 34696702973,
  34686450393, 34675469010, 34663757191, 34651313183, 34638135097, 34624220879, 34609572070, 34594190249, 34578076907, 34561233414,
  34543661177, 34525361580, 34506336534, 34486586907, 34466114039, 34444919242, 34423003803, 34400368984, 34377016019, 34352946118,
  34328160463, 34302660176, 34276446387, 34249520199, 34221882689, 34193534907, 34164477876, 34134712555, 34104239913, 34073060890,
  34041176400, 34008587328, 33975294494, 33941298727, 33906600828, 33871201570, 33835101696, 33798301920, 33760802928, 33722605375,
  33683709845, 33644116935, 33603827210, 33562841204, 33521159421, 33478782334, 33435710903, 33391946488, 33347489366, 33302339871,
  33256498214, 33209964573, 33162739183, 33114822151, 33066213552, 33016913985, 32966923448, 32916241903, 32864869274, 32812805448,
  32760050274, 32706603562, 32652465184, 32597634870, 32542112309, 32485897149, 32428989103, 32371387733, 32313092558, 32254103162,
  32194418974, 32134039716, 32072964835, 32011193614, 31948725286, 31885559036, 31821693995, 31757129366, 31691864175, 31625897391,
  31559227927, 31491854639, 31423776456, 31354992113, 31285500281, 31215299568, 31144388717, 31072766309, 31000430543, 30927379872,
  30853612599, 30779126818, 30703920788, 30627992421, 30551339853, 30473960789, 30395853074, 30317014395, 30237442329, 30157134375,
  30076087901, 29994300141, 29911768233, 29828489193, 29744459909, 29659677146, 29574137499, 29487837558, 29400773607, 29312941762,
  29224337964, 29134957967, 29044797324, 28953851378, 28862115243, 28769583793, 28676251640, 28582113183, 28487162428, 28391393052,
  28294798373, 28197371312, 28099104355, 27999989509, 27900018246, 27799181464, 27697469338, 27594871268, 27491375756, 27386970252,
  27281640963, 27175372570, 27068147881, 26959947319, 26850747592, 26741158324, 26631239354, 26521017928, 26410399625, 26299382641,
  26187960889, 26076136793, 25963908494, 25851274111, 25738231745, 25624775088, 25510906591, 25396624293, 25281926213, 25166810348,
  25051270154, 24935299001, 24818903931, 24702092071, 24584842810, 24467149289, 24349028055, 24230472217, 24111484314, 23992086035,
  23872241605, 23751943880, 23631195352, 23510003448, 23388355963, 23266250467, 23143684492, 23020655560, 22897161151, 22773203820,
  22648781017, 22523884989, 22398513080, 22272667878, 22146346694, 22019557449, 21892286760, 21764515641, 21636252030, 21507493044,
  21378329375, 21248586721, 21118345364, 20987602289, 20856354441, 20724598721, 20592331988, 20459551057, 20326252699, 20192427735,
  20058078750, 19923202372, 19787795180, 19651853703, 19515374419, 19378347561, 19240775699, 19102655147, 18963982175, 18824752972,
  18684957212, 18544597449, 18403669716, 18262169952, 18120094045, 17977437816, 17834197016, 17690367325, 17545937424, 17400909781,
  17255279853, 17109043016, 16962194565, 16814729713, 16666731361, 16518267882, 16369157931, 16219411116, 16069007151, 15917940530,
  15766221034, 15613827569, 15460754335, 15307090442, 15152734691, 14997680894, 14841922768, 14685453868, 14528267631, 14370357372,
  14211733380, 14052371485, 13892264556, 13731405269, 13569804170, 13407435570, 13244291669, 13080383166, 12915683112, 12750240691,
  12584009033, 12416959871, 12249084188, 12080372695, 11910815884, 11740424852, 11569168675, 11397037058, 11224019446, 11050104945,
  10875304850, 10699585133, 10522933921, 10345339008, 10166822119, 9987354085, 9806869505, 9625408907, 9442945798, 9259443041,
  9074926473, 8889335910, 8702706751, 8514964574, 8326130553, 8136175867, 7945079662, 7752825997, 7559390564, 7364747850,
  7168878919, 6971760096, 6773366839, 6573675376, 6372653347, 6170296663, 5966549936, 5761381277, 5554757060, 5346641481,
  5136996266, 4925781551, 4712953688, 4498467149, 4282272483, 4064328117, 3844562047, 3622912317, 3399311719, 3173686527,
  2945955815, 2716030882, 2483812841, 2249195741, 2012048011, 1772228088, 1529573102, 1283892445, 1034962163, 782508448,
  526195939, 265597008, 0]

private def c170_out : List Nat :=
[0, 191547161, 382491570, 572833189, 762571981, 951707910, 1140240940, 1328171037, 1515498168, 1702222300,
  1888343402, 2073861443, 2258776394, 2443088226, 2626796912, 2809902425, 2992404740, 3174303832, 3355599677, 3536292253,
  3716381538, 3895867511, 4074750153, 4253029444, 4430705367, 4607777904, 4784247040, 4960112759, 5135375048, 5310033893,
  5484089281, 5657541201, 5830389642, 6002634594, 6174276049, 6345313998, 6515748434, 6685579350, 6854806740, 7023430599,
  7191450923, 7358867709, 7525680953, 7691890654, 7857496810, 8022499421, 8186898486, 8350694006, 8513885982, 8676474416,
  8838459310, 8999840666, 9160618488, 9320792779, 9480363543, 9639330784, 9797694507, 9955454717, 10112611418, 10269164616,
  10425114317, 10580460526, 10735203249, 10889342491, 11042878258, 11195810556, 11348139390, 11499864766, 11650986689, 11801505164,
  11951420196, 12100731789, 12249439947, 12397544674, 12545045973, 12691943847, 12838238297, 12983929325, 13129016931, 13273501115,
  13417381876, 13560659211, 13703333118, 13845403592, 13986870629, 14127734221, 14267994361, 14407651040, 14546704247, 14685153970,
  14823000195, 14960242906, 15096882087, 15232917718, 15368349778, 15503178244, 15637403091, 15771024290, 15904041812, 16036455624,
  16168265691, 16299471974, 16430074433, 16560073024, 16689467700, 16818258410, 16946445101, 17074027715, 17201006191, 17327380463,
  17453150463, 17578316116, 17702877345, 17826834066, 17950186192, 18072933629, 18195076279, 18316614037, 18437546793, 18557874429,
  18677596822, 18796713841, 18915225348, 19033131195, 19150431227, 19267125279, 19383213196, 19498694831, 19613570049, 19727838727,
  19841500751, 19954556016, 20067004424, 20178845886, 20290080321, 20400707656, 20510727825, 20620140770, 20728946441, 20837144794,
  20944735793, 21051719409, 21158095620, 21263864409, 21369025767, 21473579691, 21577526184, 21680865255, 21783596918, 21885721194,
  21987238110, 22088147698, 22188449996, 22288145048, 22387232901, 22485713608, 22583587227, 22680853820, 22777513453, 22873566198,
  22969012128, 23063851323, 23158083865, 23251709841, 23344729341, 23437142458, 23528949289, 23620149935, 23710744499, 23800733088,
  23890115810, 23978892777, 24067064105, 24154629911, 24241590314, 24327945436, 24413695399, 24498840328, 24583380350, 24667315594,
  24750646190, 24833372269, 24915493963, 24997011406, 25077924732, 25158234077, 25237939576, 25317041367, 25395539586, 25473434370,
  25550725856, 25627414182, 25703499485, 25778981901, 25853861567, 25928138618, 26001813190, 26074885416, 26147355431, 26219223366,
  26290489352, 26361153519, 26431215994, 26500676903, 26569536371, 26637794520, 26705451473, 26772507357, 26838962295, 26904816408,
  26970069814, 27034722626, 27098774955, 27162226908, 27225078587, 27287330095, 27348981529, 27410032983, 27470484545, 27530336298,
  27589588321, 27648240687, 27706293465, 27763746717, 27820600501, 27876854867, 27932509862, 27987565524, 28042021886, 28095878975,
  28149136811, 28201795408, 28253854773, 28305314907, 28356175802, 28406437442, 28456099803, 28505162852, 28553626549, 28601490844,
  28648755678, 28695420981, 28741486676, 28786952674, 28831818877, 28876085176, 28919751451, 28962817573, 29005283399, 29047148774,
  29088413532, 29129077494, 29169140468, 29208602249, 29247462617, 29285721339, 29323378168, 29360432840, 29396885077, 29432734584,
  29467981050, 29502624147, 29536663529, 29570098832, 29602929673, 29635155648, 29666776335, 29697791291, 29728200050, 29758002123,
  29787197000, 29815784144, 29843762992, 29871132957, 29897893422, 29924043741, 29949583239, 29974511208, 29998826907, 30022529559,
  30045618352, 30068092432, 30089950905, 30111192833, 30131817230, 30151823061, 30171209236, 30189974607, 30208117963, 30225638025,
  30242533436, 30258802757, 30274444452, 30289456878, 30303838258, 30317590024, 30330713588, 30343210706, 30355083283, 30366332659,
  30376960154, 30386967046, 30396354619, 30405124137, 30413276848, 30420813980, 30427736718, 30434046252, 30439743756, 30444830384,
  30449307272, 30453175510, 30456436144, 30459090254, 30461138957, 30462583240, 30463424046, 30463662409, 30463299316, 30462335763,
  30460772869, 30458611534, 30455852613, 30452496969, 30448545503, 30443999041, 30438858389, 30433124333, 30426797641, 30419879060,
  30412369349, 30404269248, 30395579445, 30386300610, 30376433424, 30365978548, 30354936685, 30343308457, 30331094369, 30318294970,
  30304910789, 30290942885, 30276391287, 30261256494, 30245538986, 30229239221, 30212357637, 30194894650, 30176850655, 30158226027,
  30139021083, 30119236155, 30098871552, 30077927561, 30056404447, 30034302454, 30011621766, 29988362581, 29964525074, 29940109398,
  29915115681, 29889543991, 29863394411, 29836666999, 29809361789, 29781478790, 29753017988, 29723979343, 29694362790, 29664168197,
  29633395449, 29602044404, 29570114894, 29537606723, 29504519670, 29470854001, 29436610385, 29401788418, 29366387756, 29330407937,
  29293848470, 29256708924, 29218988748, 29180687358, 29141804698, 29102340118, 29062292935, 29021662432, 28980447860, 28938648436,
  28896263340, 28853291819, 28809732982, 28765585902, 28720849613, 28675523217, 28629605671, 28583095891, 28535992864, 28488295423,
  28440002698, 28391113548, 28341626672, 28291540725, 28240854314, 28189565999, 28137674413, 28085178016, 28032075215, 27978364366,
  27924043771, 27869111806, 27813566658, 27757406455, 27700629263, 27643233289, 27585216577, 27526576799, 27467311879, 27407419598,
  27346897529, 27285743414, 27223954654, 27161528872, 27098463268, 27034755183, 26970401804, 26905400213, 26839747413, 26773440284,
  26706475573, 26638849936, 26570559907, 26501601899, 26431972204, 26361666946, 26290682248, 26219013930, 26146657650, 26073608892,
  25999862956, 25925414946, 25850259760, 25774392068, 25697806304, 25620496645, 25542457056, 25463681115, 25384162073, 25303892826,
  25222865878, 25141073300, 25058506688, 24975157107, 24891015051, 24806070295, 24720311841, 24633727800, 24546305230, 24458029948,
  24368886244, 24278856527, 24187920795, 24096054977, 24003801359, 23911158200, 23818185338, 23724910020, 23631237825, 23537166950,
  23442691306, 23347813318, 23252531127, 23156842853, 23060746595, 22964236046, 22867313657, 22769977468, 22672225496, 22574055740,
  22475461655, 22376436610, 22276987649, 22177121898, 22076818745, 21976071332, 21874896207, 21773286477, 21671244682, 21568792512,
  21465894191, 21362542575, 21258740155, 21154494360, 21049792984, 20944633597, 20839013730, 20732930906, 20626382606, 20519371383,
  20411894689, 20303944770, 20195518970, 20086619877, 19977244802, 19867401665, 19757077085, 19646252074, 19534934572, 19423121695,
  19310904135, 19198107589, 19084812340, 18971015374, 18856713634, 18741904023, 18626583399, 18510748577, 18394396327, 18277517472,
  18160114595, 18042184325, 17923723241, 17804727873, 17685194697, 17565113948, 17444488194, 17323313750, 17201586887, 17079303793,
  16956454141, 16833040487, 16709058862, 16584505207, 16459375409, 16333665288, 16207370597, 16080487014, 15953003221, 15824921686,
  15696237866, 15566947137, 15437044794, 15306526051, 15175473808, 15043956437, 14911792595, 14778991888, 14645534032, 14511413520,
  14376640133, 14241192777, 14105065652, 13968347868, 13830938226, 13692830538, 13554018520, 13414495729, 13274255600, 13133291449,
  12991613565, 12849197778, 12706036958, 12562123780, 12417468790, 12272046298, 12125848505, 11978886110, 11831132165, 11682635852,
  11533350302, 11383247248, 11232317674, 11080552290, 10927941587, 10774496664, 10620186595, 10465001086, 10308929582, 10151961189,
  9994107203, 9835333594, 9675628490, 9514979686, 9353408906, 9190886981, 9027348510, 8862834021, 8697317020, 8530760372,
  8363189912, 8194545457, 8024862406, 7854066337, 7682178424, 7509169846, 7335019750, 7159712194, 6983222870, 6805526265,
  6626603443, 6446430729, 6264983580, 6082238225, 5898162305, 5712751730, 5525951112, 5337728561, 5148050453, 4956880982,
  4764181876, 4569913270, 4374031516, 4176491086, 3977242528, 3776244270, 3573424309, 3368720687, 3162066197, 2953387113,
  2742602509, 2529623684, 2314351752, 2096680761, 1876479139, 1653605325, 1427896448, 1199161900, 967177727, 731670121,
  492303721, 248650899, 0]

private def c171_out : List Nat :=
[0, 190732494, 380865215, 570398129, 759331204, 947664408, 1135397710, 1322531080, 1509064489, 1694997909,
  1880331312, 2065064672, 2249197964, 2432731163, 2615664246, 2797997190, 2979729974, 3160862577, 3341394978, 3521327159,
  3700659102, 3879390790, 4057522207, 4235053338, 4411984168, 4588314683, 4764044871, 4939174720, 5113704219, 5287633358,
  5460962128, 5633690520, 5805818526, 5977346140, 6148273356, 6318600168, 6488326571, 6657452562, 6825978137, 6993903294,
  7161228032, 7327952349, 7494076245, 7659599720, 7824522776, 7988845413, 8152567634, 8315689441, 8478210837, 8640131826,
  8801452412, 8962172599, 9122292391, 9281811794, 9440730814, 9599049455, 9756767724, 9913885627, 10070403170, 10226320360,
  10381637203, 10536353705, 10690469873, 10843985713, 10996901232, 11149216436, 11300931331, 11452045923, 11602560217, 11752474219,
  11901787933, 12050501364, 12198614516, 12346127392, 12493039995, 12639352327, 12785064390, 12930176184, 13074687709, 13218598965,
  13361909949, 13504620658, 13646731088, 13788241233, 13929151087, 14069460642, 14209169889, 14348278816, 14486787412, 14624695662,
  14762003551, 14898711061, 15034818173, 15170324865, 15305231113, 15439536892, 15573242173, 15706346926, 15838851118, 15970754712,
  16102057671, 16232759952, 16362861512, 16492362302, 16621262271, 16749561365, 16877259526, 17004356692, 17130852796, 17256747769,
  17382041536, 17506734019, 17630825133, 17754314790, 17877202896, 17999489351, 18121174050, 18242256882, 18362737728, 18482616464,
  18601892959, 18720567073, 18838638658, 18956107558, 19072973607, 19189236648, 19304896534, 19419953129, 19534406309, 19648255958,
  19761501969, 19874144242, 19986182687, 20097617220, 20208447765, 20318674255, 20428296630, 20537314836, 20645728828, 20753538566,
  20860744018, 20967345159, 21073341970, 21178734437, 21283522555, 21387706323, 21491285746, 21594260835, 21696631608, 21798398086,
  21899560299, 22000118281, 22100072070, 22199421711, 22298167252, 22396308746, 22493846251, 22590779828, 22687109544, 22782835469,
  22877957677, 22972476245, 23066391256, 23159702794, 23252410948, 23344515809, 23436017473, 23526916038, 23617211605, 23706904278,
  23795994162, 23884481369, 23972366010, 24059648198, 24146328048, 24232405678, 24317881208, 24402754758, 24487026451, 24570696411,
  24653764764, 24736231635, 24818097153, 24899361446, 24980024643, 25060086874, 25139548269, 25218408959, 25296669074, 25374328746,
  25451388106, 25527847284, 25603706411, 25678965617, 25753625031, 25827684782, 25901144997, 25974005804, 26046267328, 26117929694,
  26188993024, 26259457439, 26329323059, 26398590002, 26467258384, 26535328321, 26602799933, 26669673337, 26735948647, 26801625974,
  26866705425, 26931187104, 26995071111, 27058357543, 27121046495, 27183138058, 27244632318, 27305529357, 27365829253, 27425532076,
  27484637894, 27543146769, 27601058756, 27658373907, 27715092266, 27771213872, 27826738758, 27881666950, 27935998468, 27989733325,
  28042871530, 28095413084, 28147357980, 28198706204, 28249457735, 28299612541, 28349170585, 28398131819, 28446496188, 28494263626,
  28541434057, 28588007398, 28633983555, 28679362424, 28724143889, 28768327825, 28811914096, 28854902554, 28897293039, 28939085379,
  28980279389, 29020874872, 29060871617, 29100269400, 29139067982, 29177267110, 29214866515, 29251865915, 29288265009, 29324063482,
  29359261001, 29393857215, 29427851755, 29461244233, 29494034242, 29526221355, 29557805124, 29588785080, 29619160730, 29648931559,
  29678097027, 29706656568, 29734609590, 29761955474, 29788693570, 29814823200, 29840343653, 29865254186, 29889554019, 29913242337,
  29936318285, 29958780967, 29980629443, 30001862725, 30022479777, 30042479509, 30061860772, 30080622355, 30098762978, 30116281286,
  30133175839, 30149445104, 30165087439, 30180101072, 30194487411, 30208247846, 30221384110, 30233898084, 30245791086, 30257064416,
  30267719331, 30277757095, 30287178953, 30295986132, 30304179840, 30311761243, 30318731512, 30325091802, 30330843248, 30335986968,
  30340524034, 30344455474, 30347782350, 30350505760, 30352626676, 30354146023, 30355064817, 30355384029, 30355104639, 30354227747,
  30352754239, 30350684952, 30348020735, 30344762473, 30340910977, 30336467037, 30331431425, 30325804894, 30319588177, 30312782018,
  30305387143, 30297404226, 30288833924, 30279676904, 30269933814, 30259605343, 30248692100, 30237194577, 30225113312, 30212448821,
  30199202148, 30185373312, 30170962801, 30155971083, 30140398605, 30124245792, 30107513051, 30090200765, 30072309298, 30053838958,
  30034790065, 30015162918, 29994957795, 29974174951, 29952814620, 29930876977, 29908362210, 29885270486, 29861601948, 29837356717,
  29812534852, 29787136427, 29761161492, 29734610073, 29707482172, 29679777767, 29651496811, 29622639231, 29593204890, 29563193664,
  29532605406, 29501439940, 29469697066, 29437376555, 29404478665, 29371004053, 29336952311, 29302323090, 29267115924, 29231330317,
  29194965834, 29158021919, 29120497985, 29082393970, 29043709221, 29004443051, 28964594742, 28924163541, 28883148662, 28841549284,
  28799364652, 28756593873, 28713236018, 28669290120, 28624755280, 28579630453, 28533914556, 28487606575, 28440705342, 28393209986,
  28345119366, 28296432182, 28247147089, 28197262696, 28146777565, 28095690330, 28043999452, 27991703342, 27938800359, 27885288806,
  27831167063, 27776433321, 27721085712, 27665122306, 27608541313, 27551340783, 27493518393, 27435072073, 27375999609, 27316298582,
  27255966740, 27195001491, 27133400465, 27071160871, 27008280059, 26944755225, 26880583460, 26815761778, 26750287069, 26684156091,
  26617365512, 26549911880, 26481791619, 26413001036, 26343536269, 26273393457, 26202568435, 26131056878, 26058854289, 25985955987,
  25912357095, 25838052532, 25763036992, 25687304932, 25610850553, 25533667847, 25455750421, 25377091555, 25297684177, 25217520824,
  25136593604, 25054894152, 24972413574, 24889142409, 24805070481, 24720186846, 24634479672, 24547936081, 24460541960, 24372281678,
  24283137735, 24193090231, 24102115222, 24010754143, 23919005263, 23826866842, 23734398719, 23641628140, 23548460684, 23454894548,
  23360923643, 23266550394, 23171772942, 23076589407, 22980997888, 22884992078, 22788574428, 22691742977, 22594495744, 22496830727,
  22398741380, 22300221074, 22201276851, 22101915838, 22002117424, 21901874750, 21801204363, 21700099372, 21598562316, 21496614884,
  21394221301, 21291374423, 21188076742, 21084335685, 20980139047, 20875484398, 20770369270, 20664791185, 20558747623, 20452241139,
  20345269183, 20237824002, 20129902940, 20021508585, 19912638249, 19803299851, 19693480010, 19583159738, 19472346975, 19361038836,
  19249326015, 19137034208, 19024243698, 18910951470, 18797154469, 18682849596, 18568033710, 18452703626, 18336856115, 18220481998,
  18103583860, 17986158329, 17868201984, 17749711355, 17630682918, 17511106907, 17390985892, 17270316187, 17149094063, 17027315707,
  16904970794, 16782061879, 16658584993, 16534536077, 16409911018, 16284705636, 16158915683, 16032536839, 15905557785, 15777980989,
  15649801908, 15521015918, 15391618314, 15261604309, 15131056804, 15000044172, 14868385069, 14736089101, 14603135983, 14469520210,
  14335251562, 14200308944, 14064686557, 13928473512, 13791568608, 13653965658, 13515658379, 13376640326, 13236904936, 13096445524,
  12955272379, 12813361331, 12670705250, 12527296810, 12383146558, 12238228805, 12092535751, 11946078095, 11798828889, 11650837315,
  11502056504, 11352458189, 11202033354, 11050772709, 10898666745, 10745726560, 10591921230, 10437240460, 10281673695, 10125210041,
  9967860794, 9809591924, 9650391559, 9490247493, 9329181451, 9167164265, 9004130532, 8840120781, 8675108519, 8509056609,
  8341990888, 8173851172, 8004672860, 7834381530, 7662998356, 7490494517, 7316849160, 7142046342, 6966061757, 6788869890,
  6610451806, 6430783831, 6249841421, 6067600805, 5884029624, 5699123787, 5512827908, 5325110096, 5135936727, 4945271995,
  4753077628, 4559313760, 4363936744, 4166901052, 3968157233, 3767663714, 3565348491, 3361149608, 3154999857, 2946825512,
  2736545647, 2524071561, 2309304367, 2092138115, 1872441232, 1650072156, 1424868018, 1196638208, 965158774, 730155906,
  491294244, 248146160, 0]

private def c172_m0 : List Nat :=
[0, 188073173, 375554185, 562443037, 748739731, 934444271, 1119556661, 1304076905, 1488005008, 1671340977,
  1854084818, 2036236538, 2217796146, 2398763650, 2579139060, 2758922385, 2938113637, 3116712827, 3294719966, 3472135068,
  3648958146, 3825189213, 4000828285, 4175875376, 4350330502, 4524193680, 4697464926, 4870144258, 5042231694, 5213727253,
  5384630953, 5554942814, 5724662856, 5893791100, 6062327566, 6230272276, 6397625252, 6564386517, 6730556093, 6896134003,
  7061120271, 7225514921, 7389317976, 7552529461, 7715149400, 7877177819, 8038614742, 8199460194, 8359714201, 8519376787,
  8678447978, 8836927800, 8994816277, 9152113435, 9308819299, 9464933894, 9620457245, 9775389376, 9929730312, 10083480077,
  10236638694, 10389206187, 10541182578, 10692567890, 10843362144, 10993565362, 11143177565, 11292198772, 11440629003, 11588468276,
  11735716608, 11882374016, 12028440516, 12173916123, 12318800850, 12463094709, 12606797711, 12749909867, 12892431185, 13034361672,
  13175701333, 13316450173, 13456608194, 13596175396, 13735151778, 13873537338, 14011332070, 14148535967, 14285149019, 14421171215,
  14556602541, 14691442981, 14825692516, 14959351124, 15092418780, 15224895457, 15356781125, 15488075750, 15618779295, 15748891720,
  15878412981, 16007343030, 16135681816, 16263429283, 16390585372, 16517150017, 16643123151, 16768504699, 16893294582, 17017492717,
  17141099013, 17264113375, 17386535702, 17508365885, 17629603810, 17750249354, 17870302388, 17989762773, 18108630363, 18226905002,
  18344586543, 18461674848, 18578169786, 18694071236, 18809379087, 18924093239, 19038213600, 19151740085, 19264672617, 19377011126,
  19488755549, 19599905831, 19710461923, 19820423784, 19929791378, 20038564676, 20146743656, 20254328302, 20361318603, 20467714555,
  20573516159, 20678723422, 20783336357, 20887354981, 20990779317, 21093609393, 21195845241, 21297486901, 21398534416, 21498987834,
  21598847207, 21698112591, 21796784047, 21894861639, 21992345436, 22089235509, 22185531933, 22281234788, 22376344155, 22470860120,
  22564782772, 22658112202, 22750848504, 22842991775, 22934542116, 23025499628, 23115864416, 23205636586, 23294816250, 23383403518,
  23471398503, 23558801319, 23645612082, 23731830909, 23817457919, 23902493232, 23986936969, 24070789252, 24154050204, 24236719948,
  24318798609, 24400286311, 24481183179, 24561489338, 24641204913, 24720330029, 24798864811, 24876809384, 24954163871, 25030928396,
  25107103082, 25182688050, 25257683422, 25332089317, 25405905854, 25479133150, 25551771320, 25623820479, 25695280738, 25766152208,
  25836434997, 25906129211, 25975234957, 26043752344, 26111681478, 26179022463, 26245775398, 26311940380, 26377517502, 26442506853,
  26506908517, 26570722578, 26633949116, 26696588205, 26758639914, 26820104309, 26880981449, 26941271388, 27000974176, 27060089856,
  27118618466, 27176560038, 27233914599, 27290682168, 27346862758, 27402456377, 27457463024, 27511882694, 27565715376, 27618961050,
  27671619688, 27723691255, 27775175707, 27826072992, 27876383050, 27926105811, 27975241196, 28023789117, 28071749477, 28119122168,
  28165907072, 28212104060, 28257712994, 28302733725, 28347166091, 28391009920, 28434265026, 28476931211, 28519008265, 28560495963,
  28601394069, 28641702332, 28681420485, 28720548248, 28759085326, 28797031406, 28834386161, 28871149245, 28907320296, 28942898933,
  28977884757, 29012277350, 29046076274, 29079281069, 29111891256, 29143906333, 29175325774, 29206149029, 29236375523, 29266004654,
  29295035794, 29323468286, 29351301443, 29378534547, 29405166847, 29431197557, 29456625856, 29481450882, 29505671735, 29529287469,
  29552297093, 29574699568, 29596493801, 29617678641, 29638252877, 29658215230, 29677564345, 29696298786, 29714417023, 29731917421,
  29748798215, 29765060772, 29780706442, 29795736557, 29810152431, 29823955719, 29837148223, 29849731187, 29861705837, 29873073357,
  29883834937, 29893991750, 29903544951, 29912495677, 29920845023, 29928594091, 29935743964, 29942295709, 29948250375, 29953608966,
  29958372442, 29962541798, 29966118065, 29969102149, 29971494909, 29973297297, 29974510218, 29975134587, 29975171441, 29974621601,
  29973485843, 29971764952, 29969459752, 29966570992, 29963099402, 29959045693, 29954410558, 29949194671, 29943398718, 29937023364,
  29930069227, 29922536905, 29914427007, 29905740125, 29896476892, 29886637859, 29876223465, 29865234192, 29853670501, 29841533380,
  29828822796, 29815539184, 29801682959, 29787254515, 29772254226, 29756682445, 29740539506, 29723825722, 29706541349, 29688686658,
  29670261899, 29651267300, 29631703068, 29611569387, 29590866385, 29569594203, 29547752961, 29525342755, 29502363659, 29478815687,
  29454698867, 29430013204, 29404758680, 29378935252, 29352542854, 29325581395, 29298050760, 29269950769, 29241281256, 29212042031,
  29182232878, 29151853554, 29120903791, 29089383803, 29057294202, 29024634540, 28991404429, 28957603365, 28923230815, 28888286306,
  28852769245, 28816679008, 28780015494, 28742778013, 28704965844, 28666578233, 28627614393, 28588073504, 28547954711, 28507257225,
  28465980120, 28424122434, 28381683169, 28338661393, 28295056030, 28250865966, 28206090155, 28160727401, 28114776799, 28068237179,
  28021107213, 27973385527, 27925070703, 27876161274, 27826655847, 27776552857, 27725850689, 27674547675, 27622642094, 27570132300,
  27517016460, 27463292681, 27408959012, 27354013637, 27298454584, 27242279510, 27185486322, 27128072786, 27070036463, 27011375080,
  26952086027, 26892166915, 26831614936, 26770427422, 26708601552, 26646134401, 26583022967, 26519264126, 26454854623, 26389791111,
  26324070126, 26257688081, 26190641272, 26122925827, 26054537875, 25985473244, 25915727601, 25845296442, 25774175083, 25702358643,
  25629842038, 25556619961, 25482686869, 25408036965, 25332664244, 25256562317, 25179724473, 25102143647, 25023812389, 24944722819,
  24864866590, 24784234827, 24702818091, 24620606232, 24537588338, 24453752612, 24369086217, 24283575090, 24197203657, 24109954485,
  24021807756, 23932739629, 23843287138, 23753448577, 23663222215, 23572606312, 23481660707, 23390412646, 23298767708, 23206724090,
  23114275703, 23021424972, 22928170038, 22834509021, 22740440020, 22645956728, 22551061596, 22455752663, 22360027948, 22263885449,
  22167318620, 22070320832, 21972899127, 21875060632, 21776784736, 21678064580, 21578916711, 21479334238, 21379319700, 21278894787,
  21178023722, 21076699362, 20974924199, 20872705660, 20770031540, 20666899410, 20563306800, 20459251233, 20354730189, 20249746223,
  20144296785, 20038374123, 19931975580, 19825103743, 19717755925, 19609940045, 19501642722, 19392844968, 19283554723, 19173769102,
  19063578799, 18952809510, 18841541518, 18729771809, 18617497326, 18504714971, 18391421603, 18277614038, 18163289045, 18048437447,
  17933061827, 17817158814, 17700724987, 17583756876, 17466250957, 17348197465, 17229598968, 17110451781, 16990752175, 16870496337,
  16749673942, 16628287545, 16506333177, 16383806779, 16260704238, 16137021374, 16012753939, 15887897613, 15762441077, 15636386799,
  15509730236, 15382466764, 15254591678, 15126100191, 14997075205, 14867585091, 14737448506, 14606675056, 14475244457, 14343151202,
  14210405072, 14076984973, 13942885105, 13808194578, 13672812192, 13536731760, 13399946999, 13262451464, 13124238592, 12985301698,
  12845651071, 12705262541, 12564128978, 12422243057, 12279615323, 12136220088, 11992049552, 11847114414, 11701387726, 11554918670,
  11407660377, 11259584580, 11110682263, 10960944136, 10810360690, 10658943023, 10506660211, 10353501959, 10199457712, 10044516576,
  9888689847, 9731943495, 9574265648, 9415644101, 9256100577, 9095605909, 8934094695, 8771607463, 8608117719, 8443588327,
  8278045124, 8111427926, 7943772132, 7775003320, 7605142664, 7434161343, 7262038504, 7088758205, 6914296138, 6738626789,
  6561731224, 6383585767, 6204165875, 6023447777, 5841399114, 5658015796, 5473242435, 5287047141, 5099396290, 4910254076,
  4719582227, 4527340878, 4333486381, 4137973207, 3940751906, 3741780905, 3540988200, 3338311835, 3133684602, 2927032775,
  2718275428, 2507323860, 2294079185, 2078435451, 1860261086, 1639414529, 1415732909, 1189025618, 959068702, 725588352,
  488249208, 246623642, 0]

private def c172_out : List Nat :=
[0, 188060401, 375528678, 562404833, 748688869, 934380789, 1119480597, 1303988299, 1487903899, 1671227404,
  1853958821, 2036098157, 2217645421, 2398600621, 2578963767, 2758734869, 2937913939, 3116500987, 3294496026, 3471899069,
  3648710130, 3824929222, 4000556361, 4175591561, 4350034839, 4523886211, 4697145694, 4869813306, 5041889065, 5213372990,
  5384265100, 5554565414, 5724273953, 5893390738, 6061915789, 6229849129, 6397190780, 6563940764, 6730099104, 6895665823,
  7060640945, 7225024494, 7388816494, 7552016969, 7714625945, 7876643446, 8038069497, 8198904124, 8359147352, 8518799206,
  8677859712, 8836328895, 8994206781, 9151493395, 9308188762, 9464292907, 9619805856, 9774727633, 9929058262, 10082797768,
  10235946174, 10388503504, 10540469781, 10691845027, 10842629265, 10992822515, 11142424798, 11291436135, 11439856545, 11587686046,
  11734924656, 11881572391, 12027629267, 12173095299, 12317970501, 12462254885, 12605948463, 12749051244, 12891563237, 13033484450,
  13174814888, 13315554555, 13455703453, 13595261583, 13734228944, 13872605533, 14010391345, 14147586373, 14284190608, 14420204038,
  14555626650, 14690458427, 14824699350, 14958349398, 15091408546, 15223876766, 15355754029, 15487040301, 15617735545, 15747839721,
  15877352785, 16006274689, 16134605382, 16262344809, 16389492909, 16516049619, 16642014869, 16767388586, 16892170691, 17016361100,
  17139959723, 17262966465, 17385381224, 17507203893, 17628434356, 17749072491, 17869118169, 17988571252, 18107431593, 18225699036,
  18343373434, 18460454649, 18576942551, 18692837018, 18808137940, 18922845216, 19036958754, 19150478469, 19263404285, 19375736131,
  19487473945, 19598617672, 19709167263, 19819122676, 19928483875, 20037250832, 20145423525, 20253001937, 20359986058, 20466375884,
  20572171416, 20677372660, 20781979630, 20885992342, 20989410820, 21092235091, 21194465189, 21296101152, 21397143024, 21497590852,
  21597444689, 21696704590, 21795370617, 21893442834, 21990921309, 22087806113, 22184097322, 22279795015, 22374899274, 22469410184,
  22563327834, 22656652315, 22749383722, 22841522151, 22933067703, 23024020480, 23114380586, 23204148127, 23293323215, 23381905960,
  23469896475, 23557294873, 23644101271, 23730315786, 23815938537, 23900969644, 23985409227, 24069257409, 24152514313, 24235180061,
  24317254778, 24398738589, 24479631618, 24559933991, 24639645832, 24718767266, 24797298418, 24875239413, 24952590374, 25029351425,
  25105522689, 25181104287, 25256096340, 25330498968, 25404312289, 25477536421, 25550171479, 25622217577, 25693674826, 25764543337,
  25834823218, 25904514575, 25973617515, 26042132147, 26110058577, 26177396908, 26244147241, 26310309671, 26375884291, 26440871191,
  26505270454, 26569082165, 26632306402, 26694943240, 26756992749, 26818454993, 26879330032, 26939617920, 26999318706, 27058432434,
  27116959142, 27174898861, 27232251617, 27289017431, 27345196315, 27400788277, 27455793316, 27510211427, 27564042598, 27617286810,
  27669944035, 27722014237, 27773497372, 27824393389, 27874702226, 27924423815, 27973558076, 28022104921, 28070064252, 28117435961,
  28164219931, 28210416033, 28256024128, 28301044067, 28345475688, 28389318819, 28432573274, 28475238854, 28517315350, 28558802537,
  28599700179, 28640008024, 28679725805, 28718853243, 28757390041, 28795335887, 28832690453, 28869453395, 28905624349, 28941202935,
  28976188754, 29010581387, 29044380395, 29077585320, 29110195682, 29142210978, 29173630683, 29204454247, 29234681094, 29264310623,
  29293342206, 29321775185, 29349608873, 29376842552, 29403475470, 29429506842, 29454935846, 29479761621, 29503983266, 29527599836,
  29550610340, 29573013737, 29594808935, 29615994783, 29636570070, 29656533516, 29675883767, 29694619386, 29712738844, 29730240504,
  29747122602, 29763386505, 29779033563, 29794065108, 29808482453, 29822287252, 29835481308, 29848065864, 29860042147, 29871411339,
  29882174631, 29892333195, 29901888186, 29910840742, 29919191956, 29926942930, 29934094748, 29940648476, 29946605163, 29951965812,
  29956731384, 29960902873, 29964481310, 29967467601, 29969862605, 29971667273, 29972882510, 29973509231, 29973548472, 29973001055,
  29971867755, 29970149357, 29967846686, 29964960489, 29961491497, 29957440420, 29952807951, 29947594764, 29941801544, 29935428957,
  29928477620, 29920948131, 29912841100, 29904157117, 29894896815, 29885060746, 29874649348, 29863663103, 29852102472, 29839968442,
  29827260981, 29813980523, 29800127483, 29785702255, 29770705212, 29755136709, 29738997078, 29722286631, 29705005626, 29687154333,
  29668733001, 29649741858, 29630181111, 29610050945, 29589351487, 29568082878, 29546245237, 29523838661, 29500863223, 29477318937,
  29453205831, 29428523910, 29403273155, 29377453524, 29351064950, 29324107343, 29296580587, 29268484501, 29239818920, 29210583654,
  29180778486, 29150403173, 29119457447, 29087941522, 29055856009, 29023200462, 28989974491, 28956177593, 28921809234, 28886868940,
  28851356119, 28815270147, 28778610922, 28741377755, 28703569924, 28665186675, 28626227221, 28586690742, 28546576383, 28505883355,
  28464610731, 28422757550, 28380322813, 28337305588, 28293704799, 28249519332, 28204748140, 28159390027, 28113444090, 28066909157,
  28019783899, 27972066944, 27923756872, 27874852217, 27825351586, 27775253413, 27724556083, 27673257929, 27621357229, 27568852337,
  27515741420, 27462022585, 27407693880, 27352753490, 27297199442, 27241029394, 27184241252, 27126832781, 27068801544, 27010145267,
  26950861340, 26890947373, 26830400559, 26769218229, 26707397562, 26644935633, 26581829440, 26518075859, 26453671634, 26388613420,
  26322897751, 26256521041, 26189479585, 26121769512, 26053386949, 25984327725, 25914587507, 25844161791, 25773045893, 25701234932,
  25628723823, 25555507259, 25481579698, 25406935342, 25331568186, 25255471842, 25178639597, 25101064387, 25022738761, 24943654841,
  24863804278, 24783178197, 24701767160, 24619561016, 24536548853, 24452718874, 24368058242, 24282552894, 24196187256, 24108943894,
  24020802991, 23931740706, 23842294056, 23752461337, 23662240817, 23571630756, 23480690993, 23389448774, 23297809678, 23205771901,
  23113329356, 23020484467, 22927235375, 22833580199, 22739517040, 22645039590, 22550150300, 22454847209, 22359128336, 22262991678,
  22166430691, 22069438745, 21972022882, 21874190229, 21775920175, 21677205861, 21578063834, 21478487203, 21378478507, 21278059435,
  21177194212, 21075875694, 20974106373, 20871893676, 20769225398, 20666099109, 20562512341, 20458462616, 20353947414, 20248969290,
  20143525694, 20037608873, 19931216171, 19824350176, 19717008199, 19609198161, 19500906679, 19392114767, 19282830363, 19173050584,
  19062866122, 18952102674, 18840840524, 18729076656, 18616808015, 18504031502, 18390743976, 18276942252, 18162623101, 18047777344,
  17932407566, 17816510395, 17700082410, 17583120140, 17465620063, 17347572412, 17228979757, 17109838412, 16990144647, 16869894651,
  16749078098, 16627697542, 16505749016, 16383228459, 16260131759, 16136454737, 16012193144, 15887342660, 15761891966, 15635843530,
  15509192809, 15381935179, 15254065935, 15125580290, 14996561145, 14867076873, 14736946129, 14606178521, 14474753763, 14342666349,
  14209926060, 14076511802, 13942417775, 13807733089, 13672356545, 13536281955, 13399503036, 13262013343, 13123806313, 12984875261,
  12845230476, 12704847788, 12563720066, 12421839986, 12279218094, 12135828701, 11991664007, 11846734711, 11701013864, 11554550650,
  11407298199, 11259228244, 11110331768, 10960599482, 10810021878, 10658610053, 10506333083, 10353180673, 10199142268, 10044206974,
  9888386086, 9731645576, 9573973571, 9415357865, 9255820183, 9095331356, 8933825983, 8771344592, 8607860690, 8443337140,
  8277799779, 8111188423, 7943538471, 7774775501, 7604920687, 7433945208, 7261828210, 7088553752, 6914097526, 6738434019,
  6561544295, 6383404679, 6203990629, 6023278373, 5841235551, 5657858074, 5473090554, 5286901102, 5099256092, 4910119720,
  4719453712, 4527218204, 4333369548, 4137862216, 3940646757, 3741681598, 3540894735, 3338224212, 3133602821, 2926956836,
  2718205331, 2507259605, 2294020771, 2078382878, 1860214355, 1639373639, 1415697860, 1188996410, 959045335, 725570827,
  488237525, 246617801, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 632 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 502 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 104460201 105269970 1000000 tailC_130_1024 502 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 353723652371 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    353723652371 * 809769 ^ 120 ≤ 4 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 4 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 632, (runPrimalTours 632 130 1024 120 (gsInitList180 632)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 632) (b := 130) (epsP := 1024) (s_sub_b := 502) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 104460201) (bp := 105269970) (p := 809769) (q := 1000000)
    (D := 1000000000) (A := 353723652371) (B := 4) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 632 169 44000 1 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 463) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 632 170 44000 8 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 462) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 632 171 44000 1 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 461) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 632 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 460) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 632 172 44000 4 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 460) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 632 172 44000 18 c171_out = c172_out := by
  have ha0 : runPrimalTours 632 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 632 172 44000 18 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 632 172 44000 t c171_out) (show (18 : Nat) = 14 + 4 from rfl)).trans
      ((runPrimalTours_add 632 172 44000 14 4 c171_out).trans
        ((congrArg (runPrimalTours 632 172 44000 4) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 632 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 632 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 188057918 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 632 W14_D_FIN W14_EPS_172 (runCone 632 w14OuterCone c172_out) = 188057918 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 188057918 D24 (2716632 * 2716632) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 632 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 632 632 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 632 632 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 632, (gsSchedUQ24_180 632 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 632 w14OuterStages = (runPrimalTours 632 172 W14_EPS_172 18 (runPrimalTours 632 171 W14_EPS_172 1 (runPrimalTours 632 170 W14_EPS_172 8 (runPrimalTours 632 169 W14_EPS_172 1 (runPrimalTours 632 130 W14_EPS_PRE 120 (gsInitList180 632)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 632 w14OuterStages = (runPrimalTours 632 172 44000 18 (runPrimalTours 632 171 44000 1 (runPrimalTours 632 170 44000 8 (runPrimalTours 632 169 44000 1 (runPrimalTours 632 130 1024 120 (gsInitList180 632)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 632, (runPrimalTours 632 169 44000 1 (runPrimalTours 632 130 1024 120 (gsInitList180 632))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h_stage0_le r hr
  have h2 : ∀ r ≤ 632, (runPrimalTours 632 170 44000 8 (runPrimalTours 632 169 44000 1 (runPrimalTours 632 130 1024 120 (gsInitList180 632)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 8 h1 r hr
  have h3 : ∀ r ≤ 632, (runPrimalTours 632 171 44000 1 (runPrimalTours 632 170 44000 8 (runPrimalTours 632 169 44000 1 (runPrimalTours 632 130 1024 120 (gsInitList180 632))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 18 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 632 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 632) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 632) (le_refl 632)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 632) (le_refl 632)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 188057918 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 632 W14_D_FIN W14_EPS_172
            (runCone 632 w14OuterCone (gsSchedUQ24_180 632 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 632 W14_D_FIN W14_EPS_172 (runCone 632 w14OuterCone c172_out) := hmono_n
      _ = 188057918 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((188057918 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2716632 * 2716632 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
